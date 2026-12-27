import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s2731387 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686313) (lf 486445941139456068) (lf 15435874339)) (node (lf 11745239183) (lf 12550824091) (lf 13429788191944845393964) (lf 17046683715)) (node (lf 6509830161) (lf 1614019) (lf 68727664902204) (lf 6509830161)) (node (lf 128104447402149) (lf 6510223377) (lf 3178813) (lf 128104447402149))) (node (node (lf 1409359877) (lf 1532083) (lf 495453140528414790) (lf 117659019165736)) (node (lf 7748434236364146507923) (lf 106115557138605) (lf 140203773255855) (lf 17046683744)) (node (lf 1859747) (lf 56630687948871) (lf 1148555359906676926) (lf 1859747)) (node (lf 1925293) (lf 47834326425623) (lf 3342667) (lf 1925293))) (node (node (lf 4764803079) (lf 846777897163456660) (lf 57731273498665) (lf 12080472116)) (node (lf 1237139) (lf 140200686117039) (lf 1153051262549885104) (lf 17046683755)) (node (lf 125906229469349) (lf 647235) (lf 3178773) (lf 125906229469349)) (node (lf 15906218149) (lf 6376087635) (lf 3252619) (lf 15906218149))) (node (node (lf 2751537159) (lf 16711688377) (lf 136904835899561) (lf 14362001475)) (node (lf 1269907) (lf 35738154827808) (lf 141303956185273) (lf 1269907)) (node (lf 127005338443943) (lf 7449731087) (lf 3211559) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 17114587351) (lf 11274616867) (lf 8781505959783715618958)))) (node (node (node (lf 548883) (lf 106114751733905) (lf 128108474179749) (lf 1335403)) (node (lf 44533509529617) (lf 35738222026805) (lf 69826438291535) (lf 126458199326806)) (node (lf 1319057) (lf 1613893) (lf 69827243663423) (lf 1319057)) (node (lf 128105521225897) (lf 6107619411) (lf 3309887) (lf 128105521225897))) (node (node (lf 4630814725) (lf 33538661720085) (lf 131407277777095) (lf 11275165736)) (node (lf 1243022085866012676) (lf 1564735) (lf 17248936113) (lf 136354743648356)) (node (lf 29139809902597) (lf 118211393151111) (lf 17249018049) (lf 29139809902597)) (node (lf 1417261) (lf 47834259308566) (lf 3293535) (lf 1417261))) (node (node (lf 10134560903) (lf 12416508055) (lf 8121032805) (lf 139650057355316)) (node (lf 14429642887) (lf 17114325179) (lf 811091) (lf 17046683772)) (node (lf 125905692565637) (lf 15705161922) (lf 3293461) (lf 125905692565637)) (node (lf 3288719399) (lf 53332690034775) (lf 10939924496) (lf 3288719399))) (node (node (lf 139273) (lf 136901614280873) (lf 893035) (lf 15301640259)) (node (lf 1269901) (lf 141300197695665) (lf 140754200363192) (lf 1269901)) (node (lf 11745419399) (lf 16040730831) (lf 3162411) (lf 11745419399)) (node (lf 35737416605737) (lf 6510329936) (lf 12885426211) (lf 35737416605737)))) (node (node (node (lf 1597573) (lf 7084346957107568115856) (lf 1044961022799544484) (lf 1015843)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 17114718439) (lf 14362312790)) (node (lf 1335331) (lf 15369543813) (lf 69827176415294) (lf 1335331)) (node (lf 8560118005452542083208) (lf 1728659) (lf 3293509) (lf 8560118005452542083208))) (node (node (lf 13221568645) (lf 32988905898004) (lf 1071984270166999238) (lf 139649252048936)) (node (lf 12147925125) (lf 1432213954964701230) (lf 17248919761) (lf 15772467302)) (node (lf 55528894275589) (lf 5436399685) (lf 3195139) (lf 55528894275589)) (node (lf 4094009381) (lf 122609976533143) (lf 3309933) (lf 4094009381))) (node (node (lf 13355835527) (lf 104465954128022) (lf 15638257893) (lf 12885688384)) (node (lf 1543675913) (lf 17114325167) (lf 2056419) (lf 1543675913)) (node (lf 8412490009117514285188) (lf 1695823) (lf 3277079) (lf 8412490009117514285188)) (node (lf 7449468967) (lf 69825498701903) (lf 9664225296) (lf 7449468967))) (node (node (lf 92918464454789) (lf 4228358203) (lf 1941739) (lf 876611)) (node (lf 12819062927) (lf 9445602264933595480224) (lf 8523849851) (lf 12819062927)) (node (lf 1384489) (lf 16040845519) (lf 3309867) (lf 1384489)) (node (lf 11215908654132681342992) (lf 1859683) (lf 1335363) (lf 11215908654132681342992)))) (node (node (node (lf 1335443) (lf 11289668610479358230546) (lf 61029808365639) (lf 98967321215016)) (node (lf 5570224147) (lf 11658900736126696767532) (lf 17114718383) (lf 876640)) (node (lf 811043) (lf 6912860231) (lf 1153061709118554334) (lf 811043)) (node (lf 483375) (lf 14564237461) (lf 3195211) (lf 483375))) (node (node (lf 13221798021) (lf 846777897163571364) (lf 1071983720075411622) (lf 117659824472116)) (node (lf 1237015) (lf 12953575599) (lf 1153052362330144944) (lf 16643981419)) (node (lf 99517413531813) (lf 57179302821896) (lf 3293443) (lf 99517413531813)) (node (lf 12685025453) (lf 999917878962077846) (lf 3244399) (lf 12685025453))) (node (node (lf 7305658333200028598407) (lf 12953526453) (lf 15638257833) (lf 15772155968)) (node (lf 1476558856) (lf 35738221944865) (lf 1859763) (lf 1476558856)) (node (lf 56627600613383) (lf 6375989319) (lf 3178789) (lf 56627600613383)) (node (lf 11879702671) (lf 12913288357932669026382) (lf 15771762704) (lf 11879702671))) (node (node (lf 11610988677) (lf 4501284810151336230938) (lf 1941613) (lf 16643981379)) (node (lf 999903581619568782) (lf 565315) (lf 8523833403) (lf 999903581619568782)) (node (lf 468396903785332744) (lf 1712209) (lf 3309873) (lf 468396903785332744)) (node (lf 12953460911) (lf 1876069) (lf 786467) (lf 12953460911))))) (node (node (node (node (lf 286727) (lf 106114751766673) (lf 486445941139456036) (lf 15436374118)) (node (lf 13892722831) (lf 16845856923) (lf 15906676909) (lf 17047249022)) (node (lf 6510092321) (lf 1630403) (lf 8389607484) (lf 6510092321)) (node (lf 101716168319113) (lf 14027448465) (lf 3277117) (lf 101716168319113))) (node (node (lf 4630585349) (lf 1466515) (lf 495453140528414758) (lf 11275075624)) (node (lf 1220629) (lf 12953559221) (lf 9372022478413690945710) (lf 126459138850916)) (node (lf 1351717) (lf 56630687883271) (lf 17249067257) (lf 1351717)) (node (lf 1532079) (lf 52232641372183) (lf 3227987) (lf 1532079))) (node (node (lf 2617434119) (lf 12416606375) (lf 8121032807) (lf 15772057652)) (node (lf 14429642899) (lf 17114341567) (lf 1007715) (lf 17047576702)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 3195157) (lf 125905424130181)) (node (lf 15906349229) (lf 8255168603) (lf 3187075) (lf 15906349229))) (node (node (lf 2751537157) (lf 16711622825) (lf 16712016041) (lf 14362894422)) (node (lf 1532059) (lf 141300197744825) (lf 141303956054201) (lf 1532059)) (node (lf 11342766215) (lf 4058707078566841466894) (lf 3227943) (lf 11342766215)) (node (lf 1450033) (lf 17114587343) (lf 11275624488) (lf 1450033)))) (node (node (node (lf 9518817198302440767492) (lf 12953460905) (lf 130307497435301) (lf 1925283)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 69826438291503) (lf 14362173526)) (node (lf 1581217) (lf 6778626117) (lf 69826438225983) (lf 1581217)) (node (lf 6789194545579406164104) (lf 5839151123) (lf 3326271) (lf 6789194545579406164104))) (node (node (lf 9463472261) (lf 32988906012708) (lf 128108608413863) (lf 15771959336)) (node (lf 12147925139) (lf 69823350956091) (lf 17248919785) (lf 15301836900)) (node (lf 55528894308389) (lf 127008023044231) (lf 141304291852480) (lf 55528894308389)) (node (lf 3288703013) (lf 51682885550102) (lf 3318163) (lf 3288703013))) (node (node (lf 11208302727) (lf 12819259559) (lf 66527500738601) (lf 12885450816)) (node (lf 1761431) (lf 1564847) (lf 811059) (lf 1761431)) (node (lf 125906229436549) (lf 5436448837) (lf 3326229) (lf 125906229436549)) (node (lf 4228259887) (lf 69825498701915) (lf 92368640737296) (lf 4228259887))) (node (node (lf 2751602697) (lf 136902151184553) (lf 909419) (lf 15302418532)) (node (lf 1548443) (lf 7121298999747529801888) (lf 140754200232120) (lf 1548443)) (node (lf 15503581351) (lf 14966972615) (lf 3195179) (lf 15503581351)) (node (lf 35737416605713) (lf 6510329888) (lf 12886237248) (lf 35737416605713)))) (node (node (node (lf 1204359) (lf 1466419) (lf 1062975421309026468) (lf 1335420)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 16040911055) (lf 139652339056726)) (node (lf 303139) (lf 125357547602052) (lf 69826371108926) (lf 303139)) (node (lf 8560118009301034123400) (lf 14430134419) (lf 3342661) (lf 8560118009301034123400))) (node (node (lf 11074117765) (lf 103916265447589) (lf 1071984270166999206) (lf 105565196386356)) (node (lf 1220741) (lf 12953575611) (lf 17248919729) (lf 136354877866086)) (node (lf 88253503491431971867082756) (lf 5436399625) (lf 3227907) (lf 88253503491431971867082756)) (node (lf 7315234853) (lf 999917878962176198) (lf 3342701) (lf 7315234853))) (node (node (lf 11208417415) (lf 101167016493206) (lf 136904835916005) (lf 125357211287616)) (node (lf 2214780937) (lf 1581121) (lf 2056403) (lf 2214780937)) (node (lf 8412526040113556504708) (lf 5436465223) (lf 3293463) (lf 8412526040113556504708)) (node (lf 7449600047) (lf 69825364451415) (lf 13087408144) (lf 7449600047))) (node (node (lf 92368171745412) (lf 4094124083) (lf 1958123) (lf 1925187)) (node (lf 855771900466610318) (lf 9445602264933327044768) (lf 8389615707) (lf 855771900466610318)) (node (lf 26940786663461) (lf 14966972559) (lf 3326251) (lf 26940786663461)) (node (lf 106114751783081) (lf 6913040483) (lf 1597603) (lf 106114751783081)))) (node (node (node (lf 1597587) (lf 1482931) (lf 61029808365607) (lf 105564391079976)) (node (lf 10134659219) (lf 106115557187765) (lf 140203773452495) (lf 1925216)) (node (lf 1351843) (lf 6912925767) (lf 1153061709118554302) (lf 1351843)) (node (lf 10994736881380318609442) (lf 118761350267028) (lf 3244363) (lf 10994736881380318609442))) (node (node (lf 7231862348606289805445) (lf 846777897163571348) (lf 1908841) (lf 12080382004)) (node (lf 5838659603) (lf 1581247) (lf 1071986469257216176) (lf 16644923512)) (node (lf 95119098552453) (lf 57179973926920) (lf 3318163) (lf 95119098552453)) (node (lf 15906250925) (lf 999917328870719638) (lf 3285391) (lf 15906250925))) (node (node (lf 1122313) (lf 12416622761) (lf 136904835915945) (lf 136352327729216)) (node (lf 2147663880) (lf 35738289143856) (lf 1728691) (lf 2147663880)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 3227941) (lf 10846892702916925472774)) (node (lf 12819226791) (lf 12913288357382577635406) (lf 136349106503696) (lf 12819226791))) (node (node (lf 94567664820356) (lf 12819341499) (lf 68726792429645) (lf 16644595832)) (node (lf 999903581619536014) (lf 581699) (lf 17114816699) (lf 999903581619536014)) (node (lf 468400752277372936) (lf 6510223439) (lf 3326257) (lf 468400752277372936)) (node (lf 11879702673) (lf 59930162520101) (lf 1335392) (lf 11879702673))))) (node (node (node (node (lf 548871) (lf 12953460909) (lf 468429893160960036) (lf 876579)) (node (lf 13892968591) (lf 9224227824150620029082) (lf 130307833233580) (lf 14362083414)) (node (lf 53330676293649) (lf 1728707) (lf 8389492796) (lf 53330676293649)) (node (lf 128104447385737) (lf 14027440272) (lf 3211583) (lf 128104447385737))) (node (node (lf 2483200005) (lf 12550824083) (lf 468430992672604198) (lf 125355600674856)) (node (lf 3556941843) (lf 12953559213) (lf 17248936173) (lf 15301697636)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 141304358969537) (lf 29140078370853)) (node (lf 1925295) (lf 51682885648454) (lf 3277139) (lf 1925295))) (node (node (lf 4764917767) (lf 12819308711) (lf 66527500754985) (lf 136351522422836)) (node (lf 14429642899) (lf 1564859) (lf 1007699) (lf 16644014200)) (node (lf 99517413499013) (lf 1695939) (lf 3227925) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 6376087579) (lf 3219847) (lf 8707709976289488437388))) (node (node (lf 73733) (lf 106115288703145) (lf 1117020816129425576) (lf 786499)) (node (lf 12550627475) (lf 106115557171377) (lf 136904835801273) (lf 12550627475)) (node (lf 15503532199) (lf 14027448519) (lf 3309863) (lf 15503532199)) (node (lf 35737416622121) (lf 139652943757518) (lf 12080021539) (lf 35737416622121)))) (node (node (node (lf 1204357) (lf 11879653521) (lf 1062977070778040516) (lf 16643981347)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 13503516619794991923246) (lf 15772336214)) (node (lf 12953329809) (lf 6778560517) (lf 69827176546398) (lf 12953329809)) (node (lf 8560118009301034123428) (lf 12470404365078690807826) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 10000343173) (lf 32988906012692) (lf 127008828350631) (lf 136350717116456)) (node (lf 1220755) (lf 69823350956079) (lf 15906709713) (lf 139653278580836)) (node (lf 55528088969221) (lf 963883583311200390) (lf 3162371) (lf 55528088969221)) (node (lf 4094042157) (lf 122610110881991) (lf 3342687) (lf 4094042157))) (node (node (lf 13355786375) (lf 12819161239) (lf 7047258153) (lf 13087801408)) (node (lf 14429642887) (lf 17114325167) (lf 679987) (lf 14429642887)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 3162391) (lf 6641602578041397330052)) (node (lf 7449485359) (lf 53332690001999) (lf 98965710602256) (lf 7449485359))) (node (node (lf 335881) (lf 1116998273120764072) (lf 876643) (lf 15435874371)) (node (lf 846764701211852940) (lf 9445602264933595545776) (lf 136904768684216) (lf 846764701211852940)) (node (lf 15503515783) (lf 16040714439) (lf 3244331) (lf 15503515783)) (node (lf 35737416572945) (lf 53332622835744) (lf 548899) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 3959857203) (lf 1062977070777794724) (lf 17046683683)) (node (lf 1543675923) (lf 68723570810925) (lf 16040911023) (lf 15301640288)) (node (lf 319523) (lf 1630279) (lf 141304358985967) (lf 319523)) (node (lf 8560118009301034107016) (lf 1777861) (lf 3227975) (lf 8560118009301034107016))) (node (node (lf 13221601413) (lf 101716973625493) (lf 1044962122311188646) (lf 12080144436)) (node (lf 1482901) (lf 12953575611) (lf 17248886961) (lf 15436054630)) (node (lf 88255274378863047984037892) (lf 5436383241) (lf 3252619) (lf 88255274378863047984037892)) (node (lf 7315365933) (lf 999917878962176150) (lf 3162479) (lf 7315365933))) (node (node (lf 13355901063) (lf 104465954029718) (lf 128108608659625) (lf 126456722931776)) (node (lf 2214764553) (lf 35738356260897) (lf 2056371) (lf 2214764553)) (node (lf 1368103) (lf 6376005711) (lf 3195163) (lf 1368103)) (node (lf 11879702695) (lf 69825364418639) (lf 117657408552976) (lf 11879702695))) (node (node (lf 9731940485) (lf 8254890043) (lf 1925347) (lf 1597547)) (node (lf 999887088542466190) (lf 9445602263833815416992) (lf 8389615675) (lf 999887088542466190)) (node (lf 22542605918217) (lf 16040714383) (lf 3178801) (lf 22542605918217)) (node (lf 11879702697) (lf 15504023779) (lf 14362001443) (lf 11879702697)))) (node (node (node (lf 873787397950718084) (lf 12550840499) (lf 56631493189671) (lf 11274838056)) (node (lf 14161191059) (lf 12953559227) (lf 140203773452463) (lf 16643981408)) (node (lf 1368227) (lf 5839052807) (lf 1153061709118423230) (lf 1368227)) (node (lf 1433773) (lf 1761367) (lf 3260747) (lf 1433773))) (node (node (lf 1105927) (lf 828761849185206420) (lf 66527500755045) (lf 125356405981236)) (node (lf 5838659591) (lf 17114341567) (lf 1153052362329948336) (lf 1015915)) (node (lf 125905692598437) (lf 57179973910536) (lf 3326211) (lf 125905692598437)) (node (lf 12684992677) (lf 16711885015) (lf 3309935) (lf 12684992677))) (node (node (lf 2751537159) (lf 16711622837) (lf 16712016101) (lf 12885917760)) (node (lf 2147647496) (lf 35738289143840) (lf 137454121795762) (lf 2147647496)) (node (lf 10847144907794593103878) (lf 5302181903) (lf 3309861) (lf 10847144907794593103878)) (node (lf 16040452263) (lf 140202699579599) (lf 9664692240) (lf 16040452263))) (node (node (lf 9731956871) (lf 16845873339) (lf 68726792429613) (lf 1015875)) (node (lf 1318945) (lf 680003) (lf 139654822969530) (lf 1318945)) (node (lf 468400752277356552) (lf 6510223437) (lf 3227955) (lf 468400752277356552)) (node (lf 106114751766697) (lf 55531981545509) (lf 15301640227) (lf 106114751766697))))) (node (node (node (node (lf 286739) (lf 11879686289) (lf 486445941139210276) (lf 1925155)) (node (lf 1187857) (lf 1548349) (lf 1957999) (lf 125358687682646)) (node (lf 1297089473536073744) (lf 1859779) (lf 2089087) (lf 1297089473536073744)) (node (lf 101716705222793) (lf 1728595) (lf 3277119) (lf 101716705222793))) (node (node (lf 4630683653) (lf 1482805) (lf 495453140528185382) (lf 126455112319016)) (node (lf 3556941829) (lf 12685058221) (lf 16040960177) (lf 15772450916)) (node (lf 55528357437477) (lf 127008023109831) (lf 17249067201) (lf 55528357437477)) (node (lf 1053944579064430754) (lf 51682885648406) (lf 3211615) (lf 1053944579064430754))) (node (node (lf 4765048839) (lf 12819308695) (lf 7047274537) (lf 12080611380)) (node (lf 1237127) (lf 17114325179) (lf 1007667) (lf 139654620758136)) (node (lf 125906229502117) (lf 1925327) (lf 3277077) (lf 125906229502117)) (node (lf 1433647) (lf 1826911) (lf 9663963152) (lf 1433647))) (node (node (lf 2751602697) (lf 136902151184565) (lf 1925227) (lf 1597536)) (node (lf 12550627475) (lf 141300197728433) (lf 140754200363224) (lf 12550627475)) (node (lf 127004935774343) (lf 14966989007) (lf 3326247) (lf 127004935774343)) (node (lf 26941189333009) (lf 53332689952801) (lf 12080930868) (lf 26941189333009)))) (node (node (node (lf 1335429) (lf 12953460881) (lf 1062977070778040484) (lf 16644333688)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 13503584176538449985582) (lf 136353804124246)) (node (lf 12953329809) (lf 11953940561512599404548) (lf 69827176546366) (lf 12953329809)) (node (lf 8560081976655523119240) (lf 1761491) (lf 3178821) (lf 8560081976655523119240))) (node (node (lf 11074084997) (lf 29140413874196) (lf 131407143297191) (lf 11275305000)) (node (lf 12147925139) (lf 1432179870104240174) (lf 15906709681) (lf 15435915366)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 3187075) (lf 55528894341157)) (node (lf 7315267629) (lf 119311441649815) (lf 3178861) (lf 7315267629))) (node (node (lf 11208351879) (lf 104465954128038) (lf 8121032745) (lf 117660629778496)) (node (lf 2214780949) (lf 2089151) (lf 67076786634802) (lf 2214780949)) (node (lf 8412526040113757855906) (lf 7315497029) (lf 3227927) (lf 8412526040113757855906)) (node (lf 4228243495) (lf 69825498701911) (lf 105562780467216) (lf 4228243495))) (node (node (lf 92918464454791) (lf 1531963) (lf 1007723) (lf 15436636262)) (node (lf 10403111055) (lf 9445602264933595545760) (lf 2056315) (lf 10403111055)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 3260715) (lf 8486285992611741450374)) (node (lf 11215841098488869093392) (lf 6510215200) (lf 1597475) (lf 11215841098488869093392)))) (node (node (node (lf 1597575) (lf 3557187603) (lf 1892455) (lf 17046986878)) (node (lf 3422724115) (lf 11658630518499585720364) (lf 17114718415) (lf 15435874400)) (node (lf 417827) (lf 5839118407) (lf 141304358985919) (lf 417827)) (node (lf 483373) (lf 1777813) (lf 3162443) (lf 483373))) (node (node (lf 11074183301) (lf 103915996881045) (lf 1071984270166769830) (lf 13087703092)) (node (lf 12147925125) (lf 140200686117051) (lf 1153052362330144976) (lf 139653412798566)) (node (lf 88255274414894044026257412) (lf 57179973926980) (lf 3260675) (lf 88255274414894044026257412)) (node (lf 11879686309) (lf 972895731106496662) (lf 3211631) (lf 11879686309))) (node (node (lf 13356032135) (lf 104465551376534) (lf 16712016103) (lf 12885778496)) (node (lf 2147663892) (lf 35738356162593) (lf 1859795) (lf 2147663892)) (node (lf 56628003282983) (lf 7449747535) (lf 3326241) (lf 56628003282983)) (node (lf 12819243183) (lf 12913153249393756520526) (lf 9664462864) (lf 12819243183))) (node (node (lf 11611021453) (lf 4228341811) (lf 2056427) (lf 1925315)) (node (lf 999903581619568790) (lf 1597507) (lf 8523833435) (lf 999903581619568790)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 3211569) (lf 468400752277372964)) (node (lf 106114751783057) (lf 8634112179769926238370) (lf 14362632278) (lf 106114751783057)))) (node (node (node (lf 1089541) (lf 12148170899) (lf 61029808136231) (lf 13087604776)) (node (lf 14161207443) (lf 12685107381) (lf 131407143362735) (lf 1015904)) (node (lf 1466531) (lf 6912794631) (lf 1153061708313116862) (lf 1466531)) (node (lf 1532077) (lf 52232641470535) (lf 3293515) (lf 1532077))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 7047274597) (lf 126455917625396)) (node (lf 1252047976952643590) (lf 12953575599) (lf 1153052362061512880) (lf 1925244)) (node (lf 99517145063557) (lf 745549) (lf 3350935) (lf 99517145063557)) (node (lf 11611185293) (lf 16644776150) (lf 3342703) (lf 11611185293))) (node (node (lf 73735) (lf 12953526441) (lf 15638241449) (lf 139650862661696)) (node (lf 155037179535378) (lf 35738289045536) (lf 2039929) (lf 155037179535378)) (node (lf 11745435815) (lf 7449862223) (lf 3326245) (lf 11745435815)) (node (lf 16040583343) (lf 14967038159) (lf 139647641436176) (lf 16040583343))) (node (node (lf 96216999387271) (lf 16845889723) (lf 13429720636300764741676) (lf 1597564)) (node (lf 4362346513) (lf 811075) (lf 8389607532) (lf 4362346513)) (node (lf 101716168335525) (lf 53331750395921) (lf 3309875) (lf 101716168335525)) (node (lf 97318390276241) (lf 59930162274341) (lf 15302156388) (lf 97318390276241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x902365c31b0749 0x1b360588145054e 0x902367c21b04a1 0x1442368c0b1027e) (w 0x6fc07646d389e2 0xb040d346d5837a 0x131428842b7856e 0x1b5e18d83aa8583)) (q (w 0x36a36cc4d90865 0x13341d346db80d2 0x38405580ec8dbb 0xad415f81a68dbf) (w 0x1b861f98420857f 0x952371c5c50b31 0xb3c12846e5859e 0x1ba6262850c8dcf))) (q (q (w 0x17142aa46eb874a 0x4e40d345558b4e 0x1bbe0fe81a68ddb 0x167a29dc53b0aa5) (w 0x66c1a185710b56 0x11cc24c81a68aa7 0x1bce0b182528de3 0x1bd6057821f0475)) (q (w 0xd761ae83610dd5 0x15ca1b0c1390481 0x10122b9c19b0a7e 0x17042a746eb8996) (w 0x1bde0db81a68a9f 0x19ee307867b0039 0x95237cc3cf07d9 0xb1c0d346fb82be)))) (q (q (q (w 0x1bf627b8510858f 0x94a2b8c5710335 0x140a37fc11d023e 0x1c0e148870189e2) (w 0x1c1607d836b07c9 0xe92383c4c70a05 0x48c0bb4709879e 0x1c3618183488e17)) (q (w 0xfb2387c52309cd 0x17042994711820a 0x1c12389c00b0ada 0x42407d470581fa) (w 0x1c5e23c85008e2b 0x8f238cc4d50a41 0x130c20146ed8dda 0x1c7610d823c8e37))) (q (q (w 0x14f238fc12b0809 0x87c050453d8a7e 0xb140de81a68a7f 0x86c367823d0476) (w 0x1c8e055801c8e43 0xfaa392c221034d 0x1ca631987278206 0xc0c25f83650691)) (q (w 0x12fc0dd84b68e57 0x1cb6167851a8377 0x1cbe28f83ad09cd 0xcb2398c3bd09cd) (w 0x1cce181851f06d6 0xe74399824509d1 0x1cce217842b00ae 0x69a397c2450e5d))))) (q (q (q (q (w 0x14640ea873589f6 0xd941b584bf0376 0x13a4397868d065a 0x15c08e83030e66) (w 0xb82397c42f0856 0xd9425f47338522 0xbcc15282be8e6f 0x1cee085873985ea)) (q (w 0x69c15f829d05dd 0x1cfe05c80da8e7b 0x13fa3a0c44d02f1 0x14cc005474389e2) (w 0xe1425b45338a6a 0x1d1615d82508a6b 0xce23a3c10301b9 0x3da3a4c06d089a))) (q (q (w 0x19c06d474b81c6 0x1d3e1a784fe8e9b 0x9423a8c3790975 0x1d4e08e816b0e4a) (w 0x5ea3aac21b0471 0x86c321475780da 0x1c4e389819a8eb3 0xfba3adc25d0e39)) (q (w 0x14a432f475d8702 0x1d86263822c8ebf 0x13fa2b6c56d0335 0x130c2004763898e) (w 0x1d9e03683388ecb 0x69a2cdc59b0685 0xa7c0d3429b8536 0x1dae32c8769854e)))) (q (q (q (w 0x11dc26a827d0dd9 0x1db629186c88ddb 0x8ea3b7c0370475 0x1dc0e24771837a) (w 0x1dce08183ec838b 0x172a3bac25d0ea9 0x1b3a3bbc06d00d2 0x14b4005477984ba)) (q (w 0xaec175452d8a5e 0x1dee3b4823a8a5f 0x1dd411d80370e45 0x1c8e10d825d0ed2) (w 0x1c8a04fc09f09b9 0xa1c175472382d6 0x1dfe05c83aa8efb 0xf1c3c0c2cf0a41))) (q (q (w 0x1cd623b87348f07 0x1c8a3c2c3c707d5 0x9843274723823a 0x1e26181832c8f0f) (w 0x1d023c5c3870e11 0xc4420847418256 0x1e3e03680da8f1b 0xef419683470e45)) (q (w 0x15c181825d09da 0xf3c1f547238856 0x1e4e05380dc8f23 0x1e223cac10b05d5) (w 0x1c1c116479780ae 0x1e6e26687088f33 0x1e43cec207011d 0xb1407081a7003a)))))) (q (q (q (q (q (w 0x42438a807981ea 0x2e41f683810b9e 0xdbc1b2836b01b6 0x474181832d00da) (w 0x186c32c816b00ae 0x193c32f83cf02ca 0x1e861c083ec8f3f 0x1c123cfc5290f3d)) (q (w 0x15c08e830300f2 0x4042e780fd0cb2 0x1d43ce81a680f3 0x30407c801d01c6) (w 0xd941b58079049a 0x4042e7870d06de 0x474181879f01fa 0x14a432c816b00ae))) (q (q (w 0xc9c38640798a46 0x14a432c80790e0b 0x17741c0871080f3 0x1e2c26e47118e2a) (w 0x1c4412582c509fa 0x1a441e786bf062a 0x148c3b680db0172 0x10b41b7836b00da)) (q (w 0x59431780790206 0x1afc38286bf0e1a 0x1c1603680dc8497 0x90c26e84770e19) (w 0xc9c1de838f09da 0x177a216c42d0856 0xaa40f680fb0212 0x72386c2dd05c2)))) (q (q (q (w 0x30404780910056 0x177c0f1870d0212 0x47431882e103da 0x12ea015c1030522) (w 0xa4417081e30e2e 0xdbc01584f10206 0x10ac217836b06ca 0xae125830300ae)) (q (w 0xaa125c06d0e81 0xf3c318402b8a46 0x88c26e470d8c42 0x38405047118722) (w 0x88c3cfc0ad0f17 0x1e4432447a38722 0x40c01586390a46 0xae03c83270e46))) (q (q (w 0xaa03cc2c90a41 0x59430d402b82ca 0x6ec38a82108e47 0x9841228249097e) (w 0xac274826302d6 0x10ac1b5836506de 0x10b4196402b885e 0xae02b802b0606)) (q (w 0x846141828109b9 0x169a122c1ed05c1 0xf6c140c3430dc6 0x1e627d80788507) (w 0x13a214dc2a10535 0x1cbc350432d84ba 0xac350442b8056 0x1b8e1c7839a885b))))) (q (q (q (q (w 0x10ae21585230859 0x1082216c3bd09d9 0xa6a38ac3a90992 0x1cbe17982ef03ee) (w 0x2423d2c45d09d1 0xfd421a47a78102 0x1dd23d5c4530f53 0x69a3b7c21b0ede)) (q (w 0x104a14ec29d054a 0x15c12947ad8612 0x122c2a947af80aa 0x132421247b18912) (w 0x1ed61fa84328f67 0x1ce410281f90e79 0x1ede24384268e7b 0xafa3dcc1f90535))) (q (q (w 0x1eee17782f5040a 0xa6c15f81d505e5 0x80c15f47bd8542 0x782177c2ef05ea) (w 0xafc0fb87bf8102 0xbbc150829b0f7a 0x1f060b5824e8f7b 0xea2142c0e30509)) (q (w 0x75c37b47c38636 0x1f1602684348def 0x10e43e3c4d10a35 0x1f2e24885188f93) (w 0x10d229ec53d0015 0x94a3e6c3f508a2 0xae414d47cf82da 0x3ea3e8c2f505e6)))) (q (q (q (w 0xb3416347d38102 0x1f560a5823c858f 0x86c36781db04a5 0x1f5e23c84bc83b7) (w 0x8f23ecc3f30845 0xfcc21247718ee2 0x1c823eec31b0fb7 0x1cd428d472183b6)) (q (w 0x12c027808a8fbf 0x27604e84dc809f 0x10c23f0c053049d 0xaec12a47e387ea) (w 0x1f9e278850e8fcb 0x147c28e84990e69 0x1f443dc87ba8fd3 0x69c164851c8f73))) (q (q (w 0x6fc0a847d18e6a 0x13f23f5c11b0066 0x11cc25144fd88ee 0xcbe181832e8947) (w 0xc4a1fbc30707ed 0x4740b743138602 0x1216238848482df 0x5320a8c11b02a1)) (q (w 0x46c0a9414d8236 0x53e08d814e82a7 0x120237bc11b0ded 0x11a423f448188d2) (w 0x56e08a815a88ff 0x8620aec11502b9 0xbf41c64219822e 0xc3e17c830e871b))))))) (q (q (q (q (q (q (w 0x4ca192c2fb0649 0x11ac24741338226 0x1236235848c891f 0x4da09ac1130269) (w 0x17ac3b541378226 0x1dbe12e876e8ed7 0x1caa3eec43f0fb9 0x434177472b8342)) (q (w 0xd761ea835c85df 0x1ef23d8c46b0f61 0x14e400547bd821a 0x14c6298800a8a73) (w 0x66a005c5370015 0x15ac0cd45378ad2 0x66e2b7819a8ad3 0x8622b5c57d0431))) (q (q (w 0x165c1a142198afe 0x15f62cc83428adf 0xd0a2bfc59d0685 0x16841a145978b3e) (w 0x16662d1838c8687 0x15321c6c5a50719 0x170c2da454d8b86 0x14de2e185368b3b)) (q (w 0x150a2b7c5c30add 0x171429845438b8a 0x15a62e285688a63 0x15122bec5c50af9) (w 0x17042ad45458b82 0x158e2e085628ab7 0x15aa2cac5c10b29 0x17042cc456b8b82)))) (q (q (q (w 0x2e2dd800a8b33 0x15fa0cdc5bb0335 0x16ac2a4457f8b76 0x16462d585908a93) (w 0x14e22cfc5ab0b51 0x16ac2cb45398b56 0x162e2c6858a8b2f 0x159a2afc58d0abd)) (q (w 0x16342a545678b1a 0x155e2c685568a97 0x722bdc58d0af5 0xd1400e458d8cee) (w 0xc16182801c868b 0x72180c3010039 0x19d400e45a18bde 0xbde17b801c8b47))) (q (q (w 0x72181c3030039 0x187c00e4307860e 0x16a6335801c8b4b 0x722d5c64d0039) (w 0x1a0c00e45b58cfe 0x1706331801c8b77 0x722e1c66f0039 0x18dc00e45c58cce)) (q (w 0x762e9801c8bdf 0xd2200dc01b0691 0x441a445d38be6 0x5e00b83488023) (w 0x16321a4c60b0ba5 0x4841fb458d8c16 0x168608885a087ef 0xbda2d1c6090b45))))) (q (q (q (q (w 0x48418342f78be2 0x16962f185a4860f 0x16aa2d4c5ff0b51 0x184c2da45ab8bd6) (w 0x16ee30b85ba8b6b 0x170a2e0c5f70b81 0x17ec2e245c38c06 0x174e2f385ee8b8b)) (q (w 0x95200ec5c90039 0x11e420945c98ea6 0xe6c26b85ef8a0a 0x4ac375822a8be7) (w 0x85c10a87128c13 0x8c411681290c17 0x1dc401781508c3f 0x6c33d4637847a))) (q (q (w 0x193635d8011002e 0x154a331c1650869 0x101423481af069e 0xc6c31f46678806) (w 0x116424884b88cd7 0xe2c18e85328cdf 0x8f233ac3a70756 0x11243564677827e)) (q (w 0x1a0e224863c8cff 0x1cd23a9c4490d55 0x146c219848302c2 0x117c1fa84910cde) (w 0x1fb60b2843282c3 0xdc11c47ef8922 0x100c26184fe8fe3 0x1fd61de84ea8fe7)))) (q (q (q (w 0x1c4e0ab81590e25 0x7de10181f7034d 0x1fac0be805b0125 0x1bf2101c1710246) (w 0x142426746fd8796 0x1fae10e82848a13 0x5da3fbc50b07d9 0x2820bbc1150226)) (q (w 0x87c1c9c3930186 0x15423fcc0ab01c2 0x1ff605f87fb8016 0x86c12c80cb0e89) (w 0x1ffe07e852e8e8b 0x8fa400c2590ea9 0x86c05188038246 0x201e08485ce900b))) (q (q (w 0x202605780b705ed 0x16aa405c3df0c99 0x203600880170036 0x1b0c00880170b75) (w 0x204616182f0901f 0x22a409c25905d5 0x94240ac07d00ee 0x1d14329481784b2)) (q (w 0x1ffe12c87fe9033 0x44c08c84030bf9 0x207605480d89037 0x101412c81230ea9) (w 0x207e17c82ff0cd2 0x1af2410c0cd0b75 0x208e234846f0a02 0x3b214bc581052d)))))) (q (q (q (q (q (w 0x13fa2c0c08b01de 0x13d4281482588de 0x30c064867a904f 0x72c0e6850e9053) (w 0x72c0e685129057 0x20be05180dc905b 0x8fa401c21b1005 0x10c0bc48318436)) (q (w 0x2042419c05d01b6 0x197241ac5270216 0x16bc24048378e8a 0x11a40d7834d0ade) (w 0x20ee15f82f09073 0x5e241ec3150675 0x149c408483f8246 0x7c429b85749023))) (q (q (w 0x20de08188369083 0x210e10d82590475 0x211629685410151 0x3723dfc2cb0f7d) (w 0xbe43a44847804e 0x11b4201484985f6 0x1141ff87489097 0x16bc2a680bf1066)) (q (w 0x37404a81af0902 0x1fea240c06d01b6 0x20cc20380bf061a 0x36c06e80951092) (w 0x15ac2b6440780da 0x1234287427784ee 0x10942db82ab09f2 0xff42be855302e6)))) (q (q (q (w 0xc543a4837d080e 0x184435e80cb0776 0x79433e8839071e 0xf2c3a2865d03d2) (w 0x20420b9c355078e 0xb0c08687e90542 0x78c29383810bba 0x3142da47fb8c26)) (q (w 0x9dc2674839819a 0xff4418828705ba 0xf041e184070246 0xeec18a87490506) (w 0x120405180950172 0x1b41be80dd01b6 0x184435e8355044e 0x7a40f2838f0cfa))) (q (q (w 0xf1c36487fb0cba 0x20dc1f783eb02e6 0x7c42bd834282e7 0x20ac0d6846908f6) (w 0x1c041e583d109fe 0xa8c409427789e2 0x9cc26743c38576 0x17b433882ff1082)) (q (w 0x9dc41581ad05fa 0xeea139c4f10e02 0xff61c782778196 0x101e036833b062a) (w 0x2092240c12d02f1 0xf9c203467188d2 0x1c05f4407878e 0x1b42a980db0006))))) (q (q (q (q (w 0x6b441582730516 0x19c42bf85510e02 0x11ec1e583ef06aa 0x133a001c4f109fe) (w 0x2417f856d0ad6 0xc14582fd0bda 0x13c4415867104e6 0x2a2001c701035a)) (q (w 0x1544004c0bf0002 0x2542b7857f0a82 0x2fc40f864a817f 0x19c0f680dd01b6) (w 0xd5433882270006 0x1c0414383cb07de 0xe27884ff08f6 0x2fe08a811302f1))) (q (q (w 0x11f4139c1ad0a09 0x154603680be8a83 0x223fdc28b104d 0x1b406e80db012a) (w 0x15d42a1854d1027 0x150e2a081f10aee 0xffc3fe80450e91 0x36c0bc8095025a)) (q (w 0x13cc27f806d01ba 0x15361aa86710506 0xa6c408c10d1021 0x19cc32585d10d02) (w 0x15361f7854d0be2 0x11ec1a5876509fd 0x71c0e4854c8ecb 0x1d940f182270a86)))) (q (q (q (w 0x15e22a1c40707de 0x15442a1454d8b22 0x152429d88128a87 0x14ee3fd86710ae2) (w 0x89c2a181e50aa2 0xc1c084070a82 0xe0b9840707de 0x9c442087450bd1)) (q (w 0x101e38086d3105a 0x200a2a1c3e10cbd 0x55404081790ed6 0x86c065825701f6) (w 0x197c05a82cf07c2 0x3f41e1806d0b9e 0x40420381010206 0x150400183eb0206))) (q (q (w 0xe0f181730ce2 0x1f620b9c0450849 0x100a1e1c1cd0392 0xd7c210440387e6) (w 0x18c423440786b2 0x5ce02181728a83 0x1b0c2ef810d1075 0x124425f45798c2e)) (q (w 0x200e03681788ed7 0x1432409c2af0a1d 0x144240fc46f08d6 0x1b22412c2ab09f2) (w 0x147a416c65d0a4e 0xfcc0b948378922 0x211e14382dc9077 0x1432426c06d0675)))))))) (q (q (q (q (q (q (q (w 0x213e1e883ed06ae 0x1402425c4691095 0xb72428c47d035a 0x86c40b48538556) (w 0x21561bd833a902f 0xc0242bc0951089 0xe0419e48598072 0x11f438d885090b7)) (q (w 0xce42a0830e8e37 0xeec18a806d06fa 0x2e43c74851871e 0x4dc419853c90bb) (w 0x36c06e8541012a 0x164c03683390abe 0x21741dd8851062a 0xe3c33485fd044e))) (q (q (w 0x15060128178826f 0xf1c0f48103026d 0x206408183eb07de 0x6c00b85a8826f) (w 0xc09b48338022 0x4de23f84fe8007 0x1482139c1af04e5 0x18c0be48518922)) (q (w 0x28c382485d825a 0x374021885690bf 0x21860bb817b01b6 0x2182431c0b70b69) (w 0x89c42e884900da 0x219629382f09093 0x5f2424c0031091 0x201603680dd100a)))) (q (q (q (w 0xee242cc11b10b1 0x19644064867878e 0x21a6293851c901b 0x1232433c31510cd) (w 0x83c2ef486b8b72 0x21be27c850e90db 0xb3c07d80831019 0x3f42a1865f0196)) (q (w 0x150e08081030b9e 0x20c416286f70405 0x20c1c1828701f6 0x1974406870107be) (w 0x3f40658659016a 0x150c08081030b9e 0xc0a101c8490006 0x3a404745438186))) (q (q (w 0x5c1ef838301ea 0x23a074c0c900fa 0xdda424c0830706 0x20c1c18493064e) (w 0x1d14101487187be 0x2e40aa82568407 0xb84143880490e7 0x80c32980030206)) (q (w 0x1fa410282f08007 0x201629382c30216 0x21d62cb85b108fd 0x206243bc5bf0919) (w 0x113c101800305a6 0x7940f4853a8007 0x73c38588308407 0xa1c149853b016a))))) (q (q (q (q (w 0x80e10182e105be 0x15c229dc28b10a5 0x154a385c1e503d2 0xb8416f8293055a) (w 0x214e15682de9033 0x21e624a816b0865 0x193c2fa82270405 0xc34386910896)) (q (w 0x21ee15188348407 0x83c2ea487d83c6 0x89c430887b00ce 0x21f4330844b10ba) (w 0x5c2e048618d0e 0x21ee346801b0022 0x2d4421487d87c6 0x1a4c38082871087))) (q (q (w 0x1a44001820310c2 0xa8c3ff42038006 0x193c08085d5041e 0xe00182030206) (w 0x1932101c5870561 0xb3c08480fb0106 0xf1c363868f0196 0xc1f783810bb6)) (q (w 0xdf41f742b187d6 0x7940f485530b0f 0x1fec33c86b90c1a 0x20623ffc3cb07a2) (w 0xf2c3ff83ef06fa 0x19e435c860d07a2 0x196c15883eb0ff6 0x1b419e42b18006)))) (q (q (q (w 0x206626885208fff 0x1b12430c38f0775 0x154a158c0030562 0xb140d3487f904a) (w 0x149c15b87e89103 0x7e415b87de9107 0xce23efc527040a 0xfcc2024885861a)) (q (w 0xac43a2868e910f 0xa8c42142b18006 0x22261a684fe9087 0x222e107810d05e1) (w 0xd14446c075011d 0x193407480830706 0x83c3fc86bb0c1e 0x40c080865b0bb6))) (q (q (w 0xc34782b101fa 0x3a6189839a8007 0x232006c00d015e 0xac604183830212) (w 0x20be065882f0e41 0x37405188470475 0x1de4154821b04ba 0x211e001806d0196)) (q (w 0x17ac32c825d105d 0x20be001806d108e 0x2162423c52309d5 0x44189488f802e) (w 0x134421948918736 0x115c29184910a32 0x146426884309127 0x115c44984910056)))))) (q (q (q (q (q (w 0xb443f448938a46 0xf441e58596912b 0xf441e5859a912f 0x226e37e859a9133) (w 0x203a44ec1e502f5 0x1cc2407c6c30036 0xf7c406489f8a46 0x228e06586e69143)) (q (w 0xa6a452c36d0a41 0xbbc3de872f03be 0xdfc1f742ef821a 0x1cbe3a2882e86ff) (w 0x1ef610281f9034d 0x146623b85190d85 0x20be08f811b0471 0xeea28cc4730a31))) (q (q (w 0x22a605c88a7862a 0xc404183650119 0xc4c40683b300ea 0xef405a839b1142) (w 0x3f4455c5cf071e 0xc29481010206 0x99c45548ad8e5e 0x40408180fd0fea)) (q (w 0x22be10785d89157 0xa8c41782f50f76 0x22aa417c10101fa 0x1cbe001872f115a) (w 0x13fa455c0af0605 0xf1c1f648ad89e6 0xfde23a83f69163 0x14323f8c7f10475)))) (q (q (q (w 0xdf414148b389e2 0x7ec040808e8507 0x22de16587c0916b 0x1c823bdc0b50ef5) (w 0x17dc34680b50e7e 0x974036864f0206 0x175245cc0030e5e 0x1a341f7838105de)) (q (w 0x20bc13385290bee 0x1cbc45c82670a52 0x1a442d40038006 0x1cbe1ac83ec85df) (w 0xb82417c05f01b5 0x2d411f485b8526 0x22ee1e182de9173 0xc2c45ec47b0801))) (q (q (w 0x23061f08520917f 0x63a461c3150765 0x101c1f648c58246 0x23262c885b0918f) (w 0x232e1ab83530841 0x16dc24748c7918e 0xbec17c8336919b 0x7ae0f582e0919f)) (q (w 0x1fba099c1b30265 0x10ac21947ef88b2 0x1402215c5070862 0xdb419748d18522) (w 0xec43c444298852 0x13f21d8c05506d6 0x1e8228bc51704fe 0x120c15b48d38202))))) (q (q (q (q (w 0x235624887de856f 0x5ba3e2c04b0f89 0x235e02b81dd085e 0x54246cc4430c4d) (w 0x24a0a8c23d0ee2 0x1ecc36548db80ee 0x2e412a81550f67 0x110c36986d70552)) (q (w 0x51c20748dd8636 0x115c27448df8906 0x10c4015843291c3 0x23961fa840e91c7) (w 0x239e22983f50819 0x23a606080c70b49 0x1f72475c38f076d 0x5b43d548ed82aa))) (q (q (w 0x86c3f0877891df 0x23c6029816e8fc3 0x23ce22983f511c5 0x14f247ac45309d1) (w 0xd0c33a80bb017a 0xd741b148f78b36 0x1d5415986f686bb 0x23e605887d486c7)) (q (w 0xfaa475c0cd11d5 0x9cc17048fb8792 0x8242e842738526 0x23f602d80690326) (w 0x101247fc4990a3d 0xbec38449018896 0xbec1d4490385fa 0x4417b490585fa)))) (q (q (q (w 0x113c19c49078036 0x242e17c82fb1213 0xbfc17c812b1201 0x24361d486609203) (w 0x1874485c06d1215 0x125c1f1851e921f 0xbfc17c871e9223 0x244e03480dc8e3f)) (q (w 0x24561da836b076d 0x199248bc3bd0769 0x121c21049199206 0x247622b84e69237) (w 0xed2273c45309cd 0xe3c1de83b300aa 0x16c106818e923f 0x10ae248842a9243))) (q (q (w 0x12fa491c49111e5 0xe0424385d1041a 0xbec19b842106f2 0x241a25fc2ff05f2) (w 0xce2483c673002e 0x147a492c2f905f6 0x8aa493c36706d2 0x117c48749298522)) (q (w 0x24ae0b88464921f 0x1002496c32f0765 0x24be17f82f9087a 0x123a498c4830829) (w 0x594129493383a2 0x24de2b1815c926b 0x109249cc1bf0299 0x5540b2866d0886))))))) (q (q (q (q (q (q (w 0x108249dc2ff05f6 0x120c207493d8886 0x250626f83be927f 0x8ea4a1c2cf04ad) (w 0xc9c483494584b6 0x2312483c1650f9a 0x1a42e88405041a 0x19a4224892500b6)) (q (w 0xbe422c8165120e 0x2316485861d05fe 0x24bc23c852b0979 0x14ac25f492f89be) (w 0x141c4978669121e 0x56c2b385bf091e 0x83424381d106f2 0x17442108425119e))) (q (q (w 0x19b4221892500d2 0x1994485861d118a 0xbfc002834105f6 0x12fe4a082d309be) (w 0x174612d81410e39 0xea449d80b90fc9 0x1f9612f82fd05f6 0x19b447e84431249)) (q (w 0x24ec330890708be 0x242c30e825f0fca 0x250a3f2c4bf0c96 0x10840aa84870e32) (w 0xbe42024719884a 0x33448648c585fe 0xae40b482550172 0x1d5411e829b1012)))) (q (q (q (w 0x96422488c50246 0x19cc2f882fb0436 0x249217ec66905fa 0x97c105818b00b6) (w 0x112449d88c50246 0xbf431a89010c3a 0x12fc32587e50cd2 0xbf614882dc8317)) (q (w 0x1da4164c2c90fd5 0x81c0fd81a70e6a 0x7ce0f986ee897f 0x5322f8c491086d) (w 0x7440ad46ef8072 0x198a3f2c421084a 0x34c1f647eb87ea 0x2d411e40d38676))) (q (q (w 0x182e305822c9013 0x63a462c2950a05 0x233e038813b03fe 0x14123f5c4550fd5) (w 0x23f614a822b0366 0x240608981171251 0x40c3c849078bca 0x8ec04d85a0921b)) (q (w 0x2434001490f8ede 0x24ee06385a0925f 0x16841fb827f0139 0x4e40b18165034e) (w 0x27610d86070222 0x31c4a0c0b10b41 0x15442f049478136 0x252e18d84249293))))) (q (q (q (q (w 0x17e44a6c1030f1d 0xaa416e494f8172 0x97410d824f12a3 0xfdc04f4953850e) (w 0x57c0b285a10dda 0x174409f895300a6 0x40c088894f0bc2 0x251c3ad823b0bf2)) (q (w 0x17a204fc21b04ba 0x14c487809f0546 0x93a2e8c25d0436 0x97410d85d10576) (w 0x1da204fc09f0bd2 0x76c2e8c6070222 0x13a487c09f04ba 0x69c37b85a1037e))) (q (q (w 0x3fc2e382c50156 0x13e303811101fa 0x251e0c0885f0bc1 0x220204ec1410139) (w 0x8e43038111028e 0x9740ed821b121e 0x1852440c09f0ef2 0x220429185f9125e)) (q (w 0x1784027894709d2 0x1dbc11c8253013a 0x76c10d890f0476 0x13e04f877904ba) (w 0x220602785290bd1 0x220417a80fd0e09 0x178402785e906c6 0x8ec11c80a3013a)))) (q (q (q (w 0x76c129890f0ede 0x86c303809f0ef2 0x4544a5404f84ba 0x117c2f0409d8232) (w 0x19da04fc43b0aa2 0x1bb411d4363816e 0x86c06280af03b6 0x334379467784b6)) (q (w 0xd8c33b85a10ddb 0xfdc04e85f509ba 0x178412d84590c02 0x27c2678551070e) (w 0x464088811709e2 0x93a04fc43b0436 0x8f43b88181058e 0x96c10d86070222))) (q (q (w 0x58c06382528303 0x96c0c080af0b42 0xfde04f86150436 0x15422cec59d091d) (w 0xfdc4a446778876 0x6044a443f78876 0x185421d83f7016e 0x94a04fc611013e)) (q (w 0x2ac4a041818196 0x96c10d825302c6 0x4fc016819087ef 0x96c04f824d1276) (w 0x14c4a0402d8136 0xfdc04d802d049e 0x952016c25b0436 0x24ea04fc15f0596)))))) (q (q (q (q (q (w 0x57c16582550182 0x8ec11e813f0ba2 0xb6016825b0436 0x1782126c16b0f69) (w 0x13c306802d089e 0xfde37483a6809f 0xb6027802d1291 0x4400b801b0b41)) (q (w 0x17461a78336809f 0xeea374c52309d1 0x1432379c52109a6 0xfa23b8c4f1079e) (w 0xdb43c447b58662 0x113c0bc48818866 0x444085873c921f 0x241a39ec5290c0e))) (q (q (w 0x1cf42f44907805a 0x181c027473d920e 0x124c3e28788809f 0x1fac10584330326) (w 0x17f42f083f502ca 0x110c224844f0c02 0xc241cd492f8876 0x46408985fd080a)) (q (w 0x1fac1b684329277 0x13c1df893b07ea 0x1784300816508b2 0xe744978551013a) (w 0x17a408c84cf070e 0x183411780a3120e 0x179408981170e7a 0x113c2a8409d805a)))) (q (q (q (w 0x178439ec60d0aa3 0x17a404e825f04c2 0xadc337409d920e 0x17a446a852702c2) (w 0x241c30085e10bfa 0x444221844f0892 0x248c30041618c0e 0x178422684470bfa)) (q (w 0x149427485f904d6 0x24042f442b78876 0x17940b0860d056e 0xade2788615005a) (w 0x19c2e3810f10c9 0x17840bb817903c6 0x44c08a82bd04be 0x44c08b822b050e))) (q (q (w 0x13c430a802d0bca 0x27448385e9056e 0xe9c1e3886882ef 0x7cc1754525857a) (w 0x2fc110810b0bc2 0x149405c80d104a2 0x8bc1158287057a 0x44c3038111022e)) (q (w 0x1314277802d0bca 0x17a415b84f10c2a 0x2760bb809d120e 0xfb205fc26309d9) (w 0x274308411186f2 0x5de08182e0813b 0x184215bc4570855 0x9ac274442b920e))))) (q (q (q (q (w 0x10ac2f4852908c6 0x178433b87308a4b 0x10ac2f485290a4a 0x128a292c09d0bea) (w 0x128e25c84c106d2 0x17a4105825f05e9 0x149439e42f58856 0x178408582f48b8f)) (q (w 0xa1c21585e90b8e 0xb42f281130456 0x58430842f5822e 0x16820b0c5250c1a) (w 0x64c0c68223005e 0x59419583af04a6 0x2742fa825f0fd6 0x584295820b0b43))) (q (q (w 0x110c22486010bfa 0xbd42a885e10876 0x14aa0b0c5250c1a 0x168617a85250b42) (w 0x1c1e585991131 0x1e04e86050bda 0x14341f484870ea1 0x206c45f8479000e)) (q (w 0x17e422c85a10bfa 0x133c295820b02c2 0x46408b861109e2 0x185417a85510bc2) (w 0x1ed22ccc5250c1a 0x44c45f8405000e 0xd3c19e45a18232 0xfa41f7800701aa)))) (q (q (q (w 0x13fc23c84bb06f2 0x16842fe845f09e2 0x18042128423090e 0x13c410584cf0b32) (w 0x46408a86110a56 0x17e40898117045e 0x179417a85510bc2 0x183430a8161005a)) (q (w 0x10ac2f440078a4a 0x1e17a80070a4e 0xed41db836b009d 0x2742fa838f000e) (w 0x1e04e85f50196 0x245a016c25d0fc1 0x10f43ed404f871e 0x44e21e87d8813b))) (q (q (w 0x204208ac43d1075 0x10f42014117841e 0x58612c87b88233 0x3217ac1ab0e35) (w 0xa54420400d8722 0x223a215c007051a 0x113c46c45258036 0x1666098822e8aa3)) (q (w 0x16860ac805d02f1 0x3622e3c26309d1 0x2ec1d445e180da 0x17a618d85e58716) (w 0x6322e3c4630b8d 0x102418945ed88c2 0xc6c21044098072 0x20ca2fcc3f30beb))))))))) (q (q (q (q (q (q (q (q (w 0x2ec1d345fd8d4e 0x181622586308c03 0xf662be85a707b1 0x1b5a05bc0b71155) (w 0x145426e45a7879e 0x4400d801c8a2b 0xe32303c5d9002e 0x86c4a2438d8782)) (q (w 0x184614985028c1b 0x1ec20f5c0ff03d5 0x1c30f4615800e 0x19be00387128c3f) (w 0x14b2333c0070ccd 0x1c005452d800e 0x14c600385308017 0x14ca29ec0070a79))) (q (q (w 0x1c29c4533800e 0x15c600385708a73 0x15b22b9c0070ae5 0x1c29b456d800e) (w 0x15a600385688a6f 0x19d20cdc0070335 0x1c3fe4675800e 0x1c4e003887e8cef)) (q (w 0x1c2a2a9c0070aa5 0x1c420470b800e 0x1cf600388448e37 0x23da3a8c00710ad) (w 0x1c30547b1800e 0x182e05685a4800f 0x15c23dac0b9074d 0x4ac31047b98a72)))) (q (q (q (w 0xe042ee47d98d0e 0x7040db84ba8fb7 0x4d429c855c8fc3 0x15b42b1815a8ffb) (w 0x4400b85c49023 0xd0a40dc69b0036 0x4ac11748338a7a 0x13cc23d85529083)) (q (w 0x2116281850509ea 0x215e0c9802f0319 0x8ac11680250ff9 0x80e0cd8202804b) (w 0x166a3aac25b0ea9 0x1c923fec3cd0792 0x98c12a825102be 0x219616385208e4b))) (q (q (w 0x18aa1b1c25b06c5 0x55421c48698416 0x223e227886890ff 0x5f2455c04d0f11) (w 0x114421948d980d6 0x2406095817c91ef 0x14d2483c12b0bf9 0x11c41a38473041e)) (q (w 0x21a622288688a6b 0x14d2457c067115d 0xfba48bc52908ba 0x48c3d649238202) (w 0x11d4238817d067a 0x78c34d806b0702 0xd1c10786070c56 0x1eb648b86bb10d2))))) (q (q (q (q (w 0x21a648f838f1259 0x146a3d6c7ad0d4d 0x149c23b84730576 0x24b6457817c922f) (w 0x190a457c8af0c55 0x5f4497c12b04b2 0x18ac22081e3115e 0x78c496493b8f5a)) (q (w 0x24b631587ad0882 0x250609182a30471 0x86c40b88f1049d 0x24b410d8940902f) (w 0x78c457817c91e3 0x18ac3d6812b0882 0x1eb649d88f10c86 0x11dc457c38f09b9))) (q (q (w 0x24b610d88f188ea 0x93a3d6c20b0f59 0x5f40aa812b0eb2 0x115c358475982f6) (w 0x238c34d493b8f5a 0x11d4239893b1283 0x18aa49dc7ad0d62 0x10cc0aa81650eae)) (q (w 0x21da4a2c47508e6 0xc543bf48778ae6 0x252621c894784ae 0x1b40be892f0eb1) (w 0x78c31584510bfa 0xd1c3d686b10576 0x14d610585350876 0x241c32145fd896a)))) (q (q (q (w 0x48c36c8239081e 0x1b40bd817d02aa 0x78c447820b0c56 0xb9c23a847108e6) (w 0x24ec35d853505d2 0x17f43d686b1068e 0x103c377840c85cf 0x11d423881a105d3)) (q (w 0x11d423989408a6b 0x11dc1c384dc8bfb 0x113c4a246ef88ea 0x17f435d862b03c6) (w 0x11cc23b87828bfb 0xc48086428eb3 0x1b434d86a703c6 0x17f4228843b0c56))) (q (q (w 0x2ec4194783873a 0xd5418586c307a6 0x1544a183a50752 0x1bbc4268749007a) (w 0x190c18a87890436 0x5f40aa812b0872 0x11cc036885d02f6 0x19cc23a8467068e)) (q (w 0x1e0c346862b03c6 0x17f422886a70876 0x41410685d88bfb 0x11d423987ec8f07) (w 0x1fb608182de8f5b 0x17f4447c4590f59 0x19643c1869a8bfb 0x78c170878385ce)))))) (q (q (q (q (q (w 0x1afa483c2e70cb2 0xb9c32c892f8522 0x2506081869a9277 0x19640f1893b05c2) (w 0x4fc2c6493b85ce 0x251610d824e8b1b 0x1bbc4a5c0b90f85 0x1ac412d821b04a6)) (q (w 0x24ec321868d0bfa 0x1bb42c68190929f 0x94c062825b0436 0x24ec321825b0436) (w 0x86c0c0458d929e 0x190c4a7858d030e 0x32c12a41819276 0xb0436541878552))) (q (q (w 0x1bb61e787728b1b 0x24ee10a82170cdd 0x9b24a7c3bd0d19 0x255612a89538436) (w 0x255e10d892f0c85 0x95a4acc2e70cb2 0x36c4ac82a90172 0x40c03682e105be)) (q (w 0x19640c0862b03c6 0xc6c3d9418185ce 0x6060c0869a8f67 0x12d423984770e59) (w 0x1b4480472d8302 0x24060f1825d0c86 0x1174353862b0876 0xb0438449598302)))) (q (q (q (w 0xc6c12a82a9079e 0x17f4358872d0d86 0x1b0c18d83cf0efe 0x1a6c2fe86b10e5a) (w 0x24043fa495992b2 0x1a9c25a862b0876 0x2564346818108ba 0x5f23fac18108c6)) (q (w 0x86c457490180da 0x11dc35f82910c86 0x19640f182db08ea 0x254c12b48af85ce) (w 0x22bc15481870196 0xb7a3fac2e70fea 0x1fd40c481870f06 0xb9c32c818103c6))) (q (q (w 0x6260918900830f 0x95c154894105bd 0x1ac40f186ef1296 0x19640c3868d0bfa) (w 0x25436b478385ce 0x18421385330a16 0xc2418d833902ea 0xab4353856d0826)) (q (w 0x4a409581250556 0x8ac11682db0246 0x18ac10d8643125e 0x19cc23a847108ce) (w 0x1ac40c0843b03c6 0x1b0c17386590bfa 0x84c0c3868d0e5a 0x1e0c4ab89070f06))))) (q (q (q (q (w 0xfba0bac2e70cb2 0x17640c0c381020a 0xb9c32c869b041a 0xb6e02b832e830f) (w 0x5540f184470ead 0x18ac2fe81750d62 0x13c42804175830e 0x11c423984b8830f)) (q (w 0x142e29482e782ea 0x1592173c52305cd 0x4422fec7e50a72 0x1a3408184bb079e) (w 0x11c4239842d0d36 0x1b0c285865902ea 0x1e0e12e872d85ce 0x12ec1bc86ed0d85))) (q (q (w 0x11c4239817505ce 0x8aa173c50b0cb2 0x98c31586ed8256 0x1a341c784dd0426) (w 0x1e0c321829105ce 0x196435f872d08ee 0x14d2173c50b08ea 0xb9c353878304c6)) (q (w 0x115c173c69b0e5a 0x18ac1bc884c8a17 0x11cc23184bd0636 0xb9c21d817508e2) (w 0x142c35884eb129e 0x18aa396c5290a17 0x1b2a3c1c2e708c6 0xc3420247f5899a)))) (q (q (q (w 0x243432c48af825a 0x148c361869b0e5a 0x84c115450b8a16 0xa44095838f09ba) (w 0x11d423b80030c86 0x1a6c3c1872d0cb2 0xb9c22e86a70d7e 0x984285c50b0d1a)) (q (w 0x14641e387728e5b 0x5d423884bd06f2 0x142c270872d0cb2 0x146634d82e708e6) (w 0x1be434688b110d1 0xde427283470206 0x142c2708473097a 0x1cb432c817508e2))) (q (q (w 0x1a6c28c82e708ae 0x142e028832e85cf 0xfa228cc2870e01 0x1be633984671132) (w 0x113c396c06d1079 0x11cc3d6862b0862 0x1dce17386bb08ea 0x8c23c1c3cf11b9)) (q (w 0xc341ff8533014a 0x146628c82ea8f5b 0x5d412f883d821e 0x10ac3d648dd8576) (w 0x4640be81570df2 0x119c09587410616 0xc7c036833d0ce6 0x196448b86c3109a))))))) (q (q (q (q (q (q (w 0x46617386bb0886 0x190c08c85350d4d 0xe1446e862b010e 0xde43b986b1068e) (w 0x11c423981750976 0x1a6c35f89170d86 0x96440b41198cb2 0xaec46e81190a6b)) (q (w 0x12ec1bc83850ee6 0x11c41a381a508e6 0x1afc48b86c302ea 0x26426741198cb2) (w 0x14cc052821701b2 0x8b21a3c33d061a 0x29410b810f0efa 0x19403485330bb2))) (q (q (w 0x19cc18f86f9068e 0xfcc45f84f102ea 0x1be21a3c6c30d62 0xcec02f87e50ac6) (w 0x1ac41f988bf068e 0x17621a3c6c30576 0x97c1a38381107a 0x1b0c0b881750576)) (q (w 0x24b434643478876 0x176617386bb0f06 0x4ce20281330801 0xd1c32182650bb1) (w 0x116422f86b10d4e 0x1a6c48b86c30d7e 0xa3414a866e868f 0x8bc115801f014a)))) (q (q (q (w 0x684091814d02f2 0x190c315867308ce 0x100605288328343 0x104a2ecc21311e1) (w 0xc2434685d90342 0x11c4426833d0636 0x686315806d08ea 0x14dc44b848b0a19)) (q (w 0x13fc23f85af0b62 0x19cc233828d052a 0x6841be870109e2 0x245c36186bf0c86) (w 0x105c23283f90d36 0x6861a382e70876 0x1c6c2ecc2150455 0x1654192442b8856))) (q (q (w 0xc2c1e78899008a 0x234c426884f01b6 0x10ac1c0810105de 0x4ac0be882b05ea) (w 0x68435884510d4e 0x13c433984670c86 0x245c36186bf0876 0xd1c315806d0d36)) (q (w 0x14d20d0c6590232 0x196420b81a50576 0x94437787b4834b 0x1b4c15482590436) (w 0x1ac42288003079e 0xd1c31581a1034a 0x245c36186bf0232 0x143208cc6590d36))))) (q (q (q (q (w 0x14820d0c3d10912 0x11dc14882dd0552 0x40c1f741a588e6 0xd1e0138750864b) (w 0x11cc25d83790649 0x10ae08c817508e2 0xfcc17a88c71089 0x19cc233845f0d4e)) (q (w 0xb8416e81cb0886 0x40c17386bb0522 0xf1c0d245358232 0x23020d2c10307da) (w 0x11de154847308ee 0x165629e8593061d 0x1a3418d80bd0672 0x2540d2837d08ee))) (q (q (w 0xfe43c980db01ba 0x14d4315846500da 0x40c339829105ba 0x1aec08c8443082e) (w 0x24b432141a585ce 0x1d6437786ca88cb 0x190c232868d0436 0xb4c295842b034a)) (q (w 0x1cb20d2c2e70232 0x11cc25d843106f2 0x113c0ba847508e2 0x80a215c2e70d76) (w 0x72411581e9042a 0x1d0409582e105ba 0x119603684670522 0x25240aa84810e79)))) (q (q (q (w 0x2f410d82cf0eb2 0x1a9c23286430006 0x37404a842b08a2 0x18ac227806d01b6) (w 0x141c0d286b1111e 0x11d423981030a56 0x1aec08c82d30ce6 0xbd43dc41a585ce)) (q (w 0xe241e983a485cf 0x14dc2d7442b8636 0x49c0f4817c88cb 0x6960d2869a824f) (w 0xe4411180c10f3d 0x564191809c88cf 0xde41f7869a88eb 0x11c423984bd1282))) (q (q (w 0x46608c81a502ea 0x19402f85310aed 0x46435f417583de 0x696155886e8233) (w 0x11c605d80bd0a79 0x14ca17ec10305f9 0xaac2b84473863a 0x5542134477855a)) (q (w 0x14d626184228903 0x108a315c3c90685 0x362321c1cf03a6 0x5f232cc05d017a) (w 0xc8c1d446738052 0x22ca191c4710a7a 0x11f4280468d86b6 0x5f40e4815c88fb)))))) (q (q (q (q (q (w 0x11c0bc469b82f2 0x11e05e805d0752 0x195a353c4f50a01 0x1ac6234846f11a2) (w 0x66e14c819b0b05 0x1fa210cc5390431 0x8c214cc805054a 0xaba097c28f025e)) (q (w 0xa4c23e45838b16 0x162e14586a688fb 0x133a353c9370ad9 0x8c33946bb84ea) (w 0x19ce0b684348047 0xacc15c811d034d 0xace08c825104a6 0x133a2a0c0210a81))) (q (q (w 0x1a6a237c46f08da 0x13dc1a146bf8ac2 0x1bbe0d7817c8d87 0x144202cc07d00b1) (w 0x1f8a37cc4f904e2 0x1762396c4510922 0xcc49c45d9851a 0x47c08e824e8eb3)) (q (w 0x1df6248851a8ee7 0x23da3cfc34f08fd 0x10323d6c3f50922 0x69a3dac3f508a2) (w 0x46415f41a78232 0x172608c85c8857f 0x1cea390c1190e41 0x4643b4473b8232)))) (q (q (q (w 0xa6e08c829a8ed3 0x1ce214ec1190539 0x4643dd47398232 0x58608c81608f77) (w 0xb1a37bc1190ded 0x4643e842c78232 0x4608c80108fa3 0x5a0fbc11903ed)) (q (w 0x46400d40178232 0x1f7e08c87de8037 0x220a3f4c1191121 0x4643bd48058232) (w 0x1ef608c87bc8ef7 0x7ca40bc11911a9 0x46425f41f38232 0x149608c8524897f))) (q (q (w 0x2192392c1190e49 0x19c435e41198232 0x185c3d68602907b 0x174a2ffc11d0bfe) (w 0x31c12a48458022 0x220e04b84ce90cb 0x223e0e881cf0fcd 0x140214bc537052d)) (q (w 0x42c4034891898e 0x6c00b8844900f 0x117c09e893e908b 0x47c08d823c9133) (w 0x117c09e89309183 0xafc0f982ea91ab 0x4400d85a483e7 0x23c60b987e491bb))))) (q (q (q (q (w 0x8aa47bc2910a09 0xa3c2b84907898e 0x241c28149178512 0x1b84499809c925b) (w 0x24c607181a6925f 0x69a3aac1410ea9 0x1f92162c2cb058a 0x24e62b0893787e6)) (q (w 0x206a25ec4990979 0x5c46e494187c6 0x136422c86629297 0x86c49a494f926a) (w 0x7ce07181f292a7 0x1ea4abc4d9049d 0xafc07682eb0412 0x58c432407b83e6))) (q (q (w 0x30406385c48413 0x256e0d582e092b3 0x8aa246c1d30919 0x1d2c0d3495d8366) (w 0x24d4301474b858a 0x6c409a4603823e 0x19ea4afc22f045a 0x10d24b0c0c70182)) (q (w 0x258e22d88819102 0x74c14bc1b5052d 0x259e15f86fa92cb 0x69c10088ab0325) (w 0x1b6433181df06da 0x88426c825508b6 0x116c27448ab84a6 0x1b441b0807a92d3)))) (q (q (q (w 0x125421943618546 0x69c39a82c8892b 0x1b4603788148593 0x1b4240ac5330ff9) (w 0x2ac2e241ff83fe 0x25ae08085de8da3 0x14824b6c0ff0db5 0x22543e8496f8942)) (q (w 0x22560b288aa8fa3 0x1c924b1c16512c5 0xe8c2124971858a 0x30406385b492e7) (w 0x1196232847e92eb 0x258a4bbc2cb04ad 0x98c4b44963818e 0x25e609d82c492d3))) (q (q (w 0x25ee08d811d0319 0x8b4117828f0269 0x125624a81a692fb 0xb1412b84d90442) (w 0x9c40d8819a92ff 0x26061c0833a8363 0x22a44ac2631129 0x4043a649838212)) (q (w 0x26160ee82548e9b 0x69a36ac0e10da9 0x112c34a4987850a 0x181435649898c46) (w 0x95c0b589868c0b 0x262e07e82f0930f 0x19524c6c2bb0ee5 0x124c407498f8886)))))))) (q (q (q (q (q (q (q (w 0xb144c349918922 0x1e9e0fd87a6930f 0x8ba201c4410805 0x6dc2074993842e) (w 0xb1407d499585d2 0x239622888e4932f 0x1c1202ec05d01b5 0x5ac4bb49998206)) (q (w 0x127624e824c92ef 0xd8a030c06102f5 0x96c4a943638436 0x21a61de886892a7) (w 0x1c82164c7690591 0x9941b048c19182 0xa66161829886c3 0x1ea0f9c10b03e5))) (q (q (w 0x10fc2fc407b8216 0x7fe08481fe8bf3 0xa621b0c10b06c1 0x1ebc47742998a4e) (w 0x26761b284309337 0x95a4cfc0ff1225 0x1f4c3a549a189aa 0x4a4117474b858a)) (q (w 0x268e3e186b68fa7 0xb461f182d112dd 0x25be31184450d2d 0x269622784490c49) (w 0x18c23b0c2d50ec1 0x136412849a7889e 0x1ab421e86b69353 0x1a8e22186a29357)))) (q (q (q (w 0x121c12b82a90a25 0x2e421a843709b2 0xf3c38483a7062a 0x26be06385ba935b) (w 0x1a8a4d8c4430c7d 0x124421946a38892 0x26ce08e81210c2e 0x1a3c5c3910f15)) (q (w 0x4be09782310262 0x214a4dac10f0e71 0x20c07d49b783ca 0x3ec1b380909373) (w 0x180c45549bb8106 0x180e0b2841704c6 0x69a455c95104ad 0x1b644a341d783ae))) (q (q (w 0x14341548487086e 0xf3c4d684c50582 0xc1c1818662928f 0x166418686ea92a3) (w 0x11644a345998262 0x85411646eb82ca 0x26f605685d2935b 0x256e147895b0461)) (q (w 0xc024dfc1ed02f9 0xc441a480170036 0x27060b289468693 0x24124e1c10305b9) (w 0xd6c43549c581a2 0xd6e1d583f70cea 0x1afa33ac31506ed 0x35419e46bf8a62))))) (q (q (q (q (w 0x271e2c7830e90d7 0x1724e4c34b0671 0x2f4417405d817a 0xe9c0e982c0905f) (w 0x1c2a160c35b07ee 0xd6e17082dd0556 0x2321fbc2230b75 0xc4c4e5c0350062)) (q (w 0x273e15f85c8939b 0x48421c836b0f11 0xe924e8c015023a 0xf9407d49d38992) (w 0x5f24eac0811376 0x176a4ebc12b089a 0x23b412749d980d2 0x276e0e4871a91db))) (q (q (w 0x22ba4eec0691301 0xb0c48848af889a 0x13ae13084ea93bf 0x3ea4f0c3870d95) (w 0x11c29c49e380a2 0x85410b80270e16 0x1bb43048231099a 0x1826225812b1096)) (q (w 0x1d9a035c06b137d 0x7ec0d347678636 0x27960b6824e937f 0x1e4a4f3c06308e1) (w 0x123428649e980c6 0x27560fd89d4891b 0xb024f5c37d0685 0x17e435749ed803e)))) (q (q (q (w 0x74446646af88d6 0x1abc2fc87dd0afa 0x29c052853c8d5f 0x192405a8360919b) (w 0x10821b0c6170cbe 0x14e21cfc4c9073e 0x24cc21249ef8f26 0x3044d7439f873e)) (q (w 0x82616282089267 0x1ada4d7c4490ca5 0x31c12b49f18886 0x2216032888493e7) (w 0x18024fac0270671 0x17a42fe46018716 0x8242dd45fd8636 0x10c43cb84328413))) (q (q (w 0x27de0b689f28f2f 0x25160b2825b1289 0x15d60f785370ae9 0x36a4fcc37d0675) (w 0x1cac0d349fb8206 0x134427d88790862 0x149c24888170a36 0x96c0c6472b857a)) (q (w 0x1a94095884a93fb 0x27fe22b870e9097 0x912500c0990ced 0x124c3f14a03820a) (w 0x281619783ba8fc7 0x24f2503c0b90e41 0x1b82236c46d08d6 0x274a49ec46b0882)))))) (q (q (q (q (q (w 0x69a4e9c8cb06aa 0x118c05f4a09840e 0xebc3d787889417 0x10cc21a82530926) (w 0x22a6454833a8f5f 0x48426e4a0d81b6 0x15c12b4a0f823e 0x1d040e4817c9423)) (q (w 0xba2509c12b00da 0xcba0dfc40f037e 0x10c2174c365002e 0xc0224dc49b064e) (w 0x35a50ac0cd018a 0x216a010c0db0042 0x285e081885b83d2 0x286613987fb0ad9))) (q (q (w 0x286e39680570f59 0x36c01f80410849 0x1d4406e403f822a 0x1014186833501b6) (w 0x287622483f3007e 0x1dc250fc4530821 0x29c1174a21890e 0x13ae29484ea9447)) (q (w 0x912512c2bb11d9 0x28c460424581fe 0x289e06d80dd0172 0x215c514c2010589) (w 0x47409084349457 0x28be1ee8844945b 0x2202518c20b12f5 0x2206090811d002a)))) (q (q (q (w 0x103a140c28107ad 0x283a090c1210236 0xd642a94a0f89de 0xdbc1ba86f29467) (w 0x110c19d437581f6 0x230e1e388c28de7 0x147c26984971409 0xd941974a058a3a)) (q (w 0x46c08f8808946b 0x22e645c85e69013 0x179a51bc2a905f9 0xa4445c48099012) (w 0x22e608d811f050e 0x95a51cc0cb1285 0x1bfa51dc0cb0576 0x1c1405c85e304be))) (q (q (w 0x32c3a54a3d81ae 0x4461e38110947f 0x372520c3bd0735 0x14c2521c0db068e) (w 0xfcc01f8531814a 0xfcc32188ba948b 0x291e38386ec9177 0x17f6032805f0bf9)) (q (w 0x292630b893312e1 0x29221b0c10306c1 0x1b1c324813f0272 0x40c151865e9493) (w 0x281c06d42a38d42 0x8dc151861700da 0x94a119c6310466 0x86c11d42379266))))) (q (q (q (q (w 0x1f8a151c0b504ba 0x70425147e3864e 0xa8a251c19d036e 0x1b1c3248a490466) (w 0xa8e275865e8467 0x24b2204c4090735 0x29263648a078522 0xa8e36381230546)) (q (w 0x1d9a525c1231491 0x292c32f4a4d888e 0x128c4c884b89497 0x1cea527c1c1036e) (w 0x185c2948a4f09ca 0x292c113814f036e 0x98429487a489cb 0xa8c52584e50f4b))) (q (q (w 0x25e412742a38d8e 0x1b5211bc617046e 0x13960ff85bb015a 0x1b1c151875f0b8d) (w 0x1d7e1c78a408dab 0x208242bc8571265 0xdc52048218186 0x203a4bcc38f0072)) (q (w 0x25e4410804f07be 0x58c109823692f3 0x1e8c14885bb0456 0x24cc09182630d92) (w 0x290614886c8846f 0x133412781651345 0x2e4520822b0426 0x4ec13182c50e4a)))) (q (q (q (w 0x185c4bc8693046e 0x8cc15186d50246 0xca447542338d8e 0xe5c05685bb101e) (w 0x1f8c1a44237806e 0xe441042a393e2 0x1b5611b838f0736 0x12ec25b886d0a55)) (q (w 0xdb41b883b8896f 0xcdc43383e886e3 0x12dc1b885248e4b 0x137c177872506f2) (w 0x1024151840b0612 0xe3c1cd86d50466 0xce2151c6a1046e 0x26442184409914e))) (q (q (w 0xa8e1ca82a28817 0xfd42058327101d 0xf6c1f4440b93e2 0x15cc2a985ad06fa) (w 0x5e448081c9035a 0x129433a43db80da 0x177c19d80830962 0x35408083e70af2)) (q (w 0xa0c1f740d5878e 0xd4434086c101aa 0x20c15f80fa81ab 0xfac2ef80fd07be) (w 0x197c10580d511a6 0x50432488f7045e 0x203c1a883db0c62 0x141427984f5050e))))))) (q (q (q (q (q (q (w 0x70436484ff0ec6 0x1a04360861708f2 0x1a84205839d0246 0x60c4dd40d58466) (w 0x1ec15f820f101e 0x40408185df0cbe 0x3ca03dc61701fa 0x3ac15f880f010a)) (q (w 0x40c03d865f053a 0x36a03dc61701fa 0x1f94075c05f0086 0x74424785bf0ace) (w 0xeec18a84250842 0x1ec1f583c7080e 0xe3c0b88143027a 0x128c171826c80f7))) (q (q (w 0x95c12982c5028e 0x18c4036817902aa 0x13641f886b700f6 0x185c06a840d0f6a) (w 0x8dc20584df0246 0x1ee11986a10546 0xf7c04182bb01f5 0x40c2ef865f101e)) (q (w 0x35635080fd0202 0x36c01380950b29 0x1b438285a10672 0x117c1dd8631062a) (w 0xfbc1f5837d078e 0xfe41c781230d02 0x35403d843b0d42 0x8de0368a0c81ab)))) (q (q (q (w 0x1ec22880d50d6d 0xe74001407b8196 0x1c6c080875c81ab 0x24b44808a13051a) (w 0x6a436486c11492 0x48c06a8649029e 0x1ec30286310d5a 0x221a06ac6a10466)) (q (w 0xa0e35686b71356 0x253c49a832b07ed 0x197c520822a8547 0x273c09d82a285c7) (w 0xa8e12f86170196 0x1f941edc33107dd 0x19241178a450ac2 0xc3434082130436))) (q (q (w 0xeea1fbc3f3007e 0x109418a83311162 0xe3c1fb825302aa 0xcc61f9825f02e2) (w 0x89c2ef84e502a5 0xcc407e83610202 0x54e33f86ad0246 0xafc11086fb034d)) (q (w 0x185c0a9813b0566 0x1adc14180cb04be 0x54e35081230546 0x19da151c33507dd) (w 0xa8c06e80db012a 0xa0c1f9803f061a 0x40c35686810d6e 0x254c52486488507))))) (q (q (q (q (w 0x197c08180db0172 0xe7414182a30d42 0x54c32f81030246 0x1ec06a867f0d42) (w 0x20844a942a38466 0xa8c2024331827e 0xcc432482e30996 0x48c0a9865f0506)) (q (w 0x19fc35686a1073a 0x1ee119807b01aa 0x3560da81af05c1 0x54e4998143134d) (w 0x97c0b2820b10ad 0x10ec0a986051356 0x177c403858082a7 0xa0e05c80db00ce))) (q (q (w 0x1a84045874d0bbd 0xa0c07e80ed01de 0x2e4318814f036e 0x177c0fb81e0829f) (w 0x69c3a6816b093e 0x38c07786a1101e 0xafc05c810b01da 0x4ec0a740ef8c2e)) (q (w 0x71c0d3814f8292 0x14e4076857101c6 0x185c00f8033006e 0x35c07e86810d82) (w 0x8c414a8215042e 0x13341d4804100b6 0x36409186c9045e 0x24cc34986490172)))) (q (q (q (w 0xbc0a7404185a6 0x168435b414f8066 0x97c0f940ef81de 0x15b429980ef0c62) (w 0xa340a781a7038e 0x3b4071892d052a 0x29c49980330216 0x54c02080a3014a)) (q (w 0x48c34086c10c2e 0xce32482d30d92 0x1b24020c1231259 0xcc077c2870c92) (w 0xce03d82331086 0x97c105810b0a5d 0x6f44b3829c829f 0x53e30b825f029e))) (q (q (w 0xd9c1f5808d12d5 0x69c04280fb078e 0x3b4350880f01c6 0xafc0a6802f006e) (w 0xfaa01bc7590c2e 0xdfc3c984710c56 0x177c033874d0202 0x1a8440783511092)) (q (w 0x6dc08586810d82 0x1d64077810b006e 0x1a4c324814f0c62 0x96415d86ce806f) (w 0xce03d8033006e 0x96c30b80af0411 0x185c4998720806f 0x4fc324803704b6)))))) (q (q (q (q (q (w 0x18c450386490272 0xde32f86c90246 0x112c14886091201 0x53e38386c881df) (w 0x240416c806d1485 0x101402380ef029e 0x48c34080370896 0x197c03d86930d92)) (q (w 0x133426582330066 0x16bc3fd8536806f 0x197c36486c108fe 0x1ffa023c0370066) (w 0x794023834f069a 0x113c019865f0312 0x7a448040478466 0x48c227804701df))) (q (q (w 0x11e11980330cbe 0x18c40a08a070c91 0x48c01b86ad008e 0xde019865f0d92) (w 0x15ac05d809701ad 0x11e0f282d90ada 0x18c4023844f0311 0xa2c32480b50c1a)) (q (w 0x140446882870526 0x1b2436084c7006e 0xcc32f807b0d26 0x269c48040378466) (w 0x27a023c1230c62 0x96c09f877b1266 0x86c30b8047012f 0x48c01b89290c92)))) (q (q (q (w 0x8cc019865f0d92 0x53e2278900808f 0x3ac0ae8a430ecd 0x15a42b0806d02f2) (w 0x183431889a703ca 0x1b04143828b05b2 0x24a432480b50d02 0x197c3648123006e)) (q (w 0x8cc03d86930066 0x1bca0a9c047035e 0xfcc50e85fd0636 0x2514356867f0d6e) (w 0x192434086310282 0x1b2409180371252 0x1ec34980330cbe 0x21cc06d415d8466))) (q (q (w 0x574227806d02f2 0xdc49486490436 0xcc32f86c90246 0xb74154815d8466) (w 0x54e0a980330cbe 0x25e10d8617012d 0x197c0a981030d41 0x261c35b41538066)) (q (w 0x140427784c50d96 0x57410d861705b2 0x192430b874b078e 0x1b2409180371252) (w 0x4240a9807b0d26 0x11c31881ed0bbe 0x1fca023c0330cbe 0x52c03dc6ad0c0a))))) (q (q (q (q (w 0x51c03d415d8246 0xb14023407b8246 0x185c0ae893300f6 0x48c01b89290c92) (w 0x197c0a982330d92 0xa1c28240478066 0x25c0a986c9008e 0x48c01b89290c92)) (q (w 0xce019865f0d92 0x287a01bc34b061d 0x82c0c6404787ea 0x6ac118407b84ca) (w 0x225c2b84097835a 0xef431c4153936e 0x33406285d282bb 0x6be19588ea8313))) (q (q (w 0xa620dbc7c711c5 0x121c45941bd87c2 0x7ce130864483db 0x8263dd81f90539) (w 0x14a42f3873b0216 0x6f20f9c1f30c8a 0x2112119c6490bce 0x10ec4d882838fc6)) (q (w 0xa8e08080dc8533 0x1d0a14cc2990d05 0x114414142e388f2 0xcc61a4840c8507) (w 0xc541dc85e71429 0x1b418482990672 0x19402f8532866b 0x1cb450d878886c3)))) (q (q (q (w 0xc9619286328753 0x17321fbc5270f95 0x18ec1bc83831246 0xe3c1d94405908a) (w 0x101e1b283b3877a 0x1f8a205c3df1089 0x1234288449f88a2 0x128e0848a3e891b)) (q (w 0xf461e8837b07d1 0x9c427f89651165 0x40c27886d30e02 0x12de19488448963) (w 0x139611180c504a5 0x1ca2292c75d0b99 0xf1c297c4df03e6 0x2cc4de45798c76))) (q (q (w 0xd415885248b03 0x40c42280e90062 0x137c0f986330c76 0x247c2c0838f0736) (w 0x26c18142b18af2 0x14961d9891f009e 0x14bc1e3891f0b01 0x150c027452f8c76)) (q (w 0x102c2f383b3123e 0xe3c297839b0622 0x39c1c942b18562 0xee425b832e81cf) (w 0x117c25d818906e2 0x191c3a18479041a 0xcd417786190b9a 0x191414c82830622)))))))))) (q (q (q (w 0x18ec20283090562 0x40c0a983ea8507 0x69c319861904de 0x764103820f041a) (w 0xd408489cd0126 0xbbc18985cd0062 0xc242f386410c6a 0x1c043a181b508f6)) (q (w 0x101414186470c7a 0x1914205863b0532 0xc61c7839b0562 0xaba01ac4b107d5) (w 0x74c37c85530526 0x162427885111166 0x12dc1dc40938b2e 0xc42c0840b0192))) (w 0x174c09d803a8063 0x1e8c0ff80770b02 0xee2f384a30196 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,2150098844208105591415719610859524),(4,84030527453283572114432018),(5,1805979735667294212),(6,125358822563987),(8,1687685),(11,1687687),(13,1687699),(14,657604719426961424),(16,2147663877),(17,468412297619251205),(18,2028404386586195586886435954900998),(21,1121523314164293729),(22,136901949825159),(24,972895729092649012),(25,17047003262),(26,4686036002956274024500),(27,1459221260285812740),(29,549710364437447546118886981684),(31,36573843430036157654892551),(32,90718098391093),(35,1121523316177797284),(39,136904097587350),(44,7305658333200229924999),(46,47831507533831),(48,468400752277372935),(53,468410098126192657),(60,140203706269883),(61,8560158544446459527332),(73,2576175536713586101950408737439805),(75,29140346839060),(78,544992186539229222),(79,101166815191190),(91,896315842521899142),(95,136904768684201),(105,3837359668177857462295),(106,59927746158624),(115,968376736168444051),(116,1026939476390346884),(117,2617507847),(119,468410098394669092),(136,122609573044256),(137,544996034964398118),(138,544992186538844167),(139,140200686092433),(140,9408965508355497230498),(144,129757943210147),(147,3837377666631099293704),(151,2150185501824687082370019671310342),(153,722988418740655753939327975428),(154,10773348923201055662084),(155,13429792702690895691820),(166,810742502202318980),(167,66523675041828),(168,68915560935102388437680260),(173,1324083581899038726),(174,1121515616307167284),(176,1153027619626959008),(183,1035923583082487942),(185,468430992672219143),(186,163422896224259110650398244873),(187,53330676514864),(192,6510092305),(195,69827377856572),(196,968372886065676340),(197,14563614787),(205,37480611406061045989883948),(208,572024229798355023),(210,69826370871355),(211,102266259734690),(215,127008090284167),(216,37480611406062145702838309),(219,633902378322665666335762530401),(221,1153052362061512877),(222,140202162528418),(223,71335183677961894102368397),(226,8707709976289488437393),(235,860289795288826018),(237,101167217893526),(245,35738154803217),(246,131400163369054),(249,106114952658996),(251,869296994543485073),(257,4649056922773817245740),(260,9445602261634322284704),(264,124258908332187),(268,19949416080169151068422148),(281,968380034837364788),(283,67103316034376716024881184),(290,35738154770449),(293,55528894308390),(294,1071984270167023791),(313,68723839180832),(315,122060220809414),(320,262472306053458114634320543810),(322,1126004373065261234),(331,32947139582506186584784942),(332,968372884052189236),(333,869298644079460514),(334,106115557081250),(337,53327656263688),(345,869295895099048086),(347,140204444541154),(351,106115691282594),(352,38387158331941711203450884),(354,12819202210),(355,140200551743650),(356,1148517422460141730),(360,140204511453359),(365,126457663250599),(369,15905841277),(371,170158797841034064484128716721079984373764),(372,15436751047),(375,57181114761233),(378,563007134804353069),(379,80273342496835),(382,563003284097843253),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(391,1459221259950268420),(393,15302434948),(401,123616465476733269268643844),(402,864790091011850292),(406,140754200363189),(407,126457663250566),(408,1062977070778040526),(417,15053020595190753755202),(418,932334193106534532),(419,2545947948336170573830),(420,15369617605),(429,122106193731489567527477280),(430,38387453479846891496267846),(432,218257487446025),(433,12148088965),(442,77077212323189069018562710),(447,53331481591825),(454,1801492083522560018),(463,60814736648292622923026492487753121862),(468,1148544913942167758),(472,14966907031),(473,136904097587398),(481,468430992873758767),(488,8523620431),(492,311992929976338370547801489474),(493,53331079241760),(507,1148555359436914881),(510,14899929286),(512,2150158270771006118239077111218180),(513,486445391383175204),(514,14027227188),(515,1121518367436054735),(516,67103316034402006403153928),(517,122609976377396),(532,131407277514886),(533,69825901322327),(534,136904768676024),(562,32947139744644019507281964),(563,147),(566,66527634972742),(567,7181320242),(568,1842020080779714564),(569,14647106646730057334788),(570,4464575992130506661895),(571,14905541226988472623148),(574,563017030409134125),(575,1639370194458083372),(576,752161617890566214),(578,15906668716),(582,13503588686185123004494),(583,1648386740299874350),(586,70126220951326327857004706),(589,9408884439714182652111),(590,1148545463832322223),(591,127008962699471),(593,999917326320287889),(606,9445881513400602067119),(607,1148517422661386385),(626,118209849376915),(627,1153058409308528856),(629,16711876801),(638,17047707834),(644,4685972948162437439538),(645,126457663250575),(650,9482775003198496850098),(651,17249034431),(652,58337681387912966507061373),(658,9187478466033005797508),(662,1751936540138848260),(664,14499438108649581494276),(665,1787965337157812228),(666,554003234286264358),(667,1751958533056086060),(668,1823994134176776196),(669,572025876515348512),(670,1842008532686258180),(671,7748447747163028619411),(672,468396903785209861),(674,3252501),(676,3318037),(677,3350805),(678,2662705),(679,3252503),(680,126455112474729),(681,262470492037476332793191841836),(682,2875675),(683,3350817),(685,3252517),(687,3350821),(689,3252519),(691,3350823),(692,1769972931565568044),(693,1787960941393371154),(694,1783483730447679532),(695,14352044320389790793794),(696,1819512527466643500),(697,1842030525603495980),(698,32038674262801896899411984),(700,136904164409396),(701,3350833),(702,14499618272979467206722),(703,14794766178158820032578),(705,1842007436194955310),(707,6510190624),(709,68726725025851),(710,572013783833829438),(712,3318085),(715,14942340130748496445506),(716,468429890140667909),(717,14610298737421724516418),(718,1751969531729395758),(719,3318111),(720,468430988847120391),(721,80273342496875),(722,756685010740740136),(723,572013784035155990),(724,1026900988382969956),(725,864771401797632064),(730,80273342496892),(733,1143994578694602878),(736,963850593599782998),(737,1035908187637710950),(738,80273342496864),(739,17181909161),(740,1040435979876663446),(744,490949539357368390),(745,810728206269186100),(748,68723436593188),(752,2751643668),(754,5839044627),(756,6912925715),(758,75264081708555524902273188),(759,8449626707037906772028),(760,1148545463832068262),(761,69218973049173059629457468),(762,495453140528414807),(764,60480052568151),(766,31435871780660139377623049),(767,89618654216292),(768,6308945939),(769,1121523315170943126),(771,13825605648),(773,756686660008181800),(776,68727664549933),(778,314470321470415540720478142508),(783,2150098844208105591415721020260358),(795,68915560935102388437680265),(801,468430992672546863),(806,16644685944),(812,47831507435527),(817,1044962122311188649),(819,17282012711237326575327518455906025508),(821,1035926876180766772),(823,2150190453584585897409895756611588),(824,1024107),(825,1044962122311188615),(827,3173137230899041058820),(829,1116972980930379896),(831,1144039658134380649),(838,572025878461669447),(845,88859885123832280323784710),(849,126459139006569),(851,32040297616812779986280454),(855,4665266200863350616088533407465538),(856,105561505751093),(861,441397847553171506),(863,2109623158496576760461501847879684),(865,123315119627687931564097602),(869,56631157776466),(870,101167217877125),(872,815233455163998304),(873,69827377741886),(875,56631157776406),(876,1071984270166614182),(877,2147663889),(878,51682885394454),(879,846776246486589580),(880,495453140528439366),(881,118761685811348),(882,140200081932438),(883,140200082030742),(884,140204444549304),(885,1040424431178752087),(886,454896551270432809),(887,4021858607171692167176),(888,1148549309102653602),(890,103366442524819),(891,105015844151461),(892,69825297096763),(894,69825498669118),(895,12349366422),(896,8523849788),(897,69827377504309),(898,2751725588),(900,572010484829143110),(901,14905446628855839596585),(902,9371909852130196578344),(903,140204444549336),(904,16779067539),(905,21103644601263457654040081686669410348),(906,4058752127208035762198),(907,130300517498940),(908,631416522428970897253002395718),(909,32038895664264827462058000),(910,101167217803412),(911,468429891080462377),(913,1040437078246555688),(915,6510329921),(917,1148545463832027298),(918,140203236565190),(919,436893149622231072),(920,140754200363223),(921,562985691106377760),(922,1148555905367113890),(923,9445804950007846592688),(924,9445602261634255175840),(925,1153027619828400290),(926,2435204416456364179460),(927,10133700616),(928,454892702174330888),(929,8523849836),(930,14429986997),(931,53330676187144),(932,55530035380265),(933,8191129076934129139857),(935,68727664648261),(936,2435204417556077133828),(937,125352648056937),(938,125906699329705),(939,57177826205734),(941,136901345706132),(943,136903627669652),(944,4538191810746502094868),(946,563007134804615245),(948,103915996954786),(949,9445881511203122577584),(950,141303955308668),(951,136901815607429),(952,572025879535558743),(953,12752191651),(954,136901815607460),(955,11275468809),(956,136901949825174),(957,828761849185288354),(958,1153061709118496958),(959,83019436843078),(960,140204511707358),(961,55615273738284145050394711),(962,14966071328),(963,1121513967375269952),(964,117661570228358),(965,97866602414227),(966,1044961022799282309),(967,2751725590),(968,69825498636320),(970,869299194305118384),(971,8781695141208057888974),(972,68723503702036),(973,572010484829044787),(974,7674624745369370738828),(975,1639370194458026028),(976,53332622442513),(978,16711983297),(979,936844940499099784),(980,1044962122512515238),(981,1121523316177813670),(982,140203236565158),(983,70126220951343371092639910),(984,262471701406067351385574752260),(985,468430992404308006),(987,1076417492458979366),(988,262463237744553761983627837444),(990,106115355779234),(991,1071953480082833553),(992,1040435979876712623),(993,56630687973398),(994,1044962122310688903),(996,77380661366797577248817318),(998,127008962560166),(999,1040432680938946695),(1000,1153061707238965410),(1001,238718270792957957),(1002,8449437547608159715461),(1003,1153052360450637933),(1004,8412679160296561352741),(1005,79173159493713),(1006,56631627538470),(1007,1148548759816642722),(1008,1071984268623061157),(1010,88859885128367218314510342),(1011,69827377872958),(1012,1026939476390822036),(1013,127008962560169),(1014,53330676531248),(1015,140203236540585),(1016,846777897163571333),(1018,56631157776435),(1019,4685972947612547407904),(1020,14429888659),(1021,8389140539),(1022,119687567288493311217205314),(1023,57179973910569),(1024,106115490029732),(1025,57177356419108),(1026,1148539963723579554),(1027,10805051408),(1028,12349366324),(1029,136354408882296),(1030,13825998912),(1032,32038674249289998237229062),(1033,96114288681857373589422126),(1034,2150175607069896720337864199553028),(1035,1148544911525945506),(1036,1148548762098712766),(1037,1687648),(1038,10182836927964131688452),(1039,8523702366),(1041,876604),(1042,69825297129531),(1043,8389099579),(1044,1117010915222388856),(1045,69827176046639),(1046,141295700901952),(1047,5838733319),(1048,103366241058964),(1049,262470492037476332790507159556),(1050,140200686092464),(1051,1153061707843354814),(1052,118207634505852),(1053,468430992873545735),(1054,107),(1055,743151115872550920),(1056,454892702778335252),(1057,1581237),(1058,13825900596),(1059,140204444418232),(1060,932341890627543180),(1061,1026879545892315177),(1062,57179973926953),(1063,572024229395554336),(1064,1148555359436914878),(1065,571992890025566240),(1066,468427692862652424),(1068,108312969494662),(1069,562985690569449504),(1070,468429889805295621),(1071,9999556640),(1072,122060220711062),(1073,815233455969321084),(1074,104465954029703),(1076,1121522765952377038),(1077,468418346275315733),(1079,69826370846779),(1080,127008023109777),(1082,269902968788186869195566759980),(1083,33551602663459632861003820),(1084,127558852821167),(1085,14362984534),(1086,140202699571286),(1087,1071983720075411495),(1088,127558852722851),(1089,549493036112060435),(1090,57181383213061),(1092,68727664681037),(1093,1153027620231151761),(1094,7674638256168252850309),(1095,69827377356839),(1096,68726724984883),(1097,1148554809681100897),(1098,9187518997880366186646),(1099,122408425186410819356295234),(1100,125909249401001),(1101,980486898419940577872737484862),(1102,3837215527148640845832),(1103,140204444549335),(1104,122609976475712),(1105,140202162454706),(1106,9408965499558397796542),(1108,67103316034376716024733704),(1109,6567788570246478528544),(1110,8389492827),(1111,55531914207237),(1113,69827377872990),(1114,936844940499099788),(1115,127005942497455),(1116,89618586804285),(1117,3837386693622905561120),(1118,4612154448320548937796),(1119,563007134804754509),(1120,101167217688724),(1121,972895731105652807),(1122,68727664451629),(1123,3837386691975785865248),(1124,2990405),(1125,468430992672694351),(1126,1842008535035191302),(1127,8560068465856640852101),(1128,563017030878896181),(1129,6510329873),(1130,125907236135081),(1131,131404995559591),(1132,468400752277356561),(1133,7674638263316085088392),(1134,113260973047848),(1135,1044961022799421613),(1136,140754200355000),(1137,9187550532977523703905),(1138,129757876101284),(1139,1121526065091354820),(1140,92369111253032),(1142,7010591508204513697879),(1143,1121523316177813639),(1144,88859885128367218314510359),(1145,1121527164602982497),(1146,1153058409308528824),(1148,1031425481885761669),(1149,53332421566496),(1150,68723033915437),(1151,1153061707239112879),(1152,57177826205732),(1153,69825498636355),(1154,5839020054),(1155,67623992074276),(1156,544974042382540808),(1157,8120721449),(1158,69825498636353),(1159,544958097450631176),(1160,140754602811582),(1161,2147647505),(1162,972895731106570390),(1163,14905446628856040955950),(1164,8523538499),(1165,1076417492459208774),(1166,140754200355032),(1167,136904097587335),(1168,8560050449808729710601),(1170,6979870728),(1171,1153061706366836926),(1172,562985691106394148),(1173,1117020816129425449),(1174,68723503702052),(1175,906210194384796718875747663942),(1176,95669055668379),(1177,139648111247486),(1179,88859885128368867581952006),(1180,118478567708927282362253318),(1181,2150190453584401461496005454520324),(1182,481941791756042281),(1183,1044961022799356068),(1184,17114587232),(1185,140199679279254),(1187,8560329672983143260247),(1188,589329282504707858800415850583),(1189,13825802280),(1190,53330676359190),(1192,70126220694607953212260484),(1194,74960485221613660066332822),(1195,124807321944230),(1196,10134519904),(1197,292763115857379348),(1198,490925348289396781),(1199,88255274419400942389723140),(1200,136349576364152),(1201,9187519004480455909527),(1204,140754200354985),(1206,4362256401),(1207,1035920281392980064),(1208,1121490876557967510),(1209,31435871780664538833403927),(1210,10134519932),(1211,127005539819670),(1213,1044936280432255139),(1214,722987208486467894123423760388),(1215,8560329676284295921814),(1216,468427692258238472),(1217,792713258540826760),(1218,1076464776895651990),(1220,1026913082138239072),(1221,9445602264933595480097),(1222,12953518243),(1223,1035933475532513344),(1225,29139474219027),(1226,71335183677961894102442152),(1227,8191129076934129139854),(1228,53330676359188),(1229,9187519006127710158983),(1230,8781695141208057848015),(1231,4362240017),(1232,138001461330070),(1234,125355600846953),(1236,124807321944214),(1238,32989308690452),(1239,1026926276277772352),(1241,127558852305022),(1242,9445602261634255175825),(1243,571992889958408224),(1244,8191286718314249896081),(1247,837766849014022289),(1248,8560329674632410701911),(1249,53330676531260),(1250,47833252274185),(1251,1747451636101980164),(1252,468418896635412488),(1253,7674732831760427630725),(1254,8412652154646682542222),(1256,1071983719874216099),(1257,3837386685927398170694),(1258,628938224498873528225019076744),(1259,454892702644117512),(1260,136349106503689),(1261,32038895664264827327799312),(1262,57181114777617),(1263,140754602811585),(1264,116005389713495),(1265,8191250689517230932103),(1266,1040435979876712583),(1267,15089828501748629823497),(1268,29139809861637),(1269,123314344747334449559617602),(1270,40201469434599987162398742),(1271,122406174444907307244519430),(1273,104465551376519),(1274,468412845562855429),(1275,127006345150599),(1276,468427692728434696),(1277,53330676203528),(1278,8560104498502152011940),(1279,140204444541144),(1280,3173213815732541898756),(1281,436884902009708561),(1282,633902377621617324592161013894),(1284,837766849148240017),(1285,16711876777),(1286,67103316034376716024807432),(1287,14094196859),(1288,896320791397974151),(1289,468429890140889129),(1291,563003284097703977),(1292,14610384314609864917024),(1293,140203236565127),(1296,1076430138319315031),(1297,29140413874181),(1298,7121271972646771007575),(1299,101167216721928),(1300,105015240106146),(1301,70124745022639900491792517),(1302,127558852591779),(1303,1148540514955853876),(1304,1044941228771451043),(1305,2150170653798176453410861072367660),(1306,126457864577158),(1307,860256254814593077),(1308,140202162405542),(1309,118210453455014),(1310,106113811087380),(1313,2545947948336774447110),(1315,563005482785480745),(1318,56630687858729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731387,get4 s2731387 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731387 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c046836507f9 0x1734084805b108a 0xca41fe415380d2 0x20c07a80e10ba6) (w 0x173403a81890212 0x54e0a9884500d2 0xe3c0a988a901b1 0xc41de86450532)) (q (w 0x1d402d808c82a7 0x42405c818901b2 0x223445a8a08811b 0xca42e9818980ea) (w 0x3d41dd80e101c6 0xe3c2f38083011a 0x17341bc88450212 0x23631d81530702))) (q (q (w 0x59422c88cf12fd 0x1f404185d3065e 0x6b416f40e18bce 0x76608086da82a7) (w 0xc41c783af04ed 0x3ec041884483ff 0x3c4202808e84df 0x7dc03b82a501da)) (q (w 0x18cc13782b5057e 0x23e2f380fd0206 0x1e3c30c83950075 0x173404780db00b6) (w 0x18ec05181ff03b2 0x290a01dc08d0062 0xe04177833b008a 0xdec154889a811f)))) (q (q (q (w 0xcec2a2810904de 0x18d400080450152 0x3b604a80d10c82 0x17340768a430811) (w 0x3440678587011e 0x18d404681ff0076 0x191431d8299071e 0xc62058031077a)) (q (w 0x149c41b403b8466 0x23e3788118811b 0x10a427082470a3d 0x3c6387864881db) (w 0x211a0fbc3bd0062 0x247c02781f701da 0x192432283bd0766 0xeb429040ed8062))) (q (q (w 0xf0c01f87b883ef 0x29c29841ff87e6 0x9be1a989d28467 0x6e613d81b903ad) (w 0x1b6421b83b104ad 0xda0ebc45902ca 0x6cc1ff879f1192 0x105c357427b8052)) (q (w 0x1e241b588a48507 0x8ec124853e8533 0x77c12b423b8436 0x1e220efc16b049a) (w 0x10cc12b836d018a 0x137413f8013086a 0x4e1fa821b0722 0x9f400980af0475))))) (q (q (q (q (w 0xfd41c884dd0422 0x237c0d340138436 0x4c00c83f502d6 0x69c11a893e8423) (w 0x86c04d81df04a6 0xfd410880130032 0x103c0e1823e8137 0x84404d8495028e)) (q (w 0x86c1fa80190026 0x124c00b87888027 0x19ec22788028137 0x554091814b0b4a) (w 0x1e3418041c382da 0xcb40e141df8822 0x5b40ef87eb094a 0xfd4009809b086a))) (q (q (w 0x77c42c840d1102 0xfd404d843502da 0x77a04dc8810026 0x10c40b683030296) (w 0x220400983f50866 0x243c33d409b8136 0x12940aa806d065a 0xc0c20687cd0862)) (q (w 0x5040a588590b4a 0xfd400981df0246 0x70e03689088297 0x183c0e189fd0b49) (w 0x129c18a8309065a 0x28b42088433094a 0x3c08d811d0242 0x4e1fa80130296)))) (q (q (q (w 0x26c009832b0ce5 0x154a009c45107ea 0x255412b409b915a 0x77e11086f68297) (w 0x14140e5834d0aa5 0x9cc3fd82e105ba 0x8d613882968423 0x17fa11dc8b91385)) (q (w 0x8ec2fd424d8886 0x8ee15485eb0c26 0x13bc261891b0a41 0x1d0c1a685d084ff) (w 0xac60e988b2852f 0x149c4ef42b58da6 0x39e11280e6866b 0x101a112c3e306e9))) (q (q (w 0x11a411a435386ce 0xd9e2358876846b 0x264a1b5c1090e95 0x1b42fe4371814a) (w 0xe4e3388a1886eb 0x24a01fc43d007d 0x19c41084093903e 0x7fe21e81fe8423)) (q (w 0x1cb21cac4430d69 0x97c0c643ad862a 0x111435a43b18416 0x7ae14981ea8767) (w 0x8ee161823b058d 0x11c410c846f0685 0x12321dcc0bd0176 0x1b0c2df834307a6)))))) (q (q (q (q (q (w 0xf4e27985028787 0x22ca1acc3590d19 0x69a1abc35706aa 0xff626c82211132) (w 0xffe0e781d3084d 0x101619d80370671 0x1eba203c1010bb9 0x22dc3b4440982ca)) (q (w 0x148c24881b68817 0x10a612e84ec836f 0x94a237c5270ed5 0x235c0fb447b8436) (w 0x1414145809a83ef 0x7a40f2827b0c8e 0x1b43ab858702f2 0xd541dd83150386))) (q (q (w 0xe3c19283eb078e 0x113c31a864102aa 0x1b94322810305a6 0x2e4169817104da) (w 0x13a04dc0310c92 0xc4324809b145e 0x279c06e409b8172 0x27431e432581ae)) (q (w 0xad61e782b4813b 0xe7a24ac2c30119 0x13bc3c0439f8992 0xdf419b834f09fe) (w 0x18d432085b70afa 0x19241e483cd078e 0x226404e4337879e 0x1b9c0aa864504da)))) (q (q (q (w 0x1cd44d085230a4e 0x1e0428f84d109aa 0x19241e385e7059e 0x2e40e3831b079e) (w 0xff430c409d8f86 0x5540ab863d04ae 0x27424384270bf2 0x110c18d85e7038e)) (q (w 0x1474293826c813b 0x95c37289a107fa 0x109c2fc81550c7a 0x137c2f384870932) (w 0x1f0c05c83c70886 0xf3c324831b059e 0x123c24089a0838f 0x2740e383370f02))) (q (q (w 0x110c3e180b9059e 0xf341e3831b0c8e 0x27e204ec3cf0c92 0x16dc2dc857d06c2) (w 0xf341e4809d073e 0x110c31a8641079e 0x123a04ec5e90636 0x7442cb85bd006a)) (q (w 0x34c210826f06fa 0xeac3d984c90712 0x18d4320809d0d96 0x276323831b0886) (w 0x15f41b089c90675 0x71e24785b70b72 0x13cc27a83b9074d 0x11c440e4257898a))))) (q (q (q (q (w 0xc2c3b2833c866f 0xc5e18b8854867b 0x1cf424a83c70c01 0x1e3c06c81030c66) (w 0x1a6a1a7c06d0c6a 0x159426788ad07f6 0x14e410c87b104ae 0xcf404e86350c82)) (q (w 0x1134036863b062e 0xfc443f81788433 0x95e22688af025a 0x2ec1d183a10431) (w 0xc5418e8257069e 0x27431f849100da 0xdec31d42198c76 0x19041d283890b36))) (q (q (w 0x1ff431d434f8c6a 0xcec31a8641069e 0x11343a4830b00da 0x14cc0548658869f) (w 0x1794442834f0a8a 0x26fa1a7c44d0c6a 0x137c0764207840e 0x1c2407840ed8af2)) (q (w 0x3c631d80ed0c72 0x18cc31d810307b5 0xe6a1cfc4df03e6 0x40c078838710be) (w 0x18ec26f81f30c66 0x1e3a078c309073e 0x18d402e80dd0ea2 0x7cc319863b0206)))) (q (q (q (w 0x18f4186806d09be 0x3b431c80f108ba 0x3c4505861881e3 0x18cc486863a81e3) (w 0x18e41cfc4df03e6 0x19ac3a443a181da 0x3c41d0864913fe 0x3b450586190c72)) (q (w 0xdf450b855281e3 0xe241e7810307da 0x18d432083a18e12 0x1b4c1558103136e) (w 0x121c479863f0342 0x13c431c83cf1166 0x18f422e870f0c92 0x18cc505861901e2))) (q (q (w 0x191c07684df03e6 0x121c479866b0c76 0x1c3c32483cf1166 0x191c078863d08ba) (w 0x3c607686390c76 0xb1c1f683790375 0x224c24881b7078e 0x179c1cf86490a46)) (q (w 0x7cc319863b0206 0x3b431c845709be 0xb1e1bd83ee8377 0xfcc52688850265) (w 0x22f41a1855f087e 0xfcc31a8641058e 0x191c08188fb087e 0x18ec26f81f30c66))))))) (q (q (q (q (q (q (w 0xe7e1e683ea8267 0x11c42f4836101b5 0xc341cf83430b36 0x190447d81330616) (w 0x18cc31d81030c6a 0x14f2099c4df03e6 0x19ac099430b905e 0x18fc31e80ed0c72)) (q (w 0x244442240ed8376 0xe82099c523059e 0xfb41bd858d0556 0x18d43208619136e) (w 0x7cc31981030c8e 0x7ce31d83cf09be 0xc440b184670ba5 0x25c41fe88d504a6))) (q (q (w 0x1dfc13185e7013e 0x19240f9863b079e 0x6ec31f866b0266 0x27e078815d01da) (w 0x140a076c0d5030d 0x3c62788743046a 0xf3c48682b50da6 0x2132099c6490c8e)) (q (w 0x1dc3ce415d889e 0x4ce099863a8377 0x192409980310c71 0x1c0437c83668267) (w 0xb5438041f387a2 0x8d61e786d307d6 0x134416781d70a41 0x75e09987ef0922)))) (q (q (q (w 0x191c1a787fb0431 0x4cc31c809f0c8a 0x37210cc1d70c32 0x179c39e829d1316) (w 0x5ac12b86010c6a 0xd3c18a831d0872 0x146c1e384d100da 0x18cc29387df011a)) (q (w 0x4cc2f384910432 0x86631c81d70c32 0x103a12bc4510e55 0xd9439a84830fc2) (w 0x1cb41d4816b0532 0xfd43d68a1b08a2 0x86431e81330bce 0x1e3a10cc1330922))) (q (q (w 0xec31981030136 0xc3630c809b8c76 0xc761dd842f0a41 0xb3c0eb830d0431) (w 0x243431c41338266 0x75e31d80318062 0x18e2108c21107dd 0x38407d4219813a)) (q (w 0x26c30c84670212 0x192416780cb04ee 0x17341f583c703ae 0x18ec08186390302) (w 0x27c322863b013a 0x109a04dc1330c7e 0xffc16f81c9039a 0x1e040aa87b6813b))))) (q (q (q (q (w 0x1b2c32483c71286 0xc6c3e180b90062 0x134c099863f0886 0xe3c31c838709b6) (w 0x27c322863b0136 0x26e44483e88063 0x18fa070c4d503ed 0x18ca099c1330432)) (q (w 0x191409980310076 0xea2018c63b013e 0x236c0d3403b866a 0x4ce1b7850a813f) (w 0xa720c0c29b0061 0x2bc43141d78bee 0x7de2a0873c815f 0x1ce20c5c18b0cf1))) (q (q (w 0x82629482090a52 0x209a10cc4a71329 0xdcc079429b851a 0x96401840f381ee) (w 0x5860b0803081ef 0x126025804904a9 0xc2025c7450061 0x1fc0f042599086)) (q (w 0x1614157407f82d2 0x6ce0d98230861b 0xc321a7c295030e 0xdce369830d8ad2) (w 0xd6a1c3c0a70801 0x14e41adc9b7122e 0x20bc4cc80a7014a 0x1af433e83bd0d22)))) (q (q (q (w 0x139c31783a18206 0x1b24009803112d2 0x26621d2c3f5056e 0x124c19843a78146) (w 0xfd447183a5094a 0xff420443a588a6 0x98c2e384a912f6 0xee61fa845310f2)) (q (w 0x4c01882131251 0x28dc12843db8246 0xf6c4cd83010182 0x138c206840f0072) (w 0x114c1fa88e3094a 0xc0201cc0130062 0x238c249801b0622 0x22aa1edc45307ea))) (q (q (w 0xf6c0b688ef00aa 0x4c01881030522 0xcc27888d087b7 0xf6c473804708f2) (w 0x4c01883f5056e 0x1f140288982808f 0x13040df8859070a 0x1eac241840d081e)) (q (w 0x88c1108243034e 0x21e401c88f5008e 0x238c1dc82190926 0xe6009845307ea) (w 0x114c01c83bd1101 0x12941984039874a 0x238c249803909ce 0x9201cc45307ea)))))) (q (q (q (q (q (w 0x180a012c22d014a 0x124c406404792c6 0xe422983f511c6 0x9241db40398f4a) (w 0x194438186a080a3 0xfd43d282b70d3e 0xe601c80130062 0x136433183af008d)) (q (w 0x594131824f04aa 0xc2a023c45b017e 0x15ca0dfc0a7014a 0x31c3e742198526) (w 0x1f02121c21b04ba 0x6fc19242938572 0xfb4461833a837f 0xc01842b780da))) (q (q (w 0xae615d88648007 0x1a7c185c291148d 0x2382192c0390d2a 0xc9432882610a52) (w 0x98c22b842c864b 0x11c5158958874b 0x17ec22b83a5112a 0xc94311826302ca)) (q (w 0x2564205876e864b 0xc412e821b0bf6 0x2c436843a5864a 0x86c12e88c10f9e) (w 0xc961928031074a 0xa4416e82ad025d 0x14e423b82fc874b 0x20bc1d280a7014a)))) (q (q (q (w 0x1421d2c47d0206 0xc2015c3250056 0x25a431780518742 0x247422b832d0cba) (w 0xe8619288e104c2 0x1b240dbc2cf036d 0xe8622b83250742 0x1d041d7c0eb0d7d)) (q (w 0x29c1dcc06d089a 0x1b41edc0dd014a 0x1f643c3810307d3 0x105c31086870cc2) (w 0x23844b483250072 0xfee22b832d0062 0xfea1f4c12b07d1 0x6da1fdc91d077a))) (q (q (w 0xd9a1fec32508ae 0x1dc423e85d9109e 0x13c408189b70256 0x27bc1ad44018062) (w 0x1a9406d8999012a 0x40c200882f0cd2 0xb021adc06d0062 0x16fc2d5801f08e2)) (q (w 0x105c4a3848d02da 0xc5c200c64b079e 0x194c226831788ce 0xe420b806d06b6) (w 0x9841d083fb09e2 0x115c192832d11c2 0x18941d2861a8813 0x25a401c86290c3a))))) (q (q (q (q (w 0x9841d083fb09e2 0xc94196803111c2 0x197a1d0c40908ae 0x6de1928457036e) (w 0x18c4356868107d1 0xc44b48039082e 0x6dc0818457065a 0xc9447082610742)) (q (w 0x119c20041b787fa 0x124c19384368743 0x16ac05680e887d3 0x251c3c343fb8022) (w 0x115c1fd816d035e 0x6dc294803909c6 0x28843c343fb864a 0x115c26b838f11c6))) (q (q (w 0x6dc29483250cba 0x1e1c01583e887fb 0xff41fd83510742 0x1974278845709c6) (w 0xe8619281b70a52 0xfee10d88b70ef5 0x115c21683170c9d 0x1b4192865d09e2)) (q (w 0x6dc2948653089a 0x193a18bc3a10072 0xc9422b842d0dd6 0x14a418b861b04c6) (w 0x1c7c1dc4317836e 0x4ac06e80a5014e 0xe860368103089a 0x32c48a83a70fd1)))) (q (q (q (w 0xc5c01c83bd071e 0x2cc18143a7864a 0x32c1db87e908ce 0xe3c01581af07d2) (w 0xe9c2f1842d077a 0xa015c4570072 0xac34386210742 0xc5c1928039082e)) (q (w 0x11c51589508057 0x17dc44a80c1018e 0x10b40b2826308ae 0xae015845704c6) (w 0x27b20d7c3250dd6 0x2bc46081510172 0xe420b821b0486 0x6bc192867d079e))) (q (q (w 0xc5c27680510056 0xc9422b81af0c5e 0x266405386be80a3 0x974018812b06e2) (w 0x1b4226882f00a2 0x19f408181af0c5e 0xc5c01c84170d56 0x1892028c3250056)) (q (w 0x18742788629074a 0xe420b835b035e 0xac1138051062e 0x22041fd4051864a) (w 0xac1ce845704ba 0xc2015c0510062 0x13b4318825d0616 0x1ab43b68457017e)))))))) (q (q (q (q (q (q (q (w 0xac294865f0072 0x1d6a028c1b70a46 0x148c0158033072e 0xf6a05fc051036e) (w 0x1b405f80310256 0xe43568681082e 0x148c015865f0206 0xe619281b70a52)) (q (w 0xcc0c68a29008d 0x14427184571366 0xac01c863102ca 0x14e2015c1b70a46) (w 0x1da401840398a82 0x1460858208808f 0x140205fc56f138d 0xc20a8c29512ba))) (q (q (w 0x3242d541af84d2 0x1ddc4c040c38186 0x99c01841b78b96 0x90e13e84fc8413) (w 0x99e2f1826100a1 0x9a60a382a10471 0xc213ec3e31295 0xf8c4dc42a18fe2)) (q (w 0xc9619a894a862f 0x18c21adc4d30735 0x29c06c4325864a 0x1be42a9439780ca) (w 0x188438682b50136 0x6d428386290c3a 0xc9427884ff0a06 0x154424f89a48743)))) (q (q (q (w 0x16940cf8188874b 0x178c23381090946 0xca41b2836f036e 0xe3c1ef8277062a) (w 0x24444680728313 0xca60998a35033f 0xca402682e90121 0x4cc0db820f021e)) (q (w 0x74c0f9410f862a 0x7ce1e586fd1166 0x2372174c0110b49 0xe84193810f0656) (w 0x43c1e8841703e6 0xc943a18701036a 0x3b423b410f8c5e 0x24408880fa81db))) (q (q (w 0x1f603e804d00aa 0x1e241b2836f033d 0x1ccc15481e300fa 0x2a203ec10305fa) (w 0xd8419c80dd004e 0x4462f287fd0a8a 0xc9c19587f905d1 0x18a430e81110c42)) (q (w 0x40c1f7837d07d6 0xc418a810f0c36 0x1e9c103809e8223 0x178c2d2807301ce) (w 0xc9c19580110212 0x1f4317407386f2 0x1cc059860a80fb 0x424088807d0656))))) (q (q (q (q (w 0x40c1f78315036e 0x1e7a039c10f0c36 0x14cc45685b31076 0x9cc1c985530ae6) (w 0xdec01380950ff6 0xcec06e80db0b0e 0x1f6081809d0672 0x22b42d9893708fd)) (q (w 0xdf42a985730ac6 0x1fec139839306f6 0x17c081809d07de 0x1cc313862f00fa) (w 0x18a418a810f0c36 0x40c30d40738c3a 0x27605a803080fb 0x252a04fc2910f31))) (q (q (w 0x2d6065838f122a 0x2d2073c7790061 0x99c03e40b5877a 0x4461ef894a80fb) (w 0xd820cfc21f0061 0x148c48841b58bd2 0x6da0f9c2a9036f 0x252c3c88631059e)) (q (w 0x1f605a862100fa 0xb8446881ab120d 0xc205ac28f01aa 0x51401840d5854e) (w 0x4e609c8030828b 0xc210fc2390061 0x1b340184239847a 0x97612e8030847b)))) (q (q (q (w 0xc211fc23f0061 0x1b7c01842418482 0x2c6058803084cf 0xc2055c0ab0061) (w 0x4fc018426584ca 0x96e12d8030827f 0xc210dc21b0061 0xa7c018421d843a)) (q (w 0x5060a0803084e7 0x9b20a3c1470061 0x89c0a6426d844e 0x89e3ba8030829b) (w 0xc214fc8c10061 0xcb401842a78eb6 0x76e0ed803085d3 0xc2193c7d50061))) (q (q (w 0x200401843298c6e 0xd964188030865b 0xc2006c00d0061 0xb4018436f8ef6) (w 0xe8647c8030805b 0xc21d3c71d0061 0x2dc01843b7897e 0xd8e1b18030816f)) (q (w 0xc2164c2c90061 0x1d5401843b98dea 0xfee513803087b7 0xc203dc07b0061) (w 0x11ec01840138026 0x1006214803087fb 0xc2057c0af0061 0xd6419d403184d2)))))) (q (q (q (q (q (w 0x494118426986ae 0x31c06085c08813 0xa7417284bc8183 0xb943eb81868817) (w 0xb4c3c342e5850e 0x10be05387d28853 0x10a621485f700a1 0x10de27d821d09b9)) (q (w 0x87610e8273047d 0xfaa10cc28b0431 0x4c0014273819e 0x10e609286ee8517) (w 0xfaa21fc2910a05 0xe440744453912e 0x115e0cf878a81d3 0xb0c08581d705e1))) (q (q (w 0x249c43d445b8a4e 0x13ec0eb828488f7 0x17dc22d87bd0442 0x1c5c20541d7857a) (w 0x222c23d89b5050e 0xa1615e85270bee 0x1a1414288d30ba9 0x13bc47f83c703f2)) (q (w 0x149c0eb84990a36 0x75e3278691057a 0xddc03c8085034d 0x284203cc49707c6) (w 0x51c20a41f980aa 0xa8c00e42858906 0x102e12c865a8547 0x9b4023814506c9)))) (q (q (q (w 0x169426a80b30dce 0x5ac0b688510e6a 0xb3c0a584670bc6 0x15a220ac507064a) (w 0x11f424785b70ff6 0x231c243852109de 0x189c1f981131176 0x18b43178629082a)) (q (w 0x55430d86230206 0x141c19282cf0296 0x1054313862d087a 0x941098250882b) (w 0x18741368291016a 0x9628383250c36 0x6a40f5836b0b95 0x1fec10141eb8bc6))) (q (q (w 0x5dc16e81cb0f22 0x116e31786290206 0x116e22d82590c35 0x8d631782350c45) (w 0xbc2076c0ed05b9 0x1e5a172c2f305ca 0x252a23dc9a507ea 0x160c1e143a5874a)) (q (w 0x120614685028787 0xb4c18d83c301e2 0x1b4c15a861d0c52 0xd641e784f10136) (w 0x186a078c6230c5e 0x3c631180f1121a 0x24e04982730459 0x34c313843b08f5))))) (q (q (q (q (w 0x24c1a8837b0342 0xe2411a861b04b2 0x3c438483ab099a 0x13c41e784870136) (w 0x18bc1ce861d0ee2 0x40c1cf40938c46 0x188c04983250c36 0x8fc0a382c881a7)) (q (w 0x86c04e804701e3 0x52c012862502d2 0x119c13e84150b4a 0x2f4238801f059e) (w 0x7e30e85e30172 0x24c19287270c35 0xde403c40258c46 0x186c081801107de))) (q (q (w 0x24c19286310bc6 0x51411f40798c46 0x1e40d0c0d5028b 0x51c11f40798436) (w 0x5a414380f0828f 0x10540a5862508b6 0x1e447485a503d6 0x86c39e85e5062a)) (q (w 0x18bc26f861d0bc6 0x35c0518021078e 0x186c08180db00be 0x942338631059e) (w 0x1e63118093064a 0x72c078c5330725 0x1e417e8733014a 0x8406b862f0c3a)))) (q (q (q (w 0x186c08180db00be 0x863118093064a 0x8400f85870685 0x40c06980250792) (w 0x24c31883250c36 0x18bc26f861d0c52 0x1d4424401f8c46 0x3840a54021876e)) (q (w 0x32c4518277076a 0x9b417e82a907c2 0x137c31883250c36 0x7c310838f0c46) (w 0x1e60878276804b 0x1882049c3cb07d5 0xf1c03c801f074a 0x7c310838f0136))) (q (q (w 0x94381861b09e2 0xac437e40798c46 0x16c443a8537112e 0x34e23f83d10b5e) (w 0x7c31081891295 0x34c3a140e18c46 0xa5403c80e10892 0x188c314861d004a)) (q (w 0x120401284f10a06 0x9612c802509e2 0x154c156882b0fd9 0x1d0c1f78611069a) (w 0x18a4278853b0126 0x172a03cc1030c3a 0xde41c083770106 0xe9424b807307de))))))) (q (q (q (q (q (q (w 0x188408886230206 0x1e4318894b003e 0xd44012861b0c46 0x188a00fc62f1296) (w 0x7e00f862d00fa 0x14d2012c15305b9 0x182039c82b0392 0x1b5c3474061889e)) (q (w 0x1f61b4899c80f3 0x7c038806f0cf5 0x12241ea835c81c3 0xf6c00f410f86ae) (w 0x11602286768223 0x193a031c06301b9 0x21f4290414b8852 0x864415885282a7))) (q (q (w 0x24c2cb834301da 0x3b6278810506fe 0x7a082c1d70d25 0x82c00f4189832a) (w 0x5060a0801e832b 0x7a0e4c463003d 0x205c39b41918322 0x149c39684910752)) (q (w 0x13441fb41d788a2 0x6020f5c3dd0936 0x82e07b82ed0526 0x75a10cc3e10929) (w 0x206a0ebc2190bf6 0x17ec40b846f124e 0x92a11ac5270586 0x82c3c487c902aa)))) (q (q (q (w 0x146c26a85fb13ee 0x17ec40b8335003e 0x1a5429384910586 0x8d422c821903ae) (w 0x13444a0878083af 0x9c4437420b8922 0x8d61ef881a8433 0x4213ec35f06cd)) (q (w 0x206a158c7bf0942 0x3f42eb82cf062e 0x1a52161c10301fe 0x86c12483a111da) (w 0x1a144ac82cf0d2e 0xedc15842498196 0xb2402381448563 0x17ec10d82490562))) (q (q (w 0xb0c2eb89590162 0x206a124c0ff0206 0x175c2fd89590042 0x8607e80ff0206) (w 0x99c2e280b10289 0x3fc08185d700ee 0x250c08e82c9008e 0x86c16789f712ee)) (q (w 0x86124802101fa 0xdba03bc1030bad 0x5162fd821b03b6 0x2040ea83290115) (w 0xb14127836f06c6 0x2c4193823d00ea 0x17ec10d814512b2 0x3f407f80770206))))) (q (q (q (q (w 0x206181827680eb 0x22e07c824701e9 0x81c3df81ed0d3d 0x55411f821d008e) (w 0x2740a787570246 0x17ec12d801f0436 0x3fc03b825d0d3a 0x40c03a80210d42)) (q (w 0xb5c369869e81eb 0x40c01086a101ea 0x22c3d3893081eb 0xe0c041805b0376) (w 0xd94091881b02fa 0x1c0404e828705b2 0x3f407a83c70d3e 0x3fc03b825b003e))) (q (q (w 0x1d401086a10bf6 0x4c4b740218206 0x40c34e80211312 0x8603a825d04b6) (w 0x70c00f89210671 0x10d41778315003a 0x47442c8309060e 0x282a03ac5c50602)) (q (w 0x1c4a045c01f077a 0x7a049c84f0126 0xec42d540f59382 0x113c00f81871172) (w 0x11e442c85b5023a 0x10ec18983010242 0x5161358a3081f3 0x171c13184b30bd9)))) (q (q (q (w 0x170c223801f029f 0x48407c860f0056 0xc4c21d8301023a 0xfe412640f990b2) (w 0x75618080f90626 0x40c45c81f305b9 0x111c00f81450bd6 0x17fc0ea860f0692)) (q (w 0x10ec2da80f90c2e 0xc4c1fc85c50602 0xc0408e814e81f3 0xc1c189845d081e) (w 0x29342e0414590b2 0x1c0c30b85230e62 0x170c18487a50bd6 0xc0422e85b50056))) (q (q (w 0x5160a2801f0626 0xc040a2825d1011 0x3e42288074828b 0x1d60a2867b0626) (w 0xa1c45c81170b55 0x7428281178602 0x11e43a1861705de 0xc0418485c501f2)) (q (w 0xa1c5078502829f 0xc0408f8859047e 0x231409b41d5871e 0x14f42d9834309e6) (w 0xdf40ea80a5014e 0x1ffc2e08319063e 0x117c00f8a4d0386 0x1d42e1814f0242)))))) (q (q (q (q (q (w 0xc2417b85a30146 0xfe40a2867b0b8a 0x4de07c83010626 0xd3422f87ff003d) (w 0x1d0c23c80d30242 0xa5408b828d0b76 0xfe417b85a30f32 0xc4c18082ef003a)) (q (w 0x34e2e2830901f2 0x17ac23c88b90a09 0x47422f807b081e 0x170404e81d480f7) (w 0x34c03d801f149a 0xc2418380750b86 0x4dc189830110b2 0x30203ac3010c26))) (q (q (w 0x3fc03b407b8196 0x306015886880ef 0x1192069c44d1425 0x73403940f988d2) (w 0x3fe21e892e80e7 0xcf2087c321021d 0xfcc01f41178892 0x4860fe801e807f)) (q (w 0x7a09bc201003d 0x4e400f413b8276 0x516230801e8273 0x7a0a7c45f003d) (w 0x116400f41cd88aa 0x7b6131801e83ab 0x7a0f9c25f003d 0x83400f41fd84ca)))) (q (q (q (w 0x7d60fa801e8403 0x7a038c071003d 0x4fc00f406f80de 0x81e12d801e827f) (w 0x7a0afc15f003d 0x59400f416782ce 0x4f609e801e82cb 0x7a0a1c143003d)) (q (w 0x61400f417f82fe 0x60e0c1801e830b 0x7a0b1c163003d 0x63400f41af835e) (w 0x64e0c9801e831b 0x5ba00fc18f003d 0x5c40a6416f82e2 0x5c60b8826c829b))) (q (q (w 0x206a0c7c46b038d 0x2e41dd83c707d6 0x12c2d5802101b6 0x1b41a283050606) (w 0x1e1411a41c7829e 0xc0c06d80b90776 0x1712106c06d060a 0xc32106c20d0206)) (q (w 0x61a10ec70104e2 0x8740c3c2950872 0x16ec36988b303a6 0x168c13b83e1078e) (w 0x8342da83050606 0x53c21d806d038e 0x16ec1718330838f 0xc0c183827707c2))))) (q (q (q (q (w 0x16d40e38345060a 0x74e0a08410838f 0x532106c1650869 0x70620684110382) (w 0x104210ec1950325 0x5fc274423d829e 0x16ea123c67b0392 0x148c2e285ab121a)) (q (w 0x10b42e082470a52 0x5fe33d81c902fe 0xc1404e83bf0735 0x91e08d839d00ea) (w 0x65414382bf0f29 0x16ec295870103fa 0x4243d341fd8b6a 0xe0425d8607030a))) (q (q (w 0xfbc0fa849906f2 0x16ac21b8103034e 0x4e424281fd0a4e 0x91c2e081c70006) (w 0x46c1a28305060e 0xa4402041858b8a 0x48c2f740418b6a 0x53c0e941f5925a)) (q (w 0x7f638185aa83a7 0x47608e811f1475 0x16a208fc45d0381 0xc0c21842478892) (w 0x16ec18384911366 0x16ec29481fc8493 0x16d40e4889f0e62 0x1d1c27585aa83fb)))) (q (q (q (w 0x28c2e281fd00da 0x7f603a83bd0ebe 0x275c2ec804305cd 0x1b4095824b01a6) (w 0x5e433785c281a7 0xa54146822908a2 0x34c2d481f50382 0x1b4382878f014a)) (q (w 0xc1c03a85a305ee 0x19ec2da844f13d2 0x7cc12a40d383fa 0x4542e182bb02ca) (w 0x168c17b83430a7a 0x1cbc19d41158172 0x8a41e9811506f6 0x37406d8587014a))) (q (q (w 0x19ec2da844901a6 0x166a098c13103fa 0x8a41b083d3058e 0x16d42d182f7014a) (w 0x20651e8080849b 0x20212dc8350b75 0x7541244081878e 0x20604083ea84bf)) (q (w 0x4c6098838f049a 0x2941b0811501b5 0xf2c12d4115814e 0x7f408a867a849b) (w 0x2042d182f70b36 0xfac4968287049a 0x161c09883ef06f6 0x34c0ca85b5071e))))))))) (q (q (q (q (q (q (q (q (w 0x8f408d81c68103 0x1d406980810b52 0x4740e34081860e 0xbd44ed41158b52) (w 0x1b408dc17d02f2 0x168c227812b0bb2 0x4040fe867b0b6a 0x4562d581150102)) (q (w 0x954175815f0539 0x7cc06582bb0dfe 0x741078115023b 0x16ac04080fd0202) (w 0xfcc46382108103 0x91c1e9825f0b86 0x1c0c020823d0b52 0x204081829101a6))) (q (q (w 0x16d4183807505ee 0x2062e281fd0cf6 0x34e0ca81f305e5 0x12bc20941158576) (w 0x65410281c1029a 0x7403382a28263 0xa1c178888b032a 0x16d415d810b0f32)) (q (w 0x7422788d880cf 0xbc444581e3032a 0xaec08582870452 0x34a00ec5c500ce) (w 0x11e420985a9148e 0x7449685050246 0xc1c03a810b0576 0x54200ec5270b6a)))) (q (q (q (w 0x8cc2b480bd0dba 0xad427882af0b0a 0xc32033c3cf0da6 0xad42ec8067069e) (w 0x742dd83cf0da6 0x2042e085c50b56 0x19e17b85a30b6a 0xaa40ca81f30a31)) (q (w 0x16ec1e7810b0da6 0x16d404085c1003a 0x12ac17240d38b8a 0x7042098131095a) (w 0x48c069812b0b52 0x121c154810b00ce 0x16ec1e787710da6 0x16d41838075003a))) (q (q (w 0x16ac04085c10b8a 0x9843b98050803b 0x7433d80518576 0x24ec494401d8b56) (w 0x4ac4f48a170fba 0x19e08f85a90206 0xc1c03a85a305ee 0x742e280810b82)) (q (w 0x34e01585c30b6a 0x72437487910b75 0x171400e810301a6 0x19c0f680810b82) (w 0x168c17b802b0b86 0x2042e0830700ea 0x19e2da85c5003a 0x187c069c0a501e1))))) (q (q (q (q (w 0x3c6148805d13d2 0xa4409780a701a5 0x34e17e81cb0206 0x34c01f825f0b85) (w 0x72c078823d0b52 0x1ccc02082fd016a 0x40c033867b0e06 0x16d42d182f7003a)) (q (w 0x17042e2830700ea 0x40c1fd401d8102 0x72412e806d0b8a 0x16aa020c01d05d2) (w 0x74020806784b2 0x89c0b7817e8083 0x13f4121824f0346 0x202418284dd0a2e))) (q (q (w 0x86c12e80410a46 0x7433d802b060e 0x20641585748083 0x842025c01d0095) (w 0x22e41f7835507a6 0xbdc1e382770606 0x1714081838f0b6a 0x16ac2e2810307d6)) (q (w 0x1124020404b8096 0x834440830281a7 0x3c60ea804b060e 0x3fc1c483230b7d) (w 0x3fe2f4831b0506 0x15fc1a18547066d 0xcec46580ff0856 0x17a445f888506ea)))) (q (q (q (w 0x742d182f70636 0x34c07885c307e6 0x10402585c10b6a 0x213446580fe81e3) (w 0xfcc18d88bf115e 0x34c17b82490b86 0x10402585c10b6a 0x1e0208fc5a901e2)) (q (w 0xe6c1ad830513a2 0x24ac24883bf013a 0x12c00e84df00ea 0x16ec2d480f10082) (w 0xe42b8411f823e 0x26dc29d847d0d4e 0x2ec14f80f70b56 0x1c1406d80a30172))) (q (q (w 0x742d182f700ba 0x13c402585c101a6 0x105c078806d0b6a 0x5840c2821e8073) (w 0x3dc149898d0302 0xe407e80210b56 0x7410d804109be 0x10ac45788328073)) (q (w 0x11d42f4810f01a7 0x45c01c85c307e6 0x168c17b811f00da 0x10402585c10b6a) (w 0x58201cc5a901e2 0x149c4c683fb01fa 0xd1c06d40f181ee 0x1b4010805d0e0a)))))) (q (q (q (q (q (w 0x170c5268067023f 0xe40e982f70026 0x170403a8307003a 0x75400f401d8096) (w 0x1ea41ca403982ca 0x5b41d940678ea6 0x4f400f407582c6 0x13400fc97f026e)) (q (w 0xe54033844f00aa 0x13630980750ea6 0x7e0658613003d 0xbc0c184e50095) (w 0x15624188e48097 0x7c065804b12fe 0xfd4219836d0f12 0x1d4c1ca8067089e))) (q (q (w 0x7cc10e401f8c26 0x19e0b1801c8097 0x7b44d482550e22 0x7e026801e80eb) (w 0x13626a80b10341 0x72097c5930809 0x5ac0b681a701ca 0x2cc056801c81cb)) (q (w 0x24ec02186be8263 0x21042cc80d9042e 0x536125806d0256 0x14920a8c1d70ca1) (w 0x5242f940b38166 0x8040c441498622 0x50e0a1878c82c3 0x1b8a0bec1cd07ea)))) (q (q (q (w 0x77c0c9417f8622 0x69a0c0c25504a6 0x5041d3418382be 0x64e14689ac830b) (w 0x11440aa883f0821 0x6320d0c7ad07ea 0x5820e0c24f0372 0x190c519416180e2)) (q (w 0x185428786e11166 0x1a5a0e3c4f107e6 0x17ec0de41cd8886 0x120c09b84c083a7) (w 0x9bc07f41d7829e 0xdd445f88850676 0x77e1f984430636 0x6c00b80110039))) (q (q (w 0xe2421787b0802f 0x15200dc6cb099a 0x4f42074055827a 0x60409d806683c7) (w 0x60609f823880cf 0x81c0b180cd07f9 0x7f60418016819b 0x10fa102c1d11021)) (q (w 0x72c10ec20309ea 0x40c05a817705ba 0x1b6451c421f8522 0x8f60ea849102ca) (w 0x7ae0ea81eb002d 0x59c03780c900b1 0x261408c40598656 0x182064c19d059a))))) (q (q (q (q (w 0x5cc33b406182b2 0x1b9426d831c8233 0x59e45180cb09aa 0x1a5206ac0d5028d) (w 0x111422586970026 0x90e15e865c828f 0xc54199873f10c1 0x5d60348174848f)) (q (w 0x14e16d80530775 0x28343a8824713e9 0x9261c780db01ba 0x6400780150039) (w 0x71200ac1bd001f 0x12e424b8385053a 0x1a8c241813d03ae 0x67429381950876))) (q (q (w 0x20e200cc00f100a 0x23c40c89a10286 0x53c0d1849902be 0xfc4210408f801e) (w 0x148411084870a2a 0x1f440478735034e 0x23e007838f0476 0x53c047848303c5)) (q (w 0x1c641f883f30d56 0x9dc18a82cf0d6a 0x872047c38f0196 0xb8416e81cb016a) (w 0x2d607e85070522 0x20f405a89dd100d 0x9dc09980fb062a 0x23c06582cf071e)))) (q (q (q (w 0x194413f843e816b 0x23c05a869703a6 0xe3c1678277062a 0x87c4c7408f847a) (w 0x141c1ca81cd0032 0x82a00cc08f107a 0x26bc40c82a905fa 0x5943d68433003e)) (q (w 0x10ec00c849103d6 0x2dc1dd4019811e 0x7e007838f053e 0x31400e80b10301) (w 0x86c10380cd003e 0x3240b740198032 0x228c37284d500ae 0x5c41c780cb04ee))) (q (q (w 0x7e007801909be 0x5c400f82cf02cd 0x5600a84df0032 0x15c064816702dd) (w 0x9dc45186e509aa 0x164a00fc2cf0196 0x420280a90a96 0x1e3c1248095048e)) (q (w 0xe3c0108705046e 0xc1fc806d089e 0x89202bc019073a 0x7e419789dd100e) (w 0x32c1dd82cf062a 0xa2c227821b071e 0x644858057073a 0x9ec2c54057802a))))))) (q (q (q (q (q (q (w 0x1d5c0bc85490e16 0x402180a90386 0x36c1248095048e 0x19440108705046e) (w 0x199434c838f04b2 0x5434f806d028e 0x561f080570032 0x24200cc1650be1)) (q (w 0x5a02bc10903fa 0x15e10080570706 0x23e28687610a25 0x265a048c2190335) (w 0xe0c04181bb07be 0x2a600781090196 0x8ba05ac0e301e5 0x60a05bc22d0362))) (q (q (w 0x94412a81a90442 0x3ee05480168193 0x11da099c7a10bb5 0x32600782a90192) (w 0x884128413d85ba 0x50e00782c5034e 0x7e00783e1003d 0x281426980531341)) (q (w 0xb3c06581b70a3a 0xd22029c5230056 0xf84029414787be 0x1be037801c80a7) (w 0x10220b3c1011225 0xc7c1c3416f852a 0x40409941818632 0x676014830e8307)))) (q (q (q (w 0x65408ec10b0239 0x6a64f182768347 0x46a0c1c1830bb5 0x67451141b18bb2) (w 0x4842e4419d861e 0x7cc08e82bb0196 0xe0407d85da823b 0x1a7432d810307de)) (q (w 0x202c0d441218346 0x32c15d80110082 0x42c1c784670152 0xfbc1c080418bb6) (w 0x1c6c0bd41a98cb6 0x6a40808040837b 0x1b1a020c69d0cb6 0xe3c3628703003e))) (q (q (w 0x48402082d302e2 0x10600781a6803f 0x1cd2090c00f0e75 0x3c02341a7801e) (w 0x6a6007829c808f 0xb120e2c00f06dd 0x3c16441cb801e 0x74e007897e839b)) (q (w 0x1caa0ebc00f06d5 0x3c0dc41e3801e 0x7ae00782568373 0x392059c00f0165) (w 0x3c0e040e5801e 0x55c039817a801f 0x30c0a3804e8383 0x30e1de817f0ebe))))) (q (q (q (q (w 0xd4c04189cd0ebd 0x2ce45080c10166 0x7a060c08b003d 0x2cc2e7414780a2) (w 0x173a059c0fd0202 0x28c1c087e90152 0x111c0598705056e 0x51c060802b0caa)) (q (w 0x2a600f83bd071e 0x404059c0fb0b9d 0x1c1405180c282ff 0x30400f80a902fe) (w 0x2a60a38651028e 0x1adc060c7030d69 0x51e381869e8187 0x177a0bfc0fb0fb5))) (q (q (w 0x5fc38181fd81f6 0x30c22382b70702 0x40c1de838f0056 0x8d4027408b8116) (w 0x2a400f808b0196 0x10200fc01f00a6 0x41c0df404f81c6 0xd84466874680a7)) (q (w 0x23ec1e687fd0686 0x1fc027408b8206 0x22344b0867b01e6 0x13e1c180830376) (w 0x1a3c35983cf00f1 0x1e6363869d003e 0x196c03c83350c99 0x1fe05382c080f3)))) (q (q (q (w 0x5940ea89570419 0xeac18a85e103e6 0x1a3c36383cf0cb6 0x1b1c1e7807f003e) (w 0x7c34784170cf2 0x1fe32d80790576 0x1b43f480a301b1 0x78c28d81d509a6)) (q (w 0x149c01d83350922 0x196c1df82bb00fe 0x1e634e8079003e 0x13c15283e503ad) (w 0x60c243820f1116 0xaec36383cf0ee2 0x5a03fc10b0d1e 0x119c03f80a9866a))) (q (q (w 0x13c00b407f803e 0x121c107810d08ce 0x1b1c1e787710306 0x2e4362807f0a4e) (w 0x196c34780790576 0xf3c4694079803e 0x1e603c869c80ff 0x30e0f981650319)) (q (w 0x27ec02d805713b1 0x22a071c69d00f2 0x1ae433c808b8b0e 0x1e4081801f0d1e) (w 0x60c070805681e7 0x38c05e80bb01e6 0x7c347869d08ce 0x7e4268829881c3)))))) (q (q (q (q (q (w 0xb3c2f884330db2 0x1c12071c49102ca 0x10ac1be8343119a 0xe7c1e7882f07da) (w 0x2ec079410d8206 0x1a3c34e894d017a 0x3ce0708079003e 0xfb41be83870e8d)) (q (w 0x23ec1cf80f3105e 0x7c34786b90cf2 0x1a74070806d0206 0xc441ad407980f2) (w 0x3ce0b281d281c3 0x176a0bfc2cb13a9 0x58c15c41839406 0x82e23381d7803a))) (q (q (w 0x27aa106c0c70039 0x6fe1f688fb037e 0x52e03c801f0295 0x52a107c07100ad) (w 0x52e00f86910e06 0x6de16781b7002d 0x7c0a5869300f2 0x7240f684e88297)) (q (w 0x19c0a1421980f2 0x19e100818902fe 0x19c037c07100dd 0x31c107801c80cf) (w 0x119c2e7880700ce 0x72400f81ed00fe 0x19440a5865f00f2 0x1e410c85230a52)))) (q (q (q (w 0x424233806680ff 0x35c0b380b90bba 0x3242c640c78206 0x29405385390172) (w 0x169c1e78103105e 0x1ad435e867d018e 0x724015801f0d3e 0x52c10c852300fe)) (q (w 0x52a063c07903da 0x16c02b40c98f22 0x15e4b680db0bae 0x19402dc5390279) (w 0x16a09ec29101ba 0x2ec05e813d014e 0x199434c80570172 0x1e40f6814b0192))) (q (q (w 0x15e063807f0522 0x119c033820f12b1 0x7240f680fd00ee 0x148c02b8103003e) (w 0x7e03f80790432 0x15e0b081d90bbd 0x72412884d500ea 0xbf4154803303da)) (q (w 0x148c00f86a10eda 0x16e03f80790432 0x16a02bc03300ad 0x7c35080571266) (w 0x72410c852303da 0x40c045405780f2 0x15c05d80bd07d6 0x1a0435086c10206))))) (q (q (q (q (w 0x1fc10c8523003e 0x163200fc14b00f2 0x8b41468295061a 0x16e028807880af) (w 0x19e03c802b0caa 0x19c03c802b0181 0x1d601e801c80cf 0x6fc067848b00ad)) (q (w 0x1e6c1e787710912 0x19741e7831b0756 0x7c02d864b0cae 0x194202bc0670296) (w 0x43202bc05700b6 0x51c1e78903103e 0x52c00f806700ae 0x16e17c8a4c80af))) (q (q (w 0x15c02881b70cbd 0x6dc35b405180f2 0x19e03c802b00ae 0x27a403bc471025d) (w 0xc6c081806d129a 0x7c0288067088e 0x24ec376407f8296 0x29c29c8917024e)) (q (w 0x1c141b8815702b2 0x1fc09587dd127a 0x111c028810300da 0x52c033831b003e) (w 0x7c0a5806700b6 0x15c0db86a0803f 0x109200fc079003e 0x3a400e405183a2)))) (q (q (q (w 0x16e14b889680af 0x19e46983c71419 0x1e618f805f0675 0x5e4188822903e9) (w 0x19dc01e80eb003a 0x1b4485844f073a 0x7c38280a513d2 0xfac0528814807b)) (q (w 0x27a4382858700ba 0x1a03fc01f1216 0x1e06e805f00ca 0x22e18f8159084d) (w 0x2fc2cd84730671 0x3064e28924817f 0x8b2063c5990d7d 0x34403b40c99122))) (q (q (w 0x1b4c13e87e680ef 0x5b443240d1861a 0x154c1ff87e681d3 0x10ac14b834f0c2a) (w 0x64c18d8443021e 0x23f40e340eb803e 0xc8c05f84cd0536 0x166c1a180a7036a)) (q (w 0x43c215829701d6 0x7c2f4831b0886 0x4041c08066817f 0xfba086c38f00cf) (w 0x21c34f87db080e 0x1944086864e810f 0x54344410d80d2 0x11419c41278d6e)))))))) (q (q (q (q (q (q (w 0xfa400b404581b6 0x1a4435a81d502ca 0x7c00a86c8825f 0x127c00b413d8d22) (w 0x1a7c07a86b4828f 0x3d609786b503aa 0x134416781f90531 0x6600c84330db2)) (q (w 0x1ad40ea80e30d91 0x3d609780f5073a 0x242c22789e9075d 0x4ac1b8824b00da) (w 0x51c35a412f803e 0x1d435f414b8d22 0x28ec109842f0022 0x40c32e887108ce))) (q (q (w 0x4ac0aa8371025e 0x17740a586ab0496 0x242c227869f010e 0x1a4400f80f500da) (w 0x39405040758d6a 0x2e41c88223015a 0x2394160801d0906 0x5e409181290f1a)) (q (w 0x11444a3815502da 0x1b4485844f07ea 0xb02043c3cf003e 0x33c06340a1872e) (w 0x4ac09780a1017a 0xf3c30080870d56 0x1ad4036890b089e 0x1d407a869f003e)))) (q (q (q (w 0x92c0aa8948810f 0x1aac1e384d109aa 0x90c0f5808d0efa 0x1b24248865d105a) (w 0x1dc1d686aa811b 0x1c144f4878f025e 0x242c227808d0206 0x21c36486b501ea)) (q (w 0x1d634f801f00ea 0x21e34481a30ca9 0x23608e81470ca5 0x1a1c0f9817d0415) (w 0xe2046c08d0c9e 0x16400e813b00e2 0x3cc23385cf026e 0x75408e80cb021a))) (q (q (w 0x634017820a80b3 0x193c0ca81f30096 0x754046844900b2 0x7c381808702ca) (w 0x223c0bd402f80ea 0x342025c4f11056 0x12c0c387030536 0x12e00f844f00da)) (q (w 0xbe017883d00ea 0x1540be807b01e5 0x42c28c405583aa 0x1660ca81f30576) (w 0x194439181d5128d 0x1dc434c40718caa 0x164038407b88d6 0x12a043c02f00ea))))) (q (q (q (q (w 0xbc03a808700f6 0x193a017c0750e06 0x1a4a025c65f002a 0x21e0ea81e3023a) (w 0x12a033c06900cd 0x6c2034c01f010e 0x51c03386ad0256 0x41400a86c1071e)) (q (w 0x7c034806d089e 0x1d408280150d42 0x1a600f802f024e 0x19c01c806f0bbd) (w 0x19fc0798467026e 0x541c780cb0066 0x124400c403983aa 0x59402a80390d26))) (q (q (w 0x6600f812703aa 0xe634280150d41 0xf200cc01f0032 0xaa423386ad1352) (w 0x40c4e1878f025e 0x32c00a82910d42 0xc5a01ec019003e 0x1e3c1d481090172)) (q (w 0x1a1452381030d0e 0xf434985d5059e 0x91426f8171024e 0x1a400c82d30522) (w 0x6600f802f00ea 0x65435b80330185 0xf635b865f03aa 0x65429381f30241)))) (q (q (q (w 0x75407140558caa 0xf400c839d00aa 0xe7c108403d805e 0x1a5c02ac10311f6) (w 0x1a82034c2910cda 0x38c148868100aa 0xbc03a806903aa 0xf601e8019073a)) (q (w 0x15635b80a90ca9 0x74a037c12b0235 0x120c499801d02da 0xfd422888e50f1a) (w 0xa6c233806f0d5a 0x1a84019807f0202 0x7c227806d0d82 0x20c4e581a0810f))) (q (q (w 0xfd4228801d00fa 0x194c07484670752 0xb3c05481710b9e 0x1bc00f844f09be) (w 0x1fc07e81010536 0x21c0a8806d089e 0x641ce801f00aa 0x1be03a803d005e)) (q (w 0x1bc358803b1095 0xbc03a8055010e 0xf42278019073a 0x40c03f403b803e) (w 0xa6202ac2d30d62 0x114424e8149034e 0x3a434a801d0e5a 0x1a8416784670616)))))) (q (q (q (q (q (w 0xb4c0b88291077e 0x1a402a801f09be 0xf401d809f0146 0x1d40178019073a) (w 0x19740d186908033 0x1b4c18f805a805f 0x110c2b8830d0a72 0x161c3a7886a8077)) (q (w 0xf2c0c0403d86fa 0x122c3f388b307fe 0x7c22184f1007a 0xec27888c4807b) (w 0x29c41e803d0536 0xba01dc01f014a 0x59c059403d80b2 0x194202ac6510c9e))) (q (q (w 0xf432580550076 0x12a017c02f0032 0xbc00f81050346 0x44c28487ec805f) (w 0x15dc4be81ef07e6 0x15b42b488110ab6 0xab43f6403b803e 0x26401d403d80e6)) (q (w 0x1c33b8289042e 0x256c06b899f107a 0x40c06e806500be 0x1e00f8443007a) (w 0xed440883c71049 0x62c3308425071e 0xf400382fb05fe 0x3744ad80b900be)))) (q (q (q (w 0x110c26f810301ae 0x6434f801f107a 0x16441874007805e 0x11dc2c3804503fe) (w 0x5dc4e181750556 0xf408180a5014e 0xee00f883d0886 0xd8418f803f0809)) (q (w 0x1562b685910a72 0x20f401d8289122e 0xf408180a5014e 0x1fda01dc01f0886) (w 0x56c3f284230666 0x110c02f82330ac2 0x46406d4059803e 0x6ac11584cb00b2))) (q (q (w 0xec147802502ee 0xf408180a5014e 0x9633e801f0886 0x164429c831f0809) (w 0x110c02a85708077 0x1c012869e807b 0xbc3818019005e 0x1a2c00a86c0800f)) (q (w 0xe400f821f004b 0x7c0178007027a 0x13340e780b6800f 0xf3c38487b30b1a) (w 0xc6c23680eb0886 0x11b4075869f003e 0x1b5a017c01f0636 0x1a7a02ac3cf04e6))))) (q (q (q (w 0x15602a8059817e 0x7c18d846d005e 0x3ac486869e805f 0x7c18d846d005e) (w 0xc6c2368054805f 0x257a017c02f003e 0x14e426583f30aba 0x37405e806506ea)) (q (w 0x7c2f4844301ae 0x20b408a865c80ab 0xf9c3fa822e80b7 0x19419c833b0052) (w 0x1a618d801f0886 0x14b42c8805f0809 0x81202fc5590aba 0x17d421287c30086))) (q (w 0x4d411784cb099a 0x7c18d846d0886 0x1a402f82950087 0x16c0c981df0f32) (w 0x7c18d85e90886 0x16e02a80fd005e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026874047126208553),(3,5771796520),(4,84030527453283572114432018),(5,1805979735667294212),(6,125358822285364),(7,70124671235668553455927336),(8,1687685),(9,15504023604),(10,17114521721),(11,206),(12,835637),(13,2150190462048136699010205729857577),(14,9798992004),(15,983093),(16,4362502177),(17,468412297619251205),(18,69277353599062),(21,2040039),(22,136901949448244),(23,572013783363895349),(24,8449478081654073696308),(25,17047003262),(26,4686036002956274024500),(27,1459221260285812740),(28,69277353508950),(29,1002762867692947678458829406212),(30,20106723626700437163576500530549243908),(31,544992186538917895),(32,12483674284),(33,48518911181952909616756324953988694020),(34,257517522585535260899573563396),(35,12685000756),(36,104465953792135),(37,864760405808562240),(38,138000320208948),(39,5030626903733235826676344869232760),(40,4095645615356193062959),(41,8296218610373591283925456662110224),(42,31133049885812241859870740),(43,1026939472229482628),(44,38387305946431646738169909),(45,255044967753944732975503835156),(46,47831507533831),(47,88557653659937368707317764),(48,544992182982221831),(49,22542136016901),(51,968389375585689617),(53,468410098126192657),(56,7084121737538075885608),(57,572014334193311791),(59,257521754526898219993190801412),(60,57181517512711),(61,69827377848407),(64,314473646126955815360006520848),(69,495453140527947783),(71,38387453479834795056046100),(72,314474250737655756293862178860),(73,172883715272948066173715475661048672256032),(75,29140346839060),(77,563017030140936269),(78,1220660),(79,68723839246356),(84,2089153),(85,10000425012),(87,81922609872948),(88,10000310324),(89,118210385412112),(90,932349589020999830),(96,57180443664405),(100,563009331076177940),(102,118206560108584),(105,1416241616946128259159331978041594020624482310),(106,1031422182813761588),(112,1130529415048102021),(115,136901949571124),(118,314474552821496182661750202385),(119,468410098394669092),(120,140200684978184),(123,12953526324),(124,4021840609816753848364),(125,1761425),(127,2555883222683184024679523463741444),(130,117656200593472),(135,572025879065714767),(136,125906698272808),(139,563016480653418504),(143,3210044253487996764201),(152,1220742),(153,9150233644883486949408),(156,95118829191208),(158,69277554753589),(159,90718635196456),(160,125905154768936),(161,101166748106902),(162,136904835899432),(166,262474724126350168241903837204),(167,15638241320),(169,9408965508354960506966),(174,66525822763049),(175,11745419304),(177,11208286248),(179,6509723665),(183,562979093499682836),(185,468430992672219143),(193,74958714018885523143622697),(194,1031425479670136872),(198,8560118009300832780328),(199,2555858464184223903071265800699922),(200,8560118003803140194344),(201,68723436593172),(205,37480611406061045989883948),(206,11953940561512599298098),(207,12013690932),(210,69826370871355),(211,140204578291884),(212,12953559214),(215,136901613223976),(217,490925348289355796),(219,2089209),(220,12819341489),(221,936843840987472014),(222,17614380473222771239911257080391139336),(224,4685941425711475925000),(225,66525151658025),(226,101167016558644),(229,1564844),(230,140199410892852),(235,869295892951236648),(237,101166815035444),(239,38085775548871432930517058),(246,16711622696),(251,257511477366028790703046410246),(254,139652406165520),(257,4649056922773817245740),(258,33551602465282556351012870),(259,12415565864),(260,136902151184436),(262,10134634628),(269,1466420),(275,136901815468084),(281,1769950940997263366),(284,828760198978109492),(287,846774597487591476),(288,846777896022474804),(293,55528894308390),(300,1581108),(302,16711622708),(308,572025879132758024),(311,468430991934496847),(317,59928820097061),(320,262472306053458114634320543810),(321,311992023466418580665611681858),(322,1044961020786090036),(333,8389091381),(335,101165137297460),(336,846777896961876020),(339,136900204724276),(345,869295895099048086),(346,572025878663061551),(348,106115221471367),(360,140204511453359),(390,3910998008641085620268),(406,106115489890356),(423,572025875709927444),(440,3557064723),(441,314474552821482664165749669932),(454,1801492083522560018),(458,126452159684713),(463,53332153065504),(464,1031425481684066356),(476,103366442246196),(492,311992929976338370547801489474),(512,136904768684084),(513,486445391383175204),(514,11953958589105315053572),(517,136347495432244),(535,29140413915141),(540,4021858611570007154696),(553,122408425186410818081144864),(555,82473305399348),(563,147),(566,66527634972742),(570,4464575992130506661895),(571,14905541226988472623148),(574,563017030409134125),(583,1648386740299874350),(662,1751936540138848260),(668,1823994134176776196),(669,572025876515348512),(674,3252501),(678,2662705),(679,3252503),(682,2875675),(683,3350817),(691,3350823),(693,1787960941393371154),(694,1783483730447679532),(696,1819512527466643500),(701,3350833),(707,6510190624),(712,3318085),(718,1751969531729395758),(719,3318111),(720,468430988847120391),(756,6912925715),(762,495453140528414807),(783,2150098844208105591415721020260358),(806,16644685944),(819,17282012711237326575327518455906025508),(823,2150190453584585897409895756611588),(827,3173137230899041058820),(829,1116972980930379896),(851,32040297616812779986280454),(861,441397847553171506),(873,69827377741886),(875,56631157776406),(883,140200082030742),(886,454896551270432809),(892,69825297096763),(898,2751725588),(906,4058752127208035762198),(909,32038895664264827462058000),(939,57177826205734),(952,572025879535558743),(960,140204511707358),(961,55615273738284145050394711),(967,2751725590),(975,1639370194458026028),(978,16711983297),(993,56630687973398),(1011,69827377872958),(1021,8389140539),(1032,32038674249289998237229062),(1033,96114288681857373589422126),(1036,1148548762098712766),(1041,876604),(1042,69825297129531),(1044,1117010915222388856),(1054,107),(1063,572024229395554336),(1069,562985690569449504),(1070,468429889805295621),(1084,127558852821167),(1089,549493036112060435),(1096,68726724984883),(1102,3837215527148640845832),(1110,8389492827),(1115,127005942497455),(1119,563007134804754509),(1126,1842008535035191302),(1144,88859885128367218314510359),(1149,53332421566496),(1152,57177826205732),(1154,5839020054),(1157,8120721449),(1158,69825498636353),(1160,140754602811582),(1163,14905446628856040955950),(1164,8523538499),(1180,118478567708927282362253318),(1185,140199679279254),(1196,10134519904),(1209,31435871780664538833403927),(1210,10134519932),(1211,127005539819670),(1243,571992889958408224),(1249,53330676531260),(1264,116005389713495),(1266,1040435979876712583),(1273,104465551376519),(1275,127006345150599),(1280,3173213815732541898756),(1298,7121271972646771007575),(1318,56630687858729)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731387 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x132c2fa82050849 0xa4118822f052a 0x110c00080650672 0x7c0c9831b08da) (w 0xa540d980c88003 0x77c000805f0086 0x17a4221831b0326 0x40c02d4001803e)) (q (w 0xbc000869f00aa 0xd7c028818e8003 0x1f0c38a84c90712 0x17a418d84430dae) (w 0x8cc49c4029803e 0x29c01480bd00ee 0x110c18d802f0002 0xd3c2474001803e))) (q (q (w 0x7442b388110b7e 0x17d421288f10326 0xbfc33e89050182 0x11b40008341000a) (w 0x6422180070636 0x25c0cd4001803e 0x2404118821500e6 0x40c2218129085e)) (q (w 0x1aea002c01f0e0a 0x1e048819b0832 0xdc404c822d024a 0x3640028677042e) (w 0x1b40e0890b107a 0x7c38281030886 0x107c3f34005863e 0x5bc38d830d02f6)))) (q (q (q (w 0x70441e80050326 0x40c0b3844300da 0x8b2002c01f0e0a 0x5cc38d84cb0df2) (w 0xbe00f844300c2 0xbc30f86f90335 0x49404b8900805f 0xbc0c983728087)) (q (w 0x40c002815d07ce 0x10c06c870502ce 0x1b40e0890b107a 0xf5a002c01f0886) (w 0x2804003402f89ee 0x3640cd8215085e 0x704021831f0c3e 0x110c485883d00da))) (q (q (w 0xbc2874007803e 0x167c3ab841f011e 0x1c48b82d505b2 0x1c1418f83190c3e) (w 0x704485883d0086 0x1400f844300da 0x8b42658172800f 0x2240bd402f8c3e)) (q (w 0x133c2ab841b020e 0xa0401b83c10b26 0x85413a86f9085e 0x1c14048819b0912) (w 0x7040178005029a 0x1b406c8043107a 0x5741a584431216 0xde00f80070386))))) (q (q (q (q (w 0xb642c880230809 0x1c0e18037122e 0x704017814d0e0a 0x1b406c8043107a) (w 0x1e00f84431216 0xf5c19f80f91159 0x1444287859f0912 0xa342788571061a)) (q (w 0x1401780070522 0x242c41e81c1029a 0x110c021806d01b2 0x59c0fe4005803e) (w 0x7c0028105002a 0x1408280150d42 0x40c01c4007803e 0x643828005000e))) (q (q (w 0x7c2002c001003e 0x18401f819d0a9a 0xfbc33b80450702 0x1e3c01e8587042a) (w 0x242c41e806d0382 0x6f2003c01f0886 0xe3426740238cde 0x5ec20f841d0a1a)) (q (w 0x8cc005857703e2 0x8c27c8215063e 0x29c05281c1107a 0x7c221890b00da) (w 0x15ec0f880608017 0x10142c785930a5a 0x5741f386f90dda 0x40401182150016)))) (q (q (q (w 0x70405280a7000e 0x110c485883d00da 0x92c01d4007803e 0x242c221866f0ae2) (w 0x294053806d003e 0xa6c003869e8017 0x20f403681c10016 0x204a003c01f0886)) (q (w 0x16142638405083e 0x2334119822b0b26 0x16840bc8403035a 0x65c09284391202) (w 0x70448580a7000e 0x1e00f844300da 0xf141eb855501bd 0x6944e182790912))) (q (q (w 0x85441282ab09f2 0x49407740238512 0x20f400380230016 0x1b400f84430382) (w 0x19c0fe4007814a 0x541c786a10047 0x7c0038443020a 0x2c337889c805f)) (q (w 0x1b400f890b0886 0x1672005c0a5014e 0x1e4045858f06f6 0x161c0228677033a) (w 0x242c22181030f1e 0x1bb401c806d003e 0x2c0cc8289042a 0x9405280a7005e)))))) (q (q (q (q (q (w 0x8aa005c01f000e 0x24040d6813d1122 0x1c00581250872 0x7c00c8443000a) (w 0x162002c00100da 0x29341a5801b079e 0x110c0ae826f1216 0x1e00f831b08da)) (q (w 0x3e42ab81e700a5 0x9ec2d989010326 0x242c34f88ad0f3e 0x2e021834b003e) (w 0xf64005809f0d3d 0x1c1402183e7029a 0x9bc526834b0036 0xc6c236844302ba))) (q (q (w 0x2e00f890b000e 0x2c05380ff00ed 0x9bc1a580070052 0x1418d8a4d02ba) (w 0x6422180011216 0x2d40204001803e 0x20c1c181bb0396 0x19c07d85dc800b)) (q (w 0x1a441c78013072a 0x2e48680078002 0x86c37383a112e9 0x47c0e140198002) (w 0x1ad418d8019040e 0x1b24003867d0026 0x1e34f80010016 0xc6c06d802700ed)))) (q (q (q (w 0x2e0368a4d0e0a 0x400382590cb9 0x6603380b2800f 0x2ba003c0070d89) (w 0x4440c2800f02c6 0x5140d781410436 0xa12007c0070002 0x76c14f81430732)) (q (w 0x100403680db0172 0x974081800f08ba 0x4003865d0d3e 0x115a003c0070f4a) (w 0x2ac11c400f8002 0x7da00dc001033e 0x6e4024401f8002 0x58c103818d0322))) (q (q (w 0x74012c14f0002 0x86c10383a10036 0x9e00081410222 0x2542a2854f0011) (w 0x26dc29d80db0ada 0x20f4010870510b6 0x1942004c00100da 0x24327838f0032)) (q (w 0x40138259000e 0xe3c00a80228033 0x7407081528047 0x7344a1816903ba) (w 0x72c0118693077e 0x86c06a803908ce 0x8406d80b9013a 0x1b400c82590096))))) (q (q (q (q (w 0x27ca00cc001004e 0x8e000821b02d2 0x47c0e183a307d5 0x1b401080db1216) (w 0x8400586970002 0xe6a014c0011216 0x57418483e713c2 0x1954005831b149a)) (q (w 0x4c1fc8259013a 0xe741df80011216 0x4c01380190052 0x1942005c00107f2) (w 0xa4005800104b2 0x9c00983f90032 0x2e013844f0002 0x6c1d080250cf5))) (q (q (w 0x86c0a082070222 0x60a00cc0010016 0x6411f828701f6 0x274005821b0d3a) (w 0x1ac2ed401b8002 0x111c00d812301f6 0x2c00986b30032 0x4e005868f0002)) (q (w 0xc415983a11051 0x1a3c009865b01ee 0x4e000800b0436 0x72c00281fb009d) (w 0x27406a800f002e 0x4cc24380b90212 0x86c1e7877101b6 0x1b400980070042)))) (q (q (q (w 0x16000800b0032 0x8c16880e10cf5 0x35423381cd0c9a 0x2c167821b013a) (w 0xefc00286c70002 0x1a740058013073a 0x4005840b0016 0x119c106829e800b)) (q (w 0x86c1d08001013a 0x16000800504ba 0x822003c0010471 0x407b400b8002) (w 0x4e000823e801f 0x27200bc0010481 0x405540198002 0x8e00080b08037))) (q (q (w 0x89a012c0010435 0x407340278002 0xbe000829e8053 0xa9a018c001008d) (w 0x40ed40378002 0xee000856a8073 0x3201ec0010659 0x4001400d8002)) (q (w 0xfe00081c48007 0xa82016c0010059 0x41dc40418002 0xd600080348087) (w 0x972022c00104b1 0x409f40478002 0x8600080208093 0x4e2025c001040d))))))) (q (q (q (q (q (w 0x4078404f8002 0x14e00080cc80a3 0xb2000c0010099 0x114c23b402d8552) (w 0x213c076808105be 0x13c42c3853b08fa 0x10c020801c809b 0x14c098802e8083)) (q (w 0x10e06580030096 0x13c1438019002d 0x9440a182a905ba 0x32c001804b0072) (w 0x5e0028021004a 0x8e0118049000d 0x1a1c001804d0d21 0x8441e80170cc2))) (q (q (w 0x3140174017800a 0x14c011801d0036 0x1a7a00dc0250096 0x5c342801b0012) (w 0x1944021864e8013 0x2602280050012 0x5e0af82cb049d 0xbc12981630261)) (q (w 0x9401189750037 0x2434004401d8096 0x1c40258782805f 0x7600e802f0012) (w 0x7600e802f0cb5 0x5e0128017007d 0x197200ec01d03da 0x216c049402f805e)))) (q (q (q (w 0xf3c278809b056a 0x40c004891900f6 0xe432b80348073 0xbc004801d079e) (w 0x9401181d6803b 0x76022801c805f 0x256400d40358d3e 0x94025801b8046)) (q (w 0xe243334023803a 0xec096885d099e 0x220c06b40398a72 0x43c01c80bb0716) (w 0x174227866507e6 0x11f44db856d0ae2 0x14ec34c869509e2 0x2400e86510042))) (q (q (w 0x2ec3c74039800a 0x14e400f80628077 0x15c401c86a70076 0x8c22789b700ba) (w 0x1a5423e80210a76 0xd427886990cca 0x14004801d0ca2 0x9400e801a8047)) (q (w 0x25cc369401b808e 0xa412982a902aa 0x36c02380250172 0x24010869507e6) (w 0x1400e802b0d2e 0x1a5c00d844100da 0x1944011869d0056 0x1400e80350d2a))))) (q (q (q (q (w 0x8e007802e8037 0x11d41f985e901a5 0x1a5400486990cca 0x102014c005003a) (w 0x1a5c45b89e50352 0x9a408b82bb0052 0xefc006802300da 0x1a74012800f0892)) (q (w 0x1a5401a8009073a 0x36002801b003a 0x2400e8a250d29 0x2c34b8005004a) (w 0x7400d800d0056 0x2e02580168013 0xc2006c0a90cb5 0x77c00986b712ee))) (q (q (w 0x36c36480a30172 0x94356868101ba 0x24001802100da 0xb7200bc0050016) (w 0xdc1438131005a 0x8400b86c7004e 0x5a415c40178012 0xf400381a90262)) (q (w 0x9400b865f001e 0x1e00480330d42 0x3e45f88fb0505 0x242c001805d003d) (w 0x1c1403680db012a 0x5e002800b089e 0x80c00b87fb0d3d 0x4c14382dd1046)))) (q (q (q (w 0x5e40f481e50246 0x2e44a181550eae 0x113c38280a301b6 0x84012806d000e) (w 0x3a009c0090016 0xe7c33c86b307e6 0x2400586a9089a 0x12d40f0400f800a)) (q (w 0x69c43c808502d6 0x24443c088190002 0x6402b801107c6 0xb3c01289f70922) (w 0x1b140078001800a 0xc1ce8021077e 0xe0db80050016 0x4c00181b70d39))) (q (w 0x432a4003800e 0x144329865d03be 0x54082890b00da 0xefc00280090016) (w 0x32000c4df002a 0x1c0018001036e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h91 h100 h106 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
  have u56 := (R u120 Z2859 120)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2731387 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z1221 120),(R (R Z2562 u58 58) u178 178),Z4003⟩,⟨(R u79 Z334 79),(R u85 Z1490 85),(R Z2777 u56 56),Z4101⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u12 Z795 12)⟩,⟨Z1019,(R u36 Z2029 36),Z3598,Z1019⟩⟩,⟨⟨(R u1 Z37 1),(R u121 (R u91 Z1274 91) 121),(R (R Z2615 u59 59) u179 179),Z4024⟩,⟨Z455,Z1537,Z2852,(R Z4140 u112 112)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R Z3263 u123 123),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1064 85),Z2185,Z3670,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1340 u122 122),Z2651,Z4044⟩,⟨(R u91 (R u79 Z550 79) 91),Z1588,(R u120 Z2911 120),Z4160⟩,⟨Z924,(R u37 Z1878 37),Z3412,Z924⟩,⟨(R u85 Z1109 85),(R u37 Z2287 37),Z3854,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u91 Z1427 91),Z2688,Z4083⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z3096,(R u79 (R u78 Z645 78) 79)⟩,⟨Z969,(R u37 Z1974 37),Z3500,Z969⟩,⟨Z1180,(R u79 Z2427 79),Z3981,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1225,Z2583,Z4007⟩,⟨Z373,Z1501,Z2823,Z4126⟩,⟨(R u79 (R u78 Z805 78) 79),Z1712,Z3226,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1033,(R u57 Z2076 57),Z3611,Z1033⟩⟩,⟨⟨(R u1 Z45 1),Z1305,Z2626,Z4028⟩,⟨(R (R Z484 u14 14) u42 42),Z1553,(R u120 Z2894 120),Z4145⟩,⟨Z897,Z1809,(R u120 Z3308 120),Z897⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3755,Z1076⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1375 91),(R u36 Z2661 36),Z4049⟩,⟨(R u79 Z556 79),(R u79 Z1595 79),(R u57 Z2926 57),(R Z4167 u126 126)⟩,⟨Z928,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3418,Z928⟩,⟨(R u21 Z1130 21),Z2383,Z3899,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1435,(R u37 (R u21 Z2710 21) 37),Z4087⟩,⟨(R u110 (R u78 Z706 78) 110),Z1650,(R (R Z3100 u122 122) u123 123),(R u110 (R u78 Z706 78) 110)⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),Z3517,(R u91 Z979 91)⟩,⟨Z1193,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3987,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1229,(R Z2591 u122 122),(R Z4013 u126 126)⟩,⟨Z404,Z1513,(R u120 Z2837 120),(R Z4131 u126 126)⟩,⟨Z830,(R u106 Z1758 106),(R (R (R Z3234 u59 59) u64 64) u191 191),Z830⟩,⟨Z1039,(R u121 (R u106 Z2100 106) 121),Z3639,Z1039⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2641 u123 123),Z4033⟩,⟨(R u78 Z502 78),(R (R Z1579 u15 15) u27 27),(R u120 Z2899 120),Z4149⟩,⟨Z903,(R u36 Z1819 36),Z3319,Z903⟩,⟨(R u21 Z1081 21),Z2214,Z3816,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1390 91) u123 123),(R u120 Z2674 120),(R Z4070 u112 112)⟩,⟨(R u12 Z567 12),(R u79 Z1599 79),(R u121 Z2939 121),(R u12 Z567 12)⟩,⟨Z932,Z1958,Z3427,Z932⟩,⟨(R u21 Z1142 21),Z2390,Z3904,(R u21 Z1142 21)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u101 (R u85 Z2736 85) 101),Z4091⟩,⟨(R u79 Z764 79),Z1656,(R u57 Z3106 57),(R u79 Z764 79)⟩,⟨Z989,(R u101 Z1998 101),Z3524,Z989⟩,⟨(R Z1206 u56 56),Z2488,Z3991,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1256 u27 27),Z2606,Z4017⟩,⟨(R u1 Z421 1),(R Z1524 u14 14),(R u120 Z2841 120),(R Z4135 u112 112)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1771 36),(R Z3258 u123 123),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1050 21),(R u106 Z2158 106),Z3663,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1336 u122 122),(R Z2646 u123 123),Z4040⟩,⟨Z512,(R u91 Z1584 91),(R u120 Z2907 120),Z4156⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3325,Z920⟩,⟨(R u85 Z1104 85),(R Z2221 u123 123),Z3821,(R u85 Z1104 85)⟩⟩,⟨⟨Z139,(R u91 Z1421 91),(R u120 Z2680 120),Z4074⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1620,(R u121 Z2943 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z946,(R u37 Z1969 37),Z3488,Z946⟩,⟨(R u85 Z1158 85),(R Z2406 u15 15),Z3913,(R u85 Z1158 85)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1470 u157 157),Z2753,Z4097⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),(R u79 Z774 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2011,Z3550,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),Z2541,(R Z3999 u112 112),(R u120 Z1217 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1222,(R (R Z2563 u58 58) u178 178),Z4004⟩,⟨(R u79 Z335 79),(R u85 Z1493 85),(R u120 Z2792 120),Z4102⟩,⟨(R u12 Z796 12),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u12 Z796 12)⟩,⟨Z1029,(R u120 Z2047 120),Z3602,Z1029⟩⟩,⟨⟨(R u1 Z39 1),(R u121 (R u91 Z1277 91) 121),(R (R Z2616 u59 59) u179 179),(R Z4025 u112 112)⟩,⟨Z459,(R u78 Z1538 78),Z2858,Z4141⟩,⟨Z883,Z1785,(R u120 Z3295 120),Z883⟩,⟨(R u85 Z1066 85),Z2188,Z3701,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1369 91),(R u36 Z2655 36),Z4045⟩,⟨(R u79 Z551 79),(R u79 Z1589 79),(R u57 Z2923 57),Z4161⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z3413,Z925⟩,⟨(R u85 Z1111 85),(R u37 Z2290 37),Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1429 91),(R u120 Z2691 120),Z4084⟩,⟨(R u79 (R u78 Z647 78) 79),Z1639,Z3097,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u91 Z970 91),(R Z1983 u167 167),Z3501,(R u91 Z970 91)⟩,⟨Z1182,(R u79 Z2428 79),Z3982,Z1182⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1226 120),Z2586,Z4008⟩,⟨Z400,Z1504,Z2824,Z4127⟩,⟨(R u79 (R u78 Z806 78) 79),(R u36 Z1724 36),Z3231,(R u79 (R u78 Z806 78) 79)⟩,⟨Z1036,(R u57 Z2080 57),Z3612,Z1036⟩⟩,⟨⟨(R u65 Z62 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2630,Z4029⟩,⟨(R u78 Z491 78),Z1557,(R u120 Z2896 120),(R Z4146 u126 126)⟩,⟨Z898,Z1811,(R (R Z3313 u112 112) u126 126),Z898⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3756,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1378 91),Z2662,Z4065⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z1596 79) 91),(R u57 Z2927 57),(R u91 (R u79 Z557 79) 91)⟩,⟨Z929,(R u37 Z1906 37),Z3420,Z929⟩,⟨(R u21 Z1131 21),Z2385,Z3900,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1438,(R u37 (R u21 Z2716 21) 37),Z4088⟩,⟨(R u110 (R u78 Z707 78) 110),Z1653,(R (R Z3101 u122 122) u123 123),(R u110 (R u78 Z707 78) 110)⟩,⟨(R u91 Z980 91),(R u101 Z1995 101),Z3519,(R u91 Z980 91)⟩,⟨Z1196,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3988,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,(R Z2592 u122 122),(R Z4014 u126 126)⟩,⟨Z405,Z1515,(R u120 Z2838 120),Z4132⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1761 u100 100) u102 102),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1040,(R u121 Z2106 121),Z3641,Z1040⟩⟩,⟨⟨(R u65 Z67 65),Z1325,(R Z2642 u123 123),Z4035⟩,⟨(R u106 (R u78 Z503 78) 106),(R u91 Z1580 91),(R u120 Z2900 120),Z4151⟩,⟨Z904,(R u36 Z1825 36),Z3321,Z904⟩,⟨(R u21 Z1083 21),(R Z2217 u123 123),Z3817,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1391 91) u123 123),Z2675,Z4071⟩,⟨(R u12 Z570 12),Z1606,(R u121 Z2940 121),(R u12 Z570 12)⟩,⟨Z934,(R u37 Z1959 37),Z3428,Z934⟩,⟨(R u21 Z1144 21),Z2394,Z3905,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1452 21),(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨(R u79 Z771 79),Z1657,(R u57 Z3111 57),(R u79 Z771 79)⟩,⟨Z990,(R u101 Z1999 101),Z3525,Z990⟩,⟨Z1213,(R u57 Z2490 57),Z3992,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1265 91) 121),Z2607,Z4019⟩,⟨(R u65 Z434 65),Z1527,Z2849,(R Z4136 u112 112)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),(R Z3259 u123 123),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u106 Z2167 106) u122 122),Z3665,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z87,(R Z1337 u122 122),Z2647,(R Z4041 u112 112)⟩,⟨(R u12 Z516 12),(R u91 (R u79 Z1585 79) 91),(R u120 Z2908 120),Z4157⟩,⟨Z921,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3326,Z921⟩,⟨(R u85 Z1106 85),(R Z2222 u123 123),Z3823,(R u85 Z1106 85)⟩⟩,⟨⟨Z141,(R u91 Z1422 91),Z2682,Z4076⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2944 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R Z957 u27 27),(R u37 Z1970 37),Z3491,(R Z957 u27 27)⟩,⟨(R u85 Z1166 85),(R Z2408 u15 15),Z3915,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u85 Z1475 85),Z2770,Z4098⟩,⟨(R u79 Z775 79),(R u37 (R u1 Z1672 1) 37),(R u121 Z3144 121),(R u79 Z775 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2016 36),Z3551,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1218 120),Z2548,(R Z4000 u112 112),(R u120 Z1218 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z1223 120),(R (R Z2565 u58 58) u178 178),Z4005⟩,⟨(R u79 Z346 79),Z1496,(R (R Z2804 u102 102) u126 126),(R Z4124 u112 112)⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z797⟩,⟨Z1031,(R (R (R Z2059 u100 100) u102 102) u112 112),Z3608,Z1031⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1280 121),(R (R Z2618 u59 59) u179 179),Z4026⟩,⟨(R u12 Z462 12),(R u78 Z1540 78),(R u120 Z2887 120),Z4142⟩,⟨Z894,Z1791,Z3297,Z894⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3703,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),Z2656,Z4047⟩,⟨(R u91 Z554 91),(R u91 (R u79 Z1591 79) 91),(R u57 Z2924 57),(R Z4165 u126 126)⟩,⟨Z926,(R u101 Z1894 101),Z3415,Z926⟩,⟨Z1128,(R u37 Z2291 37),Z3868,Z1128⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1431,(R Z2697 u100 100),(R Z4085 u112 112)⟩,⟨(R u78 Z650 78),Z1643,Z3098,(R u78 Z650 78)⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),Z3505,(R u91 Z971 91)⟩,⟨Z1187,(R (R Z2429 u109 109) u112 112),Z3983,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1227 120),(R Z2588 u122 122),Z4011⟩,⟨Z401,Z1507,(R Z2829 u56 56),Z4128⟩,⟨(R u79 Z811 79),(R u36 Z1728 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 Z811 79)⟩,⟨Z1037,(R Z2086 u42 42),Z3613,Z1037⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2636,Z4031⟩,⟨(R u106 (R u78 Z492 78) 106),Z1562,(R u120 Z2897 120),Z4147⟩,⟨Z899,(R Z1813 u100 100),Z3317,Z899⟩,⟨(R u21 Z1078 21),Z2201,Z3757,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1384 91),(R u36 Z2663 36),Z4066⟩,⟨(R u91 Z558 91),(R u91 Z1597 91),(R u57 Z2928 57),(R u91 Z558 91)⟩,⟨Z930,(R u37 Z1908 37),Z3422,Z930⟩,⟨(R u21 Z1133 21),Z2387,Z3901,(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1446 u76 76),(R u37 (R u21 Z2719 21) 37),Z4089⟩,⟨(R u78 Z718 78),Z1654,(R (R Z3102 u122 122) u123 123),(R u78 Z718 78)⟩,⟨(R u91 Z982 91),(R u101 Z1996 101),Z3521,(R u91 Z982 91)⟩,⟨Z1199,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3989,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1242 57),(R Z2593 u122 122),Z4015⟩,⟨(R u1 Z408 1),Z1518,(R u120 Z2839 120),(R Z4133 u112 112)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1765,Z3239,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1041,(R u110 (R u106 Z2154 106) 110),Z3645,Z1041⟩⟩,⟨⟨(R u65 Z68 65),Z1328,(R Z2644 u123 123),Z4036⟩,⟨(R u106 (R u78 Z504 78) 106),(R u79 Z1582 79),(R u120 Z2903 120),(R Z4152 u126 126)⟩,⟨Z906,(R u36 Z1831 36),Z3322,Z906⟩,⟨(R u21 Z1085 21),(R Z2219 u123 123),Z3818,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1392 91) u123 123),Z2677,Z4072⟩,⟨(R u12 Z576 12),Z1609,(R u121 Z2941 121),(R u12 Z576 12)⟩,⟨Z936,(R u37 Z1960 37),Z3443,Z936⟩,⟨(R u85 Z1156 85),Z2399,Z3908,(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1456 21),(R u101 (R u85 Z2745 85) 101),Z4093⟩,⟨(R u79 Z772 79),Z1658,(R u57 Z3112 57),(R u79 Z772 79)⟩,⟨Z992,(R u101 Z2000 101),Z3545,Z992⟩,⟨(R u120 Z1215 120),(R u121 Z2516 121),Z3997,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1268 121),Z2610,Z4020⟩,⟨(R u65 Z441 65),(R u78 Z1529 78),Z2850,(R Z4138 u112 112)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R Z3260 u123 123),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1060 85),Z2170,Z3666,(R u85 Z1060 85)⟩⟩,⟨⟨Z88,(R Z1338 u122 122),Z2649,Z4042⟩,⟨(R u12 Z521 12),(R u91 Z1586 91),(R u120 Z2909 120),(R Z4158 u126 126)⟩,⟨Z922,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3327,Z922⟩,⟨(R u85 Z1107 85),(R u106 Z2252 106),Z3824,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u91 Z1424 91),(R u120 Z2684 120),(R Z4077 u126 126)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨(R Z962 u27 27),(R u37 Z1971 37),Z3495,(R Z962 u27 27)⟩,⟨(R u85 Z1168 85),Z2425,(R Z3916 u126 126),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1482 85),Z2771,(R Z4099 u126 126)⟩,⟨Z777,(R u37 (R u1 Z1677 1) 37),(R (R Z3155 u109 109) u126 126),Z777⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z2022 36),Z3557,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1219,Z2551,Z4001,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z1224 120),(R (R Z2567 u58 58) u178 178),Z4006⟩,⟨Z353,Z1500,Z2806,Z4125⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),Z3211,(R (R Z801 u14 14) u15 15)⟩,⟨Z1032,Z2064,Z3610,Z1032⟩⟩,⟨⟨(R u1 Z44 1),Z1288,(R (R Z2619 u59 59) u179 179),Z4027⟩,⟨(R u12 Z473 12),(R u78 Z1543 78),(R u120 Z2889 120),Z4143⟩,⟨Z896,Z1808,(R u120 Z3299 120),Z896⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3752,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1373 91),(R u36 Z2657 36),(R Z4048 u126 126)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1592 91),(R u57 Z2925 57),Z4166⟩,⟨Z927,(R u101 Z1896 101),Z3417,Z927⟩,⟨Z1129,Z2382,Z3898,Z1129⟩⟩,⟨⟨(R u12 Z158 12),Z1433,Z2700,(R Z4086 u112 112)⟩,⟨(R u79 Z656 79),Z1647,(R (R Z3099 u122 122) u123 123),(R u79 Z656 79)⟩,⟨Z972,(R u101 Z1986 101),Z3506,Z972⟩,⟨Z1188,Z2444,Z3984,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1228 120),(R Z2589 u122 122),Z4012⟩,⟨Z403,Z1511,(R Z2830 u56 56),Z4130⟩,⟨(R u78 Z817 78),(R Z1737 u42 42),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z817 78)⟩,⟨Z1038,(R u121 (R u106 Z2093 106) 121),Z3632,Z1038⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2639,(R Z4032 u126 126)⟩,⟨(R u106 Z495 106),(R (R Z1574 u15 15) u27 27),(R u120 Z2898 120),Z4148⟩,⟨Z901,(R Z1814 u100 100),Z3318,Z901⟩,⟨(R u21 Z1080 21),Z2205,Z3810,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1389 91) u123 123),(R u36 Z2667 36),Z4069⟩,⟨(R u12 Z566 12),(R u91 (R u79 Z1598 79) 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z566 12)⟩,⟨Z931,(R u37 Z1911 37),Z3425,Z931⟩,⟨(R u21 Z1140 21),Z2388,Z3903,(R u21 Z1140 21)⟩⟩,⟨⟨Z173,Z1447,(R u37 (R u21 Z2720 21) 37),Z4090⟩,⟨(R u79 Z761 79),Z1655,Z3105,(R u79 Z761 79)⟩,⟨Z985,(R u101 Z1997 101),Z3522,Z985⟩,⟨(R Z1205 u56 56),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3990,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1245 57),Z2594,Z4016⟩,⟨(R u1 Z414 1),(R Z1521 u14 14),(R u120 Z2840 120),(R Z4134 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1770 36),Z3241,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1046 21),(R u110 (R u106 Z2156 106) 110),Z3661,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1331,(R Z2645 u123 123),Z4037⟩,⟨(R u106 Z505 106),Z1583,(R u120 Z2906 120),Z4153⟩,⟨Z908,(R (R (R u36 Z1839 36) u44 44) u164 164),Z3323,Z908⟩,⟨(R u85 Z1103 85),(R Z2220 u123 123),Z3820,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 Z1393 91) u123 123),(R u120 Z2678 120),Z4073⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1614,(R u121 Z2942 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z943,(R u37 Z1961 37),Z3475,Z943⟩,⟨(R u85 Z1157 85),(R Z2404 u15 15),(R Z3909 u112 112),(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1458 21),(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨(R u79 Z773 79),Z1659,(R u57 Z3117 57),(R u79 Z773 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,Z3546,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1216,Z2537,Z3998,Z1216⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1271 121),Z2613,Z4021⟩,⟨(R u65 Z447 65),(R u78 Z1532 78),Z2851,(R (R Z4139 u112 112) u126 126)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),(R Z3262 u123 123),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1062 85),Z2181,Z3668,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1339 u122 122),(R u36 Z2650 36),Z4043⟩,⟨(R (R Z538 u15 15) u27 27),(R u79 Z1587 79),(R u120 Z2910 120),(R Z4159 u126 126)⟩,⟨Z923,(R u37 Z1875 37),Z3328,Z923⟩,⟨(R u85 Z1108 85),(R (R (R Z2274 u76 76) u100 100) u112 112),Z3825,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u91 Z1425 91),(R u120 Z2686 120),Z4078⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z3052,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z967 91),(R u37 Z1972 37),Z3496,(R u91 Z967 91)⟩,⟨(R u85 Z1170 85),(R u79 Z2426 79),Z3917,(R u85 Z1170 85)⟩⟩,⟨⟨Z332,(R u85 Z1488 85),(R Z2776 u56 56),(R Z4100 u126 126)⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u12 Z794 12)⟩,⟨Z1017,Z2026,Z3560,Z1017⟩,⟨Z1220,Z2560,Z4002,Z1220⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
