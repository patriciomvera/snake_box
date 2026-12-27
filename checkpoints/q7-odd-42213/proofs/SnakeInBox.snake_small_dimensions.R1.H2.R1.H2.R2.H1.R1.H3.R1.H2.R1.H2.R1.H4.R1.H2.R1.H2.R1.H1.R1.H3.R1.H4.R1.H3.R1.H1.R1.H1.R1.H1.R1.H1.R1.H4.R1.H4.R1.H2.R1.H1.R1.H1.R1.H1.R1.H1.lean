import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2751182 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 15101272279) (lf 3260753)) (node (lf 7674566190327676371080) (lf 136351858458792) (lf 17114587351) (lf 1736788)) (node (lf 10805764239) (lf 15369543813) (lf 17114718439) (lf 10805764239)) (node (lf 100616656707719) (lf 16040845519) (lf 3227907) (lf 100616656707719))) (node (node (lf 11074117765) (lf 1466419) (lf 16846151899) (lf 3342691)) (node (lf 117110136283283) (lf 4094124061) (lf 15504023779) (lf 2031736)) (node (lf 6509830173) (lf 127008023109831) (lf 140753327751344) (lf 6509830173)) (node (lf 468400752277356552) (lf 1843409) (lf 3244315) (lf 468400752277356552))) (node (node (lf 10134610055) (lf 3557179428) (lf 121510733455517) (lf 123154966773776)) (node (lf 12282159251) (lf 4228309039) (lf 61029942616135) (lf 12282159251)) (node (lf 55528088969221) (lf 745549) (lf 17181909208) (lf 55528088969221)) (node (lf 1433773) (lf 14698569875) (lf 3309867) (lf 1433773))) (node (node (lf 11342520453) (lf 105015777091751) (lf 12913288357932669026382) (lf 139649252048936)) (node (lf 12550643867) (lf 4228259873) (lf 57731273498665) (lf 12550643867)) (node (lf 1026915284316102788) (lf 15906513101) (lf 69826371108926) (lf 1026915284316102788)) (node (lf 15906250925) (lf 990909030104334484) (lf 3195205) (lf 15906250925)))) (node (node (node (lf 1204357) (lf 1450033) (lf 16711885013) (lf 3342675)) (node (lf 7674638256168252833928) (lf 4228341811) (lf 53332690051105) (lf 136353804124246)) (node (lf 10403111055) (lf 1026937276964839556) (lf 17114718383) (lf 10403111055)) (node (lf 127005875298439) (lf 1513254010252525584) (lf 3318163) (lf 127005875298439))) (node (node (lf 13221798021) (lf 3959873587) (lf 1810525) (lf 3211631)) (node (lf 117110136283269) (lf 4094009373) (lf 57731139018789) (lf 117110136283269)) (node (lf 794657) (lf 14564253893) (lf 811091) (lf 794657)) (node (lf 101716168335497) (lf 1728595) (lf 3227941) (lf 101716168335497))) (node (node (lf 13355901063) (lf 846777897163571364) (lf 121510330736797) (lf 1179664)) (node (lf 14429642887) (lf 69823216672815) (lf 495453140528414790) (lf 14429642887)) (node (lf 55528894275589) (lf 1794255) (lf 8523833435) (lf 55528894275589)) (node (lf 1417261) (lf 50583239802948) (lf 3309873) (lf 1417261))) (node (node (lf 86321394720901) (lf 855785096552530086) (lf 15101321435) (lf 116560447045686)) (node (lf 981886983818403986) (lf 4161142816) (lf 59930162339885) (lf 981886983818403986)) (node (lf 30239724216359) (lf 5436465223) (lf 1153061709118554302) (lf 30239724216359)) (node (lf 15906349229) (lf 51682885648454) (lf 3211591) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 3288702993) (lf 6376104027) (lf 3277149)) (node (lf 10134659219) (lf 16845873339) (lf 141302345474209) (lf 126458870415456)) (node (lf 999887088542466190) (lf 1468220762757849094) (lf 17248936173) (lf 999887088542466190)) (node (lf 1384489) (lf 123709085573265) (lf 3211529) (lf 1384489))) (node (node (lf 4764803079) (lf 12550840499) (lf 53332555767885) (lf 3342703)) (node (lf 3691175955) (lf 103915996946589) (lf 486445941139210276) (lf 3691175955)) (node (lf 15100813457) (lf 14027366537) (lf 2056419) (lf 15100813457)) (node (lf 6789194545579406164104) (lf 6107619411) (lf 3227943) (lf 6789194545579406164104))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 53332690034775) (lf 117658213859356)) (node (lf 2214780937) (lf 17114325179) (lf 127008828350631) (lf 2214780937)) (node (lf 125905692598437) (lf 6241787981) (lf 17114816699) (lf 125905692598437)) (node (lf 4094009381) (lf 121510599237843) (lf 3178813) (lf 4094009381))) (node (node (lf 918820095555379332) (lf 855784546461073558) (lf 140202833862863) (lf 126456051843126)) (node (lf 103914386186381) (lf 55531042021381) (lf 15906676909) (lf 103914386186381)) (node (lf 56628540203047) (lf 7449731143) (lf 17249067257) (lf 56628540203047)) (node (lf 7449485359) (lf 999917878962176198) (lf 3162443) (lf 7449485359)))) (node (node (node (lf 9463472261) (lf 11879702673) (lf 6376087579) (lf 3211615)) (node (lf 14161240211) (lf 16845856923) (lf 9445746397715736690848) (lf 1867876)) (node (lf 999903581216882830) (lf 13893165191) (lf 17248690353) (lf 999903581216882830)) (node (lf 26940786647049) (lf 14027432081) (lf 3244301) (lf 26940786647049))) (node (node (lf 9597689991) (lf 12550824083) (lf 12839366271999406604316) (lf 3342715)) (node (lf 5838921751) (lf 103915929829532) (lf 129757741858980) (lf 5838921751)) (node (lf 29140078370853) (lf 118760544960648) (lf 1859763) (lf 29140078370853)) (node (lf 828759099802173576) (lf 14698586323) (lf 3162411) (lf 828759099802173576))) (node (node (lf 9740061023700435124228) (lf 34088551858198) (lf 69825498701903) (lf 139648446742556)) (node (lf 262152) (lf 17114325167) (lf 127008761233574) (lf 262152)) (node (lf 99517413499013) (lf 7315497029) (lf 69826438225983) (lf 99517413499013)) (node (lf 3984766962290204639244) (lf 121510330671253) (lf 3211583) (lf 3984766962290204639244))) (node (node (lf 13892722831) (lf 136901614280873) (lf 14967070935) (lf 123159530176596)) (node (lf 8117288054694580748428) (lf 15369609413) (lf 69826438291535) (lf 8117288054694580748428)) (node (lf 10847144912192706764806) (lf 16040730831) (lf 141304291852512) (lf 10847144912192706764806)) (node (lf 4058562945784431820814) (lf 999917328870719638) (lf 3293515) (lf 4058562945784431820814))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 136904298930391) (lf 3293521)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 17114587343) (lf 139652204838996)) (node (lf 12819112087) (lf 125908377247941) (lf 16040911055) (lf 12819112087)) (node (lf 127005875314855) (lf 16040714383) (lf 3252619) (lf 127005875314855))) (node (node (lf 13221601413) (lf 3691421747) (lf 14967070875) (lf 3178861)) (node (lf 99516339626117) (lf 33539064504349) (lf 15436906723) (lf 139654620758136)) (node (lf 6509830173) (lf 127008023044231) (lf 1007715) (lf 6509830173)) (node (lf 97318121824421) (lf 15101206673) (lf 3277083) (lf 97318121824421))) (node (node (lf 11208351879) (lf 4026966052) (lf 123709890928845) (lf 125353990062096)) (node (lf 14429642899) (lf 8523341879) (lf 57731273252903) (lf 14429642899)) (node (lf 29140078338053) (lf 745551) (lf 17181909176) (lf 29140078338053)) (node (lf 1532077) (lf 981902380739747986) (lf 3326251) (lf 1532077))) (node (node (lf 11342585993) (lf 101717107859607) (lf 12913288357382577635406) (lf 100067638165556)) (node (lf 14698127515) (lf 4094042145) (lf 66527500754985) (lf 14698127515)) (node (lf 1026919682362613892) (lf 15906480325) (lf 141304358887647) (lf 1026919682362613892)) (node (lf 12684992677) (lf 990910679573102740) (lf 3227973) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 16711950553) (lf 3178845)) (node (lf 1812127763) (lf 4228341787) (lf 53332622934048) (lf 1753174)) (node (lf 12819062927) (lf 1630279) (lf 140203773452495) (lf 12819062927)) (node (lf 819750800968704134) (lf 15101206735) (lf 3326211) (lf 819750800968704134))) (node (node (lf 1105927) (lf 3691405331) (lf 53332555817045) (lf 3244399)) (node (lf 810733704834072708) (lf 33538661785629) (lf 486445941139456068) (lf 810733704834072708)) (node (lf 6509830161) (lf 13356277897) (lf 811059) (lf 6509830161)) (node (lf 101716705222821) (lf 5839167571) (lf 3309861) (lf 101716705222821))) (node (node (lf 13356032135) (lf 846777897163571348) (lf 1008927827197264028) (lf 92369446043676)) (node (lf 14429905047) (lf 11732696719070832541742) (lf 495453140528414758) (lf 14429905047)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 8523833403) (lf 10773348923201055662084)) (node (lf 3288703013) (lf 6174711890) (lf 3162419) (lf 3288703013))) (node (node (lf 95118293082253) (lf 855785096552530070) (lf 123710025162959) (lf 117659958689846)) (node (lf 51131384569883) (lf 4026925088) (lf 200118431940684) (lf 51131384569883)) (node (lf 56628003282983) (lf 6376005711) (lf 1153061709118423230) (lf 56628003282983)) (node (lf 8707709976289488437388) (lf 51682885648406) (lf 3227975) (lf 8707709976289488437388)))) (node (node (node (lf 4630585349) (lf 3288670225) (lf 6241869907) (lf 3293533)) (node (lf 10403094675) (lf 12819325083) (lf 9445746397716005191888) (lf 136354475212896)) (node (lf 999903581619568790) (lf 1468229558850871302) (lf 17248936145) (lf 999903581619568790)) (node (lf 26940786663461) (lf 14027448465) (lf 3293449) (lf 26940786663461))) (node (node (lf 2617434119) (lf 12148170899) (lf 53332555767837) (lf 3252619)) (node (lf 5838659603) (lf 103916332548268) (lf 130307497681061) (lf 5838659603)) (node (lf 123705863938193) (lf 118761216065732) (lf 2056403) (lf 123705863938193)) (node (lf 828759099802173604) (lf 5839151123) (lf 3260711) (lf 828759099802173604))) (node (node (lf 1140924421) (lf 1499191) (lf 69825498701915) (lf 123155772080156)) (node (lf 262166) (lf 12819292335) (lf 131407143297191) (lf 262166)) (node (lf 99517145063557) (lf 7315529805) (lf 16846119099) (lf 99517145063557)) (node (lf 3020201997) (lf 119311307530389) (lf 3244349) (lf 3020201997))) (node (node (lf 918828891648401540) (lf 101717107974313) (lf 15101321423) (lf 1490998)) (node (lf 121508719730843) (lf 1459212463857246212) (lf 15906480301) (lf 121508719730843)) (node (lf 56628540137479) (lf 7449862223) (lf 141304358969569) (lf 56628540137479)) (node (lf 4228243495) (lf 999917878962176150) (lf 3195211) (lf 4228243495)))) (node (node (node (lf 10000343173) (lf 11879686313) (lf 14967087323) (lf 3244383)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 1859683) (lf 139653278580836)) (node (lf 1318945) (lf 15503909063) (lf 140753462198480) (lf 1318945)) (node (lf 468400752277372964) (lf 15101206733) (lf 3326221) (lf 468400752277372964))) (node (node (lf 10134560903) (lf 1482805) (lf 12839352759550854397980) (lf 85771570872336)) (node (lf 47832446984211) (lf 1564735) (lf 125909249589412) (lf 47832446984211)) (node (lf 55528357437477) (lf 118761216065672) (lf 1728691) (lf 55528357437477)) (node (lf 828759099802157192) (lf 14295916691) (lf 3195179) (lf 828759099802157192))) (node (node (lf 9731907719) (lf 30239925518358) (lf 69825364451415) (lf 117659019165736)) (node (lf 1270064576834273307) (lf 1144019321196298414) (lf 130857387475110) (lf 1270064576834273307)) (node (lf 125906229502117) (lf 7315628109) (lf 69827176546398) (lf 125906229502117)) (node (lf 11879686309) (lf 990910679573217476) (lf 3277119) (lf 11879686309))) (node (node (lf 13892968591) (lf 101717040857256) (lf 17114587355) (lf 125358553464916)) (node (lf 8117414157133615939732) (lf 13758931077) (lf 69826438291503) (lf 8117414157133615939732)) (node (lf 10847144912193109417990) (lf 14966972615) (lf 3162371) (lf 10847144912193109417990)) (node (lf 11879702695) (lf 123709622509781) (lf 3342667) (lf 11879702695))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 16711885015) (lf 3342673)) (node (lf 7674638256168252850316) (lf 4094124083) (lf 9371954918371161194702) (lf 123159664394326)) (node (lf 12819112079) (lf 125907840311429) (lf 16040911023) (lf 12819112079)) (node (lf 127004935774343) (lf 8781650092566125265038) (lf 3260675) (lf 127004935774343))) (node (node (lf 11074183301) (lf 3959857203) (lf 14698569883) (lf 3195245)) (node (lf 117108525670533) (lf 4094074925) (lf 1876069) (lf 2080894)) (node (lf 270353) (lf 1035945575865442438) (lf 1007699) (lf 270353)) (node (lf 101716168335525) (lf 1712273) (lf 3326235) (lf 101716168335525))) (node (node (lf 13355835527) (lf 103916265447589) (lf 123709890928797) (lf 126453501706256)) (node (lf 118209782145171) (lf 8523341871) (lf 61029808365639) (lf 118209782145171)) (node (lf 55528894341157) (lf 181425459019852) (lf 16711876792) (lf 55528894341157)) (node (lf 1532079) (lf 1744981) (lf 3178801) (lf 1532079))) (node (node (lf 756683911430455428) (lf 100617327796375) (lf 123710025195735) (lf 1474612)) (node (lf 120407060603027) (lf 4161241136) (lf 66527500738601) (lf 120407060603027)) (node (lf 1026919682631049348) (lf 8707854109071898083468) (lf 141304358887615) (lf 1026919682631049348)) (node (lf 11611185293) (lf 1761367) (lf 3293509) (lf 11611185293)))) (node (node (node (lf 9798992004) (lf 3288719377) (lf 1117015867454570708) (lf 3195229)) (node (lf 5570224147) (lf 12819341499) (lf 53332622835744) (lf 139652339056726)) (node (lf 14966841487) (lf 56630687948871) (lf 131407143362735) (lf 14966841487)) (node (lf 1035923583082487942) (lf 1712335) (lf 3350935) (lf 1035923583082487942))) (node (node (lf 1543577607) (lf 11289668611578937106450) (lf 53332555816989) (lf 3285391)) (node (lf 954862087049461892) (lf 11658617006051033448476) (lf 486445941139456036) (lf 954862087049461892)) (node (lf 10805813393) (lf 14564253833) (lf 679987) (lf 10805813393)) (node (lf 97318121808009) (lf 6107603027) (lf 3162407) (lf 97318121808009))) (node (node (lf 7305658333200028598407) (lf 828761849185206420) (lf 995415378645057692) (lf 100066027552796)) (node (lf 118209782145159) (lf 12819325111) (lf 468430992672604198) (lf 118209782145159)) (node (lf 10773348927599370608644) (lf 1679437) (lf 1702429936633724986) (lf 10773348927599370608644)) (node (lf 4094042157) (lf 5704925252) (lf 3227955) (lf 4094042157))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 140202833862871) (lf 123157516910646)) (node (lf 270233571774644236) (lf 1613893) (lf 200118431744044) (lf 270233571774644236)) (node (lf 56628540153895) (lf 7449747535) (lf 1153061708313116862) (lf 56628540153895)) (node (lf 3288719399) (lf 47834259308566) (lf 3293511) (lf 3288719399)))) (node (node (node (lf 4630618117) (lf 11215841098488869093392) (lf 8255152219) (lf 3342685)) (node (lf 14161191059) (lf 16845889723) (lf 8302034753247350751392) (lf 1835104)) (node (lf 999903581619568782) (lf 14430101703) (lf 17248919761) (lf 999903581619568782)) (node (lf 22542605918217) (lf 15101206733) (lf 3326217) (lf 22542605918217))) (node (node (lf 4764917767) (lf 12550856883) (lf 53332555702301) (lf 3187075)) (node (lf 3691175943) (lf 103916332548252) (lf 130307497435301) (lf 3691175943)) (node (lf 123156108116112) (lf 972891882010476680) (lf 2056371) (lf 123156108116112)) (node (lf 792726454291169416) (lf 12470404365078758055954) (lf 3309863) (lf 792726454291169416))) (node (node (lf 2751537157) (lf 34638307581975) (lf 53332690001999) (lf 136349911810076)) (node (lf 180232) (lf 140200551833775) (lf 130857387704518) (lf 180232)) (node (lf 125906229469349) (lf 5436448781) (lf 2089087) (lf 125906229469349)) (node (lf 7315234853) (lf 121510330785989) (lf 3277117) (lf 7315234853))) (node (node (lf 9731956871) (lf 136901614297269) (lf 17114603743) (lf 139650191573046)) (node (lf 121508719763613) (lf 1459221259950268420) (lf 130307430383788) (lf 121508719763613)) (node (lf 10846928735012546469894) (lf 6375989263) (lf 17249067233) (lf 10846928735012546469894)) (node (lf 7449468967) (lf 972895731106496662) (lf 3244363) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 11879686289) (lf 16846135515) (lf 3293535)) (node (lf 99516339626131) (lf 1548349) (lf 6913040483) (lf 136354877866086)) (node (lf 2214830097) (lf 14430036103) (lf 130857723101360) (lf 2214830097)) (node (lf 468396903785332744) (lf 123709085556881) (lf 3277079) (lf 468396903785332744))) (node (node (lf 11208302727) (lf 32988906012708) (lf 123709890978005) (lf 116557896908816)) (node (lf 47832446984199) (lf 4228341815) (lf 129757741613220) (lf 47832446984199)) (node (lf 29139809902597) (lf 118761216049288) (lf 137454121795762) (lf 29139809902597)) (node (lf 385069) (lf 14698602707) (lf 3244331) (lf 385069))) (node (node (lf 11342520455) (lf 34088551759894) (lf 69825364418639) (lf 123156577386536)) (node (lf 1270064576834265106) (lf 4228358193) (lf 1071983720075411622) (lf 1270064576834265106)) (node (lf 125906229436549) (lf 14027432133) (lf 69827176546366) (lf 125906229436549)) (node (lf 12685025453) (lf 990910679573217428) (lf 3350935) (lf 12685025453))) (node (node (lf 927837190414786694) (lf 136351858475188) (lf 140202699579599) (lf 126458065109076)) (node (lf 8117414157133615939724) (lf 15369674949) (lf 1648378493358686254) (lf 8117414157133615939724)) (node (lf 100617059377319) (lf 16040714439) (lf 3187075) (lf 100617059377319)) (node (lf 12819243183) (lf 14564384981) (lf 3211601) (lf 12819243183))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 15101272277) (lf 3162451)) (node (lf 7674638256168252850312) (lf 8254890043) (lf 1843297) (lf 125358687682646)) (node (lf 14966595727) (lf 125908377182341) (lf 17114718415) (lf 14966595727)) (node (lf 127005875364007) (lf 1712209) (lf 3293443) (lf 127005875364007))) (node (node (lf 13221666949) (lf 3557187603) (lf 9224371956933029675162) (lf 3342701)) (node (lf 117110136348821) (lf 4094074909) (lf 55531981545509) (lf 117110136348821)) (node (lf 6509830161) (lf 14027382981) (lf 1007667) (lf 6509830161)) (node (lf 92919941079177) (lf 15101206673) (lf 3178789) (lf 92919941079177))) (node (node (lf 11208417415) (lf 101716973625493) (lf 123709890863261) (lf 136349106503696)) (node (lf 12282159239) (lf 69823216705591) (lf 61029808136231) (lf 12282159239)) (node (lf 55528357404677) (lf 1695949) (lf 2056315) (lf 55528357404677)) (node (lf 12483674284) (lf 51132995625029) (lf 3211569) (lf 12483674284))) (node (node (lf 9887797121270329483268) (lf 105015642742935) (lf 140202833862875) (lf 139650057355316)) (node (lf 14698373275) (lf 4161241120) (lf 1941613) (lf 14698373275)) (node (lf 1368103) (lf 1695823) (lf 1153061709118554334) (lf 1368103)) (node (lf 15906218149) (lf 52232641372183) (lf 3342661) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 1794139) (lf 3244381)) (node (lf 369322658980085779) (lf 12685107355) (lf 53332488618016) (lf 125359358771296)) (node (lf 855771900466610318) (lf 56630687883271) (lf 1144045712428351662) (lf 855771900466610318)) (node (lf 1035927981531652230) (lf 15101206735) (lf 3178761) (lf 1035927981531652230))) (node (node (lf 2617319431) (lf 12282405043) (lf 51133398294557) (lf 3309935)) (node (lf 1237015) (lf 103916399665309) (lf 468429893160960036) (lf 1237015)) (node (lf 15100813469) (lf 14564335813) (lf 67076786634802) (lf 15100813469)) (node (lf 101716168319113) (lf 5704933395) (lf 3211559) (lf 101716168319113))) (node (node (lf 1122313) (lf 846776247694688404) (lf 1826911) (lf 116558702215196)) (node (lf 963870385950048390) (lf 140200551866551) (lf 495453140528185382) (lf 963870385950048390)) (node (lf 99517413531813) (lf 5436448837) (lf 17114816731) (lf 99517413531813)) (node (lf 7315267629) (lf 6174711876) (lf 3309875) (lf 7315267629))) (node (node (lf 112710479093893) (lf 855785096552431766) (lf 15101321431) (lf 125356540198966)) (node (lf 414348759850500108) (lf 55531042086981) (lf 15906676941) (lf 414348759850500108)) (node (lf 56627600613383) (lf 6375989319) (lf 1148555359906676926) (lf 56627600613383)) (node (lf 4228259887) (lf 51682885550102) (lf 3342663) (lf 4228259887)))) (node (node (node (lf 4630814725) (lf 11879702697) (lf 6376087635) (lf 3162463)) (node (lf 14161207443) (lf 12550824091) (lf 9445746397716005126304) (lf 139653010145376)) (node (lf 999903581619536014) (lf 15503843527) (lf 17248919729) (lf 999903581619536014)) (node (lf 26940786663433) (lf 1712333) (lf 3178765) (lf 26940786663433))) (node (node (lf 4765048839) (lf 12282388627) (lf 51132995575837) (lf 3219847)) (node (lf 5838659591) (lf 103916332482716) (lf 129757741859012) (lf 5838659591)) (node (lf 1351717) (lf 114362498449544) (lf 1859795) (lf 1351717)) (node (lf 828755251310133384) (lf 14430150867) (lf 3326247) (lf 828755251310133384))) (node (node (lf 2751602697) (lf 34088551858214) (lf 69825498701911) (lf 1277980)) (node (lf 2147663880) (lf 17114325175) (lf 130857387704486) (lf 2147663880)) (node (lf 125905424130181) (lf 6241755205) (lf 69827243532351) (lf 125905424130181)) (node (lf 7315365933) (lf 121510599237781) (lf 3309885) (lf 7315365933))) (node (node (lf 11745239183) (lf 136901614297257) (lf 140202699612375) (lf 117661971955796)) (node (lf 6936696433977169445004) (lf 14295867589) (lf 1957999) (lf 6936696433977169445004)) (node (lf 10847144907794660253702) (lf 14966989007) (lf 17249018081) (lf 10847144907794660253702)) (node (lf 7449600047) (lf 999917878962077846) (lf 3260747) (lf 7449600047)))) (node (node (node (lf 13221568645) (lf 11879653521) (lf 14832853147) (lf 3318163)) (node (lf 117108525670547) (lf 4094124085) (lf 194620404039779) (lf 1884262)) (node (lf 270365) (lf 15503777927) (lf 140753461969072) (lf 270365)) (node (lf 468400752277372936) (lf 14027432081) (lf 3293463) (lf 468400752277372936))) (node (node (lf 13355786375) (lf 4026966066) (lf 123709890977949) (lf 117657408552976)) (node (lf 10256777044238822162438) (lf 8523341883) (lf 1892455) (lf 10256777044238822162438)) (node (lf 55528894308389) (lf 647245) (lf 2039929) (lf 55528894308389)) (node (lf 163831125229612) (lf 14430134419) (lf 3260715) (lf 163831125229612))) (node (node (lf 9731907717) (lf 101717107957927) (lf 12913153249393756520526) (lf 1376296)) (node (lf 10537361555) (lf 4228358177) (lf 66527500755045) (lf 10537361555)) (node (lf 810742502202318980) (lf 14832771277) (lf 69827176415294) (lf 810742502202318980)) (node (lf 11879686285) (lf 972894631594852500) (lf 3178821) (lf 11879686285))) (node (node (lf 6493974569610265067656) (lf 136351858475176) (lf 14967038159) (lf 136353669906516)) (node (lf 8117414157133615890572) (lf 14295801989) (lf 1648386740299874350) (lf 8117414157133615890572)) (node (lf 127005338443943) (lf 13893165199) (lf 3195139) (lf 127005338443943)) (node (lf 12819226791) (lf 136903762043093) (lf 3244369) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x28c0ac82b104a1 0x1aa6117826a8d4f 0x1aae051815304a1 0x157a356c3ab07d5) (w 0x88c11f46af8a4a 0x11f623e83f08d63 0x1ace266852b04b5 0x1ad602880550009)) (q (w 0x6fc164816904ad 0x160c2d385bd0296 0x142bd85810afa 0x81e103807c8d6f) (w 0x34a35cc53909ad 0x14cc2b346bb8172 0x1afe29382588d7b 0x14b41f546c18abe))) (q (q (w 0x1b1604f800c8d87 0x1b1e1ed83dd004e 0x962364c53307b9 0xeac1e546cb8446) (w 0x11ac18a83f68d9b 0x1b4617f83de8d9f 0xa9c11f46d38152 0x7fc130818e8dab)) (q (w 0x16ce31685b28daf 0x17ca36cc49d0991 0xc7402646db8c6e 0x1b7e16b826e8dbb) (w 0x1362370c2d704d5 0xc6c1fa46e38306 0x1b9e292855a8dcb 0x1b82374c2f707b5)))) (q (q (q (w 0xc741fb46eb845e 0x157a377c4810ddb 0xbdc1f146f18586 0x1bd611182408de7) (w 0x17e22c4c5890b3d 0x6fc1a285c10c3e 0x1bde28481c68b3f 0x3237cc2330495)) (q (w 0xc7400646fb8142 0x6fc2c685c28dfb 0x1bfe29584ae8b87 0xd2a380c2bb05d1) (w 0xcea381c4410892 0x71a382c33906ba 0xc741fa470783b6 0x112404f83e28e13))) (q (q (w 0xb3c0e3470b85ee 0x1c361d583cc859f 0xf32387c5490abd 0x17040df47118a5a) (w 0x1c4e1be850e8b83 0x109a38ac3630a35 0xfaa072c3c101ca 0x1c0c36347178d5e)) (q (w 0x1bee05486fa8d8f 0x93a38cc13f0485 0xd7c15b833d003a 0xd2c00682f707c6) (w 0x14ee29d83b90776 0xd2c119841d0a79 0xf7417f82f7001a 0x14ee37d853b07be))))) (q (q (q (q (w 0x112417b80a507c5 0xee41dd834b001a 0x1124379471b8d8e 0x1c7e1dc834b0e3b) (w 0x1c861c3804f0679 0x12ea391c2c304ad 0x154c29e472585fa 0x1ca61cb833c8e4f)) (q (w 0x29c38f472b85ee 0x7040e2853b0d8e 0x151413c82750316 0x14b411f453b8812) (w 0x1c7e15d82568d8f 0x13f41a286db0c51 0x1cbe31985808e5b 0x17d2398c0050b7a))) (q (q (w 0x1cbe1a280050e5e 0x17d2399c2230479 0x8bc12647358c66 0x1ce622b83e88e6f) (w 0xba239dc12b091d 0x88c12b473d8586 0x1d0609f84ae8e7f 0x45c088829305b5)) (q (w 0xb6e2c6858a8527 0x12aa2c5c2330135 0x71a2c6c3c90a52 0x93412582cd03c6) (w 0x14f23a1c22f0d52 0x27437c4745846a 0x1d1e09f819a8df3 0x1cfa3a4c235038d)))) (q (q (q (w 0x10cc1e5474b8586 0x1d3e094848a8e9b 0x146a3a8c1fb0a3d 0x15020f0c51f03c2) (w 0x10242a0475387fe 0x146c0f084f48eab 0x1d5e2a881c689eb 0x1d6622b80b907dd)) (q (w 0x123adc47907e5 0x3623aec5830b02 0x384089475f8252 0x1d8e02b80d68ec3) (w 0x1c9a3b2c0af04b9 0x170c3184767877a 0x1dae05780d28ed3 0x61c3b6c74904d5))) (q (q (w 0x1dc611782488edf 0x1dbc11a82950a79 0x71a3b9c187038e 0x1cc40df477582fe) (w 0x1dde13a87368e63 0xd122dec5bd037d 0xabc0e345f58bea 0x15c435242af8562)) (q (w 0x11ec07184268ef3 0x10cc1e7477b8a9e 0x78e0f1824a8efb 0xa6a3bfc2750ee1) (w 0x160435a40e181c2 0x9d435445818b06 0x1ad6293855e8b07 0x15ec00247818e46)))))) (q (q (q (q (q (w 0x2e41f6457b8afa 0x1a943bc856c8afb 0xc2c1f48739089e 0x1ce435282d709a6) (w 0x4a435d86730756 0x1e0e18d868b0616 0xfba3c2c4330915 0xeac2be4787815e)) (q (w 0x1e2e23d856e8f13 0x113c245478d8a9e 0x1e4605a80d68f1f 0x34a3c9c2350535) (w 0xaec12e47958252 0x1e661d583ec8f2f 0x7dc27e82bf0ed1 0x96a3b4c55b0abe))) (q (q (w 0x13c06b479b8446 0x12c18b853a8f3b 0x10242a244d189a2 0xfb4296825a8a77) (w 0x1e8618384ba8f3f 0x1a023d1c4570915 0x1a02268c78309a2 0x1d2c33947838f06)) (q (w 0x102438d47a582ce 0x88411f471b8096 0x1e942b886748f4f 0x1a2c05c879e8f4b) (w 0x1e940b3830b0636 0x1ea629687388f4b 0xf8a3d5c21d0109 0x1c6434c47ad860e)))) (q (q (q (w 0x19241d2833d05fa 0x4a406c804f00ae 0x1c6c32b82a70812 0x60c32f8783062e) (w 0x8dc29e471b8f4a 0x37c04d47a58776 0xb442b747af813e 0x1d5438d86648f63)) (q (w 0xfca268c4d10f06 0xa5c29e471b876e 0x1b6c30c42978532 0xaca14cc463068a) (w 0x15443d842b3851e 0x1f6100807c8db7 0xae23c1c21305d5 0x150a15ac2b50386))) (q (q (w 0x11bc24a42b984ea 0x1ece08f86ba8f63 0x1ed6120852b0959 0x150a3dbc077010d) (w 0x128426c47b98aee 0xef423283f08f77 0x3141df83f48f7b 0x1f06062800c8f7f)) (q (w 0x17f42f0c6370bc1 0x124025826c8f87 0x13e427d859e8f8b 0x1f2625084d68f8f) (w 0x13723e5c41f01d1 0x9aa3e6c4f70616 0xfec38d47cf815e 0x6c00e82508e37))))) (q (q (q (q (w 0x1c1e0fe87068fa3 0x15a23e9c03f09b1 0xb6c00247d58a62 0x1f5e0c4826c85b7) (w 0xb3a3ecc077022d 0xe8429042cf85aa 0x1aa40ff826c8fb7 0x127426547dd845e)) (q (w 0x1f8618f833a8fbf 0xfca0f1c1e30499 0x13dc2b747e388da 0x1f9e1d380888fcb) (w 0x1d0a3f4c49d0999 0xbf40b047438fba 0x1fb61d0833a8fd7 0x1fbe01e804300fd))) (q (q (w 0x1fc627782f9096d 0x1fb23f9c4a109a9 0x14243ab47ed863e 0x178a3fac56d0ad6) (w 0x1cd617a83450e6a 0x1d5c0e382d10ad5 0x81e1c182068fef 0x1b3a03ec04300f9)) (q (w 0x32437746cf8802 0x1fe613b85448ddf 0x122c3c5870009 0x1614002457f8afe) (w 0x16162dc81be800b 0x6fa2dcc5bb037d 0x173411641bf8b7e 0x16fe2e7822c8b77)))) (q (q (q (w 0xd12116c5cb0459 0x17cc1a245cb8be2 0x173e2fb83448b9b 0xd122f8c5f90689) (w 0x18241da43458bf6 0xed630383b48be7 0x153224fc621093d 0x18d42d6454d8c72)) (q (w 0x17de31a86168b5b 0x8b22c2c6350b09 0x18d42e5422d8c6a 0xed631a83b48b97) (w 0x18922fcc6370c19 0x18dc2bf45fb8c6e 0x16e631b85b88aff 0x16a22e6c6370b99))) (q (q (w 0x18cc2d845a98c66 0x178e31985e28b63 0x16ea2f5c6330bd5 0x18b430045bb8c66) (w 0x1631680048c03 0x173a0dfc62d037d 0x187c2c945cf8c5a 0x179630f85e48b27)) (q (w 0x180a2f6c61f0bd9 0x187c30946038c3e 0x182630f861c8c0f 0x17c22c3c61f0b0d) (w 0x17742d245f18c3e 0x16de2ee85b68b4b 0x166a2cac5dd0b29 0x1dbc137459b8bba))))))) (q (q (q (q (q (q (w 0x183629582408bbb 0x8f2309c13f0f69 0x195a30bc13f0dfe 0x894398461d854e) (w 0xbf419e461f844e 0xc0419e46218742 0xadc12546258742 0x18b629a855103c6)) (q (w 0x1bc2319c2a705d5 0xeb439746358a96 0x1c4411f4637875e 0x5ac0b787308c73) (w 0x1bc6058875c82d7 0x2fa37fc4530e1d 0x3822cec0050b3a 0x9540cf40e18462))) (q (q (w 0x30c04d470f81ae 0x27406f8233077e 0x1ed605880d28edf 0x2c43fdc22b04b1) (w 0x1ffe229848a8ffb 0x1752400c52d04b1 0x1ffa401c2ad037e 0x50417947ff885a)) (q (w 0x201629184ab095a 0xb0438785810b79 0xbac15482e9057a 0x75c40145818f6a) (w 0x20260b684cc900f 0x11f2405c0a707b9 0x149c12b447d862a 0x1a402f8088901b)))) (q (q (q (w 0x1bc605a86f0901f 0x1a7a376c0c90dd9 0x2046185831b0db2 0xbca384c0c90e11) (w 0x204e0d084b100aa 0x1f0240ac2290a5d 0x7c42ae47c1819a 0xeb41e5481783de)) (q (w 0x13b431185cb1033 0x123c245835306d6 0x36240dc1cf0252 0x17342fe481d8332) (w 0x207c1098388903f 0x93c117827e9043 0xcc0ce482384a2 0x2082412c05101ae))) (q (q (w 0x206c2c682ef1032 0x4a4247848b06d6 0x172c31184ec9033 0x203440b481b839e) (w 0xe22406c1ef03da 0xc6c1f8481f903e 0x209e0e784ec9043 0x20a61db83fd07e5)) (q (w 0x20ae06b819704b5 0x16f2416c05501b1 0x15722ddc2890b76 0x14ac266482f89fa) (w 0x20ac34f81971063 0x2bc185831b01ae 0xedc1fe882907e2 0x20a436987c09057))))) (q (q (q (q (w 0x19cc419c3b707fa 0x113c340882b089e 0x206640c81290916 0x13323e1c7c30711) (w 0x14405f482b806a 0x7c40f687de906b 0x20e624e84ac906f 0xf2c1e782ef0c6d)) (q (w 0x20f61b984c89077 0x179c179483f86de 0x20ae019882a9083 0x1a92421c34f05e5) (w 0xc6c26c48458902 0x2126280851e908f 0xe22425c49d0955 0x12c21a0c3430682))) (q (q (w 0x206a426c35706b6 0x4a440e435b86b6 0xafc314882e903b 0x20e4291859f0b9a) (w 0xd6c40e884d095a 0x82c40c841108b2 0x170c313482f841e 0xafc37f484f904e)) (q (w 0x1da2428c84f06b6 0x214425688390a46 0x148c42784ac8ed3 0xdb42b0855b057e) (w 0x123440e83510ed2 0x82c0948819105e 0x152c2af4769841e 0x104414c482f857e)))) (q (q (q (w 0x14041d2851c8533 0x214635286490d3e 0x1404429c31b09a9 0x215e24e882a90ab) (w 0x173214cc84d0531 0x209c25888430856 0xe242fe85e10bf6 0x20e40bd45e1909a)) (q (w 0xa642f0848c8bf7 0x17861d283368533 0x139c26a849b0959 0x1a7c42885010636) (w 0x139e3f482090d4a 0xda427345fd86de 0x65c14c85fd091a 0x20b4094821301b2))) (q (q (w 0x4a43b48819103a 0x12341b6855a832f 0xa4006429988b2 0x17f603a800c89cf) (w 0x1a623b4c0510f21 0xa641654197832e 0x66c41285fa8f23 0x16e42d9813b03ae)) (q (w 0xa622d9c5d90bb6 0x10d42f884ed100a 0x177c31182ad085a 0xb2c2c285c10ba2) (w 0xba417582830b66 0x5ec2db85e6886b 0x213441288391026 0x10d409d81d70336)))))) (q (q (q (q (q (w 0x1540d0443585d6 0xd0424641418282 0x118c24645fb8822 0x17ec21d833f06a2) (w 0x175c2fb86010c0e 0x17ee15685d10baa 0x201642288330d01 0x204e1db83fd0dc9)) (q (w 0xba416288050ce5 0x34a21ac23b086a 0x95609d819b04aa 0x15c12a85810bf5) (w 0x8ec21a870f0586 0x10d617582e90506 0x5ec2d787910b99 0x20e42568523104a))) (q (q (w 0x200c09d81d70336 0x10cc21882830b66 0x17822c0c23b0856 0xf3417686491022) (w 0x14402b857b075e 0xab406c85d1009e 0x8ec2c081bd03ee 0x50417582e90506)) (q (w 0x16060cb84350866 0x142ea82550559 0x10cc2c087b50ed2 0xba41418141086a) (w 0x9560cb823b05d6 0x95221ac50109b5 0x32c13842558252 0xd3c1a9858c8b03)))) (q (q (q (w 0x1d742ff838886a7 0x3641d7805100ae 0x122c1b583530796 0x157a2c6c82d091e) (w 0xd3c3e145b388b2 0x7cc40345e19086 0x12c6141819b0962 0xd0423182c51005)) (q (w 0x17442ea85f70c02 0xdac258813b055a 0x166c30243418506 0xd561aa80670712) (w 0x106406e80050b45 0x34c1aa80ef0116 0x15c2f083410552 0xba414180d900a2))) (q (q (w 0xdac0a0823b05d6 0x9540cb848f0916 0x22e2a5855c800b 0x1600282550b19) (w 0x3be03c83930109 0x1634c81290009 0x1a620cbc63109f9 0x16002825589ca)) (q (w 0x17021a0c50109ad 0xba21aac20b041e 0x61c26b4419858a 0x1434544638a0a) (w 0x12c62ed82ca800b 0x14041fc853709a9 0x15c0cf458d8636 0x168e298856e8b37))))) (q (q (q (q (w 0x174618e80cd07e9 0x1a822eac82f0b3d 0x12742574005800a 0xff41db88208bb7) (w 0x17de27b855a8bc3 0x20e04481010105 0x406057830b07ed 0x2022fdc31b0675)) (q (w 0x1e41c9844b025a 0xdac24545ff8692 0x159c29884d68c03 0x1352302c5710a02) (w 0x140426885670a62 0x1fd2302c5710c0a 0x114c2f8470f85b2 0x114c2fa479188b2))) (q (q (w 0xc5c26d445388b2 0xffc1ee47c38a06 0x32c3704805876e 0x14dc26c4807845e) (w 0xc541a5481187f2 0x207610c80849033 0xcf2410c3b70da5 0x11fc1f8482585f6)) (q (w 0xbdc40c4833862a 0xf7c41483f50846 0x8cc05080c30136 0x16c19d4423876e) (w 0x1413a86729087 0x108c410800c909b 0xb0c3604423880a 0xedc38484228d83)))) (q (q (q (w 0x17c19d4423880a 0x80c0c54851874a 0x192242cc4d909aa 0x3da428c00d10a2) (w 0x203c0718219055e 0xbec1a58657025a 0x17c19e8023004e 0xc540068649074a)) (q (w 0x1dbc32b485190a2 0xcea428c40510a2 0x192442dc05b074a 0xfca42ec405063a) (w 0x1e3e1df80c30f1e 0x17c19e82ed079d 0x1e3c0068649074a 0x217420286810866))) (q (q (w 0x14211885d10a2 0xcec00f83328847 0xc2618483328f1f 0x15c4109873d0d49) (w 0x108e0028423109a 0x1512426c0a107bd 0x150400284050846 0x32002c005080a)) (q (w 0x4a40024423877e 0x71c1688568800b 0x214610e82190eae 0x21242ec50709e9) (w 0x15a242fc21900ee 0x92a430c50905b2 0x1a2a431c0a7055e 0x214428f4005800a)))))))) (q (q (q (q (q (q (q (w 0x21962b8854090a3 0x1232433c83705d1 0xdc188483f907e 0x1806300848e90d3) (w 0x5c6160817104ad 0x161c378817304b5 0x13220b9c5c10b7a 0x20fc1b6c36d06d2)) (q (w 0x21c00c8084907f 0x84610882ea8033 0xf3a435c47707e1 0x48c3c2486d85e2) (w 0x21c61bd832490df 0x1f4a439c31b0f7d 0x13bc25e47d3807a 0x21de277852090eb))) (q (q (w 0x12c10184d30319 0x1fae17f87ea89a7 0x177e2bd85df05e9 0xf8243cc06b0111) (w 0x56c25c487b8772 0x134426b487d89e2 0x128425c487f89aa 0x220e2b885429103)) (q (w 0x1fa442c4a1096d 0xfd2443c07703f6 0x1fac1f14889876e 0x222e023818c8fd7) (w 0xf6a446c4050a89 0x1faa447c40705fa 0x22223f5c24d080e 0xe8424c4891819a)))) (q (q (q (w 0x105c1e548938802 0x128429e44178822 0x225e08f80d2912b 0x22661ed802707b9) (w 0x34a44dc16d04b5 0x14242b6489d8242 0xe842008492913f 0x29417f83e29143)) (q (w 0x22961d184949147 0x142c453c31709a9 0x159e28085669153 0x15b240ac2871029) (w 0x1b52455c50708e2 0xbf41ef48ad8446 0x22c60f3815e915f 0x15b2459c31b0671))) (q (q (w 0xc2245ac5070906 0x128439243098f1e 0x22e60578794916f 0xfca45dc2c305c9) (w 0x4a424748bd87fe 0x230610982e8917f 0x1572461c31b0e09 0x4c424c48c58586)) (q (w 0xfc402483f2918f 0x232e1db83ff1193 0xfdc1bb83bd0695 0x101419d870507ea) (w 0x1502466c03d008e 0x100e20188cf8aee 0xfd2466c8cd09b1 0xb0c12c43f5808e))))) (q (q (q (q (w 0x962469c22311a3 0xb0c2b048d58172 0x23661c6833c91af 0x236e212841f07b9) (w 0xb9a46ec47f0dd9 0x100437648df823e 0xe6c24a48e188de 0x23961d0849691c7)) (q (w 0xf72473c05701b1 0xeec45748e98776 0x23b625084ba91d7 0xcca477c4730929) (w 0xc6c26d48f1862e 0x111c097849491e7 0x23de05c88d291eb 0x1aea463c475118d))) (q (q (w 0x233442c48f98252 0x1b404448cd8636 0x1c842474089873e 0xbf4199472181b2) (w 0x1d6e1de875a91f7 0x12da47ec3bd07e5 0x22c629b84bb1162 0x9c247fc3a10679)) (q (w 0x7d427f490185ae 0x241616b82689207 0x57a483c18304d9 0x89411f41e583ca) (w 0x1cda485c29f1213 0x217239bc27302aa 0xe3e2ba8347071e 0x38242ec6c304b5)))) (q (q (q (w 0x71c3ab82af05a2 0x243610e821901c3 0xfdc1f983230845 0x13340fa81748847) (w 0x1284371490f8992 0x346068848c9223 0x244e1dd80a10b15 0xe561c583950695)) (q (w 0x8fa12cc6c304b1 0xef4435461f8c3e 0x1ba622186e890d7 0x2f412d803707d9) (w 0x24561b48312817b 0x1c5e16184570e2d 0x208248bc4570d59 0x13c06c482187fa))) (q (q (w 0x246e169826e9233 0x1f2248ec3a50679 0xc6c3dd47c9830e 0x1b9e37383ea923f) (w 0x13f41c486030c5d 0x122c1a8855b0532 0xe2622b8129091a 0x1ab2301c4a110a9)) (q (w 0x64413f49218172 0xedc1fe88ae84ff 0x249625088529247 0xfda493c5730a85) (w 0x47406c49298802 0x24ae17e83e0823b 0x9a2496c40910c9 0xd4421d492f846a)))))) (q (q (q (q (q (w 0x1d3e22b874e9263 0xa641b485250e71 0x24d609482ea9267 0x188245ec3b71179) (w 0x137c3f44621880e 0x24de26f87de8fd3 0x230a42bc4df10ad 0x137c41c48c3880a)) (q (w 0x24ee09288c09273 0x1faa2ffc3470bfd 0xd441a947eb83c6 0x24f609f86f486a7) (w 0x24fe21584310689 0x9023a0c49d0e81 0x1440ce41498292 0x874290494182de))) (q (q (w 0xecc05983ec9287 0xa0c1428256928b 0x252605c80d4928f 0x124e1d084070925) (w 0x1cba4a5c0b307d5 0x1ab41f480b3061a 0x173430c8460929b 0x186619483dc88c3)) (q (w 0x96a4a7c3bd07f1 0x532115c0bb0456 0x2e442e49518396 0x12ac0ea84ec92a7) (w 0x125a0eac529095e 0x8421cdc39b088e 0xfc1fb4211824a 0xc6c3de44ab8076)))) (q (q (q (w 0x152422d855a895f 0x1afe35f855c8f7b 0xd2a4aac5ef0625 0xf821c8c39d0722) (w 0xd44245439d8a6e 0x173c3084351891a 0x12b41ac84ec87c3 0x13b609f849d0e82)) (q (w 0x79e0f381db0a39 0x163e02c857b0b1d 0x5d62de85b102e9 0x122a2e7c4050ff1) (w 0xd52308c4510856 0x1fe617382eb057a 0x255e12d852b0995 0x25661df80c507e5))) (q (q (w 0x12c24adc13f0481 0x9cc3b841bf837e 0x115422885f48963 0x257e0f884fc92bb) (w 0x9bc135817d0e91 0xb3c2b7474984ee 0x235611188d492c3 0x222e134888b04d5)) (q (w 0x136a2acc55904b9 0xb6c4aa49638616 0x9c4185878692ab 0x9c049800c8f0f) (w 0x259622b83ee804f 0xba24b3c36b0e5d 0x20042be49698252 0x10a43a748018172))))) (q (q (q (q (w 0xf2621483c892d7 0x75e0e881d70959 0x25b614f82a50b85 0x5ae112822702d5) (w 0x1c8e0b688310e45 0x20c615d80af04e1 0x1e024b7c5a90b79 0x12c1fa4971889e)) (q (w 0x235e22b88d687eb 0x16f24b9c13f0479 0x8a412b49758de2 0x116427c855a84af) (w 0x11bc1fd849492ef 0x83c0d043fb888a 0x3043d749798276 0x3523d7c3bb046e))) (q (q (w 0xc3c3f4497b8166 0xafc045416f82de 0x25fe0fa85c292fb 0xb6a3d8c4010f61) (w 0x1aa24c0c0b3016e 0x101c24a498384e6 0xc4017879e892b 0xa2c06d49858172)) (q (w 0x261e2dc85ae81b7 0x5da4c4c21100b1 0xafc2e04987930e 0xdc41a2498b858a) (w 0x1eb605287ac931b 0x132a4c7c16704b9 0x7dc26549918a46 0x4ac460499383e6)))) (q (q (q (w 0x11602281109183 0x265602880b701a9 0xc4c0188037033d 0xb6c18783ec932f) (w 0x8040c649999302 0x240416b81170086 0xa14172499b825e 0x1962142c5bf0512)) (q (w 0x13fa144c64d1202 0x1f7c172c7e906e2 0x18c441389390326 0x20ba27fc8370c4e) (w 0x13e42e0834508b6 0x209c49c81930fbe 0x26642c3862709fe 0x64e0b7820b041e))) (q (q (w 0x10e427fc4150a5d 0x26642c38615050a 0x19661f08438850b 0x1ab41f6841706de) (w 0xd5c11d82850166 0xeac1e682f10796 0x20f2142c16f093a 0x26041a2894d061a)) (q (w 0xa1408f842f01a6 0xf2c1ab849d02de 0x5be1d583cd05e2 0x162142c4751335) (w 0x206c49c442f824a 0xfb40cc841706de 0x64c059897b0d5a 0xf3417883cb06ae))))))) (q (q (q (q (q (q (w 0x5bc34f41938756 0x5bc0c9869e82df 0x105c30a843882df 0xd5c1f683e91302) (w 0x1f7e1d583cb079a 0xce419b83a10819 0x15d44c586a49037 0x23940988648904f)) (q (w 0xba417582a9104e 0x103448e8640904f 0x161c06c8057104e 0x2cc05b844f023e) (w 0xc2c1f683e90fbe 0xf941e2853f1036 0xf3417683cb0852 0xd0c21c48278756))) (q (q (w 0x18543ef8997107b 0x3644c0811f0bde 0xd5c413804f01aa 0x12fc1d583cb079a) (w 0x209e1d583cd05e2 0x247621c83430625 0x260408f85ef0c2a 0x13c06a80d9016e)) (q (w 0x206e1f2830b1036 0xa84173828b01d9 0x15ec2cb80670b82 0x2cc05b811f0b0e) (w 0x14fc40d83ed0fbe 0xf2c1ab82ed078a 0x12fc1d583cd05e2 0xa2e105820f0426)))) (q (q (q (w 0x17bc30a891d0fbd 0x36405b8981023e 0xf2c1e6835701aa 0xa2c41345978756) (w 0x12741c4416f82de 0x6f40eb82cb0a46 0x25a41758283055a 0x24541f441bd8252)) (q (w 0x64c4ae848d0517 0xf2c2198357037a 0x17bc3ae80d900ae 0x175c2bf85d91302) (w 0x34c05b80b30b0e 0xeac1e682f10252 0x5be11d816f0327 0x6f61a2859500b1))) (q (q (w 0x17d20b7c16f0cbd 0xd4424583690856 0xb2e1d5848d07d2 0x257449f8353091d) (w 0x26043ae82cb08aa 0x1cba165c129016e 0x17a2115c16d0456 0x261411583130b9a)) (q (w 0x252420b835705e2 0x15f41b783cb079a 0x8ae05c86ad0756 0xbc409289850379) (w 0x1aec4a4841706ae 0x15f41b783cb079a 0x6f605c86ad0756 0x5ea0b7c16f0456))))) (q (q (q (q (w 0x8ae0ce81a103da 0x1f7c305836f0b95 0xf341ab84170872 0x24fa1a9c3ab0796) (w 0x115406983899302 0x15f61d583cb0912 0x260416d805101a9 0x173605985de8b97)) (q (w 0x10e22ebc357016e 0x17b41898343023e 0x4a42d785b50bf2 0x4c00b882d0456) (w 0x8bc48045d98bae 0x15842fcc6730d4a 0x6840b384c705c2 0x4c00b882d033a))) (q (q (w 0xd5c2ec83570bbe 0xeac1f483cb079a 0x2dc05980b9015e 0x17e22ecc16f0d5a) (w 0x1224057865908ba 0x67405c811f02ce 0x17344168013002e 0xf3420b899506ae)) (q (w 0x17641d583cb02de 0xdbc02a87348e5f 0xd5c39783ed01aa 0xeac1e583cd082e) (w 0x67a0b7c5d902de 0x177a2ecc19d12a2 0x5bc32f472f86ae 0x177e00985de82df)))) (q (q (q (w 0x3541b780130e69 0x4c06c47df87da 0xf2c2be84891037 0x1f7a244c3ab079a) (w 0xf341ab86ad082e 0x1d1a2bec3ab0796 0xd542df87bd098e 0xa942764827905e)) (q (w 0x199a276c13f0486 0x209c27686630dc2 0x255424e852f0442 0x161c21c8343082a) (w 0x4fc153824289db 0x2e405784ed0cca 0x185405b83cb06ae 0x2cc1f485cb0c4e))) (q (q (w 0x175c1d583cd0d5a 0xeac1e583cd0d5a 0xb8c121866489db 0x4c00b882d0342) (w 0xa041d583cd09da 0xd4a276c53f02de 0x199409f8243054e 0x26542e687de8b97)) (q (w 0xf341ab84170b96 0x5bc27683ab0796 0x16fe2c385be8b97 0x47c333845d0cb1) (w 0x105c33182810dbe 0xd5c276882d1292 0x59c06a80af0796 0xeac1e68017033a)))))) (q (q (q (q (q (w 0x172c02a853f02de 0x5bc171824282df 0x20b41e680170342 0x5be1d585cb00aa) (w 0x1ab405c81930bad 0x64e1d583cb079a 0x64e0c981291059 0x25341b480d10455)) (q (w 0x26042bf893f0b5e 0x2cc05c82f1027e 0xf341f486ad016e 0xeac1e584310856) (w 0x3442ef875e81a3 0x64c1e583cd0862 0xeac35680b3016e 0x90a068c16f0912))) (q (q (w 0x26320a2c2a5028a 0x262c2af8561082a 0x5144c0816f8b0e 0x2dc059835705e2) (w 0x676068865e8327 0x3540698031085d 0x8ae2ca898107da 0xcca217c57511c9)) (q (w 0x131429744ed8742 0xd0c20a87bd0626 0x5be16d816e8687 0x90a2cac18909b1) (w 0x19622e5c139054a 0x157c2b0854906e2 0x88c09c86b68b9b 0x1d402645d7827e)))) (q (q (q (w 0x199e1b4848c8cc7 0x20f235bc5010fe5 0x1cbc1e6433f867e 0xa1c2a646df8796) (w 0x8941aa4415882a 0x10e021818c8e5f 0x7923efc12f11c9 0x2ec04740218042)) (q (w 0x7962508340811f 0x16aa1a0c16d099d 0x1fea267c2f50bca 0x31c13740bb8176) (w 0x209e1b784608ff7 0x1a7a41ec2c10b81 0x23960b3816d03ca 0x2f2068c19101a1))) (q (q (w 0x13c425c40bd8446 0x12f248ec151122b 0x1fda4a8c15109e2 0xb640e3486190c2) (w 0x25ee139819c92ab 0x263614f82a50b81 0x5f400682af0d55 0x1b8413480c70182)) (q (w 0x1a7a355c22f05ae 0x1fa24cac1670fd2 0x18ea481c6d91206 0x4bc2174997824a) (w 0x195c34a8429089e 0x209c3c4442f8d9a 0x104421784370ce6 0xd5c1e6442f8d9a))))) (q (q (q (q (w 0x10be244842e8f13 0x1a52413c15511d9 0x2bc37044898912 0x1aac32b811f01a6) (w 0x10bc0ce897b045e 0x1aae08d86ba885f 0x71a217c42f0cc9 0x23a4ccc2170436)) (q (w 0x5c3ae80bb01b6 0x2f41118241079a 0x15f205dc5a50756 0x6f60de80db8172) (w 0x15f6208878908c1 0xcfc30a80bb0c1d 0x2ee1d584110afa 0x16b42c2817903f1))) (q (q (w 0x132417182df054a 0xdd41b9860b044a 0x904306824306de 0x432c843901b2) (w 0xd4c1ab8013002e 0x104406883ab079a 0x1224243842f0d9a 0x7e6106863282f3)) (q (w 0x3b40e9861f00ce 0x1d742cc85a101ba 0x47c4848243002e 0xfb405b80b3054e) (w 0xeac1e6846106de 0x10bc24484870822 0x19e3668179086e 0x122424380bb0d99)))) (q (q (q (w 0x52a05dc42f00ce 0x15342d3852f094e 0xaac04782db0af6 0xf3400b82a301d6) (w 0x88c05d86f5047e 0xeac2178067017a 0x19e366841101a2 0x71a047c1550961)) (q (w 0x1a9205dc2d3059a 0x206c1e6406780ce 0x24fa05ec3ab1302 0x4a405e848d06d2) (w 0xeac36686ad07d2 0x105429740dd80ce 0x8fc0a482db094e 0x1f7a075c3cd0482))) (q (q (w 0x3b62ba864d08ea 0x1ab405786eb0ce5 0x19ca0bcc66500ce 0x5e433281d392f6) (w 0x1b7a0bcc0671242 0x3ae12080eb002e 0x18c06c81250c81 0xf341768339009e)) (q (w 0xf1420683e90616 0x19c29f83ab07ca 0x37606e80d10cba 0x3ae1e680eb0795) (w 0x16442e081f900b1 0x177c2bf8587028a 0x89412180d9002e 0x7e636a82a7023e))))))))) (q (q (q (q (q (q (q (q (w 0xfa401a80d101da 0xf341e583570852 0x3b635680b30756 0x1b8448081a9066d) (w 0xbb40758221072a 0xb5c08980e3079a 0xc2c32b812f08ea 0xd4057819d0756)) (q (w 0x1ab405983ab07d2 0x19c0bc80dd01da 0xf341ab80b303f2 0xfa401a80d10796) (w 0x19c0bc86ad0756 0x24fa033c0671242 0x2f6094848b017a 0x241a033c0670d49))) (q (q (w 0x14e437140dd845e 0x26640dc40eb920e 0x16d42f6831281db 0xdc426381f502ee) (w 0x34416185610f02 0x1ab41d583e9006a 0x31c006417980ce 0x206a106c0c103f3)) (q (w 0xd1432c822b023e 0xeac36683cd06ae 0x117422d845701a2 0x37434f422b80ce) (w 0x188c27581d88547 0x1314297822d0b76 0xb7c17085490f7a 0x47c2e68659058a)))) (q (q (q (w 0x54151830d01b2 0xeac00982f1002e 0x165a00ac357105e 0x10e44a682a91312) (w 0x17bc30a85910686 0xb6c2bf85bf02de 0xeac1f48035105e 0x67400a867282df)) (q (w 0x5bc05783ab07d2 0x8ac35686cd06ae 0x74c38680d100ce 0x5611586ad0166) (w 0x3461d582cb0dbd 0x2cc06880130ebd 0xfa401a870d002a 0x5e411586ad0756))) (q (q (w 0x199a00ac6650456 0xeac1f480bd0252 0xcb411a80ec817b 0x3460c180eb120e) (w 0x3ae05d8761038d 0x36400b82df0485 0x64c05985df0dbe 0x3b601a83570756)) (q (w 0x1ad20b7c3570b9a 0x1582076c6d501da 0x2f40b741798f8e 0x1ab41d583e901da) (w 0x19c115870d002a 0x7440a540158d9a 0x1962033c241047e 0x3442a240bd86ae))))) (q (q (q (q (w 0x3b628284d681a3 0x245a0b7c43f0695 0x11cc1a541938172 0x1160248044833b) (w 0xfa20e9c70f0fed 0x5ba0ecc30d08ba 0xbe425e416f888e 0xb444cc422b89de)) (q (w 0x71c3ba80ec845b 0xce418583e88547 0xb2e27b84da8557 0x1d2216fc0df0019) (w 0x1f1400642e18176 0xcfe35d8672861b 0x6ec0db81fb031d 0xd4e10d851c8687))) (q (q (w 0x19ca1b8c3970a41 0xc2c165437391ee 0xf3405e83ca8597 0xf2c1788388817b) (w 0x20f21bac3ab079a 0x3b40e34415857a 0x2ec1388539046a 0x10de0088242885f)) (q (w 0x21fa068c27701a1 0x4f42eb445d8bee 0xe041c1829288c3 0x49c3b144898a1a) (w 0x12c609388e6894f 0xf32262c0b90f35 0x57425d44eb8952 0x11c26c450d8602)))) (q (q (q (w 0xc040ab88ec8a9b 0x13160b684c48afb 0x1eda2c8c2270dbd 0x140c45342198432) (w 0x9c410187508b2f 0x20e2101c1c70176 0x89c120459989c2 0xb2e0b382ca8b43)) (q (w 0x45a168c2d112a9 0x151c22e45a58176 0x2ec2ee445d8a62 0x15c09280d88a8f) (w 0x16fe2c3898c8b5b 0x35a2e6c47b0695 0x10941e145d780a2 0x8d43a2829b0132))) (q (q (w 0xf0e20084ae8133 0x372212c477129d 0x13843a040dd84e6 0xfee09783fa895f) (w 0x12222fbc1cf109d 0x13843a344898a16 0x183601885de8c17 0xcda311c7b30ca5)) (q (w 0x14d413846338632 0x676234819c8c9b 0x3aa116c22d0ad9 0x44a075c0bb0fb2) (w 0xf419b465981c6 0x1aee3ce83368ccf 0x372366c04f066d 0x138c34846d5815e)))))) (q (q (q (q (q (w 0xbb438646918cba 0x1b8e25084b70dbf 0x9aa1c5c38b11dd 0xaec2b046eb8a72) (w 0x136c29c84f704e2 0xfac18580af09b2 0xfa2387c4570e72 0x49406944c18982)) (q (w 0x18341b483748e83 0x10c406c8739091a 0x1c34069848b0166 0xdd622b83ab0252) (w 0x1d1634187790ea9 0x5ea3a4c0b301a5 0x16c331417b805e 0x198e0c4831f018e))) (q (q (w 0xc1c3d0802507c5 0x1d4614f8354860f 0x3fa20cc20b0831 0x2023b0c069014a) (w 0xe4607181090722 0x11cc3b1c079022d 0x7f60fe81c68eeb 0x47c44b883105cd)) (q (w 0x1e262fb84ac8f03 0x1e0615387a70f01 0x13dc26d86b90f0d 0x1494357855b0576) (w 0xe42292c4570e1e 0x17021c8c069025e 0x9a235cc2a10552 0x13dc15d84dd0a72)))) (q (q (q (w 0xfbc37386af0616 0x258c40044dd87d6 0x263c05c86bf09ee 0x261a387c2c30172) (w 0x7cc4c281d10506 0x235412d89490d62 0x1e1e05c82230dea 0x1d6442e82cb0dcd)) (q (w 0x90c0e582ea8597 0x2e416546e7854a 0x18641ce42cb88ae 0xc0c1a546198a6e) (w 0x1d6609482e68607 0x1c5a2ebc0b70bad 0xeec00647178172 0xcf41ee831f05fe))) (q (q (w 0x323cdc4090676 0x7c29b83bb0fa6 0x10243cd83dd07c6 0xb9c15f8354803f) (w 0xec41f5479b85d6 0x5a439f479d88b6 0x1f341f441698592 0x202164c6af0ac2)) (q (w 0xde41a5408180ea 0x170c0cb437986ba 0x1e86111889a832f 0x129a3d3c0b91139) (w 0x24405547b38172 0x1f1635c87f88f6f 0x1f14160820b05d1 0x207c02982da8f8b))))) (q (q (q (q (w 0xaa41084345868a 0x15602a89788f8f 0x255a3e6c0790229 0x8843e747d982da) (w 0xf861f0843a8f9f 0x10ee22b89330919 0x1f7e154820f05d5 0x7de2ad81f709f9)) (q (w 0x122a397c72f0479 0x1aea216c451085a 0xcda1f3c30b07ce 0xd7425b445185fa) (w 0x13043de435d86c2 0x69413843618762 0x169a0d2c5390dd6 0x89c05b814b0af6))) (q (q (w 0x8fc06986e70486 0x10dc06c414b854e 0x52e153814b086f 0x161a260c11b01b1) (w 0xafc1aa86bb8e92 0x1fe608f82e705d6 0xcca3bdc3b90ef5 0xd2a01fc33d007e)) (q (w 0x20c61c6881b872e 0xc3e05b830f07dd 0x229241cc3b31295 0x47c0a5483d8266) (w 0x75e0eb88028297 0xfc2427c5850b89 0x1e0a42ec46d0802 0x113c2b0412b8256)))) (q (q (q (w 0x1b3a44dc2bb0f07 0x140c3f948a78196 0x1b1e36383ca91df 0x1a622bbc5770d29) (w 0x241e34a86810c42 0xdb41b5852907d1 0x14a602b811c86db 0x1dea484c04b04e1)) (q (w 0x51c256477b8882 0x364016883a828f 0x792436c86d01a6 0x23ba025c6b70096) (w 0xa3c15b48ef862e 0x7440cd40f381e6 0xb40098636851f 0x34c06c83cf0796))) (q (q (w 0xbc01884cc856f 0x196a31bc85701ae 0x18143524917800a 0x16640e7819a8c0b) (w 0x1af442e413b8276 0xb0c35f459988da 0x238e22388e28d7b 0x22a499c3af0795)) (q (w 0x21a42644949858e 0x32c48048698996 0xbe01780d49297 0x3aa4a6c3a30f61) (w 0x8bc29e494f8196 0x258e20483da92ab 0x219a4bcc399066d 0x202433c49d1326))))))) (q (q (q (q (q (q (w 0x219c2cf497b80b6 0x262613c8544930b 0x263e45782fd1161 0x324c9c8310679) (w 0x21624cdc0c30192 0xeec426454d8a9a 0x267621e887a909b 0xe9418f805b066d)) (q (w 0x268620388fe933f 0x213e10a82bd109d 0xace07c82b301fd 0xc0a232c46511f9) (w 0xc6c276430388f2 0x23f628a833c89db 0x12524d1c44107b9 0x2841ee4495888a))) (q (q (w 0x15d442449a58776 0xdc627983709093 0x108a4d3c0c30dc9 0x1c05544239336) (w 0xc8e19188909337 0x21923eac7d510fd 0xedc3844891880a 0x21de1cb88769353)) (q (w 0x2212210c4210a79 0x32c1fc49ab89de 0xcc619883e2935b 0x231a4d7c4f11109) (w 0x7dc2af48c78746 0x253e096894e83ef 0x26c611b80c504d9 0x114602e831908a1)))) (q (q (q (w 0x232c45e80910019 0x232e005899a917b 0xba24cdc2c30eb1 0x22f440249b3839a) (w 0x22f61db83ff1132 0x204a37bc6f712c1 0x1cc24dac2ff0f82 0x1cc624e88370c6e)) (q (w 0x6bc26c832b11d9 0x147a195c4a10352 0xda41b6422d845a 0xa340ee81fc86d3) (w 0x36400886f483bb 0xdb61cc897a83fb 0xd2a1ccc01305e5 0x165241bc38b08d2))) (q (q (w 0x128443e4595863e 0x1c9e1e0872691db 0x8bc12582630b15 0x1f2410282708b17) (w 0x1fc41a54205830e 0x128426c87c986fa 0x984125497b8782 0xd2a146c22f051a)) (q (w 0x12e41b189b78b2e 0x1aa412283638976 0xeec29984a10132 0x25e1e08097077e) (w 0x25c146897b09ad 0x135a04ac4a1012a 0x14f42a984d90f92 0x25e250822f012a))))) (q (q (q (q (w 0x244354824706c5 0x154c14a80970b16 0x25429e82970522 0x71a04ac22f0942) (w 0x254250818710fa 0x71c1238914812f 0x8bc048820504da 0x25e2508097012a)) (q (w 0x56c25c81e9049d 0x71c06082048133 0x128404a80970132 0x12842ca4095845e) (w 0x12842868095001a 0x25e0108364812b 0xf7c1ed84411195 0x14dc1ef40998772))) (q (q (w 0x144c032801b10fe 0x10241998339074a 0x7a617e89ae80cb 0x81641685d70eb9) (w 0x2e440084c304b9 0x10f4221834a848b 0xa460988774851b 0x253214ac4070dd1)) (q (w 0x102447d41318262 0xd8e20084ec852f 0x4ea075c12d01d5 0x137c31b413b89c2) (w 0x130e26f87308783 0x13b634f84df0d31 0xd5c06a860d0f31 0x162e38683ab0796)))) (q (q (q (w 0x1cd20dec1bd0ce5 0x162c356800306de 0x1b7c413458b8f32 0x19943c386728c1b) (w 0x183625f81910c1a 0xbb40578951085d 0xc2c0c1870d0f32 0x8aa306c60d1222)) (q (w 0x162a04bc4ef012e 0xf2c1ab8547015e 0xeac29f82810e1a 0x103c04a860d094a) (w 0x13c42cb84ef0696 0x26aa207c4a10dc6 0x36c339454785f2 0x1a7a06dc40f094a))) (q (q (w 0xb0c122440f89c6 0x19cc06d80150d3e 0x1aac24b42458d4a 0xe841d583cb0852) (w 0x19cc12284670aea 0x46c1e48496848b 0x76c25e82ed05d2 0xb3c27887db0412)) (q (w 0x2dc1ab85de8793 0xf2c1e680d90166 0x125e1d5811f112e 0x2ec28784f106a5) (w 0xc0419b435385a6 0x304192800d00c2 0x38c1a98113018e 0x11a424b8657025e)))))) (q (q (q (q (q (w 0xf9434f84e30cbe 0x36c25283a1002a 0xf221a9c2450692 0x153c233856b0576) (w 0xeac12283530aea 0xb3c3fa42458742 0xd2c17c895106a7 0x24ba116c22d0a0e)) (q (w 0x26640d581a3059e 0xbe4115887712a2 0x15d411684710696 0x116c1b041a38742) (w 0x6ac0ec80bc8357 0x121c0d186a5092e 0x197c12284a50756 0x5406d869f09c6))) (q (q (w 0x5434f84e3037a 0xbb436640bd81b6 0x1e64185870d01aa 0x2f4276801481b7) (w 0x1a64272865e8347 0x6f638a84f48357 0x76605e81ab0029 0x8b64c082f10e19)) (q (w 0x1e0433286d501b5 0x104435a42458306 0x72421c82411316 0x10bc2c386150cca) (w 0x2cc05b822d01ba 0xbc425482ef015e 0xeac38680db0796 0x1c3c33982450306)))) (q (q (q (w 0x68c1d08487002a 0x2f605e869903b2 0x14c43ab81fb09ad 0x36c23a856681b7) (w 0xe8428085751092 0x36e05e86a50346 0x78205ec0bd0d49 0x36c05e85010aea)) (q (w 0xd2a05ec3a10346 0xd8c47783c305f2 0x3760e584ac81b7 0x23a20d1c06d06d9) (w 0xe9c40e41d9813e 0x9160668270845b 0x121c20585770a81 0xd8e06387d686c3))) (q (q (w 0xdb62058573118d 0x228a1e4c0570c91 0x5b4359440b888a 0x238c40c441189c6) (w 0x38c21f842688b7 0xee421e888e88cf 0x125e093864888e3 0x1a7a254c2771105)) (q (w 0x1a9422b80d102f2 0x1a82068c3610d2a 0xaaa0bcc361017a 0x4c218875d12ba) (w 0xf2c05980b7009e 0x1c3417680d301b2 0xf941e2840d0756 0x1a5409481790d2a))))) (q (q (q (q (w 0xd3c39a40b782f2 0x4a415c833e8557 0xcfe0bc8695016e 0xf261d283c901b1) (w 0x10360bc843b0d29 0x12b633284c50cbd 0x1a5422784570c09 0x1a7c49080b702f2)) (q (w 0x64c3bc44ad895a 0x64e05b81790d2a 0xcfa27ac2f912f1 0x19920c9c4ad0326) (w 0x14043ea42b98572 0x784101433f8ae2 0x14d42a8834b072e 0x22d42b6856908f6))) (q (q (w 0x11ec2b541e185ae 0x199c0c642038a9e 0x8741b844ad89a6 0x12b41388235038e) (w 0xf342d682ed0c92 0x80c1a583970cbe 0x22d419f81e10a12 0xe220f0c57105ae)) (q (w 0x1a94245882d081a 0x4a406980af03c2 0x19cc0bc86950756 0xe2605b865f0326) (w 0xf2c17d842906c9 0xdc4279820d03be 0x22d41a581e1072e 0x1de416b83530406)))) (q (q (q (w 0xe2422784570d4a 0x19cc0bc86950756 0x15120c9c0b70326 0xa7c06841df84ea) (w 0x7242f8898b05ce 0x2bc21882e1081a 0x115c30880d30916 0x23e433984a90d4a)) (q (w 0x2dc0bc86950252 0xdd435240d18326 0x34433282791106 0x5e434a80b70326) (w 0x1adc16586a481a3 0xcb4339868b0d2a 0x23ac04a8923080e 0x17c006815f0142))) (q (q (w 0xbf44cf81e9116e 0x197c271869f0356 0x107411988948143 0x143437d887b001a) (w 0x5e61dc82fd0942 0x10bc2ee825f1129 0x2bc05c86730176 0x107432b812101a6)) (q (w 0x57c012892b0882 0x1a2c1a583b902f2 0x241c19b83fd062e 0x151c4cf80a1067a) (w 0xf1445b82fd03d2 0x138c34f84e50356 0x1532050c65f074a 0xef423c83f9135a)))))))) (q (q (q (q (q (q (q (w 0x23bc18d84f50696 0x13c3af41798942 0x1a2c06d869502f2 0x14fc0508681016e) (w 0x6ac32f84e30d3e 0x1a5409383c88143 0x197c05086490742 0x154c1dc8894816f)) (q (w 0x165c0e3834b046a 0x151c0f484a108c6 0x2843d98648824f 0x34434081270ce6) (w 0x6ac32f84e30d3e 0x101c478834a82f3 0x2dc0bc869508e2 0x34434082fd0a8e))) (q (q (w 0x197c271869f0356 0x36c2588694816f 0x28432480b70d16 0x197c0d584e30d3e) (w 0x2de117826c8143 0x20b43e287b50b0d 0x14c10a4179823e 0x161c2e2819381b2)) (q (w 0x1cf440686b90b0a 0xa8415480b50162 0x6ae094899b0f2a 0x6aa0f0c1fd0b7d) (w 0x5e63ca80b502f2 0x5dc2db863112bd 0x251c4be85b302ef 0x7840e68803050e)))) (q (q (q (w 0x1cf44068795016a 0x4a44cd82c30ffa 0x137c42541ab82f2 0xaa64bf863083c3) (w 0x210a170c5750925 0x7439242fb863e 0x250a1b2c5371162 0x1ac3d5437589e2)) (q (w 0x59c326856e8713 0xeae26484cd09ee 0x247a1e4c4ef0a39 0x40412e440d82ce) (w 0xb0c0b684e30e46 0x11d409784948203 0x116e200845a88c7 0x124e05c855912a5))) (q (q (w 0x5ca254c36f0991 0x10cc34044ad8162 0x454078885e89a7 0x68a078c077025a) (w 0x18b433241a3825a 0x13d62f6831089e7 0x1a2c284c0d10d01 0x2d423086f48a1f)) (q (w 0x1cfc3d082c70162 0x11a4233446182da 0x11a60fe86f088cf 0x153c23b80e50df9) (w 0x11de22186f281cb 0x259a18cc3190665 0xeb4009834f016a 0x34c24780d9075e))))) (q (q (q (q (w 0x10cc3a6877d0f0a 0x1804436454d8242 0x154e18d878e8aa3 0x156632880bd0c9d) (w 0x159e01e803b04dd 0x1f042b4c4650695 0x20622b9c401114e 0x100406287bf08ca)) (q (w 0x11962038476818b 0xf8223bc01b0019 0xd641cc43e186a2 0x1e6a1acc9390bb6) (w 0x143a1ccc419131a 0x15040938577880a 0x3420288728b17 0x128409385950a1e))) (q (q (w 0x144425b84b90052 0xa6250887f0b16 0x22ca093c7270695 0xa433944b9880a) (w 0x162e23d86588053 0x1a52182c3050695 0xa6014859586c2 0x19922d9c23b04f5)) (q (w 0x14dc37245b7800a 0x176e15780fe8b7f 0x17762a087550aed 0xc86281832109b5) (w 0x140e446853b0a1d 0x19222efc67304ea 0x13c02b85fb074a 0x15e2ca865f0ebe)))) (q (q (q (w 0x143c33985cf080a 0xc8c4da80648b9f 0x10242ee85950636 0x1a2c339853b04ee) (w 0x62429243238b9e 0x17c62ca83230ce6 0x165419185250ce5 0xa6c0f581c68c03)) (q (w 0x27c04982b500e2 0x1c446d809a80e3 0xe9428c85150696 0xcea038c3bb071a) (w 0x3422e80711232 0x19417f82f702c6 0x1344130826304be 0x4a42f88601030e))) (q (q (w 0x10242ef85dd0052 0x19cc2e7853b04ee 0xa6191859508ae 0x1de2032c7c10dc9) (w 0x1a32014c5dd0052 0x144c19d407181a2 0x1eec42c803d0137 0x58e250802904a6)) (q (w 0x10140c3c7790a81 0xcca038c07103d7 0x9ea130c2f706be 0x1d12131c3e30152) (w 0xffc1ed407180e2 0xaec19f429b876e 0xc8e014807111aa 0x136c19fc3790675)))))) (q (q (q (q (q (w 0x1e0c1f843ff8672 0x101426d84f70586 0x268a22ec0290636 0x1f4c3f044d18772) (w 0x10142df88cc8a33 0x4522dfc02904a6 0x38208ac07705b2 0xb6608a80f700d6)) (q (w 0x1e3a0b1c1630fe5 0x15c2874395872a 0xce202bc6651312 0xa4a2e7c31f0fa6) (w 0x94c02f8135040e 0x21fc282800d0052 0x16540148253019e 0x206c19e834b0892))) (q (q (w 0x216418b8571090a 0xedc1dd83d50b9e 0xa412985370772 0xf7a067c5411312) (w 0x25940c342078df6 0x16544c48917015e 0x341a5841f1226 0xc7c10382f705fa)) (q (w 0x1b4c18583170636 0x30c2df4207819e 0xbf44c480050cb6 0x1e8c0c34293909a) (w 0x165414984290252 0xa416581868527 0x136c19f84b8862f 0x17841fa803b0836)))) (q (q (q (w 0x1432d800d0b7e 0x1b4c2a0898902c6 0xa4c10380cf062e 0x33e3328057119e) (w 0x12220b1c38d0695 0x33c2ca4207826a 0x1c4161893a819f 0x216c01486410ae2)) (q (w 0x1b4c006831f0cba 0x26244d285410772 0xec02383fe8527 0xd2c17d8206808f) (w 0xf7417b8379014e 0x136426d853707b6 0xa4c023802904a6 0xcec3828162840f))) (q (q (w 0x58e1498207007a 0x216400685370da5 0x2624014825302c6 0xbfc1314163934a) (w 0x3418f8162840f 0x26242a28207134a 0xa20b1c02904a6 0xde426a426391f2)) (q (w 0xf741f185370772 0x98e13180048527 0x196a18bc7a70051 0x98c32583171352) (w 0xa4c12380a7116e 0x61a123c5451312 0x61e014865b11ae 0x1c42b18565022d))))) (q (q (q (q (w 0xa40c3800511ae 0x136c09a84f71312 0xe401e80a70b7e 0xbec19d801f0076) (w 0x15044c48247052e 0x81c4d2800d02c6 0xa412989890a8a 0x1418f800c800b)) (q (w 0x233c06789a5040e 0xa4129854500ae 0x1024002c6651312 0xf142bb401f8d02) (w 0x1e52002c005003e 0x101433b401f8162 0x10242bb40578812 0x150447e8884819f))) (q (q (w 0xa4129827b0656 0x58e2a280050476 0x61e19385130fe5 0x341518239024d) (w 0x24740b181870a32 0x151c2cb827b0afa 0x94c25085450a82 0x49e01480050476)) (q (w 0xa42ca82cb0d15 0x1a2a0b1c86500e2 0xc6c0b1418791f2 0x13640d4809a82c7) (w 0x94c13d816309aa 0x1504002823b0052 0x11e41a5409b8a8a 0xfc4184837702c7)))) (q (q (q (w 0x14dc093850f0636 0x6a413d41278136 0xe041bb84db0676 0xa4002823b04a6) (w 0x81e18d83f10a8a 0x24400683f508b9 0x106c03888051132 0xfc4103834b10d6)) (q (w 0x1c629b831b0dca 0x1a2c05c88d30645 0x26c09380710b2a 0x61a038c0050052) (w 0xa44b182610636 0x26e03882f70b2a 0x1a2c27b88d70645 0x26c29b83b710fe))) (q (q (w 0x26e2ca80050052 0x211c0068537134d 0x230c0d4806100ba 0x1c42a2809b0a1e) (w 0x1c413d850280e3 0x1411d802904a6 0x9e43324005819e 0xefc06183f28053)) (q (w 0x26e08f899680e3 0xc92093c11b114a 0x120c2e64045808a 0x6a62418762830f) (w 0x74a103c0a70cc9 0x160c33241d38902 0x8ce11986648473 0x1b9a053c0a70bb5))))))) (q (q (q (q (q (q (w 0xac43324247823e 0x5660ac866484c3 0x19920a7c14f0cc9 0x93433242498492) (w 0x98e3538664849b 0x199213cc6a90cc9 0x9d4332424b8496 0x93e127866484eb)) (q (w 0x2aa128c2510cc9 0x8ec05640ab8476 0x28e0518664815b 0x199204ec09d0cc9) (w 0x54c33240a98152 0x9ce139866482a7 0x1992117c22f0cc9 0x55433242318462))) (q (q (w 0x56e0ad866482ab 0xa020aec15d0cc9 0x8ec13e427b8476 0x57e11d815e84fb) (w 0xad20b2c23b02c9 0x1dc433242818476 0xa5e3bf86648527 0x1992151c7430cc9)) (q (w 0x1ddc33242af855e 0xad63e886648563 0x19920f1c1e30cc9 0x1dbc33242cb8fba) (w 0xc5e411866485f7 0x1992191c6d30cc9 0x1bec332432790c6 0xcf640386648657)))) (q (q (q (w 0x22c219fc7eb0cc9 0x208433243778476 0xe0639b866486f3 0x19921eac90d0cc9) (w 0x17e433243df9306 0x386070866487eb 0x19921ffc6f90cc9 0x1434332408f811e)) (q (w 0x121611d87b688bb 0x1992159c23b0565 0x2134332448992aa 0x8611d80208973) (w 0x199204bc23b012d 0x8ec04c450390fa 0x141611d88ca8133 0x199204ac0950cc9))) (q (q (w 0x8ec1b240b7816e 0x77e0ef866486cb 0x199211dc23b131d 0xb64332450d91da) (w 0x144e405866485b3 0x522053c0a70cc9 0x9020a4c2f10e22 0x4c00883cd0a5a)) (q (w 0x19fc002867c8027 0x96c0b4897485e3 0x4e439f82c70446 0x10042fd4139827a) (w 0x5a62368892827b 0x96e16c8115055d 0xb1e1db83fd08f9 0x1b1216cc3510ba9))))) (q (q (q (q (w 0xedc14a447d9146 0x1c6c44c8484852b 0x15a228cc3b70802 0x100404885418d9e) (w 0xde40064295852a 0xa54237851911c2 0xa541d083fa852b 0xa561db840107ba)) (q (w 0x10f41a580c30d9d 0x11da061c2950886 0xcd61ec83350956 0xedc19a86d10019) (w 0xe8423588e1062a 0xd2c20082950186 0x30e14a843d0886 0x189400e822b0ad1))) (q (q (w 0x4bc1cd42958802 0x5b42498956866b 0x3760e780dc8737 0x17d2098c4290261) (w 0x19520e7c75d06a2 0x55425e43d98ab2 0xfee05d826e87bb 0x1922235c73b0c75)) (q (w 0x4743204477823a 0x13c23b411d8ca6 0xe841d2811d08d6 0xce4199804f070e) (w 0x1c8208ec42905fa 0x10a417e86570242 0x44223bc69508d7 0x12844db44918922)))) (q (q (q (w 0x124426084988927 0x24c048804f0742 0xdfc438800d11d6 0x11c42218493064a) (w 0x24e08e84770c42 0x18400d8365115d 0x1884049811d85fa 0x30c34a409388ee)) (q (w 0xc92049c46b0126 0x112a1a3c3470a8e 0x14dc02e87f10c42 0x141404c88af0476) (w 0x24e17e8093000e 0x14dc1dd83070155 0xbf404983db07c6 0x17446c834a8127))) (q (q (w 0xee41bb800d0fe2 0xf6c3d681d90a6e 0x114204cc09305fa 0xd2c1bb800d071a) (w 0xc62055c2fd0776 0x22ba0ecc34b071a 0x11040ec80ab0d8a 0xbf404980990892)) (q (w 0x8ec08e89928477 0xbf404980990882 0x76422e800c8127 0x1c7445784d10a6e) (w 0xbf404984b9040e 0x47625c800c8133 0xfa11dc2fd0126 0xc8a0ecc1d9072e)))))) (q (q (q (q (q (w 0x8ea183c45d0a6e 0x24c18382fd03b2 0x26409a804483b3 0xe9420f84710692) (w 0x3446484a1007e 0xf6c20d84b9060e 0x7641dc82fd0126 0x1904294865c808b)) (q (w 0x46c08841358ca6 0x13c01d803901b2 0x107c20d80450672 0x76400683b907b6) (w 0xbf404984b9060e 0x55445f81348073 0xe1c1d280390e4a 0x341ed8429007e))) (q (q (w 0xc1c0ec84710772 0xbf404984b90132 0x1924473865e8073 0xf7201fc3a50252) (w 0x71c0a5889f0a2a 0xb44213865701ce 0x115c352854f0ef6 0x10a4227868b0696)) (q (w 0xe1c252848f091a 0x25440c8838d072e 0xe9424b82fd007e 0xd2a01fc03907fa) (w 0xfc34a40458772 0x101c1cb838d008a 0x174319403f8072 0xd0a04cc00d0127)))) (q (q (q (w 0xcdc1bd896104fa 0x1e2a088c5070126 0x9c209ac2030a22 0x76619b803d0076) (w 0xe1436d807b038d 0x242203dc5070906 0x56c25e40498092 0x101c34a415b89e2)) (q (w 0xff4345423b8072 0x138c1cd43078072 0x14442b743198172 0x61c16888610647) (w 0x23e411d41878cc2 0x120c2d14343860e 0x2ae1dc80aa8693 0x107c37b82810f25))) (q (q (w 0xb3c2a784410836 0x85c38983368503 0x15e4290851b035a 0xb3c45c81a4835b) (w 0x221425e81ad0ce6 0xd0c01f8407096e 0x102411d82fd12a2 0x1ebc00641ad8072)) (q (w 0x112c1a5809306cb 0x110430e4093883a 0x88411e80990696 0x24c25987a50a7a) (w 0xd0c1e881370ce6 0xfc0d684ef02ae 0x24e17e8039080e 0x1ea0abc74f0d15))))) (q (q (q (q (w 0xa041a58111065a 0x1a92088c5310812 0x1a2c094848b08ae 0x19cc21483fd0222) (w 0x13bc04988b70e4a 0xe417e8951035a 0x24e1a1823b007e 0xd2c283848312c1)) (q (w 0x1a2c4b586a50502 0x13c4339853107fa 0xbf41158725097a 0x44601c83430476) (w 0x115c2ff84970915 0x57c00e80210d16 0x1a94214809307fa 0xe4203823b0222))) (q (q (w 0x97c1328772835b 0x1a2c2508525112a 0x6b41a58325083a 0xd1c1e8823b0d4a) (w 0xfc17e801d066e 0x57c003803907fa 0x19220d6c0930222 0x2bc041865f094e)) (q (w 0x14d425b826b0a2e 0xd4c2b785a304f6 0xa041a5837d06f6 0xcdc1a381ad059e) (w 0xbf40af8007003a 0x102411d803f07fa 0x24c08880210072 0x159413d888a8043)))) (q (q (q (w 0x148429c85790107 0x13c40ed81e7096e 0xbf401081c103d2 0xe4204803f080e) (w 0xd0c33980930222 0x1a9421481568043 0x24e01c823b07fa 0x1ebc03d80490019)) (q (w 0x117420e844b0696 0xe41e884070912 0xbf40ad82cf045e 0x13bc01f80930042) (w 0x113c07a825a8223 0x4a409a848b0896 0xa74079812b0c92 0x14c42598187062e))) (q (q (w 0x10242aa84070222 0xf5c1c0815b059e 0x8ec21480210126 0x3ce27782fd0072) (w 0x83422783e70755 0x28434f81290916 0x12dc25e849b02ba 0xb3c214868b01e6)) (q (w 0xff404a82fd02b6 0x8ec01083d70702 0x19cc01c803f0126 0xd0c33940218686) (w 0x1c9413d86ea8127 0xb5c01c840902be 0xd2a050c093041a 0x195c3d7877b0132)))))))))) (q (q (q (q (w 0x129405081910296 0x26601f809305fa 0x11ec21380e70ded 0x2440fc40a18a9e) (w 0x1fc41158097034a 0x8401f82fd0132 0x168a04bc09305ae 0xcdc1a588710a0e)) (q (w 0x6c45b822b0e4a 0x28404b8007004a 0x8401f83fd05fa 0x24c16b803907a6) (w 0x79c0418520812f 0x12dc25e853903b6 0x7044a881e909e2 0xfc01c840905fa))) (q (q (w 0x25c34540838126 0x20e041803907fa 0x902024c04903b1 0x25e345830b0f52) (w 0xcdc0d781a707f5 0xff401f8091012e 0x20c35281370072 0x12dc278815f0476)) (q (w 0x24c392802505fa 0x2663928025001a 0x26402e8097066d 0x9435284f102be) (w 0xbf439284b7026e 0xff4041823b007e 0x6940af40978072 0x13dc15d80af03ce)))) (w 0x115c2ad855f0d86 0xfc1208527060e 0x9409b80970126 0x26611d80830d4a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2040039),(9,46732801024005),(10,66527433515093),(12,7674638256168252850309),(15,6510010387),(16,125908914184313),(19,108312298430598),(20,136901614182452),(23,2617425927),(28,15369699541),(31,15369674961),(33,1035923583082487951),(34,117112150016204),(35,8523377665533124206727),(36,7674728344656025108615),(37,140203236565127),(42,468429889603969029),(43,136903760986196),(50,8523368657784919220356),(51,10773348928149529100292),(56,122060287959187),(61,1148532268081922220),(62,113260906021007),(64,7674566190327542120583),(65,9408870919014527737909),(68,7563957791726800871560),(69,69826370846779),(71,1031427681043161140),(73,15369674934),(74,127008962437172),(75,8449626716382748942389),(76,8449568143199314059317),(77,10470162465),(78,86321663205428),(81,86321663090740),(83,66498779175494311507755060),(84,117107988668468),(85,8449568168491772575797),(86,954845044417790005),(91,828762947891413044),(93,12819292332),(94,123703179010133),(97,15101255893),(98,1013428127350055059),(103,2040025),(104,712789),(109,127008962781399),(110,468429893160804397),(112,1148513574035103796),(114,77077138554231571340304516),(117,8191178622027387027601),(118,127008761045158),(119,932341890627543180),(120,67103057689934427164221585),(128,549710667369640007405794680873),(138,9408839372927153684625),(142,7969952814324289404980),(147,8302034753247350325281),(152,123709487718493),(156,4685720721841541398565),(157,463926289976598566),(158,1040455223410819208),(160,468429889805295621),(162,6778429485),(163,3984965149814423920645),(164,55531041890309),(167,95119098552372),(169,92919806599220),(170,125905424130100),(172,95118829854772),(173,125907236134964),(174,125905155432500),(177,122609976590540),(178,1026915284114505781),(180,1153061707440644256),(181,31131795439656287464644612),(183,123709890871453),(184,56628540227631),(185,255033179546539802133392408580),(186,17531416839961858464342022),(187,274853519207667371243443904518),(188,69825498374173),(189,10847144912193109417993),(201,91880170278820815613198341),(203,4095636594410358423596),(206,15101321420),(209,112710479126663),(212,9408771827179080302737),(213,572013234279079976),(222,1153052361793077445),(223,4648863265240792809516),(231,240188780698889948748083937284),(233,140754602877100),(234,13429698115552707969092),(235,257522057164140956479348129820),(238,12819341489),(239,136903694671924),(240,544994935452770372),(241,828760199582089268),(242,140203236565158),(245,16711868542),(251,13503588686185123004494),(252,100615448576132),(254,30240126795781),(257,140754602909886),(258,1787976883573620754),(259,117108525670452),(262,12282159236),(264,4026900497),(268,936844940499099784),(277,15369609380),(278,8301823051074750234764),(279,12282388532),(280,12550823988),(281,12013690932),(284,1121500773102043188),(285,15369674848),(290,7932955736241568268423),(291,3557138461),(292,846777896962129972),(293,846777896961998900),(294,828760198978109492),(295,846774597487591476),(296,846777896022474804),(298,125352446599209),(299,34088820334630),(300,423386197889835030),(304,103915459944500),(305,828757449729155124),(313,101717107875892),(314,136901614297140),(316,855785096552300596),(317,136351858360373),(318,136351858475061),(319,136351858475049),(322,631418941572030871145016434838),(324,53803323994527483543601180),(325,98531217857769513719308294),(326,123709890928846),(327,3837197513300155637798),(328,1013423728363749521),(329,846777897297674292),(330,8449622213886458642565),(331,1121499673590530100),(332,572024229395554336),(333,1121517267924459716),(337,828762946817654836),(340,1652882090032988199),(341,3689754183243829649412),(343,103915527053364),(344,1121496923536261172),(345,66497266479428222669914165),(346,846777894210412596),(347,414377900197380128),(348,140754199961652),(355,140202162692303),(356,69823804758733514997424190),(357,828762948495392820),(359,140200551833772),(360,17114325164),(364,314466089898005497289764077600),(365,224851335888900),(367,86322065752196),(368,1148541614937571541),(370,906210194384828244073138995238),(376,116556286443604),(381,118208037281844),(385,8449613206687674122437),(386,1031444175261311109),(388,8412688191693260423366),(390,7342632904285098229892),(391,56631157776391),(396,4686017986907825692713),(400,127008023109798),(401,9482775009246549098686),(403,7859141735599918260276),(405,117107988676660),(408,8117540287063730061449),(410,1153045214564819101),(414,1148536114828992564),(415,557139516457641663908730273844),(416,4058752127206894788649),(418,27203819665191650963038214),(420,1148548762098589886),(424,53332622811168),(426,222105241526313),(428,802221719300356454291347898377),(429,490943492714512433),(430,125909249695949),(432,2040033),(433,1040432681274720391),(434,959367336481046660),(436,468430991934496847),(438,140204444491921),(440,140751247114413),(441,100064081666101),(442,1153047412648288401),(444,118211795263540),(452,7674624745370176069774),(453,1013430876934627488),(455,140203035205839),(456,68007870329103000978653317),(458,1013429777422925957),(460,1819524072003149856),(462,1022438075987951764),(474,14351972260597132320786),(480,4464575992131244785671),(481,127008694296791),(484,1071982619355881648),(490,1148515222295814196),(492,9150598488138068492316),(495,855784545856962612),(496,240188780809624484977198759964),(506,747680009971744820),(511,846777895552704564),(513,16711950551),(517,1013428677709635717),(518,127008962699303),(519,126451958226985),(520,4464575975085928947734),(522,222105577119788),(523,6376087637),(524,69822142816288),(528,1017936126030790834),(529,1040453574210543748),(530,1148538315932745878),(534,436899197472735261),(535,1040432130780610710),(538,140203236311206),(539,32988905865221),(541,572010484829118496),(553,1783495277937418316),(557,68010268689594547740868765),(558,125909249073204),(560,572013781216305193),(561,1148541614333493405),(562,123709353992340),(563,1126023616599310493),(564,1787959292192882711),(574,8117540287060240408710),(578,702644564997996597),(586,8302034749398522790045),(587,9664471073),(591,224307217989731),(596,4058752127208774164559),(598,255033179546539802133392449540),(599,463926291520200745),(600,6509895697),(609,2454426608217461897916756739112964),(610,463918594066391081),(615,1319609671501783044),(617,116554742865949),(622,571983915489803958286568579094),(627,108312969494662),(629,472933491916029989),(630,126459139006569),(633,9408969982263881269300),(634,1824005133320118278),(639,441403896880578610),(641,125909249400884),(644,1736791),(646,127008962355252),(647,1753300),(649,8117540287063797243956),(658,8523220012053610373207),(660,2751701009),(669,16711852216),(672,1013428677844238486),(678,53332018651165),(680,454916894853079072),(681,1040450275608494213),(691,855785096552194183),(697,1013428127350055044),(701,213856219611140),(703,216055242866692),(704,968378385771675814),(706,213858904293420),(707,222652312633348),(708,3318039),(709,9408825870374608806038),(710,1148544913472413846),(711,1475820599486753849348),(712,30226281806182569916547076),(713,3318025),(714,2039904),(715,15503999183),(716,9445881514501254865094),(717,468400752277372945),(718,3173083187703512612868),(719,3320765255823988736044),(720,3557064723),(721,1148548762098712766),(722,8191178622027588354190),(724,3252517),(726,335889),(728,3252519),(729,101717040758837),(731,1026874047126208553),(732,216057927548972),(733,19042574141505591390339090),(734,217707194990636),(736,222105241501740),(737,224854020571180),(741,3557138473),(744,972895731106373767),(747,47831507533831),(748,722988418703555085364703068164),(752,127008492937429),(753,3252549),(754,3318085),(757,3252551),(758,3318087),(761,15052948535398095282194),(762,217709342736460),(763,490934144717955118),(766,80274080784516),(769,140203236565207),(771,3318109),(772,3318111),(773,3800484171886811750438),(777,486445941139087401),(779,3837377668281373466665),(780,1022438075987976340),(783,2213848004917117108228),(785,1008892084881121335),(786,1031448024222597253),(794,69825297080375),(796,46733808074805),(817,127005875118215),(840,8486511172590022500448),(855,69825297276990),(856,4026982453),(860,222105442828317),(861,1824005679988391940),(862,69826370789398),(863,572017629976780822),(864,69825297047574),(866,959353042293014660),(867,50583239622709),(868,1130524467246309524),(869,34088551882774),(871,123709488226454),(875,1035932930072174726),(876,495453140528439366),(878,7932847631706153353351),(880,1148519072331612310),(883,3557138464),(885,1022421581367271574),(886,122060287959175),(887,140202229817479),(888,218256749289476),(890,3691421732),(894,118210855846020),(895,69825498669118),(896,12818186272),(897,121510330744989),(899,105015844151461),(900,118761685926023),(901,972894631258988691),(903,127002116546615),(907,69825498636343),(908,55529364168745),(911,105007051849766),(914,125909249728676),(916,118761014722696),(917,118761551667336),(918,4095636601008770613294),(919,14905239456675306741796),(921,32989040255012),(922,3689754181594427990020),(924,572010484829143110),(926,69822679744544),(927,34088551882790),(928,180241),(930,139654687866964),(931,3837377660034230853670),(932,5838733331),(933,69822679785510),(935,69825498677335),(936,1819487788119498793),(937,140754200223957),(938,17181909205),(940,6510067772),(941,120411020517526),(942,218254266122244),(944,66498779238544706290983045),(946,83017289097254),(947,1017933926738911410),(948,30239321489415),(949,1237024),(950,7010591510958058078358),(956,17249017982),(957,140202431127709),(958,53332018757661),(960,100616454447133),(963,459414994439020584),(964,257522057164208510473557360676),(966,140203706245310),(968,1824027674583752780),(970,794646),(971,105007051751446),(974,69825095983126),(975,391851654179504150),(978,1126024165952250003),(983,117110270566547),(984,1013430876867526816),(988,16711950520),(989,127008962560166),(990,69826371084375),(991,972895730301067411),(992,118209782145156),(993,15503843494),(995,3020136465),(997,995397782700515474),(998,8191286718314249928849),(999,855785096551489559),(1004,4058752127205888040982),(1007,24741763350557),(1009,9408852906269715611798),(1010,1148555358832672879),(1011,8301827554674377588872),(1012,544992186539229222),(1014,1040455223477338247),(1015,6494006103054195196039),(1016,15369781453),(1019,1153061707238981804),(1020,38386604776471821335707652),(1021,855785096552431751),(1022,4161200147),(1023,572010485097168925),(1024,47833453936695),(1025,2250764014361342476316),(1026,1121517267924459668),(1028,3837386691973973729321),(1030,69822679752751),(1031,7674638256169058181253),(1032,8523395679381877997718),(1033,127008023158934),(1034,441397847553171511),(1035,69827176046639),(1036,119861197504711),(1039,405368501919383568),(1042,972891882479747205),(1044,122060220833942),(1045,468430992672219143),(1046,2751725573),(1047,8523595835),(1048,1786065),(1049,118761685926095),(1050,84023517546414327094984713),(1051,8302039256846978089120),(1052,6308945939),(1053,3726656680789526233092),(1054,8302034753247350333585),(1055,3837386691975785865248),(1056,1837514832556367876),(1058,14967038078),(1063,19042611021480191014010896),(1064,1153061708313002129),(1065,130857387704535),(1066,140203236540631),(1067,544992186538844167),(1070,1148541614467727558),(1071,936844940499099788),(1074,17114800344),(1075,468430992873742368),(1076,98531513050719486512644174),(1077,1148538315999994054),(1079,53332622876701),(1080,1035950524204638342),(1082,125907840303268),(1084,62870636653085369849487496),(1088,129757876101284),(1089,17114800312),(1091,6457112614906776092808),(1092,972895731307823254),(1094,16711868600),(1096,17114800343),(1099,237590),(1100,990910679573217413),(1101,122608365330542),(1102,6509797398),(1104,1153045214564942039),(1105,990910679572783237),(1107,123709488226487),(1108,140203236540623),(1109,1153061707440578750),(1110,3691421725),(1117,69823015346224),(1118,1121518367771648213),(1120,53330475032593),(1122,69827176546359),(1128,69822679760918),(1134,118761685901447),(1135,4161241117),(1136,15101255815),(1137,8302034751047588905117),(1138,1148543802752180263),(1143,15504023759),(1145,130857387614374),(1146,8302034751047790600349),(1147,69824827285557),(1148,6510272567),(1151,123709555245192),(1152,1148518522240155798),(1153,906210194384796718875747663942),(1154,1148519072331612326),(1157,483381),(1159,727940178971584252433408524294),(1164,1122336),(1165,828762948495523990),(1167,127008962699430),(1170,130857387729111),(1171,140204444491960),(1172,1013431976379072662),(1173,1031445275242807444),(1174,17114800341),(1176,12839352759550854438940),(1177,6174711827),(1178,6510051376),(1179,544996034964398118),(1181,4161085457),(1182,55529028624425),(1183,1837521980522930254),(1184,468430988847120391),(1186,5839044627),(1187,33539064520742),(1188,69826370822199),(1189,1148536114761842854),(1191,8191322743263783526545),(1193,51682885427238),(1195,4058752127205888016406),(1196,999917878961954963),(1197,55528894382121),(1198,1783478785128718412),(1199,1648378493358686257),(1200,9408965508355497320620),(1204,6510067760),(1206,224854221955118),(1207,161082346160172),(1208,1004372540053184550),(1209,454896551270432809),(1211,572024229798355023),(1216,224855966539780),(1218,2109625644956564222952354003386400),(1219,30829748429675369062522886),(1221,222109872152620),(1222,222105442885678),(1224,554003234286264358),(1226,1035919731637133382),(1230,1013430326977396884),(1232,123709353918600),(1238,999917328870719671),(1240,968375087236694163),(1241,34088954470432),(1242,1040449725718372535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751182,get4 s2751182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4843ff830f039d 0x1a9434f865708ae 0xc2c192894506ce 0x6c05283370d16) (w 0x123200dc007001e 0x36421d8351068a 0x115c41c81210ffe 0x12605d80488143)) (q (w 0x195c04f80e7801a 0x1a7c22b830f0142 0x6c29c868b0d4a 0x128404c84bd09e2) (w 0xff417e8083012e 0x24c11d803f0072 0x1a9439c868a8037 0xc2c438837d12c2))) (q (q (w 0x165c003801d066e 0xea402280ab09e2 0x1c9425b87f10a66 0xbf400d839d1256) (w 0x8ec01f803907fa 0x39a00dc0930042 0xe74495845d0776 0xbf40ad8021007e)) (q (w 0x86049801b045e 0xbf40ad803f0091 0xcac00d8093045e 0x102435080210036) (w 0x5ac120401b8072 0xe8424a4021832a 0xfe2ba88aa8073 0x5d2024c159049d)))) (q (q (q (w 0x28c07f4083806e 0x72c399409380d2 0x2664d982e6812f 0x16e429185e910d1) (w 0x2642045c08b0aba 0x1b2a050c81703da 0xada019c73f0066 0x122c22c83cf069e)) (q (w 0xcc4c340ab891e 0x39e16d88408067 0x3ce41685870731 0x195a047c08f0cbd) (w 0xc1443a40f589a6 0x250407940ff8696 0x2fc00180588223 0x4860dd865e80b3))) (q (q (w 0x382095c1550cbd 0x4d610c83d510f2 0x10d20a5c1b70cbd 0xfbc0aac1670616) (w 0x59c3cf415792a6 0x2e426a84d70616 0x20040aa825c82bf 0x2e40af85a30576)) (q (w 0x83c2e141558a02 0x25b417382eb057e 0x1d416f415f8832 0x187a089c1170226) (w 0xb4173824703de 0xa9c06c80d305d6 0x5d644b865682d7 0x8bc134817d055d))))) (q (q (q (q (w 0x1d40c6418784e6 0x12044a781170382 0xe7c042418d85ae 0x1124053807703f6) (w 0x1a402f807e810b 0x101c205407f80ee 0xf7c03b8042814f 0xa2423a82d7022e)) (q (w 0x46c11782530136 0xa12021c11f0aaa 0x1b82021c043045e 0x10e117804304e6) (w 0x1b400a80850cf1 0x1a4c1a586850d22 0x8e40d483df031a 0x190416b89010b16))) (q (q (w 0x46c11780430ca6 0x10e08f8129024a 0x12203fc3d500fd 0x8bc03f80e1055e) (w 0x194c320820d0146 0x1fe101834a8093 0x11d42ba803f066a 0x47c021804905ae)) (q (w 0x21608d81250252 0x38623a85750fed 0x10f41a580e90f99 0x56415883d90886) (w 0x1f2c08a40e98386 0xdb41ec4115838a 0x45407080e90656 0x38600682d708ea)))) (q (q (q (w 0x3a61ec8275124d 0x3840748407024d 0x11d406580c70182 0x10c02480850136) (w 0x46c0928129023e 0x191c05e863c8087 0xe4407b40498c7e 0xaba042c069056a)) (q (w 0x2ec13c808510be 0x26e051826300d2 0xf6006803d0101 0x2ec157806b07fe) (w 0x83413c826d0596 0x1241d1822f0136 0x26e092853f0236 0x92c1698187067d))) (q (q (w 0x26c2228207064e 0xc34494409b845e 0xbec13c80bb04c6 0x8bc04d80cb08de) (w 0x30609486408137 0x26e04d81290d29 0x3414b87070fdd 0x28c04e82af00d6)) (q (w 0x9b416580bb059a 0x8bc34982390546 0x30404d811b0252 0x221c13440e1824a) (w 0x1a405d82af003a 0x28c0f1824b049a 0x49406080e1041a 0x62070c11b045e)))))) (q (q (q (q (q (w 0x7ec10680770746 0x6611782d304d2 0xabc10680a30109 0x66070811b0032) (w 0x21609287b90c8d 0x66070809b0032 0x216070809b0109 0x159c0ce806d0101)) (q (w 0x1d41c480bb01d6 0xffc0064075874e 0xb4c05d82af04c6 0x64042807504f2) (w 0x47c32b811b01c2 0x1d608f86568033 0x1004471875b0695 0x1d4065846f0d9e))) (q (q (w 0x98404940818236 0xf2042c11301d6 0x1b442f82af0126 0xa440b78085033a) (w 0xf61d3822f04e2 0x3bc085816f01f9 0xabc035821d0712 0x1ae1d382d30176)) (q (w 0x1ac049820d0079 0x8b4036819c807b 0x3ea035c0f100ee 0xf601e80df013a) (w 0x98415780bb00d5 0x1114287406b874e 0x46c03a806b007a 0x11cc01c403d8102)))) (q (q (q (w 0x8c4ce834a80d7 0x42400680f900de 0x1ebc1038445018e 0xe408682708047) (w 0x8e117807d0046 0x3ec08782d3055d 0x38c232834a80db 0x81c222811b00da)) (q (w 0x29c006406d80ea 0x1ac011806d018e 0x46c01e80490f5e 0x49403a801904ea) (w 0x6609486950102 0x302011c93d0b6d 0x7c4050403d824a 0x1ae26f89028093))) (q (q (w 0x197a036c49d0781 0x53c32f406f8436 0x1de13b865e80eb 0x197a03ec21f0cbd) (w 0x18c32f4081842e 0x17602e865e80c7 0x197a042c1530cbd 0x5f432f409384e6)) (q (w 0x2760bf865e8137 0x197a050c1850cbd 0x54432f40a38306 0x186030865e8183) (w 0x197a06fc1af0cbd 0xa432f40e18302 0x38e0d9865e8053 0x197a074c1b10cbd))))) (q (q (q (q (w 0x6d432f40eb8372 0x3c60c8818a81df 0x9ea07bc19102c1 0x6442d940f98322) (w 0x3f609584ba81f7 0x3c2084c0a309b1 0x4cc3f340f183fe 0x1a62034c06900fa)) (q (w 0x44120410b926e 0xacc07a401181aa 0xe8434a848f0852 0x10941a5410f870e) (w 0x147429083830af2 0xcdc20082f9096a 0x41c1fc41138676 0x1cc01e83bd021e))) (q (q (w 0xe941d083970696 0x4ac0568113071a 0x143c29f80ef0182 0x2ec122403d8036) (w 0x20403781c7046a 0x33402e86dd007a 0x6c34f850f09c6 0x1e003800b0f76)) (q (w 0x1b74122810d1021 0x14e402e850f019a 0x2e18f80a309b2 0x1a5422781050071) (w 0x1a2c15d85250ac2 0x13dc020881304e2 0x1a9426c853909b6 0x195a01ec31f086a)))) (q (q (q (w 0x13401e80418f02 0xc7c02e8093018e 0x14e41b1800b0146 0x1394051831f09b2) (w 0x103a005c69909da 0x143a01ec0e10312 0x2c00d8007063a 0x26c40064007807a)) (q (w 0x362005c01d01be 0x8ac0628695092e 0x184031800b001a 0x2e00d850f009e) (w 0x1f404480690ae5 0x4a432486570d2a 0xf608d81250f02 0xbd2026c52d0b21))) (q (q (w 0xebc49983cd06ae 0x169c2d5857b0bca 0x4c016804d00ce 0xf4034c0d901a6) (w 0x24c095814a807b 0x1a7c271800b007a 0x6c340850f123e 0x834136400b894a)) (q (w 0x340b282370126 0x1a540538656807b 0x135a039c5250f02 0x195c2808703073a) (w 0x4a4039816b0d4a 0x3e17f800f0f86 0x9400789a10d29 0x3e00e808505fe))))))) (q (q (q (q (q (q (w 0x1d400ec7af0081 0x13b4007800d007a 0x1a2c005869909ca 0x24c00e800c801f) (w 0x139407780e300c2 0x96007800b0d32 0x774048801d04a1 0x24a01ec26904da)) (q (w 0x71c11a803d003a 0x9c200ec06f0102 0x71c11a82cf0ed6 0xf403986a4807b) (w 0x34030814b0126 0x1bc3248125003a 0x3c012807d0102 0x1a6427284ed0d16))) (q (q (w 0x1843e0400f8016 0x26d41fe88130672 0x1394276800f0636 0x4f2007c00b0d32) (w 0x226c4d6401d8742 0x1a9429c84f70b02 0x136429b88f30a02 0x3c012c50f0636)) (q (w 0xba005c00b09da 0x20fc4c2400f90ae 0x4a42a884310856 0x1c042c0403d893a) (w 0x19cc07c822f0032 0xa9c21b816a8083 0x1e003800a80e7 0x161a005c11f00e5)))) (q (q (q (w 0xca41f940739266 0x13e436c409187f2 0xaec29c82c8815b 0x1374057826f04da) (w 0x29436240c18146 0x13940a080e6814b 0xc401a80d4818b 0xd61bc811c8063)) (q (w 0x128c11b84211031 0x26d4048800d1112 0x174417f82f70f82 0x1c0c4514091876e) (w 0x21ac22080e4818f 0x15ba06fc2c7018e 0x202427b852b0e3e 0x136a072c16d0682))) (q (q (w 0xd2050c31f0142 0xbe439440358122 0x174400d80348123 0x1dc2a24035876e) (w 0x3ae05180ea81cf 0xfaa082c4e50e8d 0x95a083c3ed06de 0x4361078355082a)) (q (w 0x39a087c0a30f75 0x20c441241138812 0x28628080a0822b 0x3b208bc01b09d9) (w 0x4ac25e409d813a 0x2064283859881db 0x2284223843f0696 0x1aa093c46d023b))))) (q (q (q (q (w 0x1ae3f486d90552 0x24c07080cd016d 0x336049833c816f 0x19ca09ec6e70959) (w 0xb441914141819a 0x3b40ad853103a6 0x13fa076c48101fa 0x2c32b40fd8826)) (q (w 0x15d401f807e8297 0x53e03c834a80ff 0xf40a8c4cf00cd 0x24cc1e684310d3e) (w 0xb42ce8227075e 0x34c06c86e70026 0x1a541f281291216 0x10c400b8150807b))) (q (q (w 0xebc0a8c3cb079a 0x4c026859d0482 0x137c06c80d3005a 0x1a541f281290d3e) (w 0x1054174403d807a 0x2c409085870412 0x1b9c09b804f005a 0x7f437a80d901a6)) (q (w 0x14fc129827d0252 0x2c623480d2809b 0xf601e804d0d29 0x52a026c3a10f61) (w 0x1a0401e8575024e 0xc44487403d8a1e 0x782093c49d00da 0x5020a9c35b078e)))) (q (q (q (w 0x140c03d4141807a 0x109419785370696 0x3406486ef07f2 0x3b417d83010dfa) (w 0x8ac422865700f7 0x155434c854d0256 0x105427a806a8193 0x1ae3ac8211057a)) (q (w 0x25a41d681530aa1 0x15340eb82bd102a 0x1274094883f10ce 0x1ac06e884e81db) (w 0x20fc07682eb0eb2 0x1274094886700da 0x542aa80c90d3e 0x85402986f080d7))) (q (q (w 0x16142e280d901a6 0x1ac34a40c98b7a 0x1ae2878141007a 0x4cc19d843f08b5) (w 0x10041d18063107a 0x11b42ba811c81db 0x2bc1d487e2823b 0x10a408e81750796)) (q (w 0x11b420085751142 0x1ae287806b0267 0x4ac115884500f5 0xf4035855509da) (w 0x19cc2a6865680d7 0x13c090407b8d2a 0x50617580d90412 0xf403580cd00f5)))))) (q (q (q (q (q (w 0x1fc081875a807b 0x74c0378371089a 0x15d408e88a102d2 0x143c01e840108da) (w 0x48c216403d8d02 0x99c0ee80e880d7 0x8fc3e780d280f7 0x336275815080ff)) (q (w 0x23ca058c0b10b79 0xf428086730146 0x168c057879681d3 0x21540b384810b1a) (w 0xf4074850111e6 0x3a60518904807b 0xb9a01ec03d0a1d 0x392081c2e90ea2))) (q (q (w 0xfcc1fb85330616 0x1f6415d87e481cb 0x217208ec16d04ba 0x104408e830b0a66) (w 0x11b407280af08da 0x476118876681cb 0x396271840101c9 0xf344ad843105e9)) (q (w 0xc1d78933044e 0x54617a83cc8247 0x1a7a0a9c2550079 0x56e28781598c06) (w 0x19cc34c86eb0975 0x4141e6813705da 0x16740f983af0b42 0x3e40df80af005a)))) (q (q (q (w 0x1b9c41680d301b2 0x14fc34a890b0252 0xf406882bb0aaa 0x174c21982ac820b) (w 0x5342d585a900e6 0x67c0cd805103a2 0x19cc117894b02ce 0x129441682830a1e)) (q (w 0x3442db8129126a 0x138c0ad4161807a 0x41434a85b702c2 0xf22082c0d1007a) (w 0x7cc0bd415b86ba 0x58609f87470342 0xf409485cb0161 0x2c608282c1057a))) (q (q (w 0xf4271815902a5 0x2394147880282a7 0x2c42db89350a9a 0xb0415e803d02a6) (w 0x1a5428783e5020a 0x41629887f08163 0x42c0b3804104d1 0x14041a5869f020a)) (q (w 0x15b429a854f09ee 0x14fc236856b0ce6 0xaec01f803d0aea 0x1a7a01fc50f0162) (w 0x11b42b6850101ca 0xaec287803d0aea 0x25a401fc0b1007e 0x2c616b86728083))))) (q (q (q (q (w 0x12e0f2804b01e1 0x5a2020c0410d29 0xfc2ba82e90236 0x1a6201fc50f0082) (w 0x10601e84e50c06 0x82c2aa890b037d 0x20d406c40e5841e 0x16242f2812301a6)) (q (w 0x1a5407281290206 0x39601e803f002a 0x253c1c4880f0bf9 0x3c61d282fb025a) (w 0x1df41b584170555 0x3d432b848f0916 0x10c416884501e2 0x8242aa86730c92))) (q (q (w 0x39401f8213094a 0x1e22021c03d0d2a 0x185c295822505de 0x1a7a072c13f12e6) (w 0x52409185871282 0x25b42f3898d027e 0xfc01e820b01ca 0xf434a85b70d32)) (q (w 0x103c2878043002a 0x7c2c34043807a 0x7c472810c803f 0xfc0948769105a) (w 0x24f434c40e5807a 0xf407285b7007a 0x103c0218695002a 0x21142d14043807a)))) (q (q (q (w 0x10c280855510aa 0xd2a072c50f0162 0x12c477878d02b6 0xfc104803d0942) (w 0x39412980430a02 0xfc0118698807f 0x1a5401e80e5002a 0x10c020850e8047)) (q (w 0x1a0428781330046 0x5c409e87948047 0x1ac414f81290446 0x3ba01ec12903fa) (w 0x227432b403f8256 0x1bf438588188083 0xb1c1fe80c701be 0x10c02086948087))) (q (q (w 0xff441483f1015e 0x8c0618023076e 0x11f424240418902 0x11c030835f0662) (w 0xc6c40983390666 0x21a021c2f707fa 0x11e0968089029e 0x22402383930695)) (q (w 0x11fc2d2404780fa 0x32c1c980790712 0x5c39a404b825a 0x11e096804680f3) (w 0x18e4121814500f1 0x10ac49f859f12da 0x158203cc90b0862 0x5c403c845909f2)))))))) (q (q (q (q (q (q (q (w 0x1db203cc2230586 0x2bc36040878176 0x195c04f86fd1112 0x113c3bc8673115a) (w 0x201444c87530226 0x22620283b7117a 0x19ca04fc40501cd 0x1a040f5809f00f2)) (q (w 0x1434f84290112 0x11fc18140798d42 0x27e17684ae8113 0x37e35080050d3d) (w 0x20b406c80210c15 0x82c2fb86128043 0x90c152829f0042 0x86270813f0252))) (q (q (w 0x10a4340809f0535 0x27e06f80790d42 0x1a6445e80890535 0x27c35084290d02) (w 0x12c048834a8113 0x12c406c8649009e 0x223407d80cb0eb6 0x840948699019e)) (q (w 0x2241e280f50862 0x165403c86a101be 0x31c00640218d42 0xedc3d785d11066) (w 0x10042a0404b87fa 0x48427388fe80f3 0xd2a044c00d00c2 0x242c0b9409188ce)))) (q (q (q (w 0x3204fc2230ffa 0x12c32b40c791ba 0x206402781148097 0x1c41fb80d9001a) (w 0x2bc227875b0dda 0x4a420280d30916 0x8635080210b2a 0x135a067c3a108c5)) (q (w 0x10ba072c4a10146 0x14c2c340e78146 0x29e053836481df 0x135a078c0a30a49) (w 0x140405184350c32 0x416100811881f7 0x32085c3e10915 0x1a2a02ec06100ba))) (q (q (w 0x1d5435040618042 0x19e447c8060822b 0x4543344119822a 0xd8435041158232) (w 0x150a08ac1150233 0x1de350811500ee 0x1da08ac0d100c1 0x18203bc06101a2)) (q (w 0x1a8403b877906e6 0x84089850e80c3 0x442030c6a100c2 0x4fc27080778b42) (w 0x37c030801b0d32 0x18635085950252 0x4a42eb874901e5 0x86010850e81bf))))) (q (q (q (q (w 0x24b4350874500c2 0x8608a80210d42 0x18626480830995 0x1fea041c09b04d1) (w 0x10433a41118312 0x10434541158cd6 0x3c4339411b8d4a 0x7da078c69f0f0e)) (q (w 0x1a5a090c62b08a6 0x25a2091c6850082 0x22ea024c049058a 0x19ba04bc2a5012e) (w 0x4ce338866b124a 0x18fc32289250c85 0x34c01680d8827b 0x34c06c80590293))) (q (q (w 0xb0c019874a80b3 0x1a1c00e868e8067 0x4f200ec13301ca 0x11a00ec01d00c6) (w 0xdc40b1404780c6 0x39c190881100de 0x15e433980a30196 0x121c010853f0636)) (q (w 0x15540d5869f0d16 0x38c03e864880c7 0xba409286f5026e 0x59c14f8033101a) (w 0xb0c3a5827d047e 0x8429f82530446 0x30c05180248067 0xcc34586950ce6)))) (q (q (q (w 0x8408d80630d3e 0x168404680cc804b 0xb4009859d044e 0xce08786688027) (w 0x11fc23c80430695 0xcc33d40438bc2 0x34c00980d88067 0x1743f640138252)) (q (w 0x19cc32b87af014e 0x1a5420388f70016 0xf9434f850f01e2 0x22a4285834880c7) (w 0x1c0c05280fa80fb 0x28605187c30142 0x19ca052c0cf0d29 0x2c32b87870142))) (q (q (w 0x18e28780630d4a 0x9601283e50d3e 0x9437a81d10d61 0x33605d85808143) (w 0x105c21c85e30c1d 0x13dc2ad835705ea 0x149c0a186c70c72 0x90c0948033003a)) (q (w 0x1a7c3738145047e 0xa9410883e50016 0x9434f831b0086 0x14e4066401d8142) (w 0x7408a80a30212 0xf940e4831b0142 0x76012869f0042 0x7434f80630d15)))))) (q (q (q (q (q (w 0x122c0a88930803b 0x15242ab848d06a2 0x66424f89690a5e 0x89c2d0808d12b6) (w 0x34c06c802d01e6 0x17940af882d0016 0x9609483990c0e 0x24f409c840d0d31)) (q (w 0x841f2811b0dea 0x154c331800c805b 0x192420083a30f7e 0x19cc01285ad0d2a) (w 0x1a7c08d831b005a 0x9600e802107ca 0x44432482bb1275 0x37c34a80a70cc6))) (q (q (w 0x2c07c86730cae 0x1a7c00e853f11ee 0x84012868b0a1e 0x58416e872e805b) (w 0x16842c385b50206 0x6c34c813f09ca 0x4a42eb882d11f2 0x94345850f003a)) (q (w 0x2c32b80a50042 0x94287802d0d4a 0x127441f8126803b 0x2fc029822700ce) (w 0x17b42d485b100b2 0x17042de85930b12 0x1b9c06980d90292 0x12409480211216)))) (q (q (q (w 0x842718076804b 0xc400787e8805b 0x148c254400f8042 0xb0c462808b0ac2) (w 0x243c27c83108067 0x44295804380c2 0x16240018001017e 0x16e42d785c10bda)) (q (w 0xbc26640019216 0x161c001c0311056 0x4033852b044e 0x242c2e085850b4e) (w 0x16742c780d48003 0x14ac11381430006 0xa94092823f0486 0x10a000c0010dce))) (q (q (w 0x16e42d785c10bda 0x117c2f5861a8007 0x1524264836f10d2 0xb142ae85610a46) (w 0x117c357401189f6 0x13e430483cd075a 0x27c01985c1002e 0x4416180970dea)) (q (w 0x51400140179216 0x3ba001c49d1216 0x34c06c81490166 0x40078002805f) (w 0x19ca000c0170022 0x7401e800b0096 0x6f419b40038d02 0x13dc02e830b0036))))) (q (q (q (q (w 0xec43de87af0e72 0x42c3398657070e 0x2c2bc843b091a 0x155429f8129007a) (w 0x1a2c22b8681090e 0x37c010801d0006 0x92001c0030d16 0xc068803d0026)) (q (w 0x2340a8400f803a 0x1cc2c3813f0862 0xe6401681490bca 0x3c09480d3105a) (w 0x20da001c01d0006 0x1ebc02e80390e56 0x195c3398445025e 0x1a2c203800b11ee))) (q (q (w 0x312007c6950186 0x20e41a6802d05c6 0x20dc09f84af0e32 0x6c01c8699089e) (w 0x1114053812f0056 0x3c23086730296 0x1a0406184070d16 0xc34a8021003a)) (q (w 0x192423780ec801f 0x426f8069024a 0x34434a800b0cae 0x601083c50a1e) (w 0x11bc06588f500f1 0x16b40a586490746 0x100400084610ce6 0x1a5400783c50a1e)))) (q (q (q (w 0x1702000c01d0006 0x1a643248867005e 0x242c373801b008e 0x1dec09484bf022e) (w 0x8c08d800b0cae 0x7400086a50042 0x2c06786568007 0x8c001800b8d2a)) (q (w 0xe01080010d4a 0xd2c3b081a30019 0xa7409681a90e06 0x34c03f8649015e) (w 0x8c3d7877b0962 0x4a40a580f90042 0x19cc352853f0162 0x46c00e8003098a))) (q (q (w 0x8c00580210002 0x601080010d4a 0x1232001c0230d05 0x108a005c45506d2) (w 0x114048400f872a 0x101c232838b0d92 0xa32008c12f088a 0x11d400d82e1071e)) (q (w 0x5e06580788027 0x3e1e1831b001d 0xd200ec0010239 0x1c0a010c00107fa) (w 0xedc28982fb018e 0x25c408040258002 0x1a02015c2c302da 0x246401f402d8036))))))) (q (q (q (q (q (q (w 0x1534401894702ce 0xb9c104880d039a 0xb409482c30e7a 0x6c01186a50002) (w 0xa644af40318ce6 0x434143894902da 0xb0c39e82e706aa 0x1a92019c62f0252)) (q (w 0xcc00d80358046 0x4a43b4882d003e 0x64a00fc6730062 0x114c3c8875d0b92) (w 0x73421888030c6a 0x203405a80ab0002 0x34c17387fd0a9a 0xc609482c30e7a))) (q (q (w 0xce000812d0269 0x58a00fc01f0d41 0x117400686ed11ba 0x1d6a01cc0010fe2) (w 0x340ae80ff0eca 0xe429b87091066 0x113c437403d8002 0xf417d80710cae)) (q (w 0x1a9434f816d0586 0x223420288910052 0x1401680d10d16 0x1600f86730002) (w 0x3200fc0d10d15 0x92201ec05b00be 0x412640438002 0x11e0008262808b)))) (q (q (q (w 0x81a024c001049d 0x4054404b8002 0x166000823280a7 0x53202dc001045d) (w 0x4149405f8002 0x18e00082a280c3 0x78a033c0010571 0x417d40698002)) (q (w 0x1de00084f280e3 0x200a03cc0010b75 0x42db407f8002 0x23600083268117) (w 0xde2048c0010679 0x41ea40978002 0x28600085d8813f 0x252052c00107e9))) (q (q (w 0x40ef40958002 0x2a6000832a814f 0x9d205fc0010a19 0x401440c58002) (w 0x31e000812a8053 0x62042c0010109 0x404940198002 0x1d600080748127)) (q (w 0x2da047c001011d 0x401f40b78002 0xfe200802a8003 0x100429c80590071) (w 0x1600286948073 0x238402e86250019 0x63a02ec40100e2 0x401386d7020a))))) (q (q (q (q (w 0x824024804311fe 0xba414e80af009e 0x47c46f80d301b2 0x12fc32b846f11c2) (w 0x17406380390802 0x1a841f2811b0586 0xd2a000c0050806 0x22040e384ef003a)) (q (w 0x128405f88ef013a 0x606380010d3e 0x76201803f0d41 0x7600e80db0d3d) (w 0xf9400e811b0d41 0x600280010806 0x4002c01b0a1d 0x165435040018ce6))) (q (q (w 0x76001867e8037 0x1a32013c1230d25 0x21a01cc6890046 0x31c0a0403f8196) (w 0x64049808f053a 0x31444640438002 0x15740b389908093 0x147c1ba84f7019a)) (q (w 0x23041048649074a 0x138c000805b12d2 0x25dc49f405d8086 0x14427b80731322) (w 0x16a41d280a10a3e 0xd542e185bd0c92 0x1294104820f0426 0x17a016c02d0086)))) (q (q (q (w 0xbac0cd81d112de 0xafc2c08167005a 0x16c252805d0576 0x400c882d0832) (w 0x1a542bc804309c6 0x25434f402d8aaa 0x46c350802d0002 0x32016c6a107ca)) (q (w 0x11bc470829512b2 0x420088a70196 0x140008049005a 0x10ec03582d88003) (w 0xff4012400588ae 0x5e432b4025812e 0xa840644025804a 0x1cf4173880d039a))) (q (q (w 0x94339402d8586 0x17140c982da804b 0x4a404583b50be6 0x214c33e40438002) (w 0x10c40a849b093a 0x73403f894909ee 0x1ff440686ff016a 0x25a401680d305ce)) (q (w 0x9433d86690586 0x9600081290116 0x10c40a849d02ed 0x152c4a389490532) (w 0x1bfc05a81cd00fe 0x34c17387fd101a 0x1a1c1618969005a 0x22c09480250cd6)))))) (q (q (q (q (q (w 0x18a012c6950002 0x22c04980b70152 0x10e34080010196 0x12602980850089) (w 0x10e34580430049 0x10c33c80210d09 0xc43394021804a 0x8434a80010116)) (q (w 0x3402380ba804b 0x16c065807104d6 0x2aa018c0b70126 0xf14045803101ea) (w 0x401280190042 0x841e2850f0d2a 0x96014888c8043 0x246a018c7170041))) (q (q (w 0x207a021c0930136 0x195c03580050f8e 0xd442468043011a 0x4a4106800b10ce) (w 0x115c08b80490d32 0x425f809300b6 0x1a7a002c3e50a1e 0x19cc04980050182)) (q (w 0x8401886a108ae 0xc40898672800b 0x841f2850f000a 0x131c09d8078800b) (w 0x1bfc3de80fd07d2 0x2e24e84570762 0x4a41a882050be9 0x65c02a875c8063)))) (q (q (q (w 0x15243de800b0242 0x10ec3a783510062 0x10642eb8839105e 0x115c350869909ca) (w 0x1c5c01080010252 0x3da002c0050042 0x1c5c339400b80d2 0x140108409014e)) (q (w 0x142848020800b 0x860008698800b 0xc4a002c0050d29 0x2cc1d98945020e) (w 0xc540b740318bae 0x4bc47a804d0612 0x11e00083a10802 0x42016c11f0059))) (q (q (w 0x7e402140118096 0x16c024808d0f5e 0x30c02386568087 0xb6002802d08de) (w 0x100434f846f001d 0x1401684010056 0x140618680801f 0x19418589948057)) (q (w 0x241df87bf1362 0x19cc04980b70112 0x24c01f40098802 0x2403780810ce6) (w 0x4c43244009800a 0x14a403680ad1076 0xc2c18d86570d3e 0x5c41683f711ea))))) (q (q (q (q (w 0x19cc00c846f0196 0xac00480050802 0x3c01080050742 0x1c05184ec8013) (w 0x2427280010ce6 0x1e345800f0042 0xba4027820901d5 0x9b4057801901ae)) (q (w 0x24c05182690576 0x464002400980b6 0x1c3c34f4007800e 0x1afc12e8801098e) (w 0x3e33980b90586 0x1a00bc0110009 0xd62015c093001e 0x1842f280d9026e))) (q (q (w 0x137c00c829d0d72 0x171c0178214805b 0xafc06e85b90b82 0x8400382e705d6) (w 0x127400280bd005a 0x1c26f801910ce 0x10c287402d8042 0x2434f802d0cae)) (q (w 0xac00383e5001e 0x1d2426140098d42 0x4432b882d0542 0x64173809905d2) (w 0x20b435d898a801f 0x3c00886570fbe 0x8400c85d7000a 0xc42c3400f800e)))) (q (q (q (w 0x20b43fc86b90bda 0x175c00780170cae 0x143c00380190832 0x15fa007c00707ca) (w 0x65c31484e9028e 0x14ac114872d09fa 0x9741b7803703ea 0x1af412c88d10f3a)) (q (w 0xc6416187fd1002 0x139400786730172 0x1a8400480070042 0x40058044800f) (w 0x1c1b080048013 0x141728936800b 0x2e002811a800f 0x1a9447c80130d29))) (q (q (w 0xd40058673000a 0x1e92007c6a1000a 0x2a2006c00d00ee 0x16c136806301c2) (w 0x24c024820d0126 0x20a008c00f00b6 0x5e049805b05aa 0xd2006c0a90019)) (q (w 0x182008c0050022 0xec167807500f6 0x34070826d04d2 0x24c02d8049011a) (w 0x24401c400d802e 0x3c351800d0126 0x1400884bf0946 0x34400e40178002))))))))) (q (q (q (q (w 0x3c00886a3001a 0x1400b84bf0946 0x14352400d8002 0x5542278156801f) (w 0x34339869f0172 0x2e350800f0016 0x4435180e90d39 0x34005805b0126)) (q (w 0x9400f400b800a 0x2c014853a801b 0xa444180050d06 0x2e005800d0016) (w 0x203c01e80590011 0x27c1d2812d0066 0x2c109859a8013 0x2c47c808a801b))) (q (q (w 0x1902008c6730002 0x14fc13f87410012 0x19b402086850172 0x1a14311804b0016) (w 0x3c02080110cda 0x3c49686a08013 0x1a004c0090023 0x1e00584e510ce)) (q (w 0xbcc24681d50515 0x1f41a5834d12ba 0x1c34f85010f1a 0x17bc313863102ce) (w 0x29410280b10bce 0x175c05780b31302 0x22c094882d04a6 0x14005802109ca)))) (q (q (q (w 0x4a400780d30002 0x1e00886950012 0x1e0038013001d 0xe9442884f712ad) (w 0x2e40b6800d0c7a 0x138403380570cd2 0xbc433d88650ae2 0x1c00e80030d06)) (q (w 0xe0058001000a 0x4002808b004d 0xf1400140078016 0x139400a811a8013) (w 0x2c00180050d36 0x3600286a30002 0x1e00180d1000d 0x2424380230035))) (q (w 0x22a003c00d000e 0x6000800b07ca 0x1400084030d2d 0x22440034001800e) (w 0x1801f0002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h81 h100 h116 h120 h122 h123 h126 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751182 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u100 Z2254 100),Z3692⟩,⟨Z401,(R (R Z1446 u76 76) u96 96),(R u79 Z2427 79),(R (R Z4122 u62 62) u126 126)⟩,⟨(R u79 Z755 79),(R u100 Z1754 100),(R u120 Z2837 120),(R u79 Z755 79)⟩,⟨Z970,(R u101 Z1998 101),Z3321,Z970⟩⟩,⟨⟨(R u65 Z67 65),Z1235,(R u101 Z2316 101),Z3774⟩,⟨Z495,(R u32 Z1503 32),(R u121 Z2516 121),(R (R Z4165 u62 62) u126 126)⟩,⟨(R u12 Z790 12),Z1808,(R u120 (R Z2911 u116 116) 120),(R u12 Z790 12)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 (R u100 Z2054 100) 120),Z3445,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2362,Z3909⟩,⟨(R u79 Z550 79),(R u32 Z1558 32),Z2600,(R u79 Z550 79)⟩,⟨Z899,(R u37 Z1875 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z899⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3524,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1372,(R Z2406 u15 15),Z4033⟩,⟨(R u79 Z647 79),(R u32 Z1614 32),Z2651,(R u79 Z647 79)⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1106 85),(R Z2168 u122 122),Z3633,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,(R u100 Z2263 100),Z3706⟩,⟨Z405,(R u21 Z1458 21),Z2439,Z4130⟩,⟨(R u79 Z761 79),(R Z1763 u97 97),(R u120 Z2841 120),(R u79 Z761 79)⟩,⟨Z982,(R (R Z2034 u36 36) u56 56),Z3326,Z982⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2329,Z3820⟩,⟨Z505,(R u32 Z1514 32),Z2557,Z505⟩,⟨(R u32 (R u12 Z796 12) 32),(R u100 Z1846 100),(R u57 Z2926 57),(R u32 (R u12 Z796 12) 32)⟩,⟨Z1023,Z2064,Z3491,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u122 122),Z2373,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u79 Z556 79),Z1571,(R (R Z2615 u59 59) u179 179),(R u79 Z556 79)⟩,⟨Z903,(R u101 Z1895 101),(R u57 Z3117 57),Z903⟩,⟨Z1076,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3550,Z1076⟩⟩,⟨⟨Z284,(R Z1389 u123 123),(R u79 Z2412 79),Z4054⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2772,(R Z669 u69 69)⟩,⟨Z941,(R u37 Z1959 37),(R Z3259 u123 123),Z941⟩,⟨(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3644,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1196 32),(R u37 Z2278 37),Z3746⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),Z2477,Z4134⟩,⟨(R u79 Z772 79),(R (R Z1787 u33 33) u36 36),(R u120 Z2887 120),(R u79 Z772 79)⟩,⟨Z989,Z2046,Z3352,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),Z2340,Z3825⟩,⟨(R u12 Z515 12),Z1543,(R (R Z2567 u58 58) u178 178),(R u12 Z515 12)⟩,⟨(R u79 Z812 79),(R u100 Z1857 100),(R u121 Z2939 121),(R u79 Z812 79)⟩,⟨Z1036,(R u57 Z2076 57),Z3501,Z1036⟩⟩,⟨⟨(R u12 Z149 12),(R Z1340 u122 122),Z2383,Z3951⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),Z2636,(R u12 Z570 12)⟩,⟨Z922,(R u37 Z1907 37),(R u121 Z3144 121),Z922⟩,⟨(R u21 Z1081 21),Z2144,Z3598,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1393 u123 123),Z2416,Z4058⟩,⟨Z705,Z1732,(R u120 Z2792 120),Z705⟩,⟨Z954,(R u37 Z1970 37),(R u120 Z3295 120),Z954⟩,⟨(R u21 Z1133 21),(R Z2217 u123 123),Z3661,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1218 120),(R u37 Z2291 37),Z3752⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),Z2486,(R (R Z4146 u62 62) u126 126)⟩,⟨(R u79 Z776 79),(R u100 Z1798 100),(R u120 Z2905 120),(R u79 Z776 79)⟩,⟨Z1001,(R u100 Z2050 100),Z3375,Z1001⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),(R Z2353 u62 62),Z3872⟩,⟨(R u12 Z522 12),(R (R Z1552 u96 96) u126 126),(R (R Z2589 u116 116) u122 122),(R u12 Z522 12)⟩,⟨Z894,(R (R u100 Z1868 100) u116 116),(R u121 Z2943 121),Z894⟩,⟨(R Z1040 u116 116),(R u121 Z2096 121),Z3517,(R Z1040 u116 116)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3960⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R (R Z2644 u116 116) u123 123),(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨Z926,(R u37 Z1911 37),Z3231,Z926⟩,⟨(R Z1102 u150 150),Z2161,Z3608,(R Z1102 u150 150)⟩⟩,⟨⟨(R u79 Z335 79),Z1435,(R u79 Z2421 79),Z4115⟩,⟨Z719,(R u100 Z1750 100),Z2823,Z719⟩,⟨(R Z960 u17 17),(R u101 Z1987 101),(R (R Z3313 u96 96) u126 126),(R Z960 u17 17)⟩,⟨(R Z1154 u151 151),(R Z2222 u123 123),Z3668,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),Z2255,Z3694⟩,⟨Z402,(R u21 Z1449 21),(R u79 Z2428 79),Z4123⟩,⟨(R u79 Z756 79),Z1755,(R u120 Z2838 120),(R u79 Z756 79)⟩,⟨Z971,(R u101 Z2000 101),Z3322,Z971⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R u101 Z2317 101),Z3810⟩,⟨Z502,Z1506,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4166⟩,⟨(R u32 Z793 32),Z1811,(R u57 Z2923 57),(R u32 Z793 32)⟩,⟨Z1016,(R u100 Z2055 100),Z3446,Z1016⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2366,Z3910⟩,⟨(R u79 Z551 79),(R u32 Z1560 32),Z2604,(R u79 Z551 79)⟩,⟨Z900,(R u37 Z1879 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z900⟩,⟨(R u85 Z1062 85),(R Z2112 u97 97),Z3525,(R u85 Z1062 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1375,(R Z2408 u15 15),Z4034⟩,⟨(R u79 Z648 79),(R u32 Z1620 32),Z2656,(R u79 Z648 79)⟩,⟨(R Z933 u81 81),(R u101 Z1937 101),Z3245,(R Z933 u81 81)⟩,⟨(R u85 Z1107 85),(R Z2169 u122 122),Z3635,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R u100 Z2266 100),Z3742⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4131 u62 62) u126 126)⟩,⟨(R u79 Z764 79),Z1765,Z2849,(R u79 Z764 79)⟩,⟨(R Z983 u81 81),(R u100 Z2042 100),Z3327,(R Z983 u81 81)⟩⟩,⟨⟨Z88,(R u57 Z1251 57),Z2330,Z3821⟩,⟨(R Z506 u76 76),Z1517,(R (R Z2562 u58 58) u178 178),(R Z506 u76 76)⟩,⟨(R u32 Z797 32),(R u100 Z1848 100),(R u57 Z2927 57),(R u32 Z797 32)⟩,⟨Z1026,(R u57 Z2067 57),Z3495,Z1026⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u122 122),(R Z2379 u126 126),Z3943⟩,⟨(R u79 Z557 79),(R Z1579 u15 15),(R (R Z2616 u59 59) u179 179),(R u79 Z557 79)⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3118 57),(R Z906 u17 17)⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3553,(R u21 Z1077 21)⟩⟩,⟨⟨Z287,(R Z1390 u123 123),Z2413,Z4055⟩,⟨Z681,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2774 u53 53) u56 56) u62 62),Z681⟩,⟨Z943,(R u37 Z1960 37),(R Z3260 u123 123),Z943⟩,⟨Z1128,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3645,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1199 32),(R u37 Z2281 37),Z3747⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),Z2482,Z4138⟩,⟨(R u79 Z773 79),(R (R Z1788 u33 33) u36 36),(R u120 Z2893 120),(R u79 Z773 79)⟩,⟨Z990,(R u120 Z2047 120),Z3357,Z990⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),Z2342,Z3854⟩,⟨(R u12 Z516 12),(R (R Z1548 u96 96) u126 126),Z2574,(R u12 Z516 12)⟩,⟨Z818,(R (R u100 Z1865 100) u116 116),(R u121 Z2940 121),Z818⟩,⟨(R Z1037 u116 116),(R u57 Z2080 57),Z3503,(R Z1037 u116 116)⟩⟩,⟨⟨(R u12 Z152 12),Z1341,Z2385,Z3952⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),(R u79 Z1596 79),Z2639,(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨Z923,(R u37 Z1908 37),(R u121 Z3150 121),Z923⟩,⟨(R u21 Z1082 21),Z2147,Z3601,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1422,(R u79 Z2417 79),(R (R Z4063 u62 62) u126 126)⟩,⟨Z707,(R (R Z1734 u33 33) u36 36),(R u120 Z2795 120),Z707⟩,⟨Z956,(R u37 Z1972 37),Z3296,Z956⟩,⟨(R u21 Z1140 21),(R Z2219 u123 123),Z3663,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1221 120),(R u101 Z2304 101),Z3753⟩,⟨Z455,Z1496,Z2488,Z4147⟩,⟨Z777,(R u100 Z1799 100),(R u120 (R Z2906 u116 116) 120),Z777⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2051 120),Z3380,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z116 65),Z1288,(R Z2354 u62 62),Z3896⟩,⟨Z528,Z1553,(R (R Z2591 u116 116) u122 122),Z528⟩,⟨Z896,(R (R u100 Z1869 100) u116 116),(R u121 Z2944 121),Z896⟩,⟨(R Z1041 u116 116),(R u121 Z2100 121),Z3519,(R Z1041 u116 116)⟩⟩,⟨⟨(R u100 Z174 100),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z4024⟩,⟨(R (R Z642 u5 5) u15 15),(R Z1601 u96 96),(R (R Z2645 u116 116) u123 123),(R (R Z642 u5 5) u15 15)⟩,⟨Z927,(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z927⟩,⟨(R u85 Z1103 85),(R Z2164 u122 122),Z3610,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1441 u76 76) u96 96),(R u79 Z2424 79),Z4116⟩,⟨Z720,(R u100 Z1751 100),Z2824,Z720⟩,⟨(R Z962 u17 17),(R u101 Z1995 101),Z3317,(R Z962 u17 17)⟩,⟨(R u85 Z1156 85),Z2250,Z3670,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R u100 Z2257 100),Z3696⟩,⟨Z403,(R u21 Z1452 21),Z2429,Z4124⟩,⟨(R u79 Z758 79),Z1757,(R u120 Z2839 120),(R u79 Z758 79)⟩,⟨Z972,Z2009,Z3323,Z972⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R u101 Z2320 101),Z3811⟩,⟨Z503,(R u32 Z1511 32),Z2541,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u32 (R u12 Z794 12) 32),(R Z1817 u97 97),(R u57 Z2924 57),(R u32 (R u12 Z794 12) 32)⟩,⟨Z1017,(R u120 (R u100 Z2056 100) 120),Z3449,Z1017⟩⟩,⟨⟨(R u65 Z127 65),Z1325,Z2368,Z3911⟩,⟨Z554,(R u32 Z1562 32),Z2606,Z554⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3102 u116 116) u122 122) u123 123),Z901⟩,⟨(R u85 Z1066 85),Z2117,Z3545,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1381,Z2409,(R (R Z4048 u62 62) u126 126)⟩,⟨Z651,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2662,Z651⟩,⟨(R Z934 u81 81),Z1957,Z3246,(R Z934 u81 81)⟩,⟨(R u85 Z1108 85),Z2170,Z3639,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1190 32),(R Z2272 u76 76),Z3743⟩,⟨(R u1 Z421 1),(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4132⟩,⟨(R u79 Z770 79),Z1782,Z2851,(R u79 Z770 79)⟩,⟨(R Z985 u81 81),(R u120 (R u100 Z2043 100) 120),Z3328,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1256 u17 17),Z2333,Z3823⟩,⟨(R Z509 u76 76),(R Z1525 u62 62),(R (R Z2563 u58 58) u178 178),(R Z509 u76 76)⟩,⟨(R u79 Z805 79),(R u100 Z1853 100),(R u57 Z2928 57),(R u79 Z805 79)⟩,⟨Z1027,(R u57 Z2070 57),Z3498,Z1027⟩⟩,⟨⟨Z139,(R Z1338 u122 122),(R Z2380 u126 126),Z3945⟩,⟨Z558,(R u79 Z1591 79),(R (R Z2618 u59 59) u179 179),Z558⟩,⟨(R Z908 u17 17),Z1905,(R (R Z3129 u53 53) u62 62),(R Z908 u17 17)⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3557,(R u21 Z1078 21)⟩⟩,⟨⟨Z288,(R Z1391 u123 123),Z2414,Z4056⟩,⟨(R (R Z692 u10 10) u142 142),Z1712,(R (R (R Z2777 u53 53) u56 56) u62 62),(R (R Z692 u10 10) u142 142)⟩,⟨Z945,(R u37 Z1961 37),(R Z3262 u123 123),Z945⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3649,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1205 u56 56),(R u37 Z2284 37),Z3749⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),Z2483,(R (R Z4139 u62 62) u126 126)⟩,⟨(R u79 Z774 79),(R u100 Z1796 100),(R u120 Z2899 120),(R u79 Z774 79)⟩,⟨Z992,(R u100 Z2048 100),Z3359,Z992⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1274 121),Z2344,Z3866⟩,⟨(R u12 Z520 12),(R (R Z1549 u96 96) u126 126),Z2586,(R u12 Z520 12)⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1866 100),(R u121 Z2941 121),(R (R Z829 u76 76) u96 96)⟩,⟨(R Z1038 u116 116),(R Z2086 u33 33),Z3505,(R Z1038 u116 116)⟩⟩,⟨⟨(R u12 Z155 12),Z1358,Z2387,Z3958⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),Z1597,(R (R Z2641 u116 116) u123 123),(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140)⟩,⟨Z924,(R u37 Z1909 37),Z3211,Z924⟩,⟨(R u21 Z1083 21),Z2148,Z3602,(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1424,(R u79 Z2418 79),Z4064⟩,⟨Z713,(R (R Z1735 u33 33) u36 36),(R (R Z2804 u117 117) u126 126),Z713⟩,⟨(R Z957 u17 17),(R u37 Z1973 37),(R u120 Z3298 120),(R Z957 u17 17)⟩,⟨(R u21 Z1142 21),(R Z2220 u123 123),Z3665,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1224 120),(R u101 Z2310 101),Z3755⟩,⟨Z491,Z1500,(R u57 Z2490 57),Z4151⟩,⟨(R u12 Z788 12),(R u100 Z1800 100),(R u120 (R Z2908 u116 116) 120),(R u12 Z788 12)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2052,Z3427,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,Z3907⟩,⟨Z532,(R u32 Z1554 32),(R (R Z2593 u116 116) u122 122),Z532⟩,⟨Z897,(R (R u100 Z1870 100) u116 116),(R (R (R u121 Z2945 121) u122 122) u123 123),Z897⟩,⟨(R u21 Z1044 21),(R u121 Z2102 121),Z3521,(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 Z177 100),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z4025⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1608 32),(R Z2646 u123 123),(R (R Z644 u5 5) u15 15)⟩,⟨Z929,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z929⟩,⟨(R u85 Z1104 85),(R Z2166 u122 122),Z3613,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1443 u76 76) u96 96),Z2425,Z4117⟩,⟨Z721,(R u100 Z1752 100),(R (R Z2829 u53 53) u56 56),Z721⟩,⟨Z967,(R u101 Z1996 101),Z3318,Z967⟩,⟨(R u85 Z1157 85),(R u100 Z2251 100),Z3690,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R u100 Z2260 100),Z3697⟩,⟨Z404,(R u21 Z1456 21),Z2435,Z4125⟩,⟨(R u79 Z759 79),Z1758,(R u120 Z2840 120),(R u79 Z759 79)⟩,⟨Z980,Z2011,Z3325,Z980⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2325,Z3817⟩,⟨Z504,(R u32 Z1512 32),Z2551,Z504⟩,⟨(R u12 Z795 12),(R u100 Z1845 100),(R u57 Z2925 57),(R u12 Z795 12)⟩,⟨Z1018,(R u120 Z2057 120),Z3488,Z1018⟩⟩,⟨⟨(R u65 Z128 65),Z1328,Z2370,Z3915⟩,⟨(R u79 Z555 79),Z1566,Z2613,(R u79 Z555 79)⟩,⟨Z902,(R u101 Z1889 101),Z3105,Z902⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2122,Z3546,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z270 u5 5),Z1384,Z2411,Z4049⟩,⟨(R u79 Z660 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2753,(R u79 Z660 79)⟩,⟨Z936,Z1958,(R Z3258 u123 123),Z936⟩,⟨(R u85 Z1109 85),Z2188,Z3641,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1193 32),Z2276,Z3745⟩,⟨(R (R Z429 u10 10) u137 137),(R u85 Z1481 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4133⟩,⟨(R u79 Z771 79),Z1785,(R Z2858 u117 117),(R u79 Z771 79)⟩,⟨(R Z988 u81 81),(R u120 Z2045 120),Z3351,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),Z2336,Z3824⟩,⟨Z512,Z1532,(R (R Z2565 u58 58) u178 178),Z512⟩,⟨(R u79 Z807 79),(R u100 Z1855 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 Z807 79)⟩,⟨Z1029,(R u57 Z2074 57),Z3500,Z1029⟩⟩,⟨⟨Z141,(R Z1339 u122 122),Z2382,Z3950⟩,⟨(R Z562 u76 76),Z1592,(R (R Z2619 u59 59) u179 179),(R Z562 u76 76)⟩,⟨Z920,(R u37 Z1906 37),(R u121 Z3143 121),Z920⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3560,(R u21 Z1080 21)⟩⟩,⟨⟨Z291,(R Z1392 u123 123),(R u79 Z2415 79),Z4057⟩,⟨(R (R Z693 u10 10) u142 142),Z1729,(R u120 Z2791 120),(R (R Z693 u10 10) u142 142)⟩,⟨Z946,(R u37 Z1969 37),(R Z3263 u123 123),Z946⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3651,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1215 120),(R u37 Z2287 37),Z3750⟩,⟨(R u65 Z447 65),(R u85 Z1490 85),Z2485,Z4140⟩,⟨(R u79 Z775 79),(R u100 Z1797 100),(R u120 Z2900 120),(R u79 Z775 79)⟩,⟨Z995,(R u120 (R u100 Z2049 100) 120),Z3372,Z995⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),Z2347,Z3868⟩,⟨(R u12 Z521 12),(R (R Z1550 u96 96) u126 126),(R (R Z2588 u116 116) u122 122),(R u12 Z521 12)⟩,⟨Z883,(R (R u100 Z1867 100) u116 116),(R u121 Z2942 121),Z883⟩,⟨(R Z1039 u116 116),(R u121 Z2093 121),Z3506,(R Z1039 u116 116)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,(R (R Z3959 u62 62) u126 126)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1598 79),(R (R Z2642 u116 116) u123 123),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z925,(R u37 Z1910 37),Z3227,Z925⟩,⟨(R u21 Z1085 21),Z2156,Z3603,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1429,Z2420,Z4114⟩,⟨Z718,(R u100 Z1749 100),Z2806,Z718⟩,⟨(R Z959 u17 17),(R u101 Z1986 101),(R u120 Z3307 120),(R Z959 u17 17)⟩,⟨(R u21 Z1144 21),(R Z2221 u123 123),Z3666,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u120 Z1227 120),(R u101 Z2311 101),Z3756⟩,⟨Z492,(R u32 Z1501 32),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4152 u62 62) u126 126)⟩,⟨(R u32 (R u12 Z789 12) 32),(R u100 Z1801 100),(R u120 (R Z2910 u116 116) 120),(R u32 (R u12 Z789 12) 32)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u120 Z2053 120),Z3428,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2359,Z3908⟩,⟨(R Z538 u15 15),(R u32 Z1557 32),Z2594,(R Z538 u15 15)⟩,⟨Z898,(R u37 Z1873 37),Z3052,Z898⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u121 Z2106 121),Z3522,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z180 100),Z1369,(R Z2404 u15 15),(R (R Z4032 u62 62) u126 126)⟩,⟨(R u79 Z645 79),(R u32 Z1609 32),Z2649,(R u79 Z645 79)⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1105 85),(R Z2167 u122 122),Z3632,(R u85 Z1105 85)⟩⟩,⟨⟨Z400,(R (R Z1445 u76 76) u96 96),(R u79 Z2426 79),Z4121⟩,⟨Z723,(R u100 Z1753 100),(R (R Z2830 u53 53) u56 56),Z723⟩,⟨Z969,(R u101 Z1997 101),Z3319,Z969⟩,⟨(R u85 Z1166 85),Z2252,Z3691,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
