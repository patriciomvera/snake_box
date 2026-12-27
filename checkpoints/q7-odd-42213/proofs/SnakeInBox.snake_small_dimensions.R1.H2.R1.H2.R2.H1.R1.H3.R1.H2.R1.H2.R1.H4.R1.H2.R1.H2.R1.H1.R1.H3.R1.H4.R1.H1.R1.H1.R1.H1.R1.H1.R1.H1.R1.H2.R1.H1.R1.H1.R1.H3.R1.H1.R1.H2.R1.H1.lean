import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (lf 828755251310133384) (lf 119310502125705) (lf 129757741613220)) (node (node (lf 86321394720901) (lf 92369446043676) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783081) (lf 123709085573321) (lf 15906513073)) (node (node (lf 5838659591) (lf 116561118134336) (lf 5838659591) (lf 5838659591)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 14093884496544365527102)) (node (node (lf 1351717) (lf 15772450916) (lf 1351717) (lf 1351717)) (lf 1441187619047702576) (lf 1826911) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 1794253) (lf 130857387704486)) (node (node (lf 113811198713999) (lf 12886237248) (lf 113811198713999) (lf 113811198713999)) (lf 7084346957107568115856) (lf 5839167571) (lf 2056371)) (node (node (lf 12550627475) (lf 15033172035) (lf 12550627475) (lf 12550627475)) (lf 35738221912093) (lf 14967087323) (lf 3449251)) (node (node (lf 99517413499013) (lf 17047683198) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 15101321431) (lf 3277119))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 15906349229) (lf 7315496973) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 98967321215016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 169328347856932) (lf 186922681647172) (lf 8255135803)) (node (node (lf 10805797007) (lf 15436677222) (lf 10805797007) (lf 10805797007)) (lf 106115557138589) (lf 68725987057749) (lf 3473689)) (node (lf 88859811084653856798556166) (lf 117111478853765) (lf 193520556818524) (lf 3293511))) (node (node (node (lf 1140924421) (lf 3539327) (lf 1140924421) (lf 1140924421)) (lf 12819226791) (lf 7449731143) (lf 69826438291503)) (node (node (lf 117110136283283) (lf 12080144436) (lf 117110136283283) (lf 117110136283283)) (lf 170427658059798) (lf 1540278906820018198) (lf 1711436585126035516)) (node (node (lf 12953329809) (lf 125358687682646) (lf 12953329809) (lf 12953329809)) (lf 8523341883) (lf 123709890928845) (lf 3375401)) (node (lf 57727649128457) (lf 118211393167559) (lf 1876069) (lf 3539285)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (lf 483375) (lf 972891882211819716) (lf 61029942616103)) (node (node (lf 95118293049477) (lf 13423050780) (lf 95118293049477) (lf 95118293049477)) (lf 12953460911) (lf 14027448465) (lf 130857723101360)) (node (node (lf 18790662152) (lf 126456722931776) (lf 18790662152) (lf 18790662152)) (lf 16845856923) (lf 136904298930377) (lf 140203706269886)) (node (node (lf 55528894308389) (lf 15435915366) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389105) (lf 69825498701911) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 1925327) (lf 197919140266084)) (node (node (lf 927837190414786694) (lf 14228414548) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 5839151123) (lf 137454121795762)) (node (node (lf 1279072873654468620) (lf 15436636262) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 68723570810925) (lf 16846151899) (lf 3383707)) (node (lf 8412526040113757855906) (lf 1630403) (lf 140202699612375) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 14832738501) (lf 16980484325)) (node (node (lf 7674638256168252833928) (lf 13423149096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447573) (lf 121510599237781) (lf 17114816731)) (node (node (lf 12819112087) (lf 16913072252) (lf 12819112087) (lf 12819112087)) (lf 139101174472861) (lf 68725718556749) (lf 3277083)) (node (lf 783718705347707014) (lf 125908377182341) (lf 123709890961569) (lf 3244363))) (node (node (node (lf 110510650499207) (lf 98965710602256) (lf 110510650499207) (lf 110510650499207)) (lf 16040583343) (lf 16040730831) (lf 17114718439)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 136902151184565) (lf 119311441649815) (lf 139105000063196)) (node (node (lf 123705863938193) (lf 16644751446) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117051) (lf 123709890863261) (lf 3522857)) (node (lf 10920940892388331929608) (lf 118210990497927) (lf 57731139018789) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 972891882211819656) (lf 13208364209916567371846)) (node (node (lf 918828892453732493) (lf 125354795368476) (lf 918828892453732493) (lf 918828892453732493)) (lf 11879686313) (lf 15101206733) (lf 1007699)) (node (node (lf 2293768) (lf 138551351017536) (lf 2293768) (lf 2293768)) (lf 35738222026781) (lf 1117015867454570696) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115288670369) (lf 12913153249393756520526) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 5436448837) (lf 909419)) (node (node (lf 44533509398537) (lf 15302156388) (lf 44533509398537) (lf 44533509398537)) (lf 12148170899) (lf 14295916691) (lf 16711876792)) (node (node (lf 88521223397525) (lf 16912449603) (lf 88521223397525) (lf 88521223397525)) (lf 95509714816837451367415836) (lf 1810525) (lf 3293453)) (node (lf 3154452519) (lf 55531042086981) (lf 14967038159) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (lf 3154436111) (lf 14832738445) (lf 16980484269)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 990910679573217428) (lf 2072701)) (node (node (lf 999887088542466190) (lf 125358553464916) (lf 999887088542466190) (lf 999887088542466190)) (lf 139100905906333) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 26940786663461) (lf 8412670170696942895236) (lf 1013431976714698912) (lf 3178833))) (node (node (node (lf 110512261111941) (lf 117657408552976) (lf 110512261111941) (lf 110512261111941)) (lf 35737416622121) (lf 16040845519) (lf 17114718383)) (node (node (lf 954862087519248516) (lf 12080472116) (lf 954862087519248516) (lf 954862087519248516)) (lf 136352328261812) (lf 972895731106496662) (lf 139104060407996)) (node (node (lf 303139) (lf 126458870415456) (lf 303139) (lf 303139)) (lf 17114325179) (lf 139103053717661) (lf 3260715)) (node (lf 101716705222823) (lf 127008023044231) (lf 13134550210374361710628) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 3424615) (lf 1089541) (lf 1089541)) (lf 1532079) (lf 745551) (lf 13208364209366475784230)) (node (node (lf 9731956871) (lf 138548935098396) (lf 9731956871) (lf 9731956871)) (lf 106114751733905) (lf 14027399313) (lf 679987)) (node (node (lf 10537361555) (lf 14227767363) (lf 10537361555) (lf 10537361555)) (lf 68723570860061) (lf 6376087635) (lf 3293443)) (node (node (lf 125905692598437) (lf 16913358972) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305052832) (lf 140202833862875) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 6241755205) (lf 1958123)) (node (node (lf 88520417992845) (lf 2031651) (lf 88520417992845) (lf 88520417992845)) (lf 33538661834789) (lf 1744981) (lf 8389615707)) (node (node (lf 8117414157133615939724) (lf 14228717652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 68725718605909) (lf 3457297)) (node (lf 56627600613383) (lf 117111747322053) (lf 1843297) (lf 3293509))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 91277957943850287122137102) (lf 5436465223) (lf 139104127393965)) (node (node (lf 12013756563) (lf 16644374568) (lf 12013756563) (lf 12013756563)) (lf 4228276263) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 999903581216882830) (lf 16644735060) (lf 999903581216882830) (lf 999903581216882830)) (lf 69823350956091) (lf 123709890977949) (lf 3178789)) (node (lf 57727649128487) (lf 56630151012359) (lf 6913040483) (lf 3391829))) (node (node (node (lf 24740152582149) (lf 16644177936) (lf 24740152582149) (lf 24740152582149)) (lf 35737416605713) (lf 1712209) (lf 140203773255855)) (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 4094124083) (lf 119311441764553) (lf 1720444884832075870)) (node (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (lf 35738356260913) (lf 9298167940976811344028) (lf 3457327)) (node (lf 101716168319113) (lf 114912455614661) (lf 129757741859012) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 828759099802173576) (lf 119311039013061) (lf 1892455)) (node (node (lf 95118293082253) (lf 98966515908636) (lf 95118293082253) (lf 95118293082253)) (lf 97318524493969) (lf 14027448521) (lf 15973843152)) (node (node (lf 14429642899) (lf 117660629778496) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 123709622493385) (lf 140204511707358)) (node (node (lf 29140078370853) (lf 16644866148) (lf 29140078370853) (lf 29140078370853)) (lf 175926223028272) (lf 53332690034775) (lf 3424565))) (node (node (node (lf 9592613182895642705925) (lf 3228009) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 3288703013) (lf 1925325) (lf 127008761233574)) (node (node (lf 11745222791) (lf 1597603) (lf 11745222791) (lf 11745222791)) (lf 1466419) (lf 6107603027) (lf 1859795)) (node (node (lf 14698111123) (lf 15033983072) (lf 14698111123) (lf 14698111123)) (lf 68723839311917) (lf 14832853203) (lf 3457285)) (node (node (lf 125906229502117) (lf 139654889193596) (lf 125906229502117) (lf 125906229502117)) (lf 680003) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14027432133) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 105564391079976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 169328817643556) (lf 1531274456545771588) (lf 17114833147)) (node (node (lf 12819112091) (lf 1638507) (lf 12819112091) (lf 12819112091)) (lf 139101174472885) (lf 53332555767837) (lf 3490073)) (node (lf 96218610196615) (lf 125907571875973) (lf 193520556818512) (lf 3342663))) (node (node (node (lf 2751537157) (lf 85771570872336) (lf 2751537157) (lf 2751537157)) (lf 11745419407) (lf 7449862223) (lf 69826438094895)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 170428463366166) (lf 1540282755446259734) (lf 139105067180253)) (node (node (lf 15100813457) (lf 126458199326806) (lf 15100813457) (lf 15100813457)) (lf 8523341871) (lf 139103322218709) (lf 3408169)) (node (lf 10920688686960707141640) (lf 127007486189767) (lf 55531981545509) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (lf 876591) (lf 7969930299079227113608) (lf 57731273252903)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 11879702673) (lf 123709085556937) (lf 15973613744)) (node (node (lf 2293782) (lf 12885778496) (lf 2293782) (lf 2293782)) (lf 9224227824150620029082) (lf 1008925627905638600) (lf 1148555359906676926)) (node (node (lf 55528088969221) (lf 15772467302) (lf 55528088969221) (lf 55528088969221)) (lf 106115691389089) (lf 69825498701903) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3309933) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 1794243) (lf 197919140266024)) (node (node (lf 1187857) (lf 14362001443) (lf 1187857) (lf 1187857)) (lf 483379) (lf 6107586579) (lf 2040024)) (node (node (lf 1279072875734867994) (lf 1925187) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 68723570810909) (lf 14967070875) (lf 3178761)) (node (lf 8412490009117514285188) (lf 1728707) (lf 14967070935) (lf 3473729))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 15906480325) (lf 15906676941)) (node (node (lf 1812127763) (lf 116559507521576) (lf 1812127763) (lf 1812127763)) (lf 101716973625493) (lf 119311307415701) (lf 17114816699)) (node (node (lf 12819112079) (lf 17047289982) (lf 12819112079) (lf 12819112079)) (lf 103915996946589) (lf 51132995575837) (lf 3293467)) (node (lf 1035920284480454790) (lf 8412670172896167502018) (lf 1013431976714764496) (lf 3260747))) (node (node (node (lf 110512261111943) (lf 105562780467216) (lf 110512261111943) (lf 110512261111943)) (lf 16040452239) (lf 14027448463) (lf 16040911055)) (node (node (lf 810733704834072708) (lf 123157382692916) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614280873) (lf 118211661586583) (lf 139105000063164)) (node (node (lf 123708011454621) (lf 138552827412566) (lf 123708011454621) (lf 123708011454621)) (lf 12953575599) (lf 139103322218653) (lf 3162411)) (node (lf 10920940892388331913224) (lf 127007083520135) (lf 59930162274341) (lf 3490135)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 972891882211803272) (lf 13208364209916567371814)) (node (node (lf 918828892453707908) (lf 126454307012636) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 14027432081) (lf 1007667)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 68723839311931) (lf 1117015867454554312) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 2031723) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7121298999747529801888) (lf 12913288357932669026382) (lf 3522871))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 6241787981) (lf 876643)) (node (node (lf 10035244958226898321416) (lf 15436374118) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12550824083) (lf 14698602707) (lf 16711876792)) (node (node (lf 6936696433977169445004) (lf 16913031292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187765) (lf 53332555817045) (lf 3326221)) (node (lf 56628003282983) (lf 55531042021381) (lf 17114587351) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 15906480269) (lf 15906480301)) (node (node (lf 12013707411) (lf 126455112319016) (lf 12013707411) (lf 12013707411)) (lf 828761849185206420) (lf 972894631594852500) (lf 68727732019261)) (node (node (lf 999903581619568790) (lf 126458065109076) (lf 999903581619568790) (lf 999903581619568790)) (lf 9298023808194401632412) (lf 105181121517887267174711324) (lf 3440925)) (node (lf 22542605918217) (lf 8412670172895966150788) (lf 1013431976446263456) (lf 3211601))) (node (node (node (lf 110512261177481) (lf 123154966773776) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622097) (lf 14966972559) (lf 16040714415)) (node (node (lf 1237015) (lf 15772057652) (lf 1237015) (lf 1237015)) (lf 136351858458792) (lf 999917878962077846) (lf 2089087)) (node (node (lf 319523) (lf 15033262176) (lf 319523) (lf 319523)) (lf 17114325167) (lf 139103053652125) (lf 3309867)) (node (lf 101716168335497) (lf 7896134315035445444742) (lf 13134568224772871192612) (lf 3277151)))) (node (node (node (node (lf 872488965) (lf 3457383) (lf 872488965) (lf 872488965)) (lf 1925295) (lf 12175328519692063703106) (lf 127008828350631)) (node (node (lf 113809185431687) (lf 139648446742556) (lf 113809185431687) (lf 113809185431687)) (lf 12953460905) (lf 15101206673) (lf 1666398938913718322)) (node (node (lf 12550643867) (lf 14228676692) (lf 12550643867) (lf 12550643867)) (lf 35738221977645) (lf 8255168603) (lf 3326211)) (node (node (lf 99517145063557) (lf 17046683755) (lf 99517145063557) (lf 99517145063557)) (lf 869299194036617376) (lf 15101321435) (lf 3178813))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 7315497029) (lf 1925347)) (node (node (lf 114908697059469) (lf 2031779) (lf 114908697059469) (lf 114908697059469)) (lf 1387141674136125476) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 8117414155484147122316) (lf 14362935382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021045) (lf 51133398294557) (lf 3375385)) (node (lf 3154436103) (lf 125907840344261) (lf 53332690051153) (lf 3211591))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 11879702695) (lf 6376005711) (lf 9298226494919463764140)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228177943) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 10805813393) (lf 138552693194836) (lf 10805813393) (lf 10805813393)) (lf 4362592303) (lf 139103053766869) (lf 3227941)) (node (lf 57727112241161) (lf 56630687883271) (lf 106993846205060452603936802) (lf 3424597))) (node (node (node (lf 24740957921293) (lf 138548129792016) (lf 24740957921293) (lf 24740957921293)) (lf 35737416572945) (lf 53331750412305) (lf 9372022478413690945710)) (node (node (lf 5838659591) (lf 12885450816) (lf 5838659591) (lf 5838659591)) (lf 4094124059) (lf 136903762043093) (lf 1720444884832075838)) (node (node (lf 1368227) (lf 139653010145376) (lf 1368227) (lf 1368227)) (lf 1441187619047702576) (lf 9298167940976811278492) (lf 3178801)) (node (lf 6789194545579406164104) (lf 119310502125765) (lf 129757741858980) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 828759099802157192) (lf 119310502109321) (lf 57731273482279)) (node (node (lf 112710479126669) (lf 105563585773596) (lf 112710479126669) (lf 112710479126669)) (lf 11879702697) (lf 114912858284177) (lf 15973843120)) (node (node (lf 14429642887) (lf 123158187999296) (lf 14429642887) (lf 14429642887)) (lf 12819325107) (lf 136904298930389) (lf 140204511707326)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 175926223011888) (lf 69825498701915) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 1695939) (lf 130857387475110)) (node (node (lf 13892706439) (lf 1638435) (lf 13892706439) (lf 13892706439)) (lf 434227) (lf 5704933395) (lf 1859763)) (node (node (lf 14698373275) (lf 15301640259) (lf 14698373275) (lf 14698373275)) (lf 68723839311901) (lf 16846135515) (lf 3514795)) (node (lf 125906229436549) (lf 811075) (lf 15101321423) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488437388) (lf 14832771277) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850316) (lf 11274838056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973740197) (lf 186923151433796) (lf 16980599003)) (node (node (lf 14966595739) (lf 1925320) (lf 14966595739) (lf 14966595739)) (lf 106115557073053) (lf 68725987057741) (lf 3522841)) (node (lf 127005338443943) (lf 125908377247941) (lf 193520556802128) (lf 3162443))) (node (node (node (lf 2751602697) (lf 10939924496) (lf 2751602697) (lf 2751602697)) (lf 16040452263) (lf 14027448519) (lf 13503516619794991923246)) (node (node (lf 117108525670533) (lf 13423247412) (lf 117108525670533) (lf 117108525670533)) (lf 1396149972701069334) (lf 119311441748167) (lf 139105067049149)) (node (node (lf 15101075617) (lf 14362173526) (lf 15101075617) (lf 15101075617)) (lf 11732696719620923932718) (lf 123709890928797) (lf 3424553)) (node (lf 10920940892388331929636) (lf 113812943986823) (lf 59930430971973) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 56631493189671)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 14027432137) (lf 15839396016)) (node (node (lf 18790662152) (lf 15772155968) (lf 18790662152) (lf 18790662152)) (lf 1548349) (lf 1117015867454570708) (lf 3162371)) (node (node (lf 55528894341157) (lf 16644882534) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171377) (lf 69825364451415) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3342701) (lf 10000375941) (lf 10000375941)) (lf 3020201997) (lf 1053962173398220994) (lf 1925227)) (node (node (lf 26939175837705) (lf 14362632278) (lf 26939175837705) (lf 26939175837705)) (lf 417811) (lf 14430150867) (lf 2039992)) (node (node (lf 10478164998020038606860) (lf 2031683) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570745373) (lf 16846119067) (lf 3178765)) (node (lf 8412526037914533249156) (lf 1859779) (lf 17114587355) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 13758931085) (lf 15906676909)) (node (node (lf 5570224147) (lf 117659019165736) (lf 5570224147) (lf 5570224147)) (lf 103915996881045) (lf 121510330671253) (lf 16846119099)) (node (node (lf 12819062935) (lf 117661971955796) (lf 12819062935) (lf 12819062935)) (lf 139100905971885) (lf 68725718556701) (lf 3326235)) (node (lf 1035923583015338118) (lf 7822338331541218279556) (lf 8302034753247350751392) (lf 3293515))) (node (node (node (lf 92918464454789) (lf 13422952464) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 14966972615) (lf 16040911023)) (node (node (lf 954848892909928580) (lf 125356405981236) (lf 954848892909928580) (lf 954848892909928580)) (lf 136902151184553) (lf 999917878962176198) (lf 139104999932092)) (node (node (lf 123708011454609) (lf 139652339056726) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117039) (lf 139103053717709) (lf 3195179)) (node (lf 101716168335525) (lf 127008023109831) (lf 13134568226422340206660) (lf 3539287)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 647245) (lf 13208337187768711561254)) (node (node (lf 1216014781417381894) (lf 10469859356) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 12953460909) (lf 15101206729) (lf 811091)) (node (node (lf 1270064574820999186) (lf 1638467) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 33539064504349) (lf 1794139) (lf 3252619)) (node (node (lf 99517413531813) (lf 2031851) (lf 99517413531813) (lf 99517413531813)) (lf 869299194305118384) (lf 12913288357382577635406) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 7315529805) (lf 1007723)) (node (node (lf 10035389090457605750796) (lf 1335403) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 837768498751226002) (lf 14430134419) (lf 2056315)) (node (node (lf 8117288054694580748428) (lf 17046683715) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115557187741) (lf 68725987057755) (lf 3211535)) (node (lf 2751782919) (lf 11953868503918561476612) (lf 17114587343) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 4228243471) (lf 8707854109071898083468) (lf 139104127590605)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 846776247694688404) (lf 990909030104334484) (lf 68727731888189)) (node (node (lf 999903581619568782) (lf 14227955796) (lf 999903581619568782) (lf 999903581619568782)) (lf 1564735) (lf 123709890978005) (lf 3490077)) (node (lf 57727112241189) (lf 1630279) (lf 1013430876934635680) (lf 3342673))) (node (node (node (lf 756683911430455428) (lf 126453501706256) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605737) (lf 16040714383) (lf 140203773452495)) (node (node (lf 188435) (lf 16644472884) (lf 188435) (lf 188435)) (lf 136352328261800) (lf 999917328870719638) (lf 69827243532351)) (node (node (lf 417827) (lf 15772418144) (lf 417827) (lf 417827)) (lf 1144019871287689390) (lf 9298167940976811344076) (lf 3326251)) (node (lf 101716705222821) (lf 8486430125394151096454) (lf 13134568226422339960868) (lf 3293535)))) (node (node (node (node (lf 2483101701) (lf 3506535) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 1695949) (lf 131407143297191)) (node (node (lf 11745239183) (lf 11275624488) (lf 11745239183) (lf 11745239183)) (lf 11879653521) (lf 8265082710607389065360) (lf 2056419)) (node (node (lf 14698127515) (lf 14362001475) (lf 14698127515) (lf 14698127515)) (lf 35738221977629) (lf 6376087579) (lf 3350935)) (node (node (lf 125906229469349) (lf 17047576702) (lf 125906229469349) (lf 125906229469349)) (lf 869298094524989600) (lf 123710025162959) (lf 3277117))) (node (node (node (lf 1543577607) (lf 3506547) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 5167947789) (lf 2056427)) (node (node (lf 97317584773257) (lf 16912769148) (lf 97317584773257) (lf 97317584773257)) (lf 1387141674136125476) (lf 1531274456545771588) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 15034024032) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100906021021) (lf 68725718605853) (lf 3408153)) (node (lf 6912598055) (lf 112713432342661) (lf 1585320401457348688) (lf 3227975))) (node (node (node (lf 1140924423) (lf 3441023) (lf 1140924423) (lf 1140924423)) (lf 12819243183) (lf 7449747535) (lf 1957999)) (node (node (lf 99516339626131) (lf 139649252048936) (lf 99516339626131) (lf 99516339626131)) (lf 170428463464486) (lf 1540282755446358086) (lf 1711436586065559612)) (node (node (lf 12953329821) (lf 139652204838996) (lf 12953329821) (lf 12953329821)) (lf 8523358271) (lf 121510733455517) (lf 3211559)) (node (lf 26940786647049) (lf 12027664488512300269574) (lf 15504023779) (lf 3473749))) (node (node (node (lf 42333143965709) (lf 139647641436176) (lf 42333143965709) (lf 42333143965709)) (lf 11215841098488869093392) (lf 53331750395921) (lf 16040960209)) (node (node (lf 712727) (lf 13087801408) (lf 712727) (lf 712727)) (lf 4228341787) (lf 123709622509769) (lf 1720444884831944766)) (node (node (lf 1466531) (lf 126459138850916) (lf 1466531) (lf 1466531)) (lf 1441187619047702576) (lf 9298154428528259072156) (lf 3309873)) (node (lf 828759099802173604) (lf 119311039013063) (lf 125909249589412) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 483373) (lf 119311039013001) (lf 61029942616135)) (node (node (lf 112711552868493) (lf 13087506460) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783057) (lf 15101206735) (lf 130857723101360)) (node (node (lf 117657878806662) (lf 125357211287616) (lf 117657878806662) (lf 117657878806662)) (lf 12819325083) (lf 136903762026697) (lf 140204511576254)) (node (node (lf 29139809902597) (lf 139653278580836) (lf 29139809902597) (lf 29139809902597)) (lf 106115691421881) (lf 53332690001999) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (lf 3288702989) (lf 1794255) (lf 57731273498665)) (node (node (lf 13892968591) (lf 1638563) (lf 13892968591) (lf 13892968591)) (lf 3959857203) (lf 6107619411) (lf 1728691)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 33538661785629) (lf 14832853147) (lf 3547567)) (node (lf 6641602578041397330052) (lf 1614019) (lf 17114603743) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 15906513101) (lf 13429788191944845393964)) (node (node (lf 7674638256168252850312) (lf 13087604776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 103916265447589) (lf 121510599237829) (lf 16980598971)) (node (node (lf 10805764239) (lf 2031816) (lf 10805764239) (lf 10805764239)) (lf 139101174472877) (lf 68725987057693) (lf 3244315)) (node (lf 127004935774343) (lf 125907840311429) (lf 123710025179345) (lf 3195211))) (node (node (node (lf 9740061023700435124228) (lf 92368640737296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819226767) (lf 14966989007) (lf 13503584176538449985582)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 106115288703145) (lf 122610110881991) (lf 139104127525053)) (node (node (lf 106113677893777) (lf 15772336214) (lf 106113677893777) (lf 106113677893777)) (lf 12953575611) (lf 139103322218701) (lf 3457321)) (node (lf 10920940888539839889416) (lf 127008023060679) (lf 59930430971941) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 972888033719779464) (lf 61029808136231)) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 114912724066449) (lf 1007715)) (node (node (lf 18790662152) (lf 16644571200) (lf 18790662152) (lf 18790662152)) (lf 35738222026805) (lf 1117012018962530504) (lf 3187075)) (node (node (lf 55528894275589) (lf 138553901154406) (lf 55528894275589) (lf 55528894275589)) (lf 106115557171361) (lf 69825364418639) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3211631) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 1679437) (lf 893035)) (node (node (lf 44531361882121) (lf 15033720928) (lf 44531361882121) (lf 44531361882121)) (lf 12550840499) (lf 14698586323) (lf 16711876792)) (node (node (lf 1279072875734867980) (lf 2031811) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 95507501207548606221221916) (lf 9224371956933029675162) (lf 3244301)) (node (lf 1368103) (lf 1613893) (lf 140202699579599) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 15906611405) (lf 16980484301)) (node (node (lf 10134659219) (lf 123156577386536) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 990910679573217476) (lf 9372081034554964132026)) (node (node (lf 855771900466610318) (lf 123159530176596) (lf 855771900466610318) (lf 855771900466610318)) (lf 139100905971869) (lf 68725718491165) (lf 3375389)) (node (lf 1384489) (lf 8412634141899923931268) (lf 1013431976714764448) (lf 3342667))) (node (node (node (lf 110510650499205) (lf 116557896908816) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 16040714439) (lf 17114718415)) (node (node (lf 954862087519248530) (lf 126455917625396) (lf 954862087519248530) (lf 954862087519248530)) (lf 105565532881064) (lf 999917878962176150) (lf 1139548160517701820)) (node (node (lf 1008911880453062800) (lf 125359358771296) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 17114341567) (lf 121510330736797) (lf 3244331)) (node (lf 92919941079177) (lf 118211393151111) (lf 13134568226422340206628) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 3408231) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433763) (lf 745549) (lf 13208364209916567142438)) (node (node (lf 1216014783430647814) (lf 16644276252) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879686289) (lf 123709085524113) (lf 811059)) (node (node (lf 1270064576834265106) (lf 1638595) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 68723570860085) (lf 6376104027) (lf 3260675)) (node (node (lf 95119098552453) (lf 16912449643) (lf 95119098552453) (lf 95119098552453)) (lf 869299194305118368) (lf 123710025195735) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 5436448781) (lf 1941739)) (node (node (lf 10035389090457605734408) (lf 1925283) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 14698569875) (lf 8523849851)) (node (node (lf 8117414157133615939732) (lf 17047249022) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 53332555816989) (lf 3326223)) (node (lf 6912548903) (lf 11953940561512599404548) (lf 9371954918371161194702) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 7449600047) (lf 1695823) (lf 139104127590573)) (node (node (lf 12013723795) (lf 15771959336) (lf 12013723795) (lf 12013723795)) (lf 846777897163456660) (lf 990910679573102740) (lf 68726792364093)) (node (node (lf 999903581619536014) (lf 15772319828) (lf 999903581619536014) (lf 999903581619536014)) (lf 4362592315) (lf 139103322218715) (lf 3522845)) (node (lf 26940786663433) (lf 56630687948871) (lf 1859683) (lf 3375445))) (node (node (node (lf 15944059559941) (lf 15771762704) (lf 15944059559941) (lf 15944059559941)) (lf 26941055115281) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 5838659603) (lf 138550545711156) (lf 5838659603) (lf 5838659603)) (lf 4228358203) (lf 123709622509781) (lf 69826438225983)) (node (node (lf 811043) (lf 16644833376) (lf 811043) (lf 811043)) (lf 1581121) (lf 8265136760400524181660) (lf 3359023)) (node (lf 97318121808009) (lf 8486466157489704943750) (lf 130307497435301) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3539303) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 1679555) (lf 130857387704518)) (node (node (lf 13892722831) (lf 12080930868) (lf 13892722831) (lf 13892722831)) (lf 12953460881) (lf 1728595) (lf 2056403)) (node (node (lf 120407060603027) (lf 14362894422) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 8255135771) (lf 3416479)) (node (node (lf 125905424130181) (lf 16913465468) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 140202833862871) (lf 3211583))) (node (node (node (lf 2617319431) (lf 3539315) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 7315628109) (lf 1941613)) (node (node (lf 6493974569610265067656) (lf 17046986878) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 169328817643570) (lf 186923151433810) (lf 8523833403)) (node (node (lf 10805797015) (lf 15302459492) (lf 10805797015) (lf 10805797015)) (lf 106115557138605) (lf 53332555767885) (lf 3424537)) (node (lf 6912532487) (lf 125908377215173) (lf 1585320401457348688) (lf 3260743))) (node (node (node (lf 2751537159) (lf 3506559) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 6375989319) (lf 69826438291535)) (node (node (lf 117108525670547) (lf 105565196386356) (lf 117108525670547) (lf 117108525670547)) (lf 170428463464470) (lf 1540282755446358038) (lf 14020088513050138345532)) (node (node (lf 15100813469) (lf 123159664394326) (lf 15100813469) (lf 15100813469)) (lf 69823350956079) (lf 139103053766813) (lf 3309863)) (node (lf 57727112224777) (lf 12027736546106338197510) (lf 8634112179769926238370) (lf 3490133))) (node (node (node (lf 9887797121270329483268) (lf 10940022812) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215908654132681342992) (lf 1513254010252525584) (lf 16040960177)) (node (node (lf 5838659603) (lf 13423345728) (lf 5838659603) (lf 5838659603)) (lf 8254873627) (lf 136904298930391) (lf 1720444884026638398)) (node (node (lf 1859747) (lf 15301697636) (lf 1859747) (lf 1859747)) (lf 175926223028284) (lf 9298167940976408625308) (lf 3375413)) (node (lf 792726454291169416) (lf 114912455614601) (lf 1062975421309026468) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26961eb858709b9 0x269e39f88430ffd 0x15044d4c10b0b82 0x38c0cd82d69357) (w 0x26be35b86fc935b 0x12ea4d8c4a109bd 0x87a4d9c6d90d22 0x1bf21b4c36906da)) (q (w 0x213440549b58d22 0x1ca43f184e2936f 0xa9415f49b98e76 0x26f62d784ec9377) (w 0x1e2a4dfc8590fc5 0x270e39d89c190b2 0x2716152810b05be 0x1ff44e3c84d1095))) (q (q (w 0x17044e5c6d91393 0x273e3208545139b 0x8341b181b105b9 0x1c543ac876f0326) (w 0xc38687130e1e 0x274e13580a893a3 0x30a4eac0fd0215 0x26e21680930136)) (q (w 0xf3a4ebc69f0e05 0x133c2688649006a 0x276625786c50dd2 0x276e37e869305bd) (w 0x1c84392885d0f22 0x137a4eec7e70fd6 0x1a7c26849df8d32 0xb7a4f1c6e913c3)))) (q (q (q (w 0x1b0c37449e5854a 0x27a625084be93cf 0x21244f5c85910ad 0x46406e813293db) (w 0x16741f084f293df 0x27ce1e084d293e3 0xc7415f49f581d2 0x7324fcc69913ef)) (q (w 0x192447649fb84c2 0xdac10f49fd91ee 0x141c47349ff86ce 0x2402500c8f511ca) (w 0x280e48788ff0a0e 0x1bb23a8c84d0ea1 0x21643eb4a058d86 0x5944874a078fc6))) (q (q (w 0x210c3a94a0992ee 0xaec0978a0b8f06 0x283642687a68577 0x1f1a507c67104d9) (w 0xd0c5024a11908e 0x285642c87fa9427 0x28662e18a1790ae 0x20e639488390d35)) (q (w 0x25da50dc373043d 0x210c3c14a1d8d56 0x28862d984ee943f 0x1c1a511c3e900b1) (w 0x289e2d98a2586de 0x28a640d88370fd1 0x1f62515c9c10efd 0x28be3fe8a2d909a))))) (q (q (q (q (w 0x200250aca150fc5 0x28c63d688019006 0xdec519ca0d0f01 0x147c17f8116946b) (w 0x1c7c3c082c085ff 0x28de1f384f08a3f 0x1d4c51cc8430fb5 0x1be251dc12f0986)) (q (w 0x21343fe4a3d8d22 0x29061dc84ce947f 0x1baa25ec4a10979 0xfa42794a438d86) (w 0x1bf2523c5b3148b 0x21643d24a4986ba 0x29364e087a49497 0x293e3d48a1f0585))) (q (q (w 0xb72528c28d043d 0x135a128c25504a2 0xa6c1ce4a538772 0x295e3c582dc94ab) (w 0x1bc252cc2a50581 0x1a843754a5b8c92 0x297e526838294bb 0x1f323aac7250ea9)) (q (w 0x83420d87730fee 0x298e338821e94c3 0xac41684a658c72 0x29a614d839494cf) (w 0x1bb2535c3e9002d 0x1f6c2624a6d8686 0x150c09487530e42 0x83438e877494df)))) (q (q (q (w 0x29c61a786ec8eeb 0x1042539c6c7043d 0x87a53ac40f0886 0x21343c04a77846a) (w 0x22ec497801694f3 0x15cc32786f0925f 0x1f7c401878694f7 0x29fe26082c114fb)) (q (w 0x2a0640788370fb9 0x1712541c5f10982 0xfa42784a85945e 0x292e5258856950f) (w 0x1a642614a898706 0x2a1654284c48987 0x1ab2545c8030fbd 0xea45354a8d85d6))) (q (q (w 0x2a3e14d820494d7 0x1bf2548c8591029 0x192434146bd8d7a 0x2a56362852e9527) (w 0x1bb254bc5670b95 0x157c2164a998a62 0x2a7634c84c09537 0x80a3b9c7730419)) (q (w 0x15ac5384a9f838e 0x2a8e237867a9543 0x14ba552c44b0d05 0xe6a08fc4b7023e) (w 0xa443464aa78536 0x151c0974aa98ca2 0x2ab614d82029557 0x2abe1f683e31275)))))) (q (q (q (q (q (w 0xba40e482190569 0xdfa558c17b05da 0x1e2c1704ab3949a 0x287c4274ab58e52) (w 0xcac36e82bf156f 0x16cc4a54ab98a8e 0x2af6421884e9577 0x1b7255fcab70db9)) (q (w 0x14943544ac18a8e 0x2b162b78a529587 0xb72563c35d05b9 0x212a564c35d1566) (w 0x2b361bf8acb941a 0x2b3e3b288430f51 0x17f2295c52b0b6d 0x1b3435445b7877e))) (q (q (w 0x1b74393885495a3 0xee4246841295a7 0x2b5e28386aa95ab 0x20ba56cc699057d) (w 0x2b6e332841b1422 0x21743f3c8430fcd 0x1b0c3814add89ba 0x1e3e421878e95bf)) (q (w 0x1bf416e8ae190ba 0x2b9612d868a95c7 0x21043894ae78392 0x2bae001876f15d3) (w 0x1d92576c34d043d 0xcec57647659086 0xc57487c895db 0xc243674ae98836)))) (q (q (q (w 0xc2615886a901b6 0x1b724e5c9cb0b79 0x2bc62e28aef9392 0x1f22579c2a50579) (w 0x162426e4af59082 0x4742af852e95ef 0x195632a85f895f3 0xb7257dc35d0705)) (q (w 0xd4410f4afd854a 0x15cc54d4aff867a 0x2c0650b86fc9537 0x55c0a8830706e9) (w 0x1c6e38e871a860f 0x17b238ec2b101b5 0x1f6440584bb0d2a 0x14b4367480b8e3e))) (q (q (w 0x13ac3588ab10d52 0x5540ab80d509d2 0xebc2fc44eb80ae 0x200c3f54b038976) (w 0xbba583c791160b 0x3745334b09858a 0x2c2e35a86fc94cf 0x1ca4586c7fb0b81)) (q (w 0x2c4626e8b0f8fc6 0x2c562a08b138942 0x12fa58bc6c50d51 0x196410f4b198a86) (w 0x1bb436286c7085a 0x196654d8aff0de2 0x1a1258dc63f0d05 0x11e43454b1d8c7e))))) (q (q (q (q (w 0x1b14327842c963f 0x2c8e35b86dc9643 0x1e02592c15d09d5 0x2c9e2e28a3f947e) (w 0x2c6a4e4c9c90b89 0xff43454b1b88f2 0xfca595c50b1653 0x2c4c4744b2d9652)) (q (w 0x1aac35684e705d6 0x2c4e2c0854107aa 0x722597c79105c5 0x15c0bd82611626) (w 0x2cce51785c09663 0x10041024b358a82 0xda4176828d0d66 0xb0418f81811206))) (q (q (w 0x1e2c394877f1376 0x1a64250896705ba 0xea41f98b35097e 0xd5423685810a82) (w 0x9840e48b310b66 0x100602b81af02f6 0x2232598c64b0bf1 0x96c1cc815d13aa)) (q (w 0xadc0bd81c905de 0xbb426e8902966b 0xc3418f832b166a 0x1cf43c382a5057e) (w 0x1ca438f87250fc6 0x12fc3eb87d90fbe 0x170451f82be966b 0x2b9a51fc541063e)))) (q (q (q (w 0x128451f890305da 0x15040bd8b350d32 0x28fc5898ae6947f 0x1ab4273850b07fa) (w 0xf542c084010d56 0x187402b817b0b72 0x2b3436e44018972 0xafc519837e947f)) (q (w 0x1194329842c9467 0x2b361d4868b0d0a 0x2cd610f8b1383e2 0x1b2c13086ad0392) (w 0x1c0c384863d0d92 0x187402b817b0802 0x2bbe57785c08803 0x2cde34582390d05))) (q (q (w 0x1aaa59cc4e70e05 0x1aaa59dc70909ce 0x2cdc32d4b3d89f6 0x2c4c3564b3f8d06) (w 0x72431e86c9043e 0x87a589c05702f6 0x2ca43554b41959a 0x2d0c0f886ac9687)) (q (w 0x2c4c381846d07e6 0xea413081c906e2 0x2c4e26c805702f6 0x96c5a1c1f10391) (w 0x1aac3568b29168b 0x2c4c384846d07e6 0x136402b817b0752 0x1b2c59a4b138c3a))))))) (q (q (q (q (q (q (w 0x255c38181c90d92 0x2cec59e84e704c2 0x87a59ac05702f6 0x1c0c12d8b478d96) (w 0x1194236868b166e 0x25344b3850707e6 0x2c4c35686ab166a 0x15c0bd83a90802)) (q (w 0x2b2c36d44018c3a 0x2cd618f83851627 0x2d0e0bd8b430d15 0x2d26152831f1591) (w 0xbac17688e91206 0x2d2e0d7817b0392 0xb82572cae51685 0xa942718b43960e))) (q (q (w 0x2d3e2c48b4d81fa 0xfcc5a8c4650d15 0x96c594cb2916a7 0x15c0bd83a90392) (w 0x2d5e1d48b2896ab 0x2d6630e8b550d55 0x7225adc9c70e79 0x7c45ab4b5d84b6)) (q (w 0x1aac30e805716b2 0x239c5a4890096b3 0x2d7e0d782eb05da 0x1aa419282a31591) (w 0x5640ad852d1116 0x111c216849d02ae 0x98412d868b0d0a 0x5ec2dc81c904c6)))) (q (q (q (w 0x4425b0c957035e 0x2d8e425871f0e7a 0x4443a2c7270e89 0x1c8439f811096cb) (w 0xea45b04b678f52 0x2d7c30d861d00ae 0x2ae4592888a96c3 0x8641318261054a)) (q (w 0x240417481c911ce 0x257435b8b5f16c2 0x139427384e912ae 0x2d641f383ed167a) (w 0x186c02b817b0d56 0x27fa5acc4010da2 0x5741ce839b068a 0x2d665ac86ac96bf))) (q (q (w 0x1ff45b0c4790b89 0x1b64425871f0d16 0x7c447c8b1d0d6e 0x150430e86ad05d6) (w 0x2dae51c884e96d3 0x18fc1d786d9098a 0x23fa5b6c5fb0bfa 0xb8407e8b4b07ce)) (q (w 0x6bc42487290f16 0x2c7436c4b4b80ae 0x6bc35b8b491696 0xa9435685410c3a) (w 0x1b7434884be963b 0x1c9442787df1693 0x2d2e3c187870e42 0x2dc618f8b6f9376))))) (q (q (q (q (w 0x7142a08b1d1226 0x1ab40f882ed16d2 0x1c543898002963b 0x1c563948a568e27) (w 0x6040c48b6d130d 0xafc161869314af 0x2da62a0831f1696 0x1a6439087db097d)) (q (w 0x2d2c36e82bf109e 0x78c032887c96e7 0x18fc342826f053e 0x1c843b1884f0db2) (w 0x12fc3ec87db0e3e 0xae65b986990572 0x12844b683e71295 0x1e1c39287df097e))) (q (q (w 0xae615c8a570582 0x1c2728ab10d51 0xfec22583cd0a16 0x17ec2fe86ab0d5a) (w 0xb040c08189130e 0x12fc3ef87250f0e 0xea434886930d6a 0x244c15c84b900ae)) (q (w 0x6bc2dc88dd16d2 0x2c742a0861b0c3a 0x1a1215ccb590802 0x18fc02b817b16ba) (w 0x1c96390884f0db2 0x150434c84bf0fb6 0x2db44b047df8d6e 0x2bda43ec1810312)))) (q (q (q (w 0x295e25084bf140e 0x21f416087250f05 0x186c30e83e70fbe 0x150435b83d514ae) (w 0x18fc5b186d88e4b 0x7223c1c25b0d0a 0x9840e447df82f6 0x222414f81670732)) (q (w 0x5ec032886d11fe 0x5ec3c181c890fb 0x2d7624e86828f07 0x187402b887d0f05) (w 0x2dcc195831f061a 0xae439285410d6e 0x1c965ac8401163a 0x2c923c1c699097d))) (q (q (w 0x72410c826304c2 0xc7c19588c31102 0x233435584e716e6 0x1adc52b872511ae) (w 0x15c0bd83d50572 0x2c742a086d10c36 0x36a15cc40116b2 0x1aa400b86cf0a5a)) (q (w 0x86416282cb034a 0x14b40ac47258436 0x1c55886a90d9e 0x98439282ef034e) (w 0x83c10c821b04c6 0x1ab4368817b0392 0x1a2c223865a8a5b 0x86c12d86cf8d0a)))))) (q (q (q (q (q (w 0x17ea43ec1c9041e 0x1adc36c863f0a5a 0x18fc1d789b28a5b 0x72439285fb0bfa) (w 0x1f64425852d11f2 0x295e2a086d102f6 0x2c52592c11b02a5 0xf9c4748b158b12)) (q (w 0x21f25b1c3d511ca 0x1b4430e805702f6 0x21f62008b59163a 0x2b9a5b4c065021d) (w 0x15c0bd894b07fa 0x2caa573c6ab0c3a 0xb72595c4b90b72 0xebc261c7db0986))) (q (q (w 0x1c7c2fe87210f1a 0x295c392835d109e 0x13a427288ff0a5a 0x96c59583e709ce) (w 0x2b9c5b182e90392 0xae435586ad10fa 0x10045ac8541163a 0x15c0d7817b0752)) (q (w 0xae6368861b0c3a 0x1ca4390878b0985 0x2b42200c849109e 0x211c38844c38966) (w 0x18c43328003105e 0x1bec0ba80f90b16 0x14b616e82e31492 0x1da2388c43b0db1)))) (q (q (q (w 0x1c9c3c947218e4e 0x1da639387888e4b 0x2bac106478994b2 0x21f631f86d88fb7) (w 0x83252bcb4b057d 0x1a5c16e476f8ede 0x2b9e5b584be95a3 0x1a4436c4aeb8db2)) (q (w 0x2c763eb8849097e 0x106a595c68f0bd9 0xccc10f47c98f92 0xd2c19c821e9697) (w 0x2d8e34886dc96b3 0x2ce63618b390d55 0x14ba5b9c94b1292 0x1b242d68b75823a))) (q (q (w 0xf9c30e8b7296ef 0x2de602d811096e7 0x1cf25bdc6490bf5 0x69a5bec781109a) (w 0x112437882c70476 0x2dfe2fc8037079a 0x1a0a584c1ed1611 0x8ec0d44b81888a)) (q (w 0x1c55841a9858e 0x5ec1628b09034e 0x2c8435442c583da 0x1ab44a2823f058a) (w 0x2a6c5c08576858b 0x6a437586f10d8a 0x7b44a282c516fe 0xea435586ad09ca))))) (q (q (q (q (w 0x187402b817b0b72 0xfb41f384b90c36 0xb164db87628353 0xe254dc23b05a1) (w 0x3bc0ac81530172 0x1aa41598305002e 0x10b410f86c5024a 0x127432886490796)) (q (w 0x7cc5728685088e 0x139c27484e503e2 0x243435586ad0cb2 0x15c0bd85b90752) (w 0x2a642e240b98972 0xf2e58f83058d42 0x18f436286c71681 0xf2c35584e50d52))) (q (q (w 0x1e943fd838304de 0x2b1c186878b0e52 0x2e41ae82a51592 0x7140d481af02f6) (w 0xf9c1f682b916e6 0xf9c472861d0c36 0x6a617686ac8173 0x2e60d48a8d0171)) (q (w 0xf2e1ae8a5f158d 0x292206cc0d90569 0x215c5638a5f8d26 0x1fec3948a998f16) (w 0x1ea41c14ab18b86 0x2c7e4d385c49613 0x2012590c6570bf5 0xc343c983050e4e)))) (q (q (q (w 0xc161518ac9158e 0x23fc17480d902b1 0x10b436286a9060a 0x98412d86850c9e) (w 0x5ec0e4821904c6 0x1ab45728479035e 0x139c27484e5128a 0x187402b83a90d56)) (q (w 0x2e41f683e70c36 0x1bf205cc2b916e6 0x270c08740d98d26 0x48c06883088e4f) (w 0x56400c8017096a 0x91c13182610a5a 0xab434986f302f6 0x6bc17180f3158e))) (q (q (w 0x28b439e430986ba 0x1c3c38680028a5b 0x1aac27481508e1b 0x56c08e81390176) (w 0x160429885431132 0x2ac42e2849d085a 0x1a143458479088e 0xe0c1bf826f061a)) (q (w 0x16e41d487a50ff6 0x72205dc35d1332 0x160447b8a8d0612 0x1e2c42b8a9915fa) (w 0xea41ae80bb0e52 0x15c0d7817b0c06 0xfb41f3861b0c3a 0x2ee5b989311332)))))))) (q (q (q (q (q (q (q (w 0x192c24e816109d5 0x96c342868b0d9e 0x83c10c826304c2 0x1ab427382ed0392) (w 0x15c0bd85b90d56 0xfb41f3861b0c3a 0x24444cc8b730de6 0x2e615c80b90176)) (q (w 0x2ee38f87d9097d 0x1ca4184c73b0215 0x3f427084e98fc6 0x1ca439d810e89d7) (w 0x26fc3bf470f8fc6 0x1d9e41b87668e53 0x1284275478b8e82 0x1e4e5a184e089d7))) (q (q (w 0x2d1a3f1c0fd054a 0x14b408548578c7a 0x12fa5a0c4bf1533 0x16b43854b478a5a) (w 0xc941bf4b738d92 0x1cfe421873e96ff 0x2e0e0858b818f52 0x1c125c2c4a11681)) (q (w 0x5ec5a24b878d86 0x187402b8ae4968b 0x1aac28583fd0d5a 0x2e62dc84b90172) (w 0xb8a506ca0d0fb1 0x13ec5aa4ae586aa 0x141c1f94b559202 0x2e2e1d4894d1713)))) (q (q (q (w 0x11e42168305162d 0x257434586850c9e 0x2d445c58b3d09ca 0x187402b81af0752) (w 0xc1635580b90c36 0x2d5418284d91651 0x98412d81c5170e 0x187402b83a90436)) (q (w 0x1aaa182c6ab0172 0x15c3ef44e596ae 0xf9c283894c8c37 0x2b2418e888a9653) (w 0x239c4ae8659054a 0x2cf459c89571202 0xbac0f88b5707da 0x15c0d7817b0752))) (q (q (w 0x1ab435580b90c3a 0x5ec18281c9060a 0xa94170430580ae 0x1aac27d84e48cb3) (w 0x2d3c594893889cb 0x2e1c27288e712ba 0xba45a281c904c2 0x1ab435583050352)) (q (w 0x15c0d7817b07aa 0x1ac2182c0b90c3a 0x1a6417044e58a0e 0xf242fe4b2989c2) (w 0xe145c0810e9673 0x2b4e56987ae969f 0x2d4635b835d147d 0xc1405c82b912b5))))) (q (q (q (q (w 0x2d5608c81368173 0x2d5e15f86930db9 0x1c7e38f87811096 0x1e062718a150b85) (w 0x135a425c2970189 0x162446e4b818792 0xdc43854b8b919a 0xf8c15c8948971b)) (q (w 0x2cf45c442b9860a 0x2012182c3a90d56 0x1e1c5ab4b8996ca 0xae41824b5790a6) (w 0x171205cc0570172 0x1d8215cc3831462 0x47409b430590b2 0x295e1958a56971f))) (q (q (w 0x1fc25c8c4ad09dd 0x1654508c41b1422 0x2e363658b8c9727 0xe12054c2630151) (w 0x2c1c2704b9584f6 0x2d2a5cbc2e5160f 0x100436c4b4b867e 0x11b459686aa8803)) (q (w 0x7241308b3b0e12 0x15c5a283a902f6 0x1f8e25087e2965b 0x18f43648acd10ad) (w 0xe0a5ccc17b1677 0x28ac15f4a0d941a 0xe0c52682e29737 0x2e762d38702949b)))) (q (q (q (w 0x2d1459681c51732 0x23aa5cfc0570c3a 0x16045cf895f169a 0xf540d78b990e06) (w 0x7145468057168a 0x2e6630e80b9165a 0x5ec2d98b3b0e05 0x2d1459681c51732)) (q (w 0x2cb6356861d00ae 0x257259dc5090d55 0x13fc282896d0fc6 0x2d4a3f1c3d50d56) (w 0x724355825b09fe 0x5ec3f188f9151a 0x15c4bd8b3b0752 0x187405c8b2d035e))) (q (q (w 0x1f8e2d085cc8c3b 0x2cb62fe844b0bf5 0xe125a9c72103c9 0xc941c24b999706) (w 0x295e2a68a56973f 0x2e8616086970bdd 0x111e34584470d09 0x2e8e1f683e30a15)) (q (w 0xe6c1cb82871695 0x1a8411a82ce974b 0x31a5d3c2390dd6 0x153425f4ba9813a) (w 0x2eb629681089757 0x1aba5d7c84310b9 0x17743114bb18a0a 0x2af655e880c9767)))))) (q (q (q (q (q (w 0x13b25dac59d09d9 0x12fa5dbc4b30b2e 0x2ee64d88a07940e 0x87a5ddc06510d9) (w 0x1c1a19ac335068a 0xa541ce4bbd8b4e 0x4265a38108977f 0x1b725a3c5090d61)) (q (w 0xb3a573c54d15ce 0x2f0610982af0356 0x29825e1c84d102d 0x18525e2c65f0cc2) (w 0x12542094bc78d2a 0x200c40e86149793 0x13845cb87eb0d2e 0x2e5e19f8bbe8fd7))) (q (q (w 0x1b7a5dfc48b0ba9 0x210c4064bcb96d6 0x2a0654085ec901b 0x27fa5d7cbaf1031) (w 0x2f361cb839d052a 0x1f6240dc8371035 0x16842e947d99786 0x2f3e2b485d49787)) (q (w 0x203a182c3051029 0x96c1cd480f906e 0x205619f8b4b13fe 0xe5c1ce829313fd) (w 0xa1c04e826c97a3 0xcfc5a5881513fe 0xf54311481597a2 0x2f1c2704bd3835e)))) (q (q (q (w 0x2f5608d830a978f 0x4da5c8c4f71721 0x14c0e44bd78236 0x192437541c984c2) (w 0x254c250896297b3 0xabc12e8a7697b7 0x29de1ce82d105ae 0x1c125eecb6b0db1)) (q (w 0x1a941674bdf8d3a 0x2f8e334870297c3 0x1a2a5f2c6a505a5 0x114c0494be7892a) (w 0x1c6e38d80028127 0xb4a5f4c099018d 0x17643094beb834a 0x2a6e54d82d297db))) (q (q (w 0x17fa5f7c59f09dd 0x1ec43d745ff8c92 0x2fc6017813c8f5f 0x1c125f9c09f08ed) (w 0xefc0d54bf590ae 0x2fa5fbc2d309a6 0xe6a5fcc049009e 0x20625fdc16513fe)) (q (w 0xeec2fc48199086 0xcdc10f48438c96 0x177430f4bfd868e 0x2ee62508bb897ff) (w 0x215a600c6b70df5 0x300e38487070ce2 0x30164a483251111 0x1ad416f83550e0d))))) (q (q (q (q (w 0x2bd43da4c078d26 0x300a57ac3b70836 0x286e3348b8d1436 0x215c10f83710e0d) (w 0x1a8431b86ea9813 0xd0c1cb82d114ee 0xbc11e81aa94ef 0x11d623a89d29817)) (q (w 0x722054c04f0151 0x5e460541c982f6 0x72e0bd81ca93a7 0x19ea15ac17d0569) (w 0xea41fb467b8c72 0xfd61d483f487ef 0xfca2efc3ad0bbd 0xe9c1e943f38752))) (q (q (w 0xf361d383cc87a7 0xf421e7c3a7079d 0x13f44f843d1874e 0x7360bd81cc93e3) (w 0x6aa32dc6370cb5 0x5e40d341ab82f2 0x6b60bc81ac834f 0x2a8a4fdc17b13f5)) (q (w 0x18bc3234aa38c72 0x191631786448c8f 0xeda0e0c1730381 0xe841ee43b7873e) (w 0xf7e1d083de87bb 0x199a0c8c1710321 0xe7c1da46678c62 0x19963188664876b)))) (q (q (q (w 0x64a2edc6330bb5 0x414523419382e2 0x2a7e0358a9e948f 0x2b325d3c34d174d) (w 0x8745e04acd842a 0x2f460b08bd09783 0x2f124ecc42b13b1 0x58440a4bc58c62)) (q (w 0x26e008809a902b 0xa0b8c17113a1 0x1c5c00147198e32 0x8e39180228007) (w 0x83238bc76b0419 0x1dc410647238eda 0x1dae3bb8258841b 0xc0212cc77904b1))) (q (q (w 0x1e5c180476d8f2a 0xc063cc83008ee3 0x106a3bbc7c50835 0x1f2c20d47798f8e) (w 0x1e5e3e6841a8f2b 0x176a20dc7cf0835 0x20ec34d45db900e 0x1f1641f869a8f33)) (q (w 0x1daa34dc83d0d35 0x21643b6476b90b2 0x1dc642687708edb 0x1ce23ccc84d0f31) (w 0x20dc0114739906e 0x96641b82588047 0x1d5a3a1c8030e85 0x1ec418047578f62))))))) (q (q (q (q (q (q (w 0x1c5e42287168603 0x1c8a3bbc8450eed 0x211c3bc4723908e 0x1d6e420875a8ef3) (w 0x1ef23d8c8410f69 0x210441147b59082 0x1ede41887b68f7b 0xa3dfc8310f7d)) (q (w 0x20c410640039062 0x1e564188794841b 0x1d2a398c7f70e61 0x1fdc3dc474b8fee) (w 0x1f063fb87c08f73 0x1c623e3c7f70fe9 0x1fdc3cb47198fee 0x1cde3d187368f2f))) (q (q (w 0x1cca3a6c7a30e99 0x109400b47338f46 0xeae1d58016884b 0x5a1d3c3a7002d) (w 0xeb400b43a98752 0x107e20f8016875b 0x5a215c42b002d 0x249c00b47a3918e)) (q (w 0x1f3648b80168f97 0x5a3e7c91b002d 0x24cc00b47f591fa 0x200e49b80168fef) (w 0x5a403c91f002d 0x248c00b48239252 0x20de47180169063 0x10b200bc887002d)))) (q (q (q (w 0x228c2164015802a 0x2e005842c9077 0x20ea008c0110859 0x5fc2ef442d916e) (w 0xeb60bf83ac8bbf 0x1e8a0bbc1770bb5 0x22c43e545db913a 0x1f2e45387cc8f47)) (q (w 0x1fd23e6c8a90f9d 0x22f43fb47cf9142 0x1fde45f88028feb 0x208a401c8ad100d) (w 0x22bc41848079166 0x20c644f88369047 0x276200bc87f002d 0x1404d48378842))) (q (q (w 0x20ee0c48ba08137 0x135c25883c10755 0x1f6a41ec56309a2 0xafc0c382a9054e) (w 0xefc209483f8586 0x544974841892a 0x21164ca800b0022 0x211e24a83c30825)) (q (w 0x2184426c72505bd 0x16642d1801090b3 0x221e1d784d290ff 0x18bc114843b14c1) (w 0x172a451c5ef0be2 0x22de2d188b1890e 0xb3a463c9dd1361 0x2f0415788e38066))))) (q (q (q (q (w 0x2e9c12e821f11fb 0x245e53b839d072e 0x2ba248dc7b30769 0x2a1248fc4a50946) (w 0x14b426249238a86 0x150c494c111124f 0x93c17b8a609267 0xe141c184a3030a)) (q (w 0x1ea425f81eb03d2 0x1d0439f8a2d0ece 0xafa49bc1110e7a 0x274653c8a2d153a) (w 0x1bc4376823914e5 0x6cc0dc87da8473 0x6e636187068367 0x6aa48bc343122d))) (q (q (w 0xb3c1688033047e 0x276637886ed0d42 0x23f615788fd05a1 0xa1e1498287043d) (w 0x228a149c0f50e25 0x1af2539c6970556 0x3743e646bd8b0a 0x456065811494ef)) (q (w 0x2f52542c1b717d9 0x2e863638a9d855e 0x2f0608782db03d1 0xb740c582ab0fb5) (w 0x12cc57c4c0b83ce 0x36a57cc6c50b56 0xac4606c4b50206 0x21e2607c0dd0232)))) (q (q (q (w 0xa1e45d8995050e 0x2f0639087451781 0x1c6a608c0f50215 0x444609c06300be) (w 0x285c2e04c159822 0x14cc2c286bd182f 0xaac07a82de9833 0x6d40d887750e36)) (q (w 0x7ac0f4818b030a 0x307615682de9837 0x304c60d4c1f81ea 0x16142e04c13983e) (w 0x26d425f4c1b8a66 0x1ff43fd8a2d13d6 0x16a442249b58b82 0x308e34c82de9843))) (q (q (w 0x24ba612c6c70dd9 0x8343ce4c2781ba 0xdbc0dc43318662 0x2212614c5b30f3b) (w 0x304a615c86b02b6 0x276a616c7250e42 0x13b4278858101e6 0x30c607384d0985f)) (q (w 0x113c3764c338ae2 0x30de1f089bc986b 0x134261cc56d1481 0x16ac4224c3b81d2) (w 0x156c61d4c3d8b62 0xf8408188450752 0x22ec27684ef07d2 0x30ee2568c39187a)))))) (q (q (q (q (q (w 0x2c00880150f9d 0x310634982dc987f 0x13ba539c1d114e5 0x6d41704c4381e6) (w 0x2c00887f6988b 0x1bc0644c47933a 0x1a45f44c498102 0x312e1b7839897d3)) (q (w 0x62c03183b30045 0xa4e07c8292989b 0x24bc522c1051489 0x13441e080e1189f) (w 0x314625684f9099e 0x276a61dc4f91875 0x20143fd872513d6 0x314e2a085c493b7))) (q (q (w 0x1e8262ac79b065d 0x83617b8365041a 0x13542268031079d 0x1b623d0c0e7027a) (w 0x13e42684c578c6a 0x2e4a62dc0e718b3 0x2a1a62ec6dd0d72 0x1aec36e4a87820a)) (q (w 0x24ba630c31918bf 0x17b2631cc4917d2 0x24bc2ec80e1110e 0x27d41f383e9131a) (w 0x15bc4224887895a 0x13e42688c370aba 0x24ba632c0e7095a 0x1bea633c103020a)))) (q (q (q (w 0x12ea634c24b049a 0x1a22635c3a3073e 0x5746254c6d8cba 0x1ddc414864698df) (w 0x31046344c718c5e 0x1dea620c24b0492 0x1f4213fc27f0e2e 0x13b23e8c47f0eee)) (q (w 0x8a43234c7387ce 0x12b427c84ee8c8f 0xe5419f8c0298eb 0x92c12482e298ef) (w 0x31ee0c581e698f3 0x1b8262bc62f18ad 0xec44054c7d844a 0xc4c62f4c7f8c82))) (q (q (w 0x3206334868698bf 0x1b62641c1611895 0x321632084311656 0x936126824917d9) (w 0x247a643c0630221 0x31ac25f84c50762 0x117c23186109913 0x322e0ee811088c7)) (q (w 0x17b2646c6690d15 0x105c23f4c8f8bb2 0x12b462c4c918832 0x324e32889fe98b3) (w 0x325616a86a10dd9 0x325e31a86310df1 0x1c2264cc43f0bd9 0xf9c30f4c9b8cd2))))) (q (q (q (q (w 0x1ba264fc669193b 0x117437c4ca18c7e 0xdfa651c58b0b86 0x12b462d4ca586b2) (w 0x2cae59586da98b7 0xdfa653c037074d 0x17c08846d78dae 0x12fa655c7451953)) (q (w 0x8a463e40cd819a 0x32b6334870a98fb 0x32be0c5806303d5 0x28de25684f9146d) (w 0x42a658c1d305c1 0x1e2c0f54cb38e86 0x189265bc111196b 0x11341e94cb98cd2))) (q (q (w 0x5e46534cbb881a 0x30fe4868c3e994f 0x202a65ec05f1911 0x1b62405c431086a) (w 0x1f2425d851b0bd6 0x3340218713123e 0x32f408781eb03d2 0x116c6358c8718ae)) (q (w 0x7ae2c586fc8087 0x1fc23f87330fa9 0x1afc37d45eb886e 0x134c224857a8e67) (w 0x32fe3378ade98d7 0xd34660c6511485 0x23f647e821e9987 0x331604f84890189)))) (q (q (q (w 0x219410f89ff1741 0xa7c144886310ee 0xfb423b4865852a 0x16c404f84890cd6) (w 0x2e8600a83a890ef 0x57460182950731 0x20ac3224cc786de 0x20d43324cc98f2e)) (q (w 0x1b6431f868c906b 0x1f6e19187da9997 0x1b642e2843514c1 0x1adc2a083231946) (w 0x269c0874ccd9836 0x13c42c080f30b82 0x333e25684f909da 0x324e1cc8c930d19))) (q (q (w 0x1dca652c3131949 0x2812668c27104ea 0x150c4b5888d069e 0x444014cd38a82) (w 0x33564b380150016 0x335e3d289eb0df9 0x303c631c15b18c5 0x21e4137849919b3)) (q (w 0x1f1c6684cdb84f6 0xdfc09682fd0b2a 0x1b8442a87af0eae 0x116c20b8641086e) (w 0x317c391412d864a 0x11fc51c87d3109e 0x1f1e0318065197a 0x32f627a86a30c3d))))))))) (q (q (q (q (q (q (q (q (w 0x329266ec3e70cd2 0x7a2565cc5f1596 0x337e1c18acf959e 0x256444b8c65128d) (w 0x4aa670c5410a8e 0x334435c874b022e 0x271c6088c5f0dba 0x20143fe87450eae)) (q (w 0xaac1804ce3864a 0x1b74391885506ae 0x11fc35c851d0fa6 0x171422d812d1726) (w 0x336c44b832519c6 0x24b44c988b9128e 0x9d4138827b12d2 0x1dbc63d8712825b))) (q (q (w 0x43c1ab80f505b6 0x1d14390837f1952 0xc0636e88550f5e 0x243c4d08ce10259) (w 0x1c62096c98312d2 0xd6c19187731822 0xe146548caf18be 0x1d1439089c70706)) (q (w 0x22e440287fd0f5e 0x317263dc92d1326 0x1e9c4db89c7190a 0x165262ec45b070a) (w 0x31fc39e8c150ff2 0x16562e2845b1726 0x10a3e3c7c7126d 0x28b44e3873f0eca)))) (q (q (q (w 0xd6c1c187a70f52 0x25642ca84170f8e 0xc94191889718ca 0x31ec2e2845b18ba) (w 0x24b44c988b9128e 0x10e4b489a119c2 0x16560d8835b19bd 0x243c4c1812d0085)) (q (w 0x1cfc08a810e8087 0xdfc3d287a90eda 0xc4c35d83570556 0x225c66d8946825b) (w 0x17044c988b919c6 0x33842e08c7b19c2 0x25a44c189a10086 0x13e44a34043921e))) (q (q (w 0x225c25680e709a2 0x14c42a0854712b2 0x62c03180228edb 0x17143898431086e) (w 0x1d144008c1f1952 0x215442888530e4a 0x1dbc53086410db2 0x106a011c27104ea)) (q (w 0x1b6460987c78c82 0x1ea44e089c70eca 0x8c1c187a50f4e 0xd7435b858b0b0a) (w 0x305c52440239596 0x1db4428c0230ff3 0x264c45c80430d6e 0x243c4b48983125a))))) (q (q (q (q (w 0x256462d88968087 0x1db629885410a8e 0x72449bc69d0e15 0x19a465c8cdd0c3e) (w 0x31762d981c987ce 0x9ec346849910f1 0xec42004c6584de 0x333c530863f12b2)) (q (w 0x764138827518ca 0x24b44c988b903c2 0x2b2c1ae86b707ce 0x31744d085850b16) (w 0x73c313898d128e 0x171432e8b1a8803 0x271c40086fb0db2 0x1e943d387ad13d6))) (q (q (w 0x10043fc4b1b8d6e 0x1adc1ae8b1b0706 0x251c3b68c5d1342 0x73c0218627131a) (w 0x10e487898312d2 0xac40708a9b17ed 0xbd4627840193ea 0x12b44fa88bb0b02)) (q (w 0x12341dc840a8ff3 0x13c42d48047108a 0xfa42568c3709da 0x2fde3d7837e9637) (w 0x313e1888b6706fd 0x170a62eccd706fd 0x128c25d4c659712 0x23f657688fc98f7)))) (q (q (q (w 0x193c34484450dd1 0x16a42d7825d108a 0x23f43388adf0e0a 0x265445d86c31986) (w 0x1ea41bf4caf933e 0x313c5304cd78e7e 0x32be17a8cae989f 0x33761c18a4b0dfd)) (q (w 0x33862b9855f1089 0x225a671c745190d 0x1b1c3774ce599b6 0x1fe627c87f899cf) (w 0x1cfc3d48cdb0705 0x150c20d8897182a 0x24b44c988b90a7e 0x33a638c8cd099b7))) (q (q (w 0x1c941bf8c1f0622 0x17c64487e10f5e 0xec46274ceb80c6 0x336444b8ceb1266) (w 0x9c413a88790932 0x264c45c826f04f6 0x3222627ccdb125a 0x28b439f8ca9190e)) (q (w 0x313c1c187a70f52 0x16143fc895919b6 0x264c45c81cf0b16 0x31423fcc90f06ba) (w 0x30ba627c531187a 0x20143fd872513d6 0x24bc1f48c4f0b82 0x13e420089f51872)))))) (q (q (q (q (q (w 0xd7445d81cf095a 0x25642a18ce48803 0x106a617c99f0802 0x200460a85c308ba) (w 0x33743d487ad0e7e 0x22e429f8c2f0706 0x256460c892d1326 0x26d41ae899f0802)) (q (w 0xbd43fc840112b2 0x267c4c1894706ba 0x25a40218caf1342 0x13ca021c90f039e) (w 0xb7a200cc67187a 0x1fe64e089eb14be 0x7a252fc3691805 0xdbc3844c2f860a))) (q (q (w 0x17bc34786de989f 0x26dc1148223044a 0xda45fa4225938e 0x79a5fac2950512) (w 0x17640db85f1058a 0xd841b18774858b 0x1d9c36c8c130c86 0x1cec3a089c71382)) (q (w 0x79a628c6b70e7a 0x31e45394305860a 0x5846494a7385be 0x31b631f8c6c9927) (w 0x320c43c4caf950a 0x297c14a833f00ca 0x336e45d89950b02 0x2d965428b65103d)))) (q (q (q (w 0x26341b787090cba 0x73c2c089a10392 0x1c9c1714ce592d2 0x268466d8ce48e4f) (w 0x26840e4898d0c4e 0x336e2c08969039e 0x106c644864117b9 0x3d463a871b12b2)) (q (w 0x24b44c988b901e6 0x1b6438d87c699cb 0x1ff43a289c71822 0x1a5c65847c7900a) (w 0x1c9440685ed0bea 0x10c436c8855109e 0x1f1c2e287d1086a 0x22e435b876d19ca))) (q (q (w 0x17c031892d1326 0x1b1442245f580ca 0x27fc32880870dd6 0x265445d899f0732) (w 0x17b2043c161053e 0x339621886d9157a 0x213c2eb880d0be5 0x10c436c83e70c46)) (q (w 0x77c3e88435131a 0x1f1c2fa85c50c4e 0x2d2c04386b70eda 0x26404e809f0fbe) (w 0x12640b080c9018e 0x17c0328879053e 0x22ec0e7805b00c6 0x24b44ca89931172))))) (q (q (q (q (w 0x221c66741df9306 0x213c4ac880d09f2 0x10d421886d91266 0x225c5c485c50fa2) (w 0x264c055849919b2 0x106a055c76d125a 0x271c36c8641182a 0x22e440287fd0e8a)) (q (w 0x24a22fac92d1326 0x31d438989590766 0x22e407980f501f2 0xaac16f47c7925a) (w 0x89463c877306c2 0x1cf439d8c511382 0x106c3cb87c7021e 0x24b44c988b90f92))) (q (q (w 0x21e414f80aa844b 0x17d42e2822508fa 0x3392055c76d0d6e 0xc1430a42258c82) (w 0x3e438d83dd0316 0xc160db85d901ea 0x11da055c0ab12d1 0x19cc05383e10906)) (q (w 0x1b1c362821f108a 0x1bc4376864f0ca2 0x304a443c9951176 0x27043b382e314e6) (w 0x1cf439d8741136e 0x1f2420d87c7182a 0x29ce49689931172 0x256453983b11251)))) (q (q (q (w 0x61465a4a739876 0x106c5308c1504ee 0x336444b4c138fa2 0x11f4499887910ca) (w 0x171423c8c130762 0x2e24539836106c6 0x264c45c8c3b12b2 0x14c42c2858b125a)) (q (w 0x21962c08343110e 0x1f2420d87b50609 0xa7c0b08398860b 0x2ac432899e94e7) (w 0x25a42c2858b0b02 0xd0c44340ab99b6 0x2196298876d133e 0xcbc34c836105bd))) (q (q (w 0x190c2f289330976 0x271c4e086dd0db2 0x305439e873b145a 0x1ddc20d87c70f36) (w 0x24b44c988b90f92 0xf9c66789590d6e 0x3362197c627131a 0x24cc43c8897053e)) (q (w 0x11e419783b108fa 0x333c2fa89590b8a 0xf9c1bb82b70d6e 0xcbe4328627131a) (w 0x2cc3cc8079123d 0xb6431180970bae 0x6140f181af036a 0x1bd41b1877304ee))))))) (q (q (q (q (q (q (w 0x1e462640b386c2 0x6d438982ab0ee6 0xb8c60f82df0362 0x1e63b387390166) (w 0x2ce14f84991925 0x1cec3a089c100f1 0x1f1c39a8c150e7a 0x1f243bc841b0f2e)) (q (w 0x160449689931172 0x13c5a2407987ce 0x19ac345862508ee 0x2be448b88450906) (w 0xec4499889702ba 0x2cc43c8079085e 0x267c1a18c3b12b2 0x26341f38865065e))) (q (q (w 0x16140ef80ab0c4e 0x73c2c08cdb0b16 0x25a44c189951176 0x185203cc9470086) (w 0x17643138a8508c2 0x1945b240ab836e 0x320c38488790cba 0xcfc14a862706de)) (q (w 0x73c0e48a5f131a 0x111a0e4c9951176 0x19a45fa81df8cd2 0x26842d981c884ef) (w 0x251c02189691306 0x13e42568c728393 0x2a4465786d8865f 0x17043fe87fb138e)))) (q (q (q (w 0x24ba19fc6b70eda 0x194407086c50136 0x265437884d10dda 0xf84276409b9866) (w 0x30e404d855b108a 0x263419f899f0686 0x12b427c89f5065e 0x126414f805b1306)) (q (w 0x1dca04dc06510f2 0x1c64321836106c6 0x1be219fc6d90dfa 0x27ac34585f58cba) (w 0x1adc3b685c10ff6 0xd401b82d48e6b 0x193c10f83d3055e 0x1a34206866d0ca2))) (q (q (w 0x31a3bbc3e70d16 0x59c10f88450142 0x194432786c70d8a 0x150c37886ed112e) (w 0xa7c4ca88bb0a62 0x18543e183dc8143 0x1d145488c150156 0x6dc2ec88050ff6)) (q (w 0x202c40b86148f37 0x1f0c2ec87d107ba 0x3223e3c7d51922 0xa7c22b8161010e) (w 0x3222043c99f0686 0x1f1c60a873d145a 0x1e6c2df80870f8f 0x1ddc4c681b70142))))) (q (q (q (q (w 0x256439a899f0686 0x264c45c88bb0136 0x1e44c1892d132a 0x18c02d81c912d2) (w 0x1264021829f00be 0x21e4a3806510f2 0x13d406481470185 0x21141e984b30062)) (q (w 0x1a2c346866b0896 0x26341f3832f081a 0xa7c24c80870c4e 0x260c02d806510f2) (w 0x21e4b48043128e 0xcfa04dc76d0b81 0x27ac6548c11190e 0x1ff43fd8745138e))) (q (q (w 0x1adc3b6809b100a 0x26e49689931172 0x188c30f8265043d 0x1bb4328869d0d8e) (w 0x27fc18540a18de2 0x211410f8527055e 0x193c371866b0cda 0x22ec346868b0ca2)) (q (w 0x1baa19fc343132a 0x6bc36386250cfe 0xa5414481e9043e 0x11e42df473584de) (w 0x1d9c39a87ff067e 0x14c408887410e7e 0x265445d83e70142 0x32ac3cd47358686)))) (q (q (q (w 0x1db62e08741900a 0x267c39a898d10ca 0x25a449688b90136 0x11dc02787de8e6b) (w 0x193c33f88450c4a 0xabc18586eb0a4e 0x23f410f83890d8e 0x11e419f82950512)) (q (w 0x44439f87ff0b7e 0x267c1a180a10a62 0x189c4c683e70136 0x22ec0e780870e6a) (w 0x10c4b48983132a 0x21e0e48079128e 0x1cd6241848d1089 0x1b1c375864f1879))) (q (q (w 0xcfc14a8289043e 0xd0c05085210e6a 0x22ec1f3809b133e 0x14c43b6433f932a) (w 0x267c1a1864f0de2 0x26343138c3d0136 0x260c49688b9067e 0x10c4a38079010e)) (q (w 0x2112021c1c912d2 0x11241e7407994f6 0x1baa043c4d109a6 0x543e5409b8d8e) (w 0x193c36283f107da 0x229c37886ed0142 0x179436c41c9928a 0x28b44e384bb067f)))))) (q (q (q (q (q (w 0xe0c1e587a70d32 0x1adc1ae81e103b6 0x1dde60b89ae8edb 0x15041ae876d0046) (w 0x1b24566861e8edb 0x19a414b87030d3a 0x189c3e347d59436 0x116c2e047c7836e)) (q (w 0x1e6c2e287c70fff 0x1f544a088658c4e 0x18c2a0876d1296 0x22945dd806500be) (w 0x24544a288a71286 0x2b7c1348c088fab 0x307a443ccc30372 0x1c4c60a88fd9386))) (q (q (w 0x1f2a5b2c7c90836 0x303c57c800b0022 0x28346444b89928a 0x283602f806319d6) (w 0x189c3cd87c70b89 0x22245c488771282 0x2d94217853f141a 0x17c031858b0b0a)) (q (w 0x250c4528bbb00ca 0x2e22609c35d122a 0xd3c22b86f10c9e 0x150c29f888916ca) (w 0x229402f80630a62 0x30644da89151286 0x252c1ae8c13182f 0x24e43ea8949110e)))) (q (q (q (w 0x229c49f8043167a 0x307c67447d5928a 0x1ebc3928ca50706 0x304e1ae89af10c2) (w 0x252459e8c171271 0x16cc4a5835d1826 0x18c02187d50b02 0x250c45288ff00be)) (q (w 0x19b431247d5922a 0x30ce66b810e982f 0x1baa5b3cb670705 0x30ee10f8aed0ca2) (w 0x2bba626c5411251 0x446534c518d6e 0x31d600583ce98e7 0x1c0c648c69d0c41))) (q (q (w 0x1a7430f4c938cd2 0x19a405c8caf8e06 0x1c9440f4c939926 0x300a667c2dd196b) (w 0xd2c5ac8cd986e6 0x151c1928a3e99b7 0x2c4e589837e947f 0x33962c585850f2d)) (q (w 0x1c846168c8b03cd 0x9c42ca4c2d8e8a 0x322e4e182e28b2b 0x33a62c585850f91) (w 0x30b433288610df5 0x162c672841b1066 0x6146054c2d8b0a 0x1c9439089b70be2))))) (q (q (q (q (w 0x2b8c430885b0d2e 0x23f408747218dfa 0x24e247ec2930e26 0x33ae0218c0b967a) (w 0xc0440f83791781 0x1ad4110854117da 0x1c1c60189490cba 0xd541ad81b90e12)) (q (w 0x24544538943114a 0xb12180c1b70c4e 0x9ec3e3818b0766 0x17042e2845b19be) (w 0x1e6c44389490a82 0x6dc180872701f2 0x229464989410c4e 0x24544a288a71286))) (q (q (w 0x1afc1558ae2858b 0xec447e8ce90ede 0xc0639380f90766 0x30b2011c5410045) (w 0x1c9c53083050d7e 0x14fc49443058b16 0x9d41808c19060a 0x22944a189150b2a)) (q (w 0x2b22182c35d19be 0x1a4c35b86bf0662 0xc0449983050e42 0xadc2ca8cdf04ea) (w 0x3d448a8943114a 0xc161ae872701f2 0x16561d983b116c9 0x306439380f9189a)))) (q (q (q (w 0x72429889288e43 0x2abc65e41c98032 0x10bc5b2479b8cd6 0x22241a78b890392) (w 0x1c8449989490393 0x24544a188a50b2a 0x1f1e39380f91832 0x24cc1558c130661)) (q (w 0xc041bf82dd190e 0x9d43d787250e8a 0x1bfc66e886104e2 0x1f1c2c58ab108ba) (w 0xc1431389410f36 0xadc39380f301f2 0xd7448a8943114a 0x1892182c2c51296))) (q (q (w 0x26d2198c66b155e 0x8e1ae85410046 0x162c2ca89330391 0x72648a8943114a) (w 0x1e6e1a78a7b1711 0x22223e3c5431369 0x30640e487c70f36 0x333436e41c986ba)) (q (w 0x1eb44f589c71002 0x7641c187a50f4e 0x150435b80231596 0x250419881c91292) (w 0x6bc0db81b1036a 0xb144a5835d060a 0x8e4528943122a 0x311a0e4c7150ec1)))))))) (q (q (q (q (q (q (q (w 0x13d2162c99d002a 0x8c49f43058d46 0x1f5467588ff0086 0x1f5643086fe8047) (w 0x23f61c18a310b81 0x252444485b10f35 0x1e6c2a089b48f37 0x2aec2c0835d0f8e)) (q (w 0x28c61a78a7a8f37 0x8c675879b11fd 0x6dc61786148047 0x43a3cdc6270bb2) (w 0xe0a0f4c1e90f16 0x9a45a5478b9782 0x5845e88815174a 0x2ac62a085c0902b))) (q (q (w 0x14fc5b2c47d0b89 0x2e962a385c09713 0x304e14a8289043d 0x30b60be8179059d) (w 0xb4a617ccc306d1 0xba43564c478d42 0x8e0218023189b 0x32f627a86a30c45)) (q (w 0x33ae07380e9002d 0x2e82428c6b710a1 0xb7a5d0c3e107d2 0x1a4c676c7a51382) (w 0x33be1928a3f06fe 0x27d2678c0e10751 0x16c42764cf3895a 0xf4c2074cf587c2)))) (q (q (q (w 0x3846754cf794ea 0x1fe61ae87f899d7 0x177a584c73f1611 0xac20445df8c76) (w 0xf4c2044cf98822 0x1fe43d2838299f7 0x3842694cfd86ba 0x28be51784be99ff)) (q (w 0x238c1684d018b82 0x30d661a8a4291c7 0x1aaa681c65d17d9 0x10c0118d058a02) (w 0x341e25a83aa8047 0x285e2e08a170df1 0x1c12684c6b70df1 0xa2c42b821f06e2))) (q (q (w 0x19bc59f4d0b852e 0x193c2b689e69a1b 0x3446011893a9a1f 0x344e145809d0189) (w 0x345633883730e09 0x345e0738b5905a1 0x258a685cd0b0d15 0x1264685866910ca)) (q (w 0x18c02f806510e2 0x247445588ad12ce 0x9bc3c54d1992ca 0x335440281df0f5e) (w 0x16042da85ad0b82 0x321c432478b9926 0x2a1440f87451956 0x9bc13d868b0cba))))) (q (q (q (q (w 0x1d042e2847912ca 0x21962a088ab123a 0x2f04384881f1a05 0x21940db8cdf06aa) (w 0x258c3a085c10b02 0x346448e88ab0f16 0x1aac283894d0a82 0x25844818d110086)) (q (w 0xd6c3ed47418046 0x321c6088ca918be 0x271c1378383070a 0x1ff40ef87af0e8a) (w 0x16b42e08cd5100a 0x258c64985810b6a 0x25342a087410c4e 0x247445586ab0a0e))) (q (q (w 0x25844818d1112ca 0xb520efc0430046 0x4f426889d30d4e 0x115c66a474181ce) (w 0x135c20d84af0772 0x14c42a2853509a2 0x1b623c5c965123a 0x77c4b547db96b6)) (q (w 0xf9466a41df8046 0x22b425884af0756 0x189c557896290cb 0x14c42ae885119aa) (w 0xee41e0886509a2 0x21c424c84130822 0x2474455805b00ca 0x1adc51f888d12ca)))) (q (q (q (w 0x1e6c4b149d386ba 0x334402483dd0662 0x1de43cb84110f76 0x219401d84570906) (w 0xf04096880319aa 0x1d3425884af0772 0x14d43c584d109ae 0x247445585310a8a)) (q (w 0x160450b412d92ca 0x19ac04f866508ee 0x157466a8457155e 0x20bc18687410ade) (w 0x1c8c5a8849902b6 0x9ec138827510e2 0x22344b288ab039e 0x2b2c1ae86b7147e))) (q (q (w 0x1d064b0862712c6 0x179c53081b103c5 0x2c8c36c83230c82 0x271c3b286bd03d6) (w 0x1e943d387a913d6 0x2b2c42887410706 0x141c07389d3025a 0x259448e88ab0086)) (q (w 0x1adc51f888d1a22 0x8c481835d12c2 0x7641808928825b 0x78e1ae827104ea) (w 0x2c8c66681b10e41 0x27ac4e3880103d6 0xe0c3d287a70f5a 0x1db4565885103c6)))))) (q (q (q (q (q (w 0x78e1ae86b70a82 0x25b40f1812d1299 0x259448e88ab03be 0x8c4b0896b1206) (w 0x30541378b08825b 0x120c339841b0d16 0x194466a821f08ae 0x29c437886c70d8a)) (q (w 0x22341ae8a31069e 0x150c29f853312da 0x14c456b894d19a6 0x247445588ad12ce) (w 0x148c35441df92ca 0x33542ef82af140a 0x19bc3348c3b15da 0x1a34345864f0ce2))) (q (q (w 0x9bc13d88710932 0x78e36188ad12ce 0x2b7c1aa858111f9 0x148c66a45e7970e) (w 0xabc5028c350d52 0x19a461d8aed0bbe 0x78c2f386710cde 0x78e45689670d86)) (q (w 0xabc66a86731875 0x325416a86e30abe 0xd3c32788ad12ce 0x3745f488028a47) (w 0x56c62481ab0a46 0x1652291c6510932 0x28344998301036a 0x148c44687c70b16)))) (q (q (q (w 0x21c424c868d0d16 0x9bc13d827104ea 0x259448e88ab039e 0x25341ae8c1912c2) (w 0x77c0f1896d15ae 0x240c0218d11025a 0x7542f943018046 0x12ec34c86950796)) (q (w 0x33a42ca880b086a 0x17042e287130b16 0x200460f8c871952 0x270451689b70e7e) (w 0x1e943d387a90f5a 0xd7460c83010706 0x2b5c4a681e312da 0x2474455804303be))) (q (q (w 0x8c481896112ca 0x10c626812d1a22 0x10e12683828047 0x170a096c44b079d) (w 0x1141ee41df88c6 0x204454584ba83c7 0x190411285ed0d22 0xec44d942258862)) (q (w 0xc064e38a2d0c82 0x442231c7ff0b89 0x6f416e452380c2 0x6fc170459586b6) (w 0x1dcc3b787190526 0x117422c86108bcf 0x9406241df83be 0x9e41c24025818e))))) (q (q (q (q (w 0xf640df8614818b 0x11762d484ec87b3 0x1882390c3b30989 0x1876379861f0c3a) (w 0x15e23a0c31f0db5 0x174a2bcc57f0842 0x216a2bfc5a50902 0x11b41fb47658f32)) (q (w 0x1e2e2b184d68edb 0x1b143cdc6490dd1 0x202e3348bf48fff 0x1a32408c64b0c01) (w 0x1a4426f48518c96 0x170450a84de90cb 0xe5433f8a4291fb 0x26ce5c3867117fa))) (q (q (w 0x23f24e9c6510de1 0x28565778a0d8d22 0x2abe38687b3076d 0x3224e4c9c90dc1) (w 0x12bc26a4acb8106 0x19340d185fa96b7 0x187c05c86209783 0x30562ee85fa8173)) (q (w 0x232261ac5dd0bf1 0x30bc4d94cab8a02 0x33362b88a049367 0x2c042e04cd38692) (w 0x337e2ee80b89603 0x1ac2514ca290c29 0x97c19a4d038a02 0x5741b783970e12)))) (q (q (q (w 0x44c0954d1196be 0x140c1df84ce8227 0x346e2b186f09a33 0x1bea68ec4950d19) (w 0x16044d84baf975e 0x2fae0718bea9a3f 0x160c690c4a711f9 0x31f41c24d238a6a)) (q (w 0x174a692c32318fb 0x34a627e8d27892a 0x146628b8519097d 0x2952695c0fd09c1) (w 0x17743544a5585ce 0x34be65987869a5b 0x34ce18e8d31857e 0x42a69ac6b70f31))) (q (q (w 0xd42684d378e8a 0x249c0854d39899e 0x2d4269dc543124f 0x1d144ea4d3d8a9a) (w 0x35062a184c49a7f 0x350e2c4835d13b9 0x1c226a2ca7d057d 0x13f42e54d478ce2)) (q (w 0xf0426b4d49892a 0x126c2e84d4b81ca 0x353e1f1861e9a9b 0xa9469a4d518cea) (w 0x19bc2d187089a6b 0x355611f81a69aa7 0x13526abc3490dd9 0xefc26945f78bee))))))) (q (q (q (q (q (q (w 0x356e2d387089ab3 0x357633785b50e11 0x193c67dccf919f5 0x357e68e849509fa) (w 0x195c36183470dd5 0x358e42687ec9ac3 0x34525a9cb531025 0xdcc5de4d658d86)) (q (w 0x1da44094d678d86 0x24626b5c2c11ad3 0x1dfc15f491989d6 0xba41684d6d9072) (w 0x35c63cc878c9adf 0xdfc3d38a2d1a81 0xa741014d7386ba 0x31ae63584d09aeb))) (q (q (w 0x2922676cced06fd 0xa943cc4a498d6e 0x35e60b585d09aef 0x1aaa6b5c1891ad5) (w 0x58c2e94d7b89fe 0x2fbe0828bee9afb 0x35fe276805509dd 0xfbe08283ef09e5)) (q (w 0x13d26c0c31f1375 0x12442ea4d83820a 0x361e0af85ce9b0b 0x36261cf83a30981) (w 0x18726c5c6690c39 0xb1c2fd4d8d8d3a 0x1e626c8c6eb1b1f 0x1c945634d938d6a)))) (q (q (q (w 0x3f40874d95903e 0x36663bd827c9b2f 0x366e25684f91871 0x104a6cec32b057d) (w 0x1a7c3764d9f8906 0x368e33f83989b43 0x29126d2c0a502ad 0x71c5d94da78b42)) (q (w 0x122c2e64da987e2 0x36b62d385d09b57 0x172a6d7c34314a9 0x12c42684db18b3e) (w 0x26e324809a9b67 0x17f26dac25d0d11 0x16942e64db78bba 0x2a562cb8a949b73))) (q (q (w 0x1c226ddcd450981 0x1ba26dec46708d2 0xf9c3124dbf8d3e 0x370e1ae82de9b83) (w 0x35fa6bec5a71af9 0x1c943ea4dc58966 0x286650c86fe8fab 0x24626e3c6c317b1)) (q (w 0x24741d086ab0a0e 0x21406449199a0a 0x2f626e5c4931b93 0x24526e6c6c3069e) (w 0x120c34549199232 0x1a3423486849b9f 0x246648c892c9ba3 0xf8424183bf0811))))) (q (q (q (q (w 0x375633986849ba7 0x13ba6ebc3f509d9 0x1a8c2fc4dd98966 0x17f46aa85f89bb7) (w 0x1b0c3cd4d558d46 0x17b42988ca09bbb 0x32862b184ce8bdb 0x17f265fc5a3197d)) (q (w 0xc7c1bf44cb8996 0x33e422583d29bbf 0x121c6864de18812 0x277c1704d0d883a) (w 0x2c00a87cc9bc7 0x2a726f2c9570022 0x215c5ac8a9d86e2 0x379e14b828b043e))) (q (q (w 0x13cc27783f11a0d 0x15a404281349a0f 0x67415782ce9bd3 0x29461408a509bd7) (w 0x104c237804b07ed 0x145c20d4ded8812 0xd8c530443f887e 0x14143554def86c2)) (q (w 0x150435b89cc9be3 0x37d601b81a69be7 0x1a742fd85f90476 0x37de3248a5b0dd2) (w 0x37e6102825b0401 0x285a5f9c48517e5 0x339a6fdc5410d6e 0x1c72673c21f15fe)))) (q (q (q (w 0x2a5238ec4b101c2 0xb7a54ac5570966 0x26fc4e080fd13be 0x904181821e9bfb) (w 0x7ea6ffc6ed0dd2 0x11720fdc033004e 0xcac560445d8966 0xca436e4ac18d6e)) (q (w 0x380e2b08a409c03 0x1e42702c45907bd 0x38261708e079966 0x150447e4e0b81fa) (w 0x383e2988bb89c1b 0x38462a3832515dd 0x42a709c3d509c5 0x9ec5b34cd799ae))) (q (q (w 0x13e46794b6780ca 0x28f651e84de99e7 0x44270ac5dd193d 0x193c5214e1780ca) (w 0x386e3248c149c33 0xb8270ec6a705a5 0x2d0c26f4e1f81fa 0x388607e84e29687)) (q (w 0x5ce0ba81731c15 0x22940b98d051155 0x12b427c8d5882e7 0x22963348b8682eb) (w 0x1bea0b9c1731171 0x1a7c27a48ab95c2 0x1adc2c486f89173 0x388e2a089e89c17)))))) (q (q (q (q (q (w 0x13d260bc1c5182d 0xccc6f54e2581e6 0xefc26a4e2785ce 0x38ae17686b29c53) (w 0x381a6e7c66f1b9d 0x19c45fe4e2d81fa 0x125428185d49c5f 0x38ce53e84be9c63)) (q (w 0x19ea5b7c54116dd 0x38d6342868d08d2 0x1a3271bc0370799 0x29ea71cc64f0922) (w 0x125c6244e3b8692 0xe940bb4e3d82d2 0xe9627e8da682ef 0x320a420c5031081))) (q (q (w 0x5a46f44c83853e 0x374e27c8dd29b4f 0x20da21fc62f087d 0x140c41e48378ab6) (w 0xc062a48300907b 0x2c6a686c4291a19 0x15241124b1b89f2 0x3bc00380f0844b)) (q (w 0x3be3138a84800f 0x31fa078c42304ed 0x10cc64242778a92 0x23640398878950b) (w 0x2364035892e98ff 0x11242268138990b 0x14cc29f841a9bd3 0x325434f85f69c7f)))) (q (q (q (w 0xd3c2b886ed0de2 0x5463945f781ce 0x100c345867318e7 0x112c0d583cf03ea) (w 0x1354168821f006e 0x1b140bc823f09a2 0x18f434f86a10d8e 0xd3c5388c950de2)) (q (w 0x79201bc57101ce 0x189c12682570392 0x1d8a0e4c0ef036e 0x9360c482a50a3e) (w 0xed435c84a50f89 0x7c21d86470e32 0x204c2f885ef1146 0x79c0f280410f12))) (q (q (w 0x1c5c3dc8829049a 0x185405589190ee6 0x7242ec81b70c4e 0x3bc3188189054a) (w 0x12ac3e241c982e6 0x247c3e244ab8d82 0x31c43d886bb076a 0x1ee60b9843b0f92)) (q (w 0x1f1438684a31235 0x7243dc86c10956 0x17c42f7843b0452 0x2ac48c87891026) (w 0x1040f280ef0c62 0x6dc313861503ce 0x20e2255c1730bb2 0x63c160417782ee))))) (q (q (q (w 0x1e260b98aae8d83 0xb0a3dcc2970d19 0x14c418684bf14fa 0x244a409c6e90dd6) (w 0x22842c08589110e 0x3f45dc4829921a 0x13a627489b09237 0x3f428489051052)) (q (w 0x20a650185011206 0x2abe362855f14e1 0x20a6355882911fd 0x19245ec869d0bf5) (w 0x390622586f098e3 0x378e4e089bf1bc5 0x280c3554e438612 0x17c2723c4b91c8b))) (w 0x143a6b4c2c11ad2 0x39262e785d1092a 0x1a6436e8b6b1755 0xb6b8d26)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(3,116560313417877),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(17,1026920227353051177),(18,7674638256168252850309),(27,1139536064345972893),(33,886461786031288140784655122479),(60,9335169513865214394525),(67,68916741670855888258367620),(73,1067447680156934276),(77,139103590383803),(80,76473192207304264861057186),(84,113260906021007),(85,1612345298226110505),(89,76473192072181431961665681),(92,1121527164602957921),(93,229254349103186),(98,1441187618913361937),(102,1531274456545288211),(108,1720444882952634419),(119,1612349146651205673),(120,1148544912331382946),(132,414377900465373192),(137,1279107512498880541),(138,1270064574820999191),(143,9224371956933029240979),(150,1067478469435760772),(184,3456788386828941772213592664506104151971774468),(185,35),(186,1031442526463664276),(187,124836643967869845626306610),(200,10773132750418941878276),(201,10773348923201055662084),(211,810742502202318980),(212,16711688361),(213,1026915284316102788),(214,1026919682362613892),(217,17614360195764927671581866039235985412),(220,140204712902846),(224,10847144907794660253702),(228,108202661339683947062591529),(229,126455112851590),(230,126455515504774),(239,108211847831768195333365839),(241,1468220762757849127),(244,3837138962656239206408),(245,14093884496543492988990),(253,6789194545579406041221),(262,311992928795602618697247981602),(274,37782769240641937435402317),(284,76473192157747075364536482),(294,163284255154217),(296,170427658133519),(300,128452426897000134244352014),(315,15385147564608570695757),(319,262462633281657466569179283472),(323,1116998822943662096),(329,1787965338231693316),(346,102266662445202),(348,3579082725450198794288),(349,27807507699143586621923340),(354,1144034165945630846),(383,155039394127890),(384,1878069770868924493),(386,1022439175633813654),(387,76774980764684476340158606),(388,3375126),(407,1040453574143418569),(408,127007485902934),(410,8633945525139679756445),(415,114852565098905084663398469),(436,9408893426020367302818),(466,123709488177287),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,1459212463857246212),(475,1459221259950268420),(485,571992890159792166),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(492,13208337187768711634951),(494,1468220762757849094),(495,1468229558850871302),(503,999917878962151559),(505,963883583378350214),(506,1035941177416278150),(507,1035945575865442438),(512,9150557956290641444996),(525,15053020595190753755202),(527,923326993851793540),(530,932334193106534532),(533,986377388634980484),(534,119860593524899),(543,15053034108739421585474),(547,15973589168),(558,1148538315999994054),(561,193520556802127),(570,131401304367238),(597,7261835529744121292993717613133828),(606,1531274456680013892),(609,1017933926738911410),(613,8449626718586067517589),(626,136903493492920),(628,51682885672982),(629,5839167558),(652,186923352809557),(655,229251731570724),(657,18790621189),(661,9371954918370892693659),(662,2793753),(700,1135030266232471708),(703,1013428677307343008),(714,1396172513696170031),(731,1031448573777617060),(749,756685010740740136),(751,15436906723),(755,421967749342159459622477478531063248732164),(757,2988723844902211919876),(758,881489781753121847771413585988),(762,1720506457818873950),(763,1139536614101786781),(767,1139536614974324900),(781,109413085282471),(782,1148554810150936802),(802,1639370194458083372),(803,1639378441399271473),(810,1139536614974398660),(812,170427859386390),(813,1135037413527748780),(818,1648378493358686254),(819,1648386740299874350),(829,1144045712428351662),(845,1927607717301207090),(862,1720444883154198590),(864,1387164214124494853),(871,9298230998519090905260),(875,11806479217057159716926),(902,14351864145614343290884),(903,23018520584),(904,14020088513049064480837),(905,14647012050793696116740),(906,227053312294950),(907,14352044302795457003554),(908,14942159955973048942596),(909,15089733908562725355524),(910,959366236768223379),(911,1878069770264739893),(912,1531279404817883141),(913,14499618255385133416482),(914,3547447),(915,34087410778120),(916,2810165),(920,3318029),(921,1720444884026376251),(922,136354073288905),(923,3350799),(924,3481873),(927,3449113),(928,14020088513050138124341),(929,3514649),(930,3547417),(933,3318043),(934,3350811),(936,3416349),(938,3514653),(939,3547421),(941,3252517),(946,1724945734069534770),(947,3481897),(948,3547445),(949,124825649438156246720233486),(950,1035950524204638342),(951,14610298719827390726178),(952,126035017979635242799349786),(953,14905446625006743552034),(954,15089914065743839068194),(955,4686035998008270356542),(956,14499618272979467206722),(960,3579091736498750930966),(961,186923151433779),(964,30225949706249592599789572),(965,9335065929974743072916),(967,3449143),(969,3210102802481169088534),(970,14794766178158820032578),(971,14942340130748496445506),(972,1878068121400131634),(973,139105000005852),(974,140204712902849),(976,4624934147632914851794182187778205),(977,1026900988382969956),(983,3547457),(984,3252549),(986,3252551),(987,3285317),(988,129756332138641),(990,3252585),(991,3285319),(992,3318087),(994,1945622115810689074),(995,4685909895568832315421),(996,14610298737421724516418),(997,109960961769604),(998,954843394345042004),(999,864771401797632064),(1000,32039854998555396720312336),(1002,1400689310483333182),(1004,2941269),(1005,1265580222956011612),(1007,95668787273862),(1009,8302025743849005645984),(1011,3449175),(1013,257522661221316976362240917526),(1018,1134987379439861884),(1019,1143994578694602878),(1020,1860056471401144342),(1023,139103590645979),(1024,3514721),(1025,963850593599782998),(1027,1035908187637710950),(1029,9408893446911222489250),(1030,3449189),(1031,3481957),(1032,125907840303268),(1033,76473782525558396882952228),(1034,8633945522391370449041),(1036,3449191),(1037,3481959),(1041,1008886589873487968),(1044,1139547607808778304),(1048,810728206269186100),(1050,1837529677708247086),(1051,1139531116745236680),(1052,1860053722890649650),(1053,107605761626497342771732521),(1054,76472860084835697019748486),(1055,51177427936563469212387987541813641222),(1056,1031448024021803144),(1057,125909249663177),(1058,136354073264332),(1059,8449622214435878797445),(1061,7674624745369370738828),(1062,238048428572694),(1064,125908041703600),(1067,1148555905367113890),(1068,210560637878294),(1074,1540298698834763798),(1083,127008023109777),(1086,1711498158918287452),(1087,9408893443614701092999),(1091,9408979016955356160162),(1105,3969674219586581375372662935562599130225475618),(1106,140204712976574),(1109,1400689311288770622),(1112,1013431976714764495),(1115,1148541614803321039),(1116,1130525566690705558),(1123,4685896380921659506710),(1137,846777897163571333),(1150,3579091739247999860758),(1163,5132029054578151165235470724776096),(1164,67),(1165,51683221233749),(1167,2150145892881844370974053398265860),(1169,436895898468384797),(1171,50583239688214),(1172,50583239688200),(1175,136349240836228),(1177,436895897662758920),(1179,1148548762098712766),(1234,12618036870511105556559),(1235,2892057),(1236,53332622934038),(1237,563003286044188694),(1238,6936804533563372576901),(1239,1720444885033271358),(1240,1540282755446382614),(1241,77078356106882334946926754),(1242,4685909895569302265918),(1243,3416421),(1244,1265563178176659478),(1245,20670021685),(1246,9408812373322977894598),(1247,3383639),(1248,3383607),(1249,2547993),(1250,4161183766),(1251,3416445),(1252,4612172460519632535612),(1253,37783433354953239219109968),(1254,4612235516962065334364),(1255,4612235513113774637133),(1256,1878047778421571637),(1257,139102986404013),(1258,2293847),(1259,140203706269907),(1260,76472970796818191319736488),(1261,1589840493758890006),(1262,1544804497485185046),(1263,1540282755446104086),(1264,1130524467246309524),(1265,9335115471769868869780),(1266,170428463489046),(1267,140204713017564),(1268,186923151450197),(1269,3383679),(1270,3137917),(1271,6936791011218812985484),(1272,1013428127551529110),(1273,7969952822025367224453),(1274,7969952822025367494789),(1275,1387144422915194909),(1276,1387154319325175837),(1277,126456656355462),(1278,1067452076055625780),(1279,1053948428495978658),(1280,119309091897396),(1281,119309897203776),(1282,140204712886460),(1283,188572418875474),(1284,136350247157824),(1285,2531613),(1286,4538335942979625869334),(1287,9408695258289840373902),(1288,12950091770787864870978),(1289,1148557007965921461),(1290,37782510954696409709248534),(1291,4686022494356415168604),(1292,4685968444013859700798),(1293,9408893446913168605346),(1294,15034155104),(1295,3449141),(1296,1148536666665402518),(1297,64987179143083960426365063),(1298,140204511576257),(1299,140204511518913),(1300,12654934865557425012774),(1301,2548021),(1302,3416405),(1303,194069977014354),(1304,139101979713693),(1305,292768064666509362),(1306,1391648023146627120),(1307,1040449725718405270),(1308,3449173),(1309,27808430166961558508511244),(1310,115465033918161135642271766),(1311,4612235510912603635741),(1312,8117540287063797637321),(1313,140204713017532),(1314,999917878962102407),(1315,1148536666665328775),(1316,1720444885033271361),(1317,3137857),(1318,292768063861080086),(1319,176475643224100),(1320,8633945523490613698722),(1321,8117540287063462060180),(1322,869298094323605664),(1323,562996686222671901),(1324,20669964324),(1325,139103590645948),(1326,139104060145843),(1327,9408893441963420123298),(1328,2150158270771006118241827568320546),(1329,9408915966558156980386),(1330,1148549309102653602),(1331,846777897163399315),(1332,869299194305118377),(1333,7933005284632488460420),(1334,1139548159443738805),(1335,3579051193653321220108),(1336,1139548159443640477),(1337,106115624304785),(1338,972890232944377992),(1339,64079746868077093224218708),(1340,3416373),(1341,139101979771037),(1342,2793781),(1343,3136315825087020679204),(1344,12581165904211053658180),(1345,31435797993682746101760036),(1346,114861087508177387602452557),(1347,972895731106521223),(1348,210560839303216),(1349,3514709),(1350,16711590057),(1351,869295894495002760),(1352,3383655),(1353,139104194699472),(1354,1139534415481462938),(1355,9335065933273479381197),(1356,2793494),(1357,828761849185280148),(1358,9408965480865357799581),(1359,8523301086745796616327),(1360,1139548159779184797),(1361,1144045712428294318),(1362,130855844028613),(1363,869299194036560032),(1364,139102180974761),(1365,10478313637150787346444),(1366,869295894495019144),(1367,139102919237789),(1368,1585335794821480533),(1369,170978420703292),(1370,227052506890262),(1371,3121461),(1372,4612235510911798231069),(1373,122609976541310),(1374,3121509),(1375,1391681012522254396),(1376,14020097521897922011165),(1377,1017935026519163058),(1378,7969952819276588228756),(1379,1396185707835703334),(1380,571992890830897190),(1381,62870636653085369849487496),(1382,1071976571437711533),(1383,11843278096073809510408),(1384,170430946590758),(1385,1445724208050700348),(1386,972894631259349128),(1387,16711852233),(1388,169330361204789),(1389,274854729019115366590001463342),(1390,1724930340168548422),(1391,140204713033950),(1392,3137847),(1393,4686022485557972975654),(1394,170437120409622),(1395,4612235504316674703389),(1396,2150158270771006118228631549427716),(1397,4612235516961729716306),(1398,9335106447525834768546),(1399,4612235510914550038588),(1400,4612235510914415722556),(1401,169328817643556),(1402,262473514794756239832709087236),(1403,12618144956902162448454),(1404,139102919516317),(1405,175930383802416),(1406,170428463489062),(1407,9335106447525364908189),(1408,4686022487209388245054),(1409,102767402561894836414881874),(1410,3514711),(1411,1400667318371532822),(1412,154485746286640),(1413,1720513054888411198),(1414,226505905651804),(1415,188572754493532),(1416,3579091739247999860806),(1417,4612235516959917588540),(1418,4686035998007800537158),(1419,1139534965237235890),(1420,1531277205324840989),(1421,9408956488511255027847),(1422,1855551773201891413),(1423,154487894016080),(1424,1139536614974136484),(1425,1711437685778513980),(1426,8191210155471317213334),(1427,169881056804944),(1428,12618969110135271899158),(1429,940942028867007175288410374204),(1430,125909249663140),(1431,235299649404950),(1432,125909249663172),(1433,187473242865756),(1434,4612235516959917514800),(1435,15973613741),(1436,1031448573777313925),(1437,16711950537),(1438,16711868629),(1439,9298230998519091167436),(1440,50583239802902),(1441,3468379744108309430294),(1442,101716705206406),(1443,136904298799288),(1444,14021056788618216644668),(1445,8633945525140149616802),(1446,423386198426689574),(1447,292766964349321224),(1448,572025878327337020),(1449,13171443669380897226788),(1450,8117414157133615890579),(1451,1927609366165815349),(1452,8633927506343123763357),(1453,990912328840544404),(1454,71939794139192806723879056),(1455,8633945522391034904733),(1456,193528073035868),(1457,1711436584052219964),(1458,1585320401323008017),(1459,35738288988177),(1460,153934379532305),(1461,4612100396326377119773),(1462,69219341839917903522791509),(1463,563003285440004149),(1464,563000536660975669),(1465,140203706245310),(1466,9224371956933029675165),(1467,1148538865957093533),(1468,2293897),(1469,139103590695076),(1470,2531609),(1471,1441220604597878813),(1472,8449599696438547349637),(1473,2629654),(1474,50583374045206),(1475,140204713033918),(1476,1585320400853245969),(1477,9371909852130196578344),(1478,140203706269883),(1479,8117553784115428565140),(1480,1013431976379195542),(1481,311992929939422362203222278210),(1482,1441187618913329169),(1483,869295895300382880),(1484,35738154827798),(1485,170978085085234),(1486,140204511707361),(1487,1441220604597764125),(1488,579421832775745762476176982148),(1489,8523404687681584226503),(1490,1585335794821480477),(1491,1139511872942645421),(1492,7674638264415596716168),(1493,1531292598487629853),(1494,22884302856),(1495,1616862093402554430),(1496,136904298897592),(1497,127008962560166),(1498,8302007728900404797638),(1499,1013430327178879174),(1500,423388948346871830),(1501,109960826789897),(1502,140204511600830),(1503,8302025743848334500000),(1504,125909249466541),(1505,1013428677844271264),(1506,2576140873485644109582156943425570),(1507,886468435123296013548869959702),(1508,1013428676904648840),(1509,12581242475300793319484),(1510,8633945524590595031200),(1511,8302007725051778171037),(1512,8633945524590595031185),(1513,127008760193063),(1514,9224227824150620029085),(1515,8117414171977224265876),(1516,139105000005820),(1517,1035945576267300947),(1518,1535796200598241372),(1519,140203706310846),(1520,1022420481855627428),(1521,140204511650014),(1522,1022418282630906004),(1523,130856984846512),(1524,7674750854956036792455),(1525,8449437547608159789189),(1526,13208364209916567396390),(1527,9408852906269715611783),(1528,66497856797758229383905413),(1529,8781650092015966797969),(1530,9408911462958999412898),(1531,238048629997628),(1532,6494006103054195196039),(1533,70730462351584870983368866),(1534,9335106449725394895010),(1535,130857387729094),(1536,1720444885033402430),(1537,1148539963522252962),(1538,1135017067729657917),(1539,1396256087116570646),(1540,9408893441962145054882),(1541,136903627702356),(1542,968371786755506323),(1543,118209647976595),(1544,2293779),(1545,1053948428160475298),(1546,129757876101284),(1547,127006881996969),(1548,572010485097603134),(1549,1585336894333083733),(1550,170428463235091),(1551,20804255763),(1552,9408956492909435797708),(1553,170429872848918),(1554,139102986404027),(1555,9150400298414154760324),(1556,140204712845505),(1557,864779643436367888),(1558,103366442524835),(1559,77078356106882335416688802),(1560,8117540287063797440669),(1561,292768064666255368),(1562,129757876101316),(1563,9408812373322977894601),(1564,9335025395928628043977),(1565,76473782516606729610182818),(1566,136354408882380),(1567,981897982156210240),(1568,1720545490481061935),(1569,999917878962176023),(1570,1396143375027191815),(1571,1130504673687797908),(1572,62871559003799854209179781),(1573,1148524020469465248),(1574,16711688373),(1575,140203706269889),(1576,4686035998008270356540),(1577,1585335794821406800),(1578,117268165960611931365933084),(1579,208915598762076),(1580,990910129817329812),(1581,8117535783463566090397),(1582,4686022485558174400572),(1583,1711436584052072507),(1584,1711436584052023325),(1585,74961075566961964667256977),(1586,53332622835720),(1587,136353871487108),(1588,1720444884831576111),(1589,623989487689483388551901184148),(1590,114361021358189),(1591,1148524020469465245),(1592,139103590383780),(1593,8634058124478226407589),(1594,70730573144651400432124101),(1595,631416522539831549666054766754),(1596,170427591024662),(1597,1531274456948449348),(1598,114859759342597481028878381),(1599,1117003217700716560),(1600,1148547662855405744),(1601,140200686092433),(1602,9150490364358582894632),(1603,18790817797),(1604,6896281739058667973788144832135172),(1605,154485544763414),(1606,140203236393136),(1607,13134568226422474448964),(1608,138004683088038),(1609,1148554809681100897),(1610,9335043396581295685780),(1611,210015244607582),(1612,107598235323386772811522116),(1613,140203236507838),(1614,1071983720075550921),(1615,1148544913740849353),(1616,9335065929974743187652),(1617,14094897809210108289103),(1618,1441221708136063035),(1619,108312969494662),(1620,18790817799),(1621,1121515618656649256),(1622,1148555359436914878),(1623,1148548762367148230),(1624,11437206528223762104329),(1625,3514390),(1626,2941239),(1627,468400752277356552),(1628,140203236311206),(1629,564564738657323847749649629316),(1630,8523395679381877997718),(1631,140204712927439),(1632,140204712624301),(1633,140204712566957),(1634,932341890627543180),(1635,9408839382824637448349),(1636,269902968788186869195566759980),(1637,14020462341507165143132),(1638,1148557007496118429),(1639,197366498344998),(1640,122105418783587037975224354),(1641,1148557007496159389),(1642,981902380337037398),(1643,35738289143830),(1644,1148539962515620002),(1645,77077655076562139230781597),(1646,4685968442362645954608),(1647,1121527164602982497),(1648,1139547059999326365),(1649,29058473989),(1650,122408425186410819356295234),(1651,626468995135826796303411855517),(1652,119688342092277903713206338),(1653,959366236432547868),(1654,292768064666484758),(1655,4612122903329531731990),(1656,64382642513860942950875268),(1657,968391031363379333),(1658,972895731106570441),(1659,68916741666347340694356100),(1660,972891882211819653),(1661,68916741666351189388239046),(1662,572008834085027862),(1663,7969952822025031950483),(1664,436900847076155474),(1665,136903627710648),(1666,16711868617),(1667,69823657410009289765077124),(1668,1720444885033402462),(1669,9408911462960005922961),(1670,1148556458747240655),(1671,140204712829133),(1672,77077655076564338455363741),(1673,936844940499099788),(1674,17114808495),(1675,579420320474669516182225436829),(1676,8449622216635707965641),(1677,1139540463198052540),(1678,129757473218736),(1679,1540353673946374166),(1680,3579091739248268337174),(1681,563003285842878486),(1682,14020966716625669070893),(1683,1013431976446206112),(1684,1013431976379097248),(1685,188022327492678),(1686,1126026915805282482),(1687,2531350),(1688,32988906012694),(1689,292763116192899094),(1690,15385156583352496177205),(1691,3547158),(1692,990910679573217413),(1693,436895897662758934),(1694,4686035991409254170653),(1695,3547223),(1696,1531277205324726301),(1697,12655038445049581412374),(1698,187470759501874),(1699,140202632265903),(1700,1013431976714756297),(1701,8117540287063193264261),(1702,1013431976714305681),(1703,1071983720075485385),(1704,1148544913740783817),(1705,140202833731774),(1706,8449559153044570308740),(1707,1139548159443738781),(1708,8449581680390569533588),(1709,140203706294462),(1710,17114456254),(1711,626466576952123676612821041328),(1712,1148557008569901229),(1713,188570405322774),(1714,17114833071),(1715,140204712927407),(1716,31435797993673398306619428),(1717,1607840595865649193),(1718,4501446951832616607794),(1719,9187347846801680384148),(1720,1400686560898859058),(1721,38386973823958132034338845),(1722,828755251309977736),(1723,1878068121400131637),(1724,8302034753246813757597),(1725,16711950551),(1726,1148541614534819985),(1727,999917878962176135),(1728,169333179818037),(1729,999917328870719623),(1730,1013430876934611104),(1731,1013431976714764445),(1732,22817710147),(1733,140204444541154),(1734,1148555910400819431),(1735,8707894651363075236021),(1736,76473782525637571384910005),(1737,1878139039900123186),(1738,1616862089576857638),(1739,18791194632),(1740,14314894102872073764880),(1741,1139528917520589001),(1742,1387177408264028189),(1743,972891332455989384),(1744,139102986592444),(1745,8818611126460476784800),(1746,8191286718314249896071),(1747,8301958157414907936913),(1748,1040457422433755271),(1749,68010268698602297154412704),(1750,1148541614803255456),(1751,1139516820744904864),(1752,9408852908468806017232),(1753,990910679572709523),(1754,1071986467646464175),(1755,127008962543780),(1756,8302025743848535875744),(1757,3136315825087490465842),(1758,140201759989950),(1759,139104060408019),(1760,1071983719337238694),(1761,1396185707835703318),(1762,999919528296767623),(1763,140204712960188),(1764,62871706577752443885592712),(1765,7563957791726800871560),(1766,1148557008569802909),(1767,140201625723056),(1768,15839387824),(1769,1031442526463713481),(1770,129756265054383),(1771,569519521424225367597751271558),(1772,999919528296767638),(1773,129757741736132),(1774,140204712960220),(1775,1441220604597878837),(1776,71637267500358471861739718),(1777,1860038328989302806),(1778,981901280825409620),(1779,77077654891907956163715217),(1780,7564052382712339865754),(1781,8449455565305607004329),(1782,72241804197143180798927044),(1783,2576128490155799620174094440693794),(1784,16711950549),(1785,4686036004055785652309),(1786,887308094182588581),(1787,1139536614571540648),(1788,828758550046343304),(1789,4686036005155297280085),(1790,227055460081726),(1791,76473782516625421978943650),(1792,14020088513049064284205),(1793,8302007727800893153481),(1794,1468229559052197894),(1795,2547734),(1796,3355754518),(1797,14093884498193632993367),(1798,37782510954693660796141590),(1799,995347200534552598),(1800,4612235510914549817373),(1801,1540340480276619286),(1802,1148544913942175945),(1803,18790817809),(1804,140204712763580),(1805,139103724937380),(1806,950360688592978068),(1807,170430141186086),(1808,188022797295686),(1809,1531292599292977237),(1810,999917328870719511),(1811,1031430430090764457),(1812,8449599694789079015572),(1813,136903694753961),(1814,2547799),(1815,77078356129422873676193954),(1816,1013430876733251744),(1817,169880721203282),(1818,1144044063160664238),(1819,954875284611965093),(1820,139103322087600),(1821,139101979811997),(1822,8301940153461960220805),(1823,123314344747336099095494722),(1824,1139531665762721980),(1825,51682885287958),(1826,136902083248192),(1827,136903493419072),(1828,74961702850860256048349344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe617b82f905b9 0x1bc2568cad10c25 0x172a1a6c651069a 0x2ba2725c4950a06) (w 0x26c426e80f707ae 0x1fc42c94ae982e6 0x24d44cd87f18ef2 0x33c60748cf0926b)) (q (w 0x33c426a83fb09a1 0x393625984f499e3 0x393e07f82ad05c1 0x28b42a487110975) (w 0x11440484e51938e 0x1c2a048c4c70072 0x15a42e84e538cee 0xdbc5de4e558922))) (q (q (w 0x11c02584f29caf 0x396e1f38bb69cb3 0xf7a72ec16302a1 0x163c53047c38f86) (w 0xafa72fc1730b1a 0x1a8c26a4e61854e 0x170c21985c09cc7 0x2f160b98bc48867)) (q (w 0x6ca41fc173107d 0x5cc45141b382e6 0x1c360b9870c9147 0x247a001c1730005) (w 0x5cc38d491f82e6 0x1c4e0b987128e37 0x1dca38cc1730e31 0x5cc3ba477382e6)))) (q (q (q (w 0x1dbe0b9876e8eeb 0x1c8a38bc1730e2d 0x5cc644472382e6 0x29860b98a609913) (w 0x9fa668c17319a1 0x5cc106427f82e6 0xa4e0b98292841b 0x37ba2f3c1730bcd)) (q (w 0x1d7c0e0417382e6 0x9e45304def8e32 0x6244664e658fa2 0x19ec3434e6792c2) (w 0x2fde5fb88609cd3 0x8fe11f82350d0d 0x19e033870d0e55 0x208a395c0fd09d1))) (q (q (w 0x25d400a800b0022 0x193c24686829cd7 0x39be38d841a9cdb 0xdfc1c2835719a1) (w 0xb8434b86129ce3 0x39d63928e739522 0xd8c455c8ab15f9 0x1a3273bc1bd0cc2)) (q (w 0x51409e4e798c92 0x112472041458276 0x39ee0c482c09c83 0x4f2717ce2f170d) (w 0x1f2273ec2430482 0x135273fc5870b06 0x1a941854e8181d2 0x3f416f430b8d3a))))) (q (q (q (q (w 0x38dc2fd4e83854a 0x18ec31b84230bf2 0x188402b861e9d0b 0xf7a743c63b0c72) (w 0x360a744c7c90f6a 0x94c3324d8387e2 0x3a2e0db8afc8ccb 0x2d72746cbc50df5)) (q (w 0x10a42118639053e 0x141474244238c6e 0xba435984030846 0x17e42fd86831bea) (w 0x18ec31b8639042a 0x2d761d784c48847 0x108e4c084231329 0x792742c1890585))) (q (q (w 0x23cc0db8189049a 0x108c313826f05d2 0x8c40e4424d91ae 0xa9474582bd06c2) (w 0x1d8454889c114f2 0x6243b189b70bde 0x17ba211c6270bb2 0x1ab44ca476396a6)) (q (w 0x2d4e21181e491af 0x93646b824d1329 0x93246bc0450e25 0x2d14359424d8536) (w 0x2e41f9897509fe 0x18e4310861f1d0e 0x9344c5863b0852 0x2e459d8974968b)))) (q (q (q (w 0x262c31d8639168a 0x3f46f1424d849a 0x1f0e38d87c2968b 0xf3241ac7751069) (w 0x6042fd4e8f806a 0x93612689949d23 0x3a4e2fd8df50bf1 0x1a0a74ac4a90f31)) (q (w 0x18e405c89750936 0xc1a74bc63b0c6e 0xea2183c05500a2 0x33f274cc03501a2) (w 0x138a67ec58901fa 0x265274dc5891a86 0x93410a82a11d2e 0x2e44ca4e978436))) (q (q (w 0x3a7631d863912ea 0xfca611cc231a55 0x7c435984ff0a12 0x26543108e870c3e) (w 0x3a5c31d84290c72 0x3f44e244299d3a 0x23cc2d989671d0f 0x2b7c5c38a8d06aa)) (q (w 0x2ac44ab4e978c72 0x259a4abc5811332 0x20044ab8b3d1d06 0xdf43d287ad1382) (w 0x1c0c4798355063e 0x18e431e8a8d0e0a 0x2664126890d04de 0x95c53049579d2e)))))) (q (q (q (q (q (w 0x255e4ab89949333 0x18f44ab8b9d12e9 0x14244a2463d8c72 0x14044a24957932a) (w 0x24341378cfd12ce 0x1dd24b3c975049a 0x259a4bac30f0636 0x265431e899d12ae)) (q (w 0x259e36085e692af 0x3d40de89c114f2 0x1e943d3830f0636 0xe0c51989c50796) (w 0x262c137892b0c5a 0xa94126890d0852 0xbac2fd88f31302 0x18ec31b86b303ea))) (q (q (w 0x26744ab890d06ba 0x10a612689950c7a 0x189c0db818916a5 0xa9c15481b28c5b) (w 0x18ee2a08b708367 0x18e434184991289 0x93410a82a10c6e 0x2f1a10ac4290436)) (q (w 0xb7210dc3db0202 0x2acc741424d836e 0x18dc31c868485bb 0x216437f4215842a) (w 0x3f41ae8d4313be 0x183c57144298b12 0x16246a18e9b13be 0x10a607e835d0852)))) (q (q (q (w 0x216231bcca90e31 0x292431cc9dd13be 0xaf231ec35d01fa 0x32d430b48598312) (w 0x23ce149876e8c2f 0x3882486c30d057d 0xa9c15e492b8b12 0x168427b85cc928b)) (q (w 0x14e463d49578aca 0x62c1d985f09303 0x262e149810a8317 0x1b623f1c4fd0fc5) (w 0x6d438949958a92 0x145c36c499d8ede 0x3ec38d49dd8d72 0xc5c36d4a4981ee))) (q (q (w 0x14fc5304b538d76 0x10401f8b28973b 0x125c2874b2981fa 0x1d725e3c5d10b9e) (w 0x1dca63dc1c10e46 0x394267ec35f06b2 0x60c41f4e218942 0x3945c04e978586)) (q (w 0x1a3e34786129703 0x3a762e284350dc1 0x86a5b2c54516c9 0x95c309421b837e) (w 0x11ec5304e9f849e 0x3a8e02881509d43 0x3a9602f80fb0219 0x32661d88c990975))))) (q (q (q (q (w 0x3a9e3ca87ef0aa1 0x103c20684950a19 0x13641ea8b791d53 0x3aae32186da96f3) (w 0x39ba756c3b10975 0x6dc0778e4f0c62 0x15642b48c3e9d5f 0x3ace5248e3e9d63)) (q (w 0x1be21b2c79f06c9 0x3ad6377879f8d6a 0x226a75bc35d0df5 0x296c3cd834f0d86) (w 0x117c00f8af49d73 0x26c428c84e1021a 0x128425f84c10872 0x3aee2d38e4895eb))) (q (q (w 0x331e66383451805 0x3af618d818d0585 0x2e1a755c3231d55 0x3aea75fc67706e6) (w 0x12542044ebb82be 0x377453888909d83 0x18cc41c48918d86 0xc6c1614ec38c6a)) (q (w 0x60c0b84ec58306 0x1bf2763c189054a 0x170a37ec6bf05ee 0x19a45ff445988b2) (w 0x1fbc3db83b69d93 0x1f221dbc4390aa2 0x18022a8c5490a72 0xc5c4a247b78c92)))) (q (q (q (w 0x130421c8788928b 0x95404b4ecb897e 0x23bc1b788a4812f 0x2b7c1818a6284ab) (w 0x1edc0bc823b1806 0x298e10a86c317b2 0xb0a766c15f1c91 0x5da767c183064e)) (q (w 0xb8416f81b70dea 0x10ee21d864482ef 0x177437ac6690c41 0x3b4e34e85f89da3) (w 0x307276ac67715bd 0x195c0d340ff81fe 0x95612a88de983b 0x87a1b4c21506d1))) (q (q (w 0x8544ff421f842a 0x2d7e10a8b5e93ff 0x2bfa367c2150d9d 0x8545ac4aff842a) (w 0x2d2e10a8b4a96b3 0x2cfa19ac2150669 0x8545e64b3f842a 0x286e10a8a1a979b)) (q (w 0x2fea5e8c21517a1 0x8545fe4bfb842a 0x2bb610a8aec97fb 0x2a604c2151811) (w 0x85448b400b842a 0x8e610a8238922f 0x52008c2150021 0x85443f4015842a))))))) (q (q (q (q (q (q (w 0x2ce10a80b290ff 0x282443c215110d 0x8545fa40a1842a 0x30ee10a8c3a97eb) (w 0x336a52fc21514bd 0x85463a4cdb842a 0x345e10a8d1698eb 0x20524d9c2151365)) (q (w 0x8546094815842a 0x342e10a8d0a9827 0x202a617c215185d 0x8545d0480b842a) (w 0x344610a8d109743 0x29426ffc2151bfd 0x8546f34a51842a 0x339e10a8ce69bcf))) (q (q (w 0x38ba639c21518e5 0xaac41c4215842a 0x191611886449c5f 0x38ba76bc23102e5) (w 0x2c4184e2f8d76 0x3b661ad87729063 0x1fd262ac71718a9 0x444034edb802a)) (q (w 0x218a76ec00b002a 0x218e615816102ba 0x2952553c165154d 0x2fea52ac34102d6) (w 0x223a615c29b172e 0xcd276fc15d02ca 0xa6c3848c6f0ce2 0x19341b44ee186de)))) (q (q (q (w 0x5400888309dc7 0x30b46178a689063 0x542ed4a698686 0x345460445db8016) (w 0x3b961b98d46985f 0x17642f74ee795da 0x3bae1b9821e9dd3 0x1a841578a650e15)) (q (w 0x3bb618f86e094cb 0x3b6a777c6930579 0x1dca76dc00b0022 0x2202778c30f0636) (w 0x3bbc36e4ef3864a 0x5f40bc82d29ddf 0x3bde1b987089deb 0x39aa729c3731ca5))) (q (q (w 0x3b9c5024ef98abe 0x15042a487f09dcf 0x2bfc50245178a2e 0x3bf602e810e9df7) (w 0x3bfe1428291043d 0x1c0a780c11b043d 0x3c0e1fb846d08de 0x1a2a782ceff1b9d)) (q (w 0x97c5764f078ce2 0x123473686eb0d1a 0x16d461f4f098c9e 0x4400b4f0b8b5a) (w 0x39aa786c00b002a 0x1c4a787c5ad0b6a 0x847654f118766 0x176e00885da9e27))))) (q (q (q (q (w 0x2f9a0e0c24f0381 0x81278ac29b1bda 0x3c5e0ce8e2714a2 0x2b6a78cc6c7043d) (w 0x176464c4f1b8a72 0xaf278ec9b7145a 0x57c442422f845e 0x3b4e3248ed29e3f)) (q (w 0x64a790c4830cf5 0x304c1cc4f238456 0x3c9e0b28c2a9e4b 0x2eac2a6832b1795) (w 0x3ca61188c549797 0x2b9a795c4391d4d 0x28ea573c6b7064a 0x1f62a583b100fa))) (q (q (w 0x4ca615ca091855 0x8845304f2d8112 0x3cc600c87189e5f 0x41a590c1991641) (w 0xb5c10080cf008e 0x3bfc64282029e67 0x73c08d80d51e6b 0x1cc6ba4f379176)) (q (w 0x4cc09b8451011e 0x9840aa4d759e6e 0x2b9c44b4f3984c6 0x30ae615890e9e77) (w 0x383625085891c19 0xa14101805b1865 0x30ce45d830d16b2 0x10346f4cde907a5)))) (q (q (q (w 0x33c0838c8500aa 0x3ccc79b81951aea 0x73c24a8c33135a 0x136425c815f01e6) (w 0x2d626bac35d0bc2 0x33c06a82d11e72 0x35d402981070562 0x22ec0af863d0b02)) (q (w 0x128479d84d9128e 0x3cc70689771856 0x19b431040d59176 0x30ae2ac8844820f) (w 0x174c2e78e55090e 0x12e4287863d0b02 0x55a6bac15f09b2 0x2d64619826304c2))) (q (q (w 0x46479a4f339176 0x3cd645d81cf0236 0xb5c10080dd1909 0x3aa2100c9ad039e) (w 0x321449783071bd2 0xdd415782d101ba 0x3cd40a8815304ce 0x12e44d6815f039e)) (q (w 0xddc37985e109b2 0x3f431e85811e66 0x13020a8c35d02be 0xf6c3cc82ad1e22) (w 0x99e51684a10bb2 0x26340e38a67125d 0x2c143e484e104ce 0xb8c3c6879104ee)))))) (q (q (q (q (q (w 0x3ccc4d68151035e 0x18f42c0858d0b1e 0x12840af8d7501fa 0x5461ae86b71232) (w 0x25dc133c0fd1c19 0x3cec06a8151060f 0x22ec79340d58942 0x35606a890f060e)) (q (w 0x392472a8d0d1855 0x87c42b8a9c82a3 0x394c33b8c90860f 0x169c0a84375838a) (w 0x136425c8a9d82be 0x3544d086d10bc2 0x14b629689d49923 0x3aa26bac4a10982))) (q (q (w 0x35d46428057075e 0xb5c10080dd039a 0x26b40e784d90972 0x1eb46928a608403) (w 0x1d0c1ab89c704ee 0x43c39382778e7a 0x37e40fe805b035e 0x34aa6f4c285048e)) (q (w 0x6bc1ea8a299452 0x30ca67bc20319ee 0x16c0f7810f04ee 0xa146f4819b19ee) (w 0x91c2f084a10972 0x26342ec88bb16b2 0x348c45d8b5906ea 0x128447e85870b02)))) (q (q (q (w 0xa0418342778a82 0xdbc0ae8393051a 0x309a619c90f0682 0xa4416b8201153e) (w 0x26b445d8307032a 0xa140e182028403 0x299c4978c850402 0x143407e8277135a)) (q (w 0x136448c81cf0972 0x3244619894712ee 0x35606a89a11176 0x2eaa100ca991755) (w 0x2a6625082778a5a 0x35606a8a9f912e 0x31da1c0c2730701 0x169403c4c278536))) (q (q (w 0x169442240798d8a 0x2a8403c8e489867 0x1e60af899f069e 0x1e263bc3b11d4d) (w 0x14c44bb84d90972 0x3fc46b82e29923 0x1fc43e489c106ba 0x42c22f83b30e76)) (q (w 0x14ec275872b1aea 0x3f464888970a96 0x3f45a048d79232 0x211246bc4a111ae) (w 0x350c4d84c918b5a 0x29c444b4cf78b12 0x2d04538c5310a86 0x26846f4c6c30942))))) (q (q (q (q (w 0x267c46b80fd19ee 0x37e61868cd691af 0x36be4878a091b5d 0x2c14538885f1615) (w 0x16241aa89b111fa 0x29a414d89a1072a 0x23f2538c3430942 0x29c44874b0b8942)) (q (w 0x29c607e899f1b5e 0x1c9a06ac0d511ae 0x356c4d048d780b6 0x99413088d706ba) (w 0xa1410281fd035e 0x24ba132c8bb16b2 0x37410281fd0092 0x37ac16b89ad1dfe))) (q (q (w 0x1260ce88bb04ca 0x28b43a18b0515e9 0x2a7a132c78d0f22 0x3f44bb89830092) (w 0x3f42a08b848093 0x12606a804911af 0x22ec0e78c851e2d 0xd0416b80dd135a)) (q (w 0x16c78b49ad833a 0x295444b854d0212 0x29564c188bb0942 0x26842c0836f184d) (w 0x25dc2a08e0d1616 0x243c06a88bb14aa 0xb7a024c0fd0092 0x29b4487835d04ca)))) (q (q (q (w 0x281415186a11342 0x29562b5834f059e 0x37e416f82a3059d 0x29b41ae859294db) (w 0x152c29d87950fe6 0x2d04132872b08be 0x152e44b84a109d6 0x195c0fd8261043d)) (q (w 0x1a8415886eb01da 0x294416b82cf072a 0x152c48783431c4e 0x246425c85b914aa) (w 0x267c4c1819d1176 0x152e2a18b4083f7 0x26846e68593912e 0x267c4c184a119ee))) (q (q (w 0x225c4d689468f2b 0x26823f9cb0b0a86 0x1fcc2c085890f3a 0x7ec4bb8795121e) (w 0x12407e899f1306 0xd7466b404981aa 0x3561868343121e 0xf544028b610811)) (q (w 0x1c6a0fdc745075e 0x86e4d2841b0436 0x2132024c6ad0091 0x1e3416f47958d2e) (w 0x1fce07e8cb28f3b 0x1fae1ed81bf0fd5 0x1afc15587650e65 0x12845178ab08e67)))))))) (q (q (q (q (q (q (q (w 0x1e4460f47658a82 0x1e02426c71b0fe6 0x15045a0478187ae 0x28be6268910935b) (w 0x23f2528c0fd19ed 0x397a52ac4a10b12 0x1ab447a4a6d8c86 0x12ea024c0491617)) (q (w 0x16045124a819502 0x17b62f684ba944b 0x309e07e858909d1 0x2a0c260801d1759) (w 0x152420d884d0766 0x128407e87eb0bb2 0x27ac7178e8c975b 0x2a043eb86430c82))) (q (q (w 0x2a0635b85d90976 0xec41d9884d0835 0x16342c78bad1502 0xd7407e87eb118e) (w 0x19cc5f347eb8942 0x193c77f821f108a 0x1bb437886c70d8a 0x2a0624a8aa91176)) (q (w 0x2a04554c5311681 0x1fac4cf80d5128e 0x243c07e89190942 0x1fae02482eb05ce) (w 0x1bea02ac0551d45 0x1e4442f82e30cca 0x15243cb88330fe6 0x231c2c6858f0d6e)))) (q (q (q (w 0x2a02332c0fd06ba 0x14c4332899f01aa 0x243c3f5894701fa 0x246402482eb05ce) (w 0x35607e84a11682 0x1fcc4268045165d 0xec41d9841b09d6 0x3544c1466581fa)) (q (w 0x35602482eb12ee 0x12e43688a9d153d 0xbac4d0897709b2 0x19c45f389468fd7) (w 0x281419d8aed1dfe 0x22ec29887eb133e 0x2d0417589a112ee 0x12406a80fd0942))) (q (q (w 0xb8a3f5c8d701ab 0x37a44cf47f3808a 0x35467b89a10fd6 0xbac07e82e7121e) (w 0x12e476640d58092 0x16042988a9f09b2 0x1fae175897705d6 0x3aea419c6251319)) (q (w 0x7c260484d89b2 0x21344d048c7821a 0x12e429887eb0c7a 0x25dc173890f153e) (w 0x2c2408747eb85d6 0x2a0607e8b84909b 0x156454ec66f1089 0x2a7e7248e550e12))))) (q (q (q (q (w 0x12844d687eb1501 0x37e452d47eb81fa 0x2d04298899f01fa 0x2ef2584c0fd0942) (w 0xd744d08b2f8d86 0x267c4bb8b0906aa 0x19e633c870a9613 0x178429885431121)) (q (w 0x13ac0fd89269123 0x26844a388910216 0x2c242dc8cf70a1a 0x3f406a87eb133e) (w 0x12e417382eb121e 0x353206ac04909b2 0x2cec47241fb82d2 0x23d4448c8eb0fd7))) (q (q (w 0x14244724b0981aa 0x2f9e1348dfe975b 0x32ce36181b915be 0x1bb26a6c56b1b0d) (w 0x150447b86c31bf2 0x2c2467b88f90a62 0x3f447a82ed11be 0x30226adc0d50092)) (q (w 0x2bfc6604cd999b2 0x12846ad8b409983 0x359457f4d5b81fa 0x23dc44186c30dda) (w 0x227c29885410a86 0x6e44d688f69b0f 0xd546c388fd0b02 0x2c2467b88f91ab6)))) (q (q (q (w 0x23d417680fd11be 0x126250804901aa 0x35d429d858f0cc9 0x14c403c88970e56) (w 0x25dc48c84d90972 0x3f42508b4106ba 0x3562b48c2a80f3 0x2a7c06a83711e09)) (q (w 0x22ec2d3815f1c92 0x192c1dd86008ccb 0x16642d18844953f 0x30ae2da8c909613) (w 0xcd41a286710d9d 0x356e2c08c2e9923 0x13842c780411d11 0x1cf43f2810d1362))) (q (q (w 0x28ac7414d878942 0x11941fb4a2b9376 0x18926d7c40f0826 0x2e6c16f4de98cba) (w 0x2e6e152831f06ba 0x26fc3a18a8b15e9 0x26ec57ac77f0f0e 0x37e639e810c9bd7)) (q (w 0x2fb26f5c0fd1bd5 0x117c28b4baf975e 0x29e475e8a608a2f 0xb825f6c35706b6) (w 0x14e45304e0d835e 0x178c2604e278a92 0x93c1064e2f94b2 0x3a8e74182e11d1b)))))) (q (q (q (q (q (w 0x2cce58c85431665 0x57c72485810c79 0x2dc42988ae7112e 0x136402489a10942) (w 0x199444b4ae78972 0x128426c84b90402 0x2b9c07e894712ee 0x18ec487899f12ee)) (q (w 0x8064cf8049121e 0x2b9e5d5832b1a89 0x312c6a2c30d1375 0x38bc4c14ea78536) (w 0x192c3b48a2d0f32 0x26c442287ed0fca 0x12842c0859b0b4a 0x2baa717c0fd054a))) (q (q (w 0x12e47178e490a62 0x2f2c44b816b09b2 0x128431f89a10d6e 0x1e1c5458baa9797) (w 0x5943328ea7112e 0x2f2c25084d90972 0x1a32332c29b1a3a 0x235c4bb4bcb891a)) (q (w 0x8044a3899f0cca 0x3f45cd42018092 0x17542c08e0e8ccb 0x142424a80fd0ba6) (w 0x804024866511fe 0x117c28c89349737 0x26fc5458d2b1362 0x1dfc3c38af50762)))) (q (q (q (w 0xa9407e89bb1b76 0x24645cd8913063e 0x24d62dc80490942 0x12fa5cdc5091a4d) (w 0x2a2c69589b10a2e 0x145e3bf8787137e 0x128418f80fd1376 0x23fc02489190de6)) (q (w 0x24d410085a71736 0x349e5be89ba926b 0x383e18f8dbb93aa 0x57c70782771109) (w 0x24d602489350942 0x268c07e835d1389 0x14c405d4e2f8092 0x2e6c4a44ea78f1a))) (q (q (w 0x1cf453c89f69737 0x2e6c0af810b1132 0x38bc2d382a501fa 0x80402489351222) (w 0x3f42508516926b 0x12418f86651376 0xca474645179232 0x1c945ab8e8305c2)) (q (w 0x2ee43f08a8b0b12 0xa942a080fd097e 0x1242508517120a 0x160c5f64517926a) (w 0x271439e83b108be 0x27546ba84eb0e56 0x2444024893101fa 0x199649a851712f2))))) (q (q (q (q (w 0xc6c187835b1739 0x27145a0845f0b06 0x3f4275872b1bd6 0x25e449889110cca) (w 0x12425089350a2e 0x5e40bd81fc8a2f 0x8040d485168ccb 0xf6c1eb8e6e8403)) (q (w 0x24d61ea8de88a2f 0x12fa5cdc09f018d 0x31dc25f453b8a76 0x29e451689f70982) (w 0x12fc01083b6973b 0x28b44fb82c10982 0x128416f878d14f2 0x358c4d843b7854a))) (q (q (w 0x12fc1d98eb297db 0x1e7263bc4a10982 0x163c2c6835d173a 0x370a3cec2a50942) (w 0x194410f4b9d854a 0x19a47368c2a9ac7 0x3b626f4c6c317c6 0xd741db4e2f86ae)) (q (w 0x15ac77d43b78b1a 0x1e6c34e8b7a9cdf 0x225c71989f69d53 0x8e2719c5310ad6) (w 0x195c5214eb38502 0x2bfc77f8dd48caf 0x3bfc6e84ed9867a 0x37463248ed90136)))) (q (q (q (w 0x398467e83810ee9 0x1d0c53c87ad1d7a 0x29221c0c31d0e7a 0xe04085811100c2) (w 0x128403e841b0f2e 0x1f62c6858f063a 0x27c3ab81131cb9 0x12fc42280f30fc2)) (q (w 0x14c42ab85671682 0x1f443c8163178e 0x128426c84b90b02 0x1f644b831d125a) (w 0x28b44e88f130585 0x117c795416394f2 0x13ac5a085150703 0x122c24088451aea))) (q (q (w 0x16046a685d10a1e 0x1b4425084d90972 0x57c09380fd125a 0x2df44ea49d192ee) (w 0x397615289f7178f 0x12844bb8e3313a1 0x397444b872b054a 0x1dd418d89ba93a3)) (q (w 0x38fc1ab835b14f2 0x161c4e28b410e7a 0x274475ec10b1c67 0x80425080fd0e56) (w 0x355a76cc049125a 0xc9c4dd4d578d8a 0x117c53c87f102e6 0x27145a0873d0872))))))) (q (q (q (q (q (q (w 0x225c4ea8d7509d6 0x120442285151aae 0x173c2e8850f0916 0x24b425084d90972) (w 0x25dc0b2858101fa 0x122e07e84a11552 0x243c02482010e56 0x3b844d0450f9db2)) (q (w 0x355e45d85810b12 0x3f42a588970e56 0x128476c890f0a1e 0xede3ce83b68a1f) (w 0x2bfc050479d81fa 0x1e740244ed9982e 0x1cac10089190da2 0x3b8628586aa8f3b))) (q (q (w 0x252a3cecc270f39 0x1cac2c08d4d0a12 0x3af277dce5d1136 0x3f439589190942) (w 0x3af477d897a9d7b 0x14641c08d2a9df7 0x28b458284c1097e 0xd54741878d0f22)) (q (w 0x160475e8efb0372 0x1e7448c872b1cba 0x80436880490942 0x5e45bd42018a1e) (w 0x1bb45e2879e8703 0x26ec52c830d0456 0x1fb4582876910be 0xd8429885330a7e)))) (q (q (q (w 0x16245f68bb909be 0x35123cec2a50942 0x14c43f686ed0ed2 0x1e7e2508bb909be) (w 0x160438383551389 0x2e25f6c6c30f3e 0x1a7435a885f0bea 0x1e7c48485f5960a)) (q (w 0x244c2c4879d09be 0x1ab417680fd17da 0x36ea6a2c4a11232 0x2cec47f4f05861a) (w 0x3514789c9051e23 0x351602486ad05da 0x37fa793c0050799 0xd541348e831d4e))) (q (q (w 0x3a9e2c087030e0e 0x1dfc1d98a910955 0x176421182c11ad2 0x3b1a795c2a50312) (w 0x97411c4ec7830e 0xbe01781329e67 0x3cd633785b515bd 0x1b0c38284710371)) (q (w 0x245c2e489d89e6f 0x20a446f45c98686 0x1e7c2fa89b09e73 0x1a322fac58901fa) (w 0x17ec2018df5052a 0x3cee32485dd0bf2 0x234279ecb6910d1 0x296426081d30bc6))))) (q (q (q (q (w 0x1d143b48a2d021a 0x1fb43f28b050d36 0x1e7c4d88b430d6a 0x178e25080fd054a) (w 0x1aac28584990d19 0xadc79d85e28d37 0x17ec2b38e369e7f 0x17743248df7186a)) (q (w 0x3cfc28585e31e83 0x178e15b84d90972 0x2a2c6c383b10981 0x62452c878714f2) (w 0x3cec4b780fd1b0f 0x180c15b84a10a12 0x62452c4f3b9232 0x3cfe3c6826514f2))) (q (q (w 0x361a7a1c0fd1d06 0x24fc6c3c0fd0942 0x142c7a089190b1a 0x12e42f1858d1e76) (w 0x178e30182b709b2 0x17743248e9114b1 0x14244644e9195ea 0x1aac2f18f3b919e)) (q (w 0x1d140e9810c8bc7 0x2bd45a187ed14b2 0x128407e82a51362 0x1c3e38789b09e83) (w 0x1dd408681770e75 0xb8452c818303a6 0x99457a836106c6 0x128407e82a51e86)))) (q (q (q (w 0x25c479581779e82 0x3cac6c34f419232 0x178c59d8f409e8b 0x5dc79589409e83) (w 0x178e48c85e31e82 0x3cae4678b3b1191 0xc3416145e38bc6 0x2cec62688ea9e83)) (q (w 0x17243574f478bc6 0x1abe62688e48b93 0x351461385e31e8e 0x2f1e5e38a588bc7) (w 0x3f45f689870312 0x3d262a5889a9e8f 0x8327a5c5e31e8d 0x37ac52c81b10306))) (q (q (w 0x99457a82e105be 0x83607e82a51232 0x1da441fcecf107d 0x832767c0fb0fc2) (w 0x178c7a5820d8bc2 0x3d3607e8bec9e97 0x35147a58f4f91ba 0xd0c6b74f518bc6)) (q (w 0x35be35086c311f2 0x1ab4174825511f1 0x245c0ae8f4884ab 0x245e47c88bf05d2) (w 0x14c47a4ca251771 0x3d227a9c6c3140a 0xd241a188830a86 0x128448b86c31ea6)))))) (q (q (q (q (q (w 0x3f47a885e31a8a 0x3cdc2908830922f 0x28146b083690372 0x313447c889f1c32) (w 0x35bc512872a9e93 0xd241a1800711f2 0x178c25c89171e92 0x8347a340079ea2)) (q (w 0x23e417485c8841b 0x23aa2e4c8bf12f6 0x26ca48bc6c31cae 0x245c1748343185a) (w 0x23e22e4c5c91367 0x16043954d6f989a 0x178c4d98d6e9e8f 0xb824d9cf4b000e))) (q (q (w 0x35be07e82a51e7e 0x237446786c31cad 0x178c00389b31caf 0x14cc7a240079a8a) (w 0x3f42c481771772 0x1c47d88c3041a 0x18fc41d45e39a8a 0x1f943788769136e)) (q (w 0x2ee426f85310fda 0x17c74b483b8942 0x2e24d9c70f15ea 0x1da41614d458cba) (w 0x26c418687ed1d2f 0x3c4a41dc1891076 0x2f9a2f1c0070bc6 0x195c6044be79552)))) (q (q (q (w 0x195e0dc837315da 0x1e00385e31e71 0x1e340868cb114b1 0x3b0c3cc873b0efe) (w 0x18d417688d5054a 0x23c425086ad0c66 0x178e48580fd189a 0x19ac3124007800e)) (q (w 0x32c676382c09217 0x3d3a789c65106d1 0x1ab41768c27041a 0x27f414f869a841b) (w 0x2da443482550c4e 0x28944d887ed0e8a 0x230447c86c301fa 0x1ab41768c27041a))) (q (q (w 0x1b4426c84b9189a 0xbba106c5b9000e 0x242212ac6ad056e 0x13022fac20d0bea) (w 0x1da45168a590bd2 0x3f44d887ed0fca 0x3f43ce469b8942 0x3ce42fa820d11f6)) (q (w 0x3d3479c45f5841a 0x83610685f51226 0x246434d858d1b0d 0x142435745f59e76) (w 0x24640bb46af91d6 0x3f4748479d8bea 0x17d43ce88d311a2 0xbb462686ab0d5e))))) (q (q (q (q (w 0x1c10686ad1232 0x1abe3138f3a8beb 0x24640bb8bad11d5 0x1aac2fa86af1e76) (w 0x83435682ed189a 0x2df40864177800e 0x6240ed8a590beb 0xbb407e85c91ade)) (q (w 0x1c10686ad1232 0x29622e4c5e102ee 0x3f46b78af503aa 0x5dc72b85c91232) (w 0x1c10686ad05da 0x1c48b88f8800f 0x1e0bb820d189a 0x1c482850911fd))) (q (q (w 0x37d2003c20d0d56 0x17e42fd83470686 0x1e2f1800682ef 0x1a2a0eacf131485) (w 0x1cd4609820d8cd6 0x22ec36286c7108a 0x178e051821e8b93 0x281422785211089)) (q (w 0x3cdc33b8bfd1486 0x35841b481b9170e 0x30742fe444f9176 0x6942fe46af8bf2) (w 0xd1c4ff479d8786 0x31cc241868c91f7 0x17e43628c130776 0x2f6404d869d0bf6)))) (q (q (q (w 0x19dc5c349178c92 0x27f648b89828cef 0x2c0a57ac8bb0c4e 0x296c5ec85310d3a) (w 0x19465b4b038c92 0x1f843a28e16975b 0x28240b08b1910f2 0x3076250815d112e)) (q (w 0x73c65bc2b705e5 0x3d0a6c3c0071ac3 0x264c60e839706aa 0x1c6c38df5925a) (w 0x264c2c4848a9b0f 0x3a46003872b1caf 0x122e2458d570b25 0x113c4c1869b01fa))) (q (q (w 0x23642878e911342 0x26344c984a11b0e 0x14346f0444f800e 0x21143758aa107c6) (w 0x2abc71d87350b92 0x164e2988e488a1b 0x1943878b410b02 0x25dc50480b310f2)) (q (w 0x12e428688970a96 0x3f445d84a109b2 0x2822286c0070bc2 0x245a2e4c72b0b12) (w 0x1c4a389831176 0x23d44c689470a1a 0x29c2286c007089e 0x236417380070da2))))))))) (q (q (q (q (q (q (q (q (w 0x1c22788f50a1a 0xd0c0e782f2889f 0x19469381108a1b 0x27fc286839b050e) (w 0xcdc1a3830d183a 0x113c1a188f51176 0xda433b4287800e 0x37aa286cbfd068e)) (q (w 0x143c4968e570d36 0xa1c46c86779326 0xd0c47a850d1342 0x263445d844f061a) (w 0xbcc6fa4287800e 0x113e00381cf11ea 0x8e234dc1b71add 0x246c1cc85310512))) (q (q (w 0x1c9417183550b92 0x1c45d89b10fda 0x184a11cc1b701fa 0x1c9454882e30dee) (w 0x12fa2e4c7e10fae 0x12e42ec85c90b26 0x6dc07e84a109b2 0x27f42c489770b02)) (q (w 0x22ec11c85891412 0x246a11cc00715ea 0x1f5a2c9ca130a62 0x172625f87e11cea) (w 0x16042e4865d189d 0x14c457a84a10b26 0x26840db80fd1426 0x8e6003844f0472)))) (q (q (q (w 0x1f943028d930dd9 0x2ee44d88b430a62 0x143c25080fd054a 0x1c72b80071326) (w 0x23d41738a70889f 0x8e446c86d1089e 0x3f43cf444f800e 0x3f44c984a10916)) (q (w 0x23d41738a688917 0x113c4d086c30916 0x251c003823911b2 0x2c6211cc287000e) (w 0x113e250854b1d9e 0x2ba2287c83b1365 0x1e1c4df8a8b0a76 0xb0c1d983b10efe))) (q (q (w 0x12842ec81891506 0x164e24a8e788a77 0x1e1c5458c871d95 0x14ec0b1873d107e) (w 0x128428780fb01ee 0x23d445d8bfd048e 0x225c4c9892d061a 0x164a0b1c3430692)) (q (w 0x22ec31389831826 0x1b9c0c488128a1f 0x164c72489830dca 0x128426c84b91826) (w 0xd0c47a83371176 0x143c60e81630b02 0x2ff4123844f12ee 0xd2444b88f51176))))) (q (q (q (q (w 0x264c496830d0686 0x251c1438239066e 0xc3433b4163800e 0xa1e003834311ea) (w 0xa1c4d086c30915 0x2364003834311ea 0x58e003823902c6 0x1f2a11cc9ff1e49)) (q (w 0xa1e00a800b0022 0x26ea227ceb30731 0x23c2245ca591e46 0x2df4161450f9aee) (w 0x172604d8c128a77 0x242a33bc69b1319 0x1c487469b87c6 0xeec32a400782c6))) (q (q (w 0x836241820c82c7 0x1ab232ac64f0d19 0xf8c05046e585de 0x22ec36286e3108a) (w 0x1e7e6f489a08dc7 0x204e00383770dc9 0x29ec37886e30dd9 0x2ccc68088970a62)) (q (w 0x23d44e884a10b12 0x1b8e00388131326 0x1b8e37188130f3d 0x251a3cfc371043d) (w 0x260a371c6e31026 0x116463b483b8dca 0x200457b8c971b12 0x1e1c4df89eb1516)))) (q (q (q (w 0x62416184e90efe 0x1f222cc5890942 0x2de426e85811d9a 0x37a44d0845912ee) (w 0x130425f83af0a62 0x1e1c4df87431516 0x136425c82c30efe 0x62400389930942)) (q (w 0x11661458ba880fb 0xc34409807d11e9 0x1c1bb86e31076 0x1f4372894680fb) (w 0x211203ec00706ee 0x4dc09e811d011a 0x13a63358d4e89bb 0x1b8e4a5850912f5))) (q (q (w 0x1a0a372c6271dd1 0x292c06c483b8ce6 0x3661ae8ac906fe 0x264c496867711e9) (w 0x1a3203ec07d1026 0x17ec2018677846a 0x17ea41fc5f91d26 0x1a7439a8e930cee)) (q (w 0x192437886eb0abe 0x3a4c11a85fa8cef 0x1cd441d88448dd7 0x1a743cd85730abe) (w 0x19dc1a88aff1d26 0x225a33bc8bb0c92 0x1f400386771cba 0x1f640988f5128e)))))) (q (q (q (q (q (w 0x19de362855f0ddd 0x1a409c1af1269 0x233c46a88c11d7a 0x1f446c88c91676) (w 0x242e1b88eea80fb 0x17e42fd8e411c6d 0x17ee3248bd90d3a 0x170a48dc5a50b95)) (q (w 0x1cf470b493588f6 0x16b42da82869367 0x284e2d685da93fb 0x27da525c5ad1db9) (w 0x60c15e49f7854a 0xaf627e8e5a8307 0x255a534c5a91c99 0x5fc1c0495782be))) (q (q (w 0xe8e1d1891e8703 0x1e22443c5b3110d 0xe843e1439f873e 0x1f0e1738f168f13) (w 0x2daa183cb59060d 0xe84744491f8a9a 0xe861d0851694e3 0x24228bc5931abd)) (q (w 0xdbc66340918992 0x1cce1b087328993 0x3aba255c1890955 0xd3c53340ab8156) (w 0xde2fb80369507 0x32422fbc17d14c9 0x2aa40504a658692 0x2abc16280fd07c6)))) (q (q (q (w 0x252c45f84a11462 0x3f42a5889b069e 0x12844a58b3b12f6 0x1b0c7a38be2858b) (w 0x6e476a8dfe9137 0x1f444d82c49463 0xf6c1d980aa858b 0x35d478e89c11522)) (q (w 0x160c39e873b09d6 0x189c250872b0216 0xf5420440ab81fa 0x12546ba84eb075e) (w 0x252c055897b0dc6 0x14c475c40ab930e 0x25ea371cb410a96 0x128407e86e31676))) (q (q (w 0x264446e80ab1296 0x2f9c0dc40ab9232 0x22cc395858115be 0x1b8e07e86c30942) (w 0x1cec0dc89c115c9 0x3f4395810b0b02 0x1b8e37181b71137 0x326407f83b30435)) (q (w 0x2a441aa88d10bda 0x28b44db89c1137e 0x1cf439d81b90cae 0x160c275860d0c16) (w 0x1cac44d810b0b02 0x227446a86c30942 0x2cec46740ff81fa 0x232446980ff0437))))) (q (q (q (q (w 0xb1405589190dc6 0xdc461d40ab80fa 0xb163248d9081ff 0x16344e087f314e1) (w 0x1cac22f83b10e76 0xd742758d7513aa 0x25cc301896f01fa 0x1c07e8cf71676)) (q (w 0x1b141dd8c728bdb 0xb142748c35182a 0x17b42ee86ad0c92 0x6dc71682e289d3) (w 0x3f467b835d12e2 0x13a62748b3b000e 0x6dc0da843914e1 0x27041718d751682))) (q (q (w 0x1cac22f873b0b1a 0x13a44a184eb13aa 0x1c1ae84a101fa 0x86a03ec07d0156) (w 0x232400380fd19ee 0x1de203ec0ab00fa 0x17a44108a5911e2 0x2ae1d889190c56)) (q (w 0x80445a8ed91129 0x35d45a085310156 0x180c0e784a10a96 0xf5439585830b0e) (w 0x42c39e8a7909d6 0x23b2055c0fd000e 0x86e07e898717da 0x86a274cec31d79)))) (q (q (q (w 0x3be2055c07d0156 0x19d457f8dff1c32 0x160456f81b906ea 0x397439586c3111e) (w 0x1c475897b115e 0x266c77d88f88437 0x188c0d7889b06eb 0x2ac27585dd07aa)) (q (w 0x2ae03e80070436 0x86e25082a509d1 0x23bc44d860b0091 0x1cec10d88f911e2) (w 0x3f4003810b09d6 0x1cac3618ea68437 0x86c475897b115e 0x2ae03e80ab0942))) (q (q (w 0x39ba10dc375000d 0x229c72e88891ace 0x86c355850911ca 0x358a055c0ab000e) (w 0x86e37686f10d8e 0x19cc345437595fe 0xf3430044e98906 0x18d431987c489d7)) (q (w 0x1cac74183b70e4a 0x24641ae84a1054a 0x33dc44880fd19ee 0x2ac00386d101fa) (w 0x103203ec07d151a 0x1d9c25540ab87ca 0x166c61943b79522 0x264c75e89d08957))))))) (q (q (q (q (q (q (w 0x1f447a800700fa 0x17a677283748a97 0x21e22f6c69d0ddd 0x1b4403c460d9c2e) (w 0x3f467b854b1326 0x1e603e89a1000e 0x97c5168aed1605 0x19244ea86830e7a)) (q (w 0x22ec25084950b26 0x3f467b89770a96 0x1e44c180071342 0x1e03e894700fa) (w 0x3b9a03cccb50c29 0x160407e88bb1552 0x152c00384a10e56 0x3fc452400780fa))) (q (q (w 0x1cea03ec6c31d7e 0x1a5c3c940ff956a 0x21322a5c0fd1452 0x16c206461580ca) (w 0x38644fe4657821e 0x1b0c6b28c2f15da 0x30ac77b46e39986 0x19e23b3c8bb060e)) (q (w 0x1c2233cc5b506e6 0x1a142bb825d0a42 0x37343cd86491e12 0x1b0c5ec8aed0ce2) (w 0x177433a861c8f8b 0x1fce0af85d08c3b 0x1742410cae105c5 0x1e92426c15f0956)))) (q (q (q (w 0x43a448c3831bfa 0x1f542ca48959652 0xf323eac35d0cc2 0x1a0a1fcc3f90886) (w 0x2f6424a8aed0ce2 0x1f1632486c30f8a 0x14ba44dc4811b71 0x309410f4125824a)) (q (w 0x1bd445f48b595da 0xeb237ac17b02fe 0x22fe00880150016 0x2684468cad712b9) (w 0x261e032887891db 0x24e44e8cdf11279 0x34bc1604a29928e 0x2aa615480f71543))) (q (q (w 0xdfa4dcc9b90215 0x2cec4a74aaf99fa 0x192441f4ab592b2 0x2ad241fc5dd0d56) (w 0xcc3c54ab595ae 0xefc2db85030d5e 0x269c08546af8bba 0x14362868a048f17)) (q (w 0x135a4d3c4990d15 0x2b961e48b390066 0xd241ba82890731 0x1186230899895d3) (w 0x16da4ccc45f0f11 0x119c0634af58bba 0xe7257bc09f02ae 0x2112581c3971e66))))) (q (q (q (q (w 0x87a594c55b0ada 0x30e4422425d84ba 0x3c32599c69f0d8a 0x2dae2b8855b0ada) (w 0x1dca11dc23b043d 0x1dca5bcc3110642 0x30e25dcc315064e 0x28c25f3c64f1b7e)) (q (w 0xe0a518c6c30b4e 0x12a46f74bed84e6 0x30964098a3c983b 0x2d52619c92b1bc6) (w 0x37c4974b5581be 0x137c1b18c1c9873 0x24644df8dfd1bc6 0x28c44d04c1d81fa))) (q (q (w 0x28c62b18df11176 0xd545188b2f12b9 0x42c39d89c11d06 0x2682518c00701fa) (w 0x22967418355114a 0x16b4735890d1c31 0x2cbe4bd81b91e6e 0xc6c16182230709)) (q (w 0x27045ce88a49877 0x23b44a548a58e76 0x3f45ce800711db 0x38143df87ee989f) (w 0x129c4fc80450aa6 0x138c2e084330b86 0x313c0dc858109be 0x2e741aa8a31165e)))) (q (q (q (w 0x26fc4028e8305c2 0x1cec3a28a791382 0x1c36889d50e7a 0x154e15280fd0c06) (w 0x3f44df89eb1865 0x391448747bf8b12 0x113a2a9c0070aa6 0x3a0c1aa8a09121a)) (q (w 0x1cf439d8a791382 0x16e41bb82a513aa 0x6a44ac85631176 0x1efc39d444f800e) (w 0x113c4bb87ef93aa 0x42c4e18e82889f 0x14345948f3706aa 0x22ec4ac844f1342))) (q (q (w 0x1c07e85530352 0x154e50086aa889f 0x1c227890d91ea 0x1abc73d8982889f) (w 0xa943c68a79128e 0x1abe46c800712b2 0x3f448788a50215 0x229622782ef0d5a)) (q (w 0xe6c19bc3371825 0x3a0c1aa8a091606 0x158c2dc83770d5e 0x1abe45d800712b2) (w 0xd8426f84a91961 0xb840da89190b12 0x3cdc5944a31854a 0xd5451889a10a1a)))))) (q (q (q (q (q (w 0x29e44e089bf1d06 0x264c07e873d0e76 0x42c00389591176 0x236417986af12ee) (w 0xbce452844f01fa 0x2cec2dc80071451 0x325c51846af85e6 0x2b5c4644a298b12)) (q (w 0x24f2581c8cb1463 0x28a46fe4ab5956a 0x29e44e089bf13d6 0x16244ea873d0e76) (w 0x15b41434a2981fa 0x252c2868f370ab6 0x3792597cad7114e 0x6e42ee81630a42))) (q (q (w 0x25744a8850d1e6e 0xd5459788a91272 0x29e44e08e7b1d06 0x28a4085873d0e76) (w 0x1c07e8b03156a 0x229417982a5089e 0xbce003890d0d5e 0x138a227c42f14c1)) (q (w 0x541d3450d808a 0xf241e2842d0022 0x541d584d4878b 0x10b4008800b18ea) (w 0x378c2868c1c8793 0x2c32286c9bf01fa 0x47c00a46af8b12 0x243625384de914b)))) (q (q (q (w 0x28a61b181b115f9 0x4204cc0990181 0x3112060c44308d2 0x194411c41018202) (w 0x8e637686f10d8e 0x39ea586ca3510b1 0x376c6ac4b2f94f2 0x133a60ec649077e)) (q (w 0x3822619c55b095e 0x311607e82a5036e 0xafa507c09d141d 0x1cec53c89bf13be) (w 0x385a627c10b0e7a 0x57411c4c758e86 0x14ac0ab4c778ae2 0x14ae04e8af7029e))) (q (q (w 0x357257bc0fd16d1 0x3b94594821f06e2 0x343c6618c2b1dce 0xda410a43719176) (w 0x12bc3544215868e 0x5f60be817f085a 0x39ea0eac21503a9 0x34c15a4c918efe)) (q (w 0x1b9264bc6a909aa 0x1b9615281891ad6 0x442658cd2f1cf5 0xa94699453b8a76) (w 0x131c3ff83c4996b 0x192466f8c350cd6 0x1a5403c47ff8d56 0x188a03cc79305c2))))) (q (q (q (q (w 0x229c3714cc79c1a 0x362c45946e395ae 0x1a6403c48b382fe 0x313441440798a96) (w 0x33de23886889053 0x3b92693c59917c5 0x282411c4d2f8b6a 0x11da11cc8bb06ee)) (q (w 0x7444514d33814e 0xdec34b82ab03b2 0xb7c171858f0b1a 0x26dc4e08dfd0f5a) (w 0x42c39e873b0e86 0x86a0e8c35d01fa 0xd2463b41d997fa 0x1a5e1b78d5c8437))) (q (q (w 0x2c8477f8dd5043d 0x228e324869d0d8e 0x20dc4f1864f0791 0x1e607e80788793) (w 0x12042e549e3836e 0x31de06780ea9643 0x296c6fb869d1b1d 0x353e324879b0d5a)) (q (w 0x1bb4096869f1941 0x4b616480e91a36 0x158c1e484871235 0x4b62b1812c8593) (w 0x1cea1e4c42d0755 0xf54611491b9bc6 0x1cec31289c1137e 0x3f4393810f035e)))) (q (q (q (w 0xd361a688b49943 0x1e7e6ae8d2f0f3d 0x39c245ac5b51495 0x9c41c14a4b96f2) (w 0x292e525835b1a37 0x346a697c3c11d01 0x1a740bb4d1b86be 0x5de324879b14b6)) (q (w 0x29226abc28b043d 0x136c6634d5f80c6 0x12145cd4cc787aa 0x1d7e3e0875e9737) (w 0x9b23e0c3bf0819 0x138a136c673014e 0x358e4df8de30c16 0x2f9a6b3c4991a15))) (q (q (w 0x2e725f3c5030ac6 0x12bc5bb4d6b81fa 0x104c025840896ef 0x35d60b28e309adf) (w 0x35de241848d0015 0x361e07d83db09c5 0xd326c4c44b0ddd 0x250210ec21d0432)) (q (w 0x311647288c9188a 0x1dee13e87170ef5 0x21926c7cdf1128d 0x162407e84291a86) (w 0x20a4371894b0853 0x2504622893d128e 0x2ec409682c89053 0x20a462289470a0a)))))))) (q (q (q (q (q (q (q (w 0x1c55a87ef025b 0x1b8c4a542c9928e 0x4b44a382f30592 0x742371cdf10593) (w 0x91c46c8983125a 0x243c2b188bb069a 0x74617983711342 0x74418682f513b1)) (q (w 0x158c371812d05e6 0xd0c11c41d18592 0x16e409682f303a2 0x4b637182c90ac6) (w 0x74625684f709d9 0x12fa11cc66b17fd 0xcac57742c995b2 0x6c44ce43718a8e))) (q (q (w 0x1106220807e8dc7 0x1fbe1b181bd175d 0x186e310861b0c3d 0x153415f8ab70dbd) (w 0xccc60946df8656 0x2e5c5e68bfb0667 0x256424a88369053 0x2a5409f8dd8906f)) (q (w 0x172c41b800712d2 0x4fe35585570b9e 0x23a21a3c34713a5 0x2c8241bc8e7000e) (w 0x11bc34448658b3a 0x4dc016808e8d13 0x2eec464402d8272 0xe9c5d08ec0933b)))) (q (q (q (w 0x13f400880150016 0x33540038de493a7 0x2a5635184ec93b3 0x34a255ac597027d) (w 0x1312577c5a102ca 0x20143a28111003e 0x2dda590c7fd145a 0xefc3004b778aba)) (q (w 0x19d41f6861e975f 0x6fc1ed80789763 0xc8c1898e5e80f3 0x43c05885c287b7) (w 0x3f46fe873b0ff6 0x106c3c58b6497f7 0x9cc3ba8bfb0b0e 0xdfc1c183230626))) (q (q (w 0x3f45c180fd1a46 0x44401e8c889707 0x3b425fdc7210216 0x60a5ffcec900ae) (w 0x2f9459c41838652 0x14d420d4b39834a 0xf400f83a2988b 0x42c08884c5097e)) (q (w 0x364e13987d09b23 0x13b26dcc6a709d9 0x326a6dfc3a90756 0x110c7344dcd8b4e) (w 0x15345c24dd5883a 0x378601188cc9bb7 0x324c4d14de991d2 0x5ec0bf86229bd7))))) (q (q (q (q (w 0x37d61a080ec82f7 0x1642332c29b0cc9 0x1b240be45919422 0x5fc0bc85fe82fb) (w 0x164632f85908bff 0x12fa508c5691b55 0x5e42db4dab894a 0x2adc5604df782fe)) (q (w 0x2efe2b08bbe9c0b 0x5fe0bf81791659 0x5f6213842102f9 0x78e30981e30c21) (w 0xa943bf83b70f09 0x18463948d2a876f 0x4ca2e7c5550b9d 0x161c53041338106))) (q (q (w 0x1352309c5450a6a 0x2cb6298854719d6 0xd4a706c5971afd 0xd4e181820f06da) (w 0xdb66688e2f0705 0x362634e84491b11 0x10e2ec8e9f0085 0x26ea04cc0690131)) (q (w 0x1b82308c4a10c22 0x38c63d38e2d938e 0x38de53c89c71ddd 0x170c12583570c25) (w 0x184e1c2837f0b8a 0x268a720c1891551 0x252a72bc0070a82 0xfb411c4e5b8a0e)))) (q (q (q (w 0x396e72d86aa9cd3 0x1d8e0db85d90ec5 0x39ae3c682a50a3d 0x355232cc1b70cb1) (w 0x11ac05f4e6f877e 0x2bca05fc1670192 0x3562235c0fd0bea 0x35dc2094e6f9cde)) (q (w 0x2a860c08aa09ce3 0xf1273ac73d0215 0x341c278852108da 0x11c42764e81895a) (w 0x15740054e898c3e 0xfb45da4e918ade 0x3a4e2ec8d68976b 0xb0a6c2c5611b09))) (q (q (w 0x12c467f42c38656 0x3a9e18b86e299ff 0x11fa757c45f14e1 0x11fe2e285c108b6) (w 0x3a4a2e6c5030b99 0x165c6ec4e938312 0x3ae61f38ec09d67 0x173275ec55d09a1)) (q (w 0x38426845cd8aca 0x10f41cf4ebf8962 0x1314066805f1d83 0x42c6438111025e) (w 0x3363a187551516 0x3b2e01980d30751 0xd74766c2a51465 0x23a276ac3251d9f)))))) (q (q (q (q (q (w 0x150451689e993d2 0x3b9e3298bca9db3 0x3ba620e84270af5 0x285a628c58918a1) (w 0xf840054a0d941a 0x2f4c2714ba19742 0x2f4e07e89bf168a 0x35c2775ce31173d)) (q (w 0x3bbe1568e4f0952 0x20da134c269043d 0x239447b84b91a0a 0x124c32a45538aa6) (w 0x4140818dbe8cab 0x140754d079a0e 0x1c9440c8ad09b7f 0x1a2c12082689033))) (q (q (w 0x2e2120c3030d1a 0xcd41cc426997be 0x3bde15586e295a3 0x202c2ee8a6518dd) (w 0x246a637c89f1b16 0x21a43648b69144a 0x120c24c848d1062 0x19c4568491b81fa)) (q (w 0xdbc4348705053e 0x28946f1873b16d2 0x23bc0db80fd113e 0xbb446088e918de) (w 0x215a434c8f51616 0x1a2c41886711dce 0x1b2c3648c131b9e 0x1cec79e4ef9913e)))) (q (q (q (w 0x28944348de302ce 0x6dc472891b1df2 0x230407e8c6f11de 0x23d44748b0b05da) (w 0x246e2d984c890d3 0x23d2434c869113e 0x14044724a258d56 0x239a585c8f5144a)) (q (w 0x220c47a85531532 0x21a658588e910d2 0x1aac43484b91401 0xd8c62a486991ea) (w 0x206442e488386c2 0x23a240cc6fb10c2 0x2394500850104ce 0xd1433686ce84cf))) (q (q (w 0x18e44d74b0b866a 0x26be08e81548c73 0x31565e682890669 0x2892637cb5f02ba) (w 0x154c43488f904ce 0x3f447e426791ea 0x162407e863890d3 0x99c59d88ea944b)) (q (w 0x2142133c8e511ea 0x2ff42e44ef9891a 0x11ec2de45c98512 0x13bc29486a89df7) (w 0x1aa2069c0cf01a6 0x134c2928e8101ae 0x177425680d309a2 0x35e3258c3481a7))))) (q (q (q (q (w 0xfd2354c78b0b89 0xfca6e2c45d1b8a 0x26f21f9cec917fe 0xd7444149bd93ae) (w 0x2ffe69b88549107 0x34de27d84ad09d9 0x1032740c9a514c1 0x125c6be4ec98892)) (q (w 0xef40458454892f 0x19bc2d78ade877b 0xfc61f884f09afb 0x13c603583e50f81) (w 0xefc25880df09a9 0xfc608283f08f83 0x36fa090c1211819 0x3a642974c0d801a))) (q (q (w 0x1adc1b84dbf899e 0x2b6656c8b189d33 0x1ff451688050ed2 0x26dc4e38b2a9e13) (w 0xc422683cc9657 0x1c0c3658efe8063 0x8dc12e46cb8d16 0x123c04c42378606)) (q (w 0x9764ce810c8133 0xe7a1dac01f0769 0x267626084bf0872 0x2b0a786c6951ad1) (w 0xc9444544b7896e 0x5e470d4ac39202 0x12cc58b4f13917a 0xe60718038962f)))) (q (q (q (w 0x3c5e46580071199 0x17e2791c91f14ad 0x295c4444f25878a 0x2202799c9391292) (w 0x295e46588db14ae 0x25a279bc4a115cd 0x303279dc959000e 0x12bc26984cf0aba)) (q (w 0x3cfe13d8b9e9e7b 0x1b84125843514c1 0x349462f838506fe 0x3ca617b8f289e87) (w 0x1d7e1ef875f0381 0xb827a2c53103f5 0x1b6a0e0c2df0382 0x3d26191837d0452))) (q (q (w 0x3d2e2aa85611089 0x128407e8b0705c5 0x3d3608d8154960f 0x1102787c5a71e1d) (w 0x5e476542338466 0x486159812082f3 0x380a159c0e91671 0x13f443244418a06)) (q (w 0x2a3e1768a8e90cb 0x3ae259cc4b31c19 0xe046e84e0389fa 0x228e1c088a29ba3) (w 0x902706c3ed1d11 0x16bc4de4241846e 0x3a261958f22937b 0x1d7a75cc62f1e51))))))) (q (q (q (q (q (q (w 0x18c441a475f808a 0x274e21689d2906b 0x3a4a6eac44b1ba9 0x9ec5d64e938c4e) (w 0x185613d8614975b 0x364a721c0fd1c85 0x189c3b1420b8416 0x364e1928eea8ec7)) (q (w 0x3992050c17b0141 0x315c7a1417b8416 0x399606f8a528417 0x143e31a86330a1d) (w 0x3b2e152826505c1 0x186a06bc3bb01ad 0x186e343862104b6 0x1fca693c6c91a4d))) (q (q (w 0x3123f9c5590b36 0x2a9459f40c58646 0x3bae4058c8c954b 0x1a7442b825b0c41) (w 0x1886243847684b7 0x39a415e83bb13a5 0x194c22a42bd9c06 0x88c2f7408d811a)) (q (w 0x44e089815288ab 0x2624e9c3c30bf9 0x7c6b44099810a 0x108c57981e7076e) (w 0x6242ec82a5036e 0xd745fb8eb695e7 0x36ce06f8db297ef 0x6940ce83f90c35)))) (q (q (q (w 0x30d460a85dd0c3e 0x14e40db8eae87f3 0xb8469584df0a92 0x27044df84bf0202) (w 0x128439e873b145a 0x322230dc2a501fa 0x1ed449f8a8b0aa2 0x29641ef8bb30f0e)) (q (w 0x74c1ea845f1282 0x34ac26f81af036e 0x24544e089bf05c2 0x18c75282a50942) (w 0x1c4a4861b021a 0x393a2a8c0fd1286 0x39ec4ce81d304ca 0x15443bf87d714b2))) (q (q (w 0x186c752810d00c6 0x128448a8943054a 0x1546003894901fa 0x3f46958eaf09bd) (w 0xd746e6894a933b 0x313447f4dcd86aa 0x6dc4a082df1b9a 0x154447280fd05c2)) (q (w 0x12e44a38ee1128e 0x161c3af4dcd89b2 0x281c07e8d2b09be 0x252449e85410942) (w 0x12845034e03800e 0x24f400389490a82 0x3ccc1768d10940f 0x804024894b11fe))))) (q (q (q (q (w 0x137c30585810b12 0x250c4538a071a56 0x232400384a10972 0x3734701893d128e) (w 0x281e07e82df05c2 0xf5430586231281 0x1a74472831f0c22 0x252c2d38707151a)) (q (w 0x25244a1835d0402 0x34460d78355000e 0x344447f82ed154d 0x37344648947140e) (w 0x3f416f82e106aa 0x251c54688e4940f 0x37e2503ca07054a 0x29c43c48e2100c6))) (q (q (w 0x38847a48a60954f 0x1fb43f287af138e 0x6dc0da8aa71a56 0xb8c2c7858d0362) (w 0x3f4250835d0c7a 0x3446031810c954f 0x1a4c16c8f490dc5 0x20a2371c2ad0556)) (q (w 0x239417488a702ca 0x251c47f88c90aa2 0x1d0c24d825c9b9b 0xb8c14387910fe6) (w 0x25041aa866f036e 0x23245f18bbd0e06 0x9762d3815f1caa 0xa1c3378487166d)))) (q (q (q (w 0x302472a825d0d92 0x229c2d38ee502be 0x222212ec0fd1296 0x2524250825d04ee) (w 0x1674458425d800e 0xb7c37182e284ef 0x173a371c91906ba 0x2cec4a445cf8b36)) (q (w 0xfce30e83f29163 0x1876204844919f5 0x1e325dec06503d1 0x380e1708df9965e) (w 0x14ba757c5651a95 0x3462297c11d0ab2 0x28f268cc4af0aaa 0x22c44cf4f238c1e))) (q (q (w 0xb8c0ed810e9e53 0x26c439d87ed0e4a 0x9a41aa80fd1bfa 0x25e464986690b02) (w 0x3cce46d899f1e52 0x1c9c0328d6710f5 0x3d0e0db80fd117a 0x14a46ae88431db5)) (q (w 0xd5438487050d3a 0x1a745e045299e86 0x22f47a38c090e0e 0x100c3dc887a9e87) (w 0x68c393860100ca 0x3d0c60483550c9a 0x6dc29486711e8e 0x267c35588bd01fa)))))) (q (q (q (q (w 0x3f40db8eca8a53 0x252429488f71d97 0x3ccc4c78627130a 0x3cce46d8931132e) (w 0x29265248ce30fc1 0xa944d887291cf5 0x162462688f701fa 0x3ca44bc8f331346)) (q (w 0x2442394c99f11b6 0x3ccc4d1872914a2 0xc22394cf2912f2 0x16242ee80fd17a6) (w 0x3ccc4d18729130a 0x263a671cf2912f2 0x24c44cb8ce31d96 0x1ca647b872911b6))) (q (q (w 0x338e7948a5112f1 0x205657b881510f5 0x267c3948ce3145d 0x2962394cf331346) (w 0x1d143b4810d03a6 0x3f44d88b430fda 0xeda517c2a50942 0x265c76543b78766)) (q (w 0x23dc46d81891262 0x338c73588f699c7 0xa9446d81b71c3e 0x16246f54ce391ee) (w 0x267c79489790b02 0x338c4c78a2f1bd7 0x342a47bc8db11ee 0x294424c89a30cd2)))) (q (w 0x313435589110a16 0x1fb43a28af710f6 0x22f46f580fd1362 0x3ca44bc84b909b2) (w 0x267c4c788f711b6 0x10f7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(3,16979255381),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,1026920227353051177),(18,7674638256168252850309),(22,544755279439118145865691381904),(23,56825601668094157741260933),(24,116561655931021),(27,139102516584605),(28,59244043621148172366184581),(33,108210667240147478123126831),(36,6235476935654773530676),(42,999908529421893767),(51,19948751844240868136501252),(60,57181517570055),(62,1148557008704020642),(67,68916741670855888258367620),(70,8117504253867792375965),(72,4482949852765715331848118853501061),(73,1067447680156934276),(75,1216014784571498502),(76,7564070381717485133959),(77,139103590383803),(80,1139537714083315900),(84,113260906021007),(85,7674777890300112208007),(89,9334957830937624461457),(92,1121527164602957921),(93,229254349103186),(95,62569032400989367489888392),(96,1076480171736342663),(98,1441220604597739537),(102,129660983916861619886694429),(105,4685803661178187157829537433280644),(106,1117016417478754461),(107,127008962617545),(108,572008834085126182),(119,1612349146651205673),(120,1148544912331382946),(127,154484739457046),(128,1396163716596441095),(131,127008761045158),(132,414377900465373192),(137,703217044707568014481454235677),(138,1270064574820999191),(143,9224371956933029240979),(144,118210050556051),(146,9224371956933029675195),(150,9335079439123485098071),(153,56825896815999337094086801),(159,1139534415682822360),(162,8228238752157111845004),(168,42374254146951490229057084915230965917),(177,1139536614974398665),(184,3456788386828941772213592664506104151971774468),(185,314468809833471633322033012780),(186,1031442526463664276),(187,1139536614571647144),(188,896314743211597958),(189,2150158271677774314969489882955825),(190,140202431127715),(191,15369609379),(193,11363757328498919055401),(197,107598235323386772274356229),(200,10773132750418941878276),(201,10773348923201055662084),(211,810742502202318980),(212,16711688361),(213,1026915284316102788),(214,1026919682362613892),(217,2150190453584401461496005454520324),(220,140204712902846),(224,93702598165043754723098630),(228,108202661339683947062591529),(229,126455112851590),(230,126455515504774),(232,1013431976379195590),(234,1148557006153965730),(236,1139531664957227170),(239,108211847831768195333365839),(241,886463599641382996314285588558),(244,3837138962656239206408),(245,14093884496543492988990),(253,1013431976714281105),(256,6235476935654773530689),(261,63144820480369490933441471402446692412),(262,127007486189744),(266,1148557006153949346),(269,1139527816666431645),(270,139102986395829),(271,102266259734690),(274,37782769240641937435402317),(279,11363685274753373192237),(281,1207024624592855044),(283,105016045478050),(284,127008962633926),(285,851282595832701090),(287,130855843766437),(288,114362028630178),(294,1396172513494843433),(296,170427658133519),(298,136902083936309),(300,128452426897000134244352014),(301,77078282337941328869294242),(302,8301935645462205489237),(306,93997893635188841955999766),(307,12953485364),(308,9408961004756473987169),(310,932349588282925222),(315,1013430876934693071),(319,32038895664264827462058000),(323,119860593524936),(329,218257487486980),(345,1031441425005715589),(346,102266662445202),(348,3579082725450198794288),(349,27807507699143586621923340),(350,1040457423105220809),(353,1387177408263913501),(354,9335178527113125241013),(356,12545173129390964834357),(366,391848905870377013),(377,139103724535895),(380,170428396429350),(383,155039394127890),(384,1878069770868924493),(386,1022439175633813654),(387,9408654724793481052317),(388,3375126),(389,1022421581635739802),(407,1040453574143418569),(408,127007485902934),(409,869298644079485090),(410,869298643609600157),(411,1139516821281841314),(415,114852565098905084663398469),(419,139102986444973),(422,1139531664151920802),(425,9408974489714014150812),(434,14462814842529937571886),(436,1148524020670759074),(438,122113314174702019280207913),(440,4612235510914549719069),(442,1139531663682060445),(448,16980418723),(463,3689691126247949647876),(464,262474421489161483201370275844),(465,32039670540121858879045636),(466,123709488177287),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,1459212463857246217),(475,93393320049419584153231401),(478,71334740861516989435453573),(482,1031444175731146949),(484,65894242622850078675615876),(485,571992890159792166),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(492,13208337187768711634951),(493,21104029996757999467943174895263260718),(494,1468220762757849094),(495,1468229558850871302),(503,999917878962151559),(504,1040450275608510599),(505,9408961000908049268936),(506,1035941177416278150),(507,1035945575865442438),(508,8781713155606768681141),(512,9150557956290641444996),(525,15053020595190753755202),(527,923326993851793540),(529,10957937993567776972841),(530,932334193106534532),(532,572013784035156033),(533,986377388634980484),(534,119860593524899),(537,193520556818509),(541,1639370194458026028),(543,15053034108739421585474),(544,1013427028241260745),(547,15973589168),(551,507587455961990950708201242668),(554,107598382910851810972803117),(556,936844940499099784),(558,1148538315999994054),(560,2251609936497299083896645445173292),(561,193520556802127),(565,391846156487131144),(570,131401304367238),(575,12988021090698809409552),(581,11364509455475414466564),(587,1148541614534762641),(597,136354543165644),(603,1017935026518900883),(606,1531274456680013892),(609,1017933926738911410),(612,1148539963723497629),(613,8449626718586067517589),(622,614084758006532751171349880980),(626,136903493492920),(628,113812943798447),(629,71335072920924164893999236),(632,69218862422775455957721223),(646,124826276807624029391618052),(647,229260254863442),(651,76472860093848946206097584),(652,186923352809557),(655,229251731570724),(657,18790621189),(660,42374254099901606863175343440927563817),(661,42207532655818064223487422742362464392),(662,2793559),(663,9224385468831423414429),(669,32988905897992),(677,3837386685927465205798),(680,900767759934595113),(681,136901278269492),(700,1135030266232471708),(703,1013428677307343008),(712,21103746043025966528323443807335579714),(713,1139536614907257008),(714,1396172513696170031),(731,1031448573777617060),(740,1139536612759576738),(742,68010268667072701447536797),(743,1013430327178862752),(749,981897982156013608),(751,15436906723),(753,837764099563708551),(755,51509735027119074660946957828498800644),(756,9408979010358152020125),(757,2988723844902211919876),(758,1139540463332327612),(762,20736819208),(763,9408839381174900383916),(765,1139536614034833596),(767,139103590449315),(774,153948272066601),(776,391859901523525685),(777,479170744280076426255796122605867265130540),(778,292768063391186961),(779,11474370266987869290534),(781,84931650991375521872781353),(782,68916926151808524284928198),(784,8781663611061588770958),(790,4685936921012739637289),(795,14943123743887035875332),(796,4686035996358532907030),(797,563003285440045109),(798,572025878461734977),(802,1639370194458083389),(803,1639378441399271473),(810,139101979672721),(811,10331113540514049720342),(812,1396172512890789910),(813,1135037413527748780),(818,106115221495971),(819,1648386740299874350),(827,1139540462795194525),(828,140204511453359),(829,1144045712428351662),(836,1062963875161890992),(839,13208422760010325221414),(843,17114456257),(845,127007486189734),(852,53332488618006),(855,1855552871975321687),(862,1720444883154198590),(864,1387164214124494853),(869,9408911456362936213666),(871,1135037963283333292),(875,11806479217057159716926),(879,37783433354946639397535773),(881,63144820938417884861338469122250555396),(882,486445391383273513),(885,8707894651362471190696),(890,15503483006),(894,1720444882952626235),(902,1751936540138848260),(903,423386199433068552),(904,14020088513049064480837),(905,1787965337157812228),(906,227053312294950),(907,1751958533056086060),(908,1823994134176776196),(909,1842008532686258180),(910,959366236768223379),(911,1878069770264739893),(912,1531279404817883141),(913,1769972931565568044),(914,3547447),(915,34087410778120),(916,9297915686063780323413),(917,6308946005),(920,3318029),(921,572017632392921147),(922,136354073288905),(923,3350799),(924,3481873),(927,3449113),(928,14020088513050138124341),(929,3514649),(930,3547417),(933,3318043),(934,3350811),(936,3416349),(938,3514653),(939,3547421),(941,3252517),(943,3763487110844574400551),(945,3984960646211441074212),(946,563003286044205141),(947,77078171657462043473445021),(948,3547445),(949,124825649438156246720233486),(950,1035950524204638342),(951,1783483730447679532),(952,126035017979635242799349786),(953,1819512527466643500),(954,1842030525603495980),(955,4686035998008270356542),(956,14499618272979467206722),(957,32038674262801896899411984),(960,31133418946813199999688726),(961,186923151433779),(964,3763487110841554223108),(965,2891798),(967,3449143),(969,3210102802481169088534),(970,238050911698966),(971,14942340130748496445506),(972,1878068121400131634),(973,139105000005852),(974,1031448572972146821),(975,140201625485474),(976,4624934147632914851794182187778205),(977,1026900988382969956),(983,3547457),(984,3252549),(986,3252551),(987,139103590449316),(988,129756332138641),(990,3252585),(991,1860113648220643415),(992,8449599694788474675347),(993,8449478080004202184840),(994,77078356084374783311388834),(995,4685909895568832315421),(996,14610298737421724516418),(997,109960961769604),(998,954843394345042004),(999,864771401797632064),(1000,32039854998555396720312336),(1002,4685936917165254262831),(1004,2941269),(1005,1265580222956011612),(1007,95668787273862),(1009,8302025743298780012704),(1011,3449175),(1013,136904298627124),(1015,38387896273771601955954735),(1016,311992929976338370547801489474),(1017,123709756670109),(1018,1134987379439861884),(1019,1143994578694602878),(1020,1860056471401144342),(1023,9335174024613211054177),(1024,3514721),(1025,963850593599782998),(1027,1035908187637710950),(1029,1148544911525945506),(1030,3449189),(1031,3481957),(1032,125907840303268),(1033,127001042673703),(1034,5679698669139727563829363631382569),(1036,38387896273771601955635238),(1037,3481959),(1040,210560637779990),(1041,1008886589873487968),(1044,8301904129064598519968),(1048,981897982156111924),(1049,1117023562760503398),(1050,4095636594410358423596),(1051,1139528367697461300),(1052,1860053722890649650),(1053,129756332417199),(1054,76472860084835697019748486),(1055,76473745609631424151191720),(1056,1031448024021803144),(1057,125909249663177),(1058,136354073264332),(1059,8449622214435878797445),(1061,7674624745369370738828),(1062,9150598491436335333533),(1064,125908041703600),(1067,1148555905367113890),(1068,11363649245956354228265),(1073,88514981232656),(1074,1013430876867518665),(1076,436900847076171858),(1083,127008023109777),(1085,9297915686063578996821),(1086,1711498158918287452),(1087,1148541615004549255),(1089,38387305766268417840873500),(1091,1148557007630278818),(1096,423386198091218992),(1098,12618969216239284699143),(1101,8302025743848468717728),(1105,1139548709803647145),(1106,75566055071188231870718099),(1109,4686022494354066022438),(1112,138555177050236),(1113,140204443983974),(1114,1148544363783618662),(1115,1148541614803321039),(1116,1130525566690705558),(1119,124809201172684),(1123,12545047024752906125317),(1128,1144051208039678036),(1131,68725987008597),(1137,846777897163571333),(1142,17046683732),(1145,32038969451239472898433028),(1147,9297969753449839648853),(1149,1139516821416157346),(1150,3579091739247999860758),(1157,140200551743650),(1158,1540282755714834454),(1163,9335083936125573103778),(1164,67),(1165,1148536115432800413),(1167,562996686692442141),(1169,436895898468384797),(1171,50583239688214),(1172,50583239688200),(1173,1540300898059345990),(1175,136349240836228),(1177,436895897662758920),(1178,1585320401457242129),(1179,1148548762098712766),(1186,1387177408666705956),(1195,1013428127954239645),(1203,3457034751262653465548171999537449819902935058),(1210,15089914069593136472110),(1216,1531292598890307652),(1219,136349105856521),(1221,218271849136132),(1226,14020088513050138288205),(1228,3763563672035219521540),(1230,846783027168961058541601914886),(1234,12618036870511105556559),(1235,130855374028945),(1236,53332622934038),(1237,563003286044188694),(1238,563003285440184342),(1239,8191340761509778399374),(1240,1540282755446382614),(1241,27917623313),(1242,4685909895569302265918),(1243,3416421),(1244,51682885550102),(1245,20670021685),(1246,9408911453064871403718),(1247,3383639),(1248,3383607),(1249,2547993),(1250,4161183766),(1251,3416445),(1252,4612172460519632535612),(1253,37783433354953239219109968),(1254,4612235516962065334364),(1255,4612235513113774637133),(1256,136903493484640),(1257,1031448572972007557),(1258,2293847),(1259,140203706269907),(1260,9335034403677772824780),(1261,1589840493758890006),(1262,1711436585126060123),(1263,1540282755446104086),(1264,1130524467246309524),(1265,468430991934406697),(1266,170428463489046),(1267,140204713017564),(1268,12544749839404973596724),(1269,3383679),(1270,3137917),(1271,6936791011218812985484),(1272,1013428127551529110),(1273,7969952822025367224453),(1274,7969952822025367494789),(1275,169329153187869),(1276,1387154319325175837),(1277,126456656355462),(1278,140202699489480),(1279,106115691282594),(1280,119309091897396),(1281,119309897203776),(1282,140204712886460),(1283,1396225846989742165),(1284,136350247157824),(1285,2531613),(1286,38387453493361539474448406),(1287,9408695258289840373905),(1288,68010268680581851062206621),(1289,9408843893572164190248),(1290,37782510954696409709248534),(1291,4686022494356415168604),(1292,4685968444013859700798),(1293,1148544913472061602),(1294,15034155104),(1295,3449141),(1296,1148536666665402518),(1297,64987179143083960426365063),(1298,572025878663061566),(1299,140204511518913),(1300,1396185707030372393),(1301,47832917049397),(1302,3416405),(1303,423386199433322537),(1304,136903493222440),(1305,292768064666509362),(1306,1391648023146627120),(1307,1040449725718405270),(1308,3449173),(1309,27808430166961558508511244),(1310,115465033918161135642271766),(1311,4612235510912603635741),(1312,8117540287063797637321),(1313,140204713017532),(1314,999917878962102407),(1315,1148536666665328775),(1316,15090972427600531890199),(1317,14906410421716554948637),(1318,292768063861080086),(1319,176475643224100),(1320,572010484829167681),(1321,8117540287063462060180),(1322,4685909894469455093782),(1323,76170148811899393718763560),(1324,20669964324),(1325,139103590645948),(1326,139104060145843),(1327,1148539963723579554),(1328,262470492037476332793191841836),(1329,1148557008570138820),(1330,77077433585028865186873501),(1331,846777897163399315),(1332,1148538315932745878),(1333,7933005284632488460420),(1334,172884213794315999365151217887529065201710),(1335,3579051193653321220108),(1336,32040297760945562395926534),(1337,106115624304785),(1338,972890232944377992),(1339,64079746868077093224218708),(1340,3416373),(1341,139101979771037),(1342,2793781),(1343,3136315825087020679204),(1344,6174728277),(1345,1139511872942481555),(1346,114861087508177387602452557),(1347,972895731106521223),(1348,210560839303216),(1349,3514709),(1350,16711590057),(1351,1121502421430075528),(1352,3383655),(1353,139104194699472),(1354,1022439175701061830),(1355,9335065933273479381197),(1356,68725315903517),(1357,828761849185280148),(1358,1148554260462125260),(1359,125907840344228),(1360,90713266470934),(1361,1144045712428294318),(1362,1135037963283595461),(1363,3456788389986304574258017345795780560430637074),(1364,47832312872979),(1365,10478313637150787346444),(1366,869295894495019144),(1367,122113314269300151913250860),(1368,1585335794821480533),(1369,170978420703292),(1370,1139534415481471191),(1371,3121461),(1372,4612235510911798231069),(1373,122609976541310),(1374,3121509),(1375,1391681012522254396),(1376,14020097521897922011165),(1377,7822284264151601283133),(1378,7969952819276588228756),(1379,1396185707835703334),(1380,571992890830897190),(1381,62870636653085369849487496),(1382,1071976571437711533),(1383,11843278096073809510408),(1384,58337681351883070110957725),(1385,1445724208050700348),(1386,972894631259349128),(1387,16711852233),(1388,102770058298488782059905053),(1389,274854729019115366590001463342),(1390,1724930340168548422),(1391,140204713033950),(1392,3137847),(1393,4686022485557972975654),(1394,8449626720235536687237),(1395,4612068869479248314397),(1396,76472675527316920062967965),(1397,4612235516961729716306),(1398,1139514621721690274),(1399,123709488177345),(1400,4612235510914415722556),(1401,38387232159458098866987049),(1402,1040457422299799716),(1403,153937466695697),(1404,139102919516317),(1405,175930383802416),(1406,170428463489062),(1407,1139514621251829917),(1408,4686022487209388245054),(1409,136900472635432),(1410,3514711),(1411,391859901523542054),(1412,1148554259522642124),(1413,623991603678498999639297245341),(1414,250083535267882063511752671273),(1415,188572754493532),(1416,3579091739247999860806),(1417,4612235516959917588540),(1418,4686035998007800537158),(1419,1139534965237276850),(1420,1531277205324840989),(1421,9408956488511255027847),(1422,1855551773201891413),(1423,154487894016080),(1424,194069977014277),(1425,1711437685778513980),(1426,8191210155471317213334),(1427,169881056804944),(1428,1139547059999383758),(1429,126035128867289459990233148),(1430,527425932573040667241065750621),(1431,1878056573507878953),(1432,125909249663172),(1433,76473819473161766634635465),(1434,4612235516959917514800),(1435,15973613741),(1436,1013430327178879111),(1437,16711950537),(1438,16711868629),(1439,1135037963283595468),(1440,50583239802902),(1441,3468379744108309430294),(1442,227055460081702),(1443,136904298799288),(1444,14021056788618216644668),(1445,869298644079460514),(1446,423386198426689574),(1447,292766964349321224),(1448,572025878327337020),(1449,1711436585125765173),(1450,8117526762517664342163),(1451,1927609366165815349),(1452,851279847053607069),(1453,990912328840544404),(1454,186930197921877),(1455,869295894964748445),(1456,193528073035868),(1457,1711436584052219964),(1458,1585335794821341201),(1459,35738288988177),(1460,153934379532305),(1461,1139532216055480348),(1462,69219341839917903522791509),(1463,563003285440004149),(1464,563000536660975669),(1465,140203706245310),(1466,9224371956933029675165),(1467,140202431127709),(1468,14905446628856040898589),(1469,139103590695076),(1470,2531609),(1471,1441220604597878813),(1472,8449599696438547423365),(1473,309517049934625056153391317009),(1474,50583374045206),(1475,140204713033918),(1476,1585320400853245969),(1477,9371909852130196578344),(1478,140203706269883),(1479,8117553784115428565140),(1480,1013431976379195542),(1481,311992929939422362203222278210),(1482,1441187618913329169),(1483,869295895300382880),(1484,35738154827798),(1485,7637857366808617689224),(1486,1396185707835727894),(1487,1441220604597764125),(1488,8043748802220925706402),(1489,8523404687681584226503),(1490,1585335794821480477),(1491,1139511872942645421),(1492,7674638264415596716168),(1493,1531292598487629853),(1494,468410098126192657),(1495,1062975420436652196),(1496,1148544913740849359),(1497,127008962560166),(1498,8523409190731657134287),(1499,1013430327178879174),(1500,14905446626656480772125),(1501,109960826789897),(1502,3837138962656239206417),(1503,8302007727800557576352),(1504,125909249466541),(1505,1013428677844271264),(1506,314470321470415540720478142508),(1507,5838905380),(1508,1013428676904648840),(1509,129756131041456),(1510,869298094524874912),(1511,8302007725051778171037),(1512,869298094524874897),(1513,1860113654864396375),(1514,9224227824150620029085),(1515,8117414171977224265876),(1516,139105000005820),(1517,1035945576267300947),(1518,1535796200598241372),(1519,140203706310846),(1520,1022420481855627428),(1521,140204511650014),(1522,1022418282630906004),(1523,1139534415078727881),(1524,7674750854956036792455),(1525,8449437547608159789189),(1526,1441187619047596049),(1527,9408852906269715611783),(1528,66497856797758229383905413),(1529,8781650092015966797969),(1530,1148548759816642722),(1531,572024230267854908),(1532,6494006103054195196039),(1533,102769025321361849212117070),(1534,1139516821281816738),(1535,3121174),(1536,1720444885033402430),(1537,1148539963522252962),(1538,1135017067729657917),(1539,1396256087116570646),(1540,1148539962448511138),(1541,136903627702356),(1542,98966516703367),(1543,118209647976595),(1544,2293779),(1545,106115355779234),(1546,129757876101284),(1547,127006881996969),(1548,572010485097603134),(1549,1585336894333083733),(1550,9335083944373252595860),(1551,20804255763),(1552,9408956492909435797708),(1553,12618969110135272095766),(1554,7748727289401961281181636551303190),(1555,69825498636373),(1556,140204712845505),(1557,140204377366732),(1558,103366442524835),(1559,1148555358832525474),(1560,8117540287063797440669),(1561,1139531116745236676),(1562,129757876101316),(1563,9408812373322977894601),(1564,9150544413602230616196),(1565,1441321209911746605),(1566,136354408882380),(1567,981897982156210240),(1568,1720545490481061935),(1569,999917878962176023),(1570,1010196854899879905402200621122),(1571,1130504673687797908),(1572,62871559003799854209179781),(1573,1148524020469465248),(1574,16711688373),(1575,423386197755600918),(1576,4686035998008136097852),(1577,1585335794821406800),(1578,7121271972100975100061),(1579,208915598762076),(1580,990910129817329812),(1581,8117535783463566090397),(1582,4686022485558174400572),(1583,1711436584052072507),(1584,1711436584052023325),(1585,74961075566961964667256977),(1586,53332622835720),(1587,136353871487108),(1588,1720444884831576111),(1589,623989487689483388551901184148),(1590,114361021358189),(1591,106115221438621),(1592,139103590383780),(1593,981897982156251301),(1594,28790038545),(1595,810733704968315012),(1596,170427591024662),(1597,262474118076930293647676858374),(1598,114859759342597481028878381),(1599,1117003217700716560),(1600,1148547662855405744),(1601,140200686092433),(1602,9150490364358582894632),(1603,18790817797),(1604,841831266974935055394060419076),(1605,154485544763414),(1606,140203236393136),(1607,13134568226422474448964),(1608,1855538575371026473),(1609,1148554809681100897),(1610,9335043396581295685780),(1611,619038332069025138612641415348),(1612,881516070503235683983752314957),(1613,140203236507838),(1614,1071983720075550921),(1615,1148544913740849353),(1616,1071983710746165256),(1617,14094897809210108289103),(1618,1441221708136063035),(1619,108312969494662),(1620,18790817799),(1621,1121515618656649256),(1622,1148555359436914878),(1623,1148548762367148230),(1624,454892702778335254),(1625,1148557008100360354),(1626,35737684910102),(1627,136351858360373),(1628,140203236311206),(1629,564564738657323847749649629316),(1630,8523395679381877997718),(1631,140204712927439),(1632,9408978983966718836893),(1633,140204712566957),(1634,932341890627543180),(1635,93700274433761563279679538),(1636,269902968788186869195566759980),(1637,14020462341507165143132),(1638,1148557007496118429),(1639,197366498344998),(1640,14905446628855839596585),(1641,1148557007496159389),(1642,981902380337037398),(1643,35738289143830),(1644,140202632118434),(1645,9408839380625144430749),(1646,4685968442362645954608),(1647,1121527164602982497),(1648,1139547059999326365),(1650,122408425186410819356295234),(1651,76473265944715673285705885),(1652,119688342092277903713206338),(1653,959366236432547868),(1654,292768064666484758),(1655,4612122903329531731990),(1656,544758000333999643855835906182),(1657,968391031363379333),(1658,972895731106570441),(1659,1062972121566273712),(1660,972891882211819653),(1661,68916741666351189388239046),(1662,14905541226988472623148),(1663,972894630655205523),(1664,436900847076155474),(1665,136903627710648),(1666,16711868617),(1667,8523395679932774629508),(1668,1720444885033402462),(1669,1148548760823152785),(1670,1148556458747240655),(1671,140204712829133),(1672,153934379532293),(1673,936844940499099788),(1674,17114808495),(1675,64382089111547529435299997),(1676,1031448024424554697),(1677,1441221704109383721),(1678,129757473218736),(1679,1540353673946374166),(1680,3579091739248268337174),(1681,563003285842878486),(1682,14020966716625669070893),(1683,140203236532443),(1684,1013431976379097248),(1685,188022327492678),(1686,1126026915805282482),(1687,8117526774615043907717),(1688,32988906012694),(1689,8781650092566125265071),(1690,15385156583352496177205),(1691,1121518367436087494),(1692,990910679573217413),(1693,436895897662758934),(1694,4686035991409254170653),(1695,3547223),(1696,1531277205324726301),(1697,12655038445049581412374),(1698,1121523315975774305),(1699,140202632265903),(1700,1013431976714756297),(1701,8117540287063193264261),(1702,1139534415682797725),(1703,1139547610292125864),(1704,1148544913740783817),(1705,140202833731774),(1706,8449559153044570308740),(1707,837766849014022289),(1708,8449581680390569533588),(1709,1148555355477000287),(1710,17114456254),(1711,15089828501748629823497),(1712,136351857418281),(1713,15237483539476121313302),(1714,17114833071),(1715,1148548760353390737),(1716,31435797993673398306619428),(1717,1396185709312221237),(1718,4501446951832616607794),(1719,972891882211803271),(1720,1400686560898859058),(1721,38386973823958132034338845),(1722,1013430876733251777),(1723,119860794826885),(1724,8302034753246813757597),(1725,16711950551),(1726,140204712845519),(1727,999917878962176135),(1728,169333179818037),(1729,1040453574143393927),(1730,1013428677710028960),(1731,1540287703718486023),(1732,1139535514053419196),(1733,140204444541154),(1734,1148555910400819431),(1735,15101239496),(1736,102769025321356900939972684),(1737,4612172457769041264669),(1738,1616862089576857638),(1739,18791194632),(1740,14314894102872073764880),(1741,1139528917520589001),(1742,1387177408264028189),(1743,972891332455989384),(1744,139102986592444),(1745,8818611126460476784800),(1746,8191286718314249896071),(1747,8301958157414907936913),(1748,1040457422433755271),(1749,186923151433747),(1750,1148541614803255456),(1751,69521204585161854402232454),(1752,9408852908468806017232),(1753,990910679572783251),(1754,1071986467646464175),(1755,127008962543780),(1756,999917878962077875),(1757,5838962741),(1758,140201759989950),(1759,340319257460493890709275695937201821098118),(1760,1071983719337238694),(1761,1396185707835703318),(1762,631418941461512557183219908808),(1763,140204712960188),(1764,62871706577752443885592712),(1765,7563957791726800871560),(1766,8301935645459588227136),(1767,140201625723056),(1768,1139536613699035293),(1769,1031442526463713481),(1770,9371981930071911170222),(1771,569519521424225367597751271558),(1772,999919528296767638),(1773,562997787881611286),(1774,140204712960220),(1775,1441220604597878837),(1776,8412679167448890220630),(1777,1860038328989302806),(1778,981901280825409620),(1779,9408654726442077364369),(1780,8412679160297299820596),(1782,72241804197143180798927044),(1783,252559716987521837668862312452),(1784,16711950549),(1785,4686036004055785652309),(1786,64080189734067643522105476),(1787,125908377215139),(1788,1400675013006606377),(1789,4686036005155297280085),(1790,227055460081726),(1791,9335178522162974015650),(1792,14020088513049064284205),(1793,3726481021160122531862),(1794,11400659863431165681693),(1795,2547734),(1796,3355754518),(1797,14093884498193632993367),(1798,8523413694331284504783),(1799,68725315739701),(1800,4612235510914549817373),(1801,1540340480276619286),(1802,1148544913942175945),(1803,18790817809),(1804,140204712763580),(1805,139103724937380),(1806,950360688592978068),(1808,15385147574503235821645),(1809,1531292599292977237),(1810,999917328870719511),(1811,2535563671855448907461402672087084),(1812,8449599694789079015572),(1813,136903694753961),(1814,1878069771338743868),(1815,1819512527936544812),(1816,1445724207111176252),(1817,382494994657707949527098180014143256829974),(1818,1144044063160664238),(1819,15385147558008749203492),(1820,139103322087600),(1821,139101979811997),(1822,8301940153461960220805),(1823,123314344747336099095494722),(1824,454911394677334035),(1825,6308945958),(1826,136902083248192),(1827,136903493419072),(1828,74961702850860256048349344),(1829,1013431976714739913),(1830,999919528229519510),(1831,170430141087763),(1832,15385147574503101579341),(1833,1148555359436914863),(1834,1013431975707672733),(1835,9371513496330056687701),(1836,999917878961578119),(1837,139654688579710),(1838,47833118318621),(1839,2576128491667288936085707345477676),(1840,169328817692725),(1841,1022438075987951764),(1842,66498890031623881197068435),(1843,8412679160296561352741),(1844,127008962699471),(1845,20871290916),(1846,139104194502857),(1847,567041827846181653771925487748),(1848,8043753304170949574789),(1849,124833028351989302738337814),(1850,3407894),(1851,572024229797994543),(1852,139103590547632),(1853,1387164214124494889),(1854,8744747577974843482260),(1855,119687567288493311217205314),(1856,3813571725788089097428966604677465285943738412),(1857,170430141284405),(1858,1387164214594281513),(1859,5838979125),(1860,68725181423645),(1861,1396172513494868009),(1862,38085074315869460290175015),(1863,954875284611965077),(1864,995412629462950021),(1865,3800484180133484576809),(1866,15385134050510213890067),(1867,238048294379556),(1868,4686035998008270037021),(1869,4685909891719535009814),(1870,114860939934220949031329852),(1871,13208337187768711503919),(1872,17614238560735380151424580822902341649),(1873,51510140682745135012031167555195731990),(1874,153937466695687),(1875,20771337532983820851159295846537904132),(1876,139103590645924),(1877,14020088513049668362285),(1878,12544240884268099321933),(1879,8302007727800288780421),(1880,8302030241949530955840),(1881,1013430327178879126),(1882,945862663279975253389777682526),(1883,1720444884832075841),(1884,32945590051500394952376348),(1885,77078171598924046625570973),(1886,8080646798916378140820),(1887,990910679572979859),(1888,3689659573012676001796),(1889,227056332455986),(1890,1387144422915153961),(1891,51510160965148391581751650419803832326),(1892,8154397742015547228296),(1894,35738289143861),(1895,69823350931509),(1896,140203236565158),(1897,139105067114692),(1898,572025876515299357),(1899,2576135922632181341784726577864765),(1900,126038412712005298064891956),(1901,1135026966690889852),(1902,1035947774888738918),(1903,106113677393948),(1904,1121519466880598216),(1905,9408906956610593087650),(1906,17114579119),(1907,112713432170669),(1908,1135030266232430748),(1909,1148544912532709538),(1910,14020088505352482988085),(1911,549493036447744019),(1912,14905446628856040955950),(1913,6198808639032118452264),(1914,101167217795220),(1915,262463237486290336104581316612),(1916,125907840344240),(1917,12986944728738600443921),(1918,153933104422919),(1919,102266461036706),(1920,783720904035377307),(1921,9408965503956914069638),(1922,12684288053),(1923,140201692627119),(1924,13023838211936069525533),(1925,1148540514217754688),(1926,31435797926119403896061988),(1927,140202699489376),(1928,136904298725440),(1929,127008962273404),(1930,4665511347147453021144332090482857),(1931,1139528367697362984),(1932,1139548706112372898),(1933,20771439044079435217917081348699865134),(1934,126034354081518715711144013),(1935,1013415480079679516),(1936,9372022476213258363054),(1937,7748727257969004527485739950465046),(1938,8707894651365021622478),(1939,954875284611965063),(1940,16913277052),(1941,136900472733736),(1942,56825896815999337094086789),(1943,428359293447726618612752400430),(1944,1824030971037630470),(1946,17114833103),(1947,4612077878327770497053),(1948,1139547607807819828),(1949,139104865665236),(1950,8080646798915438805127),(1951,11806479192864413949969),(1952,169337474687012),(1954,1013431972486324317),(1956,114859759342613973703311405),(1957,1117016417478811854),(1958,8191210155471317213326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244439d82e91029 0x268c2c48a511bc6 0x3ca44bc88bd0a52 0x3f40db88f7133e) (w 0x14a643d88db1292 0x62c20d8e4f0e35 0x1cec4db8f1d1382 0x17640db84a10e7a)) (q (w 0x1d8e0c287628317 0x1e42c1818b13a9 0x6dc250854b07ae 0x17bc32381e48317) (w 0x3a7c4168773030a 0x3444171871b0e32 0x20243928f1d1036 0xab4155873b0ec2))) (q (q (w 0x378c3f687e50fd2 0x17640c589b11686 0x3f403c8529130a 0x25e42508931132e) (w 0x21ec0db87291e52 0x19a4134407991b6 0x1b242d68706830b 0x2754719872a8317)) (q (w 0x24c44cb84a101fa 0x24420f2cf2912f2 0x267c03c81e50352 0x794546855283cb) (w 0x25e203cc99f00f2 0x1a6412641e59e52 0x12fc52489ac849b 0x160c2c384a10836)))) (q (q (q (w 0x314c76c87fc84d3 0x128429684bb0862 0x239c474883700f2 0x14a64f488e68977) (w 0x28b43fe82691561 0x20dc03c84bb0a52 0x23a447088f111ce 0x42c6af811084d3)) (q (w 0x190c71883848977 0x196a294c2750646 0x9a2229c24308a6 0x18f2134c4b90a82) (w 0x3b9c418454b8b12 0x3574601818b0522 0xaac6764647913e 0x26fc61147298626))) (q (q (w 0x2094315472b9382 0x231c38947618f2e 0xaac16c8f490ede 0x6f43028799055a) (w 0x6fe4e38a2d037e 0x2f3a16cc2971aad 0x16842e5460582be 0x107421385748b97)) (q (w 0x355401485b68fd3 0x321c38948158d46 0x150425e481b8ede 0x20c61ae837e897b) (w 0x323a41bc6530d0d 0x19343dc487b957a 0x2c543038dfa8f73 0x1d942a9489f8b12))))) (q (q (q (q (w 0x23a450087eb11d6 0x22f635588e50a02 0x150445e84db1681 0x280428088e90942) (w 0x1fac47586ab11ca 0x301c0df44db8aa6 0x2c1c3d787250e8a 0x3f427087ed0fca)) (q (w 0x23e4470864706aa 0x9a44608049113e 0x136c588858111e2 0x23a413388df0942) (w 0x239450085410a02 0x1fac47585530d56 0x6fe2c08c928093 0x237c2a5886911f2))) (q (q (w 0x23ac2a9854104ce 0x23a450084a10fd6 0x23bc35588e50a02 0x3ae436e40498092) (w 0x9a6041884a84cf 0x91226dc5470b89 0x82c2e240318062 0x1b622a9c547064a)) (q (w 0x16f62a285bd086a 0x191e14f849917d1 0x24a024c04911e9 0x152478d40938486) (w 0xe6a121c20918be 0x122199c3970666 0x125477547eb9696 0x227e24a8f149097)))) (q (q (q (w 0xa9418e8a35057d 0xd0e1a18048917b 0x179a388c4390e21 0x17745e048c181ea) (w 0xaac1b08770918f 0x132c16b46bf8d7e 0x150c4ad44cb97c2 0x16244ef8cec8ee3)) (q (w 0x15745c748df9a86 0x3a0c07e826491c3 0x94c3888a6091cb 0x215437d81eb098a) (w 0x1e1c3b489eb1516 0xcd2388c6b70efe 0x16bc61048e786d6 0x23a61568ef68b5f))) (q (q (w 0x256a475cc5516bd 0xcca477c96b00f2 0xcce1748b9713fe 0x3bd435985071be9) (w 0x4c00488a7185a 0x24aa199c2e90666 0xccc02448f18c1e 0x39ec1db8e928667)) (q (w 0x19413f43b7854a 0x23d63908c8884ff 0x8ea47bc541097d 0x101c5568a8f04c2) (w 0xe6c1ce83030482 0xbb414d86650d66 0xc0e2c48e988477 0x29541708ec31d19)))))) (q (q (q (q (q (w 0x26ec07e8e830652 0x1c942508541054a 0x388c3eb87e10ed2 0x1a32332c377073b) (w 0xa7c24c83991dc6 0xda46d1870491f3 0x18042fe864d0d3a 0x21c40328929075e)) (q (w 0x8ec46688ad11f2 0x2c7421d84c491f3 0xb843c689c1145a 0x1dbc3ba8293105a) (w 0x17744b181b71cee 0x23e44b686b716da 0xc5c0c08e67030e 0x296473d8183061a))) (q (q (w 0x23344b285411376 0x332a0c3c2a50476 0x21c4348829f0932 0x2a2c42a8e17097e) (w 0x61c3c387690e86 0x8ec2a08665119a 0x368c52141879232 0x7560ea8215170e)) (q (w 0x21c210ac8ad12da 0x1e1c3a18e170166 0x22b448b8e6714b2 0x14ac438443b800e) (w 0x44470b80f300b6 0xafc3c387430216 0xc341c6838717fa 0x22b410a86f30876)))) (q (q (q (w 0x23bc0038f17054a 0x61e11d85b9030e 0x378c3df81b712a5 0x253210ac58901fa) (w 0x2da4437452b9e0a 0x8541aa873b14e6 0x8562c480fd0c72 0x2544416c1b71c05)) (q (w 0x23bc179891712a6 0x22a415b852b042a 0x14ae4a680fd054a 0x21bc17089c315ed) (w 0xe644a9829f036e 0x232c1b780fd030a 0x3c1a47cc2a50476 0x222c43783350932))) (q (q (w 0x29e43a18d9d16d2 0x6dc170878d0f22 0xe341c3818512a6 0x25740ea88ef11f2) (w 0x232c15280fd0a56 0x8ec0c388a9129a 0x61e1998ad70d5a 0x8a451482f904fd)) (q (w 0x37e457981e70c5e 0x189c372862d0846 0x79e0db82a50312 0x9fe1528df91d15) (w 0x5ca0c3cd05030d 0x128c1d88e010b16 0x131435b86fb1a12 0x21544a5865d11ee))))) (q (q (q (q (w 0x362c05c89eb1516 0x25043bf87870ed2 0x250c48a83b714b2 0x38d217cc1890a82) (w 0xe244ff836b0c9a 0x378c39d8af68847 0x385a316c58901fa 0x2cf449c85410fb6)) (q (w 0x1bac31f862d1276 0x304c436811b0616 0x229c15b839914e6 0x1adc55c88891192) (w 0x16f466446e5854a 0xf5c25386db0306 0x2d0c424877f0ff6 0x162407e8de3169a))) (q (q (w 0x2dbc49c8b3d1276 0x1adc1528943122a 0x108c37244a7836e 0x24fc253830d179a) (w 0xddc4a081b703ce 0x61c4648333114e 0xd5445544a78de6 0x197433683350dca)) (q (w 0x2ae444488a719be 0x2bf22dec2a50d6e 0xbe460546e59cd6 0x46c316830b1276) (w 0xe645398c1310da 0xa9455c8889114e 0x1adc0c486e506aa 0x1f6e1c68b0a8dcb)))) (q (q (q (w 0x229c2de893f0dca 0x2ae444488c90da2 0x16f635682a50d6e 0x1dfc38889eb0d79) (w 0x150452c8329062e 0x289449d46e596de 0x24543728939167a 0x2cf449d46e59286)) (q (w 0xbe43df87119272 0x46c5b4830b0e76 0xe6414f8c1310da 0x1f6c372835505b6) (w 0x1b4445385e10312 0xa9435b8ab91112 0xbe633f86ea85b7 0x18fc60f8b531d8d))) (q (q (w 0x216c60a8725138e 0x1b9437d818110c2 0xcd417c839906aa 0x337c2ee865d0cda) (w 0x16f40da82db127e 0x2ae444484a70d5a 0x245445382b70d6e 0x232419982a51286)) (q (w 0x1b2414342db830e 0x19341b487051b7a 0x2fd4342868b088e 0x275438844a7914e) (w 0x36743c38743019a 0xc3419a88890a8e 0x4422dec2a5114e 0x2222372cd9d16fa))))))) (q (q (q (q (q (q (w 0x215c35286e517aa 0xa5460982f91776 0x229c15b8399053e 0xdbc33888c9054a) (w 0x24fc25386710b7a 0xe6217cc94b1192 0xdbc2f088a714ca 0x2aec26444a7853e)) (q (w 0x252c4538af71276 0x16f4253886c8b7b 0x202c62544a79296 0x251418681c91282) (w 0x29e454888590306 0x229c253873d0e76 0x60e0c4894b054a 0x24ec55d836f0225))) (q (q (w 0x1e1c07980fd0eaa 0xcac2a38d9d1962 0x252c17c81831112 0x61c15288c905b6) (w 0xa1a089c1a90666 0x15b4342868d08d2 0x5dc2e486490ab6 0x229c2a88939025a)) (q (w 0x3343c341839192 0xc341a489bb1112 0x17840bb85fb0a62 0x24ec59e89391192) (w 0xa4c67440cd8306 0x1a4438082df02ef 0x131425f83550762 0x2ff429883990e42)))) (q (q (q (w 0x72632e866d03b2 0x150c5fd858b0b7d 0x1a2c57c84791112 0x19540e48877050e) (w 0x2a2c4008e1710da 0x1e1c4e089eb0e86 0x79c73d89410efe 0x2cf449c80cd127e)) (q (w 0xa944a1891506ee 0x232445381d51296 0x25240d481831276 0x60e0c383330226) (w 0x39ec4368c750f0d 0x3340c1893f053e 0x44c4a481a91192 0x44e1998187054a))) (q (q (w 0x25e40c1c61b13a9 0x141c4af894f000e 0x25cc46786ab0a02 0xccc089823b1676) (w 0xbb44758888830f 0x12846e6894915ce 0x13fc49c893b000e 0xa9445383770a0a)) (q (w 0x37346f889388393 0x61c49e81c91c56 0x7261bb83330226 0x7240eacd7b1275) (w 0x44e0898187127a 0x5844448bbb0dc9 0x6a446482a502ba 0x2cbc49f41878226))))) (q (q (q (q (w 0x21b470b80cd0e7a 0x252415288c902c2 0x33608981a9030e 0x10ea0c3c6991681) (w 0x12e478b86ad071e 0x20b44a941c99a0a 0x254415282f301fa 0x2b5c15b88cb129a)) (q (w 0x1ab20e4cd050392 0x7241c08917071e 0x23341ce88ca8393 0x62c6f241d9919e) (w 0x199410a895d1b9e 0xe4477c838b071e 0x25cc0c1421595ae 0x2cec56b8215129e))) (q (q (w 0x36740ae888c8307 0x856152873d14f2 0x85470b816110e1 0x140447781d90306) (w 0xddc56b8b3b0d56 0x2d042a68ede8307 0x253a10ac0fd0942 0x257210ac21502ca)) (q (w 0x44c10a86650a56 0x60c3564215819a 0x60e08980cd0392 0x5944468ac112bd) (w 0xe2c5ef423b82ba 0x25b43568d8b0cd2 0xedc42a89630476 0x253415282c10ed2)))) (q (q (q (w 0x186a11dce6712c2 0xa9425089d51d86 0x212c0c2894e85b7 0xbe6454895312ba) (w 0xb6e4ea82db0e75 0x222c0b38af710dd 0xa9439d877f1b3a 0xbe437982148667)) (q (w 0x3a0c1708355036e 0x3f416d83331382 0x724477823b054a 0x34140898183019a) (w 0x57452b4183819a 0x3340e48183054a 0x1a6428f41138226 0x60e08589ad0e7a))) (q (q (w 0x44a0e4cbc51069 0x1a12066c0cd15ae 0x332089c68d1e42 0x1a4458040cd8352) (w 0x12210ac58911fa 0x6dc721423b989a 0x336066823a85b7 0x20b217cce050585)) (q (w 0x166c2974333854a 0x6f462082588723 0x9461b182510cc2 0x1b242d4811f14d5) (w 0x9662d48dd8823f 0x102221dc56114a5 0x118c5fd446987ca 0x54c239814e88c7)))))) (q (q (q (q (q (w 0xaa61548e94829f 0x167443281d10af9 0xf842ce847683a3 0x109c1f081d088e7) (w 0xa5477341d1883a 0x147e2cb8d48894f 0x2f5a21dc5030875 0x5741448c13066a)) (q (w 0x15042a3888a8a57 0x15465d084f48a5f 0x39822bec0270849 0x38dc3fe4597861e) (w 0xf1c005459b8b82 0x16f63498740878f 0x257a30dc8b112f1 0x2adc3a04655800e))) (q (q (w 0x1bae58784e28ccb 0xafa388c3230ee9 0xc7c34c86910cca 0x16f62de82be8ccb) (w 0x106a3a0c5a11a99 0x8c02444bb8976 0xc3c1ac8b0c905b 0x140450e484b854e)) (q (w 0x293c5ca4859927a 0x22ae13d8b9890cb 0x23ae6c5866917bd 0x111a47cca8d0091) (w 0x24ea0f8c62503e2 0x24fa498c94905e6 0x3a4469c494595ae 0x261631d882c92f3)))) (q (q (q (w 0x268e44580e314ed 0x1e44e1c63b0739 0x22544ce49df800e 0x14e44e089bf0e86) (w 0x2dc43bf87870a92 0xc7c25080fd1376 0x1e2244ac00700f2 0x34ac22f8cc7055a)) (q (w 0x26fc5e98ea51a22 0x13043f087d70e8a 0x128448c860304ca 0x395c5a044c181fa) (w 0x3f4250850912f6 0x1e26355894b12da 0x27a60038e2300f1 0x1e263c48d051295))) (q (q (w 0x280615880e105a9 0x28d615281891ad1 0x24323c4c78911a1 0x1e244a548d18b06) (w 0x106020899c8f13 0x2212486cd8d0e15 0x290e00380791bb6 0x1c03c839d11f1)) (q (w 0x24321cec6ab1406 0x3b6a486c6750b6a 0x1e5c44c842f16ee 0x34ac2c3858313f2) (w 0x1d740e080451372 0x23bc7178723121a 0x73c48c8603132e 0x29e415b82f309b2))))) (q (q (q (q (w 0xa9417089bf0e7a 0x3a0c1ab835b06aa 0x3f4085873b1382 0x29e43d68c3b1b02) (w 0x3f4085873d0e86 0x31f20e0c39d0f12 0x1cf43a189c70f5a 0xd5c394439d8646)) (q (w 0x6a40e088f88e53 0x1d7618f8ecc8383 0x103c31280c10821 0x24362d98d068183) (w 0x253a4fcce131765 0x23a417146558caa 0x3a9a474c91905be 0x3512524c9190652))) (q (q (w 0x16c469b4a4f8bae 0x12bc75e4a5387da 0x6fe0df878894ab 0xd541ae81850f11) (w 0x1b645d2826694af 0x21243fd83630a82 0x16243df86391202 0x99e07e86b70a96)) (q (w 0x55604e837302a9 0x5541838b590265 0x2baa099c0dd0232 0x344437141558a9a) (w 0x1e94424873b0e4a 0x3f4695872b0fda 0x23a21b9c4a106ba 0x2c1e446e39a22)))) (q (q (q (w 0x8561ae82148793 0x1aba474cef311b5 0x14c06046af8f7e 0x16d43814047808e) (w 0x23fc2a5894880a7 0x1efe47488c28183 0x23a648183251119 0x24f210ac0fd0429)) (q (w 0x1aac53bc4ff0a02 0x307c654881a951f 0x1c943a28ca51a36 0x206e1ae89190f5e) (w 0xd5430a8d6710e5 0x3f4457866911d6 0x307c55348af92be 0x3adc39988610e4a))) (q (q (w 0xd7435b84a11232 0xec12387de954f 0x90c7a48a711cbe 0x27044e38e210f4a) (w 0x18940d782e30f1a 0x1adc48c86030cba 0xf542c6858f06ba 0x2a9c3ca88608487)) (q (w 0x90e1b982431d6e 0x1e2435b835d0c7a 0x1e44b988cf115e 0x1954546895f01fa) (w 0x1aac02489050a16 0x281c12e4795951e 0x18f44d887ed0e4a 0xd7412148af81fa)))))))) (q (q (q (q (q (q (q (w 0xbac464825d0d6e 0x1244a188af0d5a 0x23fc07e86ab0a12 0x142449d86ab0a12) (w 0x1c49d42438d56 0x1aac28482430c36 0x1e22121ca8f0f2a 0x9761aa835d11d6)) (q (w 0x1aac4a785091271 0x141c49e42438486 0x313435582430a0a 0x31a457d42438092) (w 0x22be1378a4c8f2b 0x34821e4c0110791 0x28fa29bc5830a6e 0x29c61ae8a078d6e))) (q (q (w 0x2244437826f134d 0x324c1aa85811706 0x152c3c48669030a 0x25344aa82431232) (w 0x269e35589390a02 0x1a2c2c0826f1121 0x2a9e12186691926 0x14c41ea830d0141)) (q (w 0x1e243578e9b11be 0x18544378499154e 0x3f44d3895b04ba 0x232c49c8501129a) (w 0x33450188f90486 0x1ffc09640a18d56 0x26a436b85ee8d5f 0x7840ee87a51012)))) (q (q (q (w 0x16046508dfd1122 0x324c49f85d706aa 0xfcc6c58669030a 0x1abc06089490f12) (w 0x13ec464893b01fa 0x23e412180a10a0e 0x28635580cd1406 0x1246f080231955)) (q (w 0x3c62011c2430d56 0x3c4c46382c50cda 0xbac01185dd19be 0x12436880070d5a) (w 0x2522060c0a10486 0x21820eec8ef0a02 0x2d4437d83231036 0xb163c4835d0d6e))) (q (q (w 0x23e46c5865d119a 0x7742a085dd19be 0x90c05084b90182 0x3782357c9650d56) (w 0x90c02486af151a 0x21a2357c6ab0a02 0x15042508a51037e 0x28425c80c103ba)) (q (w 0xb120dfc2430d56 0x177466f8d8b0cba 0x7742a080231192 0x90c05084b90182) (w 0x6fc35789430d56 0x21aa011c049151a 0x37f439d8af71ace 0x61464983550b02))))) (q (q (q (q (w 0x230c13387890cd2 0x23fc280890311f2 0x3040ee80231142 0x1aac06680a10972) (w 0x13ec49d40238486 0x14044a140a18a0e 0x321c4c540c192ca 0x14044a641bf9232)) (q (w 0x2522121c0a11272 0xa1a0eec1dd0a0e 0x35f427385a903e2 0x99e33486ad0a02) (w 0x37fc12083fd182d 0x2762120c6c3140a 0x39b412085211e6a 0x324c17782671262))) (q (q (w 0x3343568669030a 0xadc17980a10da2 0x1e2430188b30046 0x24c4284895e8483) (w 0x8c15b82f30da2 0x9061208a7704cf 0x19ac2d883050171 0x2be453d82871746)) (q (w 0x3cc186831d1112 0x23fc12e89c51466 0xbcc05082a5019a 0x140449e8023056e) (w 0x150c23140b989fe 0x7b41fd8bb284bb 0x20fc3248e1b186a 0x24c401182b70d5a)))) (q (q (q (w 0x8c15b86d10172 0x19c139876e850f 0x44407a80f90526 0x240c0858afb061e) (w 0x1b041158e670352 0x1e944dd82c11cf6 0x1e444e08a790e86 0x258415289190f1a)) (q (w 0x8ae01182b705e6 0x1cfc4008e3f08c5 0x1ea43d6858b145a 0x94c57d8cdd0f4e) (w 0x3e46f7871b0492 0xd745ce8ac7183e 0x1b0473381a91206 0x246430182c11cf6))) (q (q (w 0xadc1798961054a 0x75c63d42c58046 0x2bec088831b1882 0xd74563837f061e) (w 0x33448141d7854a 0x180c07c81d7060b 0x1e1c3a1877f13d6 0x8ac1628a790f4e)) (q (w 0x90405c8267050e 0xadc17980c10486 0x1e1c3a1810b0046 0x99c143822b058a) (w 0x30412182410172 0x2e601182b705e6 0x75e0c78f0d14fd 0x39ea115c5b31965)))))) (q (q (q (q (q (w 0xc3c51942418bea 0x2e605c86aa84cf 0x31ea143c63b1299 0x43473d824f007e) (w 0x1c943a2876913ca 0x1e4c19483170fda 0x3f4250861109c2 0x257c4b9896f129e)) (q (w 0x18ec182403f854a 0x35b2162c95f129a 0x225425086350c66 0x331c5e944e7854a) (w 0x18444dd877f1382 0x10e44ce45f5854a 0x14644b98a7f097e 0x28bc4e184a10202))) (q (q (w 0x1dfc4df89c1054a 0x40652c87871516 0x4044af89850609 0x77428085090c06) (w 0x6242f080b90d56 0x19041da44398046 0x1ecc0ed85f10bde 0x2704407870d05c2)) (q (w 0x1dfc3c2805f00c6 0xa9448c8e7b0482 0x33450141db8312 0x1a5425481da8be3) (w 0x77421c824301fa 0x76e01186ab0172 0x16042c48c930f11 0x253c01182a51686)))) (q (q (q (w 0x90c07e85090a0e 0x12a60ed86ab0872 0x26fc270899909bd 0x6d45248e850efe) (w 0x9060318240836b 0x12a41208e410369 0x90c4aa80fd03b6 0x141c15286030872)) (q (w 0x8c05c86ab03ba 0x280c0d481d8836b 0x1b4c36a831f163a 0x1e344e087991456) (w 0x188c3af85d705be 0x138426f83d508be 0x141c28482a50c06 0x2e435581dd0a02))) (q (q (w 0x76607e81af0046 0x26ec0c6831718f5 0x1da4741824f0582 0x180c0ec87ed0e4a) (w 0x2e435581dd054a 0x1e620c6c1b50046 0x70435b8e0b149e 0x1f9458288cb10be)) (q (w 0x180c01f8d2b1386 0x14042838509054a 0x8c05c86ab03ba 0x1f9201fc1b50bc2) (w 0x1140ec818d0a1e 0x6d401182b7007e 0x141c28482c4808b 0x2e435581dd0a02))))) (q (q (q (q (w 0x1524020418d8046 0x12fc28c850f021a 0x10651680fd056e 0x253c46585890381) (w 0x1e443a18b050082 0x1141708b430f1a 0x180c0c680fd007e 0x141c2848023054a)) (q (w 0x6d405c86ab03ba 0x7042a585f0807f 0x634250894f1196 0x141c28481b5007e) (w 0xfe05c86ab03ba 0x1f9c17081af13f1 0x382c430885d0e4a 0x337c0e0865d0b12))) (q (q (w 0xa944a789511196 0x77428385090046 0x3f401f80b90d56 0xc7c0d489048083) (w 0x233c4b785dd0bea 0x77428480411386 0xfc01180b90d56 0xebc2604041831a)) (q (w 0x25cc4b78db70bba 0x180c08089c30302 0x1aac0ee85090046 0x634020803f0172) (w 0x1160d78e088083 0x8c15283fb1766 0x1044a8818d01fa 0x40601f86ab0a0e)))) (q (q (q (w 0xa940808aa11b6d 0x25440c680fd0046 0xfc35585070082 0x10606688fe807f) (w 0xc3a482ff1571 0x4ac07a80f90036 0x1d54088810b1556 0xcac2a387870e86)) (q (w 0x8c15289191b3a 0x2e401f89488203 0x2e40808948831b 0x1b9430d41b5807e) (w 0x8c15280b9036a 0x1946f78afc83b3 0x45c119820905fa 0x4ac097872f0e8e))) (q (q (w 0xcac48c80f90526 0x1e1c3aa877f1382 0x1b7c08582a51b3a 0x1a4425184a5003e) (w 0x180c2a68ae7098a 0x36743c38a8b0e86 0x25320edc023054a 0x7640ed894f1af6)) (q (w 0x6d605c81b50c36 0x1aac28284fb12bd 0x4044b541d9836a 0x6d459e81d90172) (w 0x13ec52989788203 0xfc47f41b5895a 0x7660c680230c76 0x21c06f83f10f9d))))))) (q (q (q (q (q (q (w 0x13ec01f81b5095a 0x36cc2b78c3e83b7 0xbbc6d487cf01a6 0x76c2ee86b11c1a) (w 0x228427d84ad036a 0x8c15b8901110a 0x1d7401140d383b2 0x4040c680d314ae)) (q (w 0xfc49e40d3819a 0xfc49d80d31af6 0x40618f8ece81a7 0xcac36d8ab71375) (w 0x7041b782ee836b 0xadc37986ad030a 0xfc02041858046 0x6360c680d30a96))) (q (q (w 0x706194822f0db5 0x23fc6f888951271 0x6344a180cd127a 0x34c01f80230c06) (w 0x34c0c2818d8f12 0x6140f88f0e830b 0x138c1ea86690d5a 0xd547418791160a)) (q (w 0x2f8c2c0802311d6 0x34c07e8d8b0d3a 0x114c5fc4185831a 0x1a142e38467093a) (w 0x202c1c5868b088e 0x9840c282ef0fbe 0x2c1427183d51972 0xd542c08e830f22)))) (q (q (q (w 0x19a434e88eb17c6 0xfcc6c586ab0d5a 0xfc05c8023056e 0x63445980fd09b2) (w 0x24e2011c0d30c06 0x2e66f8803f9676 0x139c170860b0401 0x18443bf89c11d86)) (q (w 0x3f4152831f1376 0x3c44250800700f2 0x2a3402480cd0172 0x2e459d81d48173) (w 0x34e17580488173 0x34720c2c6b71669 0x2a8c12f820f0cb6 0x63624a8cfb167e))) (q (q (w 0x13ba0eac5651b65 0x392a0ecc4b50206 0x15c46a541db8ac6 0x156c6df84d083e3) (w 0xb6401242018d8a 0x12cc2d58124845f 0x9064438048824b 0x122127c3410091)) (q (w 0x151c578426185d2 0x15602a83f6858b 0xd04157836717a9 0xbae3928afc85d3) (w 0x63e1d9818f1ad1 0xbbe2c480fd1419 0xbf60b3829f1b91 0xd062b784f91cc9))))) (q (q (q (q (w 0x53a1b3cb2d0091 0x16d4509414f8232 0xfc647180488717 0xe5a1f9c1bd05c5) (w 0x13ca19bc39b066e 0x39c024439b8206 0x1b443df831f0873 0x124454b445f9186)) (q (w 0x19c46da8704893b 0x12d62d98cd88953 0x118a260cd051191 0x6c03344639002) (w 0x42c08880cb007a 0x1d143ab8aab0256 0x1ea439f89d489c3 0x2e9227dc8cd09cf))) (q (q (w 0xe7453088050b0e 0xd5c4ea85370e8a 0xdfc1c2824b01fa 0x39c440854709f6) (w 0x230c46a88c508be 0x13ee02488cd019a 0x143e46485071589 0x10bc27d8ba51102)) (q (w 0x146646680fd0f16 0x236c21784fb0a1d 0x884601450f8982 0x1efc1bf83551c5e) (w 0x2e2c2c387970a1e 0x3f469185190b02 0x230c44e88d5118a 0x10bc26088cd019a)))) (q (q (q (w 0x130446684e711b6 0x39fc00d871289cf 0x2e9455580fb01ee 0x1ff43aa810b0222) (w 0x151c38f8b570e7a 0xa9c1258e8081ef 0x14d46ef83850d32 0x26fc3d682bf1876)) (q (w 0x1cec3a18a790e3e 0x275407dc31f0e7a 0x8c46988d5118a 0x139c06688c3085e) (w 0x92e26088cd11b6 0x2334273c52d13d1 0x92c28cc8cb0a1f 0x138442a424b8982))) (q (q (w 0x1e9c3fe855316ca 0x151c07b871f082e 0x564098815681ef 0x171421b84fa8263) (w 0x23142a380f7025e 0x117c46688c311aa 0x1d44066850f1196 0x3de3a288050e7a)) (q (w 0x1cf407d85450e3d 0x105407b888081f7 0x3ec02484fb01ce 0x8c46988d5118a) (w 0x232c22f88cd1186 0x23344ea80cd0a1e 0x3712073c8db0982 0x365a07bc4270b52)))))) (q (q (q (q (q (w 0x16c2e088050e8a 0x11b428384110b02 0xac4024441588ce 0x130420a88cc8563) (w 0x92c29085db0a62 0x16d446e44159192 0x134425785db0852 0x8c46980cd1186)) (q (w 0x11b628388c888bf 0x39c125841508be 0x237220ac4c1119a 0x334461838b14a2) (w 0x233412584151196 0x1504581438b8982 0x11f44e4441591b6 0x2954465445f8c82))) (q (q (w 0x11b428c44e18a1e 0x3572236c5db09c2 0x314446e82dd06aa 0x11b406688c3063e) (w 0x130446680e70496 0x3312270c8db082a 0x219c11a823d02b6 0x242c3508b8305aa)) (q (w 0x35743818cdb06aa 0x227446a88c50cde 0x26a211ec0cd1186 0x12407e823d1716) (w 0xe2c125846d09c2 0x236c07384c1119a 0x376c58140e7882a 0x39c44088cd01fa)))) (q (q (q (w 0x2bfa073c8db0982 0x80a11ec0851a26 0x2d22125c1ff0596 0x4ba1c5c7e110aa) (w 0xe2e2a6838b0eae 0x1221a5c34b0091 0x65402441a18342 0xad615b82b4832b)) (q (w 0x122167c2cf0091 0xb4402442d385a6 0xb5616a804885a3 0x12216bc2d70091) (w 0xadc075441593de 0x38e071804881d7 0x12206ec0dd0091 0x3a402440e181c2))) (q (q (w 0xb2e165804881d3 0x122173c2e70091 0xabc024419b8336 0xce619c8048855f) (w 0x12219dc33b0091 0x68c024419d833a 0x6960d280488347 0x69a178c2b705e1)) (q (w 0xadc0d641a7856e 0xb1e1638048835b 0x122166c2cd0091 0x2d64024434f869e) (w 0x13865d3804888db 0x12227dca9b0091 0x2f84024450f95da 0x154e5f280488a33))))) (q (q (q (q (w 0x1222e3cc0f0091 0x1e8402445db9986 0x17d64fa80488be3 0x122305ccdb0091) (w 0x345c024461b992a 0x196e67580488c67 0x122357cc5b0091 0x1c7402446d397d6)) (q (w 0x1b5e15b8d548dab 0x12236fccf30091 0x33c402446e59bce 0xde01b80488e3b) (w 0x1222fbc5f70091 0xc1c02447518f86 0x1d765338048860f 0x1223afca830091))) (q (q (w 0x1f402447678ece 0x1e163ce804880fb 0x122179c2b705e5 0xadc64b47898f8a) (w 0x87610e80488f17 0x1221a6c34d0091 0x20a402442b38566 0x1e6615b8c768f27)) (q (w 0x1223cecebf0091 0xe402447a199fe 0x1ece5e080488073 0x30323dfc2b71e79) (w 0xfe402447c3856e 0x1f16623804887f3 0x1223efc2b71029 0x132c02447ff9c3a)))) (q (q (q (w 0x202e50080488997 0x122407cd2f0091 0xadc73748159346 0x20a64638048856f) (w 0x122099c1330091 0xba4024483f9862 0x126125804885d3 0x92e4ac802312a5)) (q (w 0x2982433c5dd13a5 0x3b4c5ec48818602 0x1a342218600910f 0x1adc55c44438c96) (w 0x92c00389629123 0xabc19c82d4913b 0x230e0b588969167 0x1c422fec5530bf9))) (q (q (w 0x111442247118626 0x352c61c48c58a42 0x16642ac81fa918f 0x12b427c8c3683f7) (w 0x232e3488e109193 0x271c2de48cd90d2 0x37c20f45bd94f2 0x12b422048cf9a96)) (q (w 0x2e4469c87988883 0x24ba469c4ad09fa 0x3acc00a48d59af6 0x110427e80cf13e2) (w 0xe9436f88d4819f 0x33e06785a111a6 0x1344067849512ad 0x27c2067c4ad09fa))))))))) (q (q (q (q (q (q (q (q (w 0x15842aa80150206 0x39642be4441819e 0x1092205c4cd0816 0xf84256840b13e6) (w 0x33c27e83a51176 0x16746bd84950882 0x33e0678d7b1e96 0xa454f8eb30015)) (q (w 0x2e82014c4fd108e 0x16421f0c5570ace 0x57c72a440b8a7a 0x378c61284e28883) (w 0x1152266c9eb137e 0x16a438144558452 0x1c03c44e38d92 0x29e451682c880f3))) (q (q (w 0xa9418e8cec8593 0x15f612186aa8a7b 0x16464b1802312d1 0x2f322d4c19d0c01) (w 0x1a3a19bc33711f6 0xd7440c86931b2a 0x234e6ea83d2908f 0x8de5c382370d09)) (q (w 0x25a246dc5ad19a9 0x1e4a46ec903019a 0x151c38f479382ca 0x1924792471f8656) (w 0x225a46fc57b117e 0x2b5c4d0899f0606 0x11aa181c67d0e06 0x1ac44cf88970656)))) (q (q (q (w 0xc0c5d7818103f2 0x1aac4b4430380b6 0x11ac1818a1c88d7 0x1d43cc84f3092a) (w 0x156c2928d59004e 0x120c46f84af0a42 0x102422284950932 0x237a181c3bf081e)) (q (w 0x374c1df8d9b1866 0x356401380748d63 0x227c2e987df02da 0x210424a83bf0eda) (w 0x174c05e868a82db 0x9c3ef8d58913f 0x69a3efc3bf00e2 0x1adc0da48e383ee))) (q (q (w 0x138c4cf88971342 0x180431f867d167a 0x9c0198e710826 0x13ba0dac175077e) (w 0x12b40ba81b50f32 0x2a7c0c082f882eb 0x6d42d988ec836b 0x1ac4290857b0972)) (q (w 0x267c44b8977019e 0x33c35881750d56 0x107406b83f682eb 0x215431f8eec836b) (w 0xb0c0fb87690d0e 0x5b411f890f034e 0xffc3ef8ee908de 0x14c41df8daf07ee))))) (q (q (q (q (w 0x60444b81750606 0x5e469641f7933e 0x237c25785251ab2 0x6d40fb83e31e96) (w 0x1a1a0bcc1750606 0x11bc6d7823f11c6 0x2ca417987350066 0x5e46198c1d0c92)) (q (w 0x5d44b48303077e 0x61436589a08067 0x227c03a863f04de 0x11bc0b6890f0d16) (w 0x267c1ff87df1dd2 0x18046d7876d07ee 0x37dc0198af50f6e 0x2b5c0ba8303077e))) (q (q (w 0x210c420857a8067 0x307415b86a300d6 0x143e187bf1ab2 0x3aa019c3bf0066) (w 0x135c35184b115ca 0xce1df8033099e 0x210c0358d9f0021 0x1a8c25786d70756)) (q (w 0x37dc2678b811b66 0x13c20b6c033077e 0xf2436b83ab0906 0x5d61df8df70962) (w 0x5e6008848308d1 0x1d40fc84e5125d 0x103c20485b70932 0x356406f83a9075a)))) (q (q (q (w 0x15740bc8df702ea 0xefc019816d0ade 0x5d43ef8e7082eb 0xefc019816d0aba) (w 0x5e43c284248067 0x356452a86a30792 0x1e846fb8439158a 0x237a0b6c3bf0066)) (q (w 0xeac20484cf092a 0x37dc1d4841f084a 0x5b41df80330f42 0x5e42468d6e82eb) (w 0x1e1435185f482f3 0xefc0bc8174830b 0x1520bac033030a 0x27fc185405582de))) (q (q (w 0x5b434280551826 0x12642938d19084e 0xb340d185dd1ade 0x10ac6bf8d590c02) (w 0x14843d08df7030a 0x12bc1df8033099e 0x2a4430c405582ea 0x23644ea81b70e76)) (q (w 0x15432e846b131a 0x10ac6bf85dd0bae 0x14843d08df7030a 0x12bc1df8033099e) (w 0x272a02ac3d502ea 0x25dc4d086b70b12 0x19f4381846b133e 0x30cc68c80550c7e)))))) (q (q (q (q (q (w 0x35bc23c85250a62 0x37dc0c2842b1afe 0xcc26785210f42 0x1560ba84af077e) (w 0x1542d486810091 0x35bc355804b00ae 0x1e846fb81850856 0xcc0ba84af1ab2)) (q (w 0x16246324049877e 0x15658f8e168097 0x103c642897710f2 0x14c468c86ab0092) (w 0x126423c84af099e 0x6140ba842b1ade 0xefc01987a11bee 0x21e402a88d88093))) (q (q (w 0x67416584e512ee 0x11e424c80490b6e 0x356426785311ade 0x5d468c84af0856) (w 0x37dc01987a1030a 0x156c46f4033877e 0x12bc1e440498ae2 0x1ac05540558962)) (q (w 0xa6c77c4057884a 0x5b62c08a5e8157 0x11dc5c680a7043d 0x1802053c66f0b6a) (w 0x14320b7c64d0346 0x3f45a2892b1e46 0x5d64f589bf0b12 0x377434184710091)))) (q (q (q (w 0xefc3248d0f14c6 0x24da024c0330a06 0x31b44e641798b6a 0x22fa0c2c6b7142e) (w 0xc1c2b7855d0cf2 0x19bc49b41b58d3a 0x26820fbc3f70eda 0x243a0fcc54b1216)) (q (w 0x37dc11fc1f913fe 0xefc0b7850312ee 0xcc27c850712d2 0xc0e0358750856f) (w 0x1cec4d0816d1689 0x24a0b6caf70c5a 0x14406180c702ce 0x21e414f8069081a))) (q (q (w 0xc0c46c81b702da 0x25a428189771bee 0xefc300816f09f2 0x141c0028af5131a) (w 0x151c71640518066 0xc3408588970e7a 0x18fc2fe84cb0872 0x62c00840938c02)) (q (w 0x268404982f500ae 0xadc0288a030a96 0x37dc006800501fa 0x25a428189770972) (w 0x2a7c01984f90a0e 0x29c4224051877e 0x7e44d081f70316 0x37dc50189690a96))))) (q (q (q (q (w 0x2bd40b784f90972 0x141c4bb8051153e 0x16dc1df80330a06 0x268432e82ee80af) (w 0xe1c2908c030d16 0x398c16982890af6 0x202c07087eb049e 0x21e2049c6a512ee)) (q (w 0x1a2c0b6826b004a 0x1fac1c7838d036e 0x3a417382d511b2 0x15c049892f0566) (w 0x25dc6fb805106ce 0xefc368816f0a06 0x25a457a898d153e 0x1a94019850709f2))) (q (q (w 0x242012c5b70d46 0x2682028c80f1d22 0x398c462870318a2 0x24bc40580e1061a) (w 0x15e351869d06ce 0xc0c3a28af711b1 0x152c2e1890f100a 0xadc38289a10b12)) (q (w 0x13e44b48df700ae 0x180433e84790d3a 0x140c283897710f2 0x1264241840700a2) (w 0x5bc2db86a3004a 0x2732012c033077e 0x1c2a028c6b70b12 0x19c4421869f1856)))) (q (q (q (w 0x10e41838e631c52 0x8fc2988547112e 0x26846fb83bf02de 0x25dc27c89690a96) (w 0x15e01985070a06 0xc1c33888430ecd 0x26841df816f1bee 0x25dc27c89690a96)) (q (w 0x24601985070a06 0x10e404881b51cc5 0x26841df816f1bee 0x25dc27c89690a96) (w 0x24601985070a06 0x271c4028e9d14c1 0x1cf43a2839d06b6 0x2e7a049c10f0e4e))) (q (q (w 0x18640f0881f0f5e 0x16c20683d513c6 0x263432e81b70126 0x24b42eb85dd126e) (w 0x3f469187291326 0x24e192854b1342 0x17e431f8bff0dc1 0xc942c085870126)) (q (w 0x15c0488897119a 0x67446c823f01fa 0x25a41df816f004a 0x141c281897709f2) (w 0x268202bcdf70066 0x5bc2c0858914be 0x25dc27c8969077e 0x37dc01985070a06))))))) (q (q (q (q (q (q (w 0x24e3a286568123 0x1704375880507aa 0x6dc768898c814f 0x151c05340c3835e) (w 0x24a0b3c96901fa 0x24bc1e487ed07ca 0x127c258884309be 0x14c47148e6316b6)) (q (w 0x225c21c80fd014e 0x243c04881a502ce 0x25a401283bf00ae 0x141c281897709f2) (w 0x6dc41940578066 0x20145b04091835e 0x126443c8b690e8a 0x940ce88d900ae))) (q (q (w 0x25dc27c896901fa 0x9601985030a0e 0x151c7148439112d 0x120c02a80250a62) (w 0x141c4bb8057091a 0x1bba012c0330a06 0x143a02bce29059a 0x120c5ec80939076)) (q (w 0x1a7435180571652 0x267c32487b70bf2 0x141c1df8df7004a 0x3d045ec40258066) (w 0x16242e088050ed2 0x120c34e80491342 0x1edc59485f90302 0x140c4bb83bf0c92)))) (q (q (q (w 0xcc27c850712d2 0x1702024c531004a 0x214c4d088011ab6 0x18fc18f8eed18a2) (w 0x1c142908a9c80af 0x2682053c36914be 0x15c48780a700a2 0x180434e863f0c9a)) (q (w 0xefc6fb8a9f0b6e 0x13e44b4850312ee 0x141c024899f0a62 0x3cc2028c0250066) (w 0x69c4df8d871552 0x1fec12b88350ee6 0x285c18b83290536 0x31440c285c11602))) (q (q (w 0x1adc0c08993125a 0x211422b87350b12 0x29c11a8184814f 0x225c2ae856f0e6a) (w 0x268435b858906e2 0xcac6dd40a78a62 0x15740b6c89702cf 0x261c29d4185933e)) (q (w 0x2ac77c88d9053e 0x267c44b857b0656 0x15bc34b88448157 0x25dc05381850156) (w 0x9427c89690a06 0xcc2838049133e 0x2152053c0510302 0x160c2e2820b1d2e))))) (q (q (q (q (w 0x166c3d387fd0b0e 0x29c501831f1c6e 0x1244cf80510302 0x25dc49684b90a62) (w 0x13e428389690a06 0x25a2024c0250066 0x141c27c80519b76 0x12e45018025063e)) (q (w 0x10a44d040a78066 0x267c1798ddd131a 0x25dc25c8a03014e 0x13e428389690a06) (w 0x29e02480250066 0x60427c8bc712d1 0x2ae01280330a0e 0x19fc19a8cb70729))) (q (q (w 0x5b20c2c7050ce2 0x3c0c4d0416d81be 0xcac0138c51081a 0x225c3e180eb0a8e) (w 0xda40c2402792d2 0x26842c482da830b 0x25a40b68027030a 0x1c12013c8d9131a)) (q (w 0x19402589a106d2 0x11e424c867d10f2 0x140c4bb8df7004e 0x267c57a84f912d2) (w 0x1804326869d0f6e 0xefc05585b71cc6 0x141c46c80250092 0x269425d40278066)))) (q (q (q (w 0x14d42a280fb0fca 0x15c18f85bd0cca 0x37dc46c80271406 0x25dc4c9892d0972) (w 0x9427c89690a06 0x1edc4cf8af5131a 0x18fc34e80330a0e 0x2ac2db86010c9a)) (q (w 0x1140ff4027877e 0x225c3e080e5190a 0x3f41528dbb0656 0x25a401280a70536) (w 0x141c3db899f09f2 0x2ac2db8e630066 0x9c0e78049077e 0x26fc2c48a3c804b))) (q (q (w 0x6cc160402793d6 0x12542e6403383a6 0xd2c0d082d4808b 0x12e0d182d48093) (w 0x236202bc1051b49 0x39c79540a79462 0x39626088d88157 0x1a4c18682bf069d)) (q (w 0xfd2073c6f91d6a 0x3ee27f8bb71672 0x39478b80ab11b1 0x109c07d40a7814e) (w 0xc7476740ab8046 0x3ee0d282d481cb 0x364202cc0a500b1 0x2bfa052c4c50862)))))) (q (q (q (q (q (w 0x12343278a7b0952 0x20bc33381e2820b 0x19bc4de416d8f76 0x330425a41859742) (w 0xd3c37841a19aca 0x6d654c80788367 0x74e57780cd1e75 0x74e0e985631ae9)) (q (w 0x74e0e980cd128d 0x78642280231db9 0x33da0f1cd7b1305 0x3e438641f788ce) (w 0x1dc444c41f981ea 0x1c4b6420b8a5e 0x6d4447423592ba 0x2c1e38810847f))) (q (q (w 0x1a6405d87a684af 0xd741868ac906fe 0x16043398d3284d7 0x2c044ec83fb0806) (w 0x1b1410f83bb0d56 0x26c44385310d6a 0x68c2fd8d4f17b2 0xa260e7835d115a)) (q (w 0x31c46a7853104d5 0x952159c94d1bd2 0x24ea15bc1cf06ee 0x73c12a42cd9676) (w 0xacc3c4896c84ab 0x180435584c70a16 0x20b46a78649115a 0x6dc0e782cd12be)))) (q (q (q (w 0xace0118963056e 0x1e244b6826b0511 0x14c445680250afa 0xb344af882d1a9e) (w 0x258c15b81b7039e 0x1ab2135c2b30046 0x24ea144c5fb058e 0x23e4053426b84d6)) (q (w 0x3cd4418896c8567 0x24ea163ca790f4e 0x13a428542ef95ae 0x1aac77f8cd5043e) (w 0x1b14363864f0ca2 0xb3445686ed0de2 0xc0e177826b014e 0x1da44f5825112cd))) (q (q (w 0x1f843eb87dd0e4a 0x3e407a88f5054a 0x3cd44b6835d138a 0x15cc2af8cd508ae) (w 0xc74187831b111a 0x8c4b1891d12ca 0xc0c29882ef129a 0x9ac05388f9061a)) (q (w 0x228c4218cd484a3 0x2f642fd869d0d8a 0x29c186825112c2 0x142a128c2ef04d6) (w 0x2dec2fc8c730776 0x1a7436288a30d56 0x7d4356430b8c92 0x112422287b710a2))))) (q (q (q (q (w 0x350400d8ec083eb 0x1d545458111025e 0x1e1c39e80f901ea 0x23e44dd82c9196a) (w 0xda61d78d7286cf 0x17844a6836712bd 0x37442af8cd486cf 0x14c40fa8367111a)) (q (w 0x29c166830b0f36 0x7d612882ef04d6 0x1e1c39e8a8b17f5 0x115c47c89bb0592) (w 0x25942b9855f19aa 0xbbc4a6826b014e 0x14c40fa896104a2 0xec41d981768617))) (q (q (w 0x35cc4da817799ae 0x38bc1bd436786ba 0x1c6403380ad00f6 0x2a2c088812f0e42) (w 0x1cf407c80f50eaa 0xb2465a87870f4e 0xc2c44688f91376 0x29c48e89650a62)) (q (w 0x7d44b0825104d6 0x236a033c2ef129a 0x32cc4dd864f058e 0xd9c4b688f913ce) (w 0x22b448e89650a86 0xbbc4a6826b014e 0x258412882cd12be 0x25b20fac06703ea)))) (q (q (q (w 0x223445683751aca 0xd3c767806703ea 0x19c18181f5111a 0x25a4033c8dd04a2) (w 0x81610280a683eb 0xb42128c24f05ad 0xa6c053426b8d4a 0x6760ce80a68537)) (q (w 0xb1e49c85431111 0x1e2177c1b11499 0x2b2c1834303897a 0x1b82185c4590dca) (w 0x29a1b3c32b0a8e 0xf9c54a4371955a 0x19b46e0437b993e 0x366c1008ba0870f))) (q (q (w 0x1dd2100c3e9095a 0xdfc1c2835904ea 0x1bb21accd1b12ea 0x3aba1c6cb291666) (w 0x140c0ea438f8a06 0xefe14b824483ab 0xf1e08c80dd026d 0x24ba1f1c4951525)) (q (w 0x5946d643ff9a0a 0x101e066892e8807 0xe9c213cad71175 0x11a66f8892e88cf) (w 0x22ec0bf8b3b0799 0x1042235c3a708d2 0xfdc2ea82a1017a 0x112c06680b90d1a)))))))) (q (q (q (q (q (q (w 0x1254284841d0892 0x8c23583d107a6 0x84446a84691176 0xc0a05ec3a7042e) (w 0x29c40180ef0fb2 0x1fd431d88f91a0a 0x1a0c32e867b13ce 0x2f44118217075e)) (q (w 0x3344508023100e 0x12343e687a3074e 0x112c224841d07a2 0x1f2c233892f07a6) (w 0x84656b87ca81df 0x3414401852d0605 0x1f2a10bc7cd079a 0x85c07783a71bee))) (q (q (w 0x208c1d383af02fe 0x2f649780ef017a 0x4b2077c3ff114d 0x2f42ff8803084e) (w 0xffc3e540ef81de 0x1e410bc80302ff 0x1fd407782a18f9a 0x5f479a842c81df)) (q (w 0x2e4411417d9a1e 0x201c0be87f70852 0x1c45d88a90046 0x2284077817f1006) (w 0x33445d40b98fea 0x33442240b98172 0x2e420f84250856 0x4b446f8d4e81df)))) (q (q (q (w 0xdc282850711f2 0x107c212842b108a 0x211435587f50172 0x2e4212842b083e) (w 0x133c2b880ea806f 0xcf43c540eb89a6 0x5c5b586c3140a 0x208c2148cb50fee)) (q (w 0xdc07e80eb0a0a 0x2f41d6884503c2 0x107c21584250756 0x3bc3e787f50172) (w 0x200c59e892e802f 0x29a00bc2a1002e 0x541e440378352 0x3ae32d88148173))) (q (q (w 0xfba077c6cd0249 0xe0448b41258b62 0x5f60b08646825b 0x11ca04cc15b0131) (w 0x140c5df417f8902 0xa8624982fc8353 0x1e2217ece2100f1 0x1d9403c4303804a)) (q (w 0x8be004822e8703 0x1fba1d3c0cf0a2d 0x18c456d43ab8cc2 0xf363178cc88793) (w 0x2bca099c0130265 0x126c44f43d18c4e 0x24e373809287df 0x29a146c28d014d))))) (q (q (q (q (w 0xa44053428f851e 0x65e0cb80a68523 0x29a0cac195014d 0xa6405342818502) (w 0xbb617680a68533 0x29a173c2e7014d 0xa14053429d853a 0xa0e14180a6850b)) (q (w 0x29a039c073014d 0x1ac053406d80da 0x66e0cd80a680d7 0x29a0e1c1c3014d) (w 0x71c05341c5838a 0x6660cc80a6838f 0x29a0cfc19f014d 0x7cc053407180e2))) (q (q (w 0x7b60f680a683e7 0x29a0f7c1ef014d 0x7f405340d381a6 0x80e10180a683fb) (w 0x72a053c1ff014d 0x73c0d541cb839e 0x69e0e781a68357 0xbd20d6c1cf0359)) (q (w 0x73c03a41ff839e 0x18ec6bd882280eb 0x24bc00b80cd0f9e 0x1bd41d4861e839f) (w 0xbd63fb83ad0cd2 0x1f321d4c31f16a1 0x73e49781cf167a 0x1f3a1d6c0c5155d)))) (q (q (q (w 0x200c00b8e0f080e 0x1db41f741cf839e 0x104c6f6840900ea 0x2d1c24a850901a6) (w 0x1f2c01181cf017a 0x235c411407589b2 0x1f3200bc01700ea 0x1aca00bc0170422)) (q (w 0x5c497407581a6 0x31a43bd4017842e 0x43400e82c0817b 0xa440cc80a6821b) (w 0x1a840718048839f 0x5341a58f2c8093 0x53607181491216 0x13ba108cdab0e31))) (q (q (w 0x30f410bc4f507f6 0xf0c63386010776 0x32241cf43ef8c02 0xc3a481170832) (w 0x1fa001c0cb007a 0x33a410385bf08f6 0x2c6421e83a30006 0x1cb43c38a8b1a82)) (q (w 0xf438687131376 0x3c24164873d0222 0x282c4dd40038196 0x28ea001c003025e) (w 0x7c00d82bb0d32 0x287c56c401d803a 0xc09587531472 0xb2439e8111003a)))))) (q (q (q (q (q (w 0x2fec2c587008007 0x28a457e848b04a6 0x27044f58a39143e 0x761b1874f0ea6) (w 0x2bf414d81af014d 0xd8c3c7801f9452 0xc7448787191772 0x198c380403d8302)) (q (w 0x350421e8d9119d2 0x1f84392801e840f 0x60401e885d040e 0xd8c389811100b6) (w 0xc7448787191772 0x27ac5458206803f 0xb0201ec77f0f0e 0x2ee41b1803d003e))) (q (q (w 0x81a00fc7130e32 0x1e343928a2d10c2 0xbb46818940807b 0x7c011890912c6) (w 0xf457e81bd1452 0xa941958079063a 0xc54193876f06c6 0x2bf41298700803f)) (q (w 0x1f843eb872513d6 0x106420b851d1b22 0x7400f8129022e 0xc9c3b783630e8e) (w 0x2bc2df401d862a 0x7e3978ce900fe 0x4a400f84370b89 0x1f8451687570ffa)))) (q (q (q (w 0x7434882ff097e 0x763a383270222 0x1a441298ce90e01 0x2c6457e81710762) (w 0x27044f582c11a82 0x1cf439d8a79145a 0x1dbc3ac8363003a 0x3e4152829303f2)) (q (w 0x76193831501ea 0x7e4c980231311 0x3344818d0511fd 0x1b0453e8720807b) (w 0x74001407f854a 0x27ac4028ca2803b 0x1d1419381730d22 0x27145a083b10e76))) (q (q (w 0x74493810b1a62 0xe52094c2a500fe 0xa44102417185ce 0xa44142821e83f3) (w 0x440058016840f 0x13fc13b400b802a 0x5621c82508023 0x9fa128c7ff09a9)) (q (w 0x352a13fc1e706ba 0x157408f42bb9d22 0x47e46482bb08ba 0xbb6038806b002d) (w 0xbfe1f581c70c49 0x1bea18ac3251a79 0x178c00b43959512 0x54c0ab81190236))))) (w 0xd963918364873f 0xfee1af86611801 0x1ffc4650d11 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,21103644608691702610871548386971197463),(3,16979255381),(5,14631420108),(8,1121520017039089871),(10,7859182271294428389428),(11,9798992004),(14,21103644608691702610871544537069838340),(15,876646),(17,2040039),(18,15369674953),(19,15237582622516415488022),(20,69219305176157872622583941),(22,544755279439118145865691381904),(23,56825601668094157741260933),(24,584371778990724007074964283556),(25,51177428028172845508226540979454287876),(27,16711688232),(28,59243416400315122732539956),(30,16710811712),(31,136904298889300),(32,16711745600),(33,108210667240147478123126831),(34,8302034749398053027997),(35,69823509836049005923197063),(36,1130498624762978356),(37,8449455560357066211380),(40,136353803632693),(41,140204511707343),(42,117112150016204),(43,8191322756459131043975),(44,7637843850511506276487),(51,139104932773974),(53,110510113611816),(54,79723788017704),(56,110510113595432),(57,110510650499112),(58,136903693598760),(60,8322211925),(62,1148557008703864884),(63,454914145603985413),(67,68916741670855888258367620),(70,8117504253867792375965),(72,1117023562759479335),(73,76472712488368409553420340),(75,1216014784571498502),(76,923348435066822791),(77,139103590383803),(80,136903762026582),(82,102769025321356900939997262),(83,792724804889280552),(84,113260906021007),(85,1121520016971981000),(89,9334957830937624461457),(92,119860929085644),(93,229254349103186),(94,7748194942241065057763209997778960),(95,62569032400989367489888392),(96,136903761158230),(97,1148554259789586471),(98,1441220604597739537),(102,2040001),(103,123709488275657),(105,136901613223976),(106,1117016417478754461),(107,127008962617545),(108,572008834085126182),(110,86321663205428),(112,117107988783156),(113,86321663090740),(114,69823350874141),(115,7748643116132403840903512268324958),(116,117107988668468),(117,671110017394835484),(119,120960977658043),(120,1148544912331382946),(123,9408875425917187055816),(125,8449455560355388366900),(127,154484739457046),(128,69827377504309),(130,77078356178946527195316381),(131,127008761045158),(132,414377900465373192),(134,11364455386441161293829),(137,9372008965413839175854),(138,1270064574820999191),(143,631415616694129672019758039197),(144,118210050556051),(146,118761685901447),(148,21103644618596734340791626040391147549),(150,1139536613296578748),(152,8191210138977971642510),(153,77077212075463598836686900),(159,1139534415682822360),(162,8228238752157111845004),(166,77076068386338228367564852),(167,7637807818416422305939),(168,42374254146951490229057084915230965917),(170,4612235516961259929629),(177,1139536614974398665),(179,68725315641373),(182,7951590967784583843016944327966766),(183,125907236134964),(184,7121298999746991915048),(185,314468809833471633322033012780),(186,15237582615368918433796),(187,172881056715544448626274825735525833883708),(188,1148548762098589886),(189,2150158271677774314969489882955825),(190,110513871790215),(191,8781663607213298098318),(193,4612122914324044087318),(194,631415314462674765064131125410),(195,50583239548950),(197,17114554558),(198,5152356030628971475908617729310921),(199,31435797993682744155455493),(200,10773132750418941878276),(201,10773348923201055662084),(202,95118829191208),(203,95118829854760),(204,125905692565544),(205,90718635196456),(206,125905154768936),(207,125905155432488),(208,1148557007630123165),(209,125905692565556),(210,125905155432500),(211,774709854475821097),(212,1013427027905683616),(213,1026915284114505769),(214,1026911433608568873),(217,1139540462862049332),(218,5839167517),(220,140204712902846),(223,26644512809),(224,114859316620756203868667949),(225,96218475716648),(226,127005338427432),(227,127004801294376),(228,2576140869556192473976843096408108),(229,126455045472297),(230,126455515504774),(231,1031419433564831784),(232,9298172441277165543580),(233,16980385985),(234,1013427027636887699),(235,31435797935126603150802949),(236,122060287959187),(237,1139534415682773193),(238,138555176984700),(239,108211847831768195333365839),(240,119860593524838),(241,125359426822244),(242,16912449632),(243,4685936921013477875753),(244,3837138962656239206408),(245,14093884496543492988990),(246,101716034101288),(247,91820295004200),(248,9335025395928023670917),(249,101716033871912),(250,16980295766),(251,129757339050160),(252,828757450198941736),(253,1148541614735728785),(254,828759099600830504),(255,136352328261673),(256,626464763231352861892042875042),(257,828759099600601128),(258,828759099466383400),(259,102266460979240),(261,1135023664799686749),(262,127007486189744),(264,122416283436329225825599492),(266,572010485164728385),(267,8191322758109136986262),(269,1139527816666431645),(270,139102986395700),(271,102266259734690),(274,37782769240641937435402317),(277,1148557007966101666),(279,7674683292164526555269),(281,1207024624592855044),(282,1144053407936053374),(283,9408979019155319005346),(284,127008962633926),(285,16711688244),(286,626460531585038719437711319185),(287,1008892084881121365),(288,1148557007630123060),(289,136903760986196),(293,14227914836),(294,1396172514904227881),(295,106115556941876),(296,66498779274586697919266868),(298,136902082994217),(299,1031444175261040773),(300,1148538315999994006),(301,77078282337941328869294242),(302,871612556682229075378531115037),(304,136902151184436),(306,93997893635188841955999766),(307,292768064599400498),(308,7674624745370176069774),(309,1022420481855356980),(310,932349588282925222),(315,1013430876934693071),(319,572013784303312937),(320,106114751782952),(321,97318524297256),(322,11879702568),(323,64685353331873199203819573),(324,76473745600614878980382772),(326,106114751766568),(327,97318390079528),(328,11879686184),(329,218257487486980),(332,106114751537192),(333,12953460776),(334,11879456808),(336,923344037020311688),(340,15385134050510213914643),(343,12550823988),(344,12013690932),(345,16710533160),(346,102266595065909),(347,136893560168489),(348,3579082725450198794288),(349,7969952819826344042629),(350,1040457423105220809),(353,1387177408263913501),(354,4612235510913610252317),(355,954873082635100253),(356,1878051627853119541),(357,101715899752500),(358,136904298905686),(359,846777896962129972),(360,846777896961998900),(361,828760198978109492),(362,846774597487591476),(363,846777896022474804),(364,102266460979345),(365,56631157776425),(366,391848905870377013),(371,106115287646248),(372,1126006022265348148),(373,238048428597286),(374,110510717607976),(375,2398355979150572199958),(376,136352328261685),(377,139103723774005),(378,1040411787265081470),(380,4686035998005518434333),(382,1878068120661958733),(383,1071983718397173800),(384,1878069770868924493),(385,9408979014205167648820),(386,136903559659584),(387,9408623198495906701364),(388,3375126),(389,631412290155629643059306758196),(394,572025877857574941),(407,1040453574143418569),(408,127007485902934),(409,463926290513469462),(410,869298643609600157),(411,1139516820946174112),(412,103916399468596),(413,139100906020916),(415,114852565098905084663398469),(416,7933059331129169125523),(417,139101174472756),(419,139102986444973),(421,103915459944500),(422,1139531663682060340),(423,139100905775156),(425,9408974489714014150812),(428,123624471543818438381576233),(434,38085074315869460088864812),(435,14020088505352818434077),(436,59544282525911106542075933),(438,122113314174702019280207913),(440,869295894293446696),(441,314474552821451150514035630121),(442,1139531663682060445),(445,9408879931166081867977),(448,53332622893141),(451,1040449724912885926),(453,562996686692261900),(454,76473708648580486564225212),(455,1013427027636887685),(456,1126023616599310493),(458,4686022494354267422768),(461,999917878962077843),(462,1265580220942393389),(463,549702807765550169408197017732),(464,262474421489161483201370275844),(465,32039670540121858879045636),(466,123709488177287),(467,9335065929424181969072),(468,572025878327337013),(469,4686022491058282995759),(470,1000352270494192435406595129361),(474,1459212463857246217),(475,463926292661051433),(478,71334740861516989435453573),(479,8707709974639616860300),(482,1031444175731146949),(483,8117414157133615882292),(484,33551455035463848864268334),(485,571992890159792166),(486,32946918338680239438708780),(487,1026932878649892996),(488,4685936921013209440297),(489,1026937276964839556),(492,13208337187768711634951),(493,21104029996757999467943174895263260718),(494,1468220762757849094),(495,1468229558850871302),(496,76472860120872193237770402),(497,1139541562978214089),(503,74962108710752326002483364),(504,846777896961876020),(505,1396172513494818838),(506,1035941177416278150),(507,1035945575865442438),(508,8781713155606768681012),(509,14093884498193162969135),(511,129756265242800),(512,9150557956290641444996),(513,1148541614803255489),(517,1416267479735343670697610428981491993435193373),(522,6936696433976699617332),(525,15053020595190753755202),(529,76775276079233289346818210),(530,932334193106534532),(532,572013784035156033),(537,193520556818509),(540,117108525670452),(541,1013427027905683604),(543,15053034108739421585474),(544,123709957972125),(545,125907840139428),(547,15973589168),(551,507587455961990950708201242668),(553,138554371768461),(554,13134550210374361554989),(556,936844940499099784),(558,1148538315999994054),(559,37782658542159797596684305),(560,2251609936497299083896645445173292),(561,1062255322732177637712996302933),(566,851275997957562420),(570,131401304367238),(575,12988021090698809409552),(587,1148541614534762641),(590,1139534415682797773),(595,112713432309933),(596,1148555359772344495),(597,136354543165644),(602,140202162356386),(603,1017935026518900883),(609,1017933926738911410),(612,1148539963723497629),(614,15238051006223309529110),(621,1585335794821365789),(622,614084758006532751171349880980),(624,1139511872674177076),(625,140203706245335),(627,6510272597),(628,113812943798447),(629,71335072920924164893999236),(637,828760199582089268),(647,1139514621251829812),(652,1022420481855488052),(655,1013430877136019657),(657,18790621189),(660,4612140932571649646633),(661,8117436684477937197204),(663,954848891298914397),(667,436899197472710678),(670,292768064196550678),(677,572025878663061569),(680,549711271832923659125763883158),(681,1022418281489924148),(700,1135030266232471708),(702,16710811732),(703,1013428677307343008),(712,14362132566),(713,1139536614907257008),(714,1396172513696170031),(715,169329153237045),(727,1148554259388358860),(739,118208037281844),(740,1139536612759576738),(741,1013430876934693072),(743,1013430327178862752),(749,140204712501300),(751,15436906723),(755,51509735027119074660946957828498800644),(756,9408979010358152020125),(757,2988723844902211919876),(758,1139540463332327612),(760,4624934147632914851794180778467380),(762,7969952822025367101492),(763,9408839381174766108724),(765,1139536614034833596),(770,1013428677374484637),(773,9408839380623869321268),(774,153948272066601),(776,391859901523525685),(777,479170744280076426255796122605867265130540),(778,292768063391186961),(779,11474370266987869290534),(781,9335043396580154703924),(782,68916926151808524284928198),(784,8781663611061588770958),(793,64382089098034530724585524),(795,14943123743887035875332),(796,4686035996358532907030),(797,563003285440045109),(798,572025878461734977),(802,1639370194458083389),(810,1139533865390080096),(812,1396172512890789910),(827,1139540462795194525),(829,1144045712428351662),(839,13208422760010325221414),(843,17114456257),(845,127007486189734),(852,53332488618006),(855,8117535783463565893684),(862,1720444883154198590),(863,1878070867628875802),(864,1387164214124494853),(871,1135037963283333292),(873,8449437545957482864692),(874,959351393092788276),(879,968391031362986036),(881,93702081674230686703493142),(882,9408636703796895031348),(885,3579091739247999762454),(894,1720444882952626235),(903,423386199433068552),(904,15089999660526313381934),(905,1787965337157812228),(906,227053312294950),(907,1751958533056086060),(908,1823994134176776196),(909,1842008532686258180),(910,544758000333999643854560608308),(911,1878069770600226845),(912,1531279404817883141),(913,1769972931565568044),(914,3547447),(915,34087410778120),(916,68723839295510),(917,1860034479557951510),(920,3318029),(921,572017632392921147),(922,136354073288905),(923,3350799),(924,3481873),(927,3449113),(928,1139534415280136349),(929,3514649),(930,3547417),(933,3318043),(934,3350811),(938,3514653),(941,3252517),(942,846777895552704564),(943,1139511871331786804),(944,262475026394806660183716544552),(945,3984960646211441106985),(948,3547445),(949,124825649438156246720233486),(951,1783483730447679532),(953,1819512527466643500),(954,1842030525603495980),(955,4686035998008270356542),(956,14499618272979467206722),(957,32038674262801896899411984),(960,31133418946813199999688726),(961,186923151433779),(962,1031448572971753524),(965,619038332069025138612641415221),(969,1013416031379800116),(970,14094753694022032171055),(971,14942340130748496445506),(972,702644564997996597),(974,990910679572701236),(975,140201625485474),(983,3547457),(984,3252549),(985,125909249400884),(986,3252551),(988,125908041441425),(990,3252585),(994,1130504672546816052),(995,4685909895568832315421),(996,14610298737421724516418),(1000,32039854998555396720312336),(1002,4685936917165254262831),(1005,623991603678498999639901225117),(1009,8302025743298780012704),(1011,3449175),(1012,1135030266232471759),(1013,869298643609600052),(1016,311992929976338370547801489474),(1017,123709756670109),(1020,1860056471401144342),(1024,3514721),(1030,3449189),(1033,127001042673703),(1036,38387896273771601955635238),(1037,130870906009286562288074793),(1040,210560637779990),(1044,127008962355252),(1046,1026874047126208553),(1051,1071971074282225837),(1052,1860053722890649650),(1054,76472860084835697019748486),(1055,8117540287063797243956),(1057,125909249663177),(1058,136354073264332),(1059,4685968447862754254886),(1061,38387121307833780555612201),(1062,9150598491436335333533),(1067,1148555905367113890),(1068,136904231805024),(1073,88514981232656),(1074,2398346974699693834257),(1075,1040457421494190213),(1076,436900847076171858),(1083,127008023109777),(1085,14056905430107952029764),(1086,1711498158918287452),(1087,1148541615004549255),(1088,567611759361745005446402918074190282473516),(1089,38387305766268417840873500),(1096,4686035998005518549021),(1098,3911169158622877327413),(1101,8302025743848468717728),(1102,1139537163924963430),(1106,75566055071188231870718099),(1109,292766963879559185),(1111,797172872333541398),(1112,138555177050236),(1113,842263300809064500),(1114,1148544363783618662),(1115,1148541614803321039),(1116,1130525566690705558),(1118,292768064196706333),(1120,51509735027119074660946957828498841604),(1121,1117016415599337500),(1123,614084758375580238029186572422),(1124,1148536116775346377),(1125,4612122919273859915805),(1126,37782510954696409709289501),(1127,4462664967283202742408972254486662),(1128,1540284404982276118),(1129,628943061604271189872566714500),(1131,68725987008597),(1134,14362001472),(1136,8080633274370245238932),(1138,32040223960462316295143477),(1139,869299744127860893),(1140,7896071240446439505981),(1143,138552828133500),(1144,103367843550001706660716583),(1145,32038969451239472898433028),(1147,1531292599292960850),(1150,3579091739247999860758),(1157,140200551743650),(1158,9408879927867479441540),(1164,67),(1165,1148536115432800413),(1167,562996686692442141),(1169,436895898468384797),(1171,50583239688214),(1172,50583239688200),(1177,436895897662758920),(1178,1585320401457242129),(1179,1148548762098712766),(1186,136904500224100),(1210,15089914069593136472110),(1216,1531292598890307652),(1226,14020088513050138288205),(1237,563003286044188694),(1238,563003285440184342),(1239,8191340761509778399374),(1240,1540282755446382614),(1241,27917623313),(1242,4685909895569302265918),(1243,3416421),(1244,51682885550102),(1245,20670021685),(1247,3383639),(1248,3383607),(1250,4161183766),(1251,3416445),(1252,4612172460519632535612),(1254,4612235516962065334364),(1255,4612235513113774637133),(1256,136903493484640),(1258,2293847),(1259,140203706269907),(1261,1589840493758890006),(1262,1711436585126060123),(1263,53332153114677),(1264,1130524467246309524),(1265,468430991934406697),(1267,140204713017564),(1269,3383679),(1270,3137917),(1272,1013428127551529110),(1275,169329153187869),(1277,126456656355462),(1278,140202699489480),(1279,106115691282594),(1282,140204712886460),(1283,4686035998006323953693),(1284,136350247157824),(1287,9408695258289840373905),(1288,68010268680581851062206621),(1290,37782510954696409709248534),(1291,4686022494356415168604),(1292,4685968444013859700798),(1293,1148544913472061602),(1296,1148536666665402518),(1297,64987179143083960426365063),(1298,572025878663061566),(1299,140204511518913),(1302,3416405),(1305,292768064666509362),(1306,3837377684774584754217),(1307,1040449725718405270),(1311,4612235510912603635741),(1312,8117540287063797637321),(1313,7084252333680798203926),(1314,999917878962102407),(1315,1148536666665328775),(1317,14906410421716554948637),(1318,292768063861080086),(1324,20669964324),(1325,139103590645948),(1326,139104060145843),(1328,262470492037476332793191841836),(1330,77077433585028865186873501),(1332,1148538315932745878),(1333,7933005284632488460420),(1334,172884213794315999365151217887529065201710),(1335,3579051193653321220108),(1336,572025878662881309),(1337,106115624304785),(1338,972890232944377992),(1340,3416373),(1341,139101979771037),(1344,6174728277),(1346,114861087508177387602452557),(1347,972895731106521223),(1349,3514709),(1351,16711868512),(1352,3383655),(1359,125907840344228),(1362,1135037963283595461),(1368,1585335794821480533),(1369,170978420703292),(1370,1139534415481471191),(1375,1391681012522254396),(1377,7822284264151601283133),(1378,7969952819276588228756),(1379,1396185707835703334),(1382,1071976571437711533),(1383,11843278096073809510408),(1384,58337681351883070110957725),(1385,1445724208050700348),(1386,972894631259349128),(1387,16711852233),(1390,1724930340168548422),(1391,140204713033950),(1392,3137847),(1393,4686022485557972975654),(1396,76472675527316920062967965),(1399,123709488177345),(1403,153937466695697),(1404,139102919516317),(1405,175930383802416),(1407,1139514621251829917),(1410,3514711),(1411,391859901523542054),(1412,1148554259522642124),(1416,3579091739247999860806),(1417,4612235516959917588540),(1419,1139534965237276850),(1421,9408956488511255027847),(1424,194069977014277),(1425,1711437685778513980),(1426,8191210155471317213334),(1427,169881056804944),(1428,1139547059999383758),(1429,126035128867289459990233148),(1432,125909249663172),(1435,15973613741),(1437,16711950537),(1438,16711868629),(1439,1135037963283595468),(1440,50583239802902),(1443,136904298799288),(1447,292766964349321224),(1448,572025878327337020),(1450,8117526762517664342163),(1451,1927609366165815349),(1454,186930197921877),(1455,869295894964748445),(1457,1711436584052219964),(1458,1585335794821341201),(1459,35738288988177),(1462,69219341839917903522791509),(1463,563003285440004149),(1464,563000536660975669),(1465,140203706245310),(1466,9224371956933029675165),(1467,140202431127709),(1468,14905446628856040898589),(1469,139103590695076),(1471,1441220604597878813),(1473,309517049934625056153391317009),(1474,50583374045206),(1476,1585320400853245969),(1478,140203706269883),(1481,311992929939422362203222278210),(1482,1441187618913329169),(1485,7637857366808617689224),(1487,1441220604597764125),(1488,8043748802220925706402),(1490,1585335794821480477),(1492,7674638264415596716168),(1493,1531292598487629853),(1494,468410098126192657),(1496,1148544913740849359),(1498,8523409190731657134287),(1501,109960826789897),(1502,3837138962656239206417),(1505,1013428677844271264),(1506,314470321470415540720478142508),(1508,1013428676904648840),(1509,129756131041456),(1512,869298094524874897),(1516,139105000005820),(1517,1035945576267300947),(1518,1535796200598241372),(1521,140204511650014),(1523,1139534415078727881),(1526,1441187619047596049),(1527,9408852906269715611783),(1528,66497856797758229383905413),(1529,8781650092015966797969),(1531,572024230267854908),(1533,102769025321361849212117070),(1536,1720444885033402430),(1537,1148539963522252962),(1538,1135017067729657917),(1540,1148539962448511138),(1541,136903627702356),(1544,2293779),(1545,106115355779234),(1546,129757876101284),(1548,572010485097603134),(1549,1585336894333083733),(1551,20804255763),(1555,69825498636373),(1556,140204712845505),(1557,140204377366732),(1559,1148555358832525474),(1563,9408812373322977894601),(1565,1441321209911746605),(1566,136354408882380),(1568,1720545490481061935),(1569,999917878962176023),(1570,1010196854899879905402200621122),(1572,62871559003799854209179781),(1573,1148524020469465248),(1575,423386197755600918),(1576,4686035998008136097852),(1577,1585335794821406800),(1579,208915598762076),(1580,990910129817329812),(1582,4686022485558174400572),(1583,1711436584052072507),(1584,1711436584052023325),(1585,74961075566961964667256977),(1586,53332622835720),(1587,136353871487108),(1588,1720444884831576111),(1589,623989487689483388551901184148),(1591,106115221438621),(1592,139103590383780),(1596,170427591024662),(1597,262474118076930293647676858374),(1599,1117003217700716560),(1600,1148547662855405744),(1601,140200686092433),(1602,9150490364358582894632),(1603,18790817797),(1604,841831266974935055394060419076),(1605,154485544763414),(1606,140203236393136),(1608,1855538575371026473),(1612,881516070503235683983752314957),(1613,140203236507838),(1614,1071983720075550921),(1615,1148544913740849353),(1617,14094897809210108289103),(1618,1441221708136063035),(1619,108312969494662),(1620,18790817799),(1622,1148555359436914878),(1623,1148548762367148230),(1625,1148557008100360354),(1626,35737684910102),(1628,140203236311206),(1629,564564738657323847749649629316),(1630,8523395679381877997718),(1631,140204712927439),(1638,1148557007496118429),(1639,197366498344998),(1640,14905446628855839596585),(1641,1148557007496159389),(1646,4685968442362645954608),(1648,1139547059999326365),(1650,122408425186410819356295234),(1651,76473265944715673285705885),(1652,119688342092277903713206338),(1655,4612122903329531731990),(1658,972895731106570441),(1660,972891882211819653),(1662,14905541226988472623148),(1664,436900847076155474),(1666,16711868617),(1669,1148548760823152785),(1670,1148556458747240655),(1671,140204712829133),(1673,936844940499099788),(1674,17114808495),(1677,1441221704109383721),(1678,129757473218736),(1679,1540353673946374166),(1681,563003285842878486),(1682,14020966716625669070893),(1683,140203236532443),(1684,1013431976379097248),(1685,188022327492678),(1688,32988906012694),(1690,15385156583352496177205),(1692,990910679573217413),(1693,436895897662758934),(1694,4686035991409254170653),(1695,3547223),(1696,1531277205324726301),(1699,140202632265903),(1700,1013431976714756297),(1701,8117540287063193264261),(1704,1148544913740783817),(1705,140202833731774),(1710,17114456254),(1712,136351857418281),(1713,15237483539476121313302),(1717,1396185709312221237),(1719,972891882211803271),(1720,1400686560898859058),(1721,38386973823958132034338845),(1723,119860794826885),(1724,8302034753246813757597),(1725,16711950551),(1726,140204712845519),(1728,169333179818037),(1729,1040453574143393927),(1730,1013428677710028960),(1732,1139535514053419196),(1735,15101239496),(1737,4612172457769041264669),(1740,14314894102872073764880),(1741,1139528917520589001),(1742,1387177408264028189),(1744,139102986592444),(1747,8301958157414907936913),(1752,9408852908468806017232),(1753,990910679572783251),(1756,999917878962077875),(1760,1071983719337238694),(1761,1396185707835703318),(1763,140204712960188),(1765,7563957791726800871560),(1767,140201625723056),(1770,9371981930071911170222),(1771,569519521424225367597751271558),(1773,562997787881611286),(1774,140204712960220),(1777,1860038328989302806),(1784,16711950549),(1785,4686036004055785652309),(1789,4686036005155297280085),(1795,2547734),(1796,3355754518),(1797,14093884498193632993367),(1799,68725315739701),(1802,1148544913942175945),(1803,18790817809),(1804,140204712763580),(1810,999917328870719511),(1811,2535563671855448907461402672087084),(1815,1819512527936544812),(1816,1445724207111176252),(1820,139103322087600),(1821,139101979811997),(1822,8301940153461960220805),(1823,123314344747336099095494722),(1826,136902083248192),(1827,136903493419072),(1828,74961702850860256048349344),(1829,1013431976714739913),(1830,999919528229519510),(1832,15385147574503101579341),(1833,1148555359436914863),(1834,1013431975707672733),(1837,139654688579710),(1838,47833118318621),(1839,2576128491667288936085707345477676),(1840,169328817692725),(1844,127008962699471),(1849,124833028351989302738337814),(1850,3407894),(1851,572024229797994543),(1852,139103590547632),(1853,1387164214124494889),(1854,8744747577974843482260),(1857,170430141284405),(1859,5838979125),(1860,68725181423645),(1863,954875284611965077),(1871,13208337187768711503919),(1872,17614238560735380151424580822902341649),(1873,51510140682745135012031167555195731990),(1876,139103590645924),(1877,14020088513049668362285),(1878,12544240884268099321933),(1880,8302030241949530955840),(1881,1013430327178879126),(1883,1720444884832075841),(1885,77078171598924046625570973),(1889,227056332455986),(1890,1387144422915153961),(1892,8154397742015547228296),(1895,69823350931509),(1898,572025876515299357),(1899,2576135922632181341784726577864765),(1904,1121519466880598216),(1906,17114579119),(1907,112713432170669),(1911,549493036447744019),(1912,14905446628856040955950),(1917,12986944728738600443921),(1918,153933104422919),(1920,783720904035377307),(1924,13023838211936069525533),(1925,1148540514217754688),(1927,140202699489376),(1934,126034354081518715711144013),(1935,1013415480079679516),(1939,954875284611965063),(1943,428359293447726618612752400430),(1947,4612077878327770497053),(1948,1139547607807819828),(1949,139104865665236),(1951,11806479192864413949969),(1954,1013431972486324317),(1956,114859759342613973703311405),(1957,1117016417478811854),(1958,8191210155471317213326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba428784450951 0x101e361864f1c32 0x29a20cbc197014d 0x19a417f43f587ea) (w 0x41e0e2810685ff 0x104e2b385570015 0x1a3220bc1d31201 0x180220cc64d0522)) (q (w 0x2fbc6eb441f833a 0x2cdc12d44278b3e 0x395212dc669191a 0x5ac568442b82d6) (w 0x15542cc85d082d7 0x173c2d2800a885b 0x174c2d1800a887b 0x140c0d48495085a))) (q (q (w 0x361421e85d28353 0x29ec1a884b4885b 0x10f661d88c086a3 0x2a224c16f0969) (w 0x193c0054465893a 0x62c005446795f2 0x11ae04f800a88d3 0x3c00b426984d2)) (q (w 0x13aa004c0130012 0x414005400f8c9a 0x4e3618d7d15f2 0x7e2082c4950fc5) (w 0x2d7430041f9832a 0x2420c84b488df 0x15640c2800a88e7 0x352427e80090ad2)))) (q (q (q (w 0x2d8c47b41858b3e 0x12062a08a2d138e 0x12d40c58ee70015 0x1a32245cdcf06de) (w 0x16b4005449388a6 0xd4c3388d47088e 0x93c1a18dcf0fd6 0x111e0cf886686a7)) (q (w 0x96c5d884910015 0x349c2cf8be30d3a 0x101c271800a84b7 0xabc16744079afa) (w 0x1ac03882f48953 0x20c14780c885eb 0x1a74729428f82b6 0x71410144af820e))) (q (q (w 0x81c56644bb850a 0x169c5c68a1b195e 0x58a25ecd270cd2 0x2fc416a41638bba) (w 0x2ed400544c181c6 0x12a263c69f0d92 0xabc261404b8696 0xab425288388987)) (q (w 0xb841558364855b 0x4fc23242e185c6 0x2a09fc59f197e 0x167c6a987070d92) (w 0x101c338850e86cb 0x304438c44659b8e 0x161c49a44a59232 0x69e1de81a68997))))) (q (q (q (q (w 0xa942ca843d0215 0x135e2ad800a887b 0x67e038819f0409 0x215a26fc4570015) (w 0x19a46568937020e 0x2412d44e38012 0x1344467879884b7 0x10240238071088a)) (q (w 0x12b41f38a37081e 0x11e00483b909f2 0x56c6e5846b018d 0x2a1dcc29d018f) (w 0x18c475b440f8912 0x1bf4730446b8c6a 0x13962f68b7a8913 0x13ae2c583591c7d))) (q (q (w 0x1dea133c2a704cd 0x28643ea8cdd08f6 0x279a153c35d0b16 0x2982233cd7d08ce) (w 0xc3418d8a7b09be 0xc3437686c51286 0xdd41238a3304ce 0xa94682835d0012)) (q (w 0x341448c84671296 0x31ec2ec818e86eb 0x1ad44218ae31306 0xa944c986ef0d3a) (w 0xecc0eb418f8c9e 0x115c0c7884483af 0x3bc45308ce50e32 0xc341ae892d1326)))) (q (q (q (w 0x6f430b418f8636 0x30f2233cbc50b2a 0x75c27a898302c6 0x119c4c683e71b42) (w 0x1de438d87bb07ba 0x14cc29884d91c7e 0xa9449689930a7e 0x9241754163928e)) (q (w 0x198c37f8cdd10c2 0x58c0ebc35d0b16 0xc6c57c8947031e 0x3cc07a80f9061a) (w 0xdd44e28a3304ce 0xa9429885330a7e 0x2f14153416386ba 0x2be41a88844831f))) (q (q (w 0xdd40b189a11afa 0x2429885330a7e 0x92635086ee82c7 0x9cc63f80c710f1) (w 0x2be4063c73504de 0x209c0c7862a854f 0x14fc299897514c2 0xc6c152892d1326)) (q (w 0xe0a0c7cecf061e 0x16544e087a5054e 0x75c3cb88250c56 0xa944d0835d031e) (w 0x264c29f85330026 0x244a38163125a 0x31fc1dc887882c7 0x322c085418f8e6a)))))) (q (q (q (q (q (w 0x14fc1ba816283af 0x16ba0b1c5310a66 0xa9e0048cb31a1e 0x104418684830719) (w 0x36cc6428a6b1d9e 0xa9c4d084f903e2 0x256429889470012 0x13642be41f182c6)) (q (w 0x10020b1c1f102c6 0x366c69c8c3d0402 0x12b44a381f189f2 0x150c4ac82eb8012) (w 0xd460b18531112e 0xb1a115c0090455 0x2cf41a881631a0a 0x2b14422416386a2))) (q (q (w 0x2c6c61b811f118e 0xb1e00484ad09f2 0x256429889a1128e 0x267c2a388970a82) (w 0x58c4cf810102c6 0x4042a08c0a8203 0x18021a8c1011a0a 0xa4432681990062)) (q (w 0xd4468289488063 0x2632080c1630202 0xb1c51b89a107a2 0x13e46a5898318ce) (w 0x256444b8947004a 0x15042a382b7063e 0x2a0b1c5310202 0x2340d343518b56)))) (q (q (q (w 0xa943fc8c90811b 0x9451b898301e6 0x160415389a1128e 0x58c4cf81010a62) (w 0x2465941a7931a 0x69c197894686eb 0x6b41df41a7931a 0x28d20d6caff19ce)) (q (w 0x133c31385d9075e 0x251c01284f91306 0x12b40808531034e 0x4e0048012834f) (w 0x2141de8d130359 0x56c43b88450c9e 0x17840c48bad10f2 0x6b60048af90e6a))) (q (q (w 0x260c06b82390015 0x251c1f38af9035a 0x4e408c8016835b 0x193c0428099077a) (w 0x126457c815b108a 0x31941af8ea08133 0x1945b3884b0636 0x4e60c4827b10ca)) (q (w 0x2640ad823d0015 0x2457c873510ee 0x11ec3de87c88133 0x19409c8c650c52) (w 0x24b44c9809910f2 0x6b44a380131342 0x2643064139931a 0x4e427587a90e7e))))) (q (q (q (q (w 0x24b44c980131342 0x150c44b853f0a66 0x69c4ac898d128e 0x14c40808163133e) (w 0x4c13f89a08133 0xeec0468a9e8273 0x3b145e280e6811b 0x1e9c4f58a790912)) (q (w 0x115c71f83590f4a 0x260c324808d108a 0x2be439a85310272 0x14cc29f80131342) (w 0x150c44b8993125a 0x69c4ac8099128e 0x2360808163133e 0x17c01980950ed5))) (q (q (w 0x2f146688a6119fa 0x3b1464381111c2e 0x29e439f87370b2e 0x1e943d387a91c7e) (w 0x234275858b19ca 0x4044a380131342 0x58c4cf892d1326 0x150c44b853f0a66)) (q (w 0x95404c81a712b2 0x2aa019c3770202 0xcc547405f8a3e 0x2c24885ca811b) (w 0x2f8a008c01100be 0x36c42138491098e 0x13f44a3405f916e 0x38e204cc741012b)))) (q (q (q (w 0x211453d833d040e 0x2ae0048ab504ee 0x14c40af8105128d 0x39e046803312ee) (w 0x2340738ed5112d 0x2ad413b800a8203 0x17c4d04139893a 0x256425680cf0202)) (q (w 0x225c09c899f0a9a 0xcc4bb80e70b42 0x25dc04a8531011a 0x3da019c08d0066) (w 0x1254248800b1a4e 0x244202fcdb1116e 0xf2046c9050a82 0xcc01e409589b2))) (q (q (w 0x27fc574403d89b2 0x39e004834702ba 0x3de4c7854112a5 0x4060ae836b0731) (w 0x58e4ff8c3d073d 0x69e00484ad03e1 0x6b601e853105d5 0x98c0ab80f31c11)) (q (w 0x38920f8c2a5035e 0x1bdc64e89c50d46 0x8e61f385810cba 0x39a0b1c08302c5) (w 0x25642a188970a62 0xf44878977035a 0x239c0a940e78066 0x574081811916aa))))))) (q (q (q (q (q (q (w 0x944a341ad8012 0x9de5228016847b 0x352c0d68a6b09e5 0x2b5213fc00909f2) (w 0x9fc61e8341190a 0x9fe27c8d4b18ce 0x251a175c293021d 0x243c298895904fe)) (q (w 0x15042a388970066 0x352a19ec977133e 0x26321a0c94709f2 0x5c6c1834783ce) (w 0x8f44c184ad0682 0x15044ac8547112e 0x29021a0c5310066 0xd0461e894709f2))) (q (q (w 0x15044ac833d095a 0x14c44bb80e7133e 0x11343c5433d807a 0x4d435086a5187a) (w 0x46409080db035a 0x57419e80df0206 0x225c019890f0a62 0x15044ac84ad0a8e)) (q (w 0xf44bb80e7133e 0x151c48d889681b7 0x26844bb80e7133e 0xf4019890f01b6) (w 0x2448d403d8012 0x17542a688c281b7 0x33c27e849512b2 0x37e0e9899f0a62)))) (q (q (q (w 0x39e0048d6118dd 0xcc48780df128d 0x13fc0084033807a 0x46298803d0066) (w 0x2c843a2801d0215 0x128c5a04033900a 0x7603f8129003a 0x319c040806d017d)) (q (w 0xa640ae809f02ae 0x30f42d58046807b 0x33e42004047865e 0x156c100806d8e6a) (w 0x1fe6cd81a7187a 0x206004894709f2 0x17144c184791cf1 0x264c4968033003a))) (q (q (w 0xa6c04089590022 0x30a44d0401d912e 0x2f2c4a3401d803a 0x12d40c588450ca6) (w 0x22444d0836f0d2e 0x225c14d801d133e 0x1fa00ec009054a 0x744bb40338012)) (q (w 0x144c1068112803b 0x194407983ff09e6 0x21141aa89ff138a 0x2be40808c3d0732) (w 0xa6c614821b02ba 0x2400e8e3b0692 0x20655f89ba80ff 0x27e2b7855d0015))))) (q (q (q (q (w 0x15bc2ae8ba100d9 0x1b6004827f09f2 0xb205fc1f104d9 0x65a016c0091e02) (w 0x53c00b40df80e2 0x15c0e680df18ce 0x30f43f480bf005a 0x64c1d88ce480af)) (q (w 0x60c49389ab0032 0x264c00880f318ce 0xf402b4019925a 0x30f40a9811d108a) (w 0xf6036815d0536 0x26ac2e08b210525 0x21e463f828e80af 0x2c846298b6508f2))) (q (q (w 0xd544ff89c50526 0x15c672842f007a 0x1dcc186892d0032 0x39dc194876f0eb6) (w 0x1adc0408317131a 0x444bb891b1342 0x1b44ac8993133e 0x7403f89470012)) (q (w 0x39f401a83d2807b 0xb40f98687081a 0xcc405f8e690cd6 0xf9c26c87e90906) (w 0x2a423a8dc0805b 0x2c25989af1b06 0x57414d8393005a 0x216c24f80ba805b)))) (q (q (q (w 0x8e407986fb09ea 0xf9c35b8777138a 0xa3c00c839e806b 0x1264039875b1892) (w 0xd8c016876f0ee6 0x264c61e803506aa 0xc5c186815d0536 0x268435b80810652)) (q (w 0x267c00889771236 0x15a00cc00912b2 0xb63b7877319ca 0xd8c3bb85810069) (w 0x264c00c842f005a 0x2041948317125a 0x25dc48d89a10d6e 0x244ac899f0022))) (q (q (w 0x7401e8947008e 0x15bc005401980fe 0x13e416388c9023e 0x2ca4153401d8012) (w 0x28844d0402d9afa 0x13e465a8ecf01e6 0x29201ac31d095a 0x1e1c39e845b1516)) (q (w 0x27dc16485c10b8a 0x4401a89591e12 0x243c01ac31d1326 0xea4019899e807b) (w 0x268427c890f0022 0xce01e8897003a 0x171401084310745 0x201452c84bf098a)))))) (q (q (q (q (q (w 0x1cf43a28a79145a 0x31c23e82b88043 0x184149876f0f92 0x162c0c780210222) (w 0x26d418d8af901f2 0x3b3c60c89c504ce 0x24b44c9801106ba 0x4c4d0863b133e)) (q (w 0xcc4ac863b133e 0x251c01e8897121e 0x39d200cc01912ee 0x39ea001c2c90006) (w 0xce53c8a2d0f06 0xd1a01ecd61066d 0x944c18c3d065e 0x26844a380191b36))) (q (q (w 0xb44d080e5005a 0x289c487402d912e 0x8cc0008116808f 0x2e7c66887310e96) (w 0x1ad435c80471e7e 0x4bc63083670dba 0x1da43aa88550256 0xb0c5ab87a71342)) (q (w 0x267c195871f05f2 0x944c18189005a 0x264c0088897128e 0x2f42000c01912ee) (w 0x319a016c0091ac2 0x263451b8cf50576 0x260c27c84ad03ce 0x251c00e89a1004a)))) (q (q (q (w 0x69a023c0010032 0x441d4899f0ae2 0x11c4a3801d1342 0xcc4d940018002) (w 0x4b4016898310f2 0x30a44d08003061a 0x444a3892d1326 0x25dc744899f121e)) (q (w 0xd400089590032 0xf2001c977128e 0xf3200ec00902ba 0x171460d84310b16) (w 0x201426286d91562 0x1cf43a28a2d138e 0x31240b1402d8d6e 0x126414f82a10192))) (q (q (w 0x444079887900b6 0x240ae810b1c2e 0x1cf4019802c806b 0x26844968011006a) (w 0x245b783291236 0x25dc00c801d133e 0xc44b800112b2 0x268200ec947121e)) (q (w 0xfba01ac0131d9e 0x1a6424f82c10302 0x4453c8a2d097e 0x321c479810a807b) (w 0x264c3d3873d1a36 0xc6c00989a1125a 0x267c4a38035061e 0x192401e40138c76))))) (q (q (q (q (w 0x267c00980331306 0x7400889470c76 0x44ac8003112e 0x13b2000c01912ee) (w 0x338434f83ff03ee 0x19242e48a5b17b2 0x2a001c0090692 0x4e27e89f11d66)) (q (w 0x27fa00cc009043d 0x245af401d8012 0xd6004846c8067 0xcd201ec0090fd5) (w 0x2428740478012 0x1860048c0880af 0x20f2036c0091805 0x2421240738012))) (q (q (w 0x20600480b280ff 0x3c2054c0090481 0x2430540b38012 0x2fe00486328177) (w 0x342a063c0091825 0x245d040c98012 0x3c600486e481cb 0x1c72080c00919cd)) (q (w 0x2426441138012 0x47e0048c2e823b 0x2992094c009060d 0x24181412b8012) (w 0x4d6004821a825f 0x242a0a7c0090699 0x2416c41538012 0x58e004842282af)))) (q (q (q (w 0x31ba0c0c0091219 0x242a841838012 0x64e004852a8313 0x12d20cbc0090fb5) (w 0x2403e41a78012 0x6b6004879280fb 0x8da0f3c00907c1 0x2404941f18012)) (q (w 0x7ce0048a6a8127 0x6820fbc0090bd1 0x2418541a18012 0x86e004879e8403) (w 0xd4a10fc009073d 0x2424542338012 0x5ae004816a846f 0x1122103c009040d))) (q (q (w 0x240a642398012 0x9060048406829b 0x1192136c0090979 0x329c5e440098012) (w 0x1c600b8071040a 0x251c13fcaef121d 0x22f2150c0010533 0x225c2c9826f06ba)) (q (w 0x13f409f89a10542 0xe9a137c001128e 0x13f455a8e3901ca 0x35240f3861c854f) (w 0x125413785a10577 0x44a384fd019e 0xa8400883a884df 0xb0423989a08583)))))))) (q (q (q (q (q (q (q (w 0x41378495133e 0xea44cf42c1928e 0x44150826f0587 0x7641488070858f) (w 0xddc1788ee500c2 0x17c30e83e90b3e 0x13f416082c71342 0x415080cf092a)) (q (w 0x15ac0554071928e 0x1c4000894709fa 0x1c40c289a10586 0x44a382a10022) (w 0x5c079802880e3 0x270452381d90cb2 0x13f41508d810efe 0x7442cf899f00e2))) (q (q (w 0x263416389a104de 0xa64a38001057a 0xdec4c183b71319 0xb1c4d0859f0052) (w 0x251c067895909fa 0x264014c0710002 0x6144d082c30002 0x415089470052)) (q (w 0x741cb40018022 0xa6019815d051a 0x2a038c12500fd 0xab43eb407f8ac2) (w 0x26648c82110e26 0x3b3a04ac0950001 0x18ec4a485fb061a 0x24f459e894b1272)))) (q (q (q (w 0x1b0421e40ab9af6 0x1f843d787250ed2 0x3e42c5802117f6 0xd744e28267136a) (w 0x250449f8939054a 0x2ac59e80231286 0x2522010c94b1232 0x24f2055c9390c76)) (q (w 0x840e8c6ab09fe 0x8604a80110002 0xc3423c8b27057d 0x69c15280310832) (w 0x40c1fa4031967a 0x15dc58b82b5001a 0xa44328868d088a 0x35f40d381a10426))) (q (q (w 0x8c2ef85b90456 0xadc59e80310156 0x400880950042 0x4682800103a2) (w 0x25dc0af80448003 0x3a8a006c5810b12 0xc9c4e080fd054a 0x225c4ea8d310e76)) (q (w 0x264c4cf8f3b19a6 0x3f4152890f0de6 0x26c2008c00112d2 0x1dfc1eb89bf0fe2) (w 0x1e418f8d810c22 0x29e436081748043 0x4439e873b1342 0x25a4152816713aa))))) (q (q (q (q (w 0x7042f340118002 0x1dfc39282a9021a 0x218442d88490e76 0x28941b08e0b004e) (w 0x1b3c4d0865d0d6e 0x11c1a2812b048e 0xa944c9892d0732 0x1764000896901fa)) (q (w 0x2682018c99f1306 0xc41aa836f144a 0x225c09a815d133e 0x25a401289830022) (w 0xa6c4a3898d0002 0xccc4c14011921e 0x277c4ac80250022 0x44b480fd128e))) (q (q (w 0x140c2164011931a 0x26fc68f4031892a 0x26ec06a877f1c92 0xe640b5830d09d2) (w 0x3cdc44b829b01fa 0x25a40188959054a 0x1160e9899f0002 0x26842ec8d350f19)) (q (w 0xd541b788e51d06 0xc44ac84a1008a 0x44b48993125a 0x225a022c1d3133e) (w 0x1e340c18a791b3a 0x267c02286591ac2 0x444bb8a0903a6 0xa944a3890f131a)))) (q (q (q (w 0x46000896901fa 0xe644d083551449 0x267c0c181971896 0x2564012829b02ba) (w 0x267c0b3889713be 0x39c000896905e6 0xbcc4cf8167112e 0x72022c00112d2)) (q (w 0x19b4422816b094e 0x358414d868b041a 0x3cdc44b87f30306 0x282424a803112b2) (w 0xbcc4cf804512ee 0x44b482a50022 0x62008c947121e 0x1a1c335866d09ba))) (q (q (w 0x4f439a811b08a6 0x11601288e1026e 0x14204ac0fd189d 0x1dd2028c31f0002) (w 0x32941c2843f0452 0x1eb459186db07f6 0x1cec3a189c713d6 0x3cea055c6b70e7a)) (q (w 0x39744b440e783b6 0x43644b80110002 0x15c400681f71341 0x16044b4899f1e76) (w 0x347078010801b 0x251c0008969021a 0x4ae2a2845e801b 0x39e0738be70955)))))) (q (q (q (q (q (w 0x4d624c829d18c5 0xbcc00884291319 0x4de0008969133e 0x2684502830d0129) (w 0x15c44b4800d026e 0x434000899f1e76 0x12545f3884c801b 0x3cec2b8800d12ee)) (q (w 0x4344a38001133e 0x162006c01100a2 0xa04023401187ca 0x326a014c0330052) (w 0xce1b780b31856 0x87a023cadd0df1 0x160408e4051803a 0x151c4658b1080b3))) (q (q (w 0x38bc35d8a3e812b 0x1802059c79714c2 0x66432681cd1e4e 0x110c007410d839e) (w 0x31c1c48b24801f 0x4de32e8c00823b 0x5620b3c5631e75 0x2b3c79f415984c6)) (q (w 0x19e033896a82d7 0xc120bac4850015 0x257a0c1c00d0002 0x3b0c0104197850e) (w 0x360407e89190efe 0x14e42a484a1054a 0x284355402196e2 0x6660068001129a)))) (q (q (q (w 0x19c0c182cd032d 0x66425c8001001a 0xde01b800c8307 0x26fc01388f11bc5) (w 0x33472240278b12 0x277c4824197801a 0x6660cb80370306 0x12542bf8eb10ba9)) (q (w 0x3478f88ff0a12 0x1e41528f37110a 0x6640cb80370306 0xdc7038d6a806f) (w 0x6e20cbc18301fa 0x33320ccc355116a 0xb7444981a1861a 0x264468781990a7a))) (q (q (w 0x8c000898f113a 0x60c180fd001a 0x265c364844f0015 0x6e4383866f0442) (w 0x160c2c3870900da 0xd541ab835b0b02 0x3f448c8e871372 0x396c00641998306)) (q (w 0xd544fe81b88383 0xb740d08888839f 0x77468781cf0a7a 0xdc0e086ab15ae) (w 0x6860c180fd001a 0x30ec2c0843314c1 0x1eb440281b911a2 0xd5c1ad8a79137e))))) (q (q (q (q (w 0x1d0c3a283d706aa 0x664743873d0e76 0x60c07e89190216 0x256c4aa894f12ba) (w 0x65c01b80010342 0xdc70781828003 0x161c797806c8333 0x664000406d8b02)) (q (w 0xdd433784d68003 0x320cccd0f15be 0x4006803f1be2 0x3b0c01088948003) (w 0x12841528d810efe 0xdc00080790c76 0x2cc2000c1970306 0x952010c00b078a))) (q (q (w 0x6000800d019a 0x2742006cad71281 0x60e4a28037804a 0x19520cbcc271201) (w 0x11a0d0c007082e 0x11e2c7865f07ae 0x36011800d12a5 0xfda0dcc57f0015)) (q (w 0x1d1a0e0c4091ade 0x105c4ad41cf8526 0x13dc2b1813883a3 0x76e2b684d68273) (w 0x5e66a8867502f1 0x24e20bac48f02e9 0x2ea20eec93b00f2 0x2a9420641f78506)))) (q (q (q (w 0x5f46248016841b 0xd42109c161053e 0x1264109421f8b62 0x8862a28c448427) (w 0x278402a83910015 0x1594281843b1136 0x155403f405582be 0x1fe0128e4b1a1a)) (q (w 0x2a7c00542298b4e 0x4941cd80168457 0x76c1e080e50b62 0x13e462c84d30ab6) (w 0x97c33d4247895a 0x98e3078eb684ab 0x2e2123cd9b048d 0x426140b987da))) (q (q (w 0x1d6000807484cf 0x9be0128b3d128d 0xa06000819d1d51 0x8f4141c0010565) (w 0xa360128948850f 0x6640f8847103b5 0x6663248dc71bba 0x7c64a084291279)) (q (w 0xa76000833b0135 0x1ab413081f11e71 0x46f88023004a 0xa3411e826f00ce) (w 0x940cc894a84df 0x6b20ccc28d04de 0x38416941ad8002 0xb9c00a426f8562))))))) (q (q (q (q (q (q (w 0x1a943d940158002 0x9be000826e851b 0x12a150c4350799 0x27a152c0010872) (w 0x12b441f85c700e2 0x1aac11e40718002 0x414682a48553 0x345434e8020851b)) (q (w 0x2ddc14681290436 0x28415440218002 0xdc11e40a1847a 0xd740508199144a) (w 0x301455982e2851b 0x2332152c0fd036e 0x62c005842f00da 0xd541ad85471aba))) (q (q (w 0x1ca401082a51112 0x1b4401b89431a46 0x252c07e89190332 0x284143828d004a) (w 0x8f425c800d047a 0xde4e08e728043 0x8411e80250081 0x1e9434987148043)) (q (w 0x961928a3f06fe 0x4b2036c1f30821 0x1a9402540a18686 0x5a025c0010f66) (w 0xa820ccc447038e 0x328c2e085c50b0a 0x3ee07d8016847b 0x267c324834f09c9)))) (q (q (q (w 0x844ac85310a82 0x11ba143c001033a 0xa3651689c710fa 0x310405e847d0391) (w 0x216c57d8c531d6e 0xa343d3878d0ffa 0xc8c3bb8c190b16 0x6745a8835d0626)) (q (w 0x2db205ec0010d6e 0x93c17381c98a32 0x256435b80bd121e 0xa1c0ce89930042) (w 0x19bc23b42a18002 0x7cc0058011009e 0xbb428a8c67002e 0x8e42e38b930786))) (q (q (w 0x16044d0899309b2 0x46000819d153e 0x2d940088a8112d1 0x2564629845b08f2) (w 0x251c14380210b82 0x56c10040118542 0x21e463f804f8002 0xa844d089470022)) (q (w 0x844ac8c5308f2 0xa3434888f68023 0x844ac8a2d033a 0xa1c00887fd0002) (w 0xb541f78e8e8023 0x107c35286a31b12 0x25a4324834f16f6 0x6740088079133e))))) (q (q (q (q (w 0x46000802112b2 0x15044cf86490365 0x401089590a62 0x218411e86d88367) (w 0xc8c40d880510aa 0x722100c6b716a2 0x4c416841c98002 0x5c63385f70146)) (q (w 0x68c0d2812902a6 0x13645c9851b0392 0x26844c9802112b2 0x28e000875d0b02) (w 0xe741ad872914c1 0x3f457b85831706 0x4c64c9891912d2 0xc3428d8ad31729))) (q (q (w 0x4c426c80a31726 0x116c4c9891916ca 0xddc0ff81b30b82 0x28e010895918a6) (w 0x3c40ad813318c5 0x11e42c080a310f2 0x8044d08c530b82 0x844ac89930366)) (q (w 0x448c80110bc2 0x317c692836c8147 0x1d144e38ca9094a 0x20143fe8b210f5e) (w 0x4c405189468263 0x6cc4c9802112b2 0x55a051c9190022 0x2d9c43c8c630136)))) (q (q (q (w 0x1cd400489a106ba 0x41a786490cee 0x267c4b4875f128e 0xddc0ff80a300f2) (w 0x2464008802112b2 0x296c4cf409b8002 0x844ac85310a82 0x1b6432286dc8147)) (q (w 0x20ac0df873d138e 0x21e45b28ce919ca 0x16244b485c70426 0x435b89930b82) (w 0x28c00885e1128e 0x44cf890f049e 0x268402c85c08367 0x243c12780a30366))) (q (q (w 0x9344c641b38002 0x19741e683f91ca2 0x220c35e8c0103d6 0x1b6436e863f0462) (w 0x49c4c985e10d6e 0x267c487824f0146 0x2014392802112b2 0x1fec4f587fd138e)) (q (w 0x2464008809b0366 0x16447e40118002 0x36c4b480fd0942 0x844ac80111342) (w 0x26c487824f0146 0x144c00140118002 0x93c0108f3b025a 0x26c48780110002)))))) (q (q (q (q (q (w 0x1a8c1f740038b72 0x267c3248b7b0023 0x844ac819d017a 0x410a89691326) (w 0x45c03181ce80b3 0x34ec6b982fb0196 0x10dc2188a6f1266 0x17042e2858b0fa2)) (q (w 0xd745b38c190a86 0x292c60f863680c7 0x2c843d787250e8a 0x264c02c8063100a) (w 0x844ac854306ba 0x6c2f34059928e 0xd6c1ab822701ea 0x2e7c0858111131a))) (q (q (w 0x1e3439e8e1506fe 0xe2c48f89690f4e 0x267c19281b50902 0x264c0108959025e) (w 0x1644d089470002 0x18e00080a080b3 0x73463380d102b1 0x154c03582ed13f6)) (q (w 0x7f40cf8c3d0bba 0xb9c54f8b6d040a 0x844ac819d0536 0x26e0008063133e) (w 0x1cf4016832d0901 0x3bc00c402d8a86 0x1a34325864d0016 0x58424c8b9b08b2)))) (q (q (q (w 0x385c02d8879053e 0x243c03185790222 0xc48c889700b2 0x26c01680210b72) (w 0x1784031899f0d6e 0x246402c890f0a86 0xc44b8c2712d2 0xb64a3802112b2)) (q (w 0x18e0d38295046d 0x243c03181b512d1 0x2464001889700b2 0x844ac802d1342) (w 0x61c07f4003928e 0x48400b402d8216 0x2914092835080b3 0x44218785002e))) (q (q (w 0x54c10d846880c7 0x26e00088430f66 0x4bc03384290469 0x92c480895b1a0a) (w 0x28600080cd0042 0x69412b85ab16e9 0x1a8c5438cf5002e 0x82c2e380630d3a)) (q (w 0x28e00080210a62 0x28403c8d0500cd 0x8449c40a18006 0x419c84a8817b) (w 0x252c1b488888197 0x24186834f0c02 0x25242fd86490512 0x403c80670042))))) (q (q (q (q (w 0x3ce44884009817a 0x284000823b0012 0x3ac07d40098006 0xc3435286a3150e) (w 0x28c2e38b5100c6 0x29c44a682431116 0x401086d10a96 0x14e33780528143)) (q (w 0xd540c583bb0015 0x4a40b7805303ae 0x6dc04d869d1a2a 0x2332029c00101fa) (w 0x1a743dc811f0b02 0x22ac437809b0932 0x14c445852f1586 0x2574355824301fa))) (q (q (w 0x92c48082830142 0x27b423540538042 0x2862a0820118ae 0x18c01686a31885) (w 0x25b42c0850103b2 0x4c446b81b71562 0x1504011899b1322 0x33402982830142)) (q (w 0xd545b340a38bc2 0x1a743dc870710e2 0x1604772809b00c2 0x4c46298ab108f2) (w 0x33402985410182 0x28c68286ab0506 0x33402985411502 0x4a434e8d1480c3)))) (q (q (q (w 0xb2051c0010136 0x6dc682890301fa 0x150403089090506 0x2464066802300a6) (w 0x24a2016c0090006 0x5bc3dc83af1776 0x314c49d8479034e 0x250c4a5813111ae)) (q (w 0x2f414180a10a82 0x246402080010bc2 0xe001802d0012 0x5a004c07900cd) (w 0xd2a016c06900de 0x416740538002 0x19e00082d280c3 0x982034c00105a1))) (q (q (w 0x416a406f8002 0x2f600082d68143 0x10e2060c0010829 0x407040d18002) (w 0x38600080e881b7 0xac2074c0010595 0x40c840eb8002 0x3d600082ae81df)) (q (w 0xd0a07dc0010345 0x41a740ff8002 0xd60008034822f 0x138201ec0010079) (w 0x427d411f8002 0x15e00080568243 0x176a092c0010b8d 0x4054412d8002))))))))) (q (q (q (q (q (q (q (q (w 0x4be00085f08153 0x2ea098c0010be9 0x430d40bb8002 0x566000882c82a7) (w 0xfc205fc001017d 0x435741878002 0x67e00086d28323 0x1b7a0d1c0010da9)) (q (w 0x407841a58002 0x44e000811281e3 0x1d72094c0010251 0x43c241b38002) (w 0x726000821c837f 0x1e720a7c001029d 0x401c41cf8002 0x75e00087c48073))) (q (q (w 0x3720f5c0011051 0x417440dd8002 0x806000824e83fb 0x1f2099c0010265) (w 0x4071407d8002 0x81600088b281c7 0x5ba049c0010125 0x4069416f8002)) (q (w 0x676000819c81a7 0x9aa105c00105cd 0x40cd42158002 0x87600083c68337) (w 0x5c20cac0010329 0x411941718002 0x7e600081f88463 0x942119c0010471)))) (q (q (q (w 0x40a642358002 0x1260008048829b 0x130211bc0010481 0x3ac03140018002) (w 0x6b2031c4fd0d4a 0x21644bb406f80de 0x99417142398006 0x6dc07e835d0477)) (q (w 0x62c07d822a847b 0x8ec1aa80a31aba 0x6dc49e823d12f6 0x17840da888f0506) (w 0x8c4b889731232 0x84001894f01fa 0x28c06689048147 0xc4bb823912be))) (q (q (w 0x104c24380928147 0x267c0ce828118e2 0x1b2049c0a31af6 0x1b607180dd190a) (w 0x18fc4f581370d0d 0xc341bf8b130f4a 0x1b410280a1040e 0x67424a84fd00c6)) (q (w 0xd744a38d7b0d6e 0x1b60518d7b0126 0x1b409bc315112d 0x28c6bd802112b2) (w 0x5241b2406d8126 0x167c54f8d290026 0x110c015810c8027 0x8cc7728291001e))))) (q (q (q (q (w 0x4c0ce8021034e 0x180c03689a10b3e 0x3e0ce80a31af6 0x64325826703c1) (w 0x7ac7348107182a 0x3c0ce898d0bba 0x62007c0a31af6 0xf8c2c9811f04be)) (q (w 0x7fc4cf8947053a 0x5a009c3771af6 0x18c0cf402b81c6 0x7fc1d28125002e) (w 0x4dc4a383771af6 0x3c009802112b2 0x33e2007c0a31af6 0x284400b855901ca))) (q (q (w 0x125427e83a5020a 0x4e0af81250b42 0x26c07d864d0021 0x26844a38d7b034e) (w 0x3e0518d7b001e 0x7d479d8007007d 0x2d1a003c02111de 0xbf41ed401181a6)) (q (w 0x163c35b873d0156 0x18f407e81bd0216 0x18e07e823a807f 0x264c1ae85e1007e) (w 0x392201fc02112b2 0x44010869b01aa 0x6406e820480db 0x1b40ce81c50332)))) (q (q (q (w 0x57c01f898d03d6 0x25a409b863d0b02 0x2464010801112b2 0xa0c4a3403f800e) (w 0x28c007803f00db 0x1974457868a807f 0x1c944308c010127 0x25340db80fd05c6)) (q (w 0x26e24a835d0496 0x8ea031c1b700c5 0x26342ee8623035e 0x3f41b983d500c6) (w 0x24642f0899312d2 0x8401f809b06ba 0x2cec051800f000e 0x250c03140078146))) (q (q (w 0x842f089391276 0x8c4a0835d1232 0x3c01f8007128e 0xfe7728128800f) (w 0x2c240da8419112e 0x2a7c4ac89691342 0x67401084950022 0x35475d406d80da)) (q (w 0x8ec04dc3551aa6 0x3f406181b5112e 0x25644c989691342 0x2cec03680210bc2) (w 0x5bc747804a80db 0x169c0108441007e 0x8449c81b51112 0x1c036893b1296)))))) (q (q (q (q (q (w 0x1e0518919001e 0xa62007c20b0359 0x12e0518d7b000e 0x1b64878b3b0081) (w 0x1447a6804d002d 0x210c04784ab0182 0xa540fe869d037e 0x8041cc8a73018e)) (q (w 0x23e6ed889680a3 0x28240d6816300a2 0x3344b4895901fa 0x840e988ef0de6) (w 0x2ae037894680a3 0xc301806d00a2 0x14605180070096 0x30e4848023121d))) (q (q (w 0x1744069c5311709 0x3f406b8a090956 0x12540668969131a 0x2ac010824b0186) (w 0x12c00180510186 0x100a001c0a3000e 0x251c4d0849501a6 0x28c03680cd12b2)) (q (w 0x1c00188dd01fa 0x6e2001c0210096 0x1a2003c15f0fe6 0x4546e140218402) (w 0xaac18986bf0e9a 0x62025ca610836 0x333c347405181ea 0x3cea036c8190d26)))) (q (q (q (w 0x742051c8ef0012 0x87400b40ab908e 0x34e11f895e8187 0x1712003c605000d) (w 0x1cec3eb87fb014a 0x69427c8276814b 0x69427c807081af 0x36c10f80d680e3)) (q (w 0x267a07dc2471b36 0x1c407d8897140e 0x25a44ac835d128e 0x6aa038c977121e) (w 0x38400b40fb830e 0x17404b40e181b6 0x32a02ec0b7016a 0x25e00180f501f6))) (q (q (w 0x2d600181f31975 0x1a9c05bcc3d0311 0x4f405a80010116 0x70c6ea40cb824a) (w 0x46c0a082071446 0x2d4206813b07a6 0x49417681f3002e 0x193c05b40fb8006)) (q (w 0x32f205bc6a70492 0x7cc05a80fb028a 0x32c05081ed0336 0x32e39a812505da) (w 0x29c12281c30201 0x193c37786c7040e 0x5c05a840d07a6 0x45c07480e303e6))))) (q (q (q (q (w 0x32a05ac00305da 0x1cd405a8117016e 0x43a05ac12515f2 0x1cec2e183830162) (w 0xd743fc89db0f4a 0xa140e1820281d3 0x10341e9864f0202 0x61c0fc81f3002e)) (q (w 0x3a407980b7016a 0x2be4176818f0e6a 0x251c25c86f3024a 0x15044cf81170a62) (w 0x22e437740e98006 0x7cc20683d30c9e 0x45c05b80b5030e 0x2be439a812505da))) (q (q (w 0x38c0a940b58006 0x160405a8c670336 0x15044cf811701d2 0x251c25c86f30a62) (w 0x3a61ae89b4816f 0x32c20686a7042d 0x4941768e4d0e6a 0x1dcc59080988197)) (q (w 0x17641d58c530ede 0x360c206898d08f2 0x12e421084b307a6 0xc4c19186b71326) (w 0xc01d898316a2 0x1cd4764857481f7 0x7cc00b80cb01f6 0x49417684b90de6)))) (q (q (q (w 0x25dc4cf8b51061a 0xff424980388197 0x1a9c27a821709de 0x66c10280a1040e) (w 0xc3409282ed0196 0x32e001899f16a2 0x3adc39a865d0419 0x7cc00b89eb01f6)) (q (w 0x4944c980e3014a 0x406001899f0d6e 0x197453082730729 0x10341e98aa5085e) (w 0x7cc00b80fb0e6a 0x30644c989190972 0xc4c19186b706ba 0x3ee001899f16a2))) (q (q (w 0xae43fe82731101 0x94c526410598a6 0x11f40bd8a61072a 0x2f406580f3020a) (w 0xc4c08080fb0336 0x1adc5a8830d0646 0xbb41ae8c19133e 0x21e4074858b0b02)) (q (w 0x2dc4a38125026a 0x25dc48c89931306 0x15cc1e940cb8006 0x319c0f980b5081a) (w 0x2be439a812505da 0x2c408840b58006 0x1e443a188010b8a 0x29c0d78ac70796))))))) (q (q (q (q (q (q (w 0x81405082070546 0x45c05a819b01c6 0x3a42c080cb014f 0x494176813510f2) (w 0x1bcc4bb84b9016e 0x2f1431540b1928e 0x33a40bd87bd072a 0xc8c189810508fa)) (q (w 0xd7460c86b716a2 0x267a05ac0e90b16 0x3a42c080b5014e 0x494176813510f2) (w 0x246425c80b1016e 0x1bcc4bb89831326 0x2e22053c003128e 0x2de453087191642))) (q (q (w 0x35ca058c5430622 0x2d61ae87c702ee 0x298407c83b11a75 0x2c619083110162) (w 0x28b439f880104b9 0x2de3d387a90f5a 0x310438b80b11b31 0xc4419080b70706)) (q (w 0x27044f58c1f016a 0x150c3e3858b014a 0x56460c80a7112e 0x264c4c1897706ba) (w 0x243c001891900e2 0x82c1b8407192d2 0x3fc14d8170814b 0x1ac0e180a4814f)))) (q (q (q (w 0x2d60918c6a8163 0x3d40ca80b10031 0x66c00b80d100d2 0x82c10081b3002a) (w 0x8606880208197 0x29603581c70149 0x66c08380590031 0x6605e8215032a)) (q (w 0x131202cc1c5070d 0x2f651689c7067e 0x61c27a810301d9 0xe2a071c6a50d46) (w 0x18203dc32d00f6 0x740ca865114ba 0x7607f820b014e 0x30f2015c0dd0055))) (q (q (w 0x321406b81f314ea 0x2d40d14061834a 0x186633806101b6 0x182014c20b0051) (w 0x251c25681a509f2 0x3bf443c40618052 0x1c8424c80990526 0x28b434387730ede)) (q (w 0x1a541b083630e8a 0x1ff431f86430cba 0x37ec6808777100a 0x264c4968ba51be6) (w 0xc2a389830d6e 0x2c4469840c8133 0x1403583e9014a 0x552002c0030536))))) (q (q (q (q (w 0x29632082250d2a 0xf9c64e80e30031 0x3004330865d131a 0x264c496817314c2) (w 0x18fc07785ee8033 0x1a1c2ec8077101a 0x19741e4838b109e 0x3004104831918c2)) (q (w 0x1d6c03d81730032 0x140528ce90fa2 0x264c49686f308f2 0x151c10589830d6e) (w 0x2642c585850b02 0xc14d889712b2 0x6401d8c88814b 0x1ff41968319145a))) (q (q (w 0x314c16283b10766 0x1adc4c980a51246 0x16042a3820b1306 0x256404c858b0b0a) (w 0xee001829b112e 0x29840b981bb05c9 0x33a419682930d32 0x1c845d58c8918c2)) (q (w 0x28b44e383010902 0x151c430885b0e4a 0x3502052c58b0b0a 0x151c1d8864117ba) (w 0xb9403b8292814f 0xaac18c86090716 0x140b980191802 0x136c23f847900f6)))) (q (q (q (w 0x2f4315878d0ffa 0x151c10586f30076 0x33a43de80a50b02 0x1adc05387790fa6) (w 0x2642c585851306 0x264c14d889712b2 0xbaa002c003125a 0x1f4405780770e7a)) (q (w 0xc34162838b0902 0x16142c58ce9000a 0xa6c4c9892d0132 0x1adc44b8959014e) (w 0x1844a380031306 0x5644bb899f0052 0xc038896912ee 0x1400e8070800b))) (q (q (w 0x16001897702b2 0xc00cc1590506 0xa442c80048053 0x364320840a800b) (w 0xc945898b5100da 0x6dc1ae86270d6e 0x1400c895e8053 0xc4c140058006)) (q (w 0xee1f280168033 0x12ec0fc8051017d 0x73c20284d480a3 0x1ac17680e10962) (w 0x1860a782850406 0x3f448787f90611 0x6aa035c0050b12 0x7c4002406d8242)))))) (q (q (q (q (q (w 0x1c6035802315ae 0x391a03bc54b0009 0x92a038c06b00e2 0x1dc26c80090852) (w 0x65c038806b000a 0x267a035c00500e2 0xb6c4c6401d803a 0x20443c40718b12)) (q (w 0x1cec57b899f01fe 0x162407e8071099a 0x251c002806b003a 0xbdc1968460803b) (w 0x273c3bb8a170dd6 0x16242a38537142a 0x1a9c04340718d6e 0x32c010819b0a22))) (q (q (w 0x1c444b801501a2 0x246407e89931306 0x82c00e800509b2 0x273200ac00300d6) (w 0x273c6918c511dae 0x8648c86b70b12 0x263457b80270e75 0x64c109804510f2)) (q (w 0x8040ae80fd043a 0x115c010402781a2 0x1b440138531013e 0x1c444b85890c72) (w 0x246407e89931306 0x1403589470006 0x256200ac015003a 0x142c480150702)))) (q (q (q (w 0x6aa00ac06b019a 0x2b5c49e401d805e 0xb8a010c01512ee 0x27044f5872b04c6) (w 0x9e1ae800501fa 0x397a017c54f14d9 0x25cc4908e271d5a 0x253c00284a100f2)) (q (w 0xc00a896f0042 0x12846b88dc2808b 0x844a780790d6e 0x1ae002801501fa) (w 0x1141fd81bd1041 0x1f5c7a4806b0556 0xd7402387a51092 0x33448280270c7a))) (q (q (w 0x25dc01189710bb2 0x1adc4b784a101fa 0x54010894f00f2 0xaea002c003000a) (w 0xc09c84fd092a 0x167420981c8802b 0x561538015040e 0xc00281e312c1)) (q (w 0x9e06880548043 0x11600285b90305 0x254449f80630021 0x2494002835d008a) (w 0x260c011897d12fe 0x241a008c0030042 0x260c002801100de 0x38403940118006))))) (q (q (q (q (w 0x15c339817e8043 0x27c46dc8187028e 0x127420981e70802 0x7fc5e185a11a92) (w 0x74c6bd84fd092a 0x79400a85b903ca 0x146bd89470b72 0x142dc81e503ea)) (q (w 0x25640098136802b 0x1413f8005019e 0x271c7a486e28027 0x216c3d787250e8a) (w 0x4c4a3404590c2 0x35ec0024013802a 0x19044ca40138026 0x142424a8006808f))) (q (q (w 0x1400989691276 0x23a469e894c800f 0x1d400785051206 0xa202ac88d000a) (w 0x240a014c0050b72 0x223402a802900de 0x24740088015000e 0x144b4859112ca)) (q (w 0x39c4a340078026 0xbc62e40139e76 0xc943948b511626 0x24b44c98007112e) (w 0x5600886b706ba 0x54014c027128d 0x1c07e80050756 0x12017c0110d6e)))) (q (q (q (w 0x204c60040298052 0x27044f5872b05c6 0xa45bf889680ab 0xa64c680550f4a) (w 0x267c1ae80fd005e 0x1400384d90026 0x3002017c20b121e 0x27ac39582e30c1e)) (q (w 0xeb413e40579382 0xf6c3cb837d0efa 0x1f5c4048eab1932 0xeac02b87a51092) (w 0xd7407e80110bb2 0x16342c784a10d6e 0xf22031c0070c7a 0x16342c78c010f2a))) (q (q (w 0x212402387a50c7a 0x24b4031898d00aa 0x256407e835d1326 0x1adc105890f005e) (w 0x1c26c8013133e 0xf7a035c011000a 0xb8c0258d2b0376 0x216c42e87250fce)) (q (w 0x1f243da806b10c2 0x1544248eab008e 0x163c2c68063131a 0x256425081b50c7a) (w 0x3f44968993005e 0x267c00886b706ba 0x1400384d90026 0x2fda017c20b121e)))))))) (q (q (q (q (q (q (w 0x225c00a83250cc2 0x3f40028947004e 0x3f401486b7000e 0x4c4cf802986ba) (w 0x243c002800709b2 0x181c583404b8416 0x1c941f9406b8c12 0x3adc39988611cbe)) (q (w 0x2124755804700d6 0xd7407e85d900ae 0x18f425080110d6e 0x11c3b04057800e) (w 0x15c4c680551092 0x256431e858f0b1a 0x267c35b802f0096 0x243c07e835d0026))) (q (q (w 0x136400880050416 0xbe4968993000e 0x53c01081c300c1 0x7940b38f3b128e) (w 0x8626c80050b72 0xa6003802f0052 0x31e2025c05700c5 0x2bec02bcc6915c2)) (q (w 0x11c3d2863d07b6 0x12c4c680551092 0x3f41ae8993125a 0x8435b802912b2) (w 0x1860088007005e 0xdf41d6805704f9 0xd7400380fd0d6e 0x3aac3cb80610efa)))) (q (q (q (w 0x1543d28849008e 0x163c2c6804b131a 0x4407e835d0c7a 0x8435b892d1326) (w 0x1c0148959005e 0x84007890e8043 0x1a9c097400f800a 0x5413882ee8043)) (q (w 0x8405f401586ba 0x8d2010c003006a 0x8bc04283cf0356 0x83c10c809d1a26) (w 0x185443c849b0042 0x57c013856501a2 0x75c45240218006 0x4640298da70356))) (q (q (w 0x38f463180dd043a 0x9e00180d502be 0x55c14b8035012d 0x19745f980270516) (w 0xf5475b88790b02 0x125402286150c7a 0x844ac894706e6 0x4c4cf86b7002a)) (q (w 0x141bb835d03fe 0x3f44c9800f09b2 0xc44a34013800e 0x14009890f02ca) (w 0x41f580c2802b 0x263434d809101aa 0xa8c0d781b70cba 0x217c16f82e30e02))))) (q (q (q (q (w 0x26c43f68b050e4a 0x74c4cf86b701fa 0x6100800502ca 0x28b478e87210741) (w 0x6dc77782e30f1a 0x3f42ec862713c6 0x19ac59f40218942 0x14c406a8021131a)) (q (w 0x16042c68d790856 0x264c00780070002 0x243c0e9899f0d6e 0x544ac80110026) (w 0x60018005092a 0x76001801d0141 0x160408e804d1e99 0x46c00e802b0e1e))) (q (q (w 0x31c14a806501ea 0x6b4539839910f2 0x251a00ec20102ca 0x3c00e83550002) (w 0x14009890f01fa 0x23c003801512b2 0x74c4cf801512b2 0x1407e8013121e)) (q (w 0x1b40334001800e 0xa0c000400f8006 0x46f880048027 0x3f41ae8092802b) (w 0x227431381b70156 0x136400888b10012 0x540098023000e 0x9e0008005092a)))) (q (q (q (w 0x112c55282551a39 0xa60c6841d0382 0x142424a80270da2 0x8c00384d90de6) (w 0xc00a80050002 0x21b47a28020804f 0x18f430a85810b1a 0x24e44a08943054a)) (q (w 0x4c00280010046 0x3f400886b70da2 0x9c0ee835d000e 0x4600384d9002a) (w 0x1bcc28484950051 0x10400180050046 0x5400285b90342 0x1c000801109b2))) (q (q (w 0x1605489a08003 0x76c00585ad06e9 0x1e687812d0436 0x267a008c00102d9) (w 0x160008969000a 0x136479d80071341 0x164cf80050002 0x12da009c09f0321)) (q (w 0x5c2688c6b01d6 0x23240098b1b01c2 0x33c27c81a5095a 0x44d089690da2) (w 0x8441ec80108027 0x271c62f87730e46 0x17645168721145a 0xc4c1ab837e802b)))))) (q (q (w 0x1ff40ef80108043 0x176402180150e46 0xe2008c0210a82 0x7cc072819b0116) (w 0x14544c083af081a 0x314c23c847b1726 0x28b418088010b82 0xbb42a08817103a)) (q (w 0x31400840158002 0x28b439f84628023 0x443d387a90f5a 0x17944ee40118a82) (w 0x271c5168b931302 0x13c0010602 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,229),(2,2031740),(3,17114833109),(4,136903559970901),(5,14631420108),(6,16710942804),(7,828760197904236585),(8,3992003549334822581361717396596619273686229009),(9,9150602991187201597526),(10,268655334124208851636846725575237283783688280323981329),(11,9798992004),(12,2031716),(14,5030594713060973952529466191585302),(15,876646),(16,175930249584699),(17,2040039),(18,4612122903329531805725),(19,69288544843964222691849630856608596034),(21,10537312390),(22,110510717673609),(25,140204377432257),(26,12685000861),(27,15237506058024617558038),(28,7231862353554092130437),(29,932355637140144260),(30,12953559214),(31,140202632118429),(32,16711745600),(36,138000320405637),(39,1148532264726044808),(40,8523355129940049723432),(44,1040449724912885800),(46,673520986815901224216717041676),(47,1148541614803321047),(52,103366442500244),(55,16711950529),(60,8322211925),(62,17114833127),(63,9408974508407926726857),(70,9298167925025503092800),(71,9150287690827123302422),(74,37782510954693659789369373),(77,77078171598920747956019263),(79,121510330744989),(80,103366039732372),(81,117661972267093),(89,170158797699029966205144363589583417737245),(91,11843287132413880868893),(92,8523377664984241242311),(93,140202632257693),(96,846764701413171340),(98,1441220604597739537),(100,140203706155153),(102,2040001),(104,14295474325),(105,1008923974744932437),(111,7416383846284553920552),(112,14295408774),(117,1466515),(120,140199612096657),(123,9298194957618987671645),(132,414377900465373192),(137,8117526774615044055174),(146,14429692051),(148,140199410892957),(149,4612140935321234145297),(152,972894631594893445),(153,9408839364680615092369),(154,9150490370406500933672),(159,1148557008301654231),(166,1148522918877257861),(168,42374254146951490229057084915230965917),(172,125350835830825),(181,2535558711631445802927863023935496),(184,869299194305052712),(186,119860794826897),(188,1148544912465666238),(190,110513871790215),(192,1148544913069760644),(194,1148541614467653789),(205,11074052136),(209,117108324352147),(211,17114521772),(212,1148541614333436064),(218,5839167517),(226,127005338427432),(229,126455045472297),(230,126455515504774),(234,1013427027636887699),(236,122060287959187),(242,16912449632),(244,3837138962656239206408),(246,101716034101288),(247,91820295004200),(249,968384434159108228),(251,7674633752568625430568),(253,1148541614735728785),(255,136352328261673),(258,102815344337044),(259,12483698728),(264,122416283436329225825599492),(270,990895282853224595),(272,123315045764145496264917058),(276,1148556458545815753),(280,1148528418851627184),(283,140204713033943),(289,136903760986196),(293,14227914836),(300,1148538315999994006),(301,140203236532439),(308,65894131933361395673047185),(310,140203236532264),(311,117110337732755),(321,2039848),(327,7674624743720103247912),(328,11879686184),(329,218257487486980),(333,12953460776),(358,136904298905686),(368,767560909431251630550757457942),(374,110510717607976),(378,8523301065852458090536),(383,1148544912062472232),(388,3375126),(445,9408879931166081867977),(453,562996686692261900),(455,1013427027636887685),(474,1459212463857246217),(519,119860794851473),(541,1013427027905683604),(544,123709957972125),(553,138554371768461),(554,13134550210374361554989),(556,936844940499099784),(558,1148538315999994054),(559,37782658542159797596684305),(576,1878069770600489020),(587,1148541614534762641),(594,222669895155716),(599,1148544913472086056),(613,1585320400987480081),(621,1585335794821365789),(625,9408879931164336685096),(627,6510272597),(657,18790621189),(660,4612140932571649646633),(712,14362132566),(751,15436906723),(757,2988723844902211919876),(777,479170744280076426255796122605867265130540),(778,292768063391186961),(782,68916926151808524284928198),(784,8781663611061588770958),(845,127007486189734),(852,53332488618006),(904,15089999660526313381934),(912,1531279404817883141),(915,34087410778120),(916,68723839295510),(922,136354073288905),(923,3350799),(924,3481873),(929,3514649),(930,3547417),(945,3984960646211441106985),(951,1783483730447679532),(953,1819512527466643500),(957,32038674262801896899411984),(960,31133418946813199999688726),(983,3547457),(984,3252549),(996,14610298737421724516418),(1000,32039854998555396720312336),(1024,3514721),(1030,3449189),(1051,1071971074282225837),(1073,88514981232656),(1076,436900847076171858),(1085,14056905430107952029764),(1087,1148541615004549255),(1131,68725987008597),(1164,67),(1238,563003285440184342),(1243,3416421),(1248,3383607),(1251,3416445),(1252,4612172460519632535612),(1259,140203706269907),(1265,468430991934406697),(1287,9408695258289840373905),(1290,37782510954696409709248534),(1302,3416405),(1313,7084252333680798203926),(1328,262470492037476332793191841836),(1346,114861087508177387602452557),(1352,3383655),(1387,16711852233),(1399,123709488177345),(1403,153937466695697),(1421,9408956488511255027847),(1429,126035128867289459990233148),(1437,16711950537),(1447,292766964349321224),(1458,1585335794821341201),(1465,140203706245310),(1467,140202431127709),(1473,309517049934625056153391317009),(1478,140203706269883),(1487,1441220604597764125),(1496,1148544913740849359),(1502,3837138962656239206417),(1517,1035945576267300947),(1526,1441187619047596049),(1538,1135017067729657917),(1572,62871559003799854209179781),(1577,1585335794821406800),(1584,1711436584052023325),(1585,74961075566961964667256977),(1589,623989487689483388551901184148),(1599,1117003217700716560),(1600,1148547662855405744),(1601,140200686092433),(1615,1148544913740849353),(1622,1148555359436914878),(1628,140203236311206),(1655,4612122903329531731990),(1666,16711868617),(1673,936844940499099788),(1681,563003285842878486),(1695,3547223),(1705,140202833731774),(1713,15237483539476121313302),(1723,119860794826885),(1725,16711950551),(1729,1040453574143393927),(1735,15101239496),(1737,4612172457769041264669),(1760,1071983719337238694),(1765,7563957791726800871560),(1816,1445724207111176252),(1829,1013431976714739913),(1871,13208337187768711503919),(1904,1121519466880598216),(1906,17114579119),(1917,12986944728738600443921),(1918,153933104422919),(1925,1148540514217754688),(1927,140202699489376),(1951,11806479192864413949969),(1957,1117016417478811854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x9a014c35b17d9 0x9e2e08c5308f6 0xa4c77e8745100a 0x150451687210422) (w 0x84014876f0ee6 0xa4c77e402f818a 0xbc39e8523094a 0x8401487730ede)) (q (w 0x20040134021818a 0x4401087a70f5a 0x49409a8879002a 0x15044b489931232) (w 0x64002801312b2 0x4600186030bbe 0x2684008818512ed 0x17aa008c00112d2))) (q (q (w 0x89c056801b08b6 0x2e7c08884db0b82 0xe2c05b873d0ffa 0x153419289930902) (w 0x37a00ac959112e 0x3b940f98291039a 0x18741f481d9034e 0x13f42cf849500be)) (q (w 0x4400a89770006 0x1430185df0026 0x44b489a10032 0x252008c9470006) (w 0x1fa009c58707ae 0x34400b843b10fe 0x1aa200dc38f03aa 0x1c44530822108fa)))) (q (q (q (w 0x1e02010c35b0646 0x2caa013c58708f6 0x1ec43d38b4f076a 0x1f2432180c504f2) (w 0xd6c010812b14c2 0x17411685f2805f 0x26dc39c83b50b76 0x1e9c3d58b4f1ac6)) (q (w 0x31413c87b10f4a 0x29843e487370c86 0xd6c2ec85450442 0xc607e80271706) (w 0x29843218e310189 0xbc010803108be 0x3f45c1835b004e 0xa3c0fb81288043))) (q (q (w 0x21e463f815b02ea 0x348c3948b770042 0x6448c801b12ee 0x26844c980050da2) (w 0x425c801101fa 0x1b84218887a8037 0x2722013c6411392 0xc9405987d10c86)) (q (w 0x88c3bd402f8a8e 0x1ebc40683850be6 0x1b842188855109e 0xc9401786411392) (w 0x84677835b0a8e 0x17640098d230e52 0x8a44bb401381fa 0x12e400d88970026))))) (q (q (q (q (w 0x1436880191232 0x400889a11326 0x4c46b89588027 0x268200cc0050022) (w 0x57c000800302a2 0x225c00c89770b4e 0x1b440098959036a 0x444d084d9000a)) (q (w 0x44a002c9470002 0x4665c869b013e 0x7b40e280350141 0x34407584b10022) (w 0x114c640401385fe 0x35dc1028039040e 0xbb400b819b0782 0xc06882ff0026))) (q (q (w 0x9bc0f780108027 0x14417f82f50962 0x2ddc03e80130002 0x194c5d8800a8023) (w 0x22405082450d4a 0x4a401a82070336 0x360c2578b8d002e 0x3442d98b77024a)) (q (w 0x2684002898d0cd2 0x4e0008969095a 0x2c6c22e80e118d5 0x19a411b84f907ce) (w 0x251c00084ad1342 0x26844b4825b0026 0x4e0008005131a 0xac03481ed0141)))) (q (q (q (w 0xbfc6e086a5006a 0x5e3348c9f00b2 0x13cc27782590171 0x32b4122814d0ca6) (w 0x4a410380490112 0x12bc5c6819b006a 0x5c28985b30302 0x2634334825b0026)) (q (w 0x44d08969000a 0x8dc4cf8013002a 0x260c12d866912ee 0x25a44d08005131a) (w 0x20da009c0030002 0x138c39a800b040e 0x16045b98179171a 0x151c6778a1506aa))) (q (q (w 0x3f40088897064a 0x4c3348007133e 0x44d08005131a 0x26b4051400b928e) (w 0x92c25080fd09b2 0x2e00280130016 0x2684002826d1319 0xa0c000800b12ee)) (q (w 0x2e00089a0800b 0xa6c118836f02e1 0x2c002890f128e 0x3a7c17040058506) (w 0x1400081b705c6 0x3e075800e8023 0x141ad81b10049 0x29842c38efa8027)))))) (q (q (q (q (q (w 0x190463086dd0d72 0x1eb46c989c71002 0xc9479f827b0f4e 0x5600285470a52) (w 0x5e24c802d009d 0x66002827b1779 0x44a58ad71341 0x58422c803c8037)) (q (w 0xc0ac40219906 0x16c0274025800a 0x3f457b810f10f2 0x132c530402b800a) (w 0x1ca45b28029018a 0x1d0c3d680fd1a46 0x3a014c745100a 0x3c40ad8c631892))) (q (q (w 0x1cd4015802910f2 0x267c4c980d116ee 0x3e0028ad7000e 0x19043708d3f10a9) (w 0x285400a8587005e 0x225c2a38013064a 0x1c4cf8d23001e 0x264c48c837703fe)) (q (w 0x9407e8ad71306 0x3e00180050036 0x21e402d84990041 0x243c07e8af7021e) (w 0x56002801b15ae 0x4422a86430ec5 0xcc4c686270bb2 0x27045488007133e)))) (q (q (q (w 0x5439e873b136e 0x9407e800f121e 0x6c56b89831326 0x25da007c003000a) (w 0x103a007c00f15ae 0x56c078804f1b96 0x298454286128023 0x26dc4e387ad100a)) (q (w 0x1d1413a827106f2 0x7a4393873d0e86 0x140ac80fd021e 0x2ddc00840158006) (w 0x4c013802e8023 0x444448c050a8e 0x1ca4691801500b6 0xf5c43680071292))) (q (q (w 0x3f40db89e30032 0x24fc31389151286 0x3449e804102b2 0x14007801b128e) (w 0x4c401d40078006 0x50c4eb86210346 0x354c33781490296 0x140c2d38e4b1e96)) (q (w 0x1c00d81a915ae 0x346c78006801b 0x197401b8308800f 0x6443784990192) (w 0x240412180fd036e 0x24e406686ab0c4e 0x25644ae824b12a2 0x140018001000e))))) (q (q (q (q (w 0x5640148af6800f 0x25da006c003000a 0x3e002800302b2 0x872008c4b9000d) (w 0x3a009c0c108a2 0x56003897709ce 0x2140098d130069 0x5aa009c01702b6)) (q (w 0x125c43c806504f6 0x7944c68627036e 0x61409f837b112e 0x13f42cf85b91306) (w 0x544878003000a 0x5a00dc00b128e 0x5a42d380218266 0x225c04d861510f2))) (q (q (w 0x25a44a380fd036a 0x6c00380050022 0x2e005890f002a 0xc00281591279) (w 0x35ec00584d91a0a 0x235c004401b8016 0x400d896d0016 0x96000897b000e)) (q (w 0x244b788d712c1 0xc003800b0036 0x1446b8158804f 0x5a014c003000e) (w 0x21cc041815b0182 0x3f400c803f0176 0x6c004802912be 0x2c01280270c4e)))) (q (q (q (w 0xae0028007036e 0x34a010c15b0041 0x4a016c0070036 0x647878873091a) (w 0x257c01680fd0056 0x2431381b70052 0x2c01280270036 0x224a013c007000a)) (q (w 0x6d443a85810042 0x2f6c07b800d10d2 0x9c4b8801f0b22 0x6c00486d10046) (w 0x1c00580251232 0x6c770400d8022 0x36008800d0016 0x3f425080650211))) (q (q (w 0x4ca008c007000a 0x126400b80131e16 0x49c008886b10c6 0x23fc48980fd1486) (w 0x2c00486d1011a 0x1c006801b1206 0x6c16640098002 0x24fa006c0090016)) (q (w 0xc004800b1676 0x2459d800a8007 0xfc22082688027 0x5a424d81fb0b4e) (w 0x6d400c888910da 0x24009894b01fa 0x340018627036e 0xe0028001000e))))))) (q (q (q (w 0x8c00180131281 0x4c47f40038016 0x2bbc00740038006 0x2600180cd12d2) (w 0xa7c0e58a0f0079 0x21e40be836f1906 0x268430185410022 0xc066800900f2)) (q (w 0x2e0008007000a 0x3f44d0836f0039 0x33400589770012 0x40028003000e) (w 0x2403c80fd011e 0x160038003019a 0xc00080cd1341 0x4019898c8003))) (q (w 0x600180cd000a 0x1600180cd0029 0x140378001128d 0x6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h10 h12 h15 h16 h27 h28 h36 h44 h58 h59 h64 h79 h91 h116 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u116 116),Z1853,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z284,Z3943,Z284,Z284⟩,Z1213,Z2042,(R u120 Z2901 120)⟩,⟨⟨(R u27 Z532 27),Z4068,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1470,Z2257,(R Z3237 u59 59)⟩,⟨⟨Z883,Z4143,Z883,Z883⟩,(R (R Z1630 u16 16) u64 64),Z2382,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 Z1891 101),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z336,Z3988,Z336,Z336⟩,Z1229,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z656 79),Z4085,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1514,(R u101 Z2304 101),Z3333⟩,⟨⟨Z926,(R Z4166 u60 60),Z926,Z926⟩,(R u37 (R u1 Z1672 1) 37),(R u79 Z2415 79),Z3610⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1111 85),(R u37 Z1915 37),Z2770⟩,⟨⟨Z401,Z4017,Z401,Z401⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z752 79),(R Z4107 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1538,Z2341,Z3436⟩,⟨Z959,Z1753,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3649⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3886,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2824⟩,⟨⟨Z495,Z4036,Z495,Z495⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2194 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z811 79),Z4125,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u27 Z1566 27),Z2366,Z3508⟩,⟨Z1008,Z1796,Z2541,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R Z1865 u116 116),Z2601⟩,⟨⟨Z290,(R Z3949 u36 36),Z290,Z290⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4072,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,(R u85 Z1493 85),Z2266,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,Z1637,Z2388,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R (R (R Z2668 u36 36) u56 56) u60 60)⟩,⟨⟨(R Z349 u69 69),Z3996,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4090,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1518,(R u101 Z2316 101),Z3341⟩,⟨Z931,(R u101 (R u65 Z1698 65) 101),Z2420,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u120 Z2790 120)⟩,⟨⟨Z405,(R Z4022 u36 36),Z405,Z405⟩,Z1326,Z2156,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z756 79),(R Z4112 u36 36),(R u79 Z756 79),(R u79 Z756 79)⟩,Z1542,Z2346,Z3446⟩,⟨(R Z983 u91 91),Z1758,Z2474,Z3665⟩⟩,⟨⟨⟨Z174,Z3901,Z174,Z174⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u120 Z2837 120)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,Z1433,Z2205,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z818,(R Z4130 u60 60),Z818,Z818⟩,Z1583,Z2370,Z3515⟩,⟨(R Z1014 u28 28),Z1800,Z2557,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R Z1869 u116 116),(R Z2615 u59 59)⟩,⟨⟨(R Z297 u69 69),Z3953,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u120 Z1221 120),(R u120 Z2051 120),(R u57 Z2924 57)⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4077,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1503,(R Z2274 u76 76),Z3319⟩,⟨⟨Z904,Z4153,Z904,Z904⟩,Z1649,(R Z2404 u15 15),Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,Z4002,Z372,Z372⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z698,Z4099,Z698,Z698⟩,Z1525,Z2329,Z3378⟩,⟨(R u27 Z941 27),Z1729,(R u79 Z2426 79),Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z437 65),Z4026,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1337 u122 122),(R Z2166 u122 122),Z3158⟩,⟨⟨(R u79 Z772 79),Z4116,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1546,Z2353,Z3452⟩,⟨Z990,Z1762,(R Z2485 u128 128),Z3689⟩⟩,⟨⟨⟨Z183,Z3908,Z183,Z183⟩,Z1187,(R u101 Z1998 101),(R u120 Z2841 120)⟩,⟨⟨(R Z511 u76 76),Z4044,(R Z511 u76 76),(R Z511 u76 76)⟩,(R (R Z1443 u76 76) u91 91),(R Z2220 u123 123),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1595 79),Z2374,Z3522⟩,⟨Z1020,Z1811,(R Z2565 u58 58),Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3787,Z35,Z35⟩,(R u85 Z1066 85),(R u37 Z1879 37),(R Z2620 u59 59)⟩,⟨⟨(R u79 Z331 79),Z3959,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1225,(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z645 79),Z4081,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1510,(R u37 Z2287 37),Z3325⟩,⟨⟨Z922,Z4159,Z922,Z922⟩,(R Z1656 u128 128),Z2411,Z3596⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,(R u85 Z1106 85),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z381,(R Z4011 u60 60),Z381,Z381⟩,Z1293,Z2117,(R u57 Z3111 57)⟩,⟨⟨Z721,(R Z4103 u36 36),Z721,Z721⟩,Z1532,Z2335,Z3395⟩,⟨Z946,Z1749,Z2435,Z3639⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,Z1154,(R u37 Z1959 37),Z2799⟩,⟨⟨(R u65 Z449 65),(R Z4031 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u27 Z1352 27),Z2170,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z776 79),(R Z4121 u60 60),(R u79 Z776 79),(R u79 Z776 79)⟩,Z1557,Z2359,Z3488⟩,⟨Z996,Z1784,(R u57 Z2490 57),Z3708⟩⟩,⟨⟨⟨Z259,(R Z3915 u60 60),Z259,Z259⟩,Z1196,Z2011,Z2852⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4049,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,(R u21 Z1452 21),Z2251,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4139,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1608,Z2378,Z3540⟩,⟨Z1029,Z1845,(R (R Z2588 u116 116) u122 122),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1040 u116 116),Z1855,Z2594⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z1214,(R u120 Z2043 120),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4069,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1475 85),Z2260,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z894,(R Z4145 u60 60),Z894,Z894⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2383,Z3566⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3795,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u21 Z1077 21),(R u101 Z1892 101),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u79 Z343 79),Z3992,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1235,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z657 79),Z4086,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1515,(R u101 Z2307 101),Z3334⟩,⟨⟨Z927,Z4167,Z927,Z927⟩,(R u37 (R u1 Z1677 1) 37),Z2416,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2771⟩,⟨⟨Z402,Z4019,Z402,Z402⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R Z2142 u10 10) u58 58),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z753 79),(R Z4108 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1539,Z2342,Z3437⟩,⟨Z968,Z1754,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3651⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3896,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2826⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3192⟩,⟨⟨(R u79 Z812 79),Z4126,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u27 Z1571 27),Z2367,Z3509⟩,⟨(R Z1010 u28 28),Z1797,Z2551,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),Z1866,Z2604⟩,⟨⟨Z291,Z3950,Z291,Z291⟩,(R u120 Z1218 120),Z2048,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4073,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1496,(R Z2271 u76 76),(R Z3263 u123 123)⟩,⟨⟨Z899,Z4149,Z899,Z899⟩,Z1638,Z2390,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3816,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2083 57),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z4092,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,Z1519,(R u101 Z2317 101),Z3351⟩,⟨Z932,(R u101 (R u65 Z1703 65) 101),(R u79 Z2421 79),Z3617⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1328,Z2158,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z758 79),(R Z4113 u36 36),(R u79 Z758 79),(R u79 Z758 79)⟩,Z1543,Z2347,Z3447⟩,⟨(R Z986 u91 91),Z1759,(R Z2482 u128 128),Z3666⟩⟩,⟨⟨⟨Z177,Z3903,Z177,Z177⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R u120 Z2838 120)⟩,⟨⟨(R Z506 u76 76),Z4041,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1435,Z2211,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z819,Z4131,Z819,Z819⟩,(R u79 Z1587 79),Z2371,Z3517⟩,⟨(R Z1015 u28 28),Z1801,Z2560,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R Z1870 u116 116),(R Z2616 u59 59)⟩,⟨⟨(R Z298 u69 69),Z3954,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z618,Z4078,Z618,Z618⟩,Z1504,(R Z2275 u76 76),Z3321⟩,⟨⟨Z906,(R Z4156 u60 60),Z906,Z906⟩,Z1653,(R Z2406 u15 15),Z3579⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u37 Z1907 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z374 u16 16),Z4004,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z718,Z4100,Z718,Z718⟩,Z1527,Z2330,Z3380⟩,⟨Z943,Z1732,(R u79 Z2427 79),Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1338 u122 122),(R Z2167 u122 122),Z3167⟩,⟨⟨(R u79 Z773 79),Z4117,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1550,Z2354,Z3454⟩,⟨Z992,Z1763,(R Z2486 u128 128),Z3690⟩⟩,⟨⟨⟨Z186,Z3909,Z186,Z186⟩,Z1190,(R u101 Z1999 101),(R u120 Z2842 120)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R (R Z1444 u76 76) u91 91),(R Z2221 u123 123),Z3211⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4135,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1599 79),Z2375,Z3524⟩,⟨Z1023,Z1813,(R Z2566 u58 58),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3789,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),Z2636⟩,⟨⟨Z333,Z3960,Z333,Z333⟩,(R u120 Z1226 120),(R u120 Z2057 120),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z647 79),Z4082,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1511,(R u37 Z2290 37),Z3327⟩,⟨⟨Z923,Z4160,Z923,Z923⟩,(R Z1657 u128 128),(R u79 Z2412 79),Z3598⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,(R u85 Z1107 85),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z383,(R Z4012 u60 60),Z383,Z383⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z722,(R Z4104 u36 36),Z722,Z722⟩,Z1533,Z2336,Z3432⟩,⟨(R u27 Z953 27),Z1750,Z2437,Z3644⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R u85 Z1156 85),(R u37 Z1960 37),Z2804⟩,⟨⟨Z455,Z4032,Z455,Z455⟩,(R u27 Z1358 27),Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z805 79),Z4122,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u27 Z1558 27),Z2361,Z3491⟩,⟨Z999,Z1785,Z2511,Z3710⟩⟩,⟨⟨⟨Z261,Z3916,Z261,Z261⟩,Z1199,Z2020,Z2858⟩,⟨⟨(R u12 Z521 12),Z4065,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u21 Z1455 21),Z2252,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4140,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1627 u16 16) u28 28),Z2379,Z3545⟩,⟨Z1036,Z1846,(R (R Z2589 u116 116) u122 122),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1041 u116 116),Z1859,Z2598⟩,⟨⟨Z288,Z3946,Z288,Z288⟩,(R u120 Z1215 120),Z2044,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4070,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1484 85),Z2261,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z896,Z4146,Z896,Z896⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2385,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u79 Z344 79),(R Z3993 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z660 79),Z4087,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1516,(R u101 Z2310 101),Z3337⟩,⟨Z929,(R u37 (R u1 Z1678 1) 37),(R u79 Z2417 79),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1128,(R u101 Z1933 101),(R Z2776 u56 56)⟩,⟨⟨Z403,Z4020,Z403,Z403⟩,Z1316,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z754 79),(R Z4109 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1540,Z2343,Z3439⟩,⟨Z969,Z1755,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3899,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R Z2829 u56 56)⟩,⟨⟨Z503,(R Z4038 u36 36),Z503,Z503⟩,(R (R u27 Z1367 27) u59 59),Z2198,Z3194⟩,⟨⟨(R u79 Z813 79),Z4127,(R u79 Z813 79),(R u79 Z813 79)⟩,(R Z1577 u15 15),Z2368,Z3510⟩,⟨(R Z1011 u28 28),Z1798,Z2553,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1867 u116 116),Z2610⟩,⟨⟨Z293,Z3951,Z293,Z293⟩,Z1219,(R u120 Z2049 120),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4074,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1500,(R Z2272 u76 76),Z3317⟩,⟨⟨Z901,(R Z4151 u60 60),Z901,Z901⟩,Z1643,Z2394,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1082 21),(R u101 (R Z1904 u69 69) 101),Z2700⟩,⟨⟨Z365,Z3998,Z365,Z365⟩,(R u57 (R u27 Z1251 27) 57),(R u121 Z2093 121),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z4097 u60 60),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1520,(R u101 Z2322 101),Z3372⟩,⟨Z933,(R u101 (R u65 Z1704 65) 101),(R u79 Z2424 79),Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z421 1),Z4024,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1331,Z2161,(R u121 Z3150 121)⟩,⟨⟨(R u79 Z762 79),Z4114,(R u79 Z762 79),(R u79 Z762 79)⟩,Z1544,Z2348,Z3449⟩,⟨(R Z988 u91 91),Z1760,Z2483,Z3668⟩⟩,⟨⟨⟨Z179,(R Z3906 u36 36),Z179,Z179⟩,Z1180,(R u101 Z1995 101),(R u120 Z2839 120)⟩,⟨⟨(R Z507 u76 76),Z4042,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1438,(R Z2217 u123 123),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z823,Z4132,Z823,Z823⟩,Z1588,Z2372,Z3519⟩,⟨Z1017,Z1808,(R Z2562 u58 58),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R Z2618 u59 59)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3955,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u120 Z1223 120),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4079 u36 36),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1506,Z2276,Z3322⟩,⟨⟨Z920,(R Z4157 u60 60),Z920,Z920⟩,(R Z1654 u128 128),(R Z2408 u15 15),Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z377 u16 16),Z4007,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1282 u91 91),(R u121 Z2106 121),Z3105⟩,⟨⟨Z719,Z4101,Z719,Z719⟩,Z1529,Z2332,Z3384⟩,⟨(R u27 Z944 27),(R Z1734 u36 36),(R u79 Z2428 79),Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1143 21),Z1957,Z2796⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1339 u122 122),(R Z2168 u122 122),Z3168⟩,⟨⟨(R u79 Z774 79),Z4118,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1553,Z2356,Z3456⟩,⟨Z993,Z1765,(R Z2487 u128 128),Z3696⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3911,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1193,(R u101 Z2000 101),Z2849⟩,⟨⟨(R u27 (R u12 Z515 12) 27),(R Z4047 u60 60),(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,(R (R Z1445 u76 76) u91 91),(R Z2222 u123 123),Z3227⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4136,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R Z1601 u91 91),Z2376,Z3525⟩,⟨Z1026,Z1814,(R Z2567 u58 58),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3791,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u101 Z1889 101),Z2639⟩,⟨⟨(R u79 Z334 79),Z3982,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1227 120),Z2059,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z648 79),Z4083,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1512,(R u37 Z2291 37),Z3328⟩,⟨⟨Z924,Z4161,Z924,Z924⟩,(R Z1658 u128 128),Z2413,Z3602⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3840,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u37 Z1912 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z396,Z4014,Z396,Z396⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2139 u10 10) u44 44),(R u57 Z3117 57)⟩,⟨⟨Z723,(R Z4105 u36 36),Z723,Z723⟩,Z1536,Z2339,Z3433⟩,⟨(R u27 Z954 27),Z1751,(R (R Z2456 u44 44) u64 64),Z3645⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3883,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1157 85),(R u37 Z1961 37),Z2806⟩,⟨⟨Z491,Z4033,Z491,Z491⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z806 79),Z4123,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u27 Z1560 27),Z2362,Z3500⟩,⟨Z1001,(R Z1787 u36 36),(R u121 Z2516 121),Z3712⟩⟩,⟨⟨⟨Z262,Z3917,Z262,Z262⟩,(R Z1205 u56 56),Z2026,(R u120 Z2888 120)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4066,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,(R u21 Z1461 21),Z2254,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4141,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1628 u28 28) u64 64),Z2380,Z3550⟩,⟨(R Z1037 u116 116),Z1849,(R (R Z2591 u116 116) u122 122),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1046 21),Z1862,Z2600⟩,⟨⟨Z289,Z3948,Z289,Z289⟩,Z1216,(R u120 Z2045 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4071,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,(R u85 Z1487 85),Z2263,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z897,Z4147,Z897,Z897⟩,Z1633,Z2387,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1079 21),(R u101 Z1895 101),Z2651⟩,⟨⟨(R u79 Z346 79),(R Z3994 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨Z671,Z4088,Z671,Z671⟩,Z1517,(R u101 Z2311 101),Z3339⟩,⟨Z930,(R u101 (R u65 Z1692 65) 101),(R u79 Z2418 79),Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,(R u101 Z1934 101),(R Z2777 u56 56)⟩,⟨⟨Z404,Z4021,Z404,Z404⟩,Z1325,Z2154,(R u121 Z3138 121)⟩,⟨⟨(R u79 Z755 79),(R (R Z4111 u36 36) u60 60),(R u79 Z755 79),(R u79 Z755 79)⟩,Z1541,Z2345,Z3445⟩,⟨Z972,Z1757,Z2466,Z3663⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3900,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R Z2830 u56 56)⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,Z1431,Z2201,Z3204⟩,⟨⟨Z817,Z4128,Z817,Z817⟩,(R u79 Z1582 79),Z2369,Z3512⟩,⟨(R Z1013 u28 28),Z1799,Z2554,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),(R Z1868 u116 116),Z2613⟩,⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,Z2050,(R u57 Z2923 57)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4076 u60 60),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1501,(R Z2273 u76 76),Z3318⟩,⟨⟨Z903,Z4152,Z903,Z903⟩,Z1644,Z2399,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3820,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),Z1905,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z366,Z4000,Z366,Z366⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4098 u60 60),(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1521,Z2325,Z3375⟩,⟨Z936,Z1712,Z2425,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z434 65),Z4025,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1336 u122 122),(R Z2164 u122 122),Z3155⟩,⟨⟨(R u79 Z771 79),Z4115,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1545,Z2349,Z3451⟩,⟨Z989,Z1761,(R Z2484 u128 128),Z3670⟩⟩,⟨⟨⟨Z180,Z3907,Z180,Z180⟩,Z1182,(R u101 Z1996 101),(R u120 Z2840 120)⟩,⟨⟨(R Z508 u76 76),Z4043,(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R Z1441 u76 76) u91 91),(R Z2219 u123 123),(R Z3209 u122 122)⟩,⟨⟨(R Z829 u76 76),Z4133,(R Z829 u76 76),(R Z829 u76 76)⟩,(R u79 Z1589 79),Z2373,Z3521⟩,⟨Z1018,Z1809,(R Z2563 u58 58),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3786,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1065 85),(R u37 Z1875 37),(R Z2619 u59 59)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z3958 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1224 120),Z2055,(R u57 Z2927 57)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4080 u36 36),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1507,(R u37 Z2278 37),Z3323⟩,⟨⟨Z921,Z4158,Z921,Z921⟩,(R Z1655 u128 128),Z2409,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u37 Z1909 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z379 u16 16),Z4008,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z720,Z4102,Z720,Z720⟩,Z1530,Z2333,Z3390⟩,⟨(R u27 Z945 27),(R Z1735 u36 36),Z2429,Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1144 21),Z1958,Z2797⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1340 u122 122),(R Z2169 u122 122),Z3178⟩,⟨⟨(R u79 Z775 79),Z4119,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u27 Z1554 27),Z2358,Z3458⟩,⟨Z995,Z1782,Z2488,Z3707⟩⟩,⟨⟨⟨Z258,Z3913,Z258,Z258⟩,Z1194,Z2009,Z2850⟩,⟨⟨(R u12 Z516 12),Z4048,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u21 Z1449 21),Z2250,Z3231⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4138 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1606,Z2377,Z3536⟩,⟨Z1027,Z1817,Z2586,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3792,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u79 Z335 79),Z3984,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1228 120),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z651,Z4084,Z651,Z651⟩,Z1513,(R u37 Z2296 37),Z3331⟩,⟨⟨Z925,(R Z4165 u60 60),Z925,Z925⟩,(R u37 (R u1 Z1666 1) 37),Z2414,Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2753⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z751 79),(R Z4106 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1537,Z2340,Z3434⟩,⟨(R u27 Z956 27),Z1752,(R (R Z2457 u16 16) u44 44),Z3647⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3885,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1159 85),(R u37 Z1969 37),Z2823⟩,⟨⟨Z492,Z4035,Z492,Z492⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z2193 u44 44) u59 59),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z807 79),Z4124,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1562,Z2365,Z3505⟩,⟨Z1005,(R Z1788 u36 36),Z2537,Z3713⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3942,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1206 u56 56),(R (R Z2034 u36 36) u56 56),(R u120 Z2889 120)⟩,⟨⟨(R u27 Z528 27),(R Z4067 u36 36),(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1467 21),Z2255,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4142,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2381,Z3563⟩,⟨(R Z1038 u116 116),Z1851,(R Z2592 u122 122),Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
