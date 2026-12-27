import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2695699 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423108168) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 745539) (lf 1711436586065559612)) (node (node (lf 110511187370119) (lf 15772155968) (lf 110511187370119) (lf 110511187370119)) (lf 4362477609) (lf 1008921229322191048) (lf 3408169)) (node (lf 30238650327047) (lf 68723839311925) (lf 9298167940976811278492) (lf 3178845)) (node (lf 123705863938201) (lf 9445602264933595480224) (lf 1941739) (lf 10939990040))) (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 7315497029) (lf 141304224751809)) (node (node (lf 112710479126669) (lf 2031683) (lf 112710479126669) (lf 112710479126669)) (lf 3691405331) (lf 1802436) (lf 3506485)) (node (lf 1253401) (lf 139101174472885) (lf 1153045214564942032) (lf 3424613)) (node (lf 1368227) (lf 11953832472922519257092) (lf 1067481769849749676) (lf 10469228572))) (node (node (node (lf 1543577607) (lf 105565196386356) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 7449731143) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12617949348) (lf 12765696388745191374874) (lf 3440961)) (node (lf 17044376608787) (lf 35738356146207) (lf 128108474179749) (lf 3187075)) (node (lf 125906229469349) (lf 127007486189767) (lf 1007715) (lf 16644276252))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 5436465225) (lf 3473689)) (node (node (lf 29138736029701) (lf 2031846) (lf 29138736029701) (lf 29138736029701)) (lf 8254873627) (lf 68725718491165) (lf 3490121)) (node (lf 10478020865789331144716) (lf 1441187619047702576) (lf 136904835915977) (lf 83572547584016)) (node (lf 127005875314855) (lf 1477220814650114056) (lf 2097401) (lf 1925150)))) (node (node (node (node (lf 286739) (lf 15033720928) (lf 286739) (lf 286739)) (lf 792726454291169416) (lf 1794253) (lf 141304224522429)) (node (node (lf 110510650499205) (lf 13423370312) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783081) (lf 6107619411) (lf 3522857)) (node (lf 84022336846697872777953286) (lf 33538661785629) (lf 122610177982670) (lf 3318163)) (node (lf 106113677861009) (lf 565315) (lf 1941613) (lf 105563317338136))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 15906513101) (lf 141304157438144)) (node (node (lf 17043571204103) (lf 117661166649416) (lf 17043571204103) (lf 17043571204103)) (lf 12550856883) (lf 1540278906820018198) (lf 3424567)) (node (lf 153933305790484) (lf 103915996946589) (lf 1153045214430625952) (lf 3285391)) (node (lf 29140078370853) (lf 15369576645) (lf 909359) (lf 98966515908636))) (node (node (node (lf 2617434119) (lf 117659824472116) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 14027448519) (lf 3293453)) (node (node (lf 1543675923) (lf 15436873824) (lf 1543675923) (lf 1543675923)) (lf 1396149973036711958) (lf 14832853147) (lf 3547567)) (node (lf 10404224882845128286226) (lf 4228341791) (lf 1044961022799544484) (lf 3416479)) (node (lf 6641602578041397330052) (lf 127007083520135) (lf 811059) (lf 11274616862))) (node (node (node (lf 40134925950983) (lf 12214689846) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 6510223437) (lf 3277083)) (node (node (lf 1237015) (lf 16912449643) (lf 1237015) (lf 1237015)) (lf 16845873339) (lf 16980353243) (lf 3260747)) (node (lf 121508719763613) (lf 175926223011888) (lf 136904835899561) (lf 98965710602256)) (node (lf 127005875298439) (lf 128106595147973) (lf 1024123) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 1884323) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 1925327) (lf 1139548160517701820)) (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 106114751733905) (lf 1728659) (lf 3260715)) (node (lf 100615582834823) (lf 106115557187765) (lf 193520556802128) (lf 3473761)) (node (lf 1008911880453062808) (lf 1614019) (lf 8389501005) (lf 117657945423896))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 13758931085) (lf 3195139)) (node (node (lf 113809185431687) (lf 13422649416) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125476) (lf 122060220809366) (lf 3391803)) (node (lf 88520954929289) (lf 7084401006900703232156) (lf 8634112179769926238370) (lf 3457393)) (node (lf 55528088969221) (lf 13758931077) (lf 7449976881) (lf 13087506460))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 16040714439) (lf 3522833)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 104465887019174) (lf 16846119067) (lf 3342661)) (node (lf 119859250946194) (lf 96111964126363120197550110) (lf 1071984270166999238) (lf 3539325)) (node (lf 30239724216359) (lf 127008023044231) (lf 2056403) (lf 548894))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 3288719401) (lf 6510223377) (lf 3359007)) (node (lf 17044108140551) (lf 1548349) (lf 16980386013) (lf 3359063)) (node (lf 990895282651873420) (lf 141300197744801) (lf 1049465172316979368) (lf 117657408552976)) (node (lf 1384489) (lf 1044949476249747652) (lf 1007675) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 483363) (lf 1679437) (lf 210014909087806)) (node (node (lf 7379454313395251101828) (lf 1884355) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691421747) (lf 14765670596) (lf 3375413)) (node (lf 118209782145159) (lf 139100906021045) (lf 141302345490593) (lf 3228003)) (node (lf 319523) (lf 1613893) (lf 68726792429613) (lf 10201423896))) (node (node (node (lf 11074117765) (lf 15771959336) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 1695823) (lf 3293443)) (node (node (lf 10035389090457605734408) (lf 123159664394326) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103366241173668) (lf 1794139) (lf 3309887)) (node (lf 10268885128) (lf 4362592315) (lf 1603340847750594596) (lf 3359091)) (node (lf 88255274378863047984037892) (lf 47834058006599) (lf 202317522370608) (lf 125354795368476))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 16040714383) (lf 3277079)) (node (node (lf 29138736029715) (lf 16644866148) (lf 29138736029715) (lf 29138736029715)) (lf 855784546461073558) (lf 68725718605853) (lf 3375433)) (node (lf 33537050976269) (lf 105015844192430) (lf 1071983720075411622) (lf 3441023)) (node (lf 100617059377319) (lf 1646665) (lf 1728691) (lf 15033171998))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 3288703017) (lf 123709085556937) (lf 3211559)) (node (lf 47830433718279) (lf 33539064504349) (lf 16980353229) (lf 3490135)) (node (lf 1288063580369010702) (lf 141300197630113) (lf 893035) (lf 16644177936)) (node (lf 1333091880732508196) (lf 1044949476249747592) (lf 2072701) (lf 1597475))))) (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 12175328519692063703106) (lf 14020088513050138345532)) (node (node (lf 110512261111943) (lf 16644571200) (lf 110512261111943) (lf 110512261111943)) (lf 3288670225) (lf 941365585509941392) (lf 3424553)) (node (lf 47830836371463) (lf 35738221912093) (lf 123710025195735) (lf 3244381)) (node (lf 106113677893777) (lf 1153027620231053472) (lf 1958123) (lf 92369177608216))) (node (node (node (lf 872488965) (lf 98967321215016) (lf 872488965) (lf 872488965)) (lf 1433763) (lf 7315628109) (lf 141304224555201)) (node (node (lf 95118293049477) (lf 2031811) (lf 95118293049477) (lf 95118293049477)) (lf 12282405043) (lf 1761367) (lf 3522869)) (node (lf 13745439023113) (lf 106115557073053) (lf 1013431976714698912) (lf 3457381)) (node (lf 1466531) (lf 11953940561512599404548) (lf 1135037413930401964) (lf 10469269532))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 5302181903) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 16644751446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 14967087323) (lf 3473729)) (node (lf 32437673631771) (lf 4362592303) (lf 130307497435301) (lf 3219847)) (node (lf 125905424130181) (lf 113812943986823) (lf 1007699) (lf 138548935098396))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 6510223439) (lf 3490073)) (node (node (lf 29139004465157) (lf 16913318012) (lf 29139004465157) (lf 29139004465157)) (lf 94905178124558541550665754) (lf 12839366271999406604316) (lf 3539273)) (node (lf 10478164980977407000588) (lf 175926223028284) (lf 136904835915945) (lf 85771570872336)) (node (lf 127004935774343) (lf 1477224663142154248) (lf 2040040) (lf 2031646)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957412) (lf 1925325) (lf 1153060609606910172)) (node (node (lf 92919001325701) (lf 14362001475) (lf 92919001325701) (lf 92919001325701)) (lf 106114751783057) (lf 5839151123) (lf 3162411)) (node (lf 84023517546408279781031942) (lf 68723570810925) (lf 1843297) (lf 3375457)) (node (lf 123705863905425) (lf 581699) (lf 8389501029) (lf 10201096216))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (lf 1053944579064430754) (lf 14027432077) (lf 141303889002688)) (node (node (lf 25840603766799) (lf 123158724870216) (lf 25840603766799) (lf 25840603766799)) (lf 12282388627) (lf 188022327394326) (lf 3473719)) (node (lf 1261021641035644936) (lf 139100905971885) (lf 1859683) (lf 3375473)) (node (lf 55528357437477) (lf 13490495621) (lf 131407143362735) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 123157382692916) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 14966989007) (lf 3326223)) (node (node (lf 1812111379) (lf 15033262176) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 14967070931) (lf 3178821)) (node (lf 10404369013426366930962) (lf 4228309039) (lf 1062975421309026468) (lf 3441021)) (node (lf 8412490009117514285188) (lf 127008023109831) (lf 679987) (lf 12080021534))) (node (node (node (lf 22541666164741) (lf 15772074038) (lf 22541666164741) (lf 22541666164741)) (lf 8781505959783715618958) (lf 6510223433) (lf 3391773)) (node (node (lf 17044108140563) (lf 16913358972) (lf 17044108140563) (lf 17044108140563)) (lf 12819325083) (lf 14832853149) (lf 3293515)) (node (lf 846764701413228684) (lf 106115691421857) (lf 128108474212521) (lf 100065222246416)) (node (lf 6715398561535624495238) (lf 110514274869385) (lf 8389615707) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 876579) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 1794243) (lf 1153060608667254972)) (node (node (lf 110511187435657) (lf 15301640259) (lf 110511187435657) (lf 110511187435657)) (lf 864788446912544936) (lf 14698602707) (lf 3309867)) (node (lf 118207768879239) (lf 106115557187741) (lf 23623114832) (lf 3490145)) (node (lf 1008911880453062800) (lf 1630403) (lf 8389500973) (lf 123155503644696))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 15906611405) (lf 3227907)) (node (node (lf 113811198713999) (lf 15772221512) (lf 113811198713999) (lf 113811198713999)) (lf 1387141674136125460) (lf 118211594469526) (lf 3277117)) (node (lf 87971199107208) (lf 9298023808194401632412) (lf 1876069) (lf 3482023)) (node (lf 29140078338053) (lf 15369543813) (lf 7449747505) (lf 109961632350236))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 13893165199) (lf 3178773)) (node (node (lf 14161207443) (lf 15436906596) (lf 14161207443) (lf 14161207443)) (lf 104465887019158) (lf 1810525) (lf 3211591)) (node (lf 1286173) (lf 106115691405495) (lf 1071984270166999206) (lf 3359103)) (node (lf 30239321546759) (lf 7896134315035445444742) (lf 2056371) (lf 1597470))) (node (node (node (lf 40133852274697) (lf 13087801408) (lf 40133852274697) (lf 40133852274697)) (lf 35737416622097) (lf 123709085573321) (lf 3522847)) (node (lf 30238650343447) (lf 35738222026805) (lf 15101304989) (lf 3408215)) (node (lf 990895282853224588) (lf 106115557105825) (lf 1117020816129196200) (lf 123154966773776)) (node (lf 26940786663461) (lf 936859236700815496) (lf 16980599003) (lf 12885426211)))) (node (node (node (node (lf 1335443) (lf 2031651) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 5436448837) (lf 25636585534)) (node (node (lf 9887797121270329483268) (lf 876611) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3959857203) (lf 1802450) (lf 3391797)) (node (lf 819738705199775878) (lf 139100906021021) (lf 141302345474257) (lf 3309923)) (node (lf 417827) (lf 55530505183301) (lf 110016824868412175078228012) (lf 15771828248))) (node (node (node (lf 13221601413) (lf 16644374568) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 5436465223) (lf 3326211)) (node (node (lf 6493974569610265067656) (lf 125358687682646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12617949362) (lf 6241869907) (lf 3350935)) (node (lf 87971199107208) (lf 35738356211759) (lf 1603336999258325028) (lf 3391859)) (node (lf 99517413531813) (lf 47833655336967) (lf 1657385143260282928) (lf 15436316700))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 8781650092566125265038) (lf 3375385)) (node (node (lf 29139004465171) (lf 138553766936676) (lf 29139004465171) (lf 29139004465171)) (lf 1531963) (lf 68725987057741) (lf 3408201)) (node (lf 51129237020685) (lf 1581121) (lf 136904835916005) (lf 3473791)) (node (lf 96218610196615) (lf 40136939708425) (lf 137454121795762) (lf 15301640222))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605713) (lf 114912724066449) (lf 3227943)) (node (lf 47832447000599) (lf 68723570860085) (lf 14832738461) (lf 3539287)) (node (lf 1288063580368977934) (lf 869299194305052832) (lf 909419) (lf 138548129792016)) (node (lf 1333088032240467976) (lf 1044949476249731208) (lf 68726792364093) (lf 1335363))))) (node (node (node (node (node (lf 286727) (lf 14362632278) (lf 286727) (lf 286727)) (lf 128104984289445) (lf 1695949) (lf 1711436585126035516)) (node (node (lf 84122371432581) (lf 138551351017536) (lf 84122371432581) (lf 84122371432581)) (lf 4362477585) (lf 1008921229322190992) (lf 3457321)) (node (lf 47832447049751) (lf 68723839311917) (lf 123710025162959) (lf 3277149)) (node (lf 123705863938193) (lf 1153027620096835744) (lf 1925347) (lf 98966247473176))) (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 14027432133) (lf 141303956119745)) (node (node (lf 918828891648401540) (lf 16912449603) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 188022327492678) (lf 3359031)) (node (lf 1261021641035644936) (lf 139101174472877) (lf 1153045214564941984) (lf 3539301)) (node (lf 1859747) (lf 13758963909) (lf 1957999) (lf 10940022812))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 7449731087) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 138552827412566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307581975) (lf 14832853203) (lf 3506497)) (node (lf 50029859676187) (lf 4362592287) (lf 1062977070778040516) (lf 3375485)) (node (lf 125906229502117) (lf 127008023060679) (lf 1007667) (lf 286750))) (node (node (node (lf 22541666164743) (lf 125356540198966) (lf 22541666164743) (lf 22541666164743)) (lf 16040452263) (lf 53331750395977) (lf 3522841)) (node (node (lf 10182728842672787832836) (lf 2031723) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819341499) (lf 12839492372788972978204) (lf 3162443)) (node (lf 10478164998020038606868) (lf 1441187619047702576) (lf 128108608430249) (lf 9663922192)) (node (lf 127005875364007) (lf 1477224663142137864) (lf 17181909224) (lf 16912449566)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 1695939) (lf 1153060609606910140)) (node (node (lf 110511187370117) (lf 14362894422) (lf 110511187370117) (lf 110511187370117)) (lf 106114751766697) (lf 1761491) (lf 3195179)) (node (lf 100615582834835) (lf 68723570810909) (lf 193520556802128) (lf 3408225)) (node (lf 123708011454617) (lf 680003) (lf 7315693645) (lf 13087473688))) (node (node (node (lf 2483200005) (lf 109962437656616) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 14832738501) (lf 3162371)) (node (node (lf 43432789811215) (lf 125357748158536) (lf 43432789811215) (lf 43432789811215)) (lf 1482805) (lf 1540278906820018198) (lf 3506487)) (node (lf 153933305790472) (lf 139100905971869) (lf 13060772240729089523746) (lf 3408241)) (node (lf 29139809902597) (lf 125907571875973) (lf 131407344681134) (lf 105563585773596))) (node (node (node (lf 4765048839) (lf 125356405981236) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 16040730831) (lf 3375377)) (node (node (lf 1812127763) (lf 15772418144) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 16846151899) (lf 3227973)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 1062977070777794724) (lf 3473789)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 1666398938913718322) (lf 12214255646))) (node (node (node (lf 40133852209157) (lf 16644489270) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 53331750363153) (lf 3490077)) (node (node (lf 30238247673875) (lf 16913465468) (lf 30238247673875) (lf 30238247673875)) (lf 12550824091) (lf 139103053766813) (lf 3342667)) (node (lf 990879889489084556) (lf 141300197744829) (lf 136904835670185) (lf 105562780467216)) (node (lf 8486285992611741450374) (lf 128106595147913) (lf 8389615675) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 1925155) (lf 1204359) (lf 1204359)) (lf 385069) (lf 1925339) (lf 8255299647)) (node (node (lf 110512261177481) (lf 15302418532) (lf 110512261177481) (lf 110512261177481)) (lf 797232803100295312) (lf 14430134419) (lf 3326251)) (node (lf 118209782161559) (lf 139101174472891) (lf 193520556802128) (lf 3514795)) (node (lf 1335331) (lf 1728707) (lf 7315497005) (lf 125354526933016))) (node (node (node (lf 11074084997) (lf 15436415016) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 14832738445) (lf 3252619)) (node (node (lf 113261375774854) (lf 16644636744) (lf 113261375774854) (lf 113261375774854)) (lf 1387137825643986964) (lf 122060220711062) (lf 3211583)) (node (lf 87971199107208) (lf 1564735) (lf 59930162274341) (lf 3506545)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 7315529777) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 16644472884) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 16040845519) (lf 3277077)) (node (node (lf 945853788618670227) (lf 15301697636) (lf 945853788618670227) (lf 945853788618670227)) (lf 100617260679318) (lf 68725987057755) (lf 3293511)) (node (lf 51129237069845) (lf 106115691372719) (lf 1044962122311188646) (lf 3383707)) (node (lf 10846892702916925472774) (lf 8486430125394151096454) (lf 1859795) (lf 13422362654))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 4362477615) (lf 114912858284177) (lf 3178789)) (node (lf 47830836387863) (lf 35738222026781) (lf 139103322218701) (lf 3424599)) (node (lf 34636696870935) (lf 141300197728433) (lf 1117020815994978472) (lf 125353990062096)) (node (lf 26940786663433) (lf 8560226109437932765320) (lf 16980598971) (lf 12886237248)))) (node (node (node (node (lf 1597587) (lf 2031779) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 6241787981) (lf 25636487230)) (node (node (lf 86321394720901) (lf 1925187) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 1720516) (lf 3424565)) (node (lf 963853893275631750) (lf 106115557138605) (lf 141302345474209) (lf 3375461)) (node (lf 811043) (lf 42336097181701) (lf 139104127590605) (lf 16644243480))) (node (node (node (lf 13221798021) (lf 138549740404776) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 7449747535) (lf 3350935)) (node (node (lf 7674566190327676371080) (lf 15436791894) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148162724) (lf 6241869851) (lf 3375425)) (node (lf 10738671752) (lf 35738356211743) (lf 1603340847750348836) (lf 3252619)) (node (lf 95119098552453) (lf 12027628456416746422278) (lf 202317522141232) (lf 10469859356))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1712209) (lf 3408153)) (node (node (lf 15944596496389) (lf 1884267) (lf 15944596496389) (lf 15944596496389)) (lf 4228358203) (lf 53332555702301) (lf 3424585)) (node (lf 51131384569877) (lf 35738356260913) (lf 128108608659657) (lf 3506559)) (node (lf 127005338443943) (lf 44535120437257) (lf 17181909224) (lf 1884190))) (node (node (node (lf 110510650499207) (lf 15436611648) (lf 110510650499207) (lf 110510650499207)) (lf 4362477613) (lf 123709085556881) (lf 3309863)) (node (lf 47830836371475) (lf 35738221977645) (lf 16980353181) (lf 3359067)) (node (lf 88521223381137) (lf 1153027620231151792) (lf 876643) (lf 85772107743256)) (node (lf 1333091880732508168) (lf 647245) (lf 1711436586065690716) (lf 1597603))))) (node (node (node (node (node (lf 548871) (lf 15033172003) (lf 548871) (lf 548871)) (lf 128104447385737) (lf 1679555) (lf 141304224653533)) (node (node (lf 92918464454789) (lf 13422362691) (lf 92918464454789) (lf 92918464454789)) (lf 91880723694654925561987088) (lf 1728595) (lf 3506473)) (node (lf 47832446984199) (lf 68723839311901) (lf 123160269373646) (lf 3293533)) (node (lf 123708011454621) (lf 1597507) (lf 2056427) (lf 100065759117336))) (node (node (node (lf 2483101701) (lf 105564391079976) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 14832771277) (lf 141304157634784)) (node (node (lf 918828892453707908) (lf 16913031292) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 188022327492630) (lf 3408183)) (node (lf 1261021641035644936) (lf 139101174472861) (lf 1153045214564843680) (lf 3309933)) (node (lf 1351717) (lf 125907840344261) (lf 909391) (lf 92369446043676))) (node (node (node (lf 1543626759) (lf 109963242962996) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 12322920481182758518798) (lf 3383707)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 1396149973036711974) (lf 16846135515) (lf 3522881)) (node (lf 50029725442067) (lf 4228341815) (lf 1062977070778040484) (lf 3391869)) (node (lf 125906229436549) (lf 118210990497927) (lf 811091) (lf 1335326))) (node (node (node (lf 40133852209159) (lf 15436529718) (lf 40133852209159) (lf 40133852209159)) (lf 12819226767) (lf 5436448841) (lf 3195163)) (node (node (lf 10182836931262867980292) (lf 2031851) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12685107355) (lf 15101305051) (lf 3244363)) (node (lf 10478164998020038557708) (lf 175926223028272) (lf 136904835899593) (lf 92368640737296)) (node (lf 127005338427527) (lf 114912455614661) (lf 2056315) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 1884195) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 1794255) (lf 1153060609606779068)) (node (node (lf 110512261111941) (lf 15033172035) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766673) (lf 1794259) (lf 3244331)) (node (lf 118207768879251) (lf 95509714830349899919622172) (lf 23623114844) (lf 3440993)) (node (lf 123708011454609) (lf 811075) (lf 7315693613) (lf 109961363914776))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 15906480325) (lf 3187075)) (node (node (lf 9961593105863934074886) (lf 15436677192) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 33538661720085) (lf 122060220809414) (lf 3522871)) (node (lf 153933305774088) (lf 139100905906333) (lf 15504023779) (lf 3441009)) (node (lf 55528894308389) (lf 15369609413) (lf 7449976913) (lf 10469531676))) (node (node (node (lf 10134560903) (lf 15436513332) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 14966972615) (lf 3457297)) (node (node (lf 10403111059) (lf 16644833376) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 14698569883) (lf 3293509)) (node (lf 119859250954395) (lf 4228243487) (lf 128108608413863) (lf 3506557)) (node (lf 1368103) (lf 127007486173319) (lf 2056419) (lf 12885426206))) (node (node (node (lf 40134925950981) (lf 138550679928886) (lf 40134925950981) (lf 40134925950981)) (lf 35737416622121) (lf 5436416017) (lf 3522845)) (node (lf 47830433718291) (lf 16845856923) (lf 15101305037) (lf 3359055)) (node (lf 990895282853224602) (lf 141300197744817) (lf 1117020816129425608) (lf 109960827043856)) (node (lf 8486322024707295297670) (lf 128106595131529) (lf 1007707) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 385059) (lf 1053962173398220994) (lf 25636585582)) (node (node (lf 110512261243017) (lf 1884227) (lf 110512261243017) (lf 110512261243017)) (lf 1466419) (lf 14832787653) (lf 3178801)) (node (lf 118209782145171) (lf 103916399665309) (lf 141302345490653) (lf 3539297)) (node (lf 303139) (lf 1859779) (lf 68726792429645) (lf 15436283928))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 15906480269) (lf 3260675)) (node (node (lf 44533509398543) (lf 138551887888456) (lf 44533509398543) (lf 44533509398543)) (lf 1387141674136010772) (lf 999917328870719638) (lf 3277119)) (node (lf 10738671766) (lf 35738356244511) (lf 1603340847750594628) (lf 3539313)) (node (lf 55528894275589) (lf 1630279) (lf 202317522370640) (lf 123155772080156))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14966972559) (lf 3211543)) (node (node (lf 15944596496403) (lf 15772450916) (lf 15944596496403) (lf 15944596496403)) (lf 104465886920854) (lf 53332555816989) (lf 3342663)) (node (lf 51131384569883) (lf 105565935583406) (lf 1071984270166769830) (lf 3408255)) (node (lf 10846928735012479320070) (lf 8486466157489704943750) (lf 1859763) (lf 14362001438))) (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 123709085573265) (lf 3309861)) (node (lf 30238247673863) (lf 68723839311931) (lf 139103322218653) (lf 3473751)) (node (lf 1288063580369010710) (lf 141300197728417) (lf 1925227) (lf 15436218384)) (node (lf 26940786647049) (lf 1044945627757707400) (lf 1135045110511911098) (lf 548899)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 6241755205) (lf 141304224751841)) (node (node (lf 95118293082253) (lf 1597547) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 14765670596) (lf 3473717)) (node (lf 963870385950048390) (lf 106115557138589) (lf 141302345375905) (lf 3391845)) (node (lf 1351843) (lf 55530236715013) (lf 139104127590573) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 5436465167) (lf 3416479)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 8255135771) (lf 3408193)) (node (lf 1269787) (lf 4362592311) (lf 130307766132933) (lf 3449251)) (node (lf 99517145063557) (lf 118211393167559) (lf 202317387923504) (lf 15771861020))) (node (node (node (lf 13356032135) (lf 109963377180726) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 53331750412361) (lf 3424537)) (node (node (lf 29139004497941) (lf 1925350) (lf 29139004497941) (lf 29139004497941)) (lf 4228341787) (lf 68725987057693) (lf 3457353)) (node (lf 51131384569869) (lf 1441187619047702576) (lf 128108608659625) (lf 3539327)) (node (lf 100616656707719) (lf 1477224663142154308) (lf 17181909224) (lf 876574))) (node (node (node (lf 92919001325703) (lf 12885778496) (lf 92919001325703) (lf 92919001325703)) (lf 35737416572945) (lf 123709085524113) (lf 3375401)) (node (lf 47832446984211) (lf 35738221977629) (lf 139103053652125) (lf 3391835)) (node (lf 106113677893785) (lf 1153027620231151776) (lf 1007723) (lf 10200793112)) (node (lf 1333091880732491784) (lf 630851) (lf 1711436586065690684) (lf 13422362659))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23be32f873f0e1d 0xa8c16948f18a1e 0x23d62f4861a91e7 0x90c0b548f7869a) (w 0x170c30d48f98482 0x1c7e3a4871e91f7 0x1bc425548fd8e5a 0x240632d88ff8c8e)) (q (w 0x10c40524903825a 0x241e3aa86f0920b 0x242e25589098db2 0x196c486c7550d49) (w 0x243e14c81290592 0x1c34488c7490e8d 0x143c48ac5fd1227 0x165e2cb84db122f))) (q (q (w 0x2466032806b0015 0x86c1a581d1058d 0x18d433a868f0372 0x2c31686330c5e) (w 0x246e2eb85528ceb 0x105c05380b1017d 0x247e247849a923b 0x5b40b982e702a1)) (q (w 0x129c483865a82db 0x248e039812d1243 0x249630d85c50591 0x190432187590d5a) (w 0x20ea320c6f50df2 0x1e403f877904fe 0x24a62e584a6924f 0x182c495c5d10935)))) (q (q (q (w 0x24be14c82c8925b 0x1d543a94931820a 0x186c49ac7451267 0x127249bc5e90c02) (w 0x244439649398756 0x24f62db85fd1277 0x12aa49fc0df0565 0x187c43c494181ea)) (q (w 0x189444249438c42 0x19aa4a1c94311a2 0x1afa335c70d0e92 0x1d5438549458e92) (w 0x144c4a4c753128f 0x191c39c85cc9297 0x25362b085e28e73 0x253e43e88751106))) (q (q (w 0x1a6234ec73f0d39 0x251c3784951921a 0x1a624a9c4a5128f 0x1c5438949558c8e) (w 0x144c4abc6c50e27 0x256e4a2869a92b3 0x25763ae87130a21 0x53625f82e10299)) (q (w 0x185a170c3c50965 0x257e25284bf8b86 0x186a4b0c3a50931 0x1d5435e4963867e) (w 0x199e3a1866692cb 0x1f3c4b3c17f0f41 0x42632b810892d3 0x8aa32bc90d0d79))))) (q (q (q (q (w 0x19ac28a496b851a 0x1624308416382c6 0x171430b466b89a6 0x25be3aa872a92db) (w 0xd9a4b8c56d0bc5 0x190c33649738cae 0x19b638585128c87 0x100c34987090dd5)) (q (w 0xa9c15d49758436 0x110c222895e92ef 0x11161e3801e8887 0x1a524afc2f10c1d) (w 0x126a34ac21b0c7a 0x23ec2524979891a 0x25f62e4853a92f7 0x8aa4bfc32d0c1d))) (q (q (w 0x13f424d49818bea 0x261615182ba9307 0x144c4c3c95706cd 0xfdc21283f89313) (w 0x26363a4869a9317 0x228e40e88a3003d 0x263e1d284fb0941 0xb5a4c8c32d0575)) (q (w 0x25943a9499383b2 0xda24cac36712cb 0xe4c222499792b6 0x6040bf8878888b) (w 0x266e0c087d89333 0x26760cf81a1041d 0x186a4cfc5890c25 0x176416a49a18bde)))) (q (q (q (w 0x1a4e349821a9347 0x16f44b7c96f0ea5 0x84a4d3c61d134b 0x129a4d4c28d0376) (w 0x1bc43a989ab91f6 0xa2410846478c8e 0xa9408f822b00b6 0x1bc64d4899d01a2)) (q (w 0x7a4d4c17f0279 0x43c3e9c7c70fa6 0x59a4d6c7d70226 0xb543f849af89be) (w 0x26424d8c1a10346 0x195c1b149918546 0x1a7634e874a9367 0x137c18686010566))) (q (q (w 0x1cfc3a549b581be 0x26e634e8600936f 0x6bc1408997056d 0x26f626f86009377) (w 0x12c24dfc0930275 0x13342fb49c1891a 0x17fa113c227044a 0xcfc16349c3926a)) (q (w 0xcfc4d982c6938b 0x25164a287469367 0x1d2434049c786c6 0x1cfc36049c98d36) (w 0xea42a449cb8d06 0x1bd639f86f4939b 0xd141b349cf8eb2 0x274e39f86dc93a3)))))) (q (q (q (q (q (w 0x144c1f189d58e1e 0x1d6439f86a893af 0x276603a87608d53 0x2c347873d0c65) (w 0x152412285a293b7 0x91410949dd8a8a 0x8aa4efc5a3047e 0x1cfc34149e18656)) (q (w 0x27824f1c72f0d07 0x278615d83198632 0x14324f2c7130a25 0x244c3004915922a) (w 0x27724f4c51513cf 0xa6415849eb8766 0x27be2e0853893db 0x15124f8c2a30579))) (q (q (w 0xcfc1b349f38b3a 0x27de17882ba93eb 0x8aa4fcc299058d 0x14ea197c31b065e) (w 0x252430d49fb835e 0x27fe1a2851313fb 0x35231dc63d0c75 0xaa42ed463d854e)) (q (w 0x25764ae88f69403 0x1ab437cc7150df1 0xcd42f3861a9407 0x281e0d781f8940b) (w 0x27e2504c2a90455 0x17a43004a0b867e 0x283e2358512941b 0xd8a508c9130a29)))) (q (q (q (w 0x143a509c50f12ae 0x271c300495392a6 0x28564ad8362938f 0x11ac28a4a178566) (w 0x279e4f3850e9433 0xda450dc9450bfd 0x280c1654a1d8602 0x287e07a89029407)) (q (w 0x1a1c370c7150dc1 0x11ac0fe83e31443 0x19143324a238502 0x2872512c12f0ccb) (w 0x4b250ec2810b16 0x11c42894a2781d2 0x18d4319800a9453 0x28b62c588ac9457))) (q (q (w 0xf82517c0710259 0x10842fe4a3180ee 0x79450482d29467 0xa8c15c4a098342) (w 0x1a263228688946b 0x8aa357c6450d5d 0x162c4194a3783ba 0x28ee23583e29473)) (q (w 0x19143514a3d80ee 0x276e4ed821a947f 0x1452520c1c51469 0x1a3c10d4a4393aa) (w 0x29162e185fc8d1f 0x100a523c5c10a6d 0xc4411546e78dce 0xca418b822a9493))))) (q (q (q (q (w 0xca63998730862f 0x14542df87318e22 0x11ac5218a3a9497 0x293e4ea83de949b) (w 0x294634d87490cb9 0x281a529c71f0db5 0x191439b4a558502 0xaea322c6c70b7e)) (q (w 0x25cc4e24a578482 0x1b7a52cc33f12e7 0x296e33086df8e66 0x17144b14a5d825e) (w 0x11ac238876e94bf 0x27604e817294c3 0x28ee03b8a5d1475 0x18ce31a86331231))) (q (q (w 0xb3231ac59f0a8d 0x171430d491981e6 0x18bc316800a94bb 0x18be1a689188c5b) (w 0x1a6248cc6bf06d1 0x1ccc3424a63920e 0x12aa532c6610d0b 0x152443d4a6781d2)) (q (w 0x197a534c1a7035e 0x29ae360865f8e7e 0x3d43e64a6d8252 0x29c652882b494df) (w 0x1b40974a73825e 0x126a53bc0e114eb 0x16cc2894a7989a6 0x29f62a785e294f7)))) (q (q (q (w 0x6840f582a313c1 0x2a061d9854894ff 0x4b2541c34d126d 0x2a1e1b48a8594d6) (w 0x271a544c0770259 0x4ba4e3c5e9067e 0x6bc0fd4a8b81c2 0x2a3e2e28600951b)) (q (w 0x1a6c3a38a918566 0x98c05a463f8c7e 0x12ac4a3851284c7 0x1d1e52d812c8d37) (w 0x1282549c0f50fa9 0x1c342894a958766 0x1f5403b87c8952f 0x2a6e03b8a8c9533))) (q (q (w 0x2a7624882ab0bb5 0x2a42512ca250e2d 0x1452548c74f0d42 0x21405e4a9f92ae) (w 0x2ec21584809543 0x1d5433f40bb8186 0x12444c1442b8d4a 0x285650a82b08d4b)) (q (w 0x17f2551c30d13cd 0xbb42ed4aa58b16 0xc2c2ff42ed85de 0x25c09e4aa78b26) (w 0x2aae14283649553 0x2922556c27f06d1 0x137c48a4a49863a 0x185c4b785b8955f))))))) (q (q (q (q (q (q (w 0xaca558c5a904e2 0x195c166495192a2 0xe6425042cd86ce 0x2ad634481f89567) (w 0x1272536ca6d06d1 0xc1c1b44ab7891a 0x2aee3aa871c9573 0x14e255ec3450c35)) (q (w 0x2afe15a85c98b92 0x1b2439f86a30e42 0x4ba351c7510e96 0x2b0603b81fd14ca) (w 0x472561c07703f9 0x2922562c01b002e 0x2b1e1c1837f0516 0x18342e982390571))) (q (q (w 0x11bc1f14239847e 0x50c0a289749593 0x2aee55d87529597 0x17824d2c9a50c2d) (w 0x8841ab4acd8c4a 0x14bc2aa4acf843a 0x3408e4ad18ab6 0x26dc3904ad3801e)) (q (w 0x2b5628284ae936f 0x2b5e08b84950965 0x228a56cc48d0965 0x3a40934adb822e) (w 0x1dc038876e95bb 0xc4c191822a95bf 0x2b862b385e28627 0x2b8e02e805f05a9)))) (q (q (q (w 0x5ca572c4510b59 0x14bc2a94ae78486 0x1cbe39f872e95d3 0x16f2575c26103d9) (w 0x2b8c5754aed8e56 0x45425982d505a6 0x4f401a82bc95d7 0xe141aa831295df)) (q (w 0x11e42944af18706 0x1cfc39044f589ea 0x1cfe4aa87528e43 0x26c23a9c5e91349) (w 0x26965758955822a 0x2b2a4d8c08d0279 0x2ac4ed4aeb8156 0x5ec0a181410152))) (q (q (w 0x162c2ff40a982ee 0x50e1db85588157 0x2bd60e78af38b4a 0x180a57bc3dd0a79) (w 0xb52301c53d136e 0x1c8a57cc4b30a9e 0xdc24e47238e66 0x2bf601b84a095f7)) (q (w 0x1b7257fc55b0bc5 0x11bc1f285bf0e5e 0x174c15d46dd80ea 0x2c060f282d08e5f) (w 0x14ea581c3530455 0x14c2aa4b058732 0x17f449d85be960f 0x2c2e01b85489613))))) (q (q (q (q (w 0xf92586c5d70571 0x11bc1f24b0f8732 0x2c4e2eb82bc9623 0x2c2231dc63b0015) (w 0x1d41f24b158bd2 0x2c660f482d4962f 0xd5a58dc2830ee1 0xd1449b4b1d85ca)) (q (w 0x2c861128332963f 0xb42591c1c70579 0x98416a4b2584ca 0x1872593c2a311e6) (w 0x2c9c58e4b2992ca 0x295c15e4b1d91e6 0x3c006811e94af 0x146628c813a9657))) (q (q (w 0x4f2596c58b1435 0x1b243634b2f8a3a 0x1d7c598c3650d8f 0x2cd619a82d09667) (w 0x16fa59bc25b05ad 0xe40b94b3988de 0x2af44e784a69677 0xa8c58e82ba939f)) (q (w 0x1d861418760963b 0xaf424e83a90395 0x2cfe141877a967b 0xb425a0c2830edd) (w 0x68c15e4b4380b6 0x13c424d4b45833e 0xc9418a822a968f 0xd5459b83829693)))) (q (q (q (w 0x17a45998abc966f 0x1b243394b33868a 0x270e4e188f48ce7 0x1eaa5a5c5e91579) (w 0x1eea5a6c86f060e 0xd9a5a7c8e3060e 0xd144ca4b518d8e 0x173c2a54b539696)) (q (w 0xa9c08f4b558c16 0x90c0e54b578546 0xec48240398072 0x15e02b82628487) (w 0x17da01cc19f0071 0xe4c1eb42638b0e 0xf561c983d487af 0xf4a298c3970a61))) (q (q (w 0xe441da43d38726 0x7ae0d081ea876b 0x7b20f7c1a103dd 0x160c2d641ed8342) (w 0x16862c085a08b5b 0x72a2d1c5810b45 0x67c0e441cb833e 0x7360cf81cc8393)) (q (w 0x166a2fbc58315c9 0x6640eb459b8af2 0x7560cc81d483af 0xef21d1c3890745) (w 0xe241d043bd8716 0x14b62be852c8743 0x8e20dcc1970371 0x16044ef42398656)))))) (q (q (q (q (q (w 0x241626f8aa28b03 0x269236ec2830db9 0x6448e49a58586 0x19d60cb8674923b) (w 0x2a31cc6390015 0x18dc00546318c62 0x18de345821a8017 0x86a345c68d0435)) (q (w 0x1ac4171421b8d22 0x1a36372840285c7 0x100a348c6e90805 0x1bb420146b18dd6) (w 0x111e37784468807 0x1302372c6fd0981 0x1c6429644c18dfe 0x14b638d852c8dd3))) (q (q (w 0x19c22e6c73b0b99 0x1d5422346718eaa 0x1b963aa86e4888f 0x1302171c74905c5) (w 0x1d242e644c18e92 0x193e399864e8b9b 0x19ba331c7150cc5 0x1b24328466f8d92)) (q (w 0x18de3a086368ca3 0x18c2346c7410d19 0x1d0c34546318e86 0x19ee39e867a8d17) (w 0x1ba2364c73d0d99 0x1ca400546cd8e7a 0x86e394821a8017 0x1922348c7290d21)))) (q (q (q (w 0x1c2436746498e12 0x1b5638486d48d9f 0x18e2374c7090e0d 0x1c2435846398e12) (w 0x192e35d864a8d63 0x7a206c40d003d 0xe4400f4395872a 0x1aee3fc801e8723)) (q (w 0x7a375c89f003d 0xe4c00f4387870e 0xe5e1cb801e8727 0x7a203c407003d) (w 0x20ac00f44138826 0x1bbe44a801e8ddb 0x7a37ec889003d 0x229c00f46ff90e6))) (q (q (w 0x1c26446801e8e0f 0x7a38ac85d003d 0x1e3400f47199132 0x1ca6448801e8e37) (w 0x7a399c845003d 0x7420b401f8f62 0x1cee3fe8416803b 0x105a009c013082d)) (q (w 0x206439d40198032 0x14c60d28530882f 0x1baa35dc1950d75 0x1fec1c346eb902e) (w 0xe5e0d28396870f 0x1b32296c19d0a59 0x1fa437646cd833a 0x1bbe40686ee8ddb))))) (q (q (q (q (w 0x1bfa37ec8010df9 0x208438346ff8fea 0x1c2640287088e0f 0x1c6238ac7f10e29) (w 0x1e0438d47199022 0x1ca640487288e37 0x7a399c7ed0e65 0x282416b401f8f4a)) (q (w 0x1cf6006891c8e77 0x2afa378c2a30de1 0x43437f4741835e 0x16242a547438222) (w 0x24c432b835e8e93 0x6bc29e4657867a 0x6bc4be82b08eab 0x12441d583948f1b))) (q (q (w 0x1ec6278849b0942 0x1fa617f83010f85 0x1fc614e829b13b5 0x1fe615b82b3035a) (w 0xaf452b80350395 0x263438f878c8ffb 0x6400e88a28f1b 0x14e240cc8e70026)) (q (w 0xda42e086bf0e3e 0x20ae0d7858b143a 0x2116088810d0721 0x2176088810d1145) (w 0x1c84439c5c90561 0x17fc3a8874b147e 0xb22444c1af0b16 0x1552446c33d020a)))) (q (q (q (w 0x1abc164489183c2 0xd3447b88958ebe 0x227e08282991133 0x229e2d082490c1d) (w 0x128448ec42f0ba2 0x276e278892d0936 0x5dc05581570bf9 0x1d7c3ab86731222)) (q (w 0x162c2f4834d11ee 0x70415382bc93bf 0xa142c58b389413 0x122c1dd8a2a943b) (w 0xaf2551c4a70956 0x2b961518abf837e 0x2ce618083070f51 0xe42453c8a70c15))) (q (q (w 0x128424d8b598922 0x1f5419e885e96b7 0x5dc575817a96bb 0x195a575c17b015a) (w 0x434376465785fe 0x4343994b5f8222 0x278c2df4b618222 0xa0c038847103fe)) (q (w 0x1a7c391853893c7 0x6bc44482b10b82 0xa3c5814b638b16 0x2c0e1c2837f0516) (w 0xa2c5b2c3550705 0x20aa5b3cb031692 0x2d8a415c2810602 0xb22444c8890b8a)))))))) (q (q (q (q (q (q (q (w 0x3a42594b63852e 0xb0401c817296d3 0x14e42e085fc96d7 0xf925b6c71f1222) (w 0x290c1f24b6f88d6 0x2dc612285a09487 0x184c307823f1301 0x1cbe397860e847f)) (q (w 0x8aa4c0c2a50575 0x28aa147c28f0516 0x6ac3494b7381da 0xd2c162834703f2) (w 0x118c234840296eb 0x26845bcc51316ef 0x3b431d863916ea 0x4bc094806b00ca))) (q (q (w 0x2dee2f7861696eb 0x16845bec5d30c21 0xe404f80a1057e 0x16cc30e4b7f82e6) (w 0x16cc5bd8b769703 0x18642f886949707 0x2e164d085b316ee 0x16fa5c3c0dd025d)) (q (w 0x7f2335c5150cd6 0xda25c4c12d058a 0x15ec2dc4b8b8502 0x65c0fc4b8d8af2) (w 0x199439b4b8f8332 0x239c14787789723 0x19945c44b93903a 0x1c5c2894b898d12)))) (q (q (q (w 0x42c0058658972b 0x1c9c2cd410b8092 0x3dc31d459b8d62 0x1ac032863a8cb3) (w 0x2e5e4a4850e8e4f 0x18ec14f80ed0591 0x6ac0e981d10d2a 0x2e660ff81fd0362)) (q (w 0x3b4150c2a10591 0x2e6c3938b989737 0x2e6621985a08e4f 0x90a5cec5f50c1d) (w 0x5cc24f8b7f0496 0xafa121c4fd0c22 0x2dfe27e81730072 0x90e5bf85d30485))) (q (q (w 0x3dc32ac00b0ca9 0x7fc5cd802d01ce 0x1abc5c4812f025a 0x143a5bfc6890cca) (w 0x2e865bb8b9f89ae 0x1ac5ba80d70c76 0x3740854ba380ca 0x4bc09681fd01ae)) (q (w 0x1f3a085c6890cca 0x2e9e19f8ba5869a 0x4a25d4c03d0769 0x1a3a5d5c0ed01ae) (w 0x1872319cb890c66 0xf0c1f94b89869a 0x1abc344872687e7 0x4b407b8a2a975b))))) (q (q (q (q (w 0x2eac5ba8ba301ba 0x1b9c39386ad0cc6 0x2eb43af846908c6 0x2492393cb9f16ee) (w 0xf145bac4b301d2 0x1c9c33f890d11c2 0x22d440d8bad0ebe 0x23945cf8b7708d6)) (q (w 0xd343f147279142 0x1c9e24687271747 0x23841e28ba316e9 0x1c5c38586af1266) (w 0x11ac45a8727091a 0x18ce1a386328e4f 0x18cc4d08bad0805 0x1c2c33289331756))) (q (q (w 0x16a42d385130e2e 0x16fc2de858f0b1a 0x236445088e51036 0x2dd64f287348c67) (w 0x18ce46c87270c66 0x18cc24689830f81 0x1c9e27c89608c67 0x143a4b0c3450fc5)) (q (w 0x21b25d6c48d14f2 0x18ce4618633130a 0x1bfa5d7c0d70c71 0x2ec60098019003a) (w 0xf940ff85350b7d 0x2eb25d9c07708d6 0x220c1b486c50e26 0x18cc17883211186)))) (q (q (q (w 0x2eb60e982ca8c67 0x202a1a4c3490c35 0x2ed60cb819d0a72 0x1a525b9c0f716e5) (w 0x2e0e5c18b85068e 0xb225c2c1830ec9 0xc844c24bb781e6 0x4b406e86589773)) (q (w 0xb1c0fa812f1756 0x1abc332829f068e 0x2e0c5bb875f0d2a 0x2e7c289827904e2) (w 0x196645088e51036 0x3cc31781f50259 0x1c5c35786650fc6 0xc840c1824283eb))) (q (q (w 0x7d60fa86588487 0x18be3af867302ed 0x1c2c35789331249 0x7d443646598e2e) (w 0x123412187c11772 0x220c14187791186 0x7d60f886330502 0x224c452858b0a6d)) (q (w 0x2aa121c389071e 0x189c1c246338bd2 0x2e0e19a8380924b 0x127c218803b0769) (w 0x17b43004bab82e6 0x1d3c389850e9777 0x2efe2f485fc977b 0x162c287870d1222)))))) (q (q (q (q (q (w 0x7d44768bc191b2 0x2f0e269897883eb 0x2efa0fac8c303ea 0x46456d4bbf8b16) (w 0x944129861895b7 0x2f1e017853c978b 0x1b425e4c3c5095d 0xe2401783a10c76)) (q (w 0x15f62be85389797 0xb1a5e6c0f30fc9 0x19540734bcf84a2 0x195620d83a081cf) (w 0x185a5e3c1b1178d 0x186a2bfc57f0af6 0x127a5e8c3390be2 0x2f561cc8bd3891a))) (q (q (w 0x185a5ebc07707c5 0x15f25ecc513087a 0x291c2ff457d8af2 0x2f6e22f83e2948f) (w 0xe425eec0c901cd 0x1dc0974bdf807a 0x7400c86ee97c3 0x1ac0ff4be38026)) (q (w 0x12341704be58362 0x4bc0248bdc97cf 0x2fa65c781fd025a 0x2fae0978a6503fd) (w 0x186a5f6c1831755 0x67c5ef4bef866a 0x2fa65f28be897bf 0x18625d8c8811761)))) (q (q (q (w 0x10b42804bf18be2 0x741c94bf3893a 0x2fde1a287da97eb 0x2fe628788ef0259) (w 0x2fee13782770d25 0x275628989d507c9 0x2ff635e89330c35 0x2ffe1b389cb03f9)) (q (w 0x24e41538a571679 0xf1c08c84b2967b 0x300e36383629803 0xbd4602cbfd06c5) (w 0x2f465e88974980f 0xd9a535ca6b025d 0x17d43084b299652 0x24cc52f82c89813))) (q (q (w 0xf2c2ac4a5f921a 0x30362e884989817 0x2062607c31f1309 0x23dc3f14c1189f2) (w 0x12345e44c139266 0x30562d286169793 0x261260bc6a911ed 0x10b41da4c1985d2)) (q (w 0x3c60dc49b093a 0x2e5e5cb88f4983b 0x88c114835705a1 0x17408d4c1f8342) (w 0xf82610c4b1095e 0x4c1da4c238732 0x126c24e842d184b 0x286e50d8362984f))))) (q (q (q (q (w 0x2da21afc9cb06bd 0x28c40968b69876e 0x30ae3af861c9853 0x4b2616c9570a1d) (w 0x3a40fe8a6594ca 0xa8c16888f3039e 0x197c51382d4985f 0xd9c5ff86c1039e)) (q (w 0xa8c61783351863 0x1272617c85f0502 0x2be408c89f117be 0x12342f18c1d0ae2) (w 0x1dc42f8c338546 0x30bc43a4c3583e2 0x2adc1cc89d4985f 0x30bc61cc46b186f))) (q (q (w 0x2a62617c1f5186a 0x32c0734a9983e2 0x5dc094850f02aa 0x1b14338865f0e26) (w 0x3cc1b386bd0d82 0x1ac1568a99067a 0xa0444387ff00ca 0x2a12065c07710ea)) (q (w 0x2d743ea836701e6 0x32c43a82810586 0x274c1948bb28fff 0x2a6636086c30d06) (w 0x1ffa5aec4d30a1d 0x32e61780cb1872 0xae2240c4490901 0x144a3ffc1a3033e)))) (q (q (q (w 0x30be0978bb391de 0x2dfe2df8b7f0e6d 0x30da61ac5e91229 0x1f5261bc46b00ee) (w 0x17f43a2893311ee 0x217c2f48a2d1786 0x7c43108c33116e 0x19944e98c289867)) (q (w 0x2f0c28787170e1e 0x30a603b8ab70732 0x32c2f0848d1866 0xf1c5fa40cb83ea) (w 0x141c2574bf5877e 0x1af448682c89867 0x30ee1b185c51873 0x17f261ec48d1271))) (q (q (w 0x25141b44c3f8bd6 0x310e03e83f89883 0x7aa52fc33f14bd 0x9962aa855104ca) (w 0x12161fc898b0909 0xd9a298c5850a61 0xcfc622ca5f0d7a 0xe4c2068c32988f)) (q (w 0x300460f8b3d0826 0x307e61e848d0546 0x219a619c3451651 0x15840f8850b183e) (w 0x307e06581f50bc6 0x3a44a78281188d 0x12724a7c48d0966 0xf644a783e987d2))))))) (q (q (q (q (q (q (w 0x7d460f848d0bc6 0x12341f4494f8196 0x307e24684af07d3 0x1032624c4c704c5) (w 0x133428382630452 0x176c1f48ad7095e 0x30f424682a31802 0xfa6298850b10ce)) (q (w 0x98a206c4950729 0x89c2668a491302 0x18841f442278b0e 0x253c2f185610bc2) (w 0x2d8a1f4c0cb03ea 0x89c3af85db0d5e 0x204407988f7069a 0x89e29887dd11c6))) (q (q (w 0x307a266c5e90c2d 0x1784310848d044e 0x253c1f485e30ac2 0xaea065c1f50196) (w 0x42c5f44227862e 0xd145ca86650d12 0xa0454c8367067e 0xab4454807708d6)) (q (w 0x21dc45d888b1006 0x18a42f0410b8196 0xfa62b088bc862f 0x178c06581f50216) (w 0x176415f410b83ea 0x3cc3eb45318072 0x137c60787b48b0f 0x28641f488a8929f)))) (q (q (q (w 0x178c2fe874f0e26 0x253c45d858b0bd2 0xfa60fa80cb0216 0x23144a7c6210bc1) (w 0x7d408583e91303 0x17645f643e98196 0xc7c14182bb0ee2 0x134c26f87b516fe)) (q (w 0x22a403b846b186a 0x42c4458803055a 0xfa443088bb0b16 0x22f40fa894d0196) (w 0x11342d643e98196 0x42c1f489809533 0x752065c1f50196 0xed2085c68f0cf6))) (q (q (w 0xbc452341f5885e 0xe241ef888687d3 0xcc06049818716 0x29f42a94b638186) (w 0x33c0a84a7d8aa2 0x2fa61d481ca96ff 0x144a5f6c4df122d 0x150c24f4c1f88da)) (q (w 0x30c01980a68a87 0x11cc29340338182 0x30d630f85e08a4f 0x12824efc10513bd) (w 0x13c42504c4b8a3a 0x313e29f88a6989b 0x1272628c4d3126d 0x2bbc01b8c538bb2))))) (q (q (q (q (w 0x315e19485bc98ab 0xf5262cc115026d 0x1445834c5b80a6 0x317601b86ec960f) (w 0x317e16a80510271 0x129a630c5c3094d 0x318e2878947928e 0x974240c481017d)) (q (w 0x64c1ab8409014e 0xaa416b8507159e 0x2b8c1e6805f00b2 0x123425984b11802) (w 0xd5e2f4890480b3 0xf3626f830d126d 0x2d7a482c0850279 0x268c2594937810a))) (q (q (w 0x2041ca4b5f822a 0x319e22783d498cb 0x1254634c4b30962 0x121c2698c6298d7) (w 0xf42a081ca98db 0x31c6027813c98df 0xddc1604c73826e 0x31d601b803d027a)) (q (w 0x18125f4c3ab17d1 0x295c0e54c779422 0x167c3084c79857a 0x31f648384a698f7) (w 0x31fe2ad852f0a89 0x25e2592c2691649 0x1282640c5e10c12 0x2d0c4794c8397d2)))) (q (q (q (w 0x170c63e4b438546 0x321628989ff0e16 0x29f24fec9fd0a1d 0x177a643c55b0a5e) (w 0x3e431d4c898ab6 0x1b9c2018aa301de 0xee422184469917 0x110e49989070b4e)) (q (w 0x1262223c96f0b6d 0x1cc588496f8752 0x323e36c83e2991b 0x2d9a648c15702ed) (w 0x46456c4b67831e 0x13542448c629927 0x6640cd82c6992b 0x326629785da992f))) (q (q (w 0x2f7a64dc08b0279 0x327616082bb054e 0x190264fc0df0251 0x16946434ca1867e) (w 0x32961d584a09947 0x27ee1c7838913f5 0x4e2653c3270c25 0xc9c3074ca9812e)) (q (w 0x32b60e082c09957 0x1842657c3a90939 0x158444b4cb189fa 0x2ad655a87249967) (w 0x32d6258844f0965 0x25e265bc18d026d 0xa645db4cb989f2 0x32ee27e8978976f)))))) (q (q (q (q (q (w 0x127265ec5610bb9 0x126a65fc49b085a 0xdc09e4bf397e6 0x1a7c391853a9983) (w 0x331661c83629987 0x258a663c27f06cd 0x2d443924cc98bd2 0xd345db4b518486)) (q (w 0x332e27784a0976f 0x12c2666c48d095d 0x1234667c4af00ba 0x112c249801899a3) (w 0xfe44c584b3096a 0x12ca4c5c05100b6 0xa045a84cd380b6 0x178c57f85631052))) (q (q (w 0xf7c529824296a3 0x17721efc3890716 0x33564968c4d0a7e 0x84266bc2990565) (w 0x12343934cd980fe 0x33762e8860e99b7 0x133e26784c90935 0x333a66fc5891961)) (q (w 0xc1c1b14ccf8ba2 0x338e279849a99c3 0x352672c3a90941 0x339e08782a7092a) (w 0x32ba674c4910935 0x17443054ceb8922 0x33b621284290932 0x1fdc13e82810215)))) (q (q (q (w 0xb22003c0071136 0x3ec085c299067e 0x33be2f088a09137 0x225a678c2490b45) (w 0x1894438833f16a2 0x228442d8cef0c3e 0x33be2b185e296a3 0x1b02676c42719d9)) (q (w 0xa042de4cf393a6 0x2426484898099eb 0x1c7c121855b112d 0x17e42f189810db6) (w 0x32ce65985e299ef 0x32cc4434cf799ee 0x2d444478cf708d6 0x30ae3578c2a99ef))) (q (q (w 0xf14132898b0aa9 0x1c4e2498b8ac2 0x2fc42de85c504ea 0x1e42d833f0c32) (w 0xe3c1c485b10a6d 0x33e436389f499f3 0x1c2d28c871126 0x1b6449986e10e6a)) (q (w 0x1b6c38f86e30d5e 0x221c23588971302 0x216c6598b51111e 0x33dc452862110e2) (w 0x252c30e40078bc2 0x2606297898a90b7 0x22824c5c0970ff9 0xf041fc4007800e))))) (q (q (q (q (w 0xf561ea84ae96a3 0x32fc280840f0986 0x33de1d48bd29967 0x270267cc4930961) (w 0x20409d4cfb822a 0x44462f4cfd8222 0x33fe140836498bf 0x225a680c6c706d1)) (q (w 0x34164508d0395fe 0x221c23589090949 0xe2c2f188970ac2 0x222a484c8a1071a) (w 0x1f42484c909156e 0x90c38e89331696 0x34142f0862510e2 0x24244478c35114a))) (q (q (w 0x242627884988fa3 0x2282683c1e105a9 0xdc09c47d18fa2 0x1440298b5e9a13) (w 0xe1c2488cbe96bf 0x225c2b081e9076a 0x1292685c7d1000e 0x1ce2686c38d0716)) (q (w 0x342c16a82970bd2 0x22842f182430e3a 0x1c1c7838d1a12 0x90e68285f90fa2) (w 0x342a682c0630271 0x1f4468485e31a06 0x16409d4d039142 0x2e04289405996be)))) (q (q (q (w 0x1b1c385875d06ca 0x129437d89070df2 0xe1c17f80591116 0xa8c15587af1086) (w 0xb5c16a8983066a 0x223c4388d031346 0x228461a894f1a12 0x1f44003838d0716)) (q (w 0x225a02cc243114a 0x90e45085e30ac6 0x20a44fd88ff0e39 0x224c4f888430486) (w 0x21144458bdf0766 0x3a408a8111021a 0x1c3fd838b00b2 0x262c09c40598fa2))) (q (q (w 0xe1e33d81d68487 0xb2a3d7c1c113e1 0xf4420647d19252 0xae2206c4b50962) (w 0x25aa452c1c1054a 0xd2c4ba48ff8512 0xf40e4496b868e 0x27ee29788909317)) (q (w 0x2e06115832f1811 0x62681c4910c79 0xb22685c47308f2 0x241c48680fb1252) (w 0x1fc63f882b29a1f 0x26f62f4830d1379 0x27ea688c30b0c01 0x10ec1de49fb8abe))))))))) (q (q (q (q (q (q (q (q (w 0x345619f89aa9a27 0x203a68bc58b0a71 0x261c5144d198ab6 0x346e1a28987850a) (w 0x203a68ecaff101d 0x272c5c74d1f8ac6 0x272e3f3828106ce 0x2e3e26f830713cd)) (q (w 0x129c2e18abd0f89 0x2782690c9071266 0x20540ca82d103b2 0x2dc1b24d238546) (w 0x2be057814b02ae 0x19cc3e2817b02ee 0x100c37d86690c96 0x268421e84a70d22))) (q (q (w 0x24002861d11f6 0x204c3fb8219042e 0x107435e8d23066a 0x3484385850f0a26) (w 0x19a432580ae816f 0x10fc25e86910806 0x14289850f083a 0x1fdc10c82170012)) (q (w 0x1c4c0bd81771026 0x1d7c3ae86c70ce6 0x13c68f8210800b 0x201c00280b68013) (w 0x200c68f85df0c3e 0x2b9400486bb022e 0x1fcc3e289cb01d2 0xd54593826104ba)))) (q (q (q (w 0x253c3f94005866a 0x205400289e08013 0x203a002c2a3032a 0x2d0c40a8a7f03ca) (w 0x1469182a305a2 0x2ac4db8bb4800b 0x17a468e880b0b16 0xaec1788005103e)) (q (w 0x345c40540058546 0x17f2057c80f0ab6 0x202c2c58bb5136e 0x52e08a84b2816f) (w 0x127a002c0051035 0x24cc47d417b960a 0x85e0f28ae8832b 0x4ba10cc4bf094d))) (q (q (w 0x13c44bc443f80e2 0x12fe2ec82bc897b 0x192e16581050f89 0x206a35dc48d195d) (w 0x30ac4e247c58bc2 0x1fcc19f819b0332 0x143f787c50c42 0x66c0cc89728fef)) (q (w 0x16c400287ef067e 0x1f1431087f3176a 0x1fde3fb85a5190e 0x1fdc39286af192d) (w 0x1fbc31087f3067e 0x203c40d87c5000a 0x1aa635486188f8b 0x17a45e18d19016d))))) (q (q (q (q (w 0x1fce2f187c5103e 0x65c353871f015d 0x66432540af833a 0x200c00287ef0336) (w 0x1f1440f80af0fe6 0x137c28a40058bc6 0x16002881a815f 0x2cf2325c18d1551)) (q (w 0x162c5da47c58922 0xc4445247ef9016 0x1fde22883d28fe7 0x16942db48038aa6) (w 0x205640188909027 0x1ce426984870935 0x1fbc38e85e9016e 0x66c2f1880f0ab6))) (q (q (w 0x84205bc81b033a 0xbc44cf47ef8522 0x10dc12585a0901f 0x267e31085e492e7) (w 0x1e8c27e8c0d1961 0xe642c482f105fe 0x66c29d85390562 0x143f5819d032e)) (q (w 0x1c3438f8717147e 0x1c7c559853a8337 0x143c2698a550d02 0x6740cb81990336) (w 0x178a002c0050fd6 0x1440f41979a3e 0x1668e880b016e 0x201c0ccc61f13b5)))) (q (q (q (w 0x2dc40f8d1d000a 0x207c0cb87e70012 0x112c2944005816e 0x2de1a283628013) (w 0x12920cbc41d09c9 0x66e5ec843b0b86 0x862002c0051035 0xe120cec4ab15e6)) (q (w 0x10c41da443b8312 0x4ec1b882d68f47 0x16602c878a8fcf 0x1b32296c38f0a59) (w 0x6c3e2438f871e 0x1e2e00a8c6a8d9b 0x2d9a2cdc5790b35 0x124460e47c58c46))) (q (q (w 0x110e23084428fd7 0x201e41d80950ef1 0x202e41d80831145 0x206e00280dd175d) (w 0x207e27e892b12fd 0x25fe56f89d90f1d 0x184c4e5c97302e5 0x27860db82b493b3)) (q (w 0x1f42574c42f0c25 0xad23e8c90d120e 0x15041da4af39986 0x2c1624e8cbf007a) (w 0x2cf6235858b18ed 0xd43fe807f0729 0x4aa5b3c19f0bb2 0x97c54c4baf81f6)))))) (q (q (q (q (q (w 0x2f6646b8be2976b 0x4bc09680c91795 0x3bc2534be3800a 0x30765b6870c981b) (w 0x14da615c58b1432 0x31ae2e3839b0b1a 0x4da596cb2d06d1 0x63409e4c77821e)) (q (w 0x29240ee8cb2992f 0xdcc20a8b2b0412 0x4f424d813917e6 0xa8c045800d0022) (w 0x6fc160831f0642 0x2afe55f85d91272 0x104c1c88501093d 0x67c5b38407880e))) (q (q (w 0x4141a689aa8827 0x32ce0ed820896cf 0x1faa4f7c9ef0155 0x2aa43948cc39412) (w 0x2a0c4314d1798e6 0xc8412188d1021a 0xaec3f584d305e2 0x541538a0916b6)) (q (w 0x90e55f87d91012 0x2c12504c3770bc1 0xb042ec86f112e2 0x44c4678a090576) (w 0x90c394807f0272 0x90e55f88cd1a2e 0x1c2c2d289331711 0xdc61b8851104d6)))) (q (q (q (w 0xdc430689df11d9 0x1f8c46185a108e2 0x16c47f822b0ef2 0x6243e0811300aa) (w 0x4e447388d910da 0x25c4b88aa91352 0x126c1da839109a6 0xa940dd8cbf093a)) (q (w 0xb042e985d9054e 0x32b415d87ff130a 0x1bc62b288e086e3 0x1bc445a846d12b9) (w 0x21b447687c109be 0x282442e87790fc6 0x81c09e81390312 0x90c1b8831f0642))) (q (q (w 0x336420946f1957e 0xc7c1908abf0422 0x80c09e44138382 0x25c3f5420386e6) (w 0x80c0e082110826 0x103c1eb84848407 0x1fac08781dd17e6 0x239c451822b0922)) (q (w 0x6241bb805b0bca 0x80c100813d0272 0xc740cf81c10de2 0xdc418f83110642) (w 0x8aa100cabf0486 0x105403f88ff1966 0x17641538bf3080e 0xc7c10082bd0346))))) (q (q (q (q (w 0xdc418e83210622 0x1492100c243157e 0x1c7c3a040098012 0x16f4119859a8407) (w 0x30e41b042438b6e 0x25d21b8c33f0532 0x14ec29c84210b1e 0x3d425343d7800a)) (q (w 0x104e36b83bc880f 0x4a210cb310ea1 0x127a242c47d08ee 0x3d4096459b8baa) (w 0x144c20e850e8bcb 0x2a600280a88daf 0x1fe2378c0051595 0x1431647f9800a))) (q (q (w 0x2e002800a8c5b 0x18ea318c0050c61 0x14515463b800a 0x18e600286388fff) (w 0x2baa349c0050d25 0x1434a49a9800a 0x1a3e002868e8d2b 0x1a2a31bc0050c6d)) (q (w 0x1410d468b800a 0x28260028aa28437 0x25d2515c00517a1 0x145fd4975800a) (w 0x2a8e0028bca9507 0x2f72073c00501cd 0x145b94abf800a 0x2bae0028c8a9597)))) (q (q (q (w 0x1fc24b5c00512d5 0x15a44694005800a 0x32ec3dd47f18ac6 0x25d41cd85369663) (w 0xd1452e8a1696e7 0x18e433e81d49713 0x1c1634887049797 0x5dc0bc80470c75)) (q (w 0x65c071815501b6 0x10f4201868d0e02 0x15ec28785130dae 0x1b1438986bd0ce2) (w 0x5562618506808f 0x222a0cbc6390d25 0x1c4c686850f1786 0x1af43628047120e))) (q (q (w 0x23d44d08b8906c6 0x154a023c3450c3a 0x10f629781e10abe 0x2e2645d81af105d) (w 0x11c5e8cc030ebd 0x5440b84047868a 0x6e431c867697bb 0x19de23589a68373)) (q (w 0x4ea5fdc46b0b79 0x326c42e88a300fe 0x4c00c87289807 0x100a61cc8cd003a) (w 0x1aa44fc4c8b8c76 0x2ba62168ae88d53 0x82a656c1af0569 0x14a2659c211006a))))))) (q (q (q (q (q (q (w 0x9240b94cd9831a 0x68451b4d178496 0x176408a82d2946f 0x1a3438084e29a33) (w 0xacc01681b88d1b 0x18c408441b98562 0x87411283308213 0x34760e781428e03)) (q (w 0x347e14c80fb0591 0x7fa690c1eb0ab1 0x32746294d23835e 0x349e6398d258576) (w 0x34a62a9805f0aa1 0xf56668848d07a9 0x14e2695c59312e9 0x192c1004ab5956a))) (q (q (w 0x34b607d84aa8c97 0x104a587c077161d 0xedc53344138c76 0x162c2dc4a6785b2) (w 0x4f401b83b49a5f 0x17a448a84d30942 0x102c20a8bd90b16 0x262c2a2440b8822)) (q (w 0xe3c2e644118a8e 0x262e1d9854a882b 0x7aa698c0ff094d 0xd143f04d3380b6) (w 0x34de0828c469a6b 0x31e2623c0fb188d 0x12344844d398546 0x241c499897a9a77)))) (q (q (q (w 0x1f8619e87e092f7 0x14e269acd351101 0xd8269ec235046e 0x1dc0ff4d3f92b6) (w 0x334e02f8cd29a83 0x237a6a1c2af06d1 0x160e2c2858314fa 0x328449488950c39)) (q (w 0x19b22c2c0fb067e 0xe7c1f24d4588d6 0x241c22189d315d6 0x22742bb87450e96) (w 0x137c0bf87be9a8f 0x162c29989150816 0x23ac2f488b308d6 0x176424d440b929e))) (q (q (w 0x1b6451e47bf8576 0xbec4ba84430772 0xbc43df88530616 0x135426d8d470156) (w 0x15dc558891509a6 0x17a4235858b113a 0x162c48a457780ee 0xed424c489d88d6)) (q (w 0x123453c889c9a8f 0x102c3cd85771182 0x158441c88b30bd2 0x253c47585830ac6) (w 0x2b34466440b91be 0x156c46f440b8816 0x160c20588d70aef 0x20e42b188de8817))))) (q (q (q (q (w 0x30b41b4479b8b06 0x160c2b088de9073 0x26242058d349183 0xa0446088b308d6) (w 0x22ce20588810f36 0x23062c7858d12e9 0x21ac3f0899512c5 0x17a459682f1130a)) (q (w 0x30d4475882b10a6 0x233420588810502 0x15dc3cd88d71166 0x29ac1b4440b8b06) (w 0x160e49488948aef 0x3ec664879b8c82 0x6bc15847e1867e 0x21ae5128a1890a7))) (q (q (w 0x2c52440c4210155 0xa6c158489589a6 0x233607083a09167 0x1ffa46bc07707c9) (w 0xad246fc68f03a6 0x13545bb48eb9252 0x18ea4c4c50f0a26 0x17fa512c0ef01f2)) (q (w 0x25d4535c5ed05f6 0x30b62d4868e965b 0xd8269ac05d07a5 0x16da6a4c30504fa) (w 0xa6c1714d4b8846 0x3536345867885c7 0xce43494d4f83aa 0x102c4734d518686)))) (q (q (q (w 0x239e63a8ab68817 0x354e08289291119 0x396316865301c9 0xd844fc81f30561) (w 0x7ce36386af147e 0x16fa329c1d30c71 0x5fc09b4237846e 0x1ac40d586929aab)) (q (w 0x3566083863a9aaf 0x75a2ccc5990bfd 0x356e0fd81ff049e 0x7ea038c07103fd) (w 0x188c3974d5d809a 0x17b42ff4d5f8642 0xc3c10d86b29ac3 0xbf40da82b68437))) (q (q (w 0x16661828598861f 0x2daa359c0810e0d 0xe1c3474b6b863e 0x2dae0bf8b6a9ac7) (w 0x15526b2c7610b7d 0x28141bf4d6783d2 0x2fbc1694a058c1e 0x6841154bef8bce)) (q (w 0xb4c16a835306aa 0xb40ff4d698816 0x62c3b24d6b804a 0x6a417e82b69adb) (w 0xd262f883489adf 0x186c22085ef0805 0x6a433a4d718c3a 0x186a33ac1af0532)))))) (q (q (q (q (q (w 0x16ea6b9c5f105ba 0x16ee13881fd04ae 0x35d63d5832710b1 0x35de13c82710d1d) (w 0x1a3a459c2fb1165 0x357219bc3370682 0x1040fd4d79808a 0x12a66bc84a90092)) (q (w 0x35e60d181a105a1 0x35ee1dd806907c1 0x1c1a04dc09b02c1 0x3fc15041618222) (w 0x35f62cf81c88543 0x1cf2115c40b0455 0x102c4f5473d8816 0x1cee205873a93d7))) (q (q (w 0x2772197c40b065d 0x102c52449dd8816 0xc4e20583129493 0x2bc253fc40b14fd) (w 0x102c5a44af18816 0xc6620583189693 0x4a563c40b158d 0x102c58140138816)) (q (w 0x8fe205823e9607 0x62147c40b051d 0x102c00e40198816 0x309e2058c26803b) (w 0x89a612c40b1849 0x102c5fa42278816 0x1f1620587c497eb 0x260247fc40b11fd)))) (q (q (q (w 0x102c68549818816 0x2e062058b809a17 0x28da242c40b0909 0xa7c39c440b8816) (w 0x16406481088e73 0x1ce62f68738946f 0x35fe0bf818d0f6d 0x1cca6c0c26d06f5)) (q (w 0xa042df4d838026 0x10dc68b85a09b0b 0x7438344378c22 0x10de21b81729b0f) (w 0x360e00e80191b05 0xe141bf835311fd 0x2d2447f8b649b13 0x18125b2cd89062a))) (q (q (w 0x17141584d898602 0x4c00c8d869b17 0xbcc17e86929b0f 0x363e18387a69b1b) (w 0x1d924cdc99b0f41 0x14f26c8c7a102fa 0x2b1416a4d938b16 0x3d464f4ac58342)) (q (w 0x144c238876c9b2b 0x9043094d9782fa 0xfd621483f49b33 0x21ba6cdc5eb0981) (w 0x6d4158416182c2 0x62c3b14d9d85fa 0xd4c11547638302 0x75612a81d486a7))))) (q (q (q (q (w 0x1fcc2b588ff0425 0xd541a947f38382 0x367e2d4861886a7 0x36864fd85f70879) (w 0x36026d1c5a90b71 0x200c2aa4d81866a 0x154a6d2c5631007 0x60409b4da78bee)) (q (w 0x36ae07c86389b53 0x36b6012802f16dd 0xa8c52b8d691639 0x36c62b185dc9b5f) (w 0x328e30b8ca3109d 0x323a6d9c0fb0251 0x22d2647c4430772 0x167c1154db59432))) (q (q (w 0x2c3431a822a9b6f 0x84c12d8319114a 0x60c1bd48a5841e 0x22c03f87069b73) (w 0x151c21785a29b77 0x14826dec5490b47 0x101420484290a12 0x1cda214c8a70c16)) (q (w 0x267445245098d8e 0x2f146d145218382 0x2f162c88d2a914b 0xf5a284c50906cd) (w 0x2cac6844d2b8b82 0x36fe2d285569b47 0xda26e0c3bb1915 0x4a24abc51512ae)))) (q (q (q (w 0x2b8c1c94dc394a2 0x7be12d81ee9b8b 0x228a12dc5690bc5 0x11c428a4dc78556) (w 0x372e3ff83369b93 0x373603982850aed 0x1bf26e7c10d05a9 0x36fa6e8c10d0222)) (q (w 0x19141b04dbf876e 0x169429585528c8b 0x375613e83689ba7 0x321a680cd010e6d) (w 0x1cac2db4dd78bee 0x30d44644dd98886 0x377632d81289bb7 0x29f26efc0f50251))) (q (q (w 0x6b433a4c15982a 0x280e50184a68ceb 0x20c26f0c25d047d 0x32f43cb4de3986a) (w 0x16243aa4de58f1e 0x219c2ad88649bcf 0x37ae03a8b109bd3 0x2b423fbc7f704c9)) (q (w 0x35da6f6c3b7039e 0x37be6ad81ff0cf6 0x203e15b880f0e81 0xad26f8c5670bb9) (w 0x16ac1154df38cea 0x37de528812a9beb 0x280e08381d31405 0x25d26fcc0e9094d)))))))) (q (q (q (q (q (q (q (w 0x169c6954dfb8b52 0xd2430e861b0b52 0x15146be85489a57 0x37f608287e29afb) (w 0xeb61d681c70a91 0x8426ffc05b0aa9 0x267247fc99d11fe 0x97c10b499d812e)) (q (w 0x380e6d385549c03 0x1bf2702c0f50fc5 0x1bf600e80130032 0x27ca703ca51056d) (w 0x297415a49f3874e 0x382e4b28a5c9c13 0x13b62f984ed0c21 0x3052706c1cf1b7d))) (q (q (w 0x15f260ac5cf0bce 0x27e255dc57f1576 0xcec0e88a550856 0x1a0437984a88677) (w 0x1e3435f83608857 0x36de2fa8db69c1f 0x13fe2ce84ff0c15 0x16762d28c870f2d)) (q (w 0x104630585cf0821 0x4b25bcc69516f1 0x321c4264e1180ca 0x1dc6174e138b4a) (w 0x183c6db86129c2b 0xb941984613865e 0x36de2358e148663 0x15da4afc5e712bd)))) (q (q (q (w 0x366431a457780ee 0x169c576459f8b3e 0x35f231ac4610886 0x9d46c64aed8732) (w 0x38564ac89d09b33 0x35ac510ca2116dd 0x13dc3094e17804a 0xd041c3833689ef)) (q (w 0x29540ff82fd0086 0x1b1c344836906ce 0xda21c3c1af0502 0x6a4158461392b2) (w 0x382e7058a169c33 0x24cc4c68a5d0565 0x386e1b086bd0d7e 0xa6419f8d3f0565))) (q (q (w 0x387e03c88a29c3b 0x25a2710c2a31645 0x1224203496982a6 0x42602c81089c47) (w 0x2b12209c38b0825 0x15e45e24ac58346 0x23062bc88c0978b 0x323a5f7c5d317dd)) (q (w 0xe2c6b84c8f88c2 0x26666cb89989ae3 0x1efa1ebc57d07ad 0x318a3dfc32d09fa) (w 0x15fc6b84d9781ea 0x26660bf89989ae3 0x2eba712c61f1979 0x32143ed4baf80ee))))) (q (q (q (q (w 0x114469a4e2781d2 0x2f865f0883a9a6b 0x104a714c5a70825 0x26347044e2b83a6) (w 0x382635e86bf1266 0x3632705ce0b06c5 0x194e19d8a550ca6 0x2ca2510ca2103fd)) (q (w 0x230429b4e2d8b52 0x273e07a89ce9c5f 0x1a52718c5a11701 0x1872719c27d04ea) (w 0x175c2d282d9066a 0xedc07485550aae 0x241c49984a5094e 0xc645ce822a9c6b))) (q (q (w 0x38de2e7860e973b 0x38e66ef80f51241 0x1f8a71dc9611c15 0x177445a4e3d9c72) (w 0x1dc0d78a729c7f 0x20c4463884b14e7 0x263438f880e9c83 0x377c3f1480f835e)) (q (w 0x248649081289c87 0xad2704ce0906cd 0x370e14e80ef1b86 0xbf45418d511c11) (w 0x1392541c1af05e6 0xffc200895305fe 0x1ba431c838b071a 0x2fac541806500d6)))) (q (q (q (w 0x370c14089bb1576 0x35ba1c6c5f9035e 0xd0c6a88d8d132e 0x1946e18e090c72) (w 0x38b434943ff80d6 0x3bc49044019aa2 0xbcc70d46e98916 0x6a431c8d510802)) (q (w 0xa04032806b07fe 0x27443ed43ff8dd2 0xa04490c6630d8a 0xbcc17e8400932f) (w 0x265c1ff812e9507 0x224e1c6889311aa 0x9c70483450f91 0x1144808128804f))) (q (q (w 0x9c31c404581f2 0x9e41b88291506 0x172c47d873f13c1 0x1cfc71c87c88e7f) (w 0x9d41ae8d8d0c72 0x1ba441b8829004e 0x6dc0024027808a 0x25d2002c30f056e)) (q (w 0x16cc13e835d96f6 0x1b5c289836908c6 0x263449987130d7e 0xd0c00286990d42) (w 0x1140138e0b0672 0x1292002c8371052 0x1ac468980278976 0x366454140458daa)))))) (q (q (q (q (q (w 0x12ec07c84a68dab 0x382a022c6b1008a 0x118c02286d51aa2 0xc3c28786d70a26) (w 0x19944c689070e2e 0x14097865d0cb6 0x224c41488371066 0x2634101400587b2)) (q (w 0x1af4714897a8407 0x1f2a187c3671652 0x1ac187873f868a 0x112187c28100ca) (w 0x143c36b840108c6 0x1c5c60a8d730cd6 0x6ac48389330652 0x2fac32d86610cca))) (q (q (w 0x2144178830f025e 0x6ae37482811086 0x118c5bb8413004d 0x1c4c5f28513144a) (w 0x1b1407c89070d06 0x29b441c86bd0d82 0xa0437481ab06d2 0x208c428884d1086)) (q (w 0x161ec800510aa 0x9e03b81af17d5 0xe340d5cdb71159 0x19946ef87c8861f) (w 0x20b423585130e2e 0x315a449c30f0cd7 0x73c2ab86610b4a 0x11ac56083b7025e)))) (q (q (q (w 0x211c1408a3b00ee 0x1600288931046 0x223c449c6390da9 0x224a480c9bb1196) (w 0x240471288e51142 0x370c5f5806500d6 0x240614081af1376 0x240446c8e25118d)) (q (w 0x2a0e30f85dc932f 0x315e455861f1c7d 0x315c689c07717d5 0x22d2705c281035e) (w 0xa040d78e0b1a26 0x236454188c69a27 0x382c4cb8d129c17 0x20ec5418830932f))) (q (q (w 0x2154541884a9a27 0x160028d13132e 0x2362187c561061d 0x19aa187c30f071a) (w 0xc3e187883b0ac2 0x15841c6cdb7108d 0xc3e18788551046 0x1ac44388b11125)) (q (w 0x370c5f5807700ca 0x224e0d782811376 0x22b403b8921025d 0x224e2b082811126) (w 0x224c46c89010ae9 0x6644184893861e 0x66618788931076 0x198c362873f06cd))))) (q (q (q (q (w 0x211c03b8281025e 0x66442a88230ac2 0x10c0eb4005800a 0xad42d7896c8333) (w 0x26341018933172a 0x6bc340867f0d12 0x29540cc81fe861f 0xd0c3458679061e)) (q (w 0x26ec17982fd1c12 0x662187c281035e 0xc3a39fc68b0cf2 0x95439f430f8f32) (w 0xd9c39fc2f305fa 0x229a449c2811376 0x224c0ff48a78be6 0x203c35f868114aa))) (q (q (w 0xc3c3c9861f09e2 0x1e543cc81af0502 0x143ce87850f06 0x9143038c82800b) (w 0xea44e685dd0a8a 0x35bc5bd8b78861f 0x19944c689330e2e 0xce41a1865d0cb6)) (q (w 0xffe1ff8b29025e 0x181e2ad852f061d 0xa0451d8ded1581 0xffe14083fe9127) (w 0x181c44988871162 0x308a480cc870b4a 0x1b7c5688549076e 0x2fac33081cf034e)))) (q (q (q (w 0x156c297812f1582 0x181c62b828100ee 0x2406002855b1202 0x17d4500848f1031) (w 0x85c2a8822b0782 0x273412289f3103a 0x157429783a90a8a 0x24842d283fe9243)) (q (w 0x22d21ffc8a111ca 0xffe43683ff1b6e 0x2822490c3a91899 0x95416b868f01d2) (w 0xda41b382f3066a 0x6a40d689070d8a 0x2fac32d8663039e 0x22844728be11582))) (q (q (w 0x248445a828100ee 0x240443683ff119e 0x363415943ff800a 0x1b42e283430c72) (w 0x4bc30b861d01f2 0x199451f89330252 0x144c37487170e16 0x169423588371052)) (q (w 0x344c1878a7d105a 0x14bc1ff883b0ab6 0x224c42543ff800a 0x156c1878a83108e) (w 0x14bc1ff88551046 0x2dd42de43ff800a 0xa0423585a51127 0x2a0c3c78793190e))))))) (q (q (q (q (q (q (w 0x1e743c1855b061e 0x16002852f07fe 0x12e41e083a51761 0x11745bb83f907f6) (w 0x194035863b1126 0x21fc4388beb00c6 0x24cc4b682b487ff 0x12e638b870b147e)) (q (w 0x11430b85f10d25 0x16d410186f30eae 0x144c28786d708c6 0xffc13882790972) (w 0x370c43f887107b2 0x16bc5ca43ff835e 0x75c5038ab50d12 0x19403586390cfa))) (q (q (w 0x12e62d481af17d6 0x16c42d98203152d 0x169453e852b0972 0x21c42b08dc307fe) (w 0x247c5d843ff835e 0x1774310844d08f6 0x18841ff44b98ac2 0x21ec42085610bba)) (q (w 0x142b085dd0c42 0x16be6db887487ff 0x203c38b84d31431 0x1dc097865d0cca) (w 0x19946ca87d49203 0x13f43d9850f0e2e 0x2a4c094496d89a6 0x24044b6880f0cba)))) (q (q (q (w 0xe342d786210356 0x17720d5c00507fe 0x37ba1c6c5f91286 0x198448386850952) (w 0x4bc2e5829b0cb6 0x22ac0d780771c82 0xffe61a88c71196 0xffc2d7cc351095)) (q (w 0x17e40d58943197a 0x23bc09441ab800a 0x240607a851307ff 0x30d42b0866b1061) (w 0x19ae41386210bba 0x21d423589010f9d 0x14bc187855b071a 0x6ac2ad899f0ab6))) (q (q (w 0x2fba0d5c0050cd6 0xbc4494860d01d2 0x24cc15b82b50b12 0x1c2c51f8203120e) (w 0x6bc28987170e1a 0xe3627e8ca6861f 0x11ac2ad830f0f29 0x30d46f285df0f26)) (q (w 0x1e0c3c387890c42 0x6ae00281ab0f0a 0x196c4c6890711d5 0x1f8c07a81290cba) (w 0x1cea187c8d9035e 0x914569866b86a6 0xea44e68d7d0a8a 0x14bc6db88b50aba))))) (q (q (q (q (w 0x215440e84a3061e 0x220c436879d1076 0x35f2187c1ab000a 0x15741d489cd1676) (w 0x2362475c52f09fa 0xa2c11f480f901e 0x16245aa43818702 0x2fac2df8399034e)) (q (w 0x1dc141846f1bd6 0xcd417883809203 0x24a425388fb0566 0x1de43f1818f01ea) (w 0x241c4c6881d1202 0xca436f865b1266 0x188c32e880f0cc2 0x22d446784f11106))) (q (q (w 0x390c32e880f1242 0x188c278883b10aa 0x1e741878883119e 0xb52002c0050356) (w 0x144a0d5c1a30342 0x794115419b8336 0xd8c6cc8366861f 0x356a4b6cd511203)) (q (w 0x3d43e54997835a 0xdfc6f08384933f 0x27366308abc870b 0x280607a8cef0fc5) (w 0x134c50088f10251 0x174c0748d069403 0x241c499819c9477 0x183c51d81290cb6)))) (q (q (q (w 0x7320cec1e11c6e 0x33bc3154a3b848a 0x6760028a01033a 0x38f2500c4e91821) (w 0x8aa541c2b30b96 0x33bc5414a9384ba 0x676002819d05e2 0x1a843318cef1c85)) (q (w 0x233a0cec005033a 0x676002819d19de 0x140ce8cef10a9 0x24cc2d28218833b) (w 0xedc3858557120e 0x283a541c69b0a26 0x8d42004ab58e2e 0x16cc02282b305ba))) (q (q (w 0x143c22088fb056a 0x24a425586d70a26 0x1c5c55a8219094e 0x19944c689071266) (w 0x29bc094865d0cb6 0x20fc434886310b2 0x36c2022c19d000e 0x78440a419d8c3e)) (q (w 0xb7623385b6846b 0x377c71c81950cb5 0x67444187e3068a 0x36c2022c005008a) (w 0x201c3f741958c42 0x11ac23888b50ef2 0x6540f081f11506 0x2baa0cec195119e)))))) (q (q (q (q (q (w 0x69c29e858d1c46 0xf6c3bc82910412 0x49c031807300da 0xee4332871f120e) (w 0x1a6c38b870d0e16 0x22d446c846b0a26 0x3d40ce85650abe 0x23940f088cf0fc6)) (q (w 0x17da1edc1951142 0x174c2a98891164a 0x16ce0f0860f1c6e 0xb44659804f1b8d) (w 0xdac1b988ff1326 0x7842d983151692 0x20743118b6509e2 0xe7c5754315832a))) (q (q (w 0x388c2538b1118d6 0x198438f89070dbe 0x49c647865d0cb6 0x157c45a88d900e6) (w 0x1de407a83150aca 0x20741ed87c50fc6 0xc560ca88e51142 0x11418a819510d9)) (q (w 0x9f46a84045800a 0x14bc0e18a80862b 0x155c48d8a6686d7 0x23ec30b83350b4a) (w 0x24cc4838e350b86 0xe5c1c9889087b7 0xbd41818692872f 0xd8c18a83688b67)))) (q (q (q (w 0x100c2c682dc862b 0xc2434942dd96f6 0xe7c4be461785f2 0x1b9a3e2c1b713c2) (w 0x129c504848918d6 0x205648384430fdf 0x25b418a82151b19 0xe5a18ac639042b)) (q (w 0x15941b5896f0922 0xaca1cbc9fb0792 0x175c16848ff8536 0xedc2d283350ab2) (w 0x129c255821911f6 0x12924b6c9071266 0x187447d85a50286 0x114677879c8287))) (q (q (w 0x122c5e54005800a 0x1f447068218808b 0xd2c022497d9a5a 0x241c68787d1094e) (w 0x11607d82c3000e 0x158c6968dbf0431 0xb2c08581cf1106 0x196c48689071266)) (q (w 0x1414c80fb1b66 0xadc11783689327 0x36cc002422f85fa 0x196c486889a94cf) (w 0x25f244dc00514ce 0x25f607d89071266 0x1d7c30d4a679bba 0x2d9c3f14a6f8d5e))))) (q (q (q (q (w 0x112541c9071266 0x157c02688d913c2 0x241c4be87d11a5a 0x36cc32e865b131a) (w 0x65414c81f101f6 0x299a4c9c0051326 0x3ec4c988550ac6 0x24340854993800a)) (q (w 0x3ec44181290cb6 0x2af64a688aa94cf 0xedc5688cad10f5 0x1b7c1658a3d039e) (w 0x196c330898d121a 0xa6407d8baf0cba 0x2b4e4a688749583 0x226c41388791582))) (q (q (w 0x264c0028a67186a 0x129c2458df29137 0x74c1618007068e 0x347c0e9c2990596) (w 0x196c4c6890d120e 0x4a447280fb0cba 0x144c980fb1076 0x20cc3e2804494cf)) (q (w 0x1f44696855b009a 0x263438f890712fa 0x3ec6d9865d0cb6 0xf840068aec9583) (w 0x154c1db845107a6 0x231c297855b15a2 0x15fc0e94aed87b2 0x243448389331a3e)))) (q (q (q (w 0x74e32e865b131a 0x264c07d8ac1175e 0x20b2560ca67000a 0x32f44554b11997a) (w 0x3ec0e98db29677 0x144c98ac11622 0x74e44d8a670c42 0x208c4208281188d)) (q (w 0x253c002899303a6 0x1dfa0e9c1d310aa 0x3872446c6af111a 0x1e7213ec2fd04fa) (w 0x298c252489b83a6 0x155c5e583b713c2 0xa8408381cf04ae 0xb0c003810b1416))) (q (q (w 0x264e2d2833f0532 0x345408380ff0c71 0x1ab44c686f913c2 0x1a4c3ca89930d4e) (w 0x17c42d4859d04fa 0x1c4b188fb0c3a 0xcfc14c87990586 0x1d7a13ec56303e2)) (q (w 0x1e2414c827d111a 0xa0469b877e84fb 0x1e143c4827d0f06 0x9f60e980051136) (w 0xe7c252863b1ae1 0x1a6457989070736 0x19d464382b50f2a 0x17042f88a030b4a)))))))))) (q (q (q (q (q (w 0x186c47d861d0542 0xa643cc82c3000e 0x32b464487948543 0x171c1cf8af28b3b) (w 0x1a6448384a7102a 0x1ffa446c69f0e46 0x281c5468d7700de 0x223408380ff058a)) (q (w 0x1a1414c82c3000e 0x1e640d783470d3e 0x1e0c2ce8cbd0f1e 0x223614c8621032a) (w 0x110c50c8d4b0485 0x321c2d28b7b08d6 0xb0c00385f90f2a 0xca434c8cbd0f1e))) (q (q (w 0x167435087130d3e 0x9f431081950f06 0xa6444d8c350f26 0x90e00281d30f0a) (w 0x90c486888d0541 0x1e0c14c859d0d32 0x1e3c3c28005032a 0x226c13e8621197a)) (q (w 0x167c208424383a6 0x28642db84d30b12 0x156c64385a508d6 0x1c4c65687950a5e) (w 0x1d6c3ae8a3f0652 0x32f43c782430ebe 0x9f40ca86210f06 0x30d43c987850532)))) (q (q (q (w 0x160e980051136 0x36820e9c01907a5 0x74a121c7ab0e02 0xebc2aa855308a2) (w 0x17d42f9849f0816 0x74e2af852f0ba2 0x260c250891d1259 0x14cc4ed427d89fa)) (q (w 0xe5c0e9860e8543 0x167c3d587a50486 0x90e2af84f10a5e 0x13c42e8896f03a5) (w 0x834247854283a7 0x114412f8b070032 0x27ec21e8da1046a 0x3394436855f0a5e))) (q (q (w 0x182c27f831b0816 0x167c12181d30c1e 0xa8446c852f0abe 0x13c400280df0946) (w 0x8d62e88b4683a7 0x1f020e9c1d3119d 0x6bc439424381be 0x6400e839084bf)) (q (w 0xa861d983af082e 0x3d42f2896d0cb5 0x13dc03b81e50fc6 0x21b440e88b51076) (w 0x90e12189db1242 0x309400e8395093d 0xc6e20b80190026 0xc52121c2430009))))) (q (q (q (q (w 0xe5e06c80e100ca 0x74e0e98243119d 0x7841ed855f04f9 0x17bc4e787e28487) (w 0x85423186b10912 0x1af438586d70a26 0x22843e088830486 0xf6a121c86d11ca)) (q (w 0x37c121427d83c2 0x4b20e9c1d3000a 0x196c1cb82151b56 0x90e06c80e10d7a) (w 0x24cc3f180f51399 0x220c41d8243120e 0x140e988e51142 0x38407c831483a7))) (q (q (w 0xe6c6e0431581b2 0x2242205c3e507c6 0x1ec44c183c90baa 0x1c7c3f744118aca) (w 0x10f635e86bf120e 0x13de03383bb1205 0x13fe48389331399 0x13dc31c82150d7a)) (q (w 0x104445a87e301ea 0x228440e87c11106 0x38406f886d11ca 0x74c315800501b2) (w 0x90c0e7896c8823 0x1f8c07a834517fe 0x228447288b500ee 0x38c2121c83b0502)))) (q (q (q (w 0x206416885ab159e 0x17642ea848f0ab2 0x2d1c0f483c9074a 0x90c49087b10942) (w 0x21b440e87c11106 0x74c31584f10822 0x356a0e9c00501be 0x119c5874243835e)) (q (w 0x121c24486e7093e 0x260a208c4a71412 0x13f430785438ba2 0x1406f87c1064e) (w 0x283c45a459d83a6 0x25b42b2870b0b3f 0x7843f180f5033a 0x121c4c1419d919e))) (q (q (w 0x1c5a380c907094e 0x2dba328c0b90ca2 0x9aa439c0771566 0x7942d5828b0166) (w 0x272c2768b811032 0xd4c43988b511d6 0x60c0b980a1013e 0x196c36c8a2f0ef2)) (w 0x67441d8e050e02 0x1f04467832709fa 0x1674311886d103a 0x28600280df03a6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,9335092931777203462164),(3,1491011),(4,1153045214430617760),(5,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,30528070408621319537238036),(25,515044718053547161499015979150),(28,125355601207437),(34,124824800856399259166097412),(35,436884902009806879),(43,13825794191),(44,548888),(56,10920688686960572833809),(77,47193029724323313617874886896212115460),(78,8117414157133615865989),(80,5132063717805465761081350559277081),(84,47522050948155554692703369871835144196),(85,1711436586065633340),(87,1585335794821365789),(91,175926223011871),(93,554659404659050867546205044872),(101,8412530502476195242009),(114,19948309149407446254534660),(115,19949194611137382822494212),(132,16321605477540953080250372),(133,1396151622304178198),(161,115465034386599273395052606),(165,968389381894627481),(166,1270082716897075218),(170,123160269398222),(176,76167972019532010070442038),(177,29319845686868234897358860),(182,8117549265122436989068),(189,13135072687854721974308),(202,1139547610426122409),(203,262463237744553761983627837444),(204,1324087980348203017),(205,14094897927405930471503),(213,12282257558),(220,51177306242105847302383458256748167174),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(234,1324092927747874822),(235,1324087980348203014),(245,819750800968704134),(246,1035923583082487942),(247,1035927981732978822),(249,1072075721353374567144484126761),(250,1067478469435760772),(256,1008912431551160473),(257,15385071001762416369684),(266,1819630178432196661),(267,8781695141208258961583),(268,1720563081526566934),(269,307041168638452088749129302044),(275,815249400767201437),(277,102266259734690),(279,11807303351597028188180),(282,16980599009),(283,1657368647431487533),(284,1153060604975915181),(287,77380587498732848208527522),(289,732949363031172324393639542790),(301,16711983273),(303,107605761626495690752827433),(305,138555311210682),(306,70126220951332925597876358),(318,15238055567003514904663),(327,869296994543485073),(336,125908712800453),(358,2398355982998929981462),(366,8276169015705129729179692703490114),(368,1040449725517078678),(369,126035017979635242799374362),(374,124258908332187),(391,8523233532201361793186),(393,869298643609600157),(394,6490633542753434875880427751661589),(395,138555177042112),(396,1139514621721690274),(397,8412706209390170570952),(404,3481969),(407,1139514621251829917),(408,7084410015749225414812),(411,14610298723676822274079),(413,3726535067105235427369),(420,25636069407),(425,869299743725289634),(427,68725986730013),(430,7748152847442993139781359074918444),(431,1337604827618181168),(437,1044962122512277637),(440,2398346975800010866710),(448,5192923322692747408753945948192913),(450,77380587498735597725696160),(451,1072088114281894172291250855967),(454,1153060608667033757),(455,26643038307),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,6490633536406537375365684567121929),(464,1459208065542299652),(465,1459221259950268420),(470,8560320698774204096645),(474,1026932878649892996),(478,1468216364308684806),(486,563003283896442909),(489,963883583378350214),(490,1035949974515990728),(491,7220787912409933663549492291813412),(493,15238055567003514880087),(495,1135032455792238659),(500,114861087796419309096181828),(505,7674777890300112208007),(506,71637415024765417651994760),(511,194065480204308),(512,14905446628855839588396),(513,15053020595190753755202),(515,1540278906819698713),(517,3657466509065925752195006043365936717879115780),(518,8523395679379461947524),(520,3813873915970056863394988936688000843783520260),(521,2878016373705731522564),(522,15386372553602752987186),(523,119860593524899),(528,1715907196317302832),(532,77380587633862830483800278),(533,15348082927576656674823),(539,76473782489603824013279389),(541,9445602263833278357649),(542,6510915956589101736764465939136516),(543,1261030437329993745),(545,227054990254153),(546,7933005284632488460420),(547,210563859578960),(576,4543764891207636187702396808429704),(578,1013429776952729733),(596,103374078441400680801665031),(604,5132066196105277845278531817447488),(606,16980386007),(607,14161453220),(608,15385134047211947704346),(614,25636610158),(615,1794203),(630,1139540462795194525),(634,9445872500153832251552),(635,391853301433548807),(639,1860034479222153238),(644,202864257908784),(652,9482639886408683274376),(656,9335097462316812542088),(659,9445746397715132653728),(662,27112800355),(664,8412665660499171803277),(673,16980598941),(699,22065294554938933353062420),(702,195720251220004),(703,3129451),(704,9298226493818341236872),(705,14131746239366994255894),(706,495443792129089561),(707,963817602948472855),(715,563017030409396301),(716,14020088513049668362285),(717,15235514564),(719,193530691125345),(720,130307430383788),(721,76170886956420411942076580),(726,16040706222),(727,1139547607002775604),(729,14905446628856040898589),(733,111232096363470263503101960),(740,1603340847750209572),(742,1878068121400131634),(754,1261055726500126728),(763,16040648878),(769,309521886043794948980335935524),(771,9335174024613210955944),(777,436893148682616880),(779,14905446626656480772125),(790,1751936540138848260),(791,1724912744223948822),(792,1769950938648330244),(793,208915598712892),(794,47834058006576),(795,1751958533056086060),(796,1823994134176776196),(797,1842008532686258180),(798,945855437886111891),(799,15385147558008749203476),(800,188570405363734),(801,3514653),(802,3984857043629741932592),(803,227054990114838),(804,3318029),(805,905329640121639065),(807,3481873),(808,13023761630398553096200),(809,402911936754022088577251212899557310611460),(810,1459210814321369092),(811,26296534901074886576562205),(812,194067963502614),(815,3449113),(817,3514649),(818,3547417),(819,3219739),(821,8523265057398753345686),(822,27649646672),(823,3547421),(824,3383583),(825,3547423),(826,51509734935509093791522631834990166022),(827,495449290224156720),(829,3252519),(833,3449129),(834,3481897),(836,3547433),(837,1769972931565568044),(838,262472305979671133941301526556),(839,1783483730447679532),(840,14794766178158820032578),(841,1819512527466643500),(842,1842030525603495980),(845,436896997980028950),(846,3121461),(849,14056905428455328612372),(850,16979828883),(852,4501500984032693231654),(855,3547447),(856,14942340130748496445506),(857,76169742915970285777748092),(861,15369691337),(867,3547457),(868,3252549),(870,110513066672275),(871,3318085),(874,1819512527936528437),(875,23623114829),(878,486428896494166033),(879,3481929),(880,3514697),(882,15237560094622271291418),(883,14610298737421724516418),(884,47830433693715),(885,80273342496875),(886,756685010740740136),(887,1026900988382969956),(888,2150128559605231334346751075393563),(890,3449175),(892,3514711),(894,981897982156275784),(895,864771401797632064),(898,12876304794493026664514),(899,1134987379439861884),(900,963850593599782998),(905,3514721),(906,819735405523927094),(908,126453636186244),(909,684627416702812184),(911,3416421),(912,3449189),(913,3481957),(915,139102315454665),(916,1008886589873487968),(919,1153060607593250997),(920,3023201),(921,810728206269186100),(924,15237573608719084118071),(925,1040435979809554582),(926,4422080338314117699579800034803847),(927,262462935697633858557747453961),(928,107605761626495690282967060),(929,7084373967159050666048),(931,180871340670984),(932,1031448572636463213),(937,68726859366448),(938,13134568224770857803817),(944,684626311486185496),(945,1013398437112283152),(965,1035946125218201747),(966,15385039458423552778281),(973,1724926490199908374),(977,1026930679424852100),(983,125906363785385),(984,1139534414273069190),(991,16980025501),(994,107605761594955099728412677),(1000,1860034478551121942),(1001,80273342496798),(1008,562997786539647001),(1011,77680605177702377904586888),(1012,1134992872366907445),(1013,15302459539),(1015,59157582658987022131035081540691476484),(1016,136904835407972),(1017,69218419633349396719222920),(1019,4848070369274782622717381442863238),(1020,51177427936563469212387987541813526534),(1022,1026920232789541001),(1023,1787965337157812228),(1025,70126220951341722898841734),(1027,1117003217700716560),(1029,9150490364358582894632),(1031,8458398706496569384114272252272660),(1033,202326179414096),(1034,8377516611656371929789809601724420),(1036,136354073264332),(1037,14942159953224739758086),(1039,140754468380829),(1045,563005483121025065),(1052,436899745752383536),(1058,7268841412844082880644),(1065,11363649245956354228265),(1069,60479649742910),(1070,1116993323170717828),(1077,3579082721599223398408),(1088,37783433323410447493726256),(1092,563005482785480745),(1097,60479649742896),(1098,995364244374028336),(1100,562980193346773014),(1102,4612235513113774620745),(1103,562997785868541983),(1105,136349240836228),(1106,1720577375983206447),(1107,9445872501804106473676),(1113,1387177408666705956),(1120,32946955232168386186657838),(1126,97925795618181276881854485),(1131,12101424440460393652249),(1135,17613609726801645310645872814238875652),(1139,9482594833921614225541),(1143,2892057),(1144,18858385500),(1145,104465887043734),(1146,25636610110),(1147,210015109963807),(1148,779213455983091866),(1149,25636266046),(1150,3023205),(1151,1387141674538803220),(1152,14906410421716555120693),(1154,87971199066245),(1155,3383639),(1156,139103322128580),(1157,180875501813782),(1158,3383607),(1159,2287643992258225815572),(1160,3416445),(1161,3121505),(1162,4612235516962065317968),(1163,563017030879158364),(1164,228702781145136),(1165,1071984270166614182),(1167,1802459),(1169,3210102804128758677521),(1170,76171477229694629965070496),(1171,9150274186628532019249),(1172,188022327238678),(1173,2056412),(1174,140754468831452),(1175,1396149973036736534),(1176,11437373172956055117855),(1177,3383679),(1178,3137917),(1179,55314555042511816999641128),(1180,14094508165),(1181,3121521),(1182,4612235518062315143248),(1183,11363464594523139842073),(1184,1540278906014392345),(1185,1157562001754161216),(1186,3121473),(1187,194069641445398),(1188,3137889),(1189,25703489616),(1190,16711999689),(1191,16980582593),(1192,1400652473018236948),(1193,436899747228958790),(1194,968374536138596406),(1195,3579082725450198777904),(1196,21542740048),(1197,2629941),(1198,4612122918174146879519),(1199,1153060607592718397),(1200,16643530815),(1201,210014908719159),(1202,3137857),(1203,869283249036443676),(1204,725165861937610782),(1205,262470492037476332793527459884),(1206,15238051037014466945046),(1207,125908847050953),(1208,16711753897),(1209,15906668685),(1210,262470492037476332793191841836),(1211,12617949331),(1212,1802455),(1213,227054990180414),(1214,15238055566997071519769),(1215,900803498021822473),(1216,75264155698215245596508328),(1217,16980263069),(1218,12617965749),(1219,53330676531217),(1220,15054128499942419603522),(1221,1062975421308764293),(1222,3416373),(1223,13758963869),(1224,139100503318685),(1226,210560839303216),(1227,732949361297173871266029944837),(1228,1585355590057795648),(1229,725163659088871452),(1230,1044945625811280025),(1231,810695765172363287),(1232,25636331582),(1233,116010759012502),(1234,69521167673649411661299865),(1235,60478508744752),(1236,47522050972915565068371924547673440273),(1237,1720563079982858262),(1238,689133764974657566),(1239,85838345315539249942134796),(1240,110511657263237),(1241,292766964819312678),(1242,37783433305389451108917273),(1243,3121509),(1244,1391681012522254396),(1245,3726535069854014447636),(1246,1711436584387518493),(1247,905311496300576913),(1248,14899929238),(1249,563017030878871612),(1250,1396151622304153638),(1251,563000535318757431),(1252,2531625),(1253,8744783632612264771741),(1254,14094852751219776282646),(1255,4501397412237050896409),(1256,175926222913567),(1257,3449161),(1258,436893149219553288),(1259,436893149219569672),(1260,77380587534779238151618717),(1261,140754468765921),(1262,9298203974172413624516),(1263,4612140929822199373853),(1264,11363649242107861958661),(1265,3984933591627522580497),(1266,28790497360),(1267,563017030140919868),(1268,4612235510914415722556),(1269,9298203974172413624453),(1270,1387141674270367780),(1271,114861087508179586625536036),(1272,12282405028),(1273,9335097462319832735945),(1274,175926222970928),(1275,12148162621),(1276,1396149973036736550),(1278,67076719607870),(1279,549492486222389279),(1280,139104865722574),(1282,115461861645694490432209056),(1283,10920927384338698674214),(1284,119998505561551667107905540),(1285,1396151622304178214),(1286,208915598639164),(1287,23623114825),(1288,209463475404880),(1289,436899745752399932),(1290,2398355985748044693540),(1291,2398355985748044693524),(1292,193520556802121),(1293,4612235516959917588540),(1294,13577366643733887983633),(1295,391851652568784904),(1296,29319144656560684773179400),(1297,29319144665577229876772872),(1298,15089828501747556081668),(1299,153941761531912),(1300,23623114769),(1301,7748142939086975578280643652861996),(1302,1026930674592751688),(1303,1261030437330010129),(1304,12101392913613734617113),(1305,14020088513049064480837),(1306,103366375415972),(1307,16321605477540953281576964),(1308,1026913082406707240),(1309,1067478468093321348),(1310,12101501001654193168409),(1311,3547445),(1312,1031427681043259565),(1313,3579082725450735714312),(1314,1711436585126035539),(1315,114861087508179586625601596),(1316,869298644079460514),(1317,486442092244631600),(1318,436899746289336328),(1319,1589814653826416708),(1320,2531609),(1321,2924873),(1322,10920927390936103985190),(1323,12148162733),(1324,292764215704682534),(1325,2695449),(1326,25636094003),(1327,227053513662486),(1328,109960827248721),(1330,163279154626568),(1332,574472489769213077312093102117),(1333,1711436585125765173),(1334,2398346971949840908308),(1335,20871856190),(1336,1265540635704983572),(1337,30528070408622419048865812),(1338,1261048029516038149),(1339,1261048031395127301),(1340,1720413),(1341,193521496367153),(1342,1121527164670107874),(1343,9334867748498374451334),(1344,1044961022799282309),(1345,227065794846775),(1346,176473294159880),(1347,2398346971949840908296),(1348,1261048030589820950),(1349,1261037034399662085),(1350,10920927384338228887560),(1351,1711436584052031539),(1352,15790975927630359339028),(1353,860289795288826018),(1354,15369732229),(1355,27918082128),(1356,16040730798),(1357,89464237222577360865640473),(1358,137454121574547),(1359,176478126571600),(1360,62870046267194771252543621),(1361,2804229396311583113222),(1362,1711436586065633372),(1363,1711436586065240109),(1364,110512261300377),(1365,1441187619047702545),(1366,1441187618913329169),(1367,4612235516962065219613),(1368,67077457436713),(1369,1802309),(1370,28991823945),(1371,1761476),(1372,1441220604597764125),(1373,7181475876),(1374,1121523315841433672),(1375,19949194611138482535448580),(1377,10920801280799883444249),(1378,117660026429592),(1379,77378373754332164943773841),(1380,1477220814649696264),(1381,14647012062339038109700),(1382,16711950529),(1383,12886466733),(1384,1121523316177813670),(1385,1121523313693753408),(1386,1013428127752904902),(1387,118210789040275),(1388,14430027926),(1389,1117010917370028164),(1390,1261090910469521416),(1391,900799093062967305),(1392,16711983305),(1393,109413689344135),(1394,100617462030469),(1395,8117414164280978440349),(1396,1153060606586691772),(1397,56826646978078644729682147108987281412),(1398,29963604948510747402425586357045552393024409509896),(1399,815249399827603589),(1400,77378373722804218773110941),(1402,1040455766186188839),(1403,107598382897330015296585737),(1404,70428452356703584127434902),(1405,14093983877),(1406,14765072517),(1407,16711999717),(1408,1040435979809603759),(1409,77378373745326065200660625),(1410,128107199135909),(1411,1044962122310688903),(1412,4612235516961729675312),(1413,8560320698771720708229),(1414,124807187701924),(1416,9445854489051373568040),(1417,15235195044),(1418,563009333223882800),(1419,12101424440460393652241),(1420,1040432131183132807),(1421,963849490866249769),(1422,105565398671510),(1423,563000535318757407),(1424,9298023808193663434908),(1425,125906229543045),(1426,131403921899695),(1427,100617462079638),(1428,60477502111792),(1429,117659959222405),(1430,517249969098023311461261407400700556984364),(1431,1157548814124654728),(1432,139103657713692),(1433,562985691576139807),(1434,100617260679231),(1435,9445602261084432236694),(1436,810733703222796349),(1437,9445854489055131861064),(1438,4612140935322240884796),(1439,1134986279256465449),(1440,900799095143538729),(1441,104465887043719),(1442,1482915),(1443,16980386002),(1444,1139516821281816738),(1445,210015110045727),(1446,9297978754048064987190),(1447,1135033560404074557),(1448,8560329696078257004680),(1449,68723839205407),(1451,963869838073323654),(1452,950367834143244420),(1453,120957151789188),(1454,23624130657),(1455,968374535467376775),(1456,6752319063033396625460),(1457,7674638256168252850309),(1459,1720563079982800927),(1460,118211593429015),(1461,68916889154720540321357977),(1462,15385147566807594008612),(1463,1477234008990973960),(1464,130307430383781),(1465,3969679664935280474793129573946818688950059052),(1466,24763965520),(1467,15053020599039849799746),(1470,1139540462862303411),(1471,119859250946199),(1473,9445602263833278414911),(1474,869283249304879120),(1475,1261023840260128773),(1476,8412679160296561352741),(1477,175926223011881),(1478,24696938544),(1479,563017030140698653),(1480,3023129),(1481,1116998822943662096),(1482,28991823952),(1483,68725987049534),(1484,130307430523052),(1485,1396149973036507155),(1486,77380587498728999716487330),(1487,193520556793885),(1488,123323420585954959595946013),(1489,16643514423),(1490,105557411749943),(1491,12885418039),(1492,1026932878649893029),(1493,68916889231292180689322141),(1494,11437229051169969717255),(1495,84628017435285879810891796),(1496,981897982156210240),(1497,18858385488),(1498,16040730801),(1499,1396146124611641369),(1500,139101174423733),(1501,1711436584052031547),(1502,25569271900),(1503,208915598712924),(1504,1117018060302852188),(1505,1761373),(1506,37782953658532082238308398),(1507,13134568224769045602309),(1508,127008492937417),(1509,19948973304261589440970756),(1510,1134975279509479447),(1511,11437229051170506792998),(1512,210560839303228),(1513,14765711556),(1514,14765711429),(1515,12101424440460527869977),(1516,1026940575633997924),(1517,12101501004952929615880),(1518,66498963705999737037668492),(1519,108312969494662),(1521,84627611602420354080899078),(1522,10920927381589449711621),(1523,127008023060630),(1524,905331838540906661),(1525,1771072098453726330888),(1526,563017030879158301),(1527,210023566729366),(1528,210014103388219),(1529,1135030266031128732),(1530,65894390187793823386845316),(1531,125351036985407),(1532,436899743067717640),(1533,1657385142522028080),(1534,21542944830),(1535,2398355979150169522184),(1536,968389382095954055),(1537,9150409312211217621138),(1538,67074571878460),(1539,549474892828336157),(1540,1139540462862303419),(1541,8781690634858913194150),(1542,1540278906819649555),(1543,106115154485405),(1545,227065795158071),(1546,1720513063076823271),(1547,170982447177759),(1548,138001260142773),(1549,125358420066436),(1550,13023964325372771401764),(1551,193520556646417),(1552,8191322758107861549202),(1554,8412697195593711812805),(1555,1026940575902449864),(1556,7933045760948068229145),(1557,4612140935322240884772),(1558,1783486482448072748),(1559,436893145997934600),(1560,453139853975778010761523306504),(1561,60477501997087),(1562,16980582625),(1563,968327251097886745),(1564,1008926177124515936),(1565,4538191810197216223254),(1566,14430052485),(1567,1711436585126035547),(1568,209461327659056),(1569,8560226109437932347527),(1570,292768064330924054),(1571,391848905400516633),(1572,138555311235258),(1573,141302345269409),(1574,16980385988),(1575,633901773896644844117984641221),(1576,121504423985212),(1577,1605811),(1578,815239503753060485),(1579,9335174025161019752520),(1580,118209782218905),(1581,1035941177416278153),(1582,7268773850052505419816),(1583,100617260572807),(1584,188024743452694),(1585,436899747228958742),(1586,63778253305456582278062212),(1587,1035950523265114246),(1588,8486470663288422318214),(1589,1603336998251765833),(1590,995411522635882518),(1591,1049447026616762533),(1592,87971199115399),(1593,10738671751),(1594,9482513769128321556613),(1595,118208238657683),(1596,1026920232789540996),(1597,9335178527112722612397),(1598,227054990278678),(1599,1121526065091354820),(1600,139104932782269),(1602,3579060207452061687830),(1603,136905171460325),(1604,140754200355045),(1605,262470492037476332790507159556),(1606,1477220814515544081),(1607,47834058006536),(1608,86441627476100410050322454),(1609,118210789040263),(1610,563003285842878486),(1611,123708011389064),(1612,1126026915805282482),(1613,92919471218821),(1614,108314513285254),(1615,1261037034668236822),(1616,188570606690326),(1617,14094433994527474663476),(1618,14765596805),(1620,110512261243030),(1621,9445872513898734166173),(1622,11363649242107862130708),(1623,15369650377),(1624,1139548160517439645),(1626,118211594543254),(1627,123708011389078),(1628,16980304077),(1629,16980304029),(1630,140754200355017),(1631,1720525),(1632,108312634007685),(1633,109963310866579),(1634,2398355985748178911254),(1635,1441187619047546897),(1636,210015110045751),(1637,15101173956),(1638,14899929286),(1639,138003609215111),(1640,14899929223),(1641,118211594215559),(1642,9445872513349582594268),(1643,1387141674270367764),(1644,9445746396615688069273),(1645,139102650998985),(1646,1153060607593439420),(1647,1139548157295960173),(1648,1441220604597878813),(1649,15101214877),(1650,15369732297),(1651,968373436022988947),(1652,1802387),(1653,15369576595),(1654,140754468610253),(1655,16711999657),(1656,138554371571901),(1657,2695489),(1658,1657385141381111849),(1659,125908847091913),(1660,122060489285782),(1661,122060220588185),(1662,905324141154082951),(1663,1441187619047702569),(1664,202864257892400),(1665,99516138307731),(1666,10268885001),(1668,108312164221061),(1669,1013429776953188487),(1670,22951944259),(1671,1860034479021023257),(1672,14020088513049064284205),(1675,1067474069577007261),(1676,968389931113570457),(1677,53330676277265),(1678,1071983720074371111),(1679,11437373172956055117849),(1680,589329282504743889796995547270),(1681,10920927384338698674184),(1682,12617949318),(1683,103366241026201),(1684,1071984270166999175),(1685,7748761913943170160154395134951455),(1686,1540278906014588953),(1687,1657393389731881008),(1688,1540278906819895315),(1689,819750800968704151),(1690,1076477972109123735),(1691,391848905400516639),(1692,1026921332502495364),(1693,139103322169540),(1694,1603336999258267693),(1695,1391648023146627120),(1696,10920801280799883427865),(1697,11806208970290171781141),(1698,27649646665),(1699,8412706204991989809284),(1700,1441220604597878829),(1702,1328620168083259436),(1703,32038674249289998237229062),(1704,1819512527936544812),(1705,12618969110134936494111),(1706,106113409425558),(1707,17614319690372888063741565640026431525),(1708,123615875086332472095555588),(1709,89471357580214822426968070),(1710,10920792269752002215943),(1711,1139534415548391605),(1712,1711436585125773371),(1713,32038674285319895036256262),(1714,111226783863322017114955800),(1715,8560329705973257527431),(1716,869295345343234198),(1717,1333091880732368901),(1718,1013398437112299536),(1721,25636085819),(1722,9334903781686459678748),(1723,1783483730447704105),(1724,12752183459),(1725,12101455965657785245703),(1727,869283249036984348),(1728,869298092913451057),(1729,981897982156111924),(1730,1657384041869484073),(1731,1135026966690889852),(1732,14020088505352482988085),(1733,1387176309222187044),(1734,14905446628856040955950),(1735,6198808639032118452264),(1736,725163654659670032),(1737,1603350193599184932),(1739,3579082729299630088217),(1741,15385147558010829815834),(1742,11363649248705133297709),(1743,210014908694575),(1745,963878634367688837),(1746,616563963369094323334083297414),(1747,8560329705973324562598),(1748,123705595469974),(1750,1477234008990588933),(1751,12282405014),(1752,140754200354985),(1753,1261055728110739476),(1754,1585403421698826332),(1756,7121298999746992775313),(1757,9297920205609078169724),(1758,9298203974172413362340),(1759,1044962118283944007),(1761,3209972179398599802899),(1762,7342628397935618048132),(1764,193520556802065),(1765,2150098845719631791801134055735300),(1766,2693517401724400336913),(1767,824256599484997779),(1768,7379521872338403491912),(1769,1044962118283944035),(1770,175926223011885),(1771,1121523316177821870),(1772,4058770132809982533705),(1773,139104932905056),(1777,1139547606197469224),(1779,13135149189122788597801),(1780,1121524412534521910),(1781,1477220814515675153),(1783,732892541931230439886001602566),(1784,140754200338633),(1786,8818584112559025389730),(1787,1391626030229389320),(1788,188026622500946),(1789,274854728576339464525260996652),(1790,136345280765975),(1791,8560329705973257265287),(1792,8560329707621518287023),(1793,1044962122310992038),(1795,1265544484197007380),(1797,1139538264375197792),(1799,250084442072936249973637775401),(1800,1261030437330010119),(1801,9187518979184775692340),(1802,436893148682518559),(1803,29319144656560684773056517),(1804,11363464594523139973161),(1807,9150274191577006022788),(1808,125906363785349),(1809,1540281106178498585),(1811,68914343085157418132963393),(1812,4095501482570561929220),(1813,193140409412957765198275559428),(1815,7220787912409933663550592340410414),(1817,1842030526073356337),(1821,1116928445742751764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695699,get4 s2695699 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695699 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86403b80651c51 0x38420cec12d0956 0x3e427b41d381f2 0x286050885489ef) (w 0x1f44022804d1a59 0x26aa022c0fb120e 0x19042cec6af0ebe 0x2845d180fb1a3e)) (q (w 0x27343ec40a190aa 0x21ce67780a08e03 0x223630f8c8913b5 0x1b14448cd4303fd) (w 0x4b433086630d0a 0x241c44687009137 0x6bc46348eb9266 0x2bb2481c55b03fe))) (q (q (w 0x2b0c0ff81cf035e 0x348c705491d9062 0x240c48e8c570c0e 0x1b044e986830c0f) (w 0x142518123062a 0xa04465888f0142 0xe5c303491d9062 0x23ac35e867f0db2)) (q (w 0x21e44188281123a 0x128c446888f1196 0x181e43980a1000a 0x1b141cb82811135) (w 0x364070819d0cc6 0x12ac1c589330afe 0x260c3d687a7120e 0x241c06f84a7090e)))) (q (q (q (w 0x223e23589588717 0x20a4413882d062a 0x1c5c36383149137 0x11ac4ea85130712) (w 0x24cc2bf87d50246 0x156c43d438981ea 0x166c6ad81af14d2 0x275438b83990d12)) (q (w 0x13f423586790a26 0x21c43d688750c62 0x38406f889b0712 0x3e4499857f01b2) (w 0xe264a6838b0246 0x20b44588887072d 0x123c20b8392872f 0xf241d583a50922))) (q (q (w 0xfe41fd849b0782 0x11741cb83c18ac2 0x144c031846b09a6 0x196c35e812d0a1e) (w 0x90c1d143978e16 0x18b431886cb0cf2 0x2dbc50c83bb083e 0x1b6433f8077147a)) (q (w 0x2c1c1e0459b8e16 0xeac53e83950972 0x126c25086a50baa 0x1db42cd88750ac2) (w 0x1eb441384fd145e 0x37c1cb88710fea 0xe2432d80d901c2 0x22c44438314872f))))) (q (q (q (q (w 0x2c1c0d08394862b 0xfac2ea84910aaa 0xf0424d84a1006e 0x11ac18a43c18ac2) (w 0x11741e0846b10ea 0xe5c287851309a6 0x141c486bd0e16 0xc5630388730142)) (q (w 0x127c3b983990db9 0xe142c485d10306 0xc9c27e838d0c1e 0x2cec3db88091062) (w 0x1e9a1c4c88d0c42 0x2e5427e8665033a 0x7945a4837d047e 0x18842518ac512da))) (q (q (w 0x241c25388fb066a 0x294c40a43979266 0x209443284fd0822 0x343423583970f56) (w 0x321c25584410afe 0x24cc48382190b4a 0x79411f43978712 0xc9c27e896d06fa)) (q (w 0x32f442f88010f66 0x129c47d83350c42 0xdf61cb8933120e 0x183c2ec83251ad1) (w 0x90c3dc4397893e 0xe641cb84fd0f4e 0x17745f7855b13aa 0x144c38b86890c42)))) (q (q (q (w 0x183c6f48c14872f 0x20946ba84fd0486 0x1c5c34483970f56 0x18841ad846b0a26) (w 0x48c31886790faa 0xdf407480f501f2 0x38448389331a1a 0xe243108cbd01b2)) (q (w 0x28a43b7424381be 0xc9c27e83850306 0x1c2c6a288010f66 0x32f406f83890486) (w 0x1405083150c42 0x2d9c3ec424390e6 0x1ab435786f90ebe 0x3ec0ca88790216))) (q (q (w 0x190436c8410862b 0x323c3ec834d1a1e 0x1c07d80e100ee 0x1edc27e88cb0586) (w 0x90c18a883101be 0x223455e80050142 0x1146a243158142 0x311a1bec0e103e2)) (q (w 0x2a621c2c58514f6 0xe942a88bb10b56 0x12841f385d5091e 0x21d427e83c11306) (w 0x32842ce43898f5a 0xe221cbc33f0216 0x37c2b1819506fa 0x7fa1bec0fb072e)))))) (q (q (q (q (q (w 0x1abc1a386751aee 0x10443ff86fb0c82 0x28f464783eb8776 0x13f433f86d900ee) (w 0x21fc3d6838b104e 0x1c06c80e101be 0xdf407d83970586 0x1b641f58a3c8717)) (q (w 0xb0c00380fb0cfe 0x6721f5c077191e 0x241c499841114b6 0xb0c00380fb07d6) (w 0x1e9c03b8c8f0f7a 0x20542ad87b887d7 0x1c34385871f12fa 0x1ef41f584d31432))) (q (q (w 0xfae161800701f6 0x1b742ad8b8513b1 0x24cc022897d16ce 0x19b41938621120e) (w 0x16242e8849f0732 0x13f4193838d0c1e 0x38406f846b07d6 0xe2c310837d01b2)) (q (w 0xe242b088748717 0x1f447158d2c8713 0x321a1f5c0fb120e 0xe044ec835904d2) (w 0x196c517876f0306 0x2ba437e843907d6 0x17442fa85f3093e 0x1ecc27e83270c1e)))) (q (q (q (w 0x188465e8b111002 0xe5c1be838b0712 0x38406f80a1062a 0x3ec161800501b2) (w 0x36b407342438486 0x1a6c25383bb0916 0x274c38589071086 0xc5623585130e1e)) (q (w 0x2afc411802f11ad 0x274c18a80f919de 0x210c23585130e1e 0x29f42268d82862b) (w 0xf042ea848f074a 0x211c4c184a10ac2 0x212c3d4831509fa 0x384c10c4315911a))) (q (q (w 0x241c4218851102a 0x1c7c4cf837d9266 0x11ac289870d0e16 0x2234425831501ba) (w 0xf9c6b383948703 0xf041d585d50922 0xe262b084a10936 0x10040ce80f91035)) (q (w 0xbd433289071266 0x20e438b870b0606 0xa041c484d30a1e 0x25c431088231082) (w 0xe0442385610bba 0x214418a80d701ba 0x223442587ed1086 0x1c2c38f837c833b))))) (q (q (q (q (w 0xdf623585130e1a 0x21044be870b0709 0x211c2b085dd0c42 0x3ec18a80dd06fa) (w 0x2234425819d107e 0x28612180050142 0x67636386891121 0x1dc2358281172a)) (q (w 0xc565d9812c8487 0xe0603b837d88d6 0xe1627484f91b05 0xe2601d80370179) (w 0x1224253438b876a 0x39602c80e4876b 0x16fc2de85951859 0xf9e3738d7708ce))) (q (q (w 0xfae3ff81031411 0x1e72200c48b1a61 0x9f433644118142 0x22343c9846b0ac6) (w 0x12ac0248a2284fb 0x129a220c3bb00d2 0x12e60728a370916 0x184a017c02f1c2d)) (q (w 0x241c22084b905fe 0xa04017846b1c2a 0x1656235866d0973 0x28142c481831ac9) (w 0x166e27e8327071a 0x281c33c85a903ad 0x40c6bb86311126 0x38c06d881507d6)))) (q (q (q (w 0x1dfc1a4859b0efa 0x1c7c48389330652 0x1c3438587110d12 0x156c28987950e2e) (w 0x16543c486210bbe 0x1e6402c827d0f06 0xb0c446879308d6 0x28400284110f0a)) (q (w 0x24cc5b3877e800b 0x1e4c235866d120e 0x2840028787111a 0x25343c740058822) (w 0x284208800503af 0xd2c0e889f8800b 0x11ac140861284fb 0x2a8422b85228823))) (q (q (w 0xec1d984850636 0x126c24784a10762 0xec60c08c028637 0x117415084550a45) (w 0x14c1f285750ab2 0x7a409a8063160e 0x12841cc83d90222 0x5b601d816c8a47)) (q (w 0x11bc2d2873519e9 0x148c3bc85590dc2 0x4d40f4807900a6 0x175442e88a31076) (w 0x1f040c0816d0762 0x128424d8491091e 0x25b435e43b189e2 0xb44074833506c6))))))) (q (q (q (q (q (q (w 0x1d9a2cac1e105aa 0x1de22cdc281050a 0x274c6f585230316 0xb6419a83610d82) (w 0xe6442e88a303d2 0x148e41d82810942 0xd146f58d6d0279 0x23643c68e0f0db6)) (q (w 0xa0429183b3006e 0xec417f85951076 0x1754248848f0732 0x13c424d84a10bb2) (w 0x148e07487008763 0xec600283b1119d 0x156400c845900c1 0xe94040811103d2))) (q (q (w 0x207445a87b10792 0x2d1c62685d5091e 0xec646780050762 0x33022caccb71105) (w 0x1654441885d031a 0x233c1d88005189a 0x195c3f143b190aa 0x21b445187c1124e)) (q (w 0x4e42488d090302 0xec45a38c4d026e 0x21540028595000a 0x109422680188b2b) (w 0x1f8c1a68640884b 0x2d1c24384a710da 0xec62ca80e90762 0x233a226c1071759)))) (q (q (q (w 0xe4448443b18762 0x4c00e8417072a 0x2acc3c645958032 0x36c07186388b3b) (w 0x133c0b6884481b7 0x5bc35284a1026e 0xbc417f87b709fa 0x10f41b046079012)) (q (w 0x1f6439483450042 0x4dc0748111021a 0x231c14086350c0e 0x158c2ad88ab1bc6) (w 0x48402c85e3129a 0x10f64a788791196 0x2b4403c805b0269 0x345c4e583cf014a))) (q (q (w 0x10c465887291872 0x128426785d10076 0x5bc0b989830d4a 0xbc417f87b709fa) (w 0x1f62052c94f10f2 0x10f44318371020a 0x33bc4188281014a 0x37aa052c94f10f2)) (q (w 0x12843b986e30732 0x266c27e817d070e 0x240a09ac8cb0f6e 0x24cc34185231a0a) (w 0xda435e86c1120e 0x22ac463813505fe 0xb0c2f1894d0ab6 0x21e467788310502))))) (q (q (q (q (w 0x1f62052c0a5129e 0xd9c35e890d1262 0xa040528863067e 0x212c43c8cef1062) (w 0x141d8894f186a 0x36e06d8616814b 0x214a09acd3f10a5 0x159410943718532)) (q (w 0xec63ce883b012e 0x10f615b829d1545 0x13a4267c48f0931 0x4a45288cd68a47) (w 0x241c49482b28c0f 0x327c32e865b131a 0x1764168461381be 0x121c2e3817a8c5b))) (q (q (w 0x24344838d5282f7 0x1de403988b48caf 0x87411083588cff 0x1bf60fa849e86b3) (w 0x32b2380c00f03e9 0x37c64f887394a2 0x21ce439812c911b 0x4ba252c5cb0949)) (q (w 0x13f465545cb9c0e 0x1d1e3a383e29123 0xb042e98b710c19 0x23ae1cc87549137) (w 0xaf2481c44d01b5 0xa8c69c8c4d007a 0x6c41cf853a923b 0x14ee0c680088363)))) (q (q (q (w 0x16ac0f383cf0ab1 0x24864a88d1e879f 0x14a4676891f1031 0x14ee278818d0a76) (w 0x12b248fca71175d 0x13c466a49278b86 0x254620b83949263 0x26aa137c26f06cd)) (q (w 0xd3408286410b06 0x9be1a1826e8b07 0x30606082470065 0xa4a123c6570e15) (w 0x24c1fd46418476 0x264e2438df88127 0x2e0a4cdcc530575 0xa6c1ae499f84da))) (q (q (w 0x97c429858d0b62 0xaea12fc27904e2 0x150c658429b9136 0x13f40bf89cb06bb) (w 0x3f41f54543864e 0x14c40b943eb9412 0x1c1427245319756 0x214c21e878c89cb)) (q (w 0xe7c5b7443d835e 0x13f421b45b180de 0x1c160358a24886f 0x205468684011ab1) (w 0x16c426e84d70806 0x241c6868a190886 0x2e1a200c9330afe 0x241c0cd489b80d6)))))) (q (q (q (q (q (w 0x9dc1b4419b9266 0x14bc2b949cb8606 0x16240d3854b0a9a 0x2c5c2df81ff0732) (w 0x15ce1ec828300ea 0x16261a483eb07cd 0x1f124e6cba10a25 0x211409c47c581c6)) (q (w 0xee43f749d98942 0x15e42bd85b693b7 0x27e623a8b508af3 0x27ee07080d90c75) (w 0x16ca290c56b0a41 0x175448445b38c72 0x28162458c0c9407 0x12aa038c28300e1))) (q (q (w 0x2dc415f49db93b6 0x18e2517c6111447 0x269a529c81b14ea 0x71c4c549a78b4a) (w 0x296e17f8a149317 0x298e17f80470fc5 0x299e2b885e311c1 0x1a5a534c5830fb9)) (q (w 0x8d421446978c6e 0x13e4397423589e2 0x36ba14dc3210536 0x144c38b8665144e) (w 0x1dc50f87e28853 0x287e2c187e28e5f 0x24cc1b1895f12c5 0xcfc38b870b0d8e)))) (q (q (q (w 0x51c26b86e492bf 0x1ffc30a88c10916 0xd9c22085b11b0a 0x241c4e983290d1e) (w 0x16a418182f50d8e 0x1c5c385870f0e22 0x11ac28988930822 0x203a17ac2810c6a)) (q (w 0x1c34385895f0972 0x215427e846b0a26 0x236417a87c1103e 0x110609088a111ca) (w 0x11043e0881f0009 0x236447288a105ea 0x283c4bd870a8883 0x281c0e78557076e))) (q (q (w 0x12e633b85a50d12 0x26842e085f107ad 0x12e4392875f0c36 0x6bc31a86770b52) (w 0x21b416288148973 0x1c3438583db0e3e 0x7fc50781cf00de 0x12e455a8689140e)) (q (w 0x23944508855035e 0xf6e4be886c858b 0x20ec220829b1105 0x97c178843a8537) (w 0x28fc38f89330886 0x228438b870d0e16 0xa0c3bc826d11ca 0x1442a82c50a26))))) (q (q (q (q (w 0x220c23588d90536 0x299c2ba883b0882 0x21b212fc8b5119e 0x18ac5dc829b943e) (w 0x51c1dd8108858b 0x135c3728953028a 0x1f8a084c4890bde 0x239445081090b12)) (q (w 0x110c49989070242 0x274c19485b1102a 0x1c2c38787110e3e 0xb0c47288a10e1a) (w 0x10020a2c46b0a26 0x1a8436f87230e26 0x240a0a3c6990d3e 0x32b438b86af04fa))) (q (q (w 0xa640a38a0f10a6 0x1f040a2886d028f 0x2284467862b0a86 0x236442a800511ca) (w 0x91e1238512828b 0x20ec53382c50289 0x3920a2c25f116a 0x28fc38f8cad0362)) (q (w 0x40c07e85c50b82 0x32144ff87170e1a 0xbf46a640e58a26 0x281c1b483390332) (w 0x1a240d7836703fe 0x27520ccc6c704de 0x19645ae41b19566 0x361429a81fe84bf)))) (q (q (q (w 0x1a14235828116de 0x214a13ec3290dbe 0xb1617f836912b6 0x104217ec2f50f51) (w 0x217a200c7b905fe 0x1df221dc78f188e 0x1e3c3ca879905ea 0x21a417a87aa8883)) (q (w 0xa0421d8c4710ca 0x10ee0038441000e 0x34aa25cc5e10289 0x1c943af85359342) (w 0x127465f8ba88a87 0x19de16082bb0bb2 0x12842ec8c6f0579 0x19dc19586090936))) (q (q (w 0x299c2f180a50cef 0x29fa34fc1450972 0xa8c5a182d103ca 0xcfc4124723800a) (w 0x32c42178a2e901f 0x260c25085d10bb2 0x203a449c4fd065a 0x299c19a87230876)) (q (w 0x209407d837c8e47 0x11043c1437d8876 0x1143364903800e 0x1dc036846b104a) (w 0x20b21bec90306fa 0x27321bec37d0876 0x1c4c502843b8c76 0x19435e86c5120e)))))))) (q (q (q (q (q (q (q (w 0xa04618836700d6 0x221c41687b30f1e 0x16422049039162 0x1dc1408c308883) (w 0x9d42d944418882 0x241c1b38363140a 0x1b438b870b0d8e 0x11ac214851300ce)) (q (w 0x20dc41487a70f06 0xdf415189030882 0x299c00288930e46 0x18c6c8813c84eb) (w 0x1bdc36f827d1bd6 0xdf623584a7190a 0x3a409c806313a9 0x34221bec46b06fa))) (q (q (w 0x176462f83951c4e 0x364409b4429901a 0x34dc1cb898701d2 0x21342148865067e) (w 0xe64243846b06fa 0x260c352889302a6 0x54e14084fd0942 0xdf617f878d1231)) (q (w 0x1e82214c6770bc5 0x6bc55d82f501ca 0x1004235812100b2 0x213442882fc81cb) (w 0x48402c815301ca 0x54e02387c881cb 0x31cc62e42f585fe 0x346c3b342fd827a)))) (q (q (q (w 0x10063d3817d0f92 0x100421b82f102a5 0xbd43d389830ba2 0x9d421480e51046) (w 0x3960a284b90d3e 0xd1469b83870a85 0x22c409080590faa 0x211c14088ad035e)) (q (w 0x9d421480e5105a 0x3960a284b90d3e 0x32b45468069146d 0xb5c2c48297039e) (w 0x1fbc074810905a6 0x24cc22183290f8a 0x1a2451f871f120e 0x1c5c386870b0e22))) (q (q (w 0x21fc438846b0a26 0x28da034c8590242 0x14d447d8cad0952 0x110c3e287ef14ba) (w 0x28fc38f89071266 0x1c5c386870b0d12 0x21c403483350a26 0x6bc090846b10fe)) (q (w 0x1a643f8871028e 0x10dc178878d152d 0x426235858312d2 0x5b407489471331) (w 0x216462f86ff1a12 0x121c24783990212 0x1a9425085d10bb2 0x1a43d684fd1306))))) (q (q (q (q (w 0x209c214884110f6 0x3940a2862110ea 0xcd4479885880d3 0x20544d080e901f6) (w 0x1c7c483893315d6 0x1c34385839b073e 0x1dc2898c8f13aa 0x11ac03480050f12)) (q (w 0x21d4438887b10fe 0x5145338621104e 0x1a60a285e101ca 0x394034894f10f1) (w 0x39661a8069828a 0x42603484a30469 0xb440f283191309 0xa8c40e8c31066a))) (q (q (w 0x1af432b87e2828b 0x24744b0886d06ce 0x42431188830502 0x29403480e51076) (w 0x1a653380690a16 0x4262f883470c35 0x286a0a3c46b0af1 0x2bfc46a41538602)) (q (w 0x8d6046813882db 0xbc44c2830110a1 0xe1e61a88e484eb 0x2da0a9c34502a5) (w 0x18743af86c704ea 0x15ec312887f068a 0x23941c388e90bc2 0x15f213ac8690fbe)))) (q (q (q (w 0x1cc40a343878e3e 0x1006458846b0a26 0x1baa1e2c3c511b9 0x2b5c2468c011272) (w 0x9d44658401078a 0x237a13ac869117e 0x244430243c583a2 0x10a626f8b3c8803)) (q (w 0x3841e28acb0595 0x7aa21bc29901b2 0x17e2a9855100be 0x176a220c48f168d) (w 0x1e72254c1a3034a 0x238225cc6230a76 0x13c46af8c35000a 0x30d425e88c28a77))) (q (q (w 0x684187453b8a76 0x149a187c52f0ab2 0x48425c45278a0a 0x34ea25cc53b186a) (w 0x6400e84170722 0x120a20bc47d090a 0x24281841719da 0x188c2788cd90a4a)) (q (w 0x13d42ca4009831a 0x63400485270882 0x132c28340098c46 0x187220bc4b50966) (w 0x9409444418b4e 0x13142804025825a 0x126223ec4a1093a 0xc2c70c448389de)))))) (q (q (q (q (q (w 0x12be2ec84ae890b 0x131619f85e91101 0x11a265c46f0ae5 0x156c2a444f585fe) (w 0x149e4d385588a4b 0x1b9a29dc4df1629 0x110c2538a090912 0x24543858591120e)) (q (w 0x150e23585e91432 0x7fa2b9c301008d 0x9fe13f807506be 0x61c1afc31306fd) (w 0x165614c89208b13 0x15522d9c0cb105d 0x1562311c1a1034a 0x36f233bc1a50342))) (q (q (w 0x17e4415880d0ab6 0x87e0d2819f043e 0x1c5234fc02d1795 0x5c008801b12aa) (w 0x158c10f86ec8dd7 0x5c008801b1022 0x1cc65a287ec8e47 0x6c37f85e30e46)) (q (w 0x1c62391c0170022 0x5c008801b15fe 0xb1465d87a48f1b 0x20442b186ed0502) (w 0xa642f1878d0dde 0x4400b8b450e66 0x2b42162c6eb0036 0x88c0d087a59bae)))) (q (q (q (w 0x1c8c16288208f8b 0x5c008801b0dfe 0x1c8e1808360858b 0x5c6d285631339) (w 0x380a3f7c1a50342 0x88c0d281a10ac2 0x156c6d38ad0902b 0x208440a80e510d3)) (q (w 0x20443f786ed043e 0xb144028b450e66 0x88c0d281a1103a 0x4400d86ff0f02) (w 0x5c401421f802e 0x1f1a162c1a50342 0xa0426247c7868a 0x33ec63384b29007))) (q (q (w 0x2a9240ac48d022a 0x11ac057487189a6 0x14262848bfa815f 0xa0451e8cf306cd) (w 0x6c00888a29127 0x224c37648d5802e 0x154c2ac8563076e 0x68400b80110036)) (q (w 0x224e1ad821f034a 0x1c6444985a50c39 0x6c289870b1266 0x207423580170022) (w 0x29f42fb86229127 0x2e52311c223034a 0x32c399833f0332 0x156c37686ef0502))))) (q (q (q (q (w 0x4400d86230ac6 0xd6c10f8817002e 0x235423584a31022 0x3e407341999126) (w 0x574121802f0192 0xda4097812d1432 0x9f436186610e22 0x1bb437780770502)) (q (w 0x20141628da50ab6 0x4400d88110332 0x1fec0d281a1002e 0x23541ad821f07b2) (w 0xedc51e86ec805f 0x20442a986770ac6 0x24cc4e9861d0b4a 0x1c6c289870b0e1e))) (q (q (w 0x11ac0d281a10dd6 0x1c5440e8d79066a 0x66600d80170022 0x2014408896d0cd9) (w 0x1c540d580e90332 0x68400b80110036 0x204c2ac419988d6 0x11ac0d281a10357)) (q (w 0x1b9c408858d058b 0x12241db83b90e5a 0x129c2558a090e3e 0x188e40b87fb13b6) (w 0x207233bc9071a89 0x68400b80691b4a 0xb12375c4a3034a 0x162c29b871f0e5a)))) (q (q (q (w 0xe7c40886eb1042 0x12ac31185c7076e 0xf642998677094e 0xb143c6880c858b) (w 0x5c008801b1146 0x6543e280e4858b 0xc344444195903a 0x3554399801f0957)) (q (w 0x1bb40cf81a3057a 0x1bbc00d80170022 0x4400d87c50fde 0x1e0407484a3002e) (w 0x3ec40881951042 0xbc3fa8199058a 0x4400d88a307b2 0x1a5c143401f802e))) (q (q (w 0x6663c6881c832b 0x98c20484c71a8d 0x6644a7848d0952 0x6c00f8709103a) (w 0xf6411480170022 0x2fc200fc02f0fea 0x135461f402f868e 0x1c7c2e489e08333)) (q (w 0x23520dbc1b7131a 0x158438c42298bc6 0x6c46a801f1002 0x7e11480170022) (w 0x2022114c28117d5 0x1282131c01f159a 0x684701428789e6 0xafa162c223034a))))))) (q (q (q (q (q (q (w 0x22040cf81a305e2 0x20ac3f687c70bd2 0x6c13186ff0502 0x20820d1c0170022) (w 0x158c37681a3186a 0x202443486ef058a 0x6840d28223003e 0x7e00b80110036)) (q (w 0x1c620d0c5051999 0x5c008801b003e 0x68e1428368803f 0x228a0d2c4f312f1) (w 0x5c00d8011003e 0x5e09f816e8023 0xaea00fc18b0279 0x2772111c2a31492))) (q (q (w 0xe5424e42638ace 0x362a162c0110722 0x12a6553830b036a 0x345c2a5824115cd) (w 0x152e45289748483 0x15642a881e10ae9 0x176c268801c8b93 0xbb2311c52f0796)) (q (w 0x1332176cd030922 0x122439c46778b4e 0x1bae06c86308d2f 0x1814376c9451715) (w 0x2c1416046ef860e 0x244454788528dff 0x6bc6e14709931a 0x313c2ee471b81b2)))) (q (q (q (w 0x128449685d1085e 0x29940ff442f8936 0xc5603b83148bbb 0x1ce626f8c1d0a1d) (w 0x12823c0c299123d 0xa2c189478d807a 0xc4e14085088517 0x11b62368a9f1559)) (q (w 0x1f1601a8b2f0f19 0x1a6a391c2810e45 0xf424e445f88be 0x113c15047c7891a) (w 0x123420684b30986 0x114422a84b4889f 0x19c024812c896b 0x9966ff82648093))) (q (q (w 0x1fb603b8a651519 0x1fbe27d84eb0025 0xada3fac3cb15a9 0x5423fdc0df061a) (w 0x124424e41518992 0x201617d83c49003 0x1492404c41b0745 0x13ac24d45258a5e)) (q (w 0x20461908cf0901b 0x204e14c80df142d 0xd8c35e89331991 0x311240bc307067e) (w 0x238c677883d0502 0x21a661a8345020a 0x126c24e851d1981 0xa1c3f4827e9103))))) (q (q (q (q (w 0x20f404280370ef6 0x1f0c1cc837c84ff 0x4f428e81810942 0x27c442b81af04fe) (w 0x9fe61a883d0f8a 0x17642488c5f0729 0x48410f827f1836 0x236c2f088b706b6)) (q (w 0x2bfc41e8281186a 0x238c61a834519de 0x9fe61a886910de 0x14664e08b5f0a31) (w 0x9fc434c94d11c5 0x235657f88e29127 0x250c2f048df91b6 0xcfc14c8a169207))) (q (q (w 0xa0409a88de9233 0x33bc47148df8532 0x2d6248fcc35123b 0x31cc09e849b006e) (w 0x24860c084f3050e 0x248441e87e911bd 0x30d4410833f123e 0x2ffc0e789a291bf)) (q (w 0x4e428e80630936 0x231248fc5e1026e 0xa0448f81151126 0x21bc3f28345107a) (w 0x2052449cc3511be 0x9fc46281150a32 0x1f944498cef12e2 0x30d446f886f0bc2)))) (q (q (q (w 0x25e413f88c48a33 0x36ec09e851d0fca 0x215c2f089711986 0xaf213fcc350a32) (w 0xfbc0688893960a 0x4dc639813d0722 0x237e24d849d0a3a 0xaf46398c6f1895)) (q (w 0x1764248839514ae 0x12fc44048df91be 0x178c3e2c8df0f8a 0x215c13f88818bc2) (w 0x240c61a88210a32 0x139c24d427f8a16 0x12ca249c4930a33 0x103c28048df821e))) (q (q (w 0xefc009491f880a 0x2b34420492d97ea 0x5cc18d87a2928f 0x2ce43b48763050e) (w 0x17fc50e82f1060e 0x1d5c3ad89110652 0xa1e426858b108e 0x21c218dcb4b0f95)) (q (w 0xc6c3ab82871222 0xc6e4a3884d0bd2 0x1cb23adc3af1995 0x2bfc42744018802) (w 0x212465280688ec7 0x21c60c589048f47 0x208c3b4808b003d 0x2c5200fc281050a)))))) (q (q (q (q (q (w 0x4f4042876908de 0x21342c58847003e 0x7e3b1827f09a6 0x1da459c84011439) (w 0x162c00f818b0302 0x134c13f8763109a 0x2a9200fc947108e 0x10062f488f7126a)) (q (w 0x178c00f8561109d 0xc6c13f401f994a 0x2c7a00fc01f0ec6 0x30ec50d431b860e) (w 0x44c0878732928f 0x134c4a6828692a7 0x20fc3e588f70802 0x187c42b85e916c2))) (q (q (w 0x7c2f086251082 0x7e4278763109a 0x24440558da91671 0x17a41a288f50eae) (w 0x1894420861f10ae 0x7c3b1884d0bc2 0x174399401f8f96 0xa1e2ea849104ca)) (q (w 0x17402d83290355 0x129c2c587330dee 0x215c24385d50922 0x211c0728c1b08d6) (w 0x3a442685e30ac2 0x212c4a9884919de 0x32bc69a41ab803e 0x156c297828704ca)))) (q (q (q (w 0x2d844a981ab190e 0x842a141ab99de 0x210c42880e90356 0x134c67780e510ae) (w 0x7c4258561108e 0x39642485e30ab6 0xa1e1a686590a21 0x39408a883f0f96)) (q (w 0x211c23580e909a6 0x7c42585e30ac2 0x5f41f4809c81cb 0x1bcc3d4871f1222) (w 0x210c2a184a709be 0x1da42c5802110a2 0xe6442b858b0dba 0x12843d184871092))) (q (q (w 0x211c072849b12f2 0x178c2ad8561109a 0x212c67788230356 0x7e42780e9003e) (w 0x396423894d109d 0x1a20d5ccef109d 0x3941ec81ab0ec6 0x11ac42d43e990ae)) (q (w 0xc545b489d68a87 0x123461480e48e67 0xfa442481ab1046 0x20fc1a2825e8ec7) (w 0x3a408a87cb0936 0x123442b894f1082 0xfa442487630f0a 0x32d41c2897884bf))))) (q (q (q (q (w 0x212442b848d04be 0x97e42b85af07d2 0x24cc5528ca31099 0xe16386870b1222) (w 0xfa612f85e91432 0x21341cf806d07c9 0x110c4e98ca315d6 0x1c2c38789071266)) (q (w 0x11ac2f488511086 0x97c1f484d509b6 0x97c2f483848b5f 0x1d8e2358a42870b) (w 0x2ada072c0e510a9 0xe1428847698732 0x394235848d14f2 0x7c6aa40e590aa))) (q (q (w 0x16bc289401f8f52 0xfa426f801f0f0a 0x213c2b0884708d6 0x97c07288490bc6) (w 0x1e6c47a401f90aa 0xe1613c85be81cb 0xa2e578828b1605 0x215400f8acd1095)) (q (w 0x113c06885da803f 0x123424d849d098e 0xffc28a40d18a5e 0x34600780d087d3) (w 0xffe03680670ffd 0x98a227c33f0c31 0x98e65783a90baa 0xf522d7c4491999)))) (q (q (q (w 0x21523c2c40f0a06 0x24b41f8479b84be 0x31923d1ccdb0752 0xd3442d47a9811a) (w 0x210e1e884b2907f 0x211e155811705a9 0x35cc4ba830506a1 0x17a430d84cd04b2)) (q (w 0x2f4a35cc6b10d72 0x244c50c484b8766 0x1c7c4888a46909b 0x214613485ac909f) (w 0x2a4a375c0e10dd5 0x316a172c2e50476 0xfb665a84b307da 0x21243c880df0f69))) (q (q (w 0xa601483a08967 0x3c607580f11b95 0x79410b826905b1 0x124460c85da842f) (w 0xafa16cc2a30a5e 0x9260e285470492 0xa8c29781e50456 0x72424c2d90036)) (q (w 0x126a4a9c9f30be6 0xf4c2ed89531892 0x8ac10b811701a6 0x15542a984510492) (w 0x5400d82d91092 0xe4216cc2a30a5e 0x71c424c5491502 0x154c2a881e90726))))))))) (q (q (q (q (q (q (q (q (w 0x154600882d90a5e 0x212642481c70589 0x155402e82170bed 0xa8c297884903d2) (w 0x85e2a8801105b2 0x371216cc3d11acd 0x15461518e211b9e 0x1e7441d872f1169)) (q (w 0xedc2af855b0aba 0x85c008854f0aa2 0x153e10b855b1186 0x262c26384330025) (w 0x13ec0a744c79096 0x188c26883af093e 0xe4c08b8d0305da 0xf2c24685db098e))) (q (q (w 0xa8c297854f07a2 0x115442842ed8022 0x8ac592830e898f 0xa8c4bb8a5705d2) (w 0x14bc54e82ed0022 0xd4c5248a4085d3 0x22d403b81448a9f 0x157c41d82810aba)) (q (w 0x18620a2c2170ab6 0x51447685e9132a 0x153c441883b0502 0x442af833504d2) (w 0x14bc0f485590b4a 0xb4410b855b05da 0x156c3ce81e90546 0x44458c4145842e)))) (q (q (q (w 0x5161518145042f 0xba40a28e210589 0x9a654289d0828b 0xba644d81d30ffd) (w 0x71c15d82a70589 0x75416542ed8582 0x96426641d58592 0x13bc40c425991ea)) (q (w 0x157c1b5455189ce 0x176e0be809c86d7 0x237a2fbc61f1261 0xd542a74495892a) (w 0x16be22585ae8a9f 0x282222fc3b908bd 0x3646e146239a1a 0xfae68683ea8e5f))) (q (q (w 0x276a21ec98d0879 0x15fc35c484b9a1a 0x14d62be85348d73 0x1a4a265c1f10995) (w 0x4c16248df9b3e 0x254e10e8b209263 0xe4c1ca814b0e29 0x2d2c4b280b68297)) (q (w 0x1c5647b87dc8727 0xb424aac9df11a5 0x2f3c0fc495b86a6 0x24fe186893e83f3) (w 0x1ca608781130e51 0x257e19f8bd1089d 0x1a3a4b2c0fb18f9 0x2ff405b496987fe))))) (q (q (q (q (w 0x8941494971868a 0x20241f0497b8442 0x247441e43e187c6 0x261614289f49013) (w 0x261e13f8bcd0f3d 0x297c35e89d10fc9 0x261e40489870502 0x120e15084831b0d)) (q (w 0x261e28589871205 0x2c740d380e90bb9 0x1dc4c3886f13e2 0x22dc404827f0f3e) (w 0x17943f2498b86b6 0x13cc3318979118a 0x37c69187c30d0e 0x1dc140898b10ae))) (q (q (w 0x202446d827f0f3e 0x26562858903116e 0xa0413f80270f3d 0x262c12f40279012) (w 0x202445b8281004e 0x2654285890311b6 0x97e0a288e2804f 0x262e4c3886f004e)) (q (w 0x1f94134c0f504d1 0x22dc13f879f00ee 0x202428589030502 0x3a465a8482932b) (w 0x1f0c24980df024a 0x2744360865f034a 0x2654462848d0fca 0x22dc03b898b10ae)))) (q (q (q (w 0x240c140827f0f3e 0x21a4404850b004e 0x123c273896e804f 0x120e6618dba84ff) (w 0x196c33287170335 0x1ace04686b28927 0x2b940b0c10d02c1 0x247447647c390de)) (q (w 0xb9c4a9822a9013 0xa9c31e897714ae 0x160c3f242e78922 0x12741f78b048c7b) (w 0xaec16085d90bc6 0x178409b813906ee 0x21a458243ef91da 0xaec16085d90bc6))) (q (q (w 0x215e47685e106ee 0x1c1a0b0c16110dd 0x21a636689b118e6 0x1fac2ec8afb0e0d) (w 0x31cc4718aff0ffa 0x21a643488ed027a 0x1c1a42bc80910ae 0x1512481c08500f2)) (q (w 0x39a1d3c3a707ea 0x43c38340e78876 0x176463c43f58226 0x253457f843b9836) (w 0x146624785188e0f 0x2476468802711d9 0x21a455484830279 0x32a436686b28907)))))) (q (q (q (q (q (w 0x25dc48146b38272 0x331c1b1877b05e2 0x25dc0b482e690d3 0x5a437f42e799d2) (w 0x23144bc85e3091a 0xb9c48181930cae 0xcf447688690d7a 0x2474285882106b6)) (q (w 0x20f43f286b30906 0xb9e1f788850272 0xfbe6618dbb0271 0xa8c09c825f0ff9) (w 0x1acc1f782e710de 0x109c4bd80be84bf 0x254c199847d016a 0x5a448f88570326))) (q (q (w 0x295c5ef80390f1a 0x44471082bb057a 0x1f0c0b082a3021a 0x4c448e850b10de) (w 0x12ba0b0c48304be 0x2d4261823b0902 0x254c48f8bf30666 0xaf40b482a50326)) (q (w 0x10b401e803b193a 0x123408983f50756 0x24742858979156e 0xf6241825f0262) (w 0xf4595870711c5 0x584161825f11da 0x12fa01ec80910ae 0xb5205acafb006a)))) (q (q (q (w 0x288c65841618546 0x126c4c785d10bb2 0x14d211dc4fd065a 0x1c2c12fc71f1266) (w 0x1c1409742e78e1a 0x2d4c3e5432d8252 0xce42108d608667 0x6244df43ab85ee)) (q (w 0x1e6c140833287df 0xfd61e48c428667 0x2f8c19686d10051 0x2102014c1d31546) (w 0x364a00fc333003e 0x6645bb43338732 0xee45ed44218b16 0x6ac00f8822885b))) (q (q (w 0x6ae1a289fc803f 0x166223ec48d1835 0xc1618282771882 0x1af436287130335) (w 0x10a618384288337 0x120618384df12ad 0x144a241c5f9062d 0xcfc1b144af8e22)) (q (w 0x151421989dc8b33 0xe162c983848caf 0x16dc2de82330329 0x7e00f88548467) (w 0x744357868903f1 0x1ace524801e83f3 0x28ca190c321003d 0x32432946d1883e))))) (q (q (q (q (w 0x80c34182c91ad6 0x1af435f86c1121a 0xd9c14c833f0502 0xa0414c81351116) (w 0x2302329c8bf067e 0x1af42d389331342 0xbcc32983671652 0x222c14c833b026a)) (q (w 0x230219dc33f0502 0x24344e281d10212 0x24cc220888b1342 0xcfc14083670d7a) (w 0x171414f88de8ca7 0x268422086b10ca6 0x163c2c6888b117e 0xa041b386bd1266))) (q (q (w 0x2c04471429f867e 0x208411182a306aa 0x18f4462444190de 0x18f631e84408ca7) (w 0x234431e88d50195 0x1e7c22088ed130e 0xb12220c03d107a 0x44c421463d9086)) (q (w 0x4c60988c548e0b 0x270a3cdc6251979 0x305c5db47c38bd2 0x24fc0798df68f97) (w 0x1ecc3ea897f01be 0x1ff614c8187031e 0x17ec404c8eb0941 0x327455b482189a6)))) (q (q (q (w 0x300415582c49047 0x12345f38235134a 0x45c1624841822a 0x43416248558232) (w 0x6861df81a090af 0x146028804f05ad 0x2f72434cc0f003d 0x1344177849f0e02)) (q (w 0xe520b8c1710ba2 0xbbe24d8ce90f1a 0x1346248811d1b5d 0x1392380c03d0f3d) (w 0x1ad41a844e58dae 0x168c292488b8d16 0x168e2ad852f0a4b 0x129415848bf8392))) (q (q (w 0x1d7c3ac8a3f0dea 0x10cc63f44a5899a 0x14bc54a89eb0766 0x187c45c48d58ab6) (w 0x2d4c3bf48df800a 0x1d863c1876111d7 0x2dba481c02711a1 0xe7c07081b70db6)) (q (w 0x260c3d541b780da 0x17943e6495781be 0x179641280770cca 0x17943928ab30a6d) (w 0x286a2f2c8650b16 0x1f345a683450bd2 0x17e42f28861034a 0x1eaa2f2c8650b16))))))) (q (q (q (q (q (q (w 0x179426984f30dde 0x1796432858b104a 0x2b0c5188af50b71 0x1d3434489d30652) (w 0xbc405587510e96 0x1b743b581850a62 0x209427984a10732 0x16e61ec88650b16)) (q (w 0x1eac05589451571 0x2db22dcc5b9169a 0x1bbe0d7871f1042 0x2a346f7804d1479) (w 0x6bc03b86810db6 0x25ee55889749043 0xb12410c6ef1041 0x342a4bfcca519d2))) (q (q (w 0x25fc24d83c1091e 0x281417443c189e6 0x245e2f58916930f 0x262e0bf8cbb0c51) (w 0x1bfc4c7c4f5003d 0x21bc4a78c8110b2 0x24444c587ab177e 0x4f426985110e1a)) (q (w 0x52c3e68afb0936 0x21940088113021e 0x217c431846b15fe 0x12342f085e3129a) (w 0x11f46848ab68297 0x52c3e6c94d15fe 0x12746d18c1a8297 0x2db4386850c9317)))) (q (q (q (w 0x1dac0428394932b 0x5fc36e813d18e6 0x137c25087ab0732 0x11ac2f4891509a6) (w 0x5a43c643958922 0x1c1c15e82bb15de 0x20ac214801f0f56 0x262c2ec839510b2)) (q (w 0x2184034886f0b16 0x2bfc43280110296 0x217c4318cef104a 0x1dc4ea414b929a) (w 0x17a448a84d31566 0x2194034886f0b16 0xe5642f882508d6 0x2f0c3b5c5e91139))) (q (q (w 0xe54430885f10ca 0x2534431814b0f0e 0x4ba3d5caff19de 0x9f400f866112ae) (w 0x21bc31088590196 0xe54430848d0f56 0x1dc57f88650bc2 0x52c3c38cef104a)) (q (w 0x52e431894d10be 0x16e21cac4470999 0x253442f85e50a56 0x20ac00f82810bd2) (w 0x20942f0862510b2 0x52c61a886f19de 0x1e1a223caff10ca 0x20ac00f84470f8a))))) (q (q (q (q (w 0x178c437862510b2 0x20940a58c350bc2 0x33bc0088aff10ca 0x178c3e288ea8297) (w 0x1e0c14080110bc2 0x442f085e30f8a 0x2b342f187c50f12 0x111e67780110bc2)) (q (w 0x222418689210f59 0x178431288270f12 0x4dc49b813c8b73 0xca450e87670316) (w 0x253441686330e9a 0x16e441583010f06 0x52c0088447003e 0x2d4c3ed444799de))) (q (q (w 0x2b3443d828115fe 0x33bc57f84471066 0x1b1c05b87c8888f 0x18cc41583010ea2) (w 0x11fc1fa40b78602 0x17a40a987c887eb 0xc041c987da88ff 0x2b3443d40b7816e)) (q (w 0xfd22f2c0b70b73 0x37bc03b88750ac2 0x1db404e82c5007e 0xbec377868100e2) (w 0x6bc2c5888905e2 0x13cc674887f0bca 0x2bfc6778447016e 0x1a0438f880887eb)))) (q (q (q (w 0xfd40c2876d00e2 0x6bc2c580b709e6 0x2bfc67784470bca 0x2b3441343f5959a) (w 0x33bc57f80b707ea 0x13cc3c68c78816f 0x2dc00f82a313e2 0x2de677814b15fe)) (q (w 0x36bc00687c70239 0x1fac15189f118f2 0x111c0908cef15fe 0x209a1fac14b129a) (w 0x162c2f0862508fe 0x2fdc47a447f9066 0xa0455c86bd1266 0x2224456879b10f6))) (q (q (w 0x1eb22f2c01f061a 0x1ee43d9882b0f36 0x1eb22f2c01f0bca 0x15da3cdc7b91056) (w 0x15de18680df0502 0xc342bb888910f5 0x11fc2f28acd0f36 0x2dc2238cef15fe)) (q (w 0x9a05bc3f5003e 0x2de05b83f5986a 0x111e2ce84d30e11 0x88c1aac3551601) (w 0x11fe15180110447 0x18f22bbc94d00d1 0x4543e645e590aa 0xaac57c463d8296)))))) (q (q (q (q (q (w 0x22b22f2c8550bca 0x20ac1808b8b111e 0x12be13e84ae8e13 0x236c45b846b00ee) (w 0x174466f47098e12 0x2e2c24f85bf05e2 0x1b0c1cc873709fa 0x9f4510819d0966)) (q (w 0x22ec23580770452 0x1c2400288a91712 0x102a0cec01f0502 0x117c373427d885a) (w 0x48e06c812307fe 0xd9c52a873f03fd 0x6bc35f86811716 0x20ac45b43ff8502))) (q (q (w 0x1dc399445f915a 0x126c26989148e13 0x1234416846b0bd2 0x20cc41e858b129a) (w 0x28d417a801e8e67 0x17943e3849b0c12 0x17842f188270f4e 0x1ccc4a7848d1976)) (q (w 0xbd60a58cef15fe 0x270465a81550935 0x2652399c0b7091a 0x11ac4f8801f035e) (w 0x1f1c24d878f09a6 0x1e542c5894d091a 0x1e244c7877c8e7f 0x1f1c4a78cbb13e2)))) (q (q (q (w 0x45442a873f0f3e 0xbd40a58aff0e66 0x7a39fc63d0efe 0x1f1c4f8477f8196) (w 0x32ec27a87b28f37 0x30dc43a87d508be 0x215439f879b003e 0x2bfc4a6814b0e66)) (q (w 0xa8c11147ab85ea 0x1f1654488b68447 0x22da3e6c3811159 0x1346b14809986e) (w 0x1d1c3f685dd049e 0x1360d7846b00ee 0x16bc1c484571999 0x60c3f78ab70796))) (q (q (w 0x1ecc3b7848d0936 0x3a42518275009a 0xc2c0d7858b13c6 0x2024444830d05f6) (w 0xbd439f894d129e 0x21543d58223003e 0x1f34008814b0e66 0x1cfc39980e9129a)) (q (w 0xc5217acaff05ea 0x11ac3ed831581ea 0x2bfc17a88bb115a 0x15f40cc827c8e67) (w 0x1a1c38f89110dc2 0x18e433e8d5b0d02 0x66603b80ef01f2 0xf7c0cc82751041))))) (q (q (q (q (w 0x6dc2358aff0bf2 0x222417d81af0b16 0xbec185804c8333 0x23f42be404d9112) (w 0x6bc0cc804d0af2 0xc543f2404d88d6 0x25cc0b841998142 0xc9c27e8891071a)) (q (w 0x21dc46284b30c42 0x484156819902e3 0x13403b846b185e 0xbd4090819d0e66) (w 0x13657f8cef055a 0x27c16280cf0cd5 0x60c0b9816f013a 0x19543908d928333))) (q (q (w 0x134c55289150e96 0x3643ff803f0332 0x666364858b01c2 0x1a8c38684210a25) (w 0x2ac434a81af0406 0xc2c17d858b0bd2 0x2ac434781991112 0xc343b787b30bd2)) (q (w 0x278c178830b05f6 0x28445b858b1112 0x21d445888871152 0x67439981af009a) (w 0x52c67780110242 0x13657f82ad05ea 0x2bf45308b411129 0x5fc6e8813d010a)))) (q (q (q (w 0x62455041999aaa 0x1dbc10b82c500ae 0x247c2808427086a 0x1764248848f0c5a) (w 0x1c3424e84a11b92 0x180c5b683350732 0x1ecc18684df079a 0x17a42c581af0332)) (q (w 0x15e3c7894f116e 0x15c43a806908bd 0x1f5a02bc8ad1152 0xe646f34199808e) (w 0xffc2508cb10e3e 0x1ed44c184fd0ba2 0x21dc0cc82f105fe 0x1dea0ccc06904ea))) (q (q (w 0x18c03a813d02fa 0x10420cec46b095e 0x20ac3cf819d0fd2 0x128438f8332833b) (w 0x2cf428984d30e1a 0x2143a1427588d6 0x1db40be8137027a 0x1bbc39685bf0506)) (q (w 0x162c13a830d0f5a 0x6640ce8789110a 0xbd402b846b035e 0x13457f8cef016e) (w 0x21416241998296 0x4dc09e8c73021a 0x6c213ac17d033b 0x1dd403a846d09a6)))))))) (q (q (q (q (q (q (w 0xc0424087b904ea 0x22ec140806911b6 0x11ac0cc879510f6 0x2dc17a804d00ae) (w 0x66657f8cef0296 0x1cb413a8b1b0b7d 0x222418686ef0f6a 0x1e444a788c50b16)) (q (w 0x9c42d389748363 0x16fc2db84db09aa 0x1c34396850d028e 0xc2c2c5846b0dde) (w 0x37620a3c88905f6 0x136c26a86b10b4e 0x17a455889150d26 0x1640a3427d88d6))) (q (q (w 0xc9e2358b74828f 0x2cfc0cec1890339 0xc9e23583270b7e 0x16c41a783eb0d1d) (w 0x24cc4e983490a6a 0x1c2c387871f120e 0xc9c2c785130e1a 0x1640a388e90f3e)) (q (w 0x51e23581b1035e 0x222418582fb04f9 0x1643f287df0b16 0x11ac0d88069028e) (w 0x162c29d414780ae 0xbd402681468363 0x2bfc677814b016e 0x264c24e41478332)))) (q (q (q (w 0x1c2c1cc8d55120e 0xd5c3dc851313aa 0x9f63ca846b00ea 0x1e5413e819d0ee9) (w 0x22ec03488db1176 0x13402b8199028e 0x2dc0a58cef15fe 0x20ba026c94d05ea)) (q (w 0xbf425040578aee 0x137c3d3817f19d2 0x51e2f4891509a6 0x1d9c2cd8d011439) (w 0x10a418087a704ea 0x11ac2c58147104e 0x144c4898632828f 0x110c575419988d6))) (q (q (w 0x24542cb84d5120e 0x20dc28985e90e16 0x20bc235858b1052 0x20b40a38783036e) (w 0x20f42c5814b129a 0x13441982f500ae 0xc5a026ccef15fe 0x444a680690446)) (q (w 0x20f44fb819880af 0x20cc4a68069105a 0xbba0a3c2a3105e 0xaec2f083170c12) (w 0x32c3c8821713e2 0x4402b82230546 0xbd4026801f028e 0x2dc0a58cef15fe))))) (q (q (q (q (w 0x1c7c48889ee809b 0xd6c18b40578b16 0x11fc43c41478bf2 0x15dc4684147828e) (w 0x17920a3c8b9028e 0x51c24685e30f36 0x2c242698afc828f 0x4f4141846f0132)) (q (w 0x35fc13a8c730ee6 0x17a445588310f6e 0xb4c074884a8333 0x12742ec88f5066a) (w 0x1c846c98399073e 0x18cc37987570e96 0x21e40cc830d00ae 0x1a4481882b0b16))) (q (q (w 0x6bc465863d1172 0x231c0a3801f1062 0x33bc0a5894d1156 0x66602680b715fe) (w 0x60c1bd833511e9 0x3504038826d0ee6 0x6bc37786810eae 0x21e42c5894d1156)) (q (w 0xc343db82f11056 0x20c40cc87931112 0x33bc0a58147003e 0x2dc57f804d118e) (w 0xbfc06f89ba80e3 0x32ec4a187b7036f 0x234400288b90bc2 0x7c0cc879300e2)))) (q (q (q (w 0x2bfc463814b028e 0x33bc05b804d1062 0x1c63f7849a809b 0xafa05bc6251b61) (w 0x1fd46134147854e 0x31d400f414b89ce 0x13542f589e88333 0x155c21283f88447)) (q (w 0xf2404181e307ee 0x69c1eb427592fe 0x2a9c596427d9342 0xbbe08982c4857f) (w 0x348a17ac75f11ed 0x3a403182c91b02 0x1a9c3408d55027a 0xc3437787b71afe))) (q (q (w 0x20c414c888905e2 0x2adc59542fd8b16 0x1c1c05a8c750272 0x231c2f082fd003e) (w 0x178c2ad8acd0f26 0xbf6677804d0586 0xbf617e894f1205 0x13cc29881850ec1)) (q (w 0x131417883070efa 0x20ac00f8281009a 0x61667787830f2a 0xf043be83070989) (w 0xa040268795030a 0x1e7c57f8cef0f06 0x38ba0c2c789186a 0x17042f785a90b4e)))))) (q (q (q (q (w 0x1c4b1861d0212 0x1c7c35e89330586 0x6143c943278d7e 0x2e9c026418585fa) (w 0xbf418b433385fa 0xa640f9438d8bf2 0x1b1c140836683e7 0xf06418875f073f)) (q (w 0x1c921ebcd3d16e5 0x169c46083d7073e 0x18742e085ef0b52 0x22ac46381090c36) (w 0xb0c00385610ab6 0xf042f1804d1196 0x1bfa1cfc83110f2 0x25e424683c18c12))) (q (q (w 0x178c03488b90bc2 0x231c1b8801f129a 0xd8435f898d15fe 0x21e4140804d073e) (w 0x33bc1c689031062 0x33221b0c33305fa 0x10320f9c1f30ebe 0x220400f42ef85de)) (q (w 0xbf410f8880871b 0xe7e0c2836119de 0x17a41ebc58b1435 0x7cc41943df8602) (w 0xe7c00f830107be 0x30d4481804d15fe 0x7ce677833306c2 0x1d5a064c0c90789)))) (q (q (q (w 0x23d4444858b0dde 0x33bc0f988270666 0x1694354439f85fa 0x8743d2805f039e) (w 0x14bc2ad88d5117e 0x134161839f10f6 0x7cc15685f90666 0xe342f482fd19de)) (q (w 0xbf40c28361043e 0x30d4442418599de 0xbf41b081f3030a 0x3a414387ce830b) (w 0x13e45d881f3996a 0x61402684d309d2 0x15dc43b421f891a 0xa1e4428cef12f2))) (q (w 0x7ca17ec823003d 0x1a45d88877091a 0x33bc02684e909f2 0x253443a846b09a6) (w 0x7ce4428287030a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1139537711398584407),(3,1491011),(4,1139534415212847257),(5,1805979735667294212),(8,163),(9,119860593524869),(11,990895282853224475),(12,119860593524871),(14,119860593524883),(15,1474612),(18,153933305790469),(19,138555177050236),(20,5679290113561550589482292226498578),(23,210014103363639),(25,515044718053547161499015979150),(28,125355601207437),(30,138550613057660),(34,15237402448290925191172),(35,436884902009806879),(36,1261048030455603207),(38,16711999542),(40,104465886683271),(43,1878069770868719652),(44,548888),(47,71939646596776408078729384),(52,1139536063473451095),(56,115462546628741),(73,8560226109437798195345),(77,47193029724323313617874886896212115460),(78,8117414157133615865989),(80,9335092931777203462169),(82,1139537711398125655),(84,47522050948155554692703369871835144196),(85,1711436586065633340),(87,1585335794821308445),(90,12147826821),(91,1121523315909337257),(93,554659404659050867546205044872),(96,515044718533180521813973803150),(100,17613609726801645236845384619933212676),(101,8412530502476195242009),(104,8523427206779433664659),(109,262463237855265752723526688774),(114,562997786338320406),(115,7139670653092602819918924917817348),(120,2150098845719631791801134525636612),(132,25636069431),(133,1396151622304178198),(145,144295842289559089481199881114190740627465),(152,815235655328145541),(154,250083535267882063511752671273),(161,115465034386599273395052606),(162,127008962437301),(163,103366241058963),(165,69823878811473873018175688),(166,1270082716897075218),(168,121508518387858),(169,4612235516959917514783),(170,123160269398222),(176,100617462005910),(177,29319845686868234897358860),(182,136904700682340),(184,41376846288093928871623625694371119125),(189,1603402420401627172),(194,136904700592152),(202,262462633281657466569179332624),(203,262463237744553761983627837444),(204,9482513769126442344500),(205,176478126530639),(206,106115154256017),(208,123709488226505),(209,175926223011857),(210,15101255837),(213,549492487027695647),(216,4612140935321435373597),(219,3726535066004918345753),(220,51177306242105847302383458256748167174),(228,810742502202318980),(229,1026915284316102788),(230,1026919682631049348),(233,1261055727171215367),(234,93702597953374572236685318),(235,1121523311009398808),(245,819750800968704134),(246,1035923583082487942),(247,1035927981732978822),(249,75264155693698996417069080),(250,1067478469435760772),(252,15975128093302922223652),(256,1008912431551160473),(257,15385071001762416369684),(266,1819630178432196661),(267,1040432131183157383),(268,1720563081526566934),(269,307041168638452088749129302044),(271,5132066193687057248640447170478104),(273,563003285842821180),(275,815249400767201437),(276,2398261396959851085832),(277,102266259734690),(279,11807303351597028188180),(281,7464199112991943486774798014808080),(282,110511187476613),(283,1657368647431487533),(284,1153060604975915181),(285,1139536063540666525),(287,77380587498732848208527522),(288,69219342092158518741434525),(289,29319144643052634670047253),(291,3579060207452061884447),(292,8560320698772861894829),(300,25636610095),(301,16711983273),(303,126045754160329825961934879),(305,1135044010664624329),(306,70126220951332925597876375),(308,3210026229191600709640),(311,175926222905385),(314,8560329702676064968873),(318,63477857745099374882861627959268556846),(319,125909182669001),(325,77378373722796522057474193),(327,869296994543485073),(333,16644489303),(335,64681553194501575255973929),(336,125908712800453),(351,517249969381982002508687944186045084901422),(354,9798992004),(358,2398355982998929981462),(364,8560329705974398378119),(366,8276169015705129729179692703490114),(368,1040449725517078678),(369,126035017979635242799374362),(370,105016045478050),(371,13023856215889352622111),(372,983009019209995691254937231378),(374,125906699329670),(375,69823657405476552475558020),(378,237502900658207),(382,118210117550132),(386,4612235513111626752041),(391,71939609694265668510605484),(393,4058720585516493291561),(394,29319661219451688064376857),(395,138555177042112),(396,1139514621721690274),(397,563000535318519837),(400,139101174472756),(403,11843264596271654486071),(404,3481969),(406,123622995624126564679229460),(407,1139514621251829917),(408,7084410015749225414812),(411,14610298723676822274079),(413,64681257979030855949393961),(420,25636069407),(425,869299743725289634),(426,1040437629077045423),(427,68725986730013),(428,12819284141),(430,139104060145821),(431,77378373754328316653076637),(437,127008962322565),(440,11363649245956488470569),(446,30527885995226527219130397),(448,436889298781020182),(450,1657393387718156329),(451,229255355867172),(452,7674732831760427630725),(453,564563529583925776382690467982),(455,26643038307),(456,887298196832829572),(457,68723839303711),(458,68726859595856),(459,391848905400557590),(464,1459208065542299652),(465,1459221259950268420),(467,70126147164360480325681288),(469,563009331411771440),(470,8560320698774204096645),(472,74961924117189355775524888),(474,188022595969046),(478,1468216364308684806),(480,77682819012201444814684341),(482,2150098843603716459575852614696964),(486,563003283896442909),(487,1040455772629491847),(489,963883583378350214),(490,1035949974515990728),(491,4612235513111626891324),(493,124830741505233141583503385),(496,99143871148959455724503044),(499,8032745358954830512807285652668457),(500,3579082725447514112020),(501,14648255073431599702020),(502,8597218684474540343433),(503,905329638242435217),(505,7674777890300112208007),(506,16711950460),(511,125732196404564360711020585),(512,563005484932980767),(513,15053020595190753755202),(515,1540278906819698713),(517,3657466509065925752195006043365936717879115780),(518,8523395679379461947524),(520,436889300391919657),(521,2878016373705731522564),(522,15386372553602752987186),(523,1008924527857025174),(533,15348082927576656674823),(534,12101501009351378804744),(535,140754468937948),(539,540419908405385789073630399235132445892629),(541,1026930678351331460),(542,1032472520945181810018459394054),(543,1261030437329993745),(544,1135013221117526140),(545,227054990254153),(546,7933005284632488460420),(547,15385147562956551528489),(550,11437373169107428777991),(551,1720442135247331383),(574,125358755610756),(577,136904231616637),(578,11363757328498919055401),(585,154487893975119),(586,118210788794515),(594,37782990538505032326094884),(596,14020912673430744506413),(597,563005482315620381),(602,131406069620886),(604,16980385985),(606,16980386007),(607,14161453220),(608,15385134047211947704346),(611,16040845503),(613,911223011752837792160704438289),(614,25636610158),(615,14765744324),(616,7896156823686525157510),(626,7139715221655244070559828821950492),(630,1139540462795194525),(634,436884901539864605),(635,47833654960135),(639,1860034479222153238),(644,4058720585516493291568),(652,1843419),(656,9335083936124767641736),(657,16980336836),(658,623997043992432376839687995556),(659,69823804902870142610292784),(662,27112800355),(666,115465550309877417794371615),(673,60479649685566),(677,520012603617721477036034394184955246100524),(679,8449478085502700003490),(680,136354543149262),(697,563003284097769503),(703,3129451),(704,9298226493818341236872),(705,5838921759),(706,495443792129089561),(707,963817602948472855),(708,77379554359468629844836509),(714,26296424243129542303227924),(715,563017030409396301),(716,175926223011895),(717,92368640942129),(718,15385575404921151725609),(719,193530691125345),(720,130307430383788),(721,9298280536465791615140),(726,16040706222),(727,14430118095),(728,12101519029247043510277),(729,68916667739741308687400985),(732,1121521666641133632),(733,111232096363470263503101960),(740,614090199095238393812951285943),(741,2213847999418284015624),(742,1878068121400131634),(749,8117414155484079988869),(750,1771072098453726347272),(763,139104932896993),(771,2213857015963387609108),(777,3210003713942108708886),(779,14905446626656480772125),(785,14648255073431599628292),(791,1724912744223948822),(792,1769950938648330244),(793,208915598712892),(794,47834058006576),(795,1751958533056086060),(796,1823994134176776196),(797,1842008532686258180),(799,15385147558008749203476),(800,864795044183654568),(801,3514653),(802,3984857043629741932592),(803,227054990114838),(804,3318029),(805,905329640121639065),(807,3481873),(808,13023761630398553096200),(809,138552827412535),(810,1459210814321369092),(811,9298203974172413763780),(812,194067963502614),(815,3449113),(817,3514649),(818,3547417),(819,3219739),(821,8523265057398753345686),(822,27649646672),(823,3547421),(824,3383583),(825,3547423),(826,51509734935509093791522631834990166022),(827,25636610127),(829,3252519),(831,1117002668414541833),(833,3449129),(834,3481897),(836,3547433),(837,1769972931565568044),(838,262472305979671133941301526556),(839,1783483730447679532),(840,14794766178158820032578),(841,1819512527466643500),(842,1842030525603495980),(843,124826203002631686776643639),(845,436896997980028950),(846,3121461),(847,163421989308510951146799644678),(849,14056905428455328612372),(850,16979828883),(855,3547447),(856,14942340130748496445506),(857,869298643609600052),(860,7748189980808468422731089551212574),(861,15369691337),(867,3547457),(868,3252549),(870,110513066672275),(871,3318085),(872,1711436586065436741),(874,1819512527936528437),(875,23623114829),(878,486428896494166033),(879,3481929),(880,3514697),(882,15237560094622271291418),(883,14610298737421724516418),(884,47830433693715),(885,14499438108649850052614),(886,209461327659049),(887,126035128867287808038314025),(888,2150128559605231334346751075393563),(890,3449175),(892,3514711),(894,8744783632613741494404),(895,1049454175321555125),(896,138550612819992),(898,1040449725516685447),(899,1121523312956342404),(900,64987510873690425371467801),(905,3514721),(906,210022156967991),(908,126453636186244),(909,3726634145196720463891),(911,3416421),(912,3449189),(913,11806479192865823432745),(915,139102315454665),(916,8265109703064537825376),(919,391842307055493139),(920,1335348),(924,4612172462718990975005),(925,1040435979809554582),(926,4422080338314117699579800034803847),(928,107605761626495690282967060),(932,1031448572636463213),(937,68726859366448),(938,13134568224770857803817),(941,15369773261),(945,436899746289319944),(948,1761349),(949,563005485268828233),(959,8412152194057900466201),(960,215423631761244696245591810068),(962,1035951624051941576),(965,1035946125218201747),(966,14765301893),(977,626467786025530756280291500194),(978,1121523316177617062),(980,7785431311701242953865),(983,125906363785385),(984,1139534414273069190),(991,16980025501),(993,68726725001276),(994,84634105432825289790136342),(995,14429757573),(997,562980193548099609),(1000,1860034478551121942),(1001,80273342496798),(1008,562997786539647001),(1011,77680605177702377904586888),(1013,15302459539),(1014,30528070408617471045214230),(1016,136904835407972),(1017,69218419633349396719222920),(1018,1040455223410835663),(1019,4848070369274782622717381442863238),(1020,51177427936563469212387987541813526534),(1021,11363757328497979400217),(1022,306287364843642956155075181799184739409945),(1023,1787965337157812228),(1024,1605779),(1025,4612140917727907209257),(1026,170158797070203461017491916287379673071620),(1027,1117003217700716560),(1029,9150490364358582894632),(1030,14698561693),(1031,819747495520755752),(1032,1067465274826399925),(1033,19647332235249081842376729),(1034,8486470657789723353222),(1035,68723839262749),(1036,136354073264332),(1037,14942159953224739758086),(1039,140754468380829),(1045,563005483121025065),(1052,436899745752383536),(1055,495449290693861407),(1056,968384433085546649),(1057,1040449725516660871),(1058,7268841412844082880644),(1059,118209782268051),(1060,70126147164347283568476294),(1061,881516675039932461545058123780),(1062,209463475404873),(1063,15385147566807593812028),(1064,16040706239),(1065,11363649245956354228265),(1067,824242854582861956),(1069,60479649742910),(1070,1116993323170717828),(1076,106115154288692),(1077,3579082721599223398408),(1080,123705326968965),(1081,250079908047615778067237208072),(1092,563005482785480745),(1093,262462633466165444101101944862),(1094,30527332525343723177058326),(1097,1049454175321497778),(1100,562980193346773014),(1101,1261030437598470149),(1103,562997785868541983),(1105,136349240836228),(1106,1720577375983206447),(1107,9445872501804106473676),(1113,1387177408666705956),(1119,623997043955529854551355359364),(1120,32946955232168386186657838),(1126,97925795618181276881854485),(1130,1135044010799046789),(1131,12101424440460393652249),(1135,636377653938295084474554318944),(1139,9482594833921614225541),(1143,2892057),(1144,18858385500),(1145,104465887043734),(1146,25636610110),(1147,210015109963807),(1148,779213455983091866),(1149,25636266046),(1151,1387141674538803220),(1152,14906410421716555120693),(1153,138555176222816),(1154,87971199066245),(1155,3383639),(1156,139103322128580),(1157,180875501813782),(1158,3383607),(1159,2287643992258225815572),(1160,3416445),(1161,3121505),(1162,4612235516962065317968),(1163,563009333559525467),(1164,292766964819337236),(1165,1071984270166614182),(1166,16912449632),(1167,1135030266232430748),(1168,123705931047065),(1169,3210102804128758677521),(1170,76171477229694629965070496),(1171,1540298698364862486),(1172,188022327238678),(1173,2056412),(1174,8043748802220925706402),(1175,1396149973036736534),(1176,981897982155833478),(1177,3383679),(1178,3137917),(1180,14094508165),(1181,3121521),(1182,4612235518062315143248),(1183,11363757328498918924313),(1184,1540278906014392345),(1185,1157562001754161216),(1186,3121473),(1187,37782916652445147639242774),(1188,3137889),(1189,25703489616),(1190,16711999689),(1191,16980582593),(1192,65894242622850078675615876),(1193,1135012671898640540),(1194,69521646906136574969503773),(1196,21542740048),(1197,7121267469051774681250),(1198,4612122918174146879519),(1199,549499632041295927),(1200,16643530815),(1201,210014908719159),(1202,1860034480363200537),(1203,869283249036443676),(1204,2150116177182228783602249391816713),(1205,262470492037476332793527459884),(1206,15238051037014466945046),(1207,125908847050953),(1208,67074571862047),(1209,15906668685),(1210,262470492037476332793191841836),(1211,12617949331),(1212,1802455),(1213,20272917698427653479665176765605969961),(1214,15238055566997071519769),(1215,14765596806),(1216,75264155698215245596508328),(1217,16980263069),(1218,175926222970897),(1219,983027764680737519795907567641),(1220,15054128499942419603522),(1222,3416373),(1224,139100503318685),(1227,732949361297173871266029944837),(1229,13154877621),(1231,9445602263832203878449),(1232,25636331582),(1236,47522050972915565068371924547673440273),(1237,1720563079982858262),(1238,689133764974657566),(1239,85838345315539249942134796),(1240,110511657263237),(1241,292766964819312678),(1242,37783433305389451108917273),(1243,3121509),(1244,1391681012522254396),(1246,1711436584387518493),(1251,563000535318757431),(1252,2531625),(1253,1441187617906696221),(1254,15054128489496454905885),(1255,4501397412237050896409),(1256,175926222913567),(1257,3449161),(1260,8117391640234722132100),(1262,9298203974172413624516),(1263,4612140929822199373853),(1264,11363649242107861958661),(1266,28790497360),(1267,563017030140919868),(1268,4612235510914415722556),(1270,1387141674270367780),(1272,12282405028),(1274,175926222970928),(1276,8560329695528098078856),(1277,15089733919008555704326),(1278,67076719607870),(1280,139104865722574),(1281,139103456469188),(1282,188022327025683),(1283,10920927384338698674214),(1285,1396151622304178214),(1286,208915598639164),(1288,209463475404880),(1289,436899745752399932),(1290,2398355985748044693540),(1291,2398355985748044693524),(1292,193520556802121),(1293,4612235516959917588540),(1295,16643711031),(1298,15089828501747556081668),(1300,23623114769),(1301,7748142939086975578280643652861996),(1302,1026930674592751688),(1306,103366375415972),(1308,1026913082406707240),(1309,1067478468093321348),(1311,3547445),(1313,3579082725450735714312),(1314,1711436585126035539),(1317,486442092244631600),(1318,436899746289336328),(1319,1589814653826416708),(1320,2531609),(1321,1002816059322052934992117514246),(1322,10920927390936103985190),(1323,12148162733),(1324,292764215704682534),(1325,2398355981899552555037),(1327,227053513662486),(1329,1116946038264340509),(1332,15435751479),(1333,1711436585125765173),(1334,2398346971949840908308),(1335,20871856190),(1337,30528070408622419048865812),(1339,1261048031395127301),(1340,1720413),(1341,193521496367153),(1344,1044961022799282309),(1345,227065794846775),(1347,2398346971949840908296),(1349,1261037034399662085),(1352,15790975927630359339028),(1354,15369732229),(1357,89464237222577360865640473),(1362,1711436586065633372),(1363,1711436586065240109),(1364,110512261300377),(1365,1441187619047702545),(1367,4612235516962065219613),(1368,67077457436713),(1371,1761476),(1377,10920801280799883444249),(1379,77378373754332164943773841),(1380,1477220814649696264),(1382,16711950529),(1383,12886466733),(1384,1121523316177813670),(1385,1121523313693753408),(1388,14430027926),(1389,1117010917370028164),(1390,1261090910469521416),(1391,900799093062967305),(1392,16711983305),(1393,109413689344135),(1397,56826646978078644729682147108987281412),(1400,77378373722804218773110941),(1403,107598382897330015296585737),(1405,14093983877),(1406,14765072517),(1407,16711999717),(1410,128107199135909),(1411,1044962122310688903),(1413,8560320698771720708229),(1414,124807187701924),(1417,15235195044),(1418,563009333223882800),(1422,105565398671510),(1423,563000535318757407),(1425,125906229543045),(1426,131403921899695),(1427,100617462079638),(1428,60477502111792),(1429,117659959222405),(1431,1157548814124654728),(1432,139103657713692),(1433,562985691576139807),(1434,100617260679231),(1435,9445602261084432236694),(1443,16980386002),(1444,1139516821281816738),(1445,210015110045727),(1447,1135033560404074557),(1449,68723839205407),(1451,963869838073323654),(1453,120957151789188),(1454,23624130657),(1457,7674638256168252850309),(1461,68916889154720540321357977),(1462,15385147566807594008612),(1470,1139540462862303411),(1471,119859250946199),(1477,175926223011881),(1478,24696938544),(1479,563017030140698653),(1480,3023129),(1481,1116998822943662096),(1483,68725987049534),(1484,130307430523052),(1485,1396149973036507155),(1486,77380587498728999716487330),(1487,193520556793885),(1489,16643514423),(1490,105557411749943),(1498,16040730801),(1499,1396146124611641369),(1500,139101174423733),(1501,1711436584052031547),(1502,25569271900),(1503,208915598712924),(1504,1117018060302852188),(1505,1761373),(1506,37782953658532082238308398),(1507,13134568224769045602309),(1508,127008492937417),(1509,19948973304261589440970756),(1513,14765711556),(1514,14765711429),(1515,12101424440460527869977),(1516,1026940575633997924),(1519,108312969494662),(1522,10920927381589449711621),(1524,905331838540906661),(1526,563017030879158301),(1527,210023566729366),(1532,436899743067717640),(1533,1657385142522028080),(1534,21542944830),(1538,67074571878460),(1539,549474892828336157),(1540,1139540462862303419),(1541,8781690634858913194150),(1545,227065795158071),(1549,125358420066436),(1551,193520556646417),(1552,8191322758107861549202),(1554,8412697195593711812805),(1556,7933045760948068229145),(1557,4612140935322240884772),(1559,436893145997934600),(1561,60477501997087),(1562,16980582625),(1563,968327251097886745),(1566,14430052485),(1571,391848905400516633),(1572,138555311235258),(1574,16980385988),(1576,121504423985212),(1580,118209782218905),(1583,100617260572807),(1584,188024743452694),(1585,436899747228958742),(1588,8486470663288422318214),(1589,1603336998251765833),(1590,995411522635882518),(1592,87971199115399),(1593,10738671751),(1594,9482513769128321556613),(1595,118208238657683),(1596,1026920232789540996),(1597,9335178527112722612397),(1602,3579060207452061687830),(1603,136905171460325),(1604,140754200355045),(1605,262470492037476332790507159556),(1606,1477220814515544081),(1607,47834058006536),(1608,86441627476100410050322454),(1609,118210789040263),(1610,563003285842878486),(1611,123708011389064),(1612,1126026915805282482),(1613,92919471218821),(1614,108314513285254),(1615,1261037034668236822),(1618,14765596805),(1622,11363649242107862130708),(1623,15369650377),(1626,118211594543254),(1627,123708011389078),(1628,16980304077),(1629,16980304029),(1630,140754200355017),(1631,1720525),(1633,109963310866579),(1634,2398355985748178911254),(1636,210015110045751),(1638,14899929286),(1639,138003609215111),(1640,14899929223),(1641,118211594215559),(1643,1387141674270367764),(1645,139102650998985),(1646,1153060607593439420),(1648,1441220604597878813),(1649,15101214877),(1650,15369732297),(1651,968373436022988947),(1652,1802387),(1653,15369576595),(1655,16711999657),(1659,125908847091913),(1660,122060489285782),(1661,122060220588185),(1662,905324141154082951),(1663,1441187619047702569),(1669,1013429776953188487),(1670,22951944259),(1672,14020088513049064284205),(1675,1067474069577007261),(1676,968389931113570457),(1678,1071983720074371111),(1679,11437373172956055117849),(1680,589329282504743889796995547270),(1682,12617949318),(1683,103366241026201),(1684,1071984270166999175),(1687,1657393389731881008),(1689,819750800968704151),(1691,391848905400516639),(1696,10920801280799883427865),(1700,1441220604597878829),(1703,32038674249289998237229062),(1704,1819512527936544812),(1706,106113409425558),(1707,17614319690372888063741565640026431525),(1709,89471357580214822426968070),(1710,10920792269752002215943),(1721,25636085819),(1723,1783483730447704105),(1725,12101455965657785245703),(1732,14020088505352482988085),(1734,14905446628856040955950),(1735,6198808639032118452264),(1737,1603350193599184932),(1739,3579082729299630088217),(1741,15385147558010829815834),(1742,11363649248705133297709),(1746,616563963369094323334083297414),(1751,12282405014),(1753,1261055728110739476),(1754,1585403421698826332),(1756,7121298999746992775313),(1759,1044962118283944007),(1762,7342628397935618048132),(1764,193520556802065),(1766,2693517401724400336913),(1769,1044962118283944035),(1770,175926223011885),(1773,139104932905056),(1784,140754200338633),(1786,8818584112559025389730),(1787,1391626030229389320),(1789,274854728576339464525260996652),(1790,136345280765975),(1792,8560329707621518287023),(1793,1044962122310992038),(1802,436893148682518559),(1807,9150274191577006022788),(1808,125906363785349),(1809,1540281106178498585),(1817,1842030526073356337),(1821,1116928445742751764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695699 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13443b85830f9d 0x11ac10f8978850f 0x7cc143898110ea 0x33bc02682c3110a) (w 0x142c24141f3830a 0x20120f9c18503e6 0xac416180070616 0xbbc087840c843f)) (q (w 0xbbe2618978850f 0xbc4186896706f5 0xa0c0d843339112 0xd860c489670eca) (w 0x26b43e983d1082d 0x6c41418765120a 0x31dc1bd831f0f42 0x11ac199801f06c2))) (q (q (w 0x128c28587c90faa 0x6c60c28cef129a 0xb2417d8bc70191 0x28fc3908cad058e) (w 0x9e414c88890d5e 0x2c5400f87510e96 0xdb42698d27177e 0x11ac1b085e112f2)) (q (w 0x1f243ef87d50b16 0xb0c4a68007066a 0x3260c2804d19de 0x162c2358bc31629) (w 0x6c413682798faa 0x3260c2894d0192 0x33342d784570715 0xd843b2848d093a)))) (q (q (q (w 0x1f5413c846b0506 0x32420283cb0f92 0x2bfc677894d030a 0x178447387068193) (w 0x1345e184008363 0x35543dc40c98192 0x1abc16480e9079a 0xa643ed834d05ea)) (q (w 0x61406481b1003e 0x3260268aff19de 0x14420d8c34d13f9 0x2f0c3f2834d05ce) (w 0x236c235801f035e 0x32445b883d007a 0x1c4a7894d15fe 0x614677804d0586))) (q (q (w 0x1344a786528193 0x47a13cc1f30192 0x5fc6aa8ce918e2 0x100426984df0f66) (w 0x13416188ad0faa 0x253457f80c9030a 0xafc4f2874e85cf 0x15ec2d385a90bd2)) (q (w 0xafe1618007072a 0x7c3838c750941 0x135426d85e1057e 0x33bc026891509a6) (w 0x162c0c2846b0bd2 0x9e60f9827905ce 0x22ec173c5830fb5 0x7cc57f80c904f2))))) (q (q (q (q (w 0x176437f40c9809a 0x9e618f81f38576 0x136c3be82bf003e 0x17a448a84df09aa) (w 0x178c3cf87950b16 0x614026894f15fe 0x61423580c90f12 0x3a465a42bf87b2)) (q (w 0xcce10e88be85eb 0x32606482bf03ad 0x7a0ebc48f1019 0x11ac12342bb8576) (w 0x6142858316848f 0xafe2fc80c906b6 0xb1c0e78ad10fb5 0x1abc49986190b8a))) (q (q (w 0xcfc5fd87370e56 0x6141408c3308a2 0x1f542d2804d0192 0x169406482811866) (w 0x11ac41f87c8858f 0x13467782c7105a 0x32d2163c5a5030a 0x1af452f80e9091a)) (q (w 0x1a445d87db13a2 0x321c46d88330502 0xafc0268cef058e 0x32e445d42c78192) (w 0x33bc46d8bd900d2 0xb1e57f82c7057e 0xb1a1b0cd370fb5 0xbbc67c42c7929a)))) (q (q (q (w 0x274435e8a5f01d2 0xa04163804d0fb6 0xb1e67788330192 0xa0416383611175) (w 0x3240268cef1066 0x91c3f242c795fe 0x32415f88b7118a 0x2742123c185009a)) (q (w 0xe6419f87e5064e 0xb1c41e8281156e 0x13467780c9057e 0x2fc2cd4247848e) (w 0x297c35e836704da 0x3a42258457067e 0xdc1e58cb5199a 0x306c01d84e9184a))) (q (q (w 0x123455b89791972 0x14cc0268cef0192 0x355a15fc247058e 0x17042df853908d2) (w 0x26844b181091182 0x169c499871f0652 0x1afc361857b0b52 0x1c1b38b290d7a)) (q (w 0xbbe19f82810586 0x7c17881f30bc5 0xcfc19d829f0c8a 0x20bc454846b0502) (w 0x61412382bf00d2 0x14cc0268cef0192 0x3a432c40c9858e 0x46e08d8cb4830b)))))) (q (q (q (q (q (w 0x29ea064c94d0191 0x2f941e241f38cb2 0xa7e07d8586848f 0xafe19f859b0599) (w 0x20cc3dc830719fd 0x1d5c3638911177e 0x2cc0f542c78ebe 0x257a0f5c55708b6)) (q (w 0xb1c22742cd860e 0x21ea163c5e9067e 0xb1c193c7cf0802 0xb1e2d284d309e6) (w 0x20f219dc01312a1 0x1e3425f43619b1e 0x11ac557436d8936 0xe2e51c882d0f4e))) (q (q (w 0xe045168bed0f65 0xb3443b43818716 0x1772166c5e90f6a 0x209c3b68adf0506) (w 0x1cf416680fb057e 0x21d4491876c859b 0x91a1c5c0fb0fc2 0x18cc1408ac305ee)) (q (w 0x1ef43d387b91a92 0xcfc16180070f66 0x1a244888b9b19c2 0x1d7c3ab86c70d5e) (w 0x241c4254247867e 0xbde32e865b0e3e 0xf5a1c6c8031175 0xe564138833101e)))) (q (q (q (w 0x209a1c6c38d10ed 0x23dc3e7436186c2 0xd861b08394873f 0x33bc57f836d0875) (w 0x1bfa1cac94d003e 0x23dc3d043cd892e 0xf344cd43d7860e 0x52a1e6c5e305e2)) (q (w 0x3421d414b891a 0x162c36e43df99de 0x271c43d88750eda 0x2cc32086fe881b) (w 0x134161845303d6 0x1034062838919de 0x12741cc80370076 0xde3f582c5009a))) (q (q (w 0x2d8c69289530c81 0x3163f582c519de 0x31422980b31a41 0x4c677804d0586) (w 0x17541c587eb058a 0xe341638037090e 0xf7c16280130296 0xb0c3f58361079a)) (q (w 0x33bc26980c9009a 0x146c27984ef09ce 0x240c2f485170a3a 0x3122009c50b09e2) (w 0xa9c02f8c99044a 0x13416182c50fee 0xb3201bc55b0a5e 0x13414985a3034e))))) (q (q (q (q (w 0x34a42d28b070192 0xe7a02fc55b0a5e 0xb2c35782bf0ebe 0xa5c12580bd053e) (w 0x17c0e282490a8e 0x2c1c3d28459039e 0x1fd401b83cf1a52 0x23544ee84970542)) (q (w 0x1474009852f0ab6 0x33bc064804d0a36 0x240c27984ef09ce 0x29a009c50b09e2) (w 0xde06180bd047a 0xc9c12383d7138d 0x240c67780c9009a 0x13cc2698c890a16))) (q (q (w 0x24c2009c01309e2 0x2b34009405f8032 0x2f62d988b88027 0x31646384010fb1) (w 0x123414f80bd18c6 0x52e22084d3090e 0x32407d85e90701 0x110402680c5009a)) (q (w 0x9e457f894f19de 0xa5c44940c58bc6 0x1f641a680f30592 0x231c5df87510d5e) (w 0x178c0a5844109a6 0x33bc009894f15fe 0x20ca0a5c04d0192 0x52c065882d0ed6)))) (q (q (q (w 0x253c2208aff018a 0x4c2698cef0192 0x4c1e08628818b 0x32e2f185e1018a) (w 0x32c034848d0179 0x4c67780c90c52 0x2bfc4a68395018a 0x17a009c01f0bc2)) (q (w 0x169c42d401d803a 0xf2c13284b480bf 0xee4485842c817b 0x6600c833a818b) (w 0x132065c5a71789 0x204a017c5a5005e 0x95c284414b85fe 0x279435641eb849e))) (q (q (w 0x353a112c46b1416 0x3674024836305e6 0x24344c686630d7a 0x2782024c6a70d5a) (w 0x91e0368a8b14a2 0x42c5cd80f71795 0x91e07082468217 0x1260f580490215)) (q (w 0x78c1068a3b09d9 0x32944bf809504ea 0x894454409589fa 0x20bc3b88563012a) (w 0x9b44bc8281050a 0xa644d98a5905e2 0x4c15680a1009a 0x13f429980c90242))))))) (q (q (q (q (q (q (w 0x42e4bc8876812b 0x4c15680a1012a 0x25627e80c90242 0x7ae27e8621085d) (w 0x13f425081f506b9 0x90c53942498a66 0x369443b88a9105e 0x3424d85d5091a)) (q (w 0xab4050804d0532 0x90e06481210026 0x3b407081af1795 0xcfc6628a17142a) (w 0x42c14c82c3000e 0xfc178832f049a 0x13412182c50492 0x48400982ad0142))) (q (q (w 0x13f435280110192 0x25340f58095039e 0x13a427c801c812b 0x7ae079888c8217) (w 0xd34121c6590a25 0x1c243e4824981e6 0x7ac416424b88d6 0x123412587b30faa)) (q (w 0x32402680130532 0x7ae3108cbd19de 0x22a40b88a73105d 0x33bc3108cbd03d6) (w 0x17e4026829906b6 0x48400982ad0142 0x5c604a85330192 0x21dc3da833f0295)))) (q (q (q (w 0x894384804883d7 0xb0c003846b048e 0x1eca024c33f0532 0x52c3de8049129a) (w 0x5c40f5848d067e 0x48415680a1012a 0x12602680c90026 0x2f4c4e68399149d)) (q (w 0x2b6431d810b076e 0x3a407680f7196a 0x2b4c2358247121e 0x13414c82c3000e) (w 0x32406f887f091a 0x1243d68ba50026 0x284026817103d6 0x4c0648121055a))) (q (q (w 0x2edc3ec4049812a 0x52c65d87b6812b 0x187c4a188df067e 0x48402680490bc2) (w 0x17e400982ad0192 0x187c57f88c68093 0x30dc41941718bc2 0x322465e88bb115a)) (q (w 0xab40508cef0c42 0x5c406481210026 0xcfc0a5801282e3 0x1ee20a5c0c9009a) (w 0x28445d814b1976 0x3240908013055a 0x12457f817110f6 0x52e3e587d88093))))) (q (q (q (q (w 0x21ca0b8c4790039 0x16fa0f5c0e100d6 0xb2a112c7550836 0xa643578a3f043e) (w 0x19a40a689b4843f 0x3b407b80230016 0x4a44d7816501e6 0x1a843318643025e)) (q (w 0x1c49f830d09be 0x37c02682990586 0x3092005c0c90026 0x127427384ef0542) (w 0x12343fa894d12f2 0x3b62d3896a8047 0x3224312881710ed 0x1d4401186331176))) (q (q (w 0x13414c893f147e 0x8e009830d0192 0x24fc34c890d0129 0x13414c80491206) (w 0x240c01180c90026 0x2c46240238092 0x20f204ac0230092 0x3242358cef0e12)) (q (w 0x2c4a688b7091a 0x2e01180950092 0x3c006811b00e1 0x324090804d0586) (w 0x24345db400f891a 0x306a011c1290cb6 0x306a038c48d129a 0x1dc4394095801e)))) (q (q (q (w 0x2f419985ac81ef 0x14bc2ad8c8711aa 0x4c156804d0586 0x1c60388cef0092) (w 0x3c3d98c290f4d 0x3242468cef00e2 0x23bc6e4400f929a 0x2c0074071887e)) (q (w 0x1edc2468094801f 0x1343e587a0812b 0x240c0d280130192 0x2bfc4a680950092) (w 0x1f5a005c00b001e 0x231402680130f96 0x2e00580c90092 0x3e2ff869d19ad))) (q (q (w 0x16dc2df82530d25 0x244419484a914d6 0x162c35386ab131a 0xf141c3865c812b) (w 0x1c6c096830b05f6 0x1dc0d788890fda 0x91c07d82c3000e 0x160c3ef40bd8532)) (q (w 0x213a08dc00b009a 0x754353809507ba 0x19c37586390cf2 0xb0c003812d0252) (w 0x53614c82470b16 0x244405585c312c9 0x532055c65d0cb6 0x3ec055812901b2)))))) (q (q (q (q (q (w 0x9546a740ab817a 0x4a432d890d0596 0xa6400180d9121e 0x91c07d82f68007) (w 0x1c7c57b414d8532 0x19e40ea86a7012a 0x19c15786eb0c72 0xc0a6812d0252)) (q (w 0x46c055830b05f6 0xb0c0038247017a 0x32400580fb0532 0xe2c58013009a) (w 0x2db433184db0051 0x1c9435386ad0eaa 0x1c6c1e2821f0596 0xa64161800703d6))) (q (q (w 0x347a014c1af01f6 0x1a9c39685bf133e 0x189429486ef08ba 0xa445587fd09e6) (w 0xc3418582fb0f66 0x20ac444887505e2 0xc4588cef105a 0x13400981210b16)) (q (w 0xe005894d0192 0x3445f821d1c05 0x1fdc00982ad0092 0x2c251894d0ab6) (w 0xa602682c30a5e 0xc4a68aff1159 0x286426d8122812b 0x198c389812d0252)))) (q (q (q (w 0xa40e782cb0d5a 0x33bc4198837190e 0xa641618007192a 0xc02680fb0026) (w 0xa6064800b012a 0x1a2a055caff1065 0x24cc66b802f0616 0x4a432e865b131a)) (q (w 0xfc0ea86790dd6 0x73c12a8da50aa6 0xb0c0038d1f0596 0x128c4a680130532) (w 0x134064800b01f6 0x380a05ec52f0ac6 0x249c553868f049a 0x2b442a983b7005e))) (q (q (w 0x1a9c48885630a5e 0x1ffc357875f0df2 0x4b4033812901b2 0x198c01282c3000e) (w 0xc05580bd0d5a 0x25402680fb0026 0x1eb2017c0c90016 0x2de05b849b09e6)) (q (w 0x4c064814b0099 0x2dc24882c48247 0x4c180812306d6 0x8b40d38524816f) (w 0x78c05b81b913da 0x4a403380d9005e 0x2634331893f025a 0x1c05e86a70d5a))))) (q (q (q (q (w 0x3ec02482990586 0x3240058095009a 0xc01480ab0ac6 0x46c173852f0026) (w 0xa60058003009a 0x10dc3c081ad0c45 0x241c16180070d1e 0x3ec48682cb03a2)) (q (w 0x1a5c271402f8532 0x18ec381852d1312 0x164406c87ff0c72 0x29ac30381ad0c02) (w 0xbc17d88b30bda 0x24fc242844d02da 0x2634488890d0e2e 0x4b432e865b0cca))) (q (q (w 0xc04a802900ee 0x3ec14c82c3000e 0x4c02680c90016 0xa61dd83e08007) (w 0x25606f8df7127d 0x3e06f830d001d 0x87c37d87251095 0x3dc0f581af01b2)) (q (w 0x14f2055c0fb0532 0x16341cd86db0e3e 0xed43ff86e70816 0x1c4868907089a) (w 0x2de062846b0586 0x36405b865b0f89 0x1dc07b81eb035e 0x2bfc46d8cef107a)))) (q (q (q (w 0xc48188b711d2 0x253402480130532 0x134064800b01f6 0xa64242802e8007) (w 0x335c21b868e8017 0xa641618007090a 0xbe00188ae8027 0x3292024c00310f9)) (q (w 0xc7c00f404d89fa 0x2f620488a6816f 0x20d2062cd27003d 0x13a405e40c98006) (w 0x3de1508bd2817b 0x32441d411b8216 0x1b4070812a8193 0x23d44b586b88247))) (q (q (w 0x536479801e8297 0x31e20b6c2a7003d 0xdb425f85e30a82 0x7c24d85d90942) (w 0x74606f822e8373 0x756368846707c9 0x7a0ddc1bb003d 0xaf400f41eb8572)) (q (w 0x91e188801e843f 0x7a125c31d003d 0x6fc00f424d8582 0x93e151801e837f) (w 0x7a129c2a5003d 0x71400f41c18382 0x71e0e3801e838b 0x7320e4c2ad0391)))))))) (q (q (q (q (q (q (q (w 0xcac00f41cd855a 0x99651a801e84ab 0x7a13ac9f1003d 0x295c00f42398472) (w 0xa4e18c801e84f3 0x7a14fcb27003d 0x2c3400f42a3958e 0xa9e589801e854b)) (q (w 0x7a15ccb57003d 0x1b3400f42bd9772 0x89e113801e857f 0x7a160cc9d003d) (w 0x1ebc00f42c799ce 0x806100801e8597 0x7a166c81f003d 0x192c00f42e79986))) (q (q (w 0xbde710801e85e7 0x7a188c991003d 0x36bc00f431996d6 0xc7e3f9801e863b) (w 0x7a193c977003d 0xeb400f432b8f7e 0x28615680a0865f 0xcc2199cb9d003d)) (q (w 0xab40524331855a 0xcee290801e814b 0x121aec99b003d 0x1bfc00f4005855a) (w 0xd86408801e855b 0x7a0a2c145003d 0x2c7400f436b8a9e 0xe1e424801e8703)))) (q (q (q (w 0x7a176c2ed003d 0x58400f43899646 0xf601e801e82c3 0x7a1c5c4bf003d) (w 0x2d400f423b8476 0xe36380801e816b 0x7a0a3c147003d 0x134400f41318262)) (q (w 0xe7e21d801e872b 0xd7a00fc36d003d 0x34741f1435f966e 0x1dc43541fd83fa) (w 0xeb61a3867486db 0x5c21e0c0031179 0x13240a7417188e6 0x180426980f6829f))) (q (q (w 0x23642f48409080a 0x23d43ab89110c66 0xfc41e48386878b 0xe1e400852f0aba) (w 0x26f21e6c2a70a91 0x261a1e7c4df1422 0x1af436089070cbe 0xd8c4e58d5087af)) (q (w 0x135c35886e707ae 0x206c37443dd89ba 0x354434781d30ffe 0x272c137889b0672) (w 0xf740cd849306c6 0x2e7c36b8a2a87bb 0x199424989330e2e 0xf7e13789cb0cb6))))) (q (q (q (q (w 0xba21f0c0d70dd1 0x228447283d707be 0x2edc3f143d787c2 0x721efc699121a) (w 0x25e427784e70342 0xf8e00188828343 0xfc614c82ff1989 0x10262b581c10a99)) (q (w 0x230a205c2ad0bc5 0x124460d440d8782 0x106e5958136882f 0xde2028477006d) (w 0x10861808b1f0fc5 0x2382212ca630f81 0x1ea41fd855d0ace 0xfee1d48ceb0022))) (q (q (w 0x10a618684df0c7d 0xfdc216c55d11c1 0x2b8400c844907ef 0x1ea41fd8ce5084e) (w 0x33ac1d48011091e 0x342c1f9801c8033 0x25bc1d4827f09de 0x24e467582c50102)) (q (w 0x6465743f38032 0xf3e1e787c08033 0x86648389330431 0x1aec46180f517f1) (w 0x233c26980190f3a 0xea4250806309e6 0x10b44ee43fb8fc6 0x28447044278baa)))) (q (q (q (w 0x197421488ed0143 0x1f0406f8063025e 0x10a600c879d07f6 0x21b417880fb150d) (w 0xb2c142880b028e 0x20ec403808f0382 0xb2e03180190f3a 0x56e05c815b1b91)) (q (w 0x197c3278713087e 0xa0436086c30d8a 0x19446e4442d88e2 0x576238815d02b2) (w 0x19840af864f0171 0x68c0ae812f00e2 0x1c61408471085a 0x1a1c07c871301cd))) (q (q (w 0x8a40ff85dd01ba 0x23944508147034e 0x31c44182810f3a 0x4bc0e980e6828f) (w 0x1b1432f87131136 0x51c1788b8b0d82 0x22403e88a3018e 0x220c16580710ef2)) (q (w 0x1f0403188e51142 0x10a400c879d07f6 0x12445ae896e80e3 0x11c4141815a80fb) (w 0x1f416280890ef2 0xfc0e986610c9e 0x18c47288a101ce 0x1f0406e80d70852)))))) (q (q (q (q (q (w 0x1f600c879d07f6 0x21b4044c14511c1 0x199409680fb01bb 0x1e74031807d0e2e) (w 0x7fa03ec4290032 0x69c28a86050b6a 0xaf4476827509be 0x23842ae897c828f)) (q (w 0x1f4097865b10da 0x56e00c879d00c6 0x228c19382f1028d 0xdac127838900a2) (w 0x2444342871702b6 0x4bc32e86610cca 0x1f04031801100fa 0x10a400c879d07f6))) (q (q (w 0x7041e6405180e2 0x10a402880c90ad6 0xb8447040518752 0x1f635d88c280e3) (w 0xe1c470405180a2 0x31342138cae828f 0x14446783a90eb6 0x226c06b80e680a3)) (q (w 0x35e32d870b1b66 0x2384297855d0cad 0x25bc219836081cf 0x35a0adc491064e) (w 0x277419587c112fa 0x228c01f83c9074e 0x1574197854502b6 0x1e7445083a90a5e)))) (q (q (q (w 0x64044886d11ca 0x144008831f1076 0x51a044c07d11c2 0x233c06bc27f02e2) (w 0x2261d480110112 0x35e1d4801101ad 0x93c15d82f11071 0x51c623886c828f)) (q (w 0x220c1408ce509a6 0x1e7406b88cf0112 0x160203ec07d0032 0x15ac204833b0866) (w 0xea4672807d1076 0x74c4fd407d80a2 0xea40734089865a 0x39e044898881af))) (q (q (w 0x365a06bc0d719c9 0x244c26d8591148a 0xefc1fb41478dae 0x1441d48cf71402) (w 0x28403e405181ae 0x230c00c879d01ae 0xc3c2405180a2 0x56e5c8812e8143)) (q (w 0x1e740aec0030f2d 0x5c650f88c282bf 0x68e2068c35143d 0x23820e9c5031031) (w 0x6fc126427f800a 0xcc059822a8597 0x21141c04033880a 0x2ce13a878d0942))))) (q (q (q (q (w 0xb863068b990c1d 0x2d2a011c0f30045 0x180218fc633126a 0x1ac2e5432d94f2) (w 0x2b40bc432f81c2 0x5e6317861a815b 0xe4439483c715b1 0xbcc15f89390342)) (q (w 0xbce2468ab70e62 0x66464b85e1119d 0x2adc2468c1b15f6 0xb1a179c40d05e6) (w 0xe4405b8247029e 0x2adc4bc87310582 0x4e40298ad8858f 0xecc17940538226))) (q (q (w 0x103455b8053058e 0x84e10980c885e7 0xaea19dc3210575 0x70406443618bae) (w 0xe1e0b6821e8383 0x9320b6c16d0675 0x14c17e41c7838e 0xe4601e832105fb)) (q (w 0xa7a029c053058d 0x1f8c47b886d022a 0x137c30087451266 0xbc405b86b30f82) (w 0x103417e85e9103a 0xa7e206839105e6 0xb1e08781131145 0x14c2f08199156d)))) (q (q (q (w 0x1562029c40d053e 0x174c15d419983ce 0x162c39c88ce83cf 0x54418c429f91b2) (w 0x664115415182d6 0x71417685a5076e 0x1a4470883f0d36 0x67c1b083d908d6)) (q (w 0x149c4704069820a 0x4e423882831a66 0x20410e87790786 0x2f7c5f481891402) (w 0x22d41ae80c50936 0x1f8c436834d00d2 0x8044a780c9119e 0x94c2ec816d06c2))) (q (q (w 0x14c15e824d0676 0x17642054069807a 0x23dc43640c58576 0x1c54433416b8fc6) (w 0x1f020b5c16b0006 0x1c4c50c84df018a 0x3161ec816b0eba 0x1f743dd8ae112a9)) (q (w 0x14c00188af10ce 0x22d400c829e82d7 0x69c062816b0f82 0x96c06440c5849a) (w 0x5b600188c882d7 0x1a40628199919e 0x31612782ba80d3 0x31cc162406980d2))))))) (q (q (q (q (q (q (w 0xc9c0bf82cb033f 0x93401c8150838b 0x71c0cf403982fe 0xc9c12981c50072) (w 0xe6034817f0576 0x31cc09b82b90575 0xe40c680530946 0x4f401a82c48073)) (q (w 0x160c431406998e6 0x137c0d841518fb2 0x17a443687e30f82 0x5460a88052833f) (w 0x14c25182bf023d 0x6345548c73026e 0xa8423b80c08363 0x87c0e5849d197e))) (q (q (w 0xa8c13388710a32 0x6c06986b3051e 0x14c251811f0572 0xe4123824b016e) (w 0x6e0c6813718e6 0x325c05a8c730131 0x6c400d80b5831a 0x2d60d880b48037)) (q (w 0x1d6c28d80330039 0x21403c839f16b6 0x4405a8c970a32 0x92c05b801b06ea) (w 0x6c40c68039048e 0x128c173811e8037 0x634639813700a6 0x236200dc1b10036)))) (q (q (q (w 0x67c467403380a2 0xe4190803d016e 0x54203cc5e10036 0x1d8c45740b58036) (w 0x134c15f88010732 0x106c0dc82c500c6 0xddc1008c73027a 0xc02984a3016a)) (q (w 0xc8403c801b0c4e 0x134c0dc401b8072 0xf2029c4df0f82 0x279c01c83210bd2) (w 0xf4100805305e2 0x14e01c80b70642 0x5341bb810d00d1 0x1cc41a982750bc2))) (q (q (w 0xe600d80390496 0xe601c8053119d 0x4441628131192d 0x4dc01c801b021a) (w 0x32200dc039031a 0x43c3c5403980fe 0x334c3f340538006 0x1a62468115102a)) (q (w 0xc03cc94f11c5 0x2d600188e280ff 0x219a060c00314d1 0xfb403440d38006) (w 0xcb2034c1151082 0xecc55b411f9222 0x178400180688263 0x215a034c5e3091a))))) (q (q (q (q (w 0x5fc6aa89b119fa 0x2bec6368a94829b 0x434088813d0e32 0x23240bf8d5501d2) (w 0x21320a8c003159a 0x1eec0cfc9bd09be 0x1a42b8840d02a2 0x23242f1807f0036)) (q (w 0x1a600188af159a 0x11ac03f85e9155d 0xc56688c9115e 0x43408882c482a3) (w 0x5fc6aa8c9b0223 0x1fc42c581510f76 0x1a42f1807f0006 0x37240ce877680d3))) (q (q (w 0xc3426f80570e1a 0x3240d7814d0f76 0x1a400c856d11a6 0xc2f18acd1192) (w 0x1f7202bc07f0036 0x24cc38a40698006 0x1fc00d89bd0e8a 0x536001805710ce)) (q (w 0x355407488990fb9 0xa6403f814d0f76 0xc02b88670036 0x53656688c880af) (w 0x181202bc00300ae 0x18420a8c30d09be 0x3220cec60b06ee 0x15c47041b1841e)))) (q (q (q (w 0x29bc49741b98e0a 0x71e0d287d6838b 0xf52034c0690fc5 0xc6ed42018006) (w 0x91e0c1828a841f 0xa1a12dc24f12b5 0xc1d842878022 0xa3e00189608517)) (q (w 0x1e8a14fc0030b91 0x16a406542a18022 0x2ce00d80b28197 0x245a0a9c5e902a5) (w 0x12341ca42a389aa 0x8962c682248573 0x32215fc6ef088d 0x6f4064428d851a))) (q (q (w 0x6ee0dd80c8837b 0x322144c2890191 0x15a406442918522 0xb9e2b680c88597) (w 0x322176c55f0191 0x81406442f38aca 0x24604880c8840b 0x32204bc0970191)) (q (w 0x21c064408b8116 0x1ee03d80c8810f 0x322041c0830191 0x76406441bf837e) (w 0x76e0ed80c883b3 0x3220eec1dd0191 0x78406441e383c6 0x70e0e180c883c3)))))) (q (q (q (q (q (w 0x322047c08f0191 0x77c0644207840e 0x82e10580c883bf 0x322104c2090191) (w 0x83406442118422 0x7b60f881ec8193 0x7220e5c1f10395 0x7c414a41c983e2)) (q (w 0xa560f88574841b 0x26218cc1f10ae1 0x15fc0a5409983e2 0x152412281c88297) (w 0x7842aa41c98a8a 0xcb618389c683e3 0xd4a1aec301138d 0xd860d882d1037a))) (q (q (w 0x21f2030c0b100c1 0x2c6001879700ae 0x74a05cc1590171 0x32ec47641598a0a) (w 0x17439d41d38ae6 0x7c60f8835307a6 0x22d43bc867f1591 0xdde14d88c286eb)) (q (w 0x4da1c8c08b192d 0x175c0a14395821a 0x3a416b82d5066a 0x24cc48381e112da) (w 0x4f401c82c48287 0x40378996873f 0x3162000c67b07d6 0x334c63443a782fe)))) (q (q (q (w 0xec608a82d71a32 0xafa1dfc08b0271 0x24409d42bf8b16 0xf0e1f1887c8277) (w 0x5942e281750c35 0xa7415a43c78566 0x20c16242b581b2 0xb9c2f143cd811e)) (q (w 0xf4e35f8b8a85cf 0xebe27d83af0941 0x17642488c5f0589 0xf240f1855687ab) (w 0xfb60df827487c7 0x4e409b80910325 0x14bc0e18a8087ef 0xac0b343fb85da))) (q (q (w 0x6e624681b882cf 0x73411582a906c1 0x8440d8828d0512 0x9321b0c2f303c2) (w 0xf545824405837e 0xbde17b85e304ea 0x10266e28c930589 0x722205c7c704e9)) (q (w 0x9840f641c98baa 0xaac08b884705a6 0x986045813c83db 0x7be10981ef0361) (w 0x9d220dc1d90455 0x95c50344278382 0x23fa12bc2711a5e 0x1b241d1442985f6))))) (q (q (q (q (w 0x81c1c382c4885b 0xada103c0390116 0x72424c42b79bee 0x96a0e4c5670752) (w 0x92e12586b303b2 0x6341ca8391073d 0xe404582c484b7 0xe7e0dd82648723)) (q (w 0x3c607886391201 0x4660ef811902c1 0x100a0b0c255073d 0x8c411b42559c66) (w 0x8de1488db88463 0x61c1c182890b11 0x7ae12981ea8707 0x2eea0f4c1e90589))) (q (q (w 0x182417e439f85f6 0x21c16242fd92f2 0x3ac078407b80f6 0x2ee0c180ba810f) (w 0x3ae2d4827117f5 0x3c61a4867712e9 0xb5c11682a90835 0x17c6fd418385a6)) (q (w 0x28fc117427190b6 0x3cc121422f8d8e 0xb4e19f87e30487 0x294c32480cd0135) (w 0x19bc11782150252 0x19c03686c70cca 0x37342898c2f0e2e 0x26e23582ff01be)))) (q (q (q (w 0x177a094c2ff1231 0x60c6a842cb8596 0x1f720c1c011066a 0x385220dc0030ae6) (w 0x1f72217c28108d6 0xdf43dd443389ea 0x33dc1cc88d31976 0xdf6001828117a6)) (q (w 0x56001801503d9 0x17a418089710fc5 0x10d625e88ce83db 0x38040e18b0b0191) (w 0x14bc16c8e03058a 0xcc2064c1e105da 0xbfc71d41c3959e 0xb663e0879d01be))) (q (q (w 0x5643f183450789 0x1cc119433185fe 0x37c01187e280e7 0x8ce12487e28047) (w 0x32606481e1108d 0x202a018c0310745 0x7841b08847011e 0x3b447a42498022)) (q (w 0x24444998aa7099a 0x3b62f4870d0e16 0x3da1d1c7cb0fc5 0x236207bc5030a0a) (w 0x56c2de43c59112 0x56e03b828308de 0x7f634286df03f9 0x56c2d2812f0cc2))))))))) (q (q (q (q (q (q (q (q (w 0x56e03b828308de 0x44578828d06a5 0x10ee09080b0886f 0xb5c2eb84c7053d) (w 0xedc07484b705aa 0xdd633f8375024e 0x1d3c12487131b69 0x10fe5e189bd0192)) (q (w 0x175c1548df50ab1 0xaa6008835305a2 0x6f456d80610589 0xa4403d82090552) (w 0x1c3c33289d306ea 0x92445a8a190e2e 0x21b40f080c9108e 0x123408583cb0046))) (q (q (w 0x233c47080df1786 0x8e4bc879d0f82 0x54445a858b0065 0x28fc38687511432) (w 0xc3406f8cd70c7e 0xcc21f886c8067 0x1f0401188ed11c2 0x32ec467879d1786)) (q (w 0x8c1d188ec8047 0x3245e040338f3a 0xcc43688e11786 0x8e467802311da) (w 0x72019c9b919ad 0x1a3a030c4fb09d6 0x23b203dc2fb0616 0x3344b441bd86ba)))) (q (q (q (w 0xfa4097825105be 0xd8c0e8816506d2 0x1f8a066c2ff01be 0x4bc020806d010e) (w 0x1b1c33283e9045e 0x22d42358a190e2e 0x239445088cf1106 0x12c52640419786)) (q (w 0x3752025c067025a 0x1f8c1a083371b1a 0x12c31c87ff1202 0x199402080e101b2) (w 0x22d450c87170d8e 0x239445088cf1106 0x2ef46c440419786 0x14447688d90b16))) (q (q (w 0x233c4418bc31976 0x220c0208a630f82 0x8e467879d0046 0x32b2020c36d1169) (w 0x14446c829907be 0x32d461e8ada8097 0x12c43689790216 0x14446c84ab11da)) (q (w 0x2f0c3e080df0082 0x123401188cf0f3a 0x1dc5ea8a428097 0x2f0c27e88b508d6) (w 0x19e01188cf0f3a 0x35040ea842d1aed 0x1a2448889d31856 0x1c3438782fb055e))))) (q (q (q (q (w 0x290c4f480e10e2e 0x1dc47280411432 0x23b42f488b508d6 0x12c0118bc300ce) (w 0x1442020c79d119e 0x1c840708d930caa 0x2f0c5df874b0d46 0x14446c858b07b2)) (q (w 0x1cb412b807b0d92 0xafc44486810e1a 0x23640d78cbb11da 0x2394025804100a2) (w 0x8e01188cf0f3a 0x2382020c1d30fc5 0x17a4019886d0192 0xc343ce80df1786))) (q (q (w 0x1f0401184b911da 0x37c1e38c9e8067 0x1d443378a3f0cca 0xc3430287451266) (w 0x23b42c5879d0fc6 0x23645e180230972 0x8a019c7c10066 0x220c019804b834a)) (q (w 0x1f8c1e381248067 0x190c3ab8751147e 0x2a4431f86010cc6 0x17a43ce8bc3061a) (w 0x1b60d287c080cf 0x8c25c88ed00ce 0x37c67187c080cf 0x22d43ce807700ce)))) (q (q (q (w 0x220c0198023091a 0x19e008822a8067 0x2bc2043c0110d65 0x445a440c98022) (w 0x4b60088292824b 0x1ec2097c011047d 0x4411341658022 0x74e008892c83a3)) (q (w 0xcca0eac01106a5 0x4433542278022 0x8be00889d88457 0x34211fc011048d) (w 0x441b540d18022 0x92600882e4848f 0xd7a128c0111241 0x4422242938022))) (q (q (w 0x2ce00880b28553 0xe0a0f8c01103e1 0x4420442af8022 0xcce008836085cb) (w 0xca008c0110495 0x12c16c80230342 0x4c41638cb48047 0x14d2025c48d0067)) (q (w 0x1c7c49980a9036a 0x1c5c386870b0ce6 0x6243bc834d0a22 0x3a408a813d10da) (w 0x306c01083bf0116 0x42c3f1804b11b2 0x23945e18979091a 0x11ac44187c11142)))))) (q (q (q (q (q (w 0x12e4678023116a 0x141c54a80d10589 0x210c65a84b10216 0x61428840a9891a) (w 0x1f8c1a688e10152 0x233c45a846b1786 0x6e4054881481a3 0x8c068886d022a)) (q (w 0x32b406d83708153 0x1c5c0808a3f03f2 0x1f8c1a685110cb2 0x22844728bc30532) (w 0x23640d788b508d6 0x32d4085849a81a3 0x2a4068886d022a 0x12c4678023091a))) (q (q (w 0xf3a025c8830f82 0x233c47688b508d6 0xb1c038404b8096 0x12c011848d1272) (w 0x1d12025c8cf084a 0x2f0c2f486011826 0x8c00488ed061a 0x1c412d886c80e3)) (q (w 0xa1a038c0231106 0x8c098875b02b2 0x238444480a991b2 0x24476830d00e2) (w 0x6f2004c0231106 0x244368bc3097a 0x211c1c8813880e3 0x2384038811503c2)))) (q (q (q (w 0x1c63e0804b0046 0x2a2068c4bd11d9 0x23843f1833d026a 0xa0417f886d0532) (w 0x1f04025800900e2 0x33ec19880d080e3 0x1f0400480710046 0x62409d40098096)) (q (w 0x75c65a88188097 0x236416483af01d2 0xd343af84010d5e 0x23b43f1848d11ee) (w 0xe9c43682991976 0x240118bc31106 0x1c62d281fc8047 0x233c00480410045))) (q (q (w 0x8c0d280088047 0x28344a287228013 0x14d2011c301068a 0x1a9c357871f0ebe) (w 0x1dac46940418592 0x253c054c00311c6 0x3460048bc302d6 0x225c36380cd1661)) (q (w 0x28fc337846b0cca 0xc46e8a190e2e 0x18a416580a8819b 0x142c001887d019a) (w 0x1e5c0688bc30012 0x572054c0090006 0x2a600480a9186e 0x2a6054802f0011))))) (q (q (q (q (w 0x33618086ed1419 0x346054820f0011 0x1f7206dc0030299 0x21f4469858b02a6) (w 0x240c001816b01b6 0x34606880a90012 0x36e0c38437055d 0x4062468b4702d9)) (q (w 0x141407b84ef0039 0x21f401187dc81ef 0x240c0b68acd0047 0xc0548bc30202) (w 0x1eea054c0d10012 0x48400180b10866 0x2a4246898301a3 0x2a402b83170012))) (q (q (w 0x2400188c90012 0x178459789788203 0x2408080530722 0xbd41f841018152) (w 0x260c4bc87bb0216 0x1afa09ac48d0006 0x1c8c18085e9023e 0xc19f813511c6)) (q (w 0x14fc308411f891a 0x42c2e981c3099e 0x18a457189830236 0xec456c8cb50632) (w 0x45440a85e30bc2 0xc246811f01a6 0x9a08dc43b00ae 0x15c0018c350046)))) (q (q (q (w 0x2f0c00480a90202 0x2405481010236 0x9e17f85988047 0xa840e9844b1999) (w 0xea467b85230216 0x8a02bc48d0e4e 0x364a054c00905ce 0x2efc3a587210ed2)) (q (w 0x238c57088d3035e 0x406001887d129e 0x46e00181a11191 0x8c0048bc30201) (w 0xbbc46941018152 0x159c02b8628823f 0x15e1ad850b1be2 0x238c3dd84fd06f9))) (q (q (w 0x1e5c46980cd036e 0x2a45e180570006 0x46c08080090046 0x6402bc0090046) (w 0x296c59840a98046 0x238c0d78299067e 0xc21d82e71056 0x1c4c6e48776819b)) (q (w 0x27443dd86c502fa 0x83c62c87dd09ea 0x20ac47180cd10ce 0x10ec00188d30502) (w 0x24011805705ce 0x28a2004c0a91786 0x50c011c7790e16 0x1f041d1886d047e))))))) (q (q (q (q (q (q (w 0x14476862709be 0x24461850b11c2 0x110c4b540058f3a 0x3c2ca86990b26) (w 0x37c26c84e1127e 0x15e18682990bd2 0x7c2054c00902e1 0x380c2a9821d0b56)) (q (w 0x33629782ed03c2 0x18ca080c00911c2 0x46e186893f0d3a 0xaac08e805d053d) (w 0x169416882d70bae 0x1d7447a84cd066a 0x1c74091884b0df2 0x1f8c07a81430cb6))) (q (q (w 0x2445a88c311ca 0x236425c88ed0f3a 0x19fc093405d83c2 0x40402e88e0823b) (w 0x1446780a910da 0x9fc46140059106 0xc543f1405d8012 0x22d400488c308d6)) (q (w 0x29ac00541018f3a 0x1b6c36c8a3f1222 0x107c20e88d70dc6 0xe3c03d41278846) (w 0x1abc51f85cd0026 0x1bec379834b068e 0x1a3425d83b501ca 0xa6407d8057024e)))) (q (q (q (w 0x4e03b8c8f0bd2 0x1f043bc80df02b5 0x233c4418187031e 0x1ffc36f8d7a80af) (w 0xa7433081ad0062 0x1dc04a812b056e 0xc6364830d01be 0x6b43fd89c91ab5)) (q (w 0x19ec01880f9144a 0x136427086e70806 0x43f1403180ee 0x16ec5538a6b0d1e) (w 0x1a2448889070e6a 0x1b8c36d86d90dc2 0x108c20f841d07ca 0x17a400488c311ca))) (q (q (w 0x1b3c01486388003 0xd2412c80d90d26 0x1d740958123154e 0x1be433289110dbe) (w 0x101c37d86f30dee 0x1a3425d87e301ea 0x323c2f480310002 0x230c299801300ee)) (q (w 0x40445088e50012 0x22d4002805d11da 0x136c4bd40138f3a 0x374a014c5e909aa) (w 0x2a6c29c82dd039e 0x1a2438f83290eba 0x1bec37986f70df2 0x2ac434a87e3080e))))) (q (q (q (q (w 0xa4000868d0976 0x12ac17d830b11c2 0x6bc055858b1112 0x323c00988d9052a) (w 0x1dc02e88ed0bd2 0x239445088b5000a 0x600488c30f3a 0x24461827f11d9)) (q (w 0x1c2c5148806800b 0x230c02881430666 0x17e406b40138012 0xb540318adc8063) (w 0x1d440f086650666 0x3c319829710da 0x17a406f830d0236 0x25fa007c8d90b16))) (q (q (w 0xe8c43683330106 0x23e4105405d89a6 0xb540ea836f019e 0x23c40582ab05a2) (w 0xbcc0f080db0666 0xc402e4063830e 0x4002888311c2 0x1946ae405d8f3a)) (q (w 0x25041a84065877a 0x19400488c30746 0x1a2c35a86d311ea 0x1bcc396875704ae) (w 0x6bc1ec82bf0d02 0x239444482fb0616 0x80c466875480cb 0x18dc3ab86cb0e3e)))) (q (q (q (w 0xff42d38ab1099a 0x222417d830b00ca 0x17401888d90b16 0x41ec80050bd2) (w 0x12000c79d11ca 0xd42000c00103da 0x48c66b842901ea 0x96447a8aeb01c2)) (q (w 0x28fc33286910d6e 0x228449989070ea2 0x18043a2844311ca 0x230c3ce85e90002) (w 0xc600288b50012 0x3234176839913b9 0x274c3a886890996 0x14bc3a683290e96))) (q (q (w 0xbb406683da80bb 0xc3c43640659186 0x13cc12082db0212 0x37c31c87c10d26) (w 0xeec3fc8399073a 0x2f5c1c288d7076e 0x1743bc818f00ca 0x22942db85a5140a)) (q (w 0x220c2fc88e51142 0x24cc4838751147e 0xca43a589d30e8a 0x1c4c50c88cf0e9a) (w 0x230c2f486010e9e 0x119c2c884190012 0x17646c852f116a 0x17463584070fc5)))))) (q (q (q (q (q (w 0x241c3ce88e10062 0x18043a587210e8a 0x22d400080050bd2 0x323a018c0091186) (w 0xd2c065846100e6 0x3ec0e285fd12d6 0x19443687450e56 0x230c47288a1019a)) (q (w 0x2445a88830bd2 0x1d7c332808880bb 0x323c4ba840304b2 0x2394450805d00ee) (w 0x2445a88e11186 0x1e7418582fb11b2 0x17601880050002 0x24cc22183290a95))) (q (q (w 0x162c55287450e9a 0x230c47288a100ba 0x2445a85e90002 0x14018830b05f6) (w 0x2384004806480bb 0x156406381e880cb 0x1de42d287ff013a 0x21b41db83bb073a)) (q (w 0x2f5c46b84cb127a 0x2284032800b07ce 0xff417d82f111ca 0x28fc344874508ce) (w 0xca43a589d30ea2 0x233c27981870e9a 0x17f43a787131432 0x230c45a85e90b22)))) (q (q (q (w 0x14bc18687c10012 0x14000879d11c2 0x32343aa81948017 0x23641cd8b15114a) (w 0x274c39083290016 0x1d143a5874d1266 0x1742c884670bfa 0x220c2f4800111ca)) (q (w 0xc2c17d879d116a 0x233a005c0050062 0x21b4009c0630026 0x1e7400787c10746) (w 0x2224007c5f901ae 0xc62fc80d711b2 0xc2c5db86770295 0xe84364807a80bb))) (q (q (w 0x1d043aa825701c2 0x1f0402e886d0026 0x1c841948031061a 0x1abc3448a3f1266) (w 0x1d443a2874b0e9a 0x35c46c858b154a 0x17e43ce88e51142 0x1400083d90bd2)) (q (w 0x3c002401391c2 0xc60188004801f 0x3842e3842b0ffd 0x1d0429c82b51aee) (w 0xbec00781af044a 0x228406b88d90062 0x24461879d11ca 0x28fc48888e10bf2))))) (q (q (q (q (w 0xca43a587210ea2 0x4c2c885fd0e9a 0x142f488830016 0x6cc3fd400b8002) (w 0x1ad433386310292 0x3ec07c83511116 0x281447a825905be 0x24cc37283b51c46)) (q (w 0x1d443a28a3f120e 0x12242f488e51142 0x1ea007c0091186 0xed41a586f3082a) (w 0x17a414c80fb038a 0x96444540138912 0x241c4998e2311ea 0x1bcc00b8d9a8063))) (q (q (w 0x122427987e31c46 0x1c2c50c88cf00ae 0x4c43680cd0062 0xbc4186852f0f82) (w 0xe7c3008d1111b2 0x239445a800f177e 0x142f480010f3a 0x230c00588e11106)) (q (w 0x3c55240138012 0x17a42fc80d711b2 0x43ce800b0026 0x35c46c400b800a) (w 0x14210800a801f 0x1c8442540018002 0x163a2874b120e 0x184a005c2910421)))) (q (q (q (w 0x1a7c3e8401385fe 0x16a415982b10916 0x86449484a710da 0x1c2c51f89070286) (w 0x1a6c28983bb0e2e 0x2446188a111c2 0xdea00bc8b508d6 0x7940c48b93024a)) (q (w 0x1a3c4b6877905b6 0x6a43ff886d0996 0xcd41d688d9005a 0x214c15982b10916) (w 0x24a425389ab0b52 0x24cc10c89d30652 0x1abc3448a3f120e 0x1c5c385870f0e22))) (q (q (w 0x238434d85130776 0x23b400088e51142 0x22d423580091186 0x4f200bc883002e) (w 0x1c2c51487790312 0x1f8c1a688c30c8e 0x36fc256402d812e 0xb3c47d861d039e)) (q (w 0xc648689071266 0xde41448373025d 0x914495819c80af 0x329402b828b039a) (w 0x6243bc8dc909a6 0x220c47680510242 0xc4385813d0002 0xd3414c88c305e6)))))))) (q (q (q (q (q (q (w 0x2400b80970fc6 0x2382018c8e10002 0xc402bc86d0666 0x1440008883012e) (w 0x2e8c1644031802e 0xa641b88699121a 0xc400b805111b2 0x18e652822e80bb)) (q (w 0x1bc4032c4890981 0x26a41a7861512ea 0x1c2c33889330692 0x163c2c683290b7a) (w 0x292c21c870d0e22 0x18c2698a010a22 0x1f043bc84710506 0x4f43f1817f0312))) (q (q (w 0x14446c88e51142 0x8840a7849a80e7 0x8ac155849101aa 0x20442e82c51aaa) (w 0x230c4708073011a 0x1ce000800911da 0x5c018805d10da 0x1431940179106)) (q (w 0x239401083fb11b2 0x73c176800a800b 0x28a416788d90ef2 0x1f0c07686af0b16) (w 0x23dc1a684db0ebe 0x239445087e312ba 0x22d423588e10446 0x252460f400b8532)))) (q (q (q (w 0x2c048877911ee 0xa4a005c8b50002 0x5fc436885d086e 0x67c3e087e30016) (w 0x431388e1000a 0x142c00488c30bf2 0x31843004005916a 0x1c343858911120e)) (q (w 0x14441400b9432 0x11c45084005802e 0x1f043bc84df02a2 0x4f4000817f0312) (w 0x402888d90b16 0x5c4418005012e 0x24ec1c240058002 0x7dc2524021954e))) (q (q (w 0x169c1dc8c8f0c6a 0x88c26d802112d6 0x11ac2f480e50016 0x22d447288a110da) (w 0x3c2018c0091186 0x28a42d4870b1266 0x1f8c13687790ea6 0x5fc01880c9047e)) (q (w 0x88c01087c109b6 0x189c2f4819f0016 0x17e400088e51142 0x11ac28580091186) (w 0x1400b8883116a 0x8602883c48017 0x2a007c889001d 0x1600280170042))))) (q (q (q (q (w 0x230a005cc5102e5 0x50c33640179bfa 0x1c2c0a188e08043 0x4143bc886d183e) (w 0x3a444187e30096 0x230c45a8001000a 0x41402b40318012 0x2446180510fc6)) (q (w 0xc4025c001012e 0x12018c0051106 0x2fba00bc009002e 0x1761928c7b1296) (w 0xd242d880eb032d 0x1c4449989d30652 0x40c2cf870b0e1e 0x17446c87e301fa))) (q (q (w 0x8b423588e51142 0x2446188e10456 0x290a02ec0e9116a 0x18e403780e302ce) (w 0x3f408183490d26 0x24cc19480eb0fc6 0x1c5c38587110cde 0x134c27e8a190f82)) (q (w 0x2384115822d00ba 0x230c07488e51142 0x21b400488b508d6 0x1444188ed002e) (w 0x8f4005407b8062 0xa4c19180c9066a 0x23843e0822b02fe 0x142c0008627033e)))) (q (q (q (w 0x5c43685f9116a 0x14074888300f6 0x20467488a28017 0x1854032401780c6) (w 0x16f41a7817512ea 0x24cc19485350692 0x1c2c388858d0e3e 0x144452584390e1a)) (q (w 0x8b400b84d31402 0x41443688e10456 0x1f8c0d7828308e2 0x8d41f788d90ef2) (w 0x239445088ed00a2 0x2446180e90002 0x2c0078030802f 0x1444180170bf2))) (q (q (w 0xa2002c00b0062 0x110c385400b8bf6 0x137426b85130d62 0x9c2007c46b0c2e) (w 0x3c26e84d70696 0xa623582f90612 0x2dfc133840f0175 0x27c09982eb00ce)) (q (w 0x5fc0488291046e 0x41432380228063 0x5bc3f1834d0062 0xa43e0817f02e6) (w 0x447288a109a6 0x142c00282f11106 0x8e45a80091186 0x8c50c8a830e15)))))) (q (q (q (q (w 0x8e45a80091186 0x22d4235802111c1 0x24011886d1186 0x3c2d482188043) (w 0x5fc28987c10e16 0x220c00088e51142 0x11ac00488c3000a 0x8643854023916a)) (q (w 0x11ac00785130b52 0x2645be8216801f 0x4cc68b80a3013e 0x832014c1730456) (w 0x127c1bd85d906aa 0x176c051803b03aa 0x1f040b9802910ba 0x134c02e8023001e))) (q (q (w 0x220c00088e51142 0x21b4010800505e2 0x23b445a88e10152 0x58a007c0091186) (w 0x290c1ce802b0de2 0x1f8c1f5806f01c6 0x3ac118868f0436 0x24cc22183291ae6)) (q (w 0x28643858711120e 0x1447288a1001e 0x24461802108d6 0x2c4fe400f916a) (w 0xdfc03a8335191e 0x1f0411f817f0ef2 0xc3417d830b0c4e 0x228400785f90bd2)))) (w 0xbc4441800111ca 0x230c28588b5000a 0x2a443680210012 0x17)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644243509),(1,2040039),(2,1116946038197289013),(3,1491011),(4,1761333),(5,1117002665260744757),(8,869298644212678696),(9,3210026231940245561366),(10,1121514516997365801),(11,614079015128985963601546518551),(12,15369576601),(13,12953264180),(14,14631420108),(15,14765039668),(18,153933305790469),(19,1441187618577883165),(22,5030567480798071975848216052957206),(23,16711745608),(25,9150616503086199988377),(27,557135585493246925617446846596),(28,84121834545192),(30,138548733771828),(32,250083837499314447520702390294),(34,15237402448290925191172),(35,436884902009806879),(36,16711680064),(37,9150490390191468249111),(38,139101711081605),(40,16644874441),(41,1121514518138265747),(43,614087175673727037342661124136),(44,548888),(47,53331683303486),(48,14832746653),(51,12483674284),(52,30),(54,136354543099932),(56,8620596078158514121603602668920840),(57,5030535291938829851245946807328790),(60,136904634278012),(62,136354811420724),(63,16711688316),(65,110510113611816),(67,106115557081140),(69,84121834528808),(72,84122371432488),(73,8560226109437798195345),(75,110511187370024),(77,2150175601326982523297768071733273),(80,1121520016971981000),(82,1139537705760907317),(86,10551893428619366842385),(87,1585335794821308445),(88,16710631448),(89,120958561230900),(90,16913473660),(91,106115556941876),(92,673463562138358127847624810504),(94,140754468765915),(96,16710819895),(98,12617965620),(104,1121482079390670901),(105,16711598134),(110,136354810216500),(115,58491711198742370810111272035281084441),(120,7748189985644614423047374272561183),(123,1031448024693031127),(132,25636069431),(133,16980353230),(136,100615582834820),(140,968374534258720808),(142,84633957858883694156234772),(143,8486529147952110690345),(148,292764215905853460),(150,139100905914420),(152,15369691269),(161,1860113651978657832),(162,127008962437172),(163,4612122915425166286873),(170,123160269398222),(175,1245208),(176,1139511322648936488),(178,139103322054790),(181,16711983144),(182,16711942240),(188,549473241480249366),(189,1603402420401627172),(193,122108259965006746925654056),(204,1835104),(205,176478126530639),(209,139103322161207),(210,15101255837),(213,549492487027695647),(216,1044926384022028328),(221,95118829191208),(223,90718635196456),(224,125905154768936),(227,123705594920990),(228,75264081870698852899004457),(229,1026915284114505769),(232,97868213100596),(234,106115691372716),(236,100617059360808),(237,96218475716648),(238,127005338427432),(239,100616522227752),(240,127005875298344),(241,127004801294376),(243,16845865012),(245,103366643712052),(247,70126183859667699789512744),(249,4095614067615927246870),(250,1067478469435760772),(256,1121518367436030152),(258,128104984256552),(259,1049422835011190824),(260,792724804889280552),(264,1044931881714384936),(265,1044931881580167208),(266,1819630178432196661),(271,11946721332),(274,111234309941232262392971305),(275,9445872497402972569652),(276,2398261396959851085832),(281,1116946039270989849),(284,1153060604707446836),(285,1139536063540469812),(287,1153027619761135761),(289,3579028672358394355737),(291,1031430430359216180),(292,12819341489),(294,12617809972),(295,12282388532),(296,15100780697),(297,12550823988),(298,262470492037476332793661702193),(300,25636610095),(301,1013416031312617512),(303,126045754160329825961934879),(304,87971198967848),(305,1135044010664624329),(306,103366375276596),(308,3210026229191600709640),(311,175926222905385),(314,12282265652),(316,11946795060),(318,63477857745099374882861627959268556846),(323,1040453574142926980),(324,106114751782952),(326,106114751766568),(327,15502680127),(333,16644489303),(335,71939609689777462985670839),(337,68726725288027),(338,124807187562548),(339,15235055668),(340,968384434159108228),(342,1049454175321554996),(348,950360136890761268),(349,12617924660),(350,139101174423604),(351,1878069770868662313),(352,108314512900148),(354,9798992004),(355,1117010915356762244),(358,140754468184116),(361,9150021953708620177433),(368,9445872513899270996140),(369,126035017979635242799374362),(370,968374537145172100),(371,16711753768),(372,983009019209995691254937231378),(374,128108608659496),(375,454916893040893993),(377,128108608430120),(379,9187509982985469501492),(382,1157564206884790324),(386,4612235513111626752041),(392,139100503121972),(393,4058720585516493291561),(394,29319661219451688064376857),(395,138555177042112),(397,563000535318519837),(398,12282150964),(399,563005483121082399),(400,139101174472756),(403,12617670708),(404,3481969),(405,16979828788),(406,563000535318716445),(407,2213848002167801323525),(413,139101174382644),(426,1040437629077045423),(427,68725986730013),(428,12819284141),(443,16644751542),(448,105565398417460),(451,11007057972),(452,125906027847732),(453,14161313844),(454,138546787024920),(456,84122438541352),(457,68723839303711),(458,100616052613267),(459,391848905400557590),(469,563009331411771440),(480,16711860310),(481,1572928),(486,110510717607976),(489,228702781145129),(490,116010758905988),(491,982999348172468244482850267161),(494,17614238568164833406926900441416704025),(496,47830702170131),(497,8781695141206379520040),(502,100614239846440),(505,125909182521497),(506,16711950460),(507,8265006121922510110760),(511,125732196404564360711020585),(512,563005484932980767),(514,103363018915880),(515,1540278906819698713),(517,118209781997620),(518,1753174),(520,436889300391919657),(521,2878016373705731522564),(523,125357748543620),(525,1121465033202081845),(531,125906362728488),(535,436889300391763999),(538,139104865673312),(542,1032472520945181810018459394054),(574,125358755610756),(577,136904231616637),(586,118210788794515),(597,563005482315620381),(604,16980385985),(606,16980386007),(626,7139715221655244070559828821950492),(634,436884901539864605),(635,47833654960135),(639,1860034479222153238),(673,60479649685566),(680,136354543149262),(697,563003284097769503),(705,5838921759),(706,495443792129089561),(715,563017030409396301),(718,15385575404921151725609),(720,130307430383788),(732,1121521666641133632),(750,1771072098453726347272),(763,139104932896993),(793,208915598712892),(796,1823994134176776196),(803,227054990114838),(815,3449113),(818,3547417),(824,3383583),(825,3547423),(831,1117002668414541833),(833,3449129),(838,262472305979671133941301526556),(839,1783483730447679532),(850,16979828883),(861,15369691337),(867,3547457),(874,1819512527936528437),(875,23623114829),(883,14610298737421724516418),(890,3449175),(894,8744783632613741494404),(898,1040449725516685447),(905,3514721),(911,3416421),(919,391842307055493139),(932,1031448572636463213),(937,68726859366448),(959,8412152194057900466201),(993,68726725001276),(1008,562997786539647001),(1018,1040455223410835663),(1027,1117003217700716560),(1052,436899745752383536),(1063,15385147566807593812028),(1064,16040706239),(1069,60479649742910),(1070,1116993323170717828),(1076,106115154288692),(1103,562997785868541983),(1105,136349240836228),(1120,32946955232168386186657838),(1144,18858385500),(1146,25636610110),(1147,210015109963807),(1149,25636266046),(1155,3383639),(1156,139103322128580),(1160,3416445),(1165,1071984270166614182),(1166,16912449632),(1167,1135030266232430748),(1170,76171477229694629965070496),(1177,3383679),(1184,1540278906014392345),(1187,37782916652445147639242774),(1188,3137889),(1191,16980582593),(1196,21542740048),(1201,210014908719159),(1209,15906668685),(1210,262470492037476332793191841836),(1212,1802455),(1215,14765596806),(1217,16980263069),(1218,175926222970897),(1232,25636331582),(1236,47522050972915565068371924547673440273),(1243,3121509),(1251,563000535318757431),(1254,15054128489496454905885),(1255,4501397412237050896409),(1256,175926222913567),(1263,4612140929822199373853),(1274,175926222970928),(1276,8560329695528098078856),(1281,139103456469188),(1282,188022327025683),(1289,436899745752399932),(1293,4612235516959917588540),(1295,16643711031),(1298,15089828501747556081668),(1300,23623114769),(1321,1002816059322052934992117514246),(1322,10920927390936103985190),(1327,227053513662486),(1332,15435751479),(1334,2398346971949840908308),(1339,1261048031395127301),(1354,15369732229),(1363,1711436586065240109),(1365,1441187619047702545),(1368,67077457436713),(1371,1761476),(1382,16711950529),(1388,14430027926),(1392,16711983305),(1393,109413689344135),(1405,14093983877),(1406,14765072517),(1418,563009333223882800),(1423,563000535318757407),(1426,131403921899695),(1433,562985691576139807),(1434,100617260679231),(1443,16980386002),(1445,210015110045727),(1447,1135033560404074557),(1449,68723839205407),(1477,175926223011881),(1478,24696938544),(1479,563017030140698653),(1483,68725987049534),(1498,16040730801),(1503,208915598712924),(1505,1761373),(1508,127008492937417),(1513,14765711556),(1519,108312969494662),(1522,10920927381589449711621),(1526,563017030879158301),(1534,21542944830),(1538,67074571878460),(1539,549474892828336157),(1540,1139540462862303419),(1541,8781690634858913194150),(1552,8191322758107861549202),(1556,7933045760948068229145),(1561,60477501997087),(1562,16980582625),(1566,14430052485),(1571,391848905400516633),(1589,1603336998251765833),(1593,10738671751),(1602,3579060207452061687830),(1605,262470492037476332790507159556),(1608,86441627476100410050322454),(1610,563003285842878486),(1611,123708011389064),(1618,14765596805),(1626,118211594543254),(1627,123708011389078),(1636,210015110045751),(1639,138003609215111),(1640,14899929223),(1645,139102650998985),(1646,1153060607593439420),(1649,15101214877),(1670,22951944259),(1691,391848905400516639),(1737,1603350193599184932),(1793,1044962122310992038),(1807,9150274191577006022788),(1809,1540281106178498585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695699 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x404b805100ad 0xb2007c8830016 0x2c000804b0012 0x1ca007c00f1106) (w 0x3c0058883002e 0x4141a68040802f 0x6bc00b886d0532 0x1f8c46188a1001e)) (q (w 0x2c004805111b2 0x144426981728017 0x23d411e875d0e26 0x1de419a81d508e2) (w 0x21b4492823f06fe 0xbc42858627113e 0x17e43f180091186 0x2c18687c102fe))) (q (q (w 0x160008883000a 0x322a005c959004d 0x66c23280e30bde 0x9c0058129180a) (w 0x41c07f833f05fe 0x10bc3f1400b872e 0x2ff41b3400f916a 0x387a00bc5e90502)) (q (w 0x18ac66e4021810a 0x1f0417884fd1306 0x15cc27a804711da 0x141ad850b0fc6) (w 0x7fc021843c800b 0x1a0c194822514aa 0x1afc36086c30e3e 0x6bc14082ff1716)))) (q (q (q (w 0xfe45da82108047 0xa60048376804f 0x230c00280a511c1 0x96c000402b8012) (w 0xb60148005119e 0x26a2018c1390001 0x1d7c270827b0ce6 0xd145a58b1f1666)) (q (w 0xac476803101d2 0x6043bc87c105fe 0x2394450813d0316 0x233c3f1802d1106) (w 0x25d2018c001000a 0x9ec33980ad05c6 0x1d5c26c84e104e6 0x2c7c2f48b330ebe))) (q (q (w 0x1f0418083451696 0x4dc476813f0302 0xaac3bc8b4701aa 0xe440488491021a) (w 0x239445087e30062 0x40148005119e 0x233a016c02d1106 0xc60008005196e)) (q (w 0x134c2ea87491629 0xecc54a803515f6 0x11bc46c803110ba 0x843bc84ab0506) (w 0x12e41ca813d11da 0x22d40168029031a 0x860008005119e 0xd1400b802b11d9))))) (q (q (q (q (w 0x5e44187e3005a 0x2bf445140218042 0x6041ca8c9718e6 0x843e0801709e6) (w 0xa400288cf0002 0x12ac1f988d8802f 0x23b425c88828043 0x233c12880008053)) (q (w 0x16741e9402b800a 0xfcc44188d905fe 0x5c01684b909e2 0x1f040008005119e) (w 0xc401088ec8063 0x14467802d0f82 0x601580170002 0x1606f812910cd))) (q (q (w 0x1e643c7800b0f0d 0x1eec003887d000a 0xc00483c11192 0x294c0c140058002) (w 0x26c26e88f11426 0xc44b88dd0822 0x3e407780e905fe 0x1e5c00188af0026)) (q (w 0x1eea005c00310fa 0x4e000800306ae 0x1200bc94f0001 0xc3dd80170016) (w 0x5b400080090782 0x4c47140058002 0x1446480010006 0x662002c0010006)))) (q (q (q (w 0x16000800501a2 0x2e00080090781 0x21f2009c1ad065d 0x5e000800300f2) (w 0x2732010c2e70001 0x1c4c5c68d0d144a 0x1b0c36289070652 0xa045c58a6d0d7a)) (q (w 0x8417f801301be 0x40588013802e 0x1e5c00c88d28043 0xb9c1ec80030046) (w 0x1400080130042 0x1eea002c3570016 0x14009c0010006 0x2b3400040058332))) (q (q (w 0x8e02480008043 0x2010c0050042 0xc7c3ee402b87ea 0xc1c987dc805b) (w 0xac00082ff0063 0x160098021000a 0x4e23583150fb9 0x8545028a770c71)) (q (w 0x1c2c3638665120e 0x11ac27b85130e2e 0x8600188dd112e 0x8401ac2e7115d) (w 0x32143ee403b8006 0x4e445780e908d6 0x1e5c352839105ce 0xc46488e30076)))))) (q (q (q (q (q (w 0x10623a801c8077 0x41e0803b0009 0xffa01dc0170012 0x18e41cb86d50b3a) (w 0x225c14085dd00d6 0x1cbc4bf803f11ba 0x1340e488d3035e 0xc27e8021115e)) (q (w 0x38403582288087 0xffc2ce86d50c72 0x6bc397804301f6 0x25fc0e4803f11a6) (w 0x237401088af009a 0x1427e8003112e 0xec00080090782 0x2d40004021802e))) (q (q (w 0x11e65281c88087 0x2010c0210085 0x1f72010c02102da 0x219a021c003085e) (w 0x1341ea87dd1a6e 0x22ba025c9830006 0xc3cb804b0086 0x140cc82810002)) (q (w 0x8401d80010782 0xc47180170012 0x139428740098002 0x260158008802f) (w 0x24cc553825901e1 0x3254386870b1222 0x17a407a81470a26 0x2324457846b0fba)))) (q (q (q (w 0x4001889711ba 0x417380090016 0xc00988ae8043 0xae010800b0002) (w 0xee32e870d01cd 0x17e402384fb04c5 0x225c01d82bf11a6 0x2c015800311ba)) (q (w 0x400280090042 0x2c2002c00102da 0x66400480010836 0x2b340114005800a) (w 0xc2002c001000a 0x1400080090602 0xc566887c8003 0x260018034800b))) (q (q (w 0x2e00180051191 0x102010c4170589 0x1254162402388f6 0xc72015c7050796) (w 0xbf42f04031822a 0xcc08540358002 0xf401a848d12f2 0x5ac45a40338002)) (q (w 0xbb40ee891a8077 0xcfc42d88e10b4a 0x106000812d08d6 0x21b40208b47119d) (w 0x87c126803b02d6 0x640e082750716 0x64007403b8002 0x6417b400f8076))))) (q (q (q (q (w 0xc53488670002 0xa6a007c40d001e 0x66427885f70166 0x3e000840d001e) (w 0xcc00780b11105 0x4090801b007a 0x660008426801f 0xb92019c0b511d9)) (q (w 0x5ac3ce403b802a 0xb4c436403d801e 0xf423588830032 0xf635d816b116a) (w 0xcc01e83210499 0x5ac21a80010382 0x3c0af403d8066 0xc4c03886c28083))) (q (q (w 0x514436833f13ea 0xa0403b88e10a5e 0x1f445a846b1106 0x419540438002) (w 0x104021803c808f 0xba021c033086a 0x1234614804b95c2 0x13425e88c8809b)) (q (w 0xcc02080430006 0x415e403d807a 0x22d423582328087 0x12e4026c8cf00fa) (w 0x3c3ce804310da 0x253c0008033007a 0xa6a007c033007a 0x3c46188e1028a)))) (q (q (q (w 0xf605a80338002 0x1c2c33280250089 0x3ec23585130e2e 0x6401788c910ce) (w 0xf04020800305ce 0xf40198c35001e 0x232400180128033 0x10400180190096)) (q (w 0xcc61a800f0782 0xac0aa400f807a 0x25e409888e1050e 0x4e206850b091a) (w 0x233c0d2832d0f81 0x1034007897909a6 0x1e7450f88830026 0x4c00d879c8027))) (q (q (w 0x4e000804d0002 0x23843fa85510935 0x287c4618013091a 0x660e387a08027) (w 0x372012c0010061 0x2c4009c0010026 0xc6241800e8057 0xce009802b06b6)) (q (w 0x334416280530f2d 0x2b8401980a101ee 0x4c001840d0262 0x134c0d587dc8067) (w 0x23242f4848d0936 0xf600780130006 0x219c2fc8b4f138d 0xf40d2897909a6))))))) (q (q (q (q (q (q (w 0xf60098003001e 0x22f2020cc291191 0xf60098003007a 0x102021c16b0025) (w 0x2b840178003091a 0xcc00980050026 0x4a017c03d0086 0x4a017c02f0782)) (q (w 0xc433802f0182 0xec0b5402f8026 0x4c1278389081a 0x142c01840338002) (w 0xba018c35b0026 0x12c00940338066 0xc5405787a08077 0x7ec343846b0e26))) (q (q (w 0xb4413a81cf034e 0x1dc0248869048e 0xcc018803b0056 0x10c009824f001e) (w 0x2d4a015c001005e 0xc3ee802f8502 0x2c021800f0026 0x7ba005c0130056)) (q (w 0x19a007c2c50116 0x8e40ed812d03d6 0x401c82130362 0x6c40ee812c8027) (w 0xb14007808b080a 0x3e00083870026 0x87a009cc0900cd 0x415d402b8002)))) (q (q (q (w 0xce000824c8063 0x94a01dc001049d 0x4190403d8002 0x10e00082648083) (w 0x21a022c00104e9 0x413c404b8002 0x146000812c809b 0xa9a029c0010549)) (q (w 0x43bf40578002 0x18e00081d080bb 0xb32032c0010581 0x4188406b8002) (w 0x1c6000831c80df 0x89a039c001064d 0x415640758002 0x1ee000838080f3))) (q (q (w 0x8ea03ec0010715 0x41c640818002 0x21e00082b8810b 0x7a044c00110d1) (w 0x405b401f8002 0x6e000801a8117 0x79a046c0010675 0x40df408f8002)) (q (w 0x25600080b28123 0x81a04cc0010375 0x4062409b8002 0x27e0008404813b) (w 0x462050c00102c1 0x400840a38002 0x296000840a8023 0x2382000c00107d9))))) (q (q (q (q (w 0x2742054c87d159a 0x24401540ab8502 0xb1408b807a8123 0x1ee01d80a30122) (w 0x194162816904c1 0x18465a8113021e 0x18655b8979091a 0x15bc0ee85ab1815)) (q (w 0x3c02b80510216 0x2f7c0328c3d010a 0x44c08782c70802 0x18ac03087e307ee) (w 0x134c55b88d910da 0xbbc005879d12f2 0x3e00588d910da 0xbcc4fc815512f1))) (q (q (w 0x22d440388e11792 0x1af44c2877900ba 0x1f8c43680f314be 0x11ac12140578016) (w 0x21b419f87e300ae 0x220c46788c3001e 0x233c02e879c801f 0x2c007807b004a)) (q (w 0x2524084400f9186 0x168430840258a26 0x2b6202bc00b0082 0x30f402080730552) (w 0x1154144826a80c3 0x17d4667850700ce 0x82202bc0570be6 0x3082032c28d0132)))) (q (q (q (w 0x104039848d0036 0x81413580668133 0xfe40468033007a 0x42c04c844b08aa) (w 0x19402a82a900ae 0x30f4162806100b6 0xce0208073079a 0x1cc01ec09f0589)) (q (w 0xec008803080af 0xd345e18b9680cb 0x19e47688cf0fc6 0x174033806510d9) (w 0x6c3ce88c3119e 0x2382033c00b001e 0xb841b7821105e6 0x16c047800b0082))) (q (q (w 0x20c019806106b2 0x194020805719b6 0x14ac13e80528067 0x78c2ac871f1266) (w 0x2384386870b07a2 0x17c01285a50b52 0x22d423585430a26 0x15c436834d0066)) (q (w 0x10446c88a100ca 0x230c00588cf0fc6 0x1e7402e800f00ce 0x2c007801b119e) (w 0xce1788030801f 0x1e2020c317001d 0x178c2f0848d0c12 0x3c1e0897905ce)))))) (q (q (q (q (q (w 0x247c10040418082 0x2c23e405392f2 0x22c039803d001a 0x36007804105ce) (w 0x14c4bc891f02a9 0x253c006800f05ce 0x3c1e08041001e 0xec05282e4801b)) (q (w 0xf63c38015802a 0x2c001811f0161 0x178401a86288083 0x34020803d001e) (w 0x2c006805d001e 0xd6c02e80b0806b 0x3400780350016 0x103400780031192))) (q (q (w 0x3e00588d8801b 0x1bc000811107ed 0x6042879d10da 0x7640ef805100ad) (w 0xf600588d2806b 0x1b9a020ca1f0019 0x5e36b801705d2 0x9dc18183dd1071)) (q (w 0xd0c19c868e80a7 0x1762f88c0680b7 0x197c38989a1002d 0x1b04362819b1266) (w 0x174347826f0d7a 0x14c02d805307c2 0x5e47288a107ae 0xc40e58609003d)))) (q (q (q (w 0x178401d8045009a 0x6c3ce401f8016 0x24c1d2801c8037 0xbcc0c9802313f2) (w 0x22d404b813d11c2 0x11c31580bd0f3a 0x95200ec00b010a 0x23042df85370736)) (q (w 0xca44b189a10b82 0x1c2c388871f1266 0x144c01285a90e1a 0x74235854300be) (w 0xb0c003800f11ca 0x1612003c883067e 0x3407d8c4703e6 0xbbc003401d867e))) (q (q (w 0x1e441801d001e 0x201c06140018002 0x9742358267116a 0x1de4269845d00ea) (w 0x28a428785130322 0x23840a182d10e16 0x23b403580350142 0xec31580010242)) (q (w 0x6006800710da 0x1f8c35e825f0d7d 0x69c470828f06ca 0x16404e804505e2) (w 0x1f02011c281001e 0x8c476806b002e 0x21b431588830002 0x4f2000c00d000e))))) (q (q (q (q (w 0x15c3bc803902fa 0x1f0438982f11452 0xcfc5c7875d0f86 0x3c2c588831992) (w 0x220a003c5e90f3a 0x400680070fc2 0xbc459a87c2800f 0x1f0403181d90062)) (q (w 0x220c4368b8f0076 0x17a4003800f0b16 0x118c3a940078002 0xc141d589750b4e) (w 0x220c14085970546 0x162c55888a111ca 0x42f48007001e 0x1e177887c8003))) (q (q (w 0x5e005800311a5 0x4e438580e90c8d 0x178c235809b0a26 0x3419f87970012) (w 0x4001887d0006 0x2400e887c8013 0x5a004c0010006 0x240008003000e)) (q (w 0xc00f8866800f 0x3a464280688013 0xd445782d508d6 0xc43382e70076) (w 0x400383170092 0x1c18b8009001a 0x14400940018002 0xec04688ec800f)))) (q (q (q (w 0x1fc000804110da 0x2fb43e040098002 0x3c2c5886d0112 0x242f480010082) (w 0xc0448866801f 0x5c2c58bed0f76 0x3c06080030bd2 0x664000800d0012)) (q (w 0x2602580308003 0x36005801711b1 0x428584bd1239 0xc6a009c40d001f) (w 0x6c44140179786 0x761ad807a8037 0x1f8c000801700d9 0xfd4000400f801e))) (q (q (w 0x162c5a78a1a802f 0x17e400081a5007a 0x5c00183450bd2 0x2c3ed401f801e) (w 0x6600c80008047 0xc1c50d833f10cd 0xc011858b0032 0x7c00780170bd2)) (q (w 0x6400a801c8033 0x22007c40d001e 0x16e446c400986aa 0x1444140158016) (w 0x213a00cc001001e 0x5e41cc875702ae 0x3cc5e9840111ee 0x1f043f18551069a)))))))) (q (q (q (q (q (w 0x424681a50fea 0x2a4436858b0bd2 0x541e18acd0036 0x4e009800f0002) (w 0xec00c80090151 0x103400780010026 0x21b2009c9df001f 0x3c2518c350346)) (q (w 0x9c1f140158002 0x20c17981e30792 0x6e5a7802c8033 0x2474001879704a2) (w 0x21b200ec0010a16 0x9443f187c113be 0x2474006800f0f3a 0x74000850b002a))) (q (q (w 0x3a00ec015001a 0x7e43687e30b06 0xbc46c989b70c65 0x1f41cc8031034e) (w 0x13cc67184a10bb2 0x2d3c4a340238002 0x162c007833f01f6 0x219c000850b123a)) (q (w 0x7400f80030046 0x42858015123a 0x30d40144015801a 0x76000850b123a) (w 0x8c3dd80130fb9 0xc00a801d11a6 0x7c069800b003e 0x59200ac0950027)))) (q (q (q (w 0x182a00ec0010032 0xa7c2e785d50dfa 0x2c9400e809115c6 0x427880a100ea) (w 0x7e00580130076 0x182c0bd85e7139d 0x127c01581f5034e 0x13c400a801f010e)) (q (w 0x4c01d80910002 0x3d427f871d003a 0x2e200fc00b001e 0x4741428aab08de) (w 0x11c3e087790cfe 0x193435e88b5068a 0x238400e84ff0cb6 0x543ce80f50052))) (q (q (w 0x142c48e87e309e2 0x2d1a012c00f0002 0xdc428829f0baa 0x9e00580130002) (w 0x242459285d5053d 0x25cc0538431000e 0x11c00084f10076 0x380a015c00b0026)) (q (w 0x1c10281f51406 0x2fc124825d0086 0x13c4013851f0056 0x11c05080910002) (w 0x2b8c00e803505a2 0x1c402a804f0076 0x94010800b0026 0x1f8c470801d003e))))) (q (q (q (q (w 0x2364009803b0122 0x13c400a879d0052 0x2c000850b123a 0x50420984ac800f) (w 0x1a0c0bb88fb17ca 0x1b0433889071266 0x30cc05585a70d7a 0xa04007834501ea)) (q (w 0x5943e0803f00d2 0x1e7446c83d90102 0x142c48e84f1002a 0x2c00380010052) (w 0x1a4134800e803b 0xa0400e88b500ee 0x13c400a879d000e 0x4285891d0052))) (q (q (w 0xcc18f87e2800f 0x4c01d800711b2 0x4402b40158016 0x220c47080130032) (w 0x31ac3464011802a 0x101c7118c910772 0x1bd43198bbf1282 0x1d64339871f1222)) (q (w 0x1e7447a875f0eae 0x3a408883350fc6 0x23840f0807105a2 0x142c0488011116a) (w 0x239401d800f0002 0x4c00388d91142 0xbc003400b8016 0x2444140078016)))) (q (w 0x2384009803b000e 0x2600b80078fc6 0xc00680230035 0xe00485f9000e) (w 0xc00380050001 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h47 h51 h52 h56 h58 h59 h63 h64 h74 h79 h92 h106 h108 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695699 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3994,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,(R u37 Z1882 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z176,Z4074,Z176,Z176⟩,(R u56 Z1200 56),(R Z2058 u120 120),Z3509⟩,⟨Z529,Z1513,Z2379,Z3742⟩,⟨Z816,Z1656,(R u101 (R u85 Z2736 85) 101),Z3921⟩⟩,⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z3303⟩,⟨⟨Z288,(R Z4097 u60 60),Z288,Z288⟩,(R u57 Z1251 57),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3569⟩,⟨Z565,Z1539,(R Z2482 u108 108),Z3778⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1734 u42 42),(R Z2802 u120 120),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4035,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z3333⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2299 u47 47),Z3616⟩,⟨Z619,Z1561,Z2583,Z3866⟩,⟨Z924,Z1797,(R u57 Z2923 57),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z139,Z4055,Z139,Z139⟩,(R u85 Z1166 85),(R u56 Z2017 56),Z3436⟩,⟨⟨Z473,(R (R Z4151 u51 51) u60 60),Z473,Z473⟩,(R u21 Z1467 21),Z2349,Z3658⟩,⟨(R Z692 u16 16),(R (R Z1628 u28 28) u64 64),Z2681,Z3895⟩,⟨Z971,(R (R Z1842 u44 44) u52 52),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1036 u92 92),(R u101 Z1891 101),Z3200⟩,⟨⟨Z180,Z4080,Z180,Z180⟩,Z1213,(R u57 Z2076 57),Z3515⟩,⟨Z533,Z1517,(R (R Z2434 u79 79) u127 127),Z3756⟩,⟨Z820,(R u37 (R u1 Z1666 1) 37),Z2753,Z3925⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z305,Z4104,Z305,Z305⟩,(R u121 Z1274 121),(R (R Z2194 u44 44) u59 59),Z3575⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1543,(R Z2487 u108 108),Z3823⟩,⟨Z894,(R u106 Z1752 106),(R u63 (R u56 Z2815 56) 63),Z3944⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4040,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z3378⟩,⟨⟨(R u1 Z408 1),(R Z4134 u51 51),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),Z3620⟩,⟨(R Z639 u5 5),(R u63 Z1569 63),(R Z2591 u122 122),Z3875⟩,⟨Z930,Z1801,(R u57 Z2927 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z151,Z4059,Z151,Z151⟩,(R u85 Z1170 85),(R u56 Z2025 56),Z3446⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u85 Z1482 85),(R u106 Z2361 106),Z3666⟩,⟨Z713,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2688,Z3901⟩,⟨Z982,Z1847,(R u63 (R u57 Z3106 57) 63),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4004 u51 51),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1040 u92 92),(R u101 Z1896 101),(R Z3209 u122 122)⟩,⟨⟨Z184,Z4086,Z184,Z184⟩,Z1225,(R u121 (R u106 Z2100 106) 121),Z3522⟩,⟨Z546,Z1527,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3761⟩,⟨(R Z826 u79 79),(R u101 (R u65 Z1692 65) 101),(R u56 Z2767 56),Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1938 101),Z3319⟩,⟨⟨Z333,Z4108,Z333,Z333⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2219 u108 108) u123 123),Z3591⟩,⟨Z596,Z1547,Z2537,Z3829⟩,⟨Z899,(R u106 Z1756 106),(R u56 Z2863 56),Z3948⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),Z3399⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1389 u92 92) u123 123),(R u101 Z2322 101),Z3641⟩,⟨(R (R Z670 u69 69) u79 79),Z1574,(R Z2641 u123 123),Z3879⟩,⟨Z941,Z1811,(R u121 Z2940 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R u56 Z1189 56),(R u56 Z2031 56),Z3460⟩,⟨Z517,Z1500,(R u106 Z2367 106),Z3716⟩,⟨(R Z722 u74 74),Z1642,(R Z2696 u120 120),Z3908⟩,⟨Z989,(R Z1865 u108 108),(R u63 (R u57 Z3118 57) 63),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1053 21),Z1905,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z190,(R Z4090 u51 51),Z190,Z190⟩,(R u57 Z1239 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3563⟩,⟨Z558,Z1533,Z2471,Z3769⟩,⟨(R u21 (R u1 Z842 1) 21),Z1712,Z2771,Z3934⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4029,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z1958,Z3325⟩,⟨⟨(R Z379 u16 16),Z4124,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1336 u92 92) u122 122),Z2276,Z3611⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),(R u63 Z1557 63),(R (R Z2563 u52 52) u58 58),Z3833⟩,⟨Z906,Z1770,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3953⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4050,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z3427⟩,⟨⟨Z462,(R Z4145 u60 60),Z462,Z462⟩,(R Z1393 u123 123),Z2339,Z3652⟩,⟨Z688,(R (R Z1605 u79 79) u127 127),(R Z2646 u123 123),Z3883⟩,⟨Z967,Z1818,(R u121 Z2944 121),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u56 Z1195 56),Z2048,Z3500⟩,⟨Z521,Z1506,(R u106 Z2372 106),Z3722⟩,⟨(R (R Z748 u16 16) u47 47),Z1652,(R u37 (R u21 Z2710 21) 37),(R Z3915 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1869 u108 108),Z3158,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u37 (R Z1888 u5 5) 37),(R Z3183 u58 58)⟩,⟨⟨Z177,(R Z4076 u60 60),Z177,Z177⟩,(R u56 Z1201 56),(R Z2060 u120 120),Z3510⟩,⟨Z530,Z1514,Z2409,Z3745⟩,⟨Z817,(R Z1657 u92 92),(R u101 (R u85 Z2742 85) 101),Z3922⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4017,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1065 85),(R u37 Z1913 37),Z3306⟩,⟨⟨Z290,(R Z4098 u60 60),Z290,Z290⟩,(R u121 Z1265 121),Z2170,Z3570⟩,⟨Z567,Z1540,(R Z2483 u108 108),Z3780⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1737 u42 42),(R Z2803 u120 120),Z3941⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z3337⟩,⟨⟨Z404,(R Z4130 u60 60),Z404,Z404⟩,Z1341,(R u101 Z2304 101),Z3617⟩,⟨Z621,(R u63 Z1562 63),Z2586,Z3868⟩,⟨Z925,Z1798,(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u85 Z1167 85),(R u56 Z2019 56),Z3437⟩,⟨⟨Z476,(R Z4152 u51 51),Z476,Z476⟩,Z1470,(R Z2351 u42 42),Z3660⟩,⟨(R Z693 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2682,Z3896⟩,⟨Z972,(R (R Z1843 u44 44) u52 52),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),(R (R Z3978 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1037 u92 92),(R u101 Z1892 101),(R Z3205 u122 122)⟩,⟨⟨Z181,Z4083,Z181,Z181⟩,Z1216,(R u57 Z2080 57),Z3517⟩,⟨Z538,Z1518,Z2435,Z3758⟩,⟨Z821,(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4021,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1935 101),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z308,Z4105,Z308,Z308⟩,(R u121 Z1277 121),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3577⟩,⟨(R (R Z589 u28 28) u44 44),Z1544,Z2488,Z3826⟩,⟨Z896,(R u106 Z1753 106),Z2851,Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4041,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z3390⟩,⟨⟨(R u1 Z411 1),Z4135,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3632⟩,⟨(R Z643 u5 5),(R u63 Z1571 63),(R Z2592 u122 122),Z3876⟩,⟨Z932,Z1808,(R u57 Z2928 57),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1180,(R u56 Z2028 56),Z3452⟩,⟨⟨Z513,Z4159,Z513,Z513⟩,(R u85 Z1487 85),(R u106 Z2362 106),Z3668⟩,⟨(R Z718 u74 74),Z1635,Z2689,Z3902⟩,⟨Z983,Z1848,(R u57 Z3111 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4005,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1041 u92 92),(R u101 Z1898 101),(R Z3210 u122 122)⟩,⟨⟨Z185,Z4087,Z185,Z185⟩,(R Z1230 u120 120),(R u121 Z2102 121),Z3524⟩,⟨Z547,Z1529,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3762⟩,⟨(R Z827 u79 79),(R u101 (R u65 Z1698 65) 101),(R u56 Z2768 56),Z3931⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1939 101),Z3321⟩,⟨⟨Z336,Z4109,Z336,Z336⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2220 u108 108) u123 123),Z3602⟩,⟨(R (R Z612 u74 74) u92 92),Z1550,Z2541,Z3830⟩,⟨Z900,(R u106 Z1758 106),(R u56 Z2869 56),Z3949⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1997 101),Z3412⟩,⟨⟨(R u65 Z447 65),(R Z4141 u51 51),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1390 u92 92) u123 123),Z2329,Z3644⟩,⟨Z671,Z1580,(R Z2642 u123 123),Z3880⟩,⟨Z944,Z1813,(R u121 Z2941 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z159,Z4066,Z159,Z159⟩,Z1190,Z2042,Z3467⟩,⟨Z518,Z1501,(R u106 Z2368 106),Z3718⟩,⟨(R Z723 u74 74),Z1646,(R Z2698 u120 120),Z3909⟩,⟨Z990,(R Z1866 u108 108),(R u121 Z3137 121),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4011 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z270 u5 5),Z4091,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u57 Z1242 57),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3564⟩,⟨(R Z559 u79 79),Z1536,Z2475,Z3773⟩,⟨(R u21 (R u1 Z847 1) 21),Z1724,Z2778,Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4031 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z3327⟩,⟨⟨Z400,Z4125,Z400,Z400⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u37 Z2281 37),Z3613⟩,⟨(R (R Z616 u92 92) u108 108),Z1558,(R (R Z2565 u52 52) u58 58),Z3835⟩,⟨Z920,Z1774,(R u56 (R Z2882 u52 52) 56),(R Z3954 u51 51)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4051,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),Z2009,Z3432⟩,⟨⟨Z465,Z4146,Z465,Z465⟩,Z1447,Z2343,Z3653⟩,⟨Z689,Z1606,Z2675,Z3884⟩,⟨Z968,Z1822,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,Z1196,Z2050,Z3501⟩,⟨Z522,Z1507,(R u106 Z2373 106),Z3724⟩,⟨(R (R Z749 u16 16) u47 47),(R Z1653 u92 92),(R u37 (R u21 Z2716 21) 37),Z3916⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z1870 u108 108),Z3178,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3998,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1028,(R u101 Z1889 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z178,Z4077,Z178,Z178⟩,(R u56 Z1202 56),(R Z2061 u120 120),Z3512⟩,⟨Z531,Z1515,Z2413,Z3746⟩,⟨Z818,(R Z1658 u92 92),(R u101 (R u85 Z2745 85) 101),Z3923⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4018,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z3309⟩,⟨⟨(R Z296 u69 69),Z4099,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3572⟩,⟨(R (R Z586 u16 16) u28 28),Z1541,(R Z2484 u108 108),Z3783⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1749 106),Z2806,Z3942⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u37 Z1974 37),Z3339⟩,⟨⟨Z405,Z4131,Z405,Z405⟩,Z1358,(R u101 Z2307 101),Z3618⟩,⟨Z622,(R u63 Z1563 63),(R Z2588 u122 122),Z3873⟩,⟨Z927,Z1799,(R u57 Z2925 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z149,Z4057,Z149,Z149⟩,(R u85 Z1168 85),Z2022,Z3439⟩,⟨⟨(R Z481 u42 42),(R Z4156 u60 60),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1475 85),(R Z2354 u42 42),Z3661⟩,⟨(R Z694 u16 16),(R (R Z1630 u16 16) u64 64),Z2683,(R Z3897 u79 79)⟩,⟨Z980,(R (R Z1844 u44 44) u52 52),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,(R u101 Z1894 101),(R Z3206 u122 122)⟩,⟨⟨Z182,Z4084,Z182,Z182⟩,Z1219,(R u121 (R u106 Z2093 106) 121),Z3519⟩,⟨Z541,Z1519,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3759⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),(R u56 Z2765 56),Z3927⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4022,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u101 Z1936 101),Z3317⟩,⟨⟨Z309,Z4106,Z309,Z309⟩,Z1288,(R (R Z2196 u47 47) u59 59),Z3578⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1545,(R Z2511 u51 51),Z3827⟩,⟨Z897,Z1754,(R (R Z2856 u120 120) u127 127),Z3946⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4042,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u101 Z1987 101),Z3392⟩,⟨⟨(R u1 Z417 1),Z4136,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),Z3635⟩,⟨(R Z644 u5 5),(R u63 Z1572 63),(R Z2593 u122 122),Z3877⟩,⟨Z934,Z1809,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z156,(R Z4062 u60 60),Z156,Z156⟩,Z1182,Z2029,Z3456⟩,⟨⟨Z515,(R Z4165 u60 60),Z515,Z515⟩,(R u85 Z1490 85),Z2365,Z3670⟩,⟨(R Z719 u74 74),Z1636,Z2693,Z3903⟩,⟨Z985,Z1854,(R u57 Z3112 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R u63 Z3226 63)⟩,⟨⟨Z186,Z4088,Z186,Z186⟩,(R Z1231 u120 120),(R u121 Z2106 121),Z3525⟩,⟨Z548,Z1530,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3763⟩,⟨Z830,(R u101 (R u65 Z1703 65) 101),(R u56 Z2769 56),Z3932⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4027 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1940 101),Z3322⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4111 u60 60),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2221 u108 108) u123 123),Z3608⟩,⟨(R (R Z613 u74 74) u108 108),Z1553,Z2560,Z3831⟩,⟨Z901,Z1761,(R u56 Z2875 56),Z3951⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4047 u60 60),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u101 Z1998 101),Z3417⟩,⟨⟨(R Z455 u74 74),Z4142,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R Z1391 u92 92) u123 123),Z2332,Z3649⟩,⟨Z678,Z1584,(R Z2644 u123 123),Z3881⟩,⟨(R Z959 u51 51),Z1814,(R u121 Z2942 121),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,(R u56 Z1191 56),Z2044,Z3488⟩,⟨Z519,Z1503,Z2369,Z3719⟩,⟨Z736,Z1647,(R Z2699 u120 120),Z3910⟩,⟨Z995,Z1867,(R u121 Z3138 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4012 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z284,Z4092,Z284,Z284⟩,(R u57 Z1245 57),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3566⟩,⟨(R Z560 u79 79),Z1537,Z2477,Z3775⟩,⟨(R u21 (R u1 Z849 1) 21),Z1725,Z2796,(R Z3937 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4032,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u37 Z1961 37),Z3328⟩,⟨⟨Z401,(R Z4126 u51 51),Z401,Z401⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u37 Z2285 37),Z3614⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z1559,(R (R Z2567 u52 52) u58 58),Z3854⟩,⟨Z921,(R Z1788 u51 51),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4052,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),Z2011,Z3433⟩,⟨⟨Z470,(R Z4148 u51 51),Z470,Z470⟩,(R u21 Z1449 21),Z2344,Z3654⟩,⟨Z690,Z1608,Z2676,Z3885⟩,⟨Z969,Z1831,(R (R (R Z3099 u108 108) u122 122) u123 123),(R (R Z3974 u51 51) u79 79)⟩⟩,⟨⟨⟨Z174,(R Z4072 u51 51),Z174,Z174⟩,(R u56 Z1197 56),Z2052,Z3505⟩,⟨Z525,Z1511,(R u106 Z2374 106),Z3733⟩,⟨Z814,(R Z1654 u92 92),(R u37 (R u21 Z2719 21) 37),Z3918⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3999,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1031,(R u101 Z1890 101),Z3198⟩,⟨⟨Z179,Z4079,Z179,Z179⟩,Z1203,Z2064,Z3514⟩,⟨Z532,Z1516,(R (R Z2432 u79 79) u127 127),Z3747⟩,⟨Z819,Z1659,(R u101 (R u85 Z2746 85) 101),Z3924⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4019,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u101 Z1933 101),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R Z298 u69 69),Z4100,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3574⟩,⟨(R (R Z587 u16 16) u44 44),Z1542,(R Z2486 u108 108),Z3816⟩,⟨Z883,Z1750,(R u63 (R u56 Z2814 56) 63),Z3943⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1110 85),(R Z1983 u47 47),Z3341⟩,⟨⟨Z406,Z4133,Z406,Z406⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),Z3619⟩,⟨Z625,(R u63 Z1566 63),(R Z2589 u122 122),Z3874⟩,⟨Z929,Z1800,(R u57 Z2926 57),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z150,(R Z4058 u51 51),Z150,Z150⟩,(R u85 Z1169 85),(R u56 Z2023 56),Z3443⟩,⟨⟨(R Z484 u42 42),(R Z4157 u60 60),(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1481 85),(R u106 Z2356 106),Z3665⟩,⟨(R Z697 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2687,Z3900⟩,⟨Z981,Z1845,Z3105,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4003 u51 51),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1039 u92 92),(R u101 Z1895 101),(R Z3207 u122 122)⟩,⟨⟨Z183,Z4085,Z183,Z183⟩,Z1222,(R u121 (R u106 Z2096 106) 121),Z3521⟩,⟨Z542,Z1524,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3760⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),(R u56 Z2766 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1937 101),Z3318⟩,⟨⟨(R Z323 u5 5),(R Z4107 u51 51),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1305,(R (R Z2217 u108 108) u123 123),Z3579⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1546,(R u121 Z2516 121),Z3828⟩,⟨Z898,(R u106 Z1755 106),(R u56 Z2862 56),Z3947⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4043 u51 51),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),Z3395⟩,⟨⟨(R u65 Z443 65),(R Z4138 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1367 u59 59),(R u101 Z2320 101),Z3639⟩,⟨(R (R Z668 u69 69) u79 79),(R u63 Z1573 63),Z2630,Z3878⟩,⟨Z936,Z1810,(R u121 Z2939 121),(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z157,Z4063,Z157,Z157⟩,Z1187,(R u56 Z2030 56),Z3458⟩,⟨Z516,(R u85 Z1493 85),(R u106 Z2366 106),Z3680⟩,⟨(R Z720 u74 74),Z1641,(R Z2694 u120 120),Z3906⟩,⟨Z988,Z1860,(R u63 (R u57 Z3117 57) 63),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1049 21),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z187,(R Z4089 u51 51),Z187,Z187⟩,Z1235,(R u106 Z2148 106),Z3545⟩,⟨Z554,Z1532,Z2464,Z3764⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1704 65) 101),Z2770,(R Z3933 u51 51)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z1941 101),Z3323⟩,⟨⟨Z363,Z4112,Z363,Z363⟩,(R (R Z1314 u28 28) u58 58),(R Z2222 u123 123),Z3610⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z1556,(R (R Z2562 u52 52) u58 58),Z3832⟩,⟨Z903,Z1765,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3952⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u101 Z1999 101),Z3424⟩,⟨⟨Z460,Z4143,Z460,Z460⟩,(R (R Z1392 u92 92) u123 123),Z2333,Z3651⟩,⟨Z681,(R (R Z1603 u79 79) u127 127),(R Z2645 u123 123),Z3882⟩,⟨(R Z962 u51 51),Z1817,(R u121 Z2943 121),(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z161,Z4069,Z161,Z161⟩,Z1193,Z2046,Z3495⟩,⟨Z520,Z1504,Z2371,Z3721⟩,⟨(R (R Z747 u16 16) u47 47),Z1648,Z2700,(R Z3911 u51 51)⟩,⟨Z1001,(R Z1868 u108 108),(R Z3155 u127 127),Z3989⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u37 Z1910 37),Z3302⟩,⟨⟨Z287,Z4093,Z287,Z287⟩,(R u57 Z1248 57),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3568⟩,⟨(R Z564 u79 79),Z1538,Z2481,Z3776⟩,⟨(R u85 (R u65 Z862 65) 85),Z1728,Z2797,Z3938⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1962 37),Z3331⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R (R Z1339 u74 74) u122 122),(R u37 Z2296 37),Z3615⟩,⟨Z618,(R u63 Z1560 63),Z2579,Z3861⟩,⟨Z923,Z1796,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4053,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),Z2016,Z3434⟩,⟨⟨Z471,(R Z4149 u51 51),Z471,Z471⟩,(R u21 Z1461 21),Z2345,Z3656⟩,⟨Z691,(R (R Z1627 u16 16) u28 28),Z2677,Z3886⟩,⟨Z970,(R (R Z1839 u44 44) u52 52),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z175,Z4073,Z175,Z175⟩,Z1199,Z2055,Z3508⟩,⟨Z528,Z1512,Z2375,Z3735⟩,⟨Z815,(R Z1655 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z3919 u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1874 37),(R (R Z3180 u58 58) u64 64),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
