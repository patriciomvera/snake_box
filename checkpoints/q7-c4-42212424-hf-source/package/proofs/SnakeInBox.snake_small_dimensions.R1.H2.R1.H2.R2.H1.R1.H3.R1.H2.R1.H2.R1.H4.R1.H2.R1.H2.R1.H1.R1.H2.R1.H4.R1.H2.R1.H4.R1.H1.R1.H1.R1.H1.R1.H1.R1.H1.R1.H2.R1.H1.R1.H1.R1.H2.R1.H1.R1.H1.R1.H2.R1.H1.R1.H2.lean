import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103916265447603) (lf 15101321431) (lf 136349106503696)) (node (lf 1225023080250851336) (lf 105015911309471) (lf 139104127393965) (lf 1925283)) (node (lf 50029859676187) (lf 12175328519692063703106) (lf 17249018081) (lf 138552827412566)) (node (lf 98967590576290) (lf 120960574963908) (lf 3375433) (lf 98967590576290))) (node (node (lf 11074117765) (lf 855785096552530086) (lf 193520556818512) (lf 15771828248)) (node (lf 29138736029701) (lf 581699) (lf 2056403) (lf 138550545711156)) (node (lf 846764701413228684) (lf 14832738501) (lf 3457297) (lf 846764701413228684)) (node (lf 19864535048) (lf 1558297154291458074) (lf 3293535) (lf 19864535048))) (node (node (lf 1122313) (lf 12819325083) (lf 195720318058532) (lf 15771861020)) (node (lf 100615985504407) (lf 47833655336967) (lf 140754200363192) (lf 14362001475)) (node (lf 105014032031895) (lf 13893165199) (lf 3424553) (lf 105014032031895)) (node (lf 11068532865973856010252) (lf 12839492372788972978204) (lf 3342703) (lf 11068532865973856010252))) (node (node (lf 9887797112474236461060) (lf 103916399665309) (lf 136904835915977) (lf 12080930868)) (node (lf 7896026205551489900678) (lf 44535120453641) (lf 1153060609606910172) (lf 13422649416)) (node (lf 725166411895472272) (lf 123709085573321) (lf 3506487) (lf 725166411895472272)) (node (lf 16040452263) (lf 139103053652125) (lf 3391869) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 103366241173668) (lf 15101321375) (lf 10200834072)) (node (lf 7674638256168252850316) (lf 12819292335) (lf 7449927727) (lf 16912769148)) (node (lf 120407060603027) (lf 1794255) (lf 3252619) (lf 136354475212896)) (node (lf 6912598055) (lf 14765695172) (lf 3490121) (lf 6912598055))) (node (node (lf 2617319431) (lf 855784546461073558) (lf 141302345474257) (lf 10469269532)) (node (lf 30238247673875) (lf 1859779) (lf 1728691) (lf 14228570166)) (node (lf 990895282853224588) (lf 14832738445) (lf 3277079) (lf 990895282853224588)) (node (lf 1417379) (lf 14832853147) (lf 3440993) (lf 1417379))) (node (node (lf 1677860873) (lf 1548349) (lf 128108608643271) (lf 98966650126366)) (node (lf 118209782161559) (lf 113812943986823) (lf 2072827) (lf 15435874371)) (node (lf 8191210140627843104910) (lf 8781650092566125265038) (lf 3162411) (lf 8191210140627843104910)) (node (lf 12684992677) (lf 139103053766869) (lf 3482023) (lf 12684992677))) (node (node (lf 95118293049477) (lf 139100905971885) (lf 893035) (lf 1597603)) (node (lf 153933305790472) (lf 1477224663142154248) (lf 17249034463) (lf 14363033686)) (node (lf 1335331) (lf 114912724066449) (lf 3277119) (lf 1335331)) (node (lf 12282405043) (lf 9298154428528259072156) (lf 3539325) (lf 12282405043)))) (node (node (node (lf 1335443) (lf 1396149973036613654) (lf 14967038159) (lf 10201096216)) (node (lf 1812111379) (lf 21475344444) (lf 16040714415) (lf 109963242962996)) (node (lf 981886983818403986) (lf 5436448837) (lf 3350935) (lf 136354877866086)) (node (lf 127005875364007) (lf 122609976631447) (lf 3260747) (lf 127005875364007))) (node (node (lf 10134560903) (lf 136901614280857) (lf 9445746397716005126304) (lf 10469531676)) (node (lf 47830836387863) (lf 117111747322053) (lf 991287) (lf 12214689846)) (node (lf 10551960982613777399830) (lf 7449747535) (lf 3473689) (lf 10551960982613777399830)) (node (lf 1532079) (lf 9224371956933029675162) (lf 3539297) (lf 1532079))) (node (node (lf 84122371432583) (lf 4094074925) (lf 131407143526599) (lf 109961766567966)) (node (lf 100615985488007) (lf 127008023109831) (lf 2056379) (lf 16643981379)) (node (lf 123705863954589) (lf 6510223439) (lf 3309867) (lf 123705863954589)) (node (lf 15906218125) (lf 139103322218709) (lf 3408249) (lf 15906218125))) (node (node (lf 9961593105864873598982) (lf 1135011022429847708) (lf 1925347) (lf 1736867)) (node (lf 101715094462601) (lf 128107132035271) (lf 16040845503) (lf 1925332)) (node (lf 1368227) (lf 941365585509941392) (lf 3440961) (lf 1368227)) (node (lf 6863008549520194945170) (lf 53332690001999) (lf 98965710602256) (lf 6863008549520194945170)))) (node (node (node (lf 2483200005) (lf 105015777091751) (lf 8265145767599913156766) (lf 117657945423896)) (node (lf 15944596496403) (lf 2621502) (lf 202317522370640) (lf 126455917625396)) (node (lf 51131384569877) (lf 14027432133) (lf 3547567) (lf 16912449643)) (node (lf 1035927981531652258) (lf 118211594469526) (lf 3408215) (lf 1035927981531652258))) (node (node (lf 11208417415) (lf 4228358203) (lf 7315431461) (lf 117658213859356)) (node (lf 87421443301523) (lf 918844288368394372) (lf 2039929) (lf 13422362691)) (node (lf 122606352326811) (lf 14966989007) (lf 3490079) (lf 122606352326811)) (node (lf 1053944579064430754) (lf 68725718605853) (lf 3457381) (lf 1053944579064430754))) (node (node (lf 110510650499205) (lf 8389107757) (lf 1071984270166999206) (lf 15771877406)) (node (lf 6715326495144419672198) (lf 7896134315035445444742) (lf 208915598639164) (lf 14228717640)) (node (lf 88521223381137) (lf 6510223433) (lf 3424565) (lf 88521223381137)) (node (lf 7449600047) (lf 139103322218653) (lf 3506553) (lf 7449600047))) (node (node (lf 113810124972175) (lf 4228309039) (lf 893005) (lf 15033720928)) (node (lf 828750302635278472) (lf 936859236700815496) (lf 140753462083774) (lf 126458199326806)) (node (lf 368677) (lf 14698602707) (lf 3547567) (lf 368677)) (node (lf 169328817643556) (lf 123710025195735) (lf 14228258832) (lf 169328817643556))))) (node (node (node (node (lf 1106053) (lf 846777897163571364) (lf 123710025162911) (lf 138548129792016)) (node (lf 6493974569610265067656) (lf 12819325111) (lf 130307833036972) (lf 16643981347)) (node (lf 87421711769747) (lf 1695949) (lf 141304224751841) (lf 126458870415456)) (node (lf 94569074278532) (lf 14765695186) (lf 3408201) (lf 94569074278532))) (node (node (lf 13221601413) (lf 855785096552530070) (lf 193520556802128) (lf 136349643374616)) (node (lf 10182836931262867980292) (lf 1614019) (lf 2056371) (lf 12214362166)) (node (lf 990879889489084556) (lf 15906480325) (lf 3522833) (lf 990879889489084556)) (node (lf 19864518664) (lf 14967087323) (lf 3318163) (lf 19864518664))) (node (node (lf 1677795335) (lf 12550824091) (lf 1892455) (lf 136349911810076)) (node (lf 118208171548823) (lf 98531217785703672605851654) (lf 17181909176) (lf 14362894422)) (node (lf 122606218076311) (lf 16040845519) (lf 3457321) (lf 122606218076311)) (node (lf 11879686309) (lf 123709890978005) (lf 3408241) (lf 11879686309))) (node (node (lf 86321394720901) (lf 139100906021045) (lf 16644907238) (lf 12214255651)) (node (lf 7896026205551422750854) (lf 1477224663142154308) (lf 1153060609606910140) (lf 15772221512)) (node (lf 1008894837821505688) (lf 114912858284177) (lf 3178813) (lf 1008894837821505688)) (node (lf 16040583343) (lf 9298167940976811344076) (lf 3416479) (lf 16040583343)))) (node (node (node (lf 1204359) (lf 103366442524836) (lf 14967070935) (lf 10939990040)) (node (lf 7674638256168252850312) (lf 12819292319) (lf 13503516619794991923246) (lf 100067638165556)) (node (lf 837756402579759250) (lf 1925339) (lf 3260675) (lf 138553498501216)) (node (lf 6912663591) (lf 1761367) (lf 3539273) (lf 6912663591))) (node (node (lf 2617434119) (lf 101717107974297) (lf 1153045214564942032) (lf 10940022812)) (node (lf 47830433718291) (lf 1613893) (lf 137454121795762) (lf 117659958689846)) (node (lf 1302559) (lf 15906480269) (lf 3375385) (lf 1302559)) (node (lf 1532077) (lf 16846151899) (lf 3473761) (lf 1532077))) (node (node (lf 40133852274697) (lf 4094124085) (lf 131407277777095) (lf 100066161770526)) (node (lf 100615985488019) (lf 127008023060679) (lf 16980599003) (lf 15436636262)) (node (lf 8191210140627843072142) (lf 1712209) (lf 3195179) (lf 8191210140627843072142)) (node (lf 11611185293) (lf 121510733455517) (lf 3506545) (lf 11611185293))) (node (node (lf 112711552966797) (lf 139100905971869) (lf 909419) (lf 13422362659)) (node (lf 153933305774088) (lf 1477224663142137864) (lf 17248936159) (lf 15034122336)) (node (lf 303139) (lf 123709085556881) (lf 3350935) (lf 303139)) (node (lf 12550840499) (lf 1826911) (lf 3383707) (lf 12550840499)))) (node (node (node (lf 1597587) (lf 105015777091763) (lf 122609976598687) (lf 13087473688)) (node (lf 10403111059) (lf 21475344444) (lf 1076488969238724782) (lf 14228553780)) (node (lf 981886983952621714) (lf 6241787981) (lf 3416479) (lf 138553901154406)) (node (lf 127005338427527) (lf 122609976533143) (lf 3293515) (lf 127005338427527))) (node (node (lf 11208302727) (lf 101717040857240) (lf 1153045214564843680) (lf 13087506460)) (node (lf 47830433718279) (lf 112713432342661) (lf 843863) (lf 15772074038)) (node (lf 10551960982613777367054) (lf 7449862223) (lf 3490073) (lf 10551960982613777367054)) (node (lf 1925295) (lf 1810525) (lf 3375461) (lf 1925295))) (node (node (lf 110510650499207) (lf 4094074909) (lf 127008828350631) (lf 14228373534)) (node (lf 118208171532423) (lf 118211393151111) (lf 2072701) (lf 16644595832)) (node (lf 88521357598865) (lf 53331750412305) (lf 3326251) (lf 88521357598865)) (node (lf 4228243495) (lf 123709890928797) (lf 3424633) (lf 4228243495))) (node (node (lf 87420906365063) (lf 1564735) (lf 2056427) (lf 14362001443)) (node (lf 87971199107208) (lf 128106595147913) (lf 140754267521246) (lf 16644735096)) (node (lf 1466531) (lf 14430150867) (lf 3473729) (lf 1466531)) (node (lf 1482805) (lf 53332690001951) (lf 100065222246416) (lf 1482805)))) (node (node (node (lf 4630683653) (lf 105015777091735) (lf 1843297) (lf 123155503644696)) (node (lf 29138736029715) (lf 2621500) (lf 24696963152) (lf 12080472116)) (node (lf 121506840682651) (lf 14832771277) (lf 3383707) (lf 16913358972)) (node (lf 1035923583015338118) (lf 122060220711062) (lf 3539287) (lf 1035923583015338118))) (node (node (lf 13355901063) (lf 12819341499) (lf 23891640388) (lf 123155772080156)) (node (lf 100615582834835) (lf 1630279) (lf 3080313) (lf 13423370312)) (node (lf 105014166282391) (lf 16040730831) (lf 3211559) (lf 105014166282391)) (node (lf 1417261) (lf 68725987057741) (lf 3506533) (lf 1417261))) (node (node (lf 110511187370117) (lf 8389107741) (lf 1044962122311188646) (lf 136350046027806)) (node (lf 7895918115861830975622) (lf 8486430125394151096454) (lf 1711436585126035516) (lf 117661166649416)) (node (lf 123705863938201) (lf 53331750363153) (lf 3473717) (lf 123705863938201)) (node (lf 11879702695) (lf 139103053717709) (lf 3539321) (lf 11879702695))) (node (node (lf 113810124955783) (lf 4228309023) (lf 892973) (lf 15436374118)) (node (lf 101165808427144) (lf 1044945627757707400) (lf 137454927200446) (lf 14362173526)) (node (lf 434213) (lf 14430134419) (lf 3178821) (lf 434213)) (node (lf 169328817643540) (lf 15101321435) (lf 117657408552976) (lf 169328817643540))))) (node (node (node (node (lf 1204357) (lf 103366442524850) (lf 15101321423) (lf 85772107743256)) (node (lf 7674566190327676371080) (lf 12819325087) (lf 1957999) (lf 16644333688)) (node (lf 102815008792731) (lf 1794253) (lf 141304157634784) (lf 15033262176)) (node (lf 1368103) (lf 14295908548) (lf 3424585) (lf 1368103))) (node (node (lf 13221798021) (lf 828762948696850582) (lf 123710025212113) (lf 138548666662936)) (node (lf 1237015) (lf 1630403) (lf 1859795) (lf 13087719478)) (node (lf 990895282853224602) (lf 13758931085) (lf 3178773) (lf 990895282853224602)) (node (lf 10994736881380318609442) (lf 14832853203) (lf 3375457) (lf 10994736881380318609442))) (node (node (lf 40133852209159) (lf 16845856923) (lf 7449927719) (lf 138548935098396)) (node (lf 100615582834823) (lf 118211393167559) (lf 16712007864) (lf 15033172035)) (node (lf 122606218043535) (lf 14966972559) (lf 3506473) (lf 122606218043535)) (node (lf 12685025453) (lf 139103322218715) (lf 3441009) (lf 12685025453))) (node (node (lf 95118293082253) (lf 139100906021021) (lf 15638249672) (lf 12215148598)) (node (lf 1253401) (lf 12101424440460528091144) (lf 1153060609606779068) (lf 136352864600136)) (node (lf 1008894837821505680) (lf 123709085573265) (lf 3277117) (lf 1008894837821505680)) (node (lf 16040452239) (lf 8265136760400524181660) (lf 3441021) (lf 16040452239)))) (node (node (node (lf 1335431) (lf 1499191) (lf 122610245099679) (lf 98966247473176)) (node (lf 7674638256168252833928) (lf 12819226783) (lf 16040911055) (lf 12080144436)) (node (lf 981871590655615122) (lf 1053962173398220994) (lf 3293443) (lf 15435915366)) (node (lf 6912532487) (lf 52232641372183) (lf 3162443) (lf 6912532487))) (node (node (lf 4765048839) (lf 136901614297269) (lf 1013431976714698912) (lf 98966515908636)) (node (lf 17044108140551) (lf 5167980613) (lf 991335) (lf 123157516910646)) (node (lf 34636696838159) (lf 1695823) (lf 3408153) (lf 34636696838159)) (node (lf 1925293) (lf 14967070875) (lf 3490145) (lf 1925293))) (node (node (lf 4899086345) (lf 4094124061) (lf 131407277777063) (lf 10603749406)) (node (lf 118208171532435) (lf 118210990497927) (lf 16980598971) (lf 1925187)) (node (lf 88521357631641) (lf 53331750412361) (lf 3244331) (lf 88521357631641)) (node (lf 15906218149) (lf 139103053766813) (lf 3539313) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 1941739) (lf 13423108168)) (node (lf 88520954929289) (lf 128106595147973) (lf 17248936127) (lf 15436775526)) (node (lf 319523) (lf 123709085524113) (lf 3375425) (lf 319523)) (node (lf 12148170899) (lf 53332690034775) (lf 83572547584016) (lf 12148170899)))) (node (node (node (lf 873787397950718084) (lf 101717107957927) (lf 14967038111) (lf 109961363914776)) (node (lf 14161240211) (lf 21475344444) (lf 202317522370640) (lf 117659824472116)) (node (lf 1286173) (lf 6241755205) (lf 3449251) (lf 16643981419)) (node (lf 127005875298439) (lf 122060220809414) (lf 3342667) (lf 127005875298439))) (node (node (lf 13355786375) (lf 136351858475160) (lf 1153045214430625952) (lf 109961632350236)) (node (lf 47832447000599) (lf 117111478853765) (lf 843831) (lf 136351656640566)) (node (lf 88521357615255) (lf 7449731087) (lf 3522841) (lf 88521357615255)) (node (lf 1532067) (lf 68725987057755) (lf 3391845) (lf 1532067))) (node (node (lf 110511187370119) (lf 8389107765) (lf 131407143297191) (lf 117658348077086)) (node (lf 118209782210711) (lf 127007486173319) (lf 208915598770268) (lf 16912449603)) (node (lf 123705863954585) (lf 6510223437) (lf 3391789) (lf 123705863954585)) (node (lf 7449468967) (lf 139103322218701) (lf 3449251) (lf 7449468967))) (node (node (lf 113809185431687) (lf 4228341815) (lf 1941613) (lf 14362632278)) (node (lf 101165808427158) (lf 128106595131529) (lf 140754267521214) (lf 16913170556)) (node (lf 1859747) (lf 14698586323) (lf 3506497) (lf 1859747)) (node (lf 33538661720085) (lf 53332689936415) (lf 9664225296) (lf 33538661720085)))) (node (node (node (lf 11074084997) (lf 101717107859607) (lf 193520556818524) (lf 126454038577176)) (node (lf 15944596496389) (lf 1597507) (lf 24696946768) (lf 15772057652)) (node (lf 121508719730843) (lf 15906513101) (lf 3326221) (lf 138555109113976)) (node (lf 19864535076) (lf 999917328870719638) (lf 3391835) (lf 19864535076))) (node (node (lf 13356032135) (lf 12685107355) (lf 23891640356) (lf 126454307012636)) (node (lf 118207768879251) (lf 47834058006599) (lf 141303956185273) (lf 1736771)) (node (lf 122606352326807) (lf 14966972615) (lf 3227943) (lf 122606352326807)) (node (lf 4094009381) (lf 53332555702301) (lf 3539301) (lf 4094009381))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 1071984270166769830) (lf 138549069316126)) (node (lf 7896026205551489900690) (lf 8486466157489704943750) (lf 1711436585126035516) (lf 123158724870216)) (node (lf 123705863938193) (lf 5436416017) (lf 3522869) (lf 123705863938193)) (node (lf 12819226791) (lf 121510330736797) (lf 3187075) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 4228243487) (lf 8389500973) (lf 1925155)) (node (lf 1269787) (lf 1044949476249747592) (lf 17249050873) (lf 15772336214)) (node (lf 303109) (lf 14698569875) (lf 3293509) (lf 303109)) (node (lf 169328347742228) (lf 123710025195679) (lf 123154966773776) (lf 169328347742228))))) (node (node (node (node (lf 1335429) (lf 101167217918116) (lf 123710025097375) (lf 86871619387416)) (node (lf 7674638247921714299016) (lf 105015642808479) (lf 7449927759) (lf 16912449571)) (node (lf 120407194837147) (lf 1925325) (lf 3227907) (lf 15772418144)) (node (lf 3691372583) (lf 120960574963908) (lf 3457353) (lf 3691372583))) (node (node (lf 882795696314450053) (lf 855785096552431766) (lf 123710025113761) (lf 86871887822876)) (node (lf 17044108140563) (lf 1728707) (lf 1859763) (lf 109963377180726)) (node (lf 990895282651873420) (lf 15906611405) (lf 3277077) (lf 990895282651873420)) (node (lf 1433773) (lf 16846135515) (lf 3408225) (lf 1433773))) (node (node (lf 1677795333) (lf 9224227824150620029082) (lf 61029808136231) (lf 10940039198)) (node (lf 118207768879239) (lf 127007486189767) (lf 140754200363192) (lf 15033983072)) (node (lf 8191210140627843104918) (lf 16040714383) (lf 3522857) (lf 8191210140627843104918)) (node (lf 11879686285) (lf 123709890977949) (lf 3457393) (lf 11879686285))) (node (node (lf 112710479126669) (lf 103915996946589) (lf 16644907208) (lf 1335363)) (node (lf 153933305790484) (lf 1477220814650114056) (lf 1139548160517701820) (lf 138551887888456)) (node (lf 1008894837687255184) (lf 123709085556937) (lf 3211583) (lf 1008894837687255184)) (node (lf 11879694508) (lf 9298167940976811278492) (lf 3473789) (lf 11879694508)))) (node (node (node (lf 1597575) (lf 34638307581975) (lf 14967070879) (lf 100065759117336)) (node (lf 1543675923) (lf 860289795624386718) (lf 16040911023) (lf 13087703092)) (node (lf 981886983952629915) (lf 1679437) (lf 3326211) (lf 15772467302)) (node (lf 88859811120685952352403462) (lf 1540282755446259734) (lf 3244363) (lf 88859811120685952352403462))) (node (node (lf 9597689991) (lf 136901614297241) (lf 1153045214564941984) (lf 100066027552796)) (node (lf 30238650343447) (lf 11953832472922519257092) (lf 991319) (lf 126456051843126)) (node (lf 52228882882575) (lf 6376005711) (lf 3424537) (lf 52228882882575)) (node (lf 1433763) (lf 14698569883) (lf 3514795) (lf 1433763))) (node (node (lf 4899151881) (lf 8389107771) (lf 128108608413863) (lf 13087522846)) (node (lf 118209782145171) (lf 127007083520135) (lf 2056411) (lf 1597547)) (node (lf 88521357631633) (lf 5436465225) (lf 3260715) (lf 88521357631633)) (node (lf 15906349229) (lf 123709890928845) (lf 3252619) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 851282596235411612) (lf 1958123) (lf 1736739)) (node (lf 101715631349911) (lf 110514274869385) (lf 17248805055) (lf 1736811)) (node (lf 1351843) (lf 1008921229322191048) (lf 3408193) (lf 1351843)) (node (lf 12282388627) (lf 53332690034719) (lf 85771570872336) (lf 12282388627)))) (node (node (node (lf 1409359877) (lf 101717107957911) (lf 14966972575) (lf 14228324376)) (node (lf 945853788618670227) (lf 21475344444) (lf 24696963180) (lf 123157382692916)) (node (lf 51129237069845) (lf 7315628109) (lf 3482023) (lf 16644923512)) (node (lf 819750800901554310) (lf 122060220809366) (lf 3359063) (lf 819750800901554310))) (node (node (lf 11208351879) (lf 136351858458776) (lf 1053968771877191842) (lf 14228357148)) (node (lf 84023517546408279781031942) (lf 117111747289221) (lf 712759) (lf 138550679928886)) (node (lf 105014166282395) (lf 14027448519) (lf 3359007) (lf 105014166282395)) (node (lf 1925307) (lf 53332555816989) (lf 3424613) (lf 1925307))) (node (node (lf 84122371432581) (lf 4094009373) (lf 1071984270166999238) (lf 123155906297886)) (node (lf 118209782145159) (lf 127008023044231) (lf 208915598770236) (lf 16913031292)) (node (lf 123705863954577) (lf 53331750395921) (lf 3391797) (lf 123705863954577)) (node (lf 4228243471) (lf 123709890863261) (lf 3473785) (lf 4228243471))) (node (node (lf 96217938927759) (lf 4228341791) (lf 1024109) (lf 15033172003)) (node (lf 101165338640520) (lf 1044949476249747652) (lf 140754267390142) (lf 123159664394326)) (node (lf 1351717) (lf 14295916691) (lf 3522881) (lf 1351717)) (node (lf 1387141674136010772) (lf 12913148743045081579550) (lf 109960827043856) (lf 1387141674136010772)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 1585320401457348688) (lf 10201423896)) (node (lf 29139004497941) (lf 565315) (lf 2056419) (lf 136351522422836)) (node (lf 121508719763613) (lf 14027432077) (lf 3293455) (lf 121508719763613)) (node (lf 162730271342600) (lf 6376104027) (lf 3277149) (lf 162730271342600))) (node (node (lf 7305658333200028598407) (lf 12819325107) (lf 23891312676) (lf 10469859356)) (node (lf 87421443301511) (lf 56630687899719) (lf 17181909224) (lf 1736899)) (node (lf 87421577519247) (lf 16040714439) (lf 3408169) (lf 87421577519247)) (node (lf 7315365933) (lf 68725987057693) (lf 3285391) (lf 7315365933))) (node (node (lf 900799099506311300) (lf 95509714816837451367415836) (lf 1071983720075411622) (lf 12080021539)) (node (lf 7896026202252887867526) (lf 1646665) (lf 139105067049149) (lf 126457259802696)) (node (lf 123705863905425) (lf 6510223377) (lf 3359031) (lf 123705863905425)) (node (lf 11745419407) (lf 139103053717661) (lf 3219847) (lf 11745419407))) (node (node (lf 927837191354310790) (lf 11732412989545260630046) (lf 8389501005) (lf 1335403)) (node (lf 32437673631771) (lf 1044949476249731208) (lf 17249050849) (lf 136353804124246)) (node (lf 99517413499013) (lf 121510330785989) (lf 3342663) (lf 99517413499013)) (node (lf 1387141674136010772) (lf 123710025162959) (lf 15771762704) (lf 1387141674136010772))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c27383df0c85 0x17542d4471f8492 0x99c10547218a5e 0x7a4111472382fe) (w 0x15402d80148e4b 0x16d62f185b48e4f 0x165c1c747298b86 0xfcc074852b0a36)) (q (w 0x1b6192806c8a37 0xe52295c3f3071d 0x17ac2cb472b8822 0xb9c1c785810e5b) (w 0x17ac2af4581857e 0x1cc62f185e08e5f 0x1cd626a87338b4e 0x11c0004737883a))) (q (q (w 0x79403e47398086 0x1cee253845880fb 0x44a39ec4a109e5 0x1cfe0918129047a) (w 0x1d0627084a10705 0xe5a3a1c4c909c1 0xb141cd47458186 0xad41c2474787fe)) (q (w 0x170a3a5c4a10e93 0x125426a874d8e62 0x1d4604f81fa8e9f 0x1d0a295c0b10a55) (w 0x1a7c350875389fa 0x1d5e2f1856e8eab 0x16923acc4c909c9 0x118426245a58bd6)))) (q (q (q (w 0x132413484e48eb7 0x13f425f475d89fe 0x1c243b0c4610ebf 0x1d8e38186dd0e16) (w 0x88a2acc5d50ab1 0x16942cb47658516 0x16962d785ac8b2f 0x1d9e21085ad8aea)) (q (w 0xa443b4c7570aad 0xb2c1cc41f783ee 0x1dae15883808523 0xe6a3b6c4c909c5) (w 0x1dc620a876f859a 0x1d623b7c4010edd 0x1cbc2b6477389fe 0x1dde15883888eeb))) (q (q (w 0x1de61d9847509cd 0x164a3bdc7290939 0x69418085510b46 0x1dfe0f682048efb) (w 0x154a3c0c2cd0029 0xe0a2a9c1a50a22 0x9ac272478386e6 0x1e1e13982988f0b)) (q (w 0x3ca3a2c4150e89 0xf7c1c14789829a 0xf2c1ee830c8f17 0x10842d682988f1b) (w 0x4b6097812d0f1f 0x4be17d831905f9 0x523c8c5e30aad 0xe62369c6850da6))))) (q (q (q (q (w 0xf741c44793859a 0x13243c247958562 0xa0c0dc478587be 0x1da63b4829a8f2f) (w 0x1e023ccc4fd0981 0x53432b4781854a 0x17542e9479b82b6 0x3ca3cec5710ba7)) (q (w 0x12a4112479f82b6 0x1e8e26583b08f43 0x1dca2a8c5510349 0xc8418647a587a2) (w 0x4241d847a78746 0x2f400a410986fa 0x193c00a47a9818e 0xb1c36d464f8c8e))) (q (q (w 0x15642f247ab85a2 0xefc12e84d903f6 0x1e341c141fb813e 0x1e362ea85e48ab3) (w 0x7fa3d6c3210709 0x94c3b4c17b0ed2 0x1a543d8c09f0f5f 0xbfc00e82088f67)) (q (w 0xe241ed831b04e2 0xddc18680150562 0x12aa3dac4a906ea 0xc340f687b7874e) (w 0xe0c15a82b1002a 0x6c43dac7b5070a 0x1ecc1168197034e 0x131437e8171022a)))) (q (q (q (w 0xdd43ca830c8f67 0x1ecc31c87b98ab2 0xbfc18d83888f67 0xddc18687270562) (w 0xe9c27d472786ea 0xe0c158830d0746 0x1c9e1528727070a 0xf9a3ddc5c30939)) (q (w 0xe0c2ac82b7074e 0x128427d47bd870a 0xe143d383828f7f 0x1f060bd81f88f4f) (w 0x15bc3e1c5130aae 0x543de84fa8f8b 0xdcc1528393019a 0xdcc3d383968f8f))) (q (q (w 0xdcc3de87a88f93 0x1834116860e8f53 0x8bc118868a8f7b 0x13a425547bd8f7a) (w 0x144c29f819c8f97 0x17823e6c1f90aae 0x178c29f47578eae 0x5ec3e647cf8aae)) (q (w 0x1f4623b84d68f9b 0x1f4e2a085d50ae1 0x113c0b882c70e4d 0x8cc262472788aa) (w 0x133c25547d5889e 0x1ee43da47d786ea 0x1ed60cb81a70362 0x1f323ecc20d0465)))))) (q (q (q (q (q (w 0xfac27d47db84a6 0x5c411687b48fbb 0x6143ed47b5898a 0x1ee430287b50c1a) (w 0x113c01e82a5058e 0x13ea3efc62108a6 0x86427d47e184e6 0x1f8c25b860e8fc7)) (q (w 0xf9c1c147e3898a 0xcf43f184a10ebe 0xa941c582d90612 0x1f8e08a803d0836) (w 0x1f961b983a70705 0x12ac3f3c2150465 0xb441b9830d0fca 0x115415287e30c32))) (q (q (w 0x13143ef862108a6 0x13a425f47e3889e 0xe5c10e823289d3 0xdcc3f384ab09d2) (w 0xa943f1830305b2 0x13143ef8453007a 0x11dc24e44e9889e 0x170c3f3c3590fc7)) (q (w 0x1fa626c85e10a26 0xecc1ef862504aa 0x1f7c30a84a10706 0x13a627486050c1a) (w 0xdcc16c833d09f5 0x8cc10c82150956 0x15623f5c03d054a 0xf415282d906e6)))) (q (q (q (w 0x114c22a87ea8fdb 0x1f7c274844f098a 0x145c2e387e689d3 0xecc1c045178ae6) (w 0x161417182ab09aa 0x144c28a84770bc2 0xd643f385c30b8a 0xaec19e84fb0942)) (q (w 0x96c14d47e78c4a 0x1f9c3f686050fd7 0x188427e86250a2e 0x65c0ee84bf0c2a) (w 0xf40b884c5045a 0x1f7c22a844f09d2 0x145e2ea858489d3 0x1f9e17487df8b52))) (q (q (w 0x132427947ef8842 0x17b602685ec8fe3 0x42a685cf0a0d 0x1fd613481b88fe7) (w 0x17143fbc5d50a81 0x1fd23fdc19d0ff3 0x128c27d47f584c6 0x144c2f084d88ffb)) (q (w 0x17860f482068a27 0x41e08383cd0761 0x1ffe132826d0371 0x143a400c17b087d) (w 0x7b404b450f8a22 0xa040e481b88a23 0x7a43928207040a 0x200e0bd819c8503))))) (q (q (q (q (w 0xa52399c7330845 0x185a2d6c41d0b5a 0xd6421144e989d2 0x14ac2cb841c900b) (w 0x202622784be900f 0x6e2405c1db032d 0x1d5c26b480d89a2 0x204612a829b101f)) (q (w 0x162228dc0b10a35 0x204e2a285898b5e 0x20561ac81a105d2 0x1f1414d4817809e) (w 0x14d240dc2551033 0x29407445358a32 0x207e1af8420903b 0x208628485070001))) (q (q (w 0x3a20a3c105028d 0x154c2e048238092 0x80a412c259049e 0x14642a3420383d2) (w 0x209e1ac82e88a8f 0x14642ae4829809e 0x1fce3f981a48abb 0x108a2f0c22d0bc1)) (q (w 0xd64171482b8fbe 0x15362a681a4905b 0x6e22c7c58f0601 0x1372417c26704c2) (w 0x17242e347578eae 0x1274418c5ab0b8f 0x14b241ac4231067 0x160a2abc5570bc6)))) (q (q (q (w 0x200c34848378b6a 0x20ee2da853e9073 0x15dc24e85190b99 0x20f60e482048a33) (w 0x14c42c3c5c90b0d 0x17da420c0eb107f 0x80a421c35906be 0x15c414c4845845a)) (q (w 0x13c4208826908f 0x14242838738904f 0x142611687248a0f 0x8b439cc82f0409) (w 0x17242a1484183d2 0x812424c5310a87 0x201a425c1e9045a 0x11cc406480787e6))) (q (q (w 0xa6c289856e901b 0x5c40c888408a27 0x14be2ea852e9083 0x213e073884d8ae2) (w 0x132427a48518532 0x202e0b8880a90a7 0xe0a42ac4fd1011 0x1ecc36d48578766)) (q (w 0xa9437e88170f56 0x113c01e81850576 0xb1c3da47b388a6 0x114c227803d054a) (w 0xc841e4830c8f6b 0xb641b983850706 0x205c3284859854a 0x47c08e88070292))))))) (q (q (q (q (q (q (w 0x12843d983830766 0xcf427481850576 0x13ec01e82a505b2 0x69c42a845504e2) (w 0xcf40ee81df0362 0x6cc3da82a505b2 0x156413847b3807a 0xa943d982d106e6)) (q (w 0x6cc0d881a710aa 0x7b43e380d88ab3 0xc8418683a70956 0x1e9c1c18385072e) (w 0x115420d82d106e6 0x5c401e885508a6 0x6cc0c881dd054a 0x943df83848f67))) (q (q (w 0x11543fe82090306 0x15640ee81a702e2 0xa943d982d9067a 0x156601e81b30f6a) (w 0xa6c3d9c84d01d1 0x1ff611684c48f8f 0xf40b88559032e 0xefc2894559889e)) (q (w 0x12dc354480784b6 0x156440386f490b7 0x12dc374485d90aa 0x205c36c82cb10bf) (w 0x1aa427481850576 0x1bc442e86371082 0x11dc37a45598ab2 0x204437a485d90aa)))) (q (q (q (w 0x21742ac869310aa 0x217614584fa9023 0x492430c0a101d5 0x1ee416c41258206) (w 0x1fb2431c03d054a 0x1f52431c8630596 0x205c37347d58ab2 0x165c2104865858e)) (q (w 0x20fc0744597871e 0x2192433c829107f 0x215427481850576 0x218c3d8864490cb) (w 0x1c6c274881110ca 0x11cc3d3486590aa 0x87410a83970956 0xa941688373098a))) (q (q (w 0x1f544088453089e 0x9541d98512842b 0x204443284a10706 0x150440b883890d3) (w 0x9cc14a85710a2a 0x12aa28ac18509f6 0x145241cc37703de 0xaec432825510d2)) (q (w 0xb1c19e855908aa 0x40c04b451589d2 0x145440b86908207 0x156427482bb030a) (w 0x85416c44e9858e 0x85601e84e9054a 0x18b228ac25b0a25 0x156434e8863100e))))) (q (q (q (q (w 0xe22274c81109d2 0x5415a85130766 0xa940b888691072 0xf412a87d508a6) (w 0x8562748811042a 0x156410a88650d41 0x19c1b7421590aa 0x114e0ac80830116)) (q (w 0x2052274c0570109 0x8bc2624513809a 0x1f5610a844f0ab3 0x22c041831f06dd) (w 0xb2c02686e6863f 0x12dc09687010102 0x17242af85210422 0xa642b685730bd6))) (q (q (w 0x180c32e835f04f6 0x180a096c159029a 0x2054020804d08a6 0x1b9c405819703be) (w 0x5c40c282cb05a2 0x85420d803d0576 0x1bd2229c7d510aa 0xa9438d82c70f72)) (q (w 0x10404586028a43 0xb6440a8513066e 0x65c0ef85210dce 0xaec0b881851016) (w 0x114c3ea803d054a 0x1adc0c2812d10aa 0x4b610a87d510aa 0x65c1c181dd0f7d)))) (q (q (q (w 0xc2419e83e70dea 0xa940b882d90606 0x1bd2229c41b007a 0x114c0cb81dd0e4e) (w 0x1c6c22a803d02e2 0x8543ea8855025a 0x3bc3e486f4825b 0xa9409682d1098a)) (q (w 0x113c10a88550e36 0x10418f8602825b 0x65c0ef88150a26 0xb2c16886e71016) (w 0xf415d8171030a 0x4b43ea88550836 0xc7e25b86b6825b 0x1f5442a812d0e02))) (q (q (w 0x114e23b84d4825b 0x1f22290c373072d 0x12aa2afc2a505a2 0x13a2121c2450486) (w 0xa0c27d47b980c6 0x5c40d884d1032e 0x9540c287cc8507 0x1f323e4c12d0f7f)) (q (w 0x1ea427d47d584aa 0x6cc0ee855f0f4e 0x13141b9822f032e 0x113c01e82a502e2) (w 0x4b4269841b08aa 0x1312096c2d1042a 0x4b4349455f8462 0x1f2410a844f0abe)))))) (q (q (q (q (q (w 0x1bc0118384825b 0x1284045808702b2 0x205427d85f10082 0xc0c19e83370a26) (w 0x61439382d90d22 0x115401e82a50576 0x77c0ee86930d3a 0x8c44058197034e)) (q (w 0x85401e8171045e 0x113c262812d0f92 0x8560e48270825b 0x21042f0884b0506) (w 0x65a141c455007a 0x1dd4108451382e2 0x8b426047278532 0x1e9e15583888eeb))) (q (q (w 0x6823d4c475092d 0x1f5434b47c98ff2 0x202e38581850fab 0x202a408c5470339) (w 0x4b427e844f0abe 0x1f52405c8090a02 0x13f438587070506 0x1bdc25b86ad067a)) (q (w 0x1404096818505a2 0x95414d42839012 0x205e427829a8fab 0x140427e87bf0e15) (w 0x1baa3dfc12d1012 0xdcc1c247b58f6a 0x18ec2b887ea9083 0x1bac2a087ed0baa)))) (q (q (q (w 0x61436e804f0342 0x1efc34b87b50e0e 0x1c1c405861b0506 0x140409684fd0e16) (w 0x30411142839012 0x21240754541845e 0x6823dac04f0342 0x4043be47bf809e)) (q (w 0xc06d40ff81fe 0x123c0dc40db800a 0x1e363c685b68fdb 0xe52404c3ff0729) (w 0xe62405c37907f2 0x17da427c0cf06f6 0x13da2fbc04f0092 0xf411248558812))) (q (q (w 0x17542e248638076 0x3ec00e820690cb 0x21ae394849690d3 0x60a2dbc5d50b6d) (w 0x72610382050392 0x66a201c4030865 0x88c0b881db018a 0x16c07d45d58442)) (q (w 0x21be15d845e90db 0x113e1cc844f0449 0x8522dcc5c90b71 0x85610382050476) (w 0x12742c2c8650b09 0x1341ae85c985d6 0x21c60c8822090cb 0x65a123c105048d))))) (q (q (q (q (w 0x65e0ee821f0072 0x116a10fc4e30e35 0xd741754873806a 0x143e287800090eb) (w 0x89243bc4010735 0xa243cb4879832a 0x21ee0d882708f2f 0xa2427a81e10441)) (q (w 0x774112487d8992 0x81a43fc1e90e4a 0x10041cb483d907a 0x1400180e29103) (w 0x221624284fa9107 0x12722bbc5790aed 0x1e5c392488786ba 0x222e01081289113))) (q (q (w 0x1fd2446c0790691 0x37243ec1e910fa 0x88206ec0e10016 0x7c1c240e18072) (w 0x11dc3ab8296911f 0x22463ce8298852f 0x224e35b825b0c5d 0x2256373825b0c69)) (q (w 0x225e0f480c10ec9 0x20340dc828509ed 0x840e581829133 0x1f61a3807c9137) (w 0x65a036c02300d9 0x5bc44d419782e2 0x6660b881989137 0xb720f8c17303e1)))) (q (q (q (w 0x11bc24942dd854a 0xb6e15282da8927 0xb6221bc2a9086d 0xa8c15c42d9854a) (w 0x66e0b8819a8573 0x60a241c46d0905 0x5bc0c0418382de 0x225e11588968303)) (q (w 0xb0a0c7c16d031d 0xa7c15742c38542 0x122e235848a855f 0x1ee23b8c0d30ee1) (w 0x21fc14047b982b2 0x143628680008503 0x692000c50b0001 0x152c0d2450b8a92))) (q (q (w 0x6962a781a48a93 0xc020e0c5550381 0x1644180454b8b1a 0x15562c983008a9f) (w 0xe82180c5950601 0x17ac29b43a18b3a 0x7062f181c08a6f 0x14ca1d0c5e30741)) (q (w 0x16bc29c45338b5e 0x148e2bc85228a73 0x152a285c5dd0a15 0x177c2a4454b8bba) (w 0x14f62e7853c8a93 0x692000c5bf0001 0x16fc2a741a58b7e 0x147e2d1851e8a9f)))))))) (q (q (q (q (q (q (q (w 0x16822bcc5a30af9 0x168c286457d8b46 0x15562d185548a1b 0x5228ec56b0a39) (w 0xa8c00a42a7854e 0x15ae36780148547 0x5214ec29d0029 0xaa400a42a5854a)) (q (w 0x163635d80148553 0x522c8c6bf0029 0x1b0c00a45938dae 0x167635280148b2b) (w 0x522d0c6cb0029 0x1b1c00a45a38c26 0x16fe34780148b5f 0xc3200ac6330029))) (q (q (w 0x19a418640138026 0x26004830c8b9f 0x173a007c00f0619 0x5d421b430d8d02) (w 0x15ae33f856a886f 0xaa214ec6670539 0x19b42c642a982ea 0x164633885908b1b)) (q (w 0x16522c9c6890b25 0x19942ce45958cea 0x168633d85a08b3b 0x16ba2d1c60b0b45) (w 0x19842df45af8cf2 0x5631580148b7f 0x11022e7c17b03f9 0xad415345dd82f6)))) (q (q (q (w 0xf441c1838906ee 0x94c12a86448bbf 0x20f400e81828bc7 0x4c36945eb840e) (w 0x184e38b8009001e 0xa8a319c5b50879 0x3a334c0c50176 0x1392340c3fb080a)) (q (w 0x1a96241868f839e 0xe2435dc3230942 0xf4435fc7410706 0x20f413882048d87) (w 0x88a363c4a309a2 0xaac1c246cb8f2e 0x1b5e3ce82948d9f 0x1a623cec477110d))) (q (q (w 0xa3a43fc691057e 0x13243f884f703c6 0x19a415282fa910f 0x18b244ec0bb018a) (w 0x138244fc25504b6 0x9ec35346a58d4a 0x2ec2df48a18ca2 0x1fe424e48a3818a)) (q (w 0x1fe6024835f0346 0xa6a452c0a50731 0x15ec15748a78492 0x22ae39887d09153) (w 0x22be14d88ad8ade 0x22c6105889b0251 0xbaa459c35905d5 0x151c0d1482b9056))))) (q (q (q (q (w 0x20ac41a85b10872 0x22d61ac804f100a 0x22de13c80a90fe5 0x1fca45cc1cd0905) (w 0x13da0c6c189031a 0x7340c147f38992 0x1c9445b86a8839b 0x39c0238043014a)) (q (w 0x1bbc35e866f01d6 0x6140ce48b784e6 0x7a4101822102ee 0x68c02188208407) (w 0x97c0bb8099013a 0x142c2a685630416 0x121424b847b116e 0x9e4329841509f6))) (q (q (w 0x92410186a904f6 0xa6c13982390992 0x19bc26981f30532 0x232101c6ef0d7a) (w 0x5dc44d81a30082 0x14d42bb8202811b 0x175c2e385db0a8e 0xc02101c6f30976)) (q (w 0x139a45bc35106aa 0x19c10484830946 0x22ee094889b00ca 0x127245ec09d01d5) (w 0x10723bcc4230ef2 0x97c13f83b707de 0x152445b85630ace 0xfbe11c85530a16)))) (q (q (q (w 0x6742b1c1770411 0x10f22b3c1e903a6 0xfba45fc47b02f2 0x1de414d88bf0ace) (w 0x8342b3c4c90532 0x134c0f980e5046a 0x15dc37786bd0cde 0x17442da85db0a8e)) (q (w 0x175c2e385d90b4a 0x1ba410186f30976 0x91e0f582468407 0x83e074820f0341) (w 0x176c2bb88a70405 0x125a101c6f30976 0x672460c46908d6 0x41a461c16d02d6))) (q (q (w 0x41e265840d06f2 0x83e2a38535041d 0x2de05b80010a51 0x10543f9440d8056) (w 0x133626684e48a53 0x97e12f81a50ac9 0x158e3fb85630345 0xe1c45d81d100d9)) (q (w 0x1b61ef84e70252 0xad406980cd0551 0x10dc16582f90732 0x8222b2c3730956) (w 0x23161ef81291136 0x18bc45dc3df1175 0x22ec31c48c78be6 0x128c03648bb8bf6)))))) (q (q (q (q (q (w 0x4293406d918a 0x149e1b9878a8003 0x7b41cb80d30545 0x2340e18182918b) (w 0x10741f588c50412 0xe0c1c283b3056a 0x16942ed854706e6 0x274206408d8bb2)) (q (w 0x3ac07481a10132 0x232206c5470a6a 0xaba462c5f30cca 0x232621d843d02fa) (w 0x189a465c0250571 0xa64315827b011a 0xe52046c5db0aee 0xb2c31388cd882a))) (q (q (w 0x12ac1f7843704fa 0x23446381e9117e 0x18d432082990536 0x15dc26981f30bde) (w 0x151c46185d10b6a 0xd641a588c10bb6 0x1694264877906be 0x12ec2eb85c70bb2)) (q (w 0x39a036c37300da 0x1532046c0a90132 0x9d413c820f0a0e 0x15dc14d82570532) (w 0x14d404685471186 0x2312054c5db011b 0x1034020856503d2 0x176c2a388c30256)))) (q (q (q (w 0xe7422884368a0f 0x1a9c0f480d50956 0x13ec237850708a3 0x15dc20a829904e6) (w 0x230405483730bb6 0x822283c5d70b8e 0x192c0bb88bf83d2 0xfbc0e9827d033a)) (q (w 0x230446184d303e6 0x95c14c83ef8ef2 0x1b405485070536 0x23042ed85470aee) (w 0x1de41af83590696 0x171c2ec85a50992 0x1b610184bb0bae 0x121424b81bf04bd))) (q (q (w 0x9d413c827309f6 0x230420a82990536 0x6fc3c58162837f 0x13241b984d303e6) (w 0x18bc06a8396837f 0x125c23a84e707be 0xa6413984fb090a 0x97e2648373082a)) (q (w 0xfbc19181bb0905 0xa6414d84e7070e 0x6fc12f816307be 0xdcc461841b01ca) (w 0x2a425d41bb8992 0x167416280088153 0x1dc41ca81e903da 0x114420a83730aca))))) (q (q (q (q (w 0x11d427383db0792 0x13ec2378485092e 0x1034020829904e6 0x58c09584150152) (w 0xd6403681bb022a 0x39426487790696 0x17642d285770836 0x23042ed85471186)) (q (w 0xdcc25d85d70b8e 0x8d4105406d8406 0x22fc35140a9841a 0xa7c21f81770152) (w 0x17442da80e500da 0x53c2fd406d8976 0x18e432a80491176 0xa64046827b041e))) (q (q (w 0x171c46085db0aee 0x2a636084bb0bae 0x1b0405485670d55 0x171c46188c100da) (w 0x15dc2a385b50b4a 0x176c2e885d90bae 0x80c26981f30976 0x2a619384e480db)) (q (w 0x1daa0ddc2c50e55 0xf241c141bf87b6 0x6ec0df861304bf 0x1614175427586e6) (w 0x11d415585c8864f 0xfbe1ef84e7070e 0x23636887150119 0x2342d885cd0ef1)))) (q (q (q (w 0x13c1ac83ef0c86 0xdcc26482750dca 0x16a42e28778811b 0x1b9402783590ac6) (w 0x1ad40f484c904ea 0x80c03686ff011a 0x23621c849c80db 0x80e1ac82eb0346)) (q (w 0x15dc14d43ef809e 0x924206c4bb0bb6 0x9d4379445180da 0x145c2e383ef0dca) (w 0xa6c2b885730fee 0x1b412484510dfe 0x9d61aa842280db 0x3a2228c16b0879))) (q (q (w 0x11dc21d4507809e 0x159614f86d50ac7 0xc0424d83330841 0x13541da88c1116e) (w 0x9641aa81d90aa6 0xa6424e8497049e 0x230437a84770536 0x176c2a385771186)) (q (w 0x171c2ec85a50e62 0x17442da85650bae 0x1c4a2b3c06d0976 0x17261658585895a) (w 0xe1c19280230571 0x34c3c9476b8252 0x17262e483948f27 0x17241f588570839))))))) (q (q (q (q (q (q (w 0x176c2a383ef0dce 0x171c2ec85a50b12 0x17261b984bb0bae 0xed42a5857b1191) (w 0x12741a8835509aa 0x1cc42da847707de 0x151c2ec85890ba2 0x175c2e388c10bb6)) (q (w 0x159c2e4857b8976 0x12ec2e885b50aca 0x12a41c1456780da 0x1726094889b0412) (w 0x15942b3857b0e01 0x1b425d85d10b6a 0x15ee367843a8acf 0x114c2f285b706e6))) (q (q (w 0x1c7423b86ff0de6 0x1bca036c06d0ace 0x1b445dc3b30f06 0x8d2036c5670dfe) (w 0x8d6105820903d2 0x1fca2b3c2cb0729 0x93c26c48bf8516 0x11fe23f84d489b3)) (q (w 0x176a000c0010145 0xc4415748c58a6a 0xc5418b8440855f 0xc5646284ba8623) (w 0xba218bc2490529 0x11a421e48c7809e 0x233e04780009193 0x194a468c0250545)))) (q (q (q (w 0x1e0c35448d38f06 0x93c13b829491ab 0x236628284f691af 0x236e0be80470345) (w 0x3a4075802b119d 0x68a46ec8c30342 0x176246fc0eb1092 0x5bc46848e18b12)) (q (w 0x151c46d88dc91a3 0x35432948dd8a6a 0xe1419083e691c7 0x3c009864e91cb) (w 0x23a600982a491cf 0x4c004800f0b29 0x1f7c17548eb8dfa 0x15a413f47df8842))) (q (q (w 0xa643e981a084ff 0x23b60c382790ad3 0x7263a481ed0391 0x23be16680d70731) (w 0x3aa3f3c7e70845 0x161c17548f1909a 0x1e3421d48f38a62 0x159e1b9856691eb)) (q (w 0xe0c1c283210571 0xc5a47cc00511ef 0x3a4297884b0ae2 0xec06c4317814a) (w 0xdcc47c8397072a 0x23f600482b891f7 0x23f247fc0d90731 0x24061c183850642))))) (q (q (q (q (w 0xa52481c00f0b39 0x20ec21f4905901e 0x242620a8652920f 0x2292485c4151141) (w 0x105432848a58576 0x243e20a864c921b 0xb4425587e51201 0x13141ca84650892)) (q (w 0x8b40f486e306e6 0x244627e876c8fcb 0x1f9635387e50db1 0x2944334913809e) (w 0xdcc1ca83970576 0x212642480e890cf 0x61405289158342 0x1c960f482210e4a))) (q (q (w 0xc5c2b481850449 0x7a4116872504e6 0x219c48bc6a9062f 0x207411247e58fca) (w 0x15a42b881850a5e 0x1a9a40ec2730532 0x244c3f24317862e 0x23441c247e580da)) (q (w 0x119422780d70bc2 0x7a41b984c511f2 0x13c35386d9045a 0x210415587de9227) (w 0x244c18b891706b2 0xc5e03687e507d6 0x2123efc4fd0fe5 0xd2c0a78121027e)))) (q (q (q (w 0x22bc41a8249112a 0x1b7a09fc6e708ee 0x216416887e5896a 0x1e0c01183b3027e) (w 0xe5c01d858d070a 0x83407288fb072a 0x13c37185f70082 0x243209fc37311f2)) (q (w 0x24400048fb809e 0x4c4073841d022e 0x15d429b852f0b4a 0x2bc14c856d0ae2) (w 0x4fc1f588fb04f6 0x10c02381f30db2 0x45e02786b90cd6 0x240414d83cb1129))) (q (q (w 0xb443c188590ae2 0x12d407486df0a5e 0xe541cb803b014a 0x45c36c86e306e6) (w 0xa6405787b2827f 0x4fc106890b121a 0x1f8c37a413f822e 0x9cc10787df0b9a)) (q (w 0x145c2e383ee8cd7 0xfbe2b885730fee 0xd641f7866b0531 0x1ece10782988cd7) (w 0x45c03688670cd5 0x1eca335c317027e 0x216621085b10aee 0x4fc33583eb06b2)))))) (q (q (q (q (q (w 0x13ea08bc317022e 0xcdc1b7413f867e 0x11bc23984f2862f 0x29415d839c8cd7) (w 0x2256390842090cf 0x225407448fb81d6 0xb1416688e89217 0xc841e588e6859b)) (q (w 0x1d2446981bb070a 0x1966313865906e6 0x96c45748d38ca6 0x239c27e865c91cf) (w 0x3c15148d391a6 0xe14486c01311d3 0x235433283cb07ba 0x19961b9862f0d66))) (q (q (w 0x15bc46ac73109a9 0x1e0c1d984770532 0xf2c486491384f6 0x1c6c1c287830562) (w 0xdcc3a486890c8a 0x13f40dd86651226 0x122a486c3730e92 0x61c4578351104a)) (q (w 0x230424e84970316 0x16d42e3821108a2 0x15b42b785730e5e 0x9ec412c4770532) (w 0x1aa437a8917815e 0x8b4486891989fa 0x246e036811711a6 0x117248ec8e70d6d)))) (q (q (q (w 0xb2c2b3891f89d6 0x248447387129243 0x1cbc10881850316 0x13f413d82990ada) (w 0x20c420f4921815e 0x248448e4923893a 0x234c11684bd09fa 0x45c469891b1232)) (q (w 0x1d22469c06d045a 0xacc17f491b86e6 0x924104492186d2 0x249e0b9816f124b) (w 0x3342c982a5115e 0xdcc290891b072a 0x24ae25a86ec9253 0x10541ca892d8596))) (q (q (w 0x116c2478512925f 0x9cc27d892b0596 0x294496839a9257 0x129437a892b104a) (w 0x1d5c14d492b8942 0x11f612c847d0eaf 0xefc498c25b0ead 0x24d602982fc9267)) (q (w 0x5415283cb0619 0x115c0f08512926f 0x14bc423493988b6 0x248602c8920908f) (w 0x13f448e890d0d51 0x24ee325811700da 0x10da486c90d0cb1 0x2464329493d88e2))))) (q (q (q (q (w 0x105427e89289233 0x1aa449fc3730f26 0x1b408b822d11a6 0xe5427e892a9283) (w 0x250420a8771125a 0x8b425e88d3127e 0x1f2a469c06d022e 0x1f2e42783950552)) (q (w 0x1f2c427c2ed0709 0x246c1b981e911de 0x1b446984c51276 0x45c036893f022e) (w 0x24ae0c587268f97 0x1974389892d84f6 0x29427e88071277 0xdcc26284610732))) (q (q (w 0xdcc262890d109e 0x15a2486c20d127e 0x24343e5493f8316 0x1f2e08b806d11a6) (w 0x22bc486c2491095 0x22ba4a1c6f51283 0x13f44a149458492 0x24624a1c7cb00da)) (q (w 0x246603689430f96 0x81412488af0de9 0x24bc35449478952 0x45c3e589431232) (w 0x13f43e588d3128e 0x7b448147cb80da 0x6fc35284ab0792 0x1acc332891d0992)))) (q (q (q (w 0x19961b981bb1236 0x196640389130cb1 0x234e32e80af1275 0x24441c2846d11d1) (w 0xf240b981ed0402 0x13240df86a50956 0x12fc230893d0986 0x240e057892c91d3)) (q (w 0x1966230865911a5 0x1dc620a87711251 0x1962427c373109d 0x6ec33288e90ee2) (w 0x130c11683731236 0x196625f8461127a 0x1fc4332c1e30925 0x2a448847718fe6))) (q (q (w 0x130c11686a88153 0x1b408b87cb0cb2 0x234c48b865291d3 0x12fc230892f11a7) (w 0x1b408b87cb0cb2 0x2094389491391d2 0x1cbc05282110316 0xa64162856d0736)) (q (w 0x13dc0f182730926 0x128446984150e7a 0x196425f84611226 0x23a403681170f96) (w 0xb3400788fe904b 0x2444054846d0012 0x7b410084150816 0x6ec255877102e6))))))))) (q (q (q (q (q (q (q (q (w 0x12fc23084c3045a 0x240c32948d38992 0x23a425f84610dda 0x1f2c03681170cb2) (w 0x171c3d4891091d3 0x1a941f2857304d6 0x9cc24283030532 0x10543f987f10ee2)) (q (w 0x132432c841b11d2 0x24f441288d306f2 0x45c3e584bf08c2 0x125a08bc0e500da) (w 0xdec15343e58b8e 0x127410785cc8cb3 0xd641f784770532 0x13f411687010d56))) (q (q (w 0x1b6c02784bf098a 0x1aaa3d4c06d022e 0x9cc2e68725041e 0xfbc23b8299093a) (w 0x13f425e870106b2 0x21f4425420f809e 0x23742e64725845a 0x13c23b88e7093a)) (q (w 0x1d64380482586b2 0xecc14d8249104a 0x1ea410788b507de 0x1b6c360806d03e6) (w 0xa1c438420f822e 0x1ea6124820487df 0x1c02469c1e9115e 0x1b408b86ab1282)))) (q (q (q (w 0x1c9627e872491bb 0x1aac33a86fd11ba 0x82246ec06d022e 0xd22474c89b0952) (w 0x1be23d5c7ab091a 0x1e43d588ff896a 0x20d4475834b082e 0x17241d983dd0796)) (q (w 0xb7c02485fb029e 0xcb4475407988ee 0xe2418083750562 0xecc1dd83b50706) (w 0x1eca2e4c6fb0d82 0x135439885e90ade 0x1e447685530b92 0x11dc46e820f0ce6))) (q (q (w 0x93c12488e70c72 0x45c37d88af04b2 0x237448b86550dd2 0x23fa03cc1170e02) (w 0x1d7c03645c988c2 0x83c46e85c900f2 0x1952036c11700da 0x213c1ca4079815e)) (q (w 0xaec1ca420f86e6 0x2bc13d81328b93 0xa7c17186b88267 0xfd421047ab8542) (w 0x1ece205839487eb 0x846057827b0421 0xa0e22b828308b1 0x112c427c33f05b5))))) (q (q (q (q (w 0xcf41c982d891bb 0x16942ec43938076 0x23b61b0843291d7 0x130a481c5030985) (w 0x940c149138a02 0x24662e3849a922f 0xc9e1ae83270f39 0x13ca1aec5b70875)) (q (w 0xcc439491d91ba 0x89401980f690e7 0x11dc47a84dc9253 0xc5c04348f584aa) (w 0x24ee2778226925f 0x10824a0c0c9072d 0x15c07d494391d6 0xcfc2258492928f))) (q (q (w 0x252e1af849c9293 0x20d24a6c055054d 0x2fc07c494f86be 0x108a4a8c05102a6) (w 0x13724a9c49b1062 0xc407d478d8f1a 0x1ccc26e403181ea 0x81c41e81828e67)) (q (w 0x115c096845892ab 0x255e1f9842088b3 0x144c03b81db0105 0x76e1b983988107) (w 0x3860f480e10a11 0x48a4acc0d703b5 0x23424adc13d0286 0x2576105820503da)))) (q (q (q (w 0xe0a283c5350a0d 0xebe35e83a9075e 0x257e14f82a11059 0x1ae24b0c2b50711) (w 0x12c4368495f92be 0x1234163845692c7 0x259e1ed838292cb 0x1af24b4c05701e5)) (q (w 0xdcc3a2496b8f06 0x25be20284f892db 0x25c600980090539 0x1af24b9c4b10d45) (w 0x25de36a897587a2 0x25e614f82a105cd 0x1b124bdc29f1001 0x123422f495f92be))) (q (q (w 0x238647084ba92fb 0x139a4bcc04f12f2 0x12dc360497f87be 0x260e1ef87831303) (w 0x226405484170011 0x4340d581b1047a 0x13f436686670222 0x260e14e89830992)) (q (w 0x1af2408c8110b79 0x1b441d786a31306 0x15742de498392e6 0xe5c19e8398930b) (w 0x261a4c4c6c1130f 0x1b340098093012a 0x25ac1ed86bc9317 0x8c4102496b9316)))))) (q (q (q (q (q (w 0x25ae4b589809317 0x12fa4c6c3db0f05 0x25ac4c1498f88c2 0x1e0a4b5c3af0d46) (w 0xe0a4c1c37311ca 0x23941c147ad8f5a 0x260e4c1898091cb 0x1a8c4c8c3731301)) (q (w 0x20044c281f89327 0x8c4346825502f6 0xe1408d801f01f6 0x1b5414f89930706) (w 0xa744b986d112d6 0x26160f982328237 0x18441c183b31169 0xe1415a86b90236))) (q (q (w 0x1a8c1d7896b1306 0x1a8c4c886c5053a 0xa76168872a8237 0x25404984b71311) (w 0x46c04a87ad0026 0x1af41d786a30d9a 0x91412084f6812b 0x9061e986bc8237)) (q (w 0x1a3245ac4011301 0x15dc2de496b9036 0x262628084be9307 0x4444c8c3d30705) (w 0x1af41b988810126 0x260428084010236 0xebc4b986d1012a 0x55c21940958d46)))) (q (q (q (w 0xe5401d8396875f 0x10dc12181129303 0xeb400584610f26 0x16d42b247939302) (w 0x13c17389938b06 0x1af41b987930d72 0x25414f86cd0542 0xb4c3d6800e8f27)) (q (w 0x26041cc83ad132b 0x184406386bd06e6 0x1e4e04a86cd0f26 0x10dc121878b0221) (w 0xdcc4c083ad0016 0x44636680950f26 0xe04121c3230905 0x8f412283df12fe))) (q (q (w 0x50c089810d0356 0xeb408882d70732 0x25400583731302 0x9ec14c410d8f26) (w 0x43608686bc8223 0x1af40a1c3731301 0x4c429c8560848b 0x2be057821104f6)) (q (w 0x1b3406389950731 0x2bc487432386e6 0x62c35e83230c22 0x9141d680fd07d6) (w 0x3a057c0950d46 0xe641cd833906f2 0xcc01c82fd025e 0x260401c891e81fb))))) (q (q (q (q (w 0x129416b84bf0732 0xe6c27584be825f 0x4bc22d84570072 0x43405786c905ae) (w 0xe41cc4095812a 0x43625b86a2815f 0x1eea04ac0950d82 0x10ec35c85b506b2)) (q (w 0x4be23b829f08c2 0x10ba122c55f12d5 0x199427b432382a2 0x12d435143ad89e6) (w 0x66401f44378d92 0x1a8c04a89628333 0x6fe1b981be812b 0x260229cc47512fd))) (q (q (w 0xdcc44045618942 0xdec04b46658d7a 0xe0a04bc0bd03da 0xdcc148479386ee) (w 0x1b3400789708f77 0x101e203842c921f 0x18424b8c4ff0d85 0xffc487497992f2)) (q (w 0x133c1d8499587f2 0xcec27c499787f6 0xdcc0dd49998672 0x266e26484e68377) (w 0xc741c084a109c1 0xdd43d1499d8632 0x1af23d1c99d121e 0x8c4489499f879e)))) (q (q (q (w 0x25cc28086d09343 0x268c4cf842a9347 0x159245ac6a3116a 0xa6c2b785b509a6) (w 0x25de215897704b6 0x10ac4bb82410c61 0x1a8c25b86c1132a 0x10241d74241916a)) (q (w 0x1b442808240875f 0xf0c35e424192e6 0x1af41ba8996916b 0x26024bbc8b5012a) (w 0x117c364498186f2 0x151c0d084b5030a 0x17d402682e50b16 0xd9419d83370d72))) (q (q (w 0xa844bb890f06c2 0x9041a586a3053e 0x1344c982e492ef 0xd841b286b90bea) (w 0xd2c14f82a1121e 0x22d41d8499589a6 0x2544bb849f094a 0x1a921d8c241132a)) (q (w 0x614364845f093e 0x162c2a381a1096a 0x1ae42fa804d05ca 0xd841b2833b066e) (w 0xd2c14f82a1121e 0x1e8c35e48b58a06 0x1a8c4ba88b50612 0x1b542818241012a))))))) (q (q (q (q (q (q (w 0x2564b986d10762 0x25419c83fb121d 0x267435e40958482 0x160c2da85650636) (w 0xa7c150804d05ca 0x17d41b386b90696 0x1404120809506d6 0x1b2204ac9730da2)) (q (w 0x1b2120c461096a 0x8c430882e5896e 0x130c04a86c50d46 0x160e12086a28763) (w 0x20042dd85890f55 0xd6414f83b10d1a 0x25436285830d72 0x264c3d543b1897e))) (q (q (w 0xecc3c1458389a6 0x95435e87330f47 0x1b0404a86c508ee 0x1f2c3464733821a) (w 0x1b1412286110e66 0x43436083b1012a 0x91635185830482 0x8ca2c1c0e50465)) (q (w 0xbf402e8611022e 0x90426284370596 0xd7c1ac85f50d72 0x1b1435182450696) (w 0x25608686c1012a 0x116a086c37b0521 0x1184165893901fa 0x25427e86d481fb)))) (q (q (q (w 0x25635189630762 0x107208bc2c705f9 0xde41cb424187e6 0xec647082e6848b) (w 0x10de36283f30c99 0x10da326c0c51251 0x130a0afc15f02a6 0x12cc364443789fa)) (q (w 0x131421b86d5025e 0x1cce25786d08d47 0x8bc39946a38d46 0x12ea351c0950d46) (w 0x25ec2da87338ba2 0x8bc34686d10f57 0x210436047cb8456 0x1b12351c6bd0d46))) (q (q (w 0x25411786a31226 0x1b040648664916b 0x1a8c3628095095e 0x1d0a332c8b50da2) (w 0x1b02351c3d109fe 0x7c07b48b5895e 0x1624440895e91c3 0x1b242dd83730522)) (q (w 0x12bc25685650d82 0x244c09786c4921f 0x1e0c36084b30d92 0x131423b84d50766) (w 0x1b442b285b90bce 0x25aa097c4d3121e 0x4be04a812f0456 0x7a4115883d1111))))) (q (q (q (q (w 0x1b3433387ab0d1a 0x8bc21b4565812a 0x2542b286d10d9b 0x252097c12f0daa) (w 0x32445a45658f96 0x17d23d5c095025e 0xe3c173815f009a 0x16cc2dd872d0b12)) (q (w 0x178407d868d12f6 0x1ae42b287ab0da2 0x1b04468801f056a 0x32406280bb0cd2) (w 0x199c150812f014a 0x4be3328095053e 0x1af20afc5eb01ed 0x14f40c7412f825e))) (q (q (w 0x14f6145822885cf 0xa522b2c12f12f1 0x16417c45b384aa 0x2400985908b77) (w 0x91a2fac6f1001e 0xb5c32c4247850a 0x223232cc39b072e 0x4c2d1466586c6)) (q (w 0x168e3108009001e 0x3a334c3770a21 0x214a396c36106ce 0x8ec0dc47ab8f2e) (w 0x1f2e27284e1039e 0xe6a3d9c3790f65 0xd1c249488d8192 0x14044c741e583ca)))) (q (q (q (w 0x22d613d8568868f 0x5a60b4867d0e49 0x1a1a33ec22d1225 0x5a6116816911a6) (w 0x243e02782bf0a35 0x130a494c3590fcd 0x11dc21e495f845a 0x230c41d845092c7)) (q (w 0x151c461445188ee 0x1a0c25d85db1187 0x1e0a0b4c16912d7 0x25d6337897387a2) (w 0x19ca4bbc4a9040d 0x5a43318975096e 0x25e627f84be92eb 0x1826118806d0c11))) (q (q (w 0x25ee0b484b70cc5 0x130a4c9c2310985 0x25d433b897b0c12 0x924273460992d6) (w 0x10341d984750cef 0x25ae1af8423093a 0x182425884fd0d05 0x1a1a0b4c1690cc6)) (q (w 0x5a60b4860988a2 0x722331c6330a7d 0x74424141c986ee 0x140c36149758656) (w 0x138c12487cc92f7 0x1a1c27e816d0942 0x16f421e847508a2 0x5a432f816b1186)))))) (q (q (q (q (q (w 0x16f421f82ab070a 0x5ae337816b1186 0x10d221fc3df09c9 0x5ac34144518672) (w 0x1f6c314416b895e 0x5a432f816d0f16 0x18240b5867306e6 0x2f408641698cde)) (q (w 0x5ae2008394821b 0x382097c12f0c21 0xdcc4c340e1845a 0x138e26486c682db) (w 0x2a20e4c0110391 0xddc47c40a98992 0x2a627e80a88c13 0x185223fc31308fd))) (q (q (w 0x4a22f6c5f70bda 0x13fc3f8461192ea 0x197e1b684348c53 0x1aaa337c4c90955) (w 0x13ea339c4af0962 0x12dc37f4683891e 0x10f2343c6730d6a 0x11bc3f646c78f1a)) (q (w 0x1144217478d88be 0x1f3627e87f088a3 0x16ea3edc1d50935 0x15fc16145bb856a) (w 0x15fe27f88be8587 0x10723f6c0b101d1 0x3fa461c4210626 0x5a40c640ff82d2)))) (q (q (q (w 0x143e0b4850e831b 0x1432410c1691041 0x5a42a8450d82d2 0x154e0b485528aa3) (w 0x142a2a6c1690a99 0x5a42a4450b82d2 0x6960b481a48a93 0x1df205bc169016d)) (q (w 0x5a4000477d82d2 0x5a60b488ce8003 0x4c22a7c54f0b3d 0x1b6a2cfc08f0122) (w 0x87422e48cf86b2 0x11843ad87bb0596 0x1b9c1ad8602843b 0x84089812691f3))) (q (q (w 0x1f3435b4975800a 0x26761ac849a932b 0x4c004800f0b5d 0x33c1cb499f8e0e) (w 0x4e409449a386f6 0xc6c17c4139824e 0x269e04f8636934b 0x73e0e881cf0251)) (q (w 0xdc20e8c0c90a41 0x6144374371866e 0x11c423788c70f7e 0x231e0bd81a290df) (w 0x10f24d4c19b0441 0x145c43748119022 0x12742e685c50a8e 0x68c3e781f890df))))) (q (q (q (q (w 0x1b434e41f982f6 0xb0e28782c28f9f 0x25521c7c7dd071d 0x12ea3eec1e90456) (w 0x11cc3f048919122 0x100427d49ab88de 0x1df24d6c46f08e6 0xa2c42a49af84b2)) (q (w 0x26c602781a290ab 0x11cc1248255043d 0x6340ce421f88da 0x2be01e80ae833b) (w 0xb6a4d9c5530b81 0x12243be49b5807a 0x26e60fa829a936f 0x13ca4ddc81b0d39))) (q (q (w 0x26f623784730812 0x1aca4dfc4791069 0x1c3c262822d096a 0x26ec238846f0506) (w 0x1bc2238c75f0e36 0xb8a378c3b30f06 0x1cda171c43b106e 0x12cc37e483788ee)) (q (w 0x1c3e23884610e1e 0x22c23e7c81b0f9d 0x1904107815907c6 0x92412a825b0d3a) (w 0x13ec2ff8273052e 0x20dc41a83eb06be 0x11dc3e786210de2 0x11bc23984fd0e36)))) (q (q (q (w 0x11c420d830b060e 0xc1e38784c30716 0x1f3413983eb0f1d 0x21ba2ffc4fd10a6) (w 0x1c6c371846508ee 0xd64238846f0bfe 0x60a378c3070dc6 0x22c4105814d12ea)) (q (w 0x92412d83b30c82 0x206c45788350d3a 0x6b42ff871b08ee 0xd6418581b708de) (w 0x1bc431083070dc6 0xa6442687ec860f 0x17fe478829a8617 0x1382320c5011379))) (q (q (w 0x1b8e236847307b2 0xc1e18389130e0d 0x9cc33583eb0b59 0x1db4124846f09ea) (w 0x11cc23684e10766 0x16b62388307097a 0x1b8c147822d04dd 0x1db42d687070c82)) (q (w 0x11b40db81b3035a 0x11c418384bd09ea 0x1aca0d6c46f08e6 0x206c34e84b7045a) (w 0xc1c0d6871b0f9e 0xa3c11689ba8b5b 0x1c6c2d687070c82 0x13d40db81b3035a)))))))) (q (q (q (q (q (q (q (w 0x11cc2388307097a 0x1f1414941ad88de 0x8c434e821f0367 0x13d413981ad0c42) (w 0xc1c25e846f08e6 0x5ec4b141ad88e2 0x87e00d8168836f 0x40a183c1790345)) (q (w 0x40e1bb81ef0196 0x10b2175c04f05d5 0x12bc38b447186da 0x26b437e45ad835a) (w 0xa6438382730b5a 0x1c5c25d85db0aee 0xfac4d545ad835a 0x19061cf84d48c43))) (q (q (w 0x107414d83b30ced 0x176c2bb846d08e6 0x16b425d85d90b4a 0x13d2236c1ad0e2e) (w 0x106c23784730a0a 0x11b413981ad0b5a 0x10841da88b688db 0x2cc287446f883a)) (q (w 0x11b414c44738156 0x1c5c25d85db0aee 0x15dc14c8621035a 0x6b438b84bb0bb6) (w 0x11b636b84ba835b 0xcbe199832f0935 0x1fca2bfc4090afd 0x1240d145ad89fe)))) (q (q (q (w 0x5ec12981fe8c43 0x8940b888888cd7 0x20f40d6822b03d2 0x1a76115867783d2) (w 0x135a359c0550b25 0x65422d46d7849e 0x5c00c81a28dc7 0x189411586b68033)) (q (w 0xfe039803e8de3 0x676128824b0339 0x153613b827d0a99 0x189a038c1d700e1) (w 0x3142c941d782aa 0x6e60d681b88dfb 0x1ffa140c1ad0501 0x6b44174707835a))) (q (q (w 0x1c5e0d687968e1f 0x226238dc1ad0fe9 0x6b443e4797835a 0x1f3e0d688888f8b) (w 0x22365c1ad0d95 0x6b40074009835a 0x4e0d68012801f 0x2402340c1ad0d01)) (q (w 0x6b447e47f5835a 0x1ce60d687388fff 0xb32392c1ad0e49 0x6b43e542cd835a) (w 0x3f60d680fc8f97 0x1cb23d5c1ad0f55 0x2e42c941ad835a 0x1cb600485be8173))))) (q (q (q (q (w 0x139c19581cf0905 0x4c2ce41cf8252 0x4c2c9432b8012 0xd840d68009105f) (w 0x13240e7483786ce 0x127c27941cf84d6 0x4c007872c90df 0x21f614681b88e5b)) (q (w 0x20be004800f105d 0x222612582510aa1 0x22660b9816f040d 0x22c61b083670619) (w 0x139c03280670905 0xa3434140658252 0x1e6c0eb863a8d07 0x1e6e23b844083af))) (q (q (w 0x24009800f0029 0x103c20b899e91e3 0x1bf637e86b6881f 0x126a195c00f0655) (w 0xd2c21048fd8912 0x34406586d29203 0x258e418849a8197 0x482442c3eb1109)) (q (w 0x13f43ac406980d2 0x6e440682468243 0x138418e8430848f 0x132427f84090d4a) (w 0x3fe19a80fe8863 0x173219ac26b0415 0x120c48849758aee 0xf5c00944838152)))) (q (q (q (w 0x25d414c49ab878e 0x12741988496935b 0x12c42380e89377 0x211e24884fa8097) (w 0x2382479c8f301d1 0x123431449bd9106 0xfec20286129383 0x2716164800e9387)) (q (w 0xb7205cc0bf0171 0x271e17d82ff066e 0x7960a581e509f5 0xa924e4c55701cd) (w 0xa140a3486390c6 0xa1e1438228828f 0x272e25984b70d5d 0x1502191c4090645))) (q (q (w 0xd7c24d45418516 0xa4e28c8292939b 0x214a3c7c35f0f1d 0x1dca4e7c48f051a) (w 0x39a4e8c3d90e0e 0x1c1c27249d38162 0x1254418842093ab 0x13d41a187f293af)) (q (w 0x171c4ce49d98992 0xe601c845a93b7 0x4c004800f0b19 0x155e2ab81fe8b1b) (w 0x21f24eec3cd09c9 0xf643b94285850a 0x21f606080f287b3 0x1c1a4efc22f0985)))))) (q (q (q (q (q (w 0x125a4f0c7ab091e 0x86422e49e38b86 0x279624787aa8433 0x10f24f0c26d13c1) (w 0x12446f486b90d6 0x27a6286888893cf 0x3a24f5c40f117d 0x228c07c49ed8086)) (q (w 0x23ea4f7c15910da 0xc7435248fb809e 0x27c60ad8434863b 0x1382137c23b04dd) (w 0x644143431d863a 0x138602785fe850f 0x642ffc8131165 0x123442e4813802e))) (q (q (w 0x9f4173854c90bb 0x26da4f9c27b05cf 0xa41734487890e 0xa6440181a304a2) (w 0x5ec2bb85470536 0x1d9e3b3829a85cf 0x205a0cec1f50339 0xd6441388fb071a)) (q (w 0x23ee246873c902f 0x91a150c2a10585 0x15fc4f542478e1e 0xa0644c82808587) (w 0x672243c46b090d 0x13c46f419d8032 0x27ae281898e936f 0xf924fac5770f0d)))) (q (q (q (w 0x16c21f2c57308ea 0x123433249f593ea 0x26cc2454665882e 0x27de13c85529367) (w 0x68a476c40511d9 0xa3442345ff8bfe 0xd842034847882e 0x231646280e6880f)) (q (w 0x133638d84cd0371 0x173a4fcc4bf0de5 0x8644ec49fb8f22 0xf342fa848d058e) (w 0x130426480a909ca 0x1da412482530c6e 0x1d6210cc6f30d26 0x924129864307be))) (q (q (w 0x86425f869f0ed2 0x2ac4e481fc8433 0xa640e988028983 0x22244fd856f0a7e) (w 0x237c02180470a1a 0x1b440bd87690982 0x1d6627e84c18e2a 0x8643ac84fd0d3d)) (q (w 0x1d660bd88de8433 0xf7c31a49c9809e 0x94c02789fd89ca 0x5ec3b488df0492) (w 0x27e626489f913ff 0x27e427e89c90dc9 0x14c424289189403 0xaec075818508ba))))) (q (q (q (q (w 0x209c02783590f6a 0x86610c8a010d22 0x1baa48cc9fb13c5 0x190a4f1c6f313d6) (w 0xf66124825307b2 0x27ec32d852d13a5 0x274e3af87090afe 0x1a5a4dbc9b70db1)) (q (w 0x8644e9869f12f2 0x5ec4ff89b68433 0x26de23084c909fa 0x13243bc44c18982) (w 0x14c429a85c70b62 0xd6440b80eb0492 0x1a7c2308691009e 0x1c1c05444c18982))) (q (q (w 0x195c31d89cf0586 0x1dca161c4fd0cf2 0x14cc2ba8773914e 0x1da240bc04f01d6) (w 0x13044db870907b2 0xf4440b869087b3 0x1a7c349869708c2 0x86610c84c107b2)) (q (w 0x152429d8029031d 0x18141ef81208053 0x185c3b4824904a6 0x9440e98028831f) (w 0x63c30640298496 0x1a9a0c7c2190c46 0x237c027879908c2 0x1a2c307823302f6)))) (q (q (q (w 0x27f20c7c18f0d6a 0x108210cc24904a6 0x14c01f424b92c6 0xfe0ca82cf01a2) (w 0x2c4210872101cd 0xc5407540d187e6 0x1d0a1ecc04f062b 0x63a260c4c90d1e)) (q (w 0x10fc302418f895e 0xf241ed85a2887f 0x18e03181288a77 0x15261e283d50be9) (w 0x184a0d2c1a504fd 0x23c213fc3c907b6 0x1542309c3c907b6 0xae2347c24d04ae))) (q (q (w 0x94414d47218632 0x205e3ad86dc8e87 0x1b720c7c4b7031d 0x15742e748f1931e) (w 0x258e25786228b9f 0x10fe1248253087d 0xa34246853b0f95 0xfcc3ef87cd0c0e)) (q (w 0x132430b860b07d6 0xf7c4ea453b89fa 0xe2435d8740936f 0xe1a35dc3df0f16) (w 0x243ff8013054e 0x22ca3a0c30d001e 0x250a4e9c04f0f4e 0x27b24a1c4bb06b2))))))) (q (q (q (q (q (q (w 0x26e40d149d58166 0x14cc2a185751373 0xa924f6c0e90a62 0xac41bb8375061a) (w 0xe0c16382cf056a 0x27f623082fd05fe 0x116c4398171054d 0x7c17784a506ee)) (q (w 0x11844fe83830712 0x27764ee85f485df 0x18ea4fec2370445 0x13fc35d49ff92e2) (w 0x13244e789b69403 0x13044f289b69407 0x1c224dbc4c907be 0x27fc50089e5895e))) (q (q (w 0x1bca4ffc18f013e 0x27fe4ff8a01895e 0x190a4f4c1d313d1 0x1d02502c09f095e) (w 0x8c15b895b10ba 0xa2c4fe83890196 0x16a428b89d28e83 0xd643a0865b12ae)) (q (w 0xdd425484c9095e 0x28141ef82df0f16 0x27b22d4c18f13fe 0x1ad405a8741809e) (w 0x16a60c785a9095e 0xa2c11184a90f15 0x53c3fc860090bb 0x25fc23a861102f6)))) (q (q (q (w 0xe1c25483ef0e0e 0x132442e80cb056a 0x1432065c68507be 0x3a413e88890086) (w 0x15dc29a82990536 0xa8402189ec87df 0x16c4295895706a2 0x196c05883ef0b36)) (q (w 0x28422182370196 0x1b9436887150136 0x63c50284af0b52 0x12040dc40cb93fe) (w 0xe2c06586868543 0x151c4dc40cb9402 0xe3421043ef8aee 0xfbc2c585b11052))) (q (q (w 0x120602783590e82 0x1084283c5070b61 0x27c24086348a1b 0x162e240866c8a57) (w 0xb0c295859b936e 0x263c4bd809f0256 0x19e44db42c389fa 0xd6448545a98c76)) (q (w 0x2c41f98829809e 0x166c313c6270c6a 0x27c16185a9013e 0xb0e27e898f12f6) (w 0x166e31d86791405 0x16a624684170f99 0x263c295858b1405 0x27c4bd84fd0b36))))) (q (q (q (q (w 0x162e313863a8a57 0x106618183050831 0x9942cdc8870d4a 0x14ac2c583df09ca) (w 0x132427e898f0586 0x63c04f838b12f6 0x2a44ee42c38196 0x19c44e785a90e0e)) (q (w 0x1b62295c4fd0992 0x162e25c89e30e82 0x904173c2e70b61 0x162c4f084e50766) (w 0x19c43778443041a 0x194c05884fd0992 0x63c04f86370a56 0xb0c42d82c30196))) (q (q (w 0x12ec47588048197 0x9061ed872c831f 0xb0e06584af0d3d 0x214c1f5848513ad) (w 0x13043e584750f2e 0x132433084d30eaa 0xf24120452b86b2 0x16a44e7852b0483)) (q (w 0x13f44c786910972 0x263c41486908a57 0x19241f980b109fa 0xb0c4bd86970a56) (w 0x204a161c0cb0d26 0xb0c4b1401b8036 0x162e1ac87668a57 0x14ec264843f0ecd)))) (q (q (q (w 0x25ec30d83590c1a 0x14ac27e898f0c2a 0x1cfa295c2c30c2e 0x189e011801f10fa) (w 0x3a352c0730109 0x82239fc3190676 0xdd425547418306 0x1d560b98175061a)) (q (w 0xa3a3cbc4650ebd 0x120a409c1a70356 0x20a6409826f84de 0x94c04f855701d5) (w 0x20fe41f82e88aaf 0x133413189cf0b35 0x267a131c4c109ca 0x10aa260c3c907b6))) (q (q (w 0x5ec2ab44cd86c2 0x11942d488128aaf 0x264c4ef84bf04de 0x12dc356426f93b2) (w 0x13c2ab86970e4a 0x166e1ef863b0cf2 0x68a2d4c9d9133d 0xc3415348538bda)) (q (w 0x217620289c090b7 0x108a43ec68f0535 0x9e414c490b877a 0x1343f3487d90fa) (w 0x256e0e281e68fcf 0x73a485c3551215 0x23a409441cf87be 0x153c1e0476b8ed6)))))) (q (q (q (q (q (w 0xf7c308897e8783 0x22f602388bc8a9f 0x1f02430c04710c1 0x1f6e40187db1112) (w 0x1072444c2570535 0x21f21dbc3ed076e 0x23ac25d48e98aaa 0x45e1b1811691d7)) (q (w 0xa9a4dbc90b11d1 0xf443b949b98012 0xbfc01a82f68ee7 0x2706124876c806b) (w 0x1c42238c15d08e1 0x10f24ebc4af0966 0x171c3ed49dd8ef6 0x15cc2aa87910fee))) (q (q (w 0xfc41f6856f0ae2 0x162e1ac858b0536 0x277423a84790e3e 0x39409784c906b2) (w 0x1a7c0bd86e50e2a 0x1d7c2578709095e 0x11943cc47db88ca 0x1f6c4eb820d0466)) (q (w 0x277423c858a8f33 0x187c21f817b06b2 0x209a21fc4c9025e 0xafc21f89d78902) (w 0x187424089f8887f 0x1f6c2578465087e 0x155c35d863a887f 0x1f6c21f861b009e)))) (q (q (q (w 0x275c27e8622887f 0x10fc3ed84af057e 0x278c27e871093c7 0x1c224f1c43f095e) (w 0x12bc21f89e309fa 0x132410c8818887f 0x10fc37284fd087e 0x13f445f4219895e)) (q (w 0x19241ac87ef07d6 0x21fc345804f121e 0x1a6430686970d22 0x1f6c3cc82190d3e) (w 0x25e210cc971095e 0x15d4474443f88ca 0xfc41f68533055a 0x2d442c80e911e6))) (q (q (w 0x11943ba83590d5e 0x264c31e861d009e 0x12bc38882190f0a 0x12cc381870d0d92) (w 0x12bc259871109fa 0x86425986de8433 0x86427f86c30433 0x12141f5824a8433)) (q (w 0x92e26484f50fe6 0x170413f832d0915 0x11d40ec855309ce 0x126c1248257049a) (w 0x171c14c829b093a 0x1c542d885ab0aee 0x1efc311427f8992 0x1a3c35a81d3112e))))) (q (q (q (q (w 0x151c14c829b136e 0x1c6c3bc85cd0aee 0xfb432d85550d06 0x242c4ab83eb07e2) (w 0x1b44221827f0842 0x13241ac86850e2a 0x274c311432d895e 0x16944ab865b029a)) (q (w 0x12742e285cb0a2e 0x73c135897f08ea 0x12bc384835907be 0xcb432141cf8992) (w 0x73e2578709039e 0x94c13f890b0b15 0xd6425787150da2 0xcb61c5868684ff))) (q (q (w 0x123c0c8873b050d 0x534060854f0e0e 0xb9c4ab42878992 0xcb410682870cb6) (w 0x14ac34f827f0c86 0x110c2338359039e 0x1a1438a87090432 0x80a0e7c4af0dca)) (q (w 0x80e2e385870a86 0x13c05a80e90a62 0x92c2b9878684ff 0xa1e02783590406) (w 0x14ec21089f50495 0x98a125c28706b2 0x12dc35342638992 0x73c125866d0e4a)))) (q (q (q (w 0x98a125c2190a56 0x19e430d87250b36 0xe2c295824b11e2 0x130210cc219039e) (w 0x73c35f83df04de 0xd644df858a8497 0x184c2c6856b04a6 0x4c004800f0e5a)) (q (w 0xf7c1e483db04de 0x39409789930766 0x4be0e7824b0d7e 0x862125c2531031) (w 0x4be0e784fd025e 0x1b0c09741cf92f6 0xa42097c12f09fe 0x171c46042198192))) (q (w 0x13da131c4bb0bae 0x9be20084c70436 0x1f3c064806d0c3d 0x1c140f4867f107a) (w 0xa1e37d822d1226 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,19864395781),(13,53331213066245),(20,262474118261465293877613486089),(24,101165808427143),(26,1044949476249731207),(28,8560329705973257265287),(31,8523301086194899755143),(37,328796859336409105),(49,8117414157133615865989),(50,76473782453557432929198225),(52,6936754982421794078853),(54,99512312578073),(56,9961593115210722435078),(60,7895918079571503816727),(62,131401304367238),(65,450660652856521586483122995334),(70,202315508785189),(74,1491011),(75,968373436022988947),(84,139104932700348),(87,118211594215559),(91,212945636025492529259076435972),(92,9297875169613139968124),(101,76473081297118850762317849),(104,3579060207449779937300),(109,963857191877664901),(110,963870386419859607),(112,1121500773102297223),(126,9187519004480523280566),(127,18445188565120529758305334745335291919),(129,959367336615452819),(131,1139531116677685405),(132,9224371956933029240979),(134,1040449724912705683),(136,21475287071),(139,8560329695528098078856),(141,140752388055195),(144,139104932823228),(146,8117414157133750182035),(150,1121523314164293729),(151,139102516740183),(153,10551960978765486694414),(156,8228238752157246136460),(159,1126021966526472382),(161,122060220833927),(163,8191196629828961018006),(175,828761849185116310),(180,19949194611138482535448580),(181,123709488251078),(182,118211795869846),(192,12081004709),(193,11544076420),(198,262474420603587145679784525828),(199,66526963793993),(203,12819161239),(204,569512266614744402236087009415),(205,126455515504774),(206,732892543591491460711646928914),(210,32038858770779428822024222),(214,1013429776953188487),(217,4161241141),(219,23891779637),(220,102266259734690),(221,118211795869897),(223,1139528917520589001),(224,15385070979221891088396),(228,959377233898021011),(230,15906152580),(231,1139547609218220119),(232,999917329071923353),(235,725163659088871452),(237,118211795796118),(242,75566350228091811432489110),(248,837769598330101906),(251,279256165802868756),(252,4026966024),(253,563003283292266521),(257,233652731060232),(263,1049460773398159561),(264,1396146123605008409),(266,9298019301845659697308),(268,8523364151435908800665),(270,75264413961639477590433975),(271,20856405592772658254225414),(282,1116996073828941976),(288,9335047913926496256052),(289,15906414764),(290,122060489285782),(291,6678505075586893078685),(293,434205),(303,139102919499986),(305,991339),(311,633900867165364122602165428375),(314,193520556802125),(319,436896997510144025),(320,828762948898119830),(321,1121527164670107874),(322,105014904504479),(323,1121496924676776022),(328,1040449725517078678),(329,59378997116988),(331,68725651259452),(334,127008023134415),(336,9335119967121145446562),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,124804368744580),(343,1459210814321369092),(348,112163609419908),(353,9335092931777203462169),(358,65894390187793823386845316),(364,963883583378350214),(365,1035941177416278150),(366,1035945575865442438),(369,486432745120645188),(370,99512312324121),(373,1477224663142137881),(375,9187519001181854236873),(384,15053020595190753755202),(387,19864592392),(389,391847254522273800),(390,119860593524899),(392,195719311499300),(394,66522131365896),(395,1008921229187940551),(398,1153060609606779089),(399,138550679928919),(401,1153045214430224541),(403,562990090159267848),(405,981897982156128310),(406,16644489303),(407,24696840271),(410,1139511872942538909),(419,136904701649097),(430,28253716548),(440,941364485729869968),(455,103372382021048819971047446),(457,122608969900183),(464,1878052727834763290),(470,1153058958997176526),(471,1153045213624918161),(472,544975691784421384),(475,1585320401255981085),(480,307041169708493860410606764060),(492,66525352632340),(498,21543886958),(503,238047824355336),(506,1585320400517718047),(513,9445746393866908729503),(515,8302025738900263403679),(518,991292),(519,1008928925768999008),(524,1008928926440464542),(536,1139534415548121247),(539,16980582584),(543,1139547610359275720),(551,576949881706115761722038304918),(552,1153045214430617760),(553,25502392412),(556,9187550532977523703905),(566,8120680508),(567,123323420671528301392281666),(568,8302034753246343700625),(569,15089828501747556081668),(574,8389361709),(575,208915598549069),(576,3579060203602965635093),(577,139104932561068),(579,33551491928950896100589612),(585,131407076245678),(614,9445746397716005118153),(620,208915598639163),(624,40136201150484),(625,138001058799772),(628,62870046267194771252543621),(643,194068701454358),(644,1121500773102297238),(645,1751958533056086060),(646,3579091732649990103062),(647,1842008532686258180),(648,945855437886111891),(649,100067236438150),(650,8389361693),(651,3449161),(652,21542830160),(653,3579060201952221798408),(654,3350797),(655,3318031),(656,122060220833942),(657,3547409),(659,139102651064477),(660,1153060607257723039),(661,1139537711398584407),(663,3449113),(665,3514649),(666,3547417),(667,3383583),(668,9335178518314481852525),(670,824256599485046934),(672,1121496924475875481),(673,3481897),(675,3547433),(676,1139534415615656142),(677,14352044320389790793794),(678,1783483730783207455),(680,1819512527466643500),(681,1842030525603495980),(682,14942340130748496445506),(683,29139004497928),(684,136904768413849),(686,3547445),(687,136904768397465),(688,138003609215111),(689,23891779652),(690,8120770627),(691,1040453574143418569),(692,4161060872),(693,80273342496875),(699,3547457),(700,3318085),(701,195727365652588),(702,3318111),(703,139103321907359),(704,31133308234815862963617800),(705,101717040857113),(706,138553901154425),(708,3514697),(711,14610298737421724516418),(712,116558031536260),(713,1134987379439861884),(714,963850593599782998),(715,3579091736498750930966),(718,819735405523927094),(719,10551960982613777358867),(720,1035908187637710950),(721,981897982155882520),(722,3514721),(724,77380587516763741204496480),(726,139103322226878),(727,1008886589873487968),(729,175930249560117),(730,3416421),(731,3449189),(732,3481957),(733,7859249834636969386117),(735,810728206269186100),(739,3481969),(740,122060220809287),(743,29058572308),(745,3449209),(746,69520245219352135872159897),(750,195720318058549),(751,9335065928324670046342),(752,136901480063140),(753,138548934582325),(757,101167217918089),(758,109961364504585),(762,119860996194508),(763,109960826658825),(767,436889300593049608),(772,14295826579),(776,1067474070583640221),(784,162730137034769),(787,4462669914206844764081978162167941),(788,139104194666718),(793,27985281060),(800,1711436585126060123),(806,828762948696744071),(807,711649014467035166),(812,8523395679379461947524),(815,9445746396615218036881),(817,19932217380),(818,8523328117690885988497),(820,959366236768223379),(821,169328347684884),(823,139103389237426),(825,14362787961),(827,828762948898070678),(830,136904298651829),(832,123710025072775),(835,16644751542),(846,100617461899414),(849,139104060448981),(850,62870046294216368882516103),(857,76169742915970285777748092),(861,140754468642973),(863,140754468700373),(865,140754468741333),(867,563009333223718948),(869,6789226075725002719382),(870,139104932520089),(871,14295908421),(873,1116972980930379896),(875,208915598770235),(881,8560329705973257527431),(888,9297992278594801811480),(894,76167972019532010070442038),(899,1139514621251829917),(903,851279847053607069),(907,105015642783906),(909,1139514621721690274),(911,626473226892776360600414953525),(912,114912388489348),(913,828761848849604741),(914,1139547607204798626),(915,34088551759894),(916,3023205),(917,118211594543302),(918,981897982156111924),(919,3383607),(920,3416445),(921,3407993),(922,194072191795292),(923,563009333559541852),(924,6789217068525882196125),(926,140753462083795),(927,1076480171736342663),(928,846776247694753924),(929,21475270701),(930,118211594150041),(931,1013428127551529110),(932,117112082866309),(933,138003005120645),(934,3121521),(935,563010433809350736),(936,1387141674135953433),(937,139104932954332),(938,1126017018657079459),(939,68726725247036),(940,29138736021512),(941,136904701452472),(942,1139534415548293293),(943,16980582632),(944,139104932913353),(945,8264699857353216622664),(946,828762948696793238),(947,53332622835772),(948,4026966036),(949,66498779292603296592953501),(950,140754468831420),(951,1013428127148458119),(952,1153060608264618190),(953,175938840830165),(954,1153058409375260853),(955,120960574922953),(956,111234163051921932892774480),(957,23958749264),(958,262470492037476332793191841836),(959,103366442524819),(960,7933005284632488460420),(961,14765711573),(963,2621631),(964,716158662683574408),(965,139102516822173),(966,69823804902881143901438114),(967,53332622688273),(968,3416373),(969,14765695123),(970,117111747322013),(971,139104932905160),(973,195721458909220),(974,202318528716817),(975,1013396238090027144),(976,950360688727212182),(977,14430150749),(978,139103322153148),(979,14765695045),(980,101167217918013),(981,9445872507299181199522),(982,14295908557),(983,3557007380),(984,3557007385),(985,14698602694),(986,40134724755476),(987,1017935026519163058),(988,7674552683927042113669),(989,1040449725718405270),(990,1121498015665127448),(991,162732620169241),(992,20670021685),(993,27984887861),(994,77380587359119061139497122),(995,32987026735112),(996,24763482120),(997,77380587633858430155210914),(998,139104932970718),(999,6789226077374270161046),(1000,25502392380),(1001,2629929),(1002,21475860533),(1003,124259512524978),(1004,101716906410039),(1006,100617461899396),(1007,139104932839614),(1008,137454927200319),(1009,24697086032),(1010,126457259556919),(1011,3579082725450735730705),(1012,563003285909872700),(1013,21475860509),(1014,1261055726500126728),(1015,3579091732649990471688),(1016,140754468847838),(1017,140754468716734),(1018,981901830849675464),(1019,3449129),(1020,486442088486084625),(1021,24763482148),(1022,136904768413877),(1023,981897982156275909),(1024,23891312693),(1025,19864657958),(1026,193520556802121),(1027,8389402653),(1028,1013428127752904902),(1029,123709756727494),(1030,138000387637410),(1031,176480005750844),(1032,7248068644),(1033,105015575683230),(1034,436889300727283720),(1035,9187519003378930417736),(1036,491573),(1037,1024053),(1038,7047484999105744412680),(1039,193520556818449),(1040,1787965337157812228),(1041,153933305790481),(1042,4612122907727846866969),(1043,436889300727177236),(1044,76473745429461599123652764),(1045,3579082725450735714312),(1046,1477234008990990404),(1047,1135026966690889852),(1048,3023201),(1049,23690313808),(1050,59380138213456),(1051,9298172442926567202940),(1052,1126024165952250003),(1053,2924841),(1054,101167217918125),(1055,2951807853050911178760),(1056,14430150852),(1057,109960827248721),(1058,1121499673590669476),(1059,137452846440607),(1060,163279154626568),(1061,136901815623861),(1062,2629913),(1063,1076486768202145926),(1064,34086538362900),(1065,1333175451066171428),(1066,1153058958661312671),(1067,14295908445),(1069,65894242622850078675615876),(1070,139103724904655),(1071,14363033655),(1072,153935184863237),(1073,60150848751903525773131908),(1074,59378527404049),(1075,999917328869679127),(1076,6789217068524942598277),(1077,7382859812),(1078,905324690909896837),(1079,140753462124766),(1080,8523251547150365376687),(1081,1044962122310688903),(1082,1477220814515478536),(1083,123709488152726),(1084,8523224525002509566087),(1085,1135011021691650204),(1086,1819630178432114717),(1088,123709488251030),(1089,963870386419851397),(1090,137451705065567),(1091,9445872498503289585822),(1092,21475205149),(1093,8117414159882596360325),(1094,999917328065290393),(1095,117112082342021),(1096,991294),(1097,1135007172124975158),(1098,154487894032464),(1099,100617461948569),(1100,12349513891),(1101,1351821),(1102,574464933503090080909326614660),(1103,98966516506685),(1104,900819991636017215),(1105,6752319063033396625460),(1106,118211593429015),(1107,2621629),(1108,1747438441694011396),(1109,27985420348),(1110,21542969404),(1111,1024060),(1112,1013429776953188515),(1113,1477234008990973960),(1114,30239120154632),(1115,15053020599039849799746),(1116,15906472101),(1117,136353871233117),(1118,153933574250501),(1120,3014763),(1121,193520556818509),(1122,207259619737620),(1123,19864657928),(1124,23891632164),(1125,112163609419941),(1126,118211594469535),(1127,963880277930328145),(1128,108312969494662),(1129,101167352160381),(1130,229256563884124),(1131,175930249535519),(1132,9298285049410932687038),(1133,19864428549),(1134,1076488417469587590),(1135,19792887185416),(1136,887310291930628229),(1137,968390480399360030),(1138,9298167939327208341660),(1139,1024029),(1140,792313664997628419433094897693),(1141,2891897),(1142,1153045213558153376),(1143,968389382095954055),(1145,2951807851951399550984),(1146,68725651308597),(1147,117112082858116),(1148,9298059812248247607377),(1149,1153048513099751631),(1150,202317052379183),(1151,126458199195703),(1152,193528073035870),(1153,139104932864184),(1154,68726725001276),(1155,19931889700),(1156,122609976639518),(1158,136901480063037),(1160,139104932954300),(1161,16711950520),(1162,20892398829576),(1163,13221855397),(1164,60480387719188),(1165,118211795820677),(1166,77380476876833894348415110),(1167,9482671416008819392678),(1168,1044947826981871749),(1169,486442092378947664),(1170,99517749035069),(1171,12148039741),(1172,436899746289336328),(1173,56629010030614),(1174,56628540071958),(1175,4543764891207636187702396808429704),(1176,68726725247005),(1177,68726725287965),(1178,8560226109437932347527),(1179,4482939947130961613721524744781852),(1180,8560329705973257519238),(1181,9482630857770965188758),(1182,1884387),(1183,56629010030600),(1184,999917328870596761),(1185,66526963810377),(1186,1548413),(1187,828750302635237509),(1188,131407277514926),(1189,202317388062737),(1190,63778253305456582278062212),(1191,59380138213393),(1192,828749752879423623),(1193,60479649841232),(1194,101167217918084),(1195,1585320400987488287),(1196,968391031162069127),(1197,12685025454),(1198,887312493034512518),(1199,140754199961781),(1200,120960574890117),(1201,136349643104280),(1202,1044962122311262409),(1203,139102516822221),(1204,720660063086321797),(1205,111234163051921928396480529),(1206,118211795476633),(1207,1153052361591742654),(1208,16980386005),(1209,139103322169557),(1210,3023169),(1211,116010826244260),(1213,139104932864213),(1214,1040455772629680294),(1215,9335178530960543547549),(1216,122060489285767),(1217,2924865),(1218,101717040627765),(1219,118211594543254),(1220,16712007905),(1221,1121499673456427161),(1222,139102651064525),(1223,140754200355017),(1224,123709354033309),(1225,140754199945369),(1226,9187550527476676395062),(1227,1013430877135978650),(1228,140751515803838),(1229,139104060407996),(1230,202317522280521),(1231,1008926177124515936),(1232,136904298635417),(1233,122060220588179),(1234,8154384229017440518280),(1235,954848886466486293),(1236,69520245219352135872135302),(1237,1013431426018943123),(1238,3022910),(1239,2535563670948496279326199804018734),(1240,162732620152857),(1241,33551602663459632861003820),(1242,1035941177416278183),(1244,65894242622850079749456006),(1245,24696946767),(1246,64684800195310100008870021),(1248,140754468831293),(1249,1117016417612955768),(1250,981896882443313287),(1251,70126184003803232857030790),(1252,40135731388436),(1253,15436529751),(1254,202317522280465),(1255,1153060608331341983),(1256,1139534412461129885),(1258,153937466564615),(1259,3579060203604106715161),(1260,140754468593854),(1261,233653603672137),(1262,7248412708),(1263,140754199961753),(1264,77380587548272994267971741),(1266,136354475016279),(1267,19792887185425),(1268,2150098845115095135554319323021316),(1269,1139547610426384585),(1271,4077219947583440557539644436185140),(1272,9445746396615687774361),(1273,32040297639329678275895302),(1275,15089914068493423534124),(1277,27984830484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x240078013126d 0xe0c3d6840b0732 0x1bbc290816d06e6 0xa743ff42e7813e) (w 0x1eb415a83cb08cf 0x18fc1b983850706 0x187c2b5809f0dde 0x122e06480cf01ae)) (q (w 0x10dc260c81b0e31 0xb9c30f822f098f 0x1bec143869b0916 0x11a448c448b8d62) (w 0xa1c34d446b88d6 0xa1e358848b08d6 0x1c3414382630e29 0x874275898e84c7))) (q (q (w 0x744377421d8ace 0x98a235c401050f 0x2a445c448b895a 0x14ee3e288451222) (w 0x1c14263806d0d35 0x122e24587151226 0x85c2de82e70b9d 0x24f40bd866f1192)) (q (w 0xdcc260822d0d36 0x85e116869b0dde 0x85c173c4ad0e29 0x98c35886fb0886) (w 0xe5210bc61f0916 0x8bc173448b86e6 0x10dc17344c18d62 0x1e0c37742e78982)))) (q (q (q (w 0xfac23487370766 0x11ac3828719050e 0x1ac4131821705ce 0x140434b42178df6) (w 0x8c431686a1100e 0xa1e064822884c7 0x135a173c3bf0fd1 0x255c2d384698e62)) (q (w 0xd6423b80c10ca6 0xc2e13d830a88d7 0xc72260c477092d 0xf1421583c50996) (w 0x12664ba8498878b 0x1624074886705d1 0xba62ed85d90a6a 0x131e0b981750955))) (q (q (w 0xf1201ec03d0451 0xb141ca44cb87f2 0x15ae1ff84cc8a9f 0x24f22c3c5b50875) (w 0xe54255858b8892 0x153e1ff854e8b1b 0xdba2cdc00301b1 0xa8a2d3c4fb0676)) (q (w 0x39a2e0c0d7019e 0x16b200bc0e9002e 0xe941f345ad8802 0x1a421d2c389070a) (w 0x9c22e7c5f100ba 0xe5208ec11d047a 0xa9c1ca46138952 0x179426b463f854a))))) (q (q (q (q (w 0x8bc489435d86ba 0x142441e871689af 0x8bc33886e90192 0x21c2fc450983d2) (w 0x27740ef834b06be 0x1b6423085d50336 0x8400e847708d6 0x1bd405d82210b22)) (q (w 0x19c427e87cf0e2e 0x157c28484d70dd6 0x5dc326883d12be 0x262c124822f040e) (w 0x206c37a402183d2 0x84349843708d7 0x14ac2354021845e 0x203226bc02103e6))) (q (q (w 0x64422684f5107a 0x1dd411681e90442 0x7a4116881d0a02 0x185c33884d70d26) (w 0x12cc376804f0042 0x1a4a226c0210c2e 0x14ac37a895f1036 0x1a4a26bc02112be)) (q (w 0x1bd440d88af121a 0x1bb426b850989fa 0x185c15f89d689af 0x135c284895f0d26) (w 0x1136010844d0dd6 0xa0607480a50501 0x135e208840b0e59 0xc32284c4af0d29)))) (q (q (q (w 0x206c34445d5878e 0x1a0e40d85be8cff 0x22642df84370cfd 0x1a3e008800d000e) (w 0x132426383730ce1 0x16fc358c81b0d12 0x1c006868f0462 0x8c4103468f8022)) (q (w 0x165a364c16f02e6 0x19fa386c2bf06b2 0x16fc25a859d0d9a 0x1c00686850d92) (w 0x73a33fc60b0022 0x1a242c886cd8ec2 0x16fc33f867b1036 0x1a1434786750d92))) (q (q (w 0x3400380110c16 0x131e1b984c68cf7 0x19822eac3d70ba9 0x19fe12482550412) (w 0x19d2342c16f02e6 0x1324263468f895e 0x1a24342846c898f 0x440038591098e)) (q (w 0x25b4323446d801a 0x9cc143859d04f6 0x5c40b9859108da 0x11b600680070022) (w 0x1a3a342c4010c51 0xc6c186446d88da 0x133c3aa46c9885e 0xe241d984da8e77)))))) (q (q (q (q (q (w 0x1a2221cc2ab0872 0x11b433d4755898e 0xfac2e4446d8c16 0x165426385908b93) (w 0x26723bac4af0cf7 0x1b43304785935a 0xe2c3aa846d1036 0x2cc00047558ce2)) (q (w 0x464240801b011e 0xa6c07580e9100a 0x80c2b985310b56 0x199c3aa8675009e) (w 0x73c33840b388da 0xba602782e88903 0x199e18483050e75 0x1c25784c70b29))) (q (q (w 0x1c369800d0022 0x131e338800d0022 0x44003840d0da5 0x5cc3308925001a) (w 0x10e41ae473b82de 0x1744398863303ea 0x11dc39d85910976 0x1c36984c70d12)) (q (w 0x13521aec00d0022 0x27ec3994439876a 0x1984257806c898f 0x1b4c1ae846d098e) (w 0xd760068011000e 0xd72263c8c50975 0x22bc34444d58ebe 0x5bc0b986890cfe)))) (q (q (q (w 0x19b423084d48cff 0x19ea059c35d0166 0x19fc05985a10966 0x2ce008800d000e) (w 0x19e21aec3d30711 0x100a26ac0b31312 0xa3c267813b0d92 0x257c39e84f3072e)) (q (w 0x6bc280840109f2 0x19e440d8661036a 0x1a1434441af8166 0x118446e82d1035e) (w 0x34059867909aa 0x4ec1ea8430835f 0x21dc10d8887061a 0x132c2d68401091a))) (q (q (w 0x117c0da89030a06 0x10ba186c17102ea 0x54431544038802 0xa6c13d825b0c8e) (w 0x249c26e44318532 0x167421884030766 0x11dc059867912be 0x1cc42bb881b0cc2)) (q (w 0x121426085cd0b86 0x140400680070022 0x6bc22f830d0d12 0x2cc33c817502e2) (w 0x1f443a684c082e3 0x2cc280867882eb 0x8b425b859c835f 0x19d440d84c30cc2))))) (q (q (q (q (w 0x1c00881af02e2 0x27ac24041af801a 0x2cc33c81af0d12 0x19820b8c1710cea) (w 0x24c400a41af9132 0x84200ac3b307a6 0x10242b6864f0e5e 0x4421a842b0862)) (q (w 0x22c4236800d000e 0x26243338465002a 0x8b42ce818b0a02 0x16840598679035e) (w 0x34003801102e2 0x19c40f9868908ee 0x1c00886890d06 0x2cc33c897b001a))) (q (q (w 0x1dd436940158ce2 0x340088007002a 0x5c60d481b504e2 0x5c40b781730411) (w 0x5c61e9878282df 0x5bc05986790ce2 0x4400a86d30d1e 0x1b4a059c00d000e)) (q (w 0x440038015095e 0x1ac42ca4015801a 0x3405985bf002a 0x2402003c011000e) (w 0x461ca82f907d6 0xa9c15183850b21 0x7a43374015800e 0x3a402080108167)))) (q (q (q (w 0x176405285350b4a 0x24e2008c3990bb6 0x5dc2f0416f88c2 0x11dc12d84da82e7) (w 0x87c07541a98e62 0x13fc1e241af81d2 0x2ec0628594836b 0x87e28083228423)) (q (w 0x4c151c0090029 0xfec186c367035a 0x14042178451086a 0xf1602986a48647) (w 0xe12201c73109b5 0x82c218c7ad1196 0x13561f885548903 0x108a26dc8490345))) (q (q (w 0x941c444dd8776 0x16461f9870c8aab 0x16561f8834d0b2d 0x16761b980250709) (w 0xd0e19f83430735 0x116022802b01d1 0x2201cc0391271 0x20222d0c3dd0796)) (q (w 0xddc1c2462b85a2 0xfe61fc82448c9f 0x10b2333c3cb0705 0x244c385466d87a6) (w 0x21da337c41b086e 0x13dc279821b0896 0x86c27c46758802 0x1584440816b11ba))))))) (q (q (q (q (q (q (w 0x14044c786750942 0x1d5a33ac9130802 0xecc1eb867b913e 0xbc4396842b08ee) (w 0x86c27c88dd067e 0x1324440816b0d42 0x14042508561099e 0x124a33fc9130802)) (q (w 0x124e144821b0686 0x19d433f84f709e6 0x262420085011226 0xc0c18483e68cff) (w 0xb34162800887cf 0x1a0e2b38690859b 0xe8c19c831b0e59 0x170c2da857a8d1f))) (q (q (w 0xd642528477093a 0x227c20185c28af7 0xdac1b2872c8807 0x1a4c4b0812e8d63) (w 0x26b43ce46c98d2a 0x1c3628088fa8da7 0x1a5407284b70f79 0x1cbe20085010986)) (q (w 0x192444f827b0525 0x10ac0aa815b0696 0xf4c33d4155885e 0x1a8423b81550766) (w 0x277c345872f0d86 0x2f42df41558d26 0x14040aa4293818e 0xf241e5826282ab)))) (q (q (q (w 0x228c25b868a84c7 0x1f9a397c2930d2a 0xcdc27485f106b6 0x20aa399c2bb0682) (w 0x123422e473b809a 0x1cea3aac0830e9b 0x38c3aa85f106b6 0x1cac34883b30d2e)) (q (w 0xad439686910e66 0xecc13182ab0046 0x1a5c1c183850f5a 0x1cbc001800502aa) (w 0x3bc07884bf0ab2 0xc6c17f4263898a 0x1cb416c82b712c2 0xdd401c8459067e))) (q (q (w 0x3c413184a506e6 0x55434b84c50ab2 0x17c201cc72f0006 0xd6e3dc8263929e) (w 0xb641a0833707ce 0x1a5c23083b30006 0x1566350847702aa 0x65c27d834506b5)) (q (w 0xd6e0aa869708be 0xd6c0cb868f0b4d 0xc0c1f3848d08be 0x98a1adc3b302aa) (w 0x10640a2813d09d2 0x1a5c22f819709f6 0x100c24a414582aa 0xca418d8145090a))))) (q (q (q (q (w 0x15641ad872d07ba 0xdd40e786a108ee 0xe1434a84a1094a 0x1a441ac872f1082) (w 0x55434b803908c2 0x11dc3a741458766 0x65c2bd845e84c7 0x1fd41d383a309f6)) (q (w 0x1a84131848506fe 0xd641d98145039e 0x55434b84610d22 0x21bc22f435b8072) (w 0x12f40718083082e 0xf9c0ac80fb045e 0x7c001800506b6 0x21942f8872f0046))) (q (q (w 0x1a84131848508ee 0x5141558695039e 0x118434883590766 0x7e01c81550d2e) (w 0xc5c1a087b907cd 0x21942f8801f05b2 0x1a540e786a108ee 0x1184348800302aa)) (q (w 0x51415b82ab0072 0x8fc27d401f8e5e 0x1fd41d384ab03e2 0x1124168844b0726) (w 0xe8c39587f48107 0x7c0648083072a 0x1cbc002814506fe 0x255a00fc03908c2)))) (q (q (q (w 0x13ec20b86491066 0x117c15d82e28107 0x11dc2468083032e 0xaac15b86a10e5a) (w 0x128425283750d2a 0xe0c3c183890d92 0x11843488359003e 0x55434b872f0072)) (q (w 0xe616e89a4803f 0x1272041c4b50f79 0x149c41440e3855e 0x13f4261822f12da) (w 0x8cc26141458d42 0x51435084fd032f 0x12ac2c58398828b 0x13240a282130436))) (q (q (w 0x1a8427e84c3097e 0x259c396414586e6 0x5143ef89d90816 0x51635084fd06e6) (w 0x8bc16184b30d31 0x12dc350868b0f7a 0x1a8421b81450d2a 0x104c06c41458d26)) (q (w 0x34c066863e839f 0x1140d740cd8cb2 0x183402782eb0f7e 0x151c29a83590d1a) (w 0x34e2e285170b9a 0x7c621d883b0341 0x18b444f880f0fd5 0x8fe1e186928427)))))) (q (q (q (q (q (w 0x12842b088dd02d5 0xd7c44a42638802 0x198c46d42c39046 0x25241ca417d82fa) (w 0xb7627b84a1097e 0xe5a171c3ab0955 0x260416d435b89ae 0x171c3f143938f66)) (q (w 0x108a201c5ab0757 0xecc1a5844991d6 0x1a3c31444958d2e 0x1a4a24ac4950676) (w 0x1422120c4950482 0x1256349868f0ace 0x13a618d823f0e59 0x171c0d1808d10e9))) (q (q (w 0x17642eb85470b12 0x17c402684bb0bb6 0x1a441a584e906ca 0x122c34a408d892a) (w 0xdbc18483e3095e 0xc6c24a808d062e 0x1a4a046c2410d1e 0x12b434c42418ace)) (q (w 0x1caa046c08d062f 0xecc14b43658e7a 0x13dc1398145113e 0xf1c214868f074e) (w 0x1a5a1f1c08d0d3e 0xa2c345423f847e 0x12c05880b50c92 0x26642f8869104e6)))) (q (q (q (w 0x8fc39686b106c2 0x55430684290636 0x12e046869f0d2e 0x8fe19d833706c9) (w 0x1a5411f83e30e59 0x1a3c34b84290096 0x6bc175404b8636 0x108a0d7c04f13aa)) (q (w 0x1744f742eb8806 0xd2c175814480bb 0x23434f804b0766 0x2361b683ae8097) (w 0x1a7c28484150481 0x1422175c4d3028a 0x134c0a2869f0482 0xa6413d868a8483))) (q (q (w 0x176c15985770b82 0xe4434b84bb0022 0x1924120840109ae 0xb2c330860d05d6) (w 0x134c0a2869f0a12 0x324258868a8023 0x51434f85090022 0x25cc34b401189a6)) (q (w 0x4418b42418d26 0x4626981450d3e 0x14241b981bf06b5 0x1a4c26981450d3e) (w 0x16c4a640118022 0xbae16b83988567 0x8960f780cf0449 0xe5c18bc3eb0839))))) (q (q (q (q (w 0xaec1f587ee8723 0x170a1f1c399072e 0x1e7423b84038b0e 0xd043dc85f10853) (w 0x134c06382db07ce 0xe0c025801f0556 0x1a440aa814506e6 0xa4c34f8841056a)) (q (w 0x12c26b83948097 0x1a2c25883730f5a 0x1eb41ad404b8192 0x18b2025c04b06e6) (w 0x133c1d642938f12 0xa6c13e89ae8683 0x1fc21adc8d70532 0x132427b87cb03c6))) (q (q (w 0xba61ac82e8892b 0xdc21a6c34d07e9 0x13b4215842f02ba 0x100c24b437189e2) (w 0xad42e087ba8807 0xf161b483c489af 0x13a630c809f0c71 0xff441745598d2a)) (q (w 0xcf409f43fd880e 0x9dc285413f85b2 0xf4c32f440784fa 0x12dc380450b82ba) (w 0x161e16786e28af7 0xec21bec37d0f6d 0x1f5c00743b1809e 0x31443c458b891a)))) (q (q (q (w 0x7a441e86ca8b4f 0x17b62f681a08c53 0x13c622f84f10451 0x25f231fc08702c9) (w 0x208216ac19505aa 0x262232fc8bd13aa 0x198622686e90cea 0x1522331c38b00d9)) (q (w 0x1024207454987a2 0x8460648210881f 0x1c320dac3fb0369 0x104411f468f880a) (w 0x14ee27e853a847f 0x16521b2c41106c9 0x226431442bd857a 0xff61fe842c8b2b))) (q (q (w 0x1c5a216c2590535 0x69c43d4629800e 0x100427f84948d63 0x97612e87508d93) (w 0x87a033c0670789 0x268434843c587a6 0x141e28388048d97 0x6c60d581b103cd)) (q (w 0x5120f3c3c30de9 0x122c2bd46e39326 0xc6c1e1882f066e 0xdcc2bd4337884a) (w 0x20ba1c0c3190702 0x1096217845107f6 0x3bc21385210af5 0x1adc19b8381084a)))))))) (q (q (q (q (q (q (q (w 0x244a19bc66f13be 0x7cc072820d0466 0x3bc19b84328703 0x100428085210986) (w 0x9c219bc6250dea 0x10cc104813b1026 0x10c411f84a309a2 0x237441784f309f2)) (q (w 0x83c0b883cf0786 0x1e0c24585210286 0x514200850106e6 0x83437a81439312) (w 0x204c178826e841f 0x78c08581b906e2 0x13dc09a811b0126 0xde4267899709e6))) (q (q (w 0x1a2441782451016 0x1404200842b047e 0x8ec3a081448127 0x204c14783810006) (w 0x4ec10d86b701b2 0x3bc27b862503c6 0x244c250837b0e7a 0x14041cd816b0c26)) (q (w 0x112c1d6410b8802 0x100427983031312 0x83a08dc10b0a02 0x5ae19b81358702) (w 0xb7401381a70301 0x268c10d859309f2 0x4d435b402792be 0xbcc2158329004e)))) (q (q (q (w 0xcdc280883705da 0x12844408913060a 0x100408d85611312 0x5ac35b40278216) (w 0x262401382db0cea 0xc0c085811b0ac2 0xf4c37a40278802 0x14841fc83e88217)) (q (w 0x98c16683948237 0x13dc27c84a1099e 0x14044c489130436 0xe040a141358802) (w 0x4d435b833707d2 0x1a24200810b0236 0x24c217410b83ce 0x24e20085010216))) (q (q (w 0x9c217831b0865 0x9e28084010126 0x9c38089df063d 0xdd441b40938a02) (w 0x1c02085c2ef0706 0x1ada08dc4b7004e 0x197209ac11b0cfa 0x1e0c38087ed078a)) (q (w 0x19142a283d30a66 0x4d4350809f118e 0x1b9c0498625009e 0x1d6435041358dea) (w 0x24c312804f12be 0x4d408d86b70dce 0x140442a41358a02 0x236280808c8287))))) (q (q (q (q (w 0x19e1fe80670b25 0x39e04980e70c49 0x39e07389fb0a59 0xf4c081806300cd) (w 0x19ac0ff86450492 0xdb408d86b702f6 0x14f2033c157026a 0x156c2a18803030a)) (q (w 0x294058865d00ce 0x18944f3860301ce 0x46c35b817b0126 0x11e420388a880cf) (w 0x5ec400843d08f6 0x1bd4033870081cf 0x178c07381f680cf 0x14040a1850b0cba))) (q (q (w 0x16e431088db0c06 0x128c0fe855b0a86 0x1c640bd86f500ce 0x46c35b80930c4a) (w 0x512033c13505be 0x46c35b80670cfa 0x67414d4027804e 0x20042de85770a8e)) (q (w 0x19141e983890556 0x1a8404d809f0dea 0x24c31286d50e32 0x8b43ad4067804e) (w 0x19141e9810a81cf 0x39c350809f0dea 0x46c35b80930c4a 0x1c4a013c027026a)))) (q (q (q (w 0x1adc33e802700ce 0x4fc3c640278236 0x24e02d86b280cf 0x54c4a380b901f1) (w 0x2054020804d0c06 0x2ec37e40e78462 0xef42bb88e881f3 0x8f435881b88207)) (q (w 0x7b4288877f107a 0x12a4434410b86ee 0x3e435b411b911e 0x21b4018859281f3) (w 0x1442c941358392 0x2f42c9405180ae 0x12a44aa4057818e 0x50e3ad813f91ee))) (q (q (w 0x8c40abc4b10e39 0xf0c1c1416b8de2 0x12bc380418186ea 0x1c741e78783033b) (w 0x9c0ab41a7804e 0x1adc0e8819c8373 0x1014013871d0372 0x1c2c0c081a7105e)) (q (w 0x1c4c0a18156834f 0x19741f982ab0b02 0x3e405c87010c9e 0x46c37380570b26) (w 0x3ec09a80a50082 0x5ac0d380f50062 0x12d435b411b81ca 0x1eec3ee81358e26)))))) (q (q (q (q (q (w 0x3dc0e4809282d7 0x1c0448d816a8127 0x39404986f1096e 0x16941d9839082d7) (w 0x1c042ec878306e6 0x8c438e84b70976 0x47c08541b9834e 0x1202085c7930efe)) (q (w 0x1c043c18373023e 0x42c0288165096e 0x46c0d3841b0d12 0x1460dc80f702d6) (w 0x14435b86f10ced 0x6c4043405181ca 0x9c41d2807f0636 0x47c1f381650d62))) (q (q (w 0x20f4468889b0aaa 0x2ec0628205040e 0x106c35b80f903d2 0x14407680ef034e) (w 0x24bc30940c58236 0x9c403f83a3038a 0x59435883e711ca 0x2574103811f03d6)) (q (w 0xad419080250046 0x21041b980c700ae 0x3bc0d3841b0f06 0x9608d805101da) (w 0x220c0a1892b0e25 0x9ec258871d004a 0x14407780a50cba 0x96062820d0236)))) (q (q (q (w 0x21f4040851f00e1 0x16c42bb85230532 0xaf42cb84210582 0x40c2e64051809a) (w 0x13ec242849b12a6 0xaf402883ed09c6 0x1b5438c86e711f2 0xe92028c6030c8a)) (q (w 0xad43ad83e70072 0x69c20d805112c2 0x2fc05281530256 0x2e4076813d01de) (w 0x1c0406086b70276 0x46c012814d0186 0x9406086b702ae 0x223c00e89768073))) (q (q (w 0x62c15f80e680a3 0x1c7402881430e26 0x3dc04986e70962 0xe60128039034e) (w 0x10841cf83bd09a9 0x12ec2ec85a50892 0xd4c1db877c80af 0x21f413c805706ae)) (q (w 0x17642bb85a50532 0x12ec12b824d0bb6 0xe4118871d081a 0x19140d386d50e32) (w 0x940a98603029a 0x225c35b40398236 0x1c0201cc0250072 0x1bd4012803912da))))) (q (q (q (q (w 0xe616482fc804b 0x81c12481770d8d 0x137202bc477040a 0xfc41f68301116e) (w 0x173c07d407188de 0x24e4c4869e8103 0x13c306804b0d25 0x1a4425d85d70406)) (q (w 0x1a7c35085090022 0x1a7c2848241028a 0xec2008c6a1028a 0x1a4415d83890556) (w 0x10041e985670916 0x1a0a025c04b0c1a 0x1a5c39a818f062e 0x1e8c498862d0096))) (q (q (w 0x2e62a588a88097 0x11dc349804b0a11 0x1162025c0110d32 0x1e5425484a50b16) (w 0x1e4c2df846110ae 0x18b41d9869312c2 0x22ca05fc011077e 0x192415582930082)) (q (w 0x169400f89570712 0x17142e580d30a2e 0x2fc3488359093a 0xecc0088477077e) (w 0x7e34987a30d2a 0x1fb431683c50c91 0x18342bb85350fd6 0x2c43e340bf82aa)))) (q (q (q (w 0xebc0ae8649113e 0x1e741a585f1086a 0x13c05f85cd093a 0x1404306898f0d22) (w 0x1a5400f869702aa 0x1a6423b83b30f46 0x1a4c025869f0022 0x2fc2f48452803f)) (q (w 0x1a4433a804f0d2a 0x2624489898f0466 0x1a7c0aa860d0a02 0x24d205fc6930022) (w 0xaac0f840c1859e 0xbf417b81850082 0x1cb424682c708ba 0x11843ca82ef0796))) (q (q (w 0x11dc1a583590d22 0x20d4349869f0022 0x7c05f86970cf6 0x1a64025801108ee) (w 0x1a4c1ae8696803f 0x2fe256801e8097 0x3161d983890d25 0x12d434587bd00b9)) (q (w 0x17c4072801f0426 0x12741ac86911296 0x55434b801108ee 0x19ea02ec0bf0d3e) (w 0x114a073c62d077e 0x56404040ed818a 0x1a5c23b80e70be2 0x4405f869f02aa))))))) (q (q (q (q (q (q (w 0x55434b80c5129e 0x10ec15580bf0d3e 0x11dc02e85c30b6a 0x1194262405d8022) (w 0x110c02e82df0103 0x20c00f80bf0d3e 0x7c07280bf0d3e 0x20e076801080bb)) (q (w 0x7642a88579055d 0xa6446d849d0982 0x179c2bb85470b8e 0x93c12c80830bd2) (w 0x183423b869b115e 0xa6a041c01100ba 0x10e445b40bf9306 0x154c02580c588ee))) (q (q (w 0x1fac316868d0d36 0x127436b842d0022 0x12242bb85c30bce 0x100c2de85b50b72) (w 0x7c23b80830876 0x964243404b8022 0x1b5c21c8355115e 0xac4349408388ee)) (q (w 0x13e426784050e5a 0x140414c827309ea 0x179c24e80830d2e 0x16e424285770b86) (w 0x10ec20185bd0b6a 0x11dc346804b0556 0x8dc348801f0022 0x454069404b80ba)))) (q (q (q (w 0x20e1ac80e7093a 0x174025801108ee 0x1744c4823681a7 0x110c02582df08ca) (w 0x12e0698697003e 0x12c25689130d3d 0x1e8c349404b803e 0x1cc425984530d2a)) (q (w 0x4400f84c10b86 0x114c1dd848681a7 0x10ea073c4770872 0x179c2db85c701c6) (w 0x15442bc84770bca 0x964069848901ce 0x12c34b88af049e 0x18340be868d0d36))) (q (q (w 0x4423b801f00ba 0x151c22287be8097 0x7c02e860d0096 0x176c25d809281a7) (w 0x1a5433f869e8127 0x17142e984b30976 0x62c34580d30982 0x1a5c04985470f7e)) (q (w 0x12c16f808308ca 0x7c221805d0c1a 0xe22008c01108ee 0x140421a401f856e) (w 0x12f448e404b86d6 0x20e1b988f680bb 0x1412049c25b05cd 0xc241a040d38992))))) (q (q (q (q (w 0x39e1f9850c81c7 0x7a076c2eb0029 0x8ac10340ef879e 0x4243c040f983d2) (w 0x912081c4cf0816 0xf3c3bb41098816 0x35c06780148217 0x15ac24583e881af)) (q (w 0xc0c18482c507fe 0x4f64d380108237 0x18da0a2c0250c49 0x12bc37c4155877e) (w 0x59625786f682af 0x185a0b5c4990535 0x140c265417d8042 0x69e013870a831f))) (q (q (w 0x520d8c44d0db1 0x18ba031c063024a 0x192a092c09f0f16 0x1fac3f6862f043e) (w 0x6e602785770a6a 0x6e42de87a70875 0x1e0c35541b988ee 0x24c431741b98372)) (q (w 0x11dc0dc83b307a6 0x171428b81ae8373 0x24c101849d0a62 0x13c23b806d06b2) (w 0x6e435641af83e6 0x6e604a8583035e 0x520e4c17b0c65 0x10f20f1c9610f26)))) (q (q (q (w 0xecc22985e50b6e 0x11020f3c47703c6 0xd2c155849d0e52 0x17cc02980c105f6) (w 0xcaa0f8c2cf0ff2 0x12a44b283830796 0x79a0fbc795094e 0x7dc104817703e2)) (q (w 0x4445782491126 0x118423b84d31036 0x1ab20f3c1b90d4e 0x1a9c23081e71312) (w 0x1d8435b41b98372 0x25ec35641e78372 0x79c097823300da 0x6e60dc86b701ca))) (q (q (w 0x79e40d86cd0d6d 0x3c417d82b50029 0x1eec165810d018e 0x1d7c35b40f188c2) (w 0xb441b241f19036 0xf243ff81f7891a 0x12f43c1898d1082 0x79c35580f103e2)) (q (w 0x183c3de881b0d6e 0xfb439b40f18372 0x3c607886a88373 0x79e1b9829d0b41) (w 0x7c621b87e30d6d 0xecc20f85ab0b8e 0x1a9c35683590706 0x1aa41b980f10eb6)))))) (q (q (q (q (q (w 0x20c470884083fb 0x6a42e141ff8eb6 0x79c0f889950c5e 0xe0c24583b30896) (w 0xdcc0fe808307d6 0x1d6c35386ad06b2 0x20e07886a9098a 0x219407d81530be5)) (q (w 0x23dc155888f137a 0x15520d4c6a7070a 0x81c1028869023e 0x24c008862f0286) (w 0x11dc0d484a91036 0x20c355812f0d6e 0x1aa43ad86a70d5a 0x206c412408381e2))) (q (q (w 0x4bc35b81a9812a 0x1a9a0f3c6a70d52 0x1ab4041860f0352 0x3aa0d4c0f10eb6) (w 0x80c0088531024a 0xdcc0d486b700da 0x183c02781e70d56 0x1aa43ad86a70106)) (q (w 0x3c448986ad01e2 0x42078c67d0107 0x3c607881259036 0x420d4c2590aa5) (w 0x198436c41e78cfa 0x3c4013808313d6 0x3c6078802712f6 0x4ba0f8c28910e1)))) (q (q (q (w 0x35c07641fd8eb6 0x20c06481fe81db 0x3b40f7844e83ff 0x12942c340ed81ae) (w 0xe342d58420841f 0x13c4eb820309b6 0x1c04373817b06b2 0x128429c42139036)) (q (w 0xa6c1c3849d0492 0x15cc15585cd07be 0x80c2ff83ef0ab2 0x1ba41ac804f11be) (w 0x84c29586db02f6 0x8b4117821f8022 0x14ac312423b8106 0x8ec11fc6191036))) (q (q (w 0x20c1168011045e 0x143c02184da8477 0xd2c177424188e6 0x91620e84210766) (w 0x108c23c877b0621 0xfb41f888b70602 0x27a44014245848a 0x151c14d829913aa)) (q (w 0x9142d885770a6a 0x32c38c86f50482 0x206c0bd809b0142 0x83c1c140a18022) (w 0x156437483df03c6 0x8bc40d80a10e02 0x286116801108c2 0x1b0440d80cb0da9))))) (q (q (q (q (w 0x34432e420f8022 0x306060803f0696 0xf2c1ee8117105d 0x180c02080c103c6) (w 0x1da44f388df0bc6 0x32c23086f502f6 0x206c116822f0022 0x2462060c22d0022)) (q (w 0x127c24284e708ea 0x654167858708ba 0x18e437483df03c6 0x1da4380824904a6) (w 0x83c05080c11036 0x20c1168011045e 0x8bc11f823b08c2 0x286041822d0022))) (q (q (w 0xa6440180290345 0x5ec2b7853f0536 0x181429386168053 0x1f0c40d862504a6) (w 0xe2c10b84430052 0x8bc11680110142 0x123427940c18106 0x13941e685f50822)) (q (w 0x13f426489e10152 0x32e0508083000e 0xa2068c4751221 0x1ebc31b402993f6) (w 0x8b400880cb027a 0x20aa065c0c10106 0xecc1558359009e 0x27c3c188410c6a)))) (q (q (q (w 0x263c1c582170052 0x110c065852709fa 0x284041822d0022 0x206c37340298182) (w 0x141c45289288197 0x8743d180cb009e 0x284060802906e6 0x286041822d0022)) (q (w 0x29428685c9107d 0x11aa060c04f07c6 0xa411680110142 0x4b449d40298106) (w 0xdcc26185210732 0xa4041817d0143 0x16742f08124822f 0x10dc312412d82fa))) (q (q (w 0x45c06480d7025a 0x1de206bc0290106 0x16ac0c885cd0e0e 0x12843d085470c6e) (w 0x231c2ab820308d6 0xd6402780110182 0x1c05086d900da 0x42050c75b0716)) (q (w 0x284041411780da 0x136a050c02901ae 0xdcc060412d809e 0x2940bd812c8183) (w 0x4f62ce85e0825b 0x4409684370195 0x1d6c05080d70cc6 0xb44f940a18052))))))))) (q (q (q (q (q (q (q (q (w 0x35e05880e6805b 0x7cc05080e5043d 0x32c097817c81cf 0x53431c412d8db6) (w 0x68e40d87008323 0x13407d81590c05 0x12a42a0420f8082 0xaac4ab83850cba)) (q (w 0x83c10185ff0b56 0x92c322420f86b2 0x5ec40d8625041e 0x28409684370346) (w 0x20c073817d0052 0x4b60ca801481cf 0x39e014875b01cd 0x24cc31a8631035d))) (q (q (w 0x24c302417d88ee 0xa02049c17d0c2a 0x35c101865d0a62 0x1d6c3738359009e) (w 0x1c39288d3028a 0x5dc1ac89dc81af 0x11dc3ad85e10db6 0x4439280d70e02)) (q (w 0x1c01480a101ce 0xb841c740298106 0x67c260849d090a 0x22ac29f85990b86) (w 0x17841108177030a 0x20f41248717101a 0x1c34e80a51096 0x2860f481f108ee)))) (q (q (q (w 0x22ac12d87390c75 0x5cc0f489b10a7e 0x7c400380a10c36 0x28637b881703d2) (w 0x28438581fd0dd5 0x4f407640a18dee 0x2843758373098a 0x35e40d81a68143)) (q (w 0x440ff86f7025e 0x20c375875b0142 0x492073c02901e2 0x3c401480830142) (w 0x149c3d8863a81db 0x3b4385852b0dee 0x4437580e70c36 0x3c401480830142))) (q (q (w 0x39e40c80108143 0x1baa076c4a50521 0x39c129863b0a4e 0x206c385852b0dee) (w 0x284117822d0022 0xa604180f10052 0x22041c1b10dd1 0x1b6a050c3d7078e)) (q (w 0x1972073c6e70a56 0x16841c140f18a36 0x5ce0f68208827b 0x6561e1862b0fe9) (w 0x1f1a0cfc47711a9 0x23da0d7c25b009e 0x168400f41b1827a 0x4dc093401f8012))))) (q (q (q (q (w 0x1ae1ee806b0252 0x52066c4150199 0xc642d14137818e 0x1e6a0fec451086a) (w 0x5dc0ae88531076 0x92412d82090c0a 0xdd415581fd115e 0x441c183890952)) (q (w 0x24c430241fd9036 0x7f40ffc3b307a6 0x18941a3850108ee 0x12140ba41fd92f6) (w 0x7f430b420f89f2 0x12344b741fd8c36 0x1fac4ba879c843b 0x27ac0978652843f))) (q (q (w 0x102432a881b034e 0x954107423b8802 0x4411d87df034e 0xa4280827b1326) (w 0x4bc375420f84e6 0x14a44c786f70477 0x264c008881b034e 0x9ec32b8273047f)) (q (w 0x9060fe820f0052 0x255206bc4fd01ad 0x17f2122c5af03da 0x195c0eb8153043e) (w 0x129c0f5806683af 0x17ac0c287230946 0x3ec0d082450186 0x17342a3803101ea)))) (q (q (q (w 0x13410f879d0c76 0x2544122404d8dba 0x75c02685fd128e 0x44118875b0dba) (w 0x90427e81a701ae 0x9cc107827b0cae 0x1360fe846d0052 0x17f44a381430dd5)) (q (w 0x443ad86dd0da6 0x19e21b81a71036 0x56431d825b08d1 0xa64369856f0bfa) (w 0x11dc3ad86dd00ce 0x6ca033c437034e 0x204c2d440d784a6 0x13940548483079a))) (q (q (w 0x35c31d81b30492 0x1324014820d0256 0x75e40d81a709fa 0xf343e6848d133d) (w 0x94c054863b081e 0x273c3e581b30492 0x13f40eb8657047e 0x4440d81a70992)) (q (w 0x7f423680670462 0x12a40af4067809a 0xf541e885f48367 0x25ec06b863683af) (w 0x1b8c0eb831d13e2 0x132442e84d30a06 0x4dc32c40d7836a 0x14044c98124826f)))))) (q (q (q (q (q (w 0x19c02680d7034e 0x18fc07d404d83fa 0xc011807f06de 0x6c444786b112b6) (w 0x50c4b68321053a 0x106c3c183730902 0x2f432c4023809a 0x1e8c30c4067826e)) (q (w 0xb44209848a80ff 0x8240bb881081af 0x123422e84a7030a 0x199a092c2c712ca) (w 0x2514092413786ea 0x185c3ca81370b46 0x6d640d801108ee 0x6d20fec2c70cc9))) (q (q (w 0x239c30241b588c2 0x9644fb41b5836a 0x254457829900e2 0x1cc42d286d7041a) (w 0x17342e185cb0aee 0x6d430a8359093a 0xa430f804d08ee 0x233c24e40718c32)) (q (w 0x15cc11885c70eb6 0x206c23b82990022 0x134014827b00e2 0x3ec12d8190836b) (w 0x50c2e180511156 0x1b6c1ac86e9093a 0x11dc00882310eb6 0x1340da86551036)))) (q (q (q (w 0x14601484b700e2 0x1c6028846d0199 0x3f416584a51199 0x3360288029041a) (w 0x127403f819f0b85 0x6cc3a240fb8c2e 0x50e02880c30462 0x13ec0aa8273052d)) (q (w 0x131407a844b029a 0x25b40088255009a 0x10541cd87450942 0x5aa0aac0510186) (w 0x9540a9884308ee 0x52c4b4807c82a7 0xa0c24284ed02a6 0xc061804d097a))) (q (q (w 0x1443a284a5082a 0x54c02e84be82a7 0x1284001801102aa 0x30c20a839b0e8a) (w 0x3340a1807100a2 0x8e011884080e3 0x44118875b0ca6 0x14426980711036)) (q (w 0xe2c23b80fa80e3 0x13402880fb86b2 0x1c430380cd0c2a 0x954456829480e3) (w 0x1c4014827b0022 0x1fe03f8616819b 0x1b641ac85190531 0x1e0c3ad84770287))))) (q (q (q (q (w 0xe2c1d9807f0462 0x134014827b00a2 0x26cc199892280ff 0xd64393824f03aa) (w 0x1bbc36c88af0f0a 0x54e23e847704f6 0x144118875b0045 0x1d6c0a9802389a6)) (q (w 0x13401484430462 0x54e03880cd00fe 0x154c23b80c50939 0x1cc42e384d908fa) (w 0x1c9c2b78573030e 0x2540a9861f0532 0x134014827b041a 0x1fe03880cd00fe))) (q (q (w 0xa410680ed01f9 0x3b607d8614818b 0x11dc07680230285 0x134038802904f6) (w 0x1fc05280c5019a 0x260402e402380a2 0x15ea028c7b30816 0x6c2038c0290046)) (q (w 0x92c3228373053a 0x1c401180250022 0x1d4a038c0230dea 0x7dc23a800907c2) (w 0x132427e843b00a2 0x1b8a03fc75f086e 0x1fc00a40cd89fa 0x16d403880c7017a)))) (q (q (q (w 0xbac02f407f8ade 0x8140ac801d0952 0x9ac19a80f501ee 0x64c3c6405f8462) (w 0x1c1c1368265017b 0xbac00784a50152 0x1f02076c10905ae 0x4c05480f58492)) (q (w 0x42420880ed002a 0x1e44038846d00ce 0x1e4407a40678ade 0x3b613d82990ade) (w 0x42405481f70011 0x4403380ed09fa 0x9ec14c807f00be 0x19e32980710052))) (q (q (w 0x108c210839f0781 0x1b641ac82ad069a 0x15d42e385a51182 0x25413d82990ae6) (w 0x8c014804d041a 0x19e0338653022a 0x9242e680d10939 0xd6446381f90a8e)) (q (w 0x4402086d9009a 0x30c0a6805f01e6 0x332026c07100ce 0x92c31b405f8046) (w 0x136026807100be 0x1e0c4c683c908cd 0x1c402683731082 0x17e25b8028809b))))))) (q (q (q (q (q (q (w 0x1fe02680678dd2 0x92c061c3df0c71 0x13f401186e30d7e 0x1c4026807f025e) (w 0x261a038c617009b 0xc004858d039e 0x1e0c47b83c909be 0x8cc3048201131a)) (q (w 0xa410684bf0986 0x1894097861906e6 0x13f4038804d0046 0x1fe02680230c4a) (w 0x2a40fb80510b45 0x10dc3af84c909fa 0x1c4097861900fe 0x136011804d0c4a))) (q (q (w 0x241c40140718ec2 0x11741c281850556 0x2594163848d094a 0x191409b8795105e) (w 0x94008817b0496 0x118401180710c4a 0x8c37a4025809a 0x134230875f004a)) (q (w 0x1dc14681488047 0x2844d582a4804b 0x11740c28726809b 0x105432b827b09d6) (w 0xe5406280a508c2 0xa410680fd094a 0x1b401140718596 0x262403840778716)))) (q (q (q (w 0x11844c7806700ee 0x2d403c40678022 0xd840d689b880e3 0x3c4380407786ce) (w 0x52c1248175034e 0x13b4275807d0412 0xa0c020801d090a 0x248418d816705fe)) (q (w 0xb1c00f800907b6 0xa9c0b780df0576 0x8c0728029041a 0x12942548461131e) (w 0xdfc1bb837306ea 0x21cc17d401d800e 0x2442d401f859e 0xdfc00f801c80f3))) (q (q (w 0xa9200ec461094a 0x17c036401f800e 0x145431d407d8046 0xf2c03e807f834e) (w 0xac400f80130792 0xecc16382cf070a 0x1fa050c01d0e92 0x3161d983c90796)) (q (w 0x12e41f384d30ec5 0x31400982df0886 0x1d5a066c64f0562 0x118423b81250492) (w 0xecc06683df034e 0x193c15880c50026 0x1f400840cd80fa 0x2d43f0872680fb))))) (q (q (q (q (w 0x117437b849f030a 0xce419d856708ae 0x8c014831b001e 0x1d3400740d188c2) (w 0xbdc17e82b10066 0x16bc062846101a2 0x1d2405080cd00fa 0xd1c0338011003a)) (q (w 0xdd439f8456803b 0x1f61c18389094a 0x5ba050c2ef08c2 0x25843c980a10552) (w 0x7a050c029041a 0x1e4c4b080a1059e 0x1bda00ec067003a 0x17422c401f896e))) (q (q (w 0xb6419e833f003e 0x1284252837312ee 0xa400a83830aaa 0x774289405d8f26) (w 0x2424684f508be 0x25dc49c82b7097a 0x128425283750712 0xa410683830aaa)) (q (w 0x263c9801500ba 0x1b9c1ac804f11e5 0x2400188f680bb 0x4140e2878c80cf) (w 0x48c044876b0066 0x17f4039814f0d4a 0xae418c8325064e 0x18ec32b83890556)))) (q (q (q (w 0x2d40d381af0616 0x1b7437b804f0476 0xc00680230052 0x1ce03383730012) (w 0x1c3c13382610179 0x4e427b4089801a 0x245c0d5811300d6 0xc9404481270412)) (q (w 0xc3c983890572 0xaac049805c80d7 0x39403680b50712 0x174097806c80bb) (w 0xdd4039806b00bb 0xa403384a10952 0xa2033c0090046 0x4fa02ec02300ba))) (q (q (w 0x240018067097a 0x19c25288f680cf 0x2452033c0090006 0x23dc252845b030a) (w 0x2d436e804f0006 0x2401180290dee 0x150c2f6406b80ce 0x21c2fb80e90a62)) (q (w 0x1c3c10481830386 0x21cc0c28193006e 0x129415c832508b6 0x23dc1c4807d0952) (w 0x1ac03680b500ba 0x3401180e50052 0x3603380090006 0xdcc24580af123d)))))) (q (q (q (q (q (w 0x19c25f8009001a 0x7e172801e801b 0xa4006800905ae 0x1a3c1c140098046) (w 0x3fc31c400d8012 0x4cc09883070982 0x14dc3fb85c702ba 0x15b42b885730096)) (q (w 0x15a414c85fb030e 0x1954027827b0da6 0xc3c36d86fb00e2 0xfac34084010812) (w 0x8c014820d012a 0x10ac39083888097 0x1e4c00a85010096 0x106c0d384b70012))) (q (q (w 0x244bd80090052 0xe2407787fe8097 0x34025838306ea 0x26008801d0012) (w 0x361c1855512ed 0xd2403a807b02c1 0x71c037404b8866 0xa5a02ec08b010a)) (q (w 0x9cc25182090492 0x1a3c10e84f30862 0x1014246841b034e 0x19e28083d10766) (w 0x19c035c00f0545 0x19e1e783c30c12 0x141a037c06d0ded 0x1b9a038c06d016a)))) (q (q (q (w 0x1fa039c6dd02fa 0x8c039802900e2 0x1ac1b9829c80e3 0x4bc1e483db00de) (w 0x19c1d9860900e2 0x4400e80090046 0xdfc14e801e80e3 0x182403580230052)) (q (w 0x1ce03383cb07ba 0x8c0398841003d 0x2403880670052 0x1baa004c01d0022) (w 0x24011838b00da 0x9fc36c401f8022 0xa400f806f0dd6 0x2400e80110046))) (q (q (w 0x63c0eb8494803f 0xb72033c4010a02 0x15ca036c4f9091e 0x10ac1a582990756) (w 0xf5c498863680e3 0x1ce1d985f508ee 0x1c403983a700a1 0x7dc4898067004e)) (q (w 0x1aa028c4010a02 0x19e1eb89ab078e 0x1004036827300a1 0x1aa028c501000e) (w 0x14437440138026 0x7c004801d00be 0x8c13f86ea803f 0x8c03780090052))))) (q (q (q (q (w 0x7400486d90022 0x1baa00ec01f1312 0x7401186631312 0x260088009003e) (w 0x4a00ec00f00f1 0x13f405484e50746 0xf84009401f8992 0x8340cb4051879a)) (q (w 0x7cc01180e50052 0x4a02fc4fd0012 0x1f62035c3c907b6 0xa400481f301ca) (w 0x1b623084c50046 0x1be01181fb0011 0x9742ad85b9036d 0x17c0d380230012))) (q (q (w 0x2404f89c880e3 0x17c036806f0dce 0x362037c0710046 0xc09e898701ae) (w 0x394014820d000a 0x23da014c3730046 0x1bd4014837300da 0x22014c05f0c8a)) (q (w 0x1bc01480719036 0x17c0d180088053 0x84c0d340298052 0x1b402f800900e2) (w 0x2601180290716 0x140419188ed00cd 0xa61e987928047 0xe600981ad0071)))) (q (q (q (w 0x271a02fc0090dd9 0xf7c4b04067856a 0x1be1b9854e80db 0x1c600483fb01c5) (w 0xe1203cc2050021 0x15c008407b8942 0xc24205839280af 0x1fe0f6801080fb)) (q (w 0xe0c254800d12a9 0x21e1338010810b 0x42044c17f0021 0x81c008408b8462) (w 0x25611680108127 0x42050c2090021 0x8ac00840a98416 0x2d60f48010815f))) (q (q (w 0x8da05ec1eb0021 0x9ac00840c583e6 0x3461348010819b 0x4206bc75d0021) (w 0x178400840d98e1e 0x38e2af801081bf 0x42076c8970021 0x85400840ef907a)) (q (w 0x3ce38d801081e3 0x4207dc7c50021 0x8d400840fd8f9e 0x41639c801081ff) (w 0x42070c0e10021 0x57c0084097812e 0x44e33480108213 0x4208ac2470021)))))))) (q (q (q (q (q (q (w 0x14ec00841238f52 0x49e4af8010824b 0x42099c1f30a55 0x165400840b38166) (w 0x4f64bb80108273 0x4207cc0f90021 0x514008413f8ffa 0x51634e80108287)) (q (w 0x39a0a4c1730021 0x3400840e783e6 0x5364d08010801b 0x1bca008c0850021) (w 0xf74009405f80be 0x34c27c40858796 0x11dc0ff40d389f6 0x168c3128405099a))) (q (q (w 0x1404038810b12f6 0x1f0a0a9c6230c2e 0x16d421e84751382 0x5ec28082990ade) (w 0x2fe05f843c82ab 0x9241ea875308ea 0x1fcc4ec801f0026 0x49c0bd815504e6)) (q (w 0x23fa0aac50100e2 0x12d402f415f8012 0x1aa4013897b02d7 0x5be013897b02aa) (w 0x5ce27f86c30de5 0x190a0b7c16f0e3a 0x5f60b7817591ce 0x118a0bfc48510d5)))) (q (q (q (w 0xbc01b803908be 0xb240bb817f0692 0x129403b800f0142 0xe0c0f181370952) (w 0x22bc12482550f26 0x270c003817d07a6 0x3e0b784770216 0xbe26880bd0955)) (q (w 0x12c03a84910331 0xbc0878113002a 0xad41bf82ed05ea 0x10cc26683d302c2) (w 0x52017c40506c2 0xcfc2dd82f900a6 0xbc1c2864f0e7a 0x2406e898502c2))) (q (q (w 0x10cc03784bf0986 0x101426683d306c2 0x140408580710026 0x18bc49f863c805f) (w 0x9cc17c80410a2a 0x1ec39e84f7067e 0xecc1b08009070a 0x4c20284cd07a6)) (q (w 0xde280810b00e2 0x68429f85b50ac5 0x145431e40398316 0x1be28a85ee8097) (w 0x12401c85150c5d 0xdc155806f0096 0x2449e802f011a 0x101426683d30766))))) (q (q (q (q (w 0x42c28080710026 0xde04f8768805f 0xbc01cc81b024d 0x5bc0a9800f0a02) (w 0xbe1b0830c801f 0x24b201cc5010071 0x194c37486a90162 0xc0c039404b80be)) (q (w 0x12c204842b07d2 0x1404038802f09a6 0x54c0b7800f0072 0x46c039842a8073) (w 0xbc26980390802 0x5bc007850100e2 0x62c02488b48073 0x17c35485f90ca6))) (q (q (w 0x5740a8881b03ce 0x3c0a980390046 0x11fc3be402382de 0x130424e81d90662) (w 0xea4087403988ee 0x1be12781a88097 0xf3c1e181bb0025 0x152436440718f06)) (q (w 0x1d6064814480e7 0x95412980c30e01 0xf7c274876880ef 0x12d4355408d80ee) (w 0x2437c89df013f 0x2f637f870109fa 0x2d404f40c39036 0x1be400883b300ae)))) (q (q (q (w 0x30c37486ff0012 0x8bc04f4011817a 0x1bfc00486f90022 0x27e47386388023) (w 0x7205ec15f0d55 0xf200ec37706ea 0x254092403b8076 0x21c04480a0807b)) (q (w 0x30e002859a8113 0x10fa06ec465097d 0x217c09786ff0012 0x15ba087c4b105be) (w 0x3fc0bb82990c66 0x3fe25c860b01b2 0x3fa089c25b1209 0x44c30282891036))) (q (q (w 0xe5a07fc27308ee 0x244c200821b0e7a 0x2448984930a02 0x46e242899c8227) (w 0x12e4008808d0d7d 0x10dc04a86e909fa 0x111c4ed85308023 0x13c41387b501d6)) (q (w 0x4600880bc811b 0x163a05ec0b50b4d 0x2bc07e41018202 0x97c16640fd8192) (w 0x1be2092c373037e 0x83425a86870012 0xa641f2876c824f 0x18a4242827301a2)))))) (q (q (q (q (q (w 0x197434284ff0b5a 0x5161c58116825f 0xe2c09781170cad 0x12bc01e865a825f) (w 0x191c32e812f0caa 0x54e2b286b8825f 0x4a0aec4af0d55 0x49a0afc40b0822)) (q (w 0x55c02f4127896e 0x2f605780bc82c3 0x1320b7c15912d1 0x2446c404d8baa) (w 0x48e12a812282fb 0x18a05cc29f0171 0x240694063829e 0x16002862681a7))) (q (q (w 0x1d9a0bfc3b50371 0x12e4011418786be 0x62e03881948047 0x63e05a80af00f1) (w 0x64627d84551119 0x34a044c4a30111 0x1a20c9c28d091e 0x4ec1428141010e)) (q (w 0xe001806680d3 0x16ba033c4770391 0xb32043c91b0c9e 0x76c49e81ef05c6) (w 0x170426b83970b5e 0x23bc33c82b50562 0x16844b0413b86e6 0x1ecc1e581028283)))) (q (q (q (w 0x1742081c1bb0282 0xa240cd406780ce 0x7bc0a0c2250446 0x16c02a8015021a) (w 0xe6a02ac0c901ee 0xb2c25484a509e2 0x1ab202dc0c90432 0x13bc26140f78962)) (q (w 0x8bc1cc89b5044e 0x65600480c91282 0x1f40b687ad133d 0x23d20cbc3730012) (w 0x210415587830766 0x17f408f80248333 0x10a40508115023a 0x167427d84a30112))) (q (q (w 0x19e447b80c300d2 0xaac26981970dba 0x1cac19f84111082 0x6641c183dd133e) (w 0x834004807d06e6 0x234406f40258e12 0x943564069819e 0x267c39582d300d2)) (q (w 0x6641c183dd1082 0x65c1b9800900fa 0x13f435d40258e12 0x1f6004846480d3) (w 0x193407886b11351 0x22605780b5031e 0x52043c13b010d 0x37a061c86312b2))))) (q (q (q (w 0x23bc04341158b3a 0x33c0a0408786e6 0x12cc38140cf83de 0x48c14d411d8012) (w 0x279209dc0af016a 0x10140094141823a 0x2ee05d8138832f 0x126a0ccc1410ded)) (q (w 0xfac13984fb090a 0x15844278394833f 0x68e27b84f90942 0x1aba0d4c35107e9) (w 0xc020d6c4ad0962 0xfac0f241b1869e 0x8a40f0819a8367 0x266a01dc03b09f6))) (q (w 0x34c242849708ea 0x6d42468050836b 0x194414581b581a6 0x1e1c06941b78c6a) (w 0x373 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,70126184003809830262341765),(2,544759511011577729990475849861),(3,163),(4,2040039),(6,990909028358987828),(7,1013427027636846712),(8,139104932773974),(9,14631420108),(10,9798992004),(11,153933305790469),(12,19864395781),(13,53331213066245),(14,117112150016204),(15,1139547609889358012),(16,136903426236569),(17,136904298799256),(18,4543792129817546187739591055704160),(19,138555177050236),(20,123709353599123),(22,32040297675368920990933023),(23,123709689569481),(24,101165808427143),(26,1044949476249731207),(27,32988905840665),(28,7708226811039391779043323954020396),(29,619039541068568668145882382486),(30,1139547607204642868),(31,8523301086194899755143),(34,1261048030455603207),(37,995397782834741403),(38,8302030241950000717958),(40,139103053660317),(42,968384433152778393),(43,828760196360405044),(45,8523364146486898376857),(46,515044717463179285298995593348),(47,14228062310),(49,8117414156583860052102),(50,76473782453557432929198225),(51,25301065781),(52,139104932765853),(53,139103053717710),(54,1139527817203261573),(55,1842040974185308206),(56,123709488275657),(57,1139534415212953762),(58,118209782161460),(59,8154424768003639320629),(60,103366442500148),(61,16846069956),(62,16712016072),(63,12013690932),(64,136904634335416),(65,1121513969188143287),(66,121510330744989),(67,8265109736053242519648),(68,9298194941679693406260),(69,136901614051380),(70,463924092832260116),(73,101167016476724),(74,136901614297140),(75,968358592548855860),(79,117658214178902),(80,103366039732276),(84,103366442385460),(87,101717107744820),(89,1139534964633034804),(90,12282388532),(91,212945636025492529259076435972),(92,32039854985043498058162180),(93,828762947018973236),(94,1040432129505288244),(95,7248248868),(96,7933059271747420364825),(97,532378598981834072934508019844),(98,136351858229301),(101,138551887462453),(102,139100905775156),(103,8486470648993630281862),(104,139100905906228),(105,1071983719941390526),(107,1139534415548227636),(108,851275997957562420),(109,963857191877664901),(110,140754200346824),(111,136901479923764),(112,1121500773101920308),(113,136904768167988),(115,69823362190011879207272501),(118,100615985504308),(119,101167016550452),(120,9298019301845458190388),(121,1139514621251829812),(122,20671078453),(123,123157517115488),(124,100616321048628),(125,77380587359119061139341364),(126,7932924204995788873780),(127,7047480478460130828312),(128,980480550526275350749570637851),(129,8080642295316146831517),(130,6789203555527171481652),(131,1139531116677685405),(132,828760198239928372),(133,123709353992393),(134,1040449724912705683),(135,1139534415144755255),(136,21475287071),(137,1121520016703348919),(138,9187446939737511731252),(139,53332085735449),(141,202326179323977),(142,136904230830167),(144,139104932823228),(145,101167016157245),(146,9335020892328396644514),(147,1753143),(150,1040432130444902532),(151,6752219967892031258649),(153,1139537709519003701),(154,138553901629564),(155,14698586269),(156,101167351906356),(157,1441252496341180468),(158,116010826104884),(159,136904768413748),(160,15033172055),(161,138546787024920),(162,118204009971737),(163,8191196629828961018006),(164,103365100068916),(166,136904298405940),(169,13422764099),(170,139104932864183),(171,126458199482470),(174,117659958976566),(175,14967038156),(176,126458200227942),(178,123159664599136),(180,19949194611138482535448580),(181,14228062263),(182,118211795869846),(183,707149264204210309),(184,123709488275613),(185,139104865755256),(186,136349911851128),(190,9298285040065083850942),(191,563009333559517271),(192,15101288661),(193,11544076420),(195,53332622671889),(197,8523409193480436228306),(198,262474420603587145679784525828),(199,103366375186484),(200,619039843300095629397213896857),(201,1040454674124497055),(202,75263565316831546101391513),(203,123710025187532),(204,15034138720),(205,126455515504774),(206,138552827412601),(207,1657462108201812031),(209,9445768915713806368958),(210,32038858770779428822024222),(211,138555176222816),(212,193520556695583),(214,15436529785),(215,562990087542087702),(216,123314344715804304030113858),(217,75566350083960130615033951),(218,911200341995535198049942339741),(219,500937685628779398866466256351557136400412),(220,1441282738146246878),(221,118211795869897),(223,1139528917520589001),(224,15385070979221891088396),(230,15906152580),(232,999917329071923353),(241,120960574890118),(243,136904298651700),(248,1040432681274720431),(254,1040445326866243729),(257,233652731060232),(264,824242854582845526),(267,7181353014),(289,15906414764),(293,434205),(314,193520556802125),(323,7932955736241568268441),(331,68725651259452),(334,127008023134415),(336,9335119967121145446562),(345,7785431311701242953865),(353,436900842579345425),(358,8043748802220925706402),(362,1040455772629557383),(372,113949449821436901872705561),(387,19864592392),(394,66522131365896),(398,1153060609606779089),(406,16644489303),(407,24696840271),(417,131406069620886),(429,792319407985621443576091656223),(430,123709353918621),(446,1017935026518900883),(464,1878052727834763290),(466,9298167936577825177756),(469,28522291280),(472,544975691784421401),(492,66525352632340),(503,238047824355336),(515,1751958533391613983),(518,991292),(524,1008928926440464542),(539,16980582584),(548,66526963794000),(565,16913170485),(568,8302034753246343700625),(569,15089828501747556081668),(581,122060220833990),(608,24697086062),(611,66522131382292),(621,19792887201800),(624,40136201150484),(628,7895909108658213396501),(650,8389361693),(652,21542830160),(653,3579060201952221798408),(654,3350797),(659,139102651064477),(663,3449113),(665,3514649),(666,3547417),(667,3383583),(670,824256599485046934),(675,3547433),(678,1783483730783207455),(686,3547445),(691,1040453574143418569),(699,3547457),(702,3318111),(703,139103321907359),(706,138553901154425),(708,3514697),(712,3800466176181677580310),(719,10551960982613777358867),(722,3514721),(726,139103322169534),(729,175930249560117),(730,3416421),(733,7859249834636969386117),(739,3481969),(745,3449209),(750,195720318058549),(751,9335065928324670046342),(776,1067474070583640221),(784,162730137034769),(788,12819292332),(789,1040455223410835663),(800,1711436585126060123),(815,119996218165282676349804562),(822,8302034749398522790045),(825,14362787961),(834,139104194666711),(835,16644751542),(849,139104060448981),(856,138551150108828),(869,9187491968584946090036),(871,14295908421),(899,1139514621251829917),(911,626473226892776360600414953525),(920,3416445),(929,21475270701),(931,1013428127551529110),(933,138003005120645),(937,139104932954332),(939,68726725247036),(943,16980582632),(946,828762948696793238),(951,1013428127148458119),(952,1153060608264618190),(953,175938840830165),(958,262470492037476332793191841836),(960,7933005284632488460420),(961,14765711573),(963,2621631),(965,139102516822173),(967,53332622688273),(970,117111747322013),(971,139104932905160),(975,1013396238090027144),(978,139103322153148),(981,9445872507299181199522),(982,14295908557),(984,3557007385),(990,1121498015665127448),(991,162732620169241),(996,24763482120),(1001,2629929),(1002,21475860533),(1009,24697086032),(1010,126457259556919),(1013,21475860509),(1019,3449129),(1021,24763482148),(1026,193520556802121),(1036,491573),(1037,1024053),(1039,193520556818449),(1040,1787965337157812228),(1041,153933305790481),(1046,1477234008990990404),(1048,3023201),(1052,1126024165952250003),(1056,14430150852),(1059,137452846440607),(1062,2629913),(1064,34086538362900),(1067,14295908445),(1072,153935184863237),(1078,905324690909896837),(1083,123709488152726),(1086,1819630178432114717),(1088,123709488251030),(1090,137451705065567),(1092,21475205149),(1093,8117414159882596360325),(1096,991294),(1097,1135007172124975158),(1102,574464933503090080909326614660),(1104,900819991636017215),(1107,2621629),(1109,27985420348),(1110,21542969404),(1115,15053020599039849799746),(1117,136353871233117),(1121,193520556818509),(1128,108312969494662),(1133,19864428549),(1137,968390480399360030),(1138,9298167939327208341660),(1139,1024029),(1143,968389382095954055),(1150,202317052379183),(1156,122609976639518),(1162,20892398829576),(1165,118211795820677),(1173,56629010030614),(1176,68726725247005),(1177,68726725287965),(1182,1884387),(1184,999917328870596761),(1185,66526963810377),(1187,828750302635237509),(1189,202317388062737),(1195,1585320400987488287),(1200,120960574890117),(1201,136349643104280),(1205,111234163051921928396480529),(1206,118211795476633),(1208,16980386005),(1209,139103322169557),(1210,3023169),(1213,139104932864213),(1215,9335178530960543547549),(1218,101717040627765),(1219,118211594543254),(1224,123709354033309),(1230,202317522280521),(1240,162732620152857),(1245,24696946767),(1250,981896882443313287),(1253,15436529751),(1254,202317522280465),(1256,1139534412461129885),(1258,153937466564615),(1260,140754468593854),(1262,7248412708),(1273,32040297639329678275895302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x12140dc83eb1285 0x6dc35341b9933a 0x51c15084e6836f 0x7f40a780510026) (w 0x12a44b587650be6 0x1c1c0db82cb073a 0x171c2ec85a5020e 0x64c26484bb0bae)) (q (w 0x1d0c2a6889080a3 0x2b402385771042 0x131c18a85db014e 0x64414340a78976) (w 0x3243c38222815b 0x282083c0b5015e 0x12b430e41479116 0x21dc250803a829f))) (q (q (w 0x1bb201dc4011102 0x5bc0964191895a 0x1b642fc810d00b6 0x6d41f58943103e) (w 0x17642d286eb04e6 0x92425d85d70b8e 0x64444880c9081a 0x1bd420682530c6e)) (q (w 0xfbc021882080b7 0xa64053854d0136 0x176c29a88610aee 0x26e20682510976) (w 0x24240dc80d500a1 0x18dc0c8809b0ca6 0x185c062840d04a6 0x1bbc33884b900b6)))) (q (q (q (w 0x1bd437586a90d7a 0x175c2e385db0aee 0x45c30b40518976 0x15dc028805b820e) (w 0x1aa41c584bb0bb6 0x15dc02d40518dd6 0x12ec20685db04aa 0x1bac35480510716)) (q (w 0x16e1dd827480a3 0x1ce342834300e5 0x16cc13980ad0075 0x128425480730dea) (w 0x19c403a80c91282 0x1e1c2d6403b8802 0x1cc3ea86f480e7 0x134238407580a2))) (q (q (w 0x1dbc3a385f910ee 0x1efc0d086d90092 0x1362008229030a 0x24423883b30741) (w 0x149441180a30bf2 0x238c31b86ef080e 0x11dc01c86d90c82 0x5c07484c7009e)) (q (w 0x93c139804d014a 0x2d414d829904b2 0x1bbc3f5863700ea 0x151c29a84010d7a) (w 0x175c2e385d10e62 0xec30b80730dea 0x14425d85db0aee 0x1ba200bc4b10d52))))) (q (q (q (q (w 0x122a00bc017095e 0x1c0df815f024a 0x250c0cf82988073 0x171c2ed85770992) (w 0xee1ac84bb0bae 0x1ada026c11b09f1 0x1ac1c140518962 0xb32039c373053a)) (q (w 0x1d600381030f2a 0x12ea048c37d11c9 0x6b4039805100ce 0x9cc4484051802e) (w 0xd6424d848509f6 0x171c31286150992 0x5c0e884bb0bae 0xba425686de80cf))) (q (q (w 0x14425d837300ce 0x94c0db40a3802e 0x1b9c206809b0492 0x85c1b9806705d2) (w 0x171c0a9838b041a 0x28c00b84bb0bae 0xe42c2406780a2 0xf62051c0170ace)) (q (w 0x12ec2ed804f07de 0x19c36e861b015b 0x5c02881d10146 0x12ec2ed85770faa) (w 0xaec155882c80a3 0x162400b848b1082 0x50a033c4bb0bb2 0x514028803b8076)))) (q (q (q (w 0x29449540a380a2 0x22841cb86df018b 0x1a9c1b9896d00e6 0x35608b861480e7) (w 0xe2c05186e700e6 0xea039c051002e 0x185201dc38b022e 0x1cc0e8803b028a)) (q (w 0x50a01dc051002e 0xec1ca8125022e 0x14400b83730716 0x12c4353403b800e) (w 0x24f4048406780ce 0x1e0403a838300fe 0xdcc2b3891b072a 0x14140264073800e))) (q (q (w 0x12ec2eb85c70972 0x1cc03381d101fe 0xec00b805109a6 0x354028838b022e) (w 0x134c039806703a2 0x14400b838b0076 0x2da026c0f70077 0x6f40c6804513e6)) (q (w 0xa6400c808f0472 0xa6c07487bf1362 0x834362870507b2 0x176c2a385350aee) (w 0x74430d804f0976 0xec1c5804d002e 0x6404386dc8033 0x6600b803b009a)))))) (q (q (q (q (q (w 0x1eb4009862b0359 0x5c1b983830786 0x62c0a7403b8032 0xdcc01d81d10706) (w 0xec201dc0170032 0xaec1b9803b0d9e 0x18d201dc0170916 0xec373817111ce)) (q (w 0x5c00c807112e6 0x4c1b987ac8033 0x6400b84110816 0xa644ba89cc8033) (w 0x11624680d28077 0x252a026c3ef0b61 0x5642da86010b86 0x14623a86110bba))) (q (q (w 0x11d4124817b017d 0x1e0c37a87530242 0x19e45d881b0766 0x2e004800b019d) (w 0x362039c81b0e39 0x1c0794075800e 0x24600380fa811f 0x177a051c0071139)) (q (w 0x1c08240b7800e 0x33e00387aa817f 0xf206ac00713a1 0x1c159403d800e) (w 0x3ce003878081b3 0x30a07bc00701f9 0x92c3214007800e 0x1bcc29380728187)))) (q (q (q (w 0x6243e440c38186 0x13404640fb91fa 0x13602786ed100a 0x132046c0090f2d) (w 0x1361ac80c10012 0x134046881b0c49 0x30a026c0c300ce 0x13602680cb011a)) (q (w 0x9412a80370c75 0x23430d80c3034e 0x13437580c3009a 0x130c0898984806f) (w 0x2420085010346 0x65201bc0c3006e 0x1361b980c902da 0x1c4a010c0210d51))) (q (q (w 0x23425a80091036 0x13440d86b680cf 0xdc033808d0042 0x2140f140378186) (w 0x19e0048134809b 0x30631280390c2d 0x261421b881b00cd 0x1ec4026864480cf)) (q (w 0xdcc01c88ef1036 0x86c1cd404d8376 0x326162841113b2 0x1dc400f82491031) (w 0x2427e84370192 0x19c026846b00ce 0x7c40d80c0803f 0x1bb200fc0c3006e))))) (q (q (q (q (w 0x2440d87130072 0xe4010404d896a 0x136026881b0d6e 0x7c026822f00a9) (w 0x18a00fc0c3006e 0x4cc0394037807e 0xfe00f86ff0e22 0xfc00f84b30dfd)) (q (w 0x13628c829a807f 0x15614d884d1045 0x1c7a031c4b70d69 0xaac40c824900a2) (w 0x92c32183df0712 0xfc40d871d0992 0x5cc384403f8de6 0x18f201fc03f00e6))) (q (q (w 0x18e401f80090966 0x1c02028c24b003e 0xd8c00940118022 0xfc034805080cf) (w 0x24259871280a3 0x14401f801f0022 0x24259816080a3 0x7c01f801100a2)) (q (w 0x7e4bd80268023 0x42010c0210c2d 0x12bc31c40119036 0x15dc3b98700807f) (w 0x14600c84bb0bb6 0x1862034c0ad0021 0x1a400880738032 0x1aaa034c011095e)))) (q (q (q (w 0x6438040ad8032 0x30e00c86548183 0x1b02064c0190ded 0x6400840cb8032) (w 0x19e1b4806681fb 0x17ea07fc4b10021 0x30c0248639006e 0xc54124825300ee)) (q (w 0x1bec360840d014e 0x17ea053c011002e 0x13a406180370c42 0x26c124807703ea) (w 0x1bec360840d014e 0x12ec2ed8547002e 0x4cc07f86ab0022 0x4407e815701ce))) (q (q (w 0x4407e819d00d2 0x1a625786fa806f 0xda03bc4af0db5 0x1b6a01bc011095a) (w 0x206c01b409b8032 0x44257801100e6 0x4407e8672806f 0x56407a8064814f)) (q (w 0x16942e3896b0bf6 0x176c2ec85d70aba 0x66401f83df0976 0x1c0437484c9006e) (w 0xfe125801101fa 0xcc114828901a9 0x12a410880150f3e 0xa43c58137000a))))))) (q (q (q (q (q (q (w 0xdc053815b06ba 0x3f4374870107a2 0x92c31c4005807e 0x12bc40d80fd000a) (w 0x3344bf40058022 0xcbc1fb4011800a 0x250c224857d073e 0x1324008863910fa)) (q (w 0x171c088849d08ea 0x12ec2ed85d70aee 0xa6257807706b2 0x3343c584a90141) (w 0x2c0034033800a 0x2e0388086800f 0x1a012c1710049 0x1e0028095016a))) (q (q (w 0x5407980c70731 0xc44a38014806f 0x16400a403182b2 0x14049403f80a6) (w 0x166002807880a7 0x2a2032c0050141 0x1403f4079800a 0x21e00280b480ff)) (q (w 0x35a049c00501a1 0x143de40a1800a 0x1d60028074814f 0x3b2054c00501c5) (w 0x1407740b5800a 0x31e00280f08187 0x242047c005011d 0x140004091800a)))) (q (q (q (w 0x33600281688003 0x2fa068c005022d 0x1407040bf800a 0x25e002809681ab) (w 0x37a06bc0050211 0x1401e40df800a 0x2ce00280b2807b 0x4e2070c00503cd)) (q (w 0x1436540e3800a 0x15e002805681cf 0x3e2076c0050279 0x1409f40ef800a) (w 0x3ce002814281e3 0x2ba07ac0050291 0x1404a40af800a 0x3e6002814c812b))) (q (q (w 0x32045c0050115 0x14097400d800a 0x2f600280bc81fb 0x63a07bc00501ed) (w 0x1409d40ff800a 0x2ee00280ba8207 0x452044c0050111 0x140a34105800a)) (q (w 0x185407386e4800b 0x41e00b86f281cf 0x504084c0c90e11 0x44e358819a821b) (w 0x6ac11e818301e9 0x12e3c180970096 0x36436811f0019 0x3b404bc0c30305))))) (q (q (q (q (w 0x3b64b083830952 0x60a07ac15d0d69 0x4a400280650396 0x14e04b8052800b) (w 0x25e18387d31111 0x354110811300b1 0x35604a80870012 0x72089c10f0db5)) (q (w 0x761c183890562 0x4560dd80850f05 0x1ec1c488470109 0x9240bb807880f7) (w 0x11dc2da88ab087a 0x25b4025803680f3 0xde1b981151236 0x3fc044800d00a5))) (q (q (w 0xbc0cb866c8097 0xbe0ad81810216 0x38c15a807b01b5 0x1ee04380bf00a6) (w 0x342003c105000d 0x3e430b4085896e 0x140406e4089820e 0x6433940bf8012)) (q (w 0x181442b851481b7 0x45401c803701e6 0x1f426240dd86e6 0x1f630a86e50116) (w 0x224c3ab408b81ba 0x170c4a585f30062 0x11dc02b807900fe 0x10dc07680f30766)))) (q (q (q (w 0x49c30786b5014e 0x36c03e808b0332 0x15e00487e48063 0x28a03cc0850061) (w 0x36405780d70006 0x3fc0f8808e8007 0x55c2578073015e 0x1fe00c808701e6)) (q (w 0x40c05781231159 0x12bc04380730117 0xc4256807f0147 0x118c41c800280ff) (w 0x132401c80b30c46 0xe49e8087007a 0x12e04380af0095 0x9cc1df825b052d))) (q (q (w 0x1c03d80d50c0a 0x12c30d8623012a 0x5f2001c00301e6 0x18a404783a50832) (w 0x7c4468800d0e96 0x2f401b80530186 0x2bc05a80bb01fe 0xc004862301de)) (q (w 0xc4043807f00fa 0x8400b816a8007 0xd2001c003020e 0x1324050831d0486) (w 0x13fc1e886a3016e 0x3cc0518672800f 0x36001801912e2 0x3ca018c4af0135)))))) (q (q (q (q (q (w 0xbc0ba403592e2 0x39c01a800f01f2 0xc0448003001a 0x12bc06880c88007) (w 0xe4385400d8006 0xbe06886dd0dee 0xd638580790d6d 0x25403d80c701a9)) (q (w 0x1c7401a8087006f 0xbc1c5800d01ca 0x12cc35740358006 0xe2c03c80f50012) (w 0x1c2201cc003005e 0xbc0068039023a 0x271400a40398006 0xbf417f82b50562))) (q (q (w 0x20e41ba803f00ce 0x132449e84630166 0x7340084015807a 0x402008c03300da) (w 0x197c09881a91186 0x26429b852f0b4a 0x21442b685710aea 0xce05883f30532)) (q (w 0x146a00ec06b0039 0x2c404b8915005a 0x34c1a2805c805b 0xb1c24683630b76) (w 0xb4020801d0606 0x110c0b1803304e6 0x2c41618601002a 0x1c24072812b07e6)))) (q (q (q (w 0x4432186d10e2a 0x1e3a016c03d0992 0x6ca019c03b110a 0x8e402a8187014a) (w 0x25c07d8033034a 0x18040b3804906be 0x8340728443002a 0x4432187150e12)) (q (w 0xf432d828b0992 0x7420b80448023 0x196c14580110e22 0x192008c03d005a) (w 0x14cc0bb8575114e 0xe200ac0e909b6 0xbc00680350022 0xf435340118006))) (q (q (w 0x4437286e700ae 0x244e54011801a 0xc06880790d6a 0x12d4381401d801a) (w 0x7438486ad0012 0x14dc2cf401d801a 0xa64428856d0002 0xb606880b107e6)) (q (w 0x15bc0bc80610381 0xd6c3be851d00de 0x24cc1a88355116e 0x20c44ab402f88ee) (w 0x9f413b802f0fc6 0x540218047005a 0x21c1f980b10586 0x11dc068817f1266))))) (q (q (q (q (w 0x16c05c843a805b 0x171c2d288db1376 0x15cc2ba85b50fee 0x3440bf856f0ae2) (w 0x1fec260402f88ee 0x6940bb81d903a6 0x92411c825900ca 0xb4017829b0532)) (q (w 0x4400687150da2 0xdc0018087041a 0xc07280d10716 0x74043801109a6) (w 0x1ec473863a805b 0xb4384800b012a 0x3400180e5003a 0x25402c400b8022))) (q (q (w 0x92400e802d810e 0x1b74372802f0536 0x34008800b0dc2 0x1e94060400b8006) (w 0x460388686801b 0x12bc089401d803e 0x1b9c35386e512e6 0x33a00ec01d017e)) (q (w 0x24c0478463091e 0x30400684ff000e 0x3c005801d095e 0x1e001800b01ca) (w 0x1da006c155004d 0x1c37386e512e6 0x1e005801d001a 0x8a006c0110015)))) (q (q (q (w 0x2c001800d01ca 0xb5425686f8801b 0x1e540f184a50026 0x1c41e98991026e) (w 0x4603886ff013e 0x39400884af001d 0x34003800b0006 0x1e005800d01c2)) (q (w 0x1c05f80310dc9 0x12d435440078016 0x5c02f8107007a 0xb4354400b800e) (w 0xbc14d8249010a 0xc375800b0dea 0x8c00381070dde 0x39400381070db2))) (q (q (w 0x1a401440038006 0x31438840078032 0x196c14e898704f6 0xdcc3c1896d00d6) (w 0x3cc00386230dfe 0x1c05686b4800f 0xc16f810d065a 0xc16f80f3011a)) (q (w 0x1c2404286b4800f 0x1d7c385400b81b6 0x2423289cb01a2 0xc16f80070016) (w 0x103412480fe800f 0x30c07b400b80e6 0x2c31186ff015e 0x1644388400b810e)))))))) (q (q (q (q (q (w 0x196c04780a503e2 0x2bc05a80ff01c6 0x43400584af12c6 0x21c00180f3007a) (w 0x344084400d800e 0x4643688000801f 0x201425780ab0036 0xa6c4ea80e901d6)) (q (w 0x80c2b985310b56 0x1c22000c003009e 0x3c1c5800102ca 0x2404a80808003) (w 0xb7c003800d0002 0x25b432d40078006 0x188c35a86ff0222 0x17142bb85d30976))) (q (q (w 0x4341ac87e30b9a 0x12ec1d585d6801b 0x18c007c00306b2 0xc0868007001a) (w 0x48c45585c2801b 0x3c31180af0fc6 0x4341ac800d010e 0x1872006c0070006)) (q (w 0x37a007c60f096a 0x11dc1ac89dd02ee 0x1194054861b001e 0xc16f800d0012) (w 0x6000800d800e 0x18ea007c9cb01a1 0x12dc47386f7004a 0x39416f800f0d5a)))) (q (q (q (w 0x119407884b90012 0x1c00680010012 0x185a000c00305be 0x119437580850152) (w 0xb7c00081070012 0xe2c06840078006 0x1c35480210106 0xb7c00081070dd6)) (q (w 0xecc49840018006 0x1bfc0b887830c86 0x302003c47701b6 0x2600c815d021e) (w 0x3638e89730dfd 0x5d2004c32d0012 0x22007c6ff02e2 0x4001832d000e))) (q (q (w 0x258c30c4007820e 0x25cc3d28091015e 0x1a004c0f309fe 0x22c311400b8016) (w 0x4004800b095e 0x260038087020e 0x332005c0510019 0x1fac3df88db0056)) (q (w 0x176c2bb8547002a 0x21c25d80cb07b2 0x1c004800b009e 0x3c0018001020e) (w 0x2e08380010016 0x15fc07e80b10029 0x13c04384af0e3a 0x3e257800a801b))))) (q (q (w 0x52c00281df00e9 0xa2c20481510a7a 0x5405280b10cb6 0x6c2002c08707a6) (w 0x1341dc831308e6 0x24c40d784e1013a 0x11dc002864304b6 0x3400787150da2)) (q (w 0x1c004804f0016 0x160008003020e 0x400182df017d 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h42 h44 h50 h52 h56 h59 h63 h64 h74 h96 h108 h114 h122 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1315,(R u127 Z2414 127),Z3915⟩,⟨(R (R Z378 u16 16) u24 24),Z1591,Z2799,Z4008⟩,⟨Z622,(R u37 (R Z1888 u5 5) 37),(R u127 Z3296 127),Z4131⟩,⟨(R (R Z931 u84 84) u114 114),(R (R Z2164 u108 108) u122 122),Z3652,(R (R Z931 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1389 u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3935⟩,⟨Z473,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z4048⟩,⟨(R Z718 u74 74),(R u101 Z1936 101),Z3395,(R Z718 u74 74)⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R (R Z2299 u41 41) u61 61),Z3755,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3956⟩,⟨Z544,Z1774,(R (R Z3100 u122 122) u123 123),Z4083⟩,⟨Z762,(R u101 Z1997 101),Z3510,Z762⟩,⟨(R Z1102 u24 24),(R Z2354 u42 42),Z3825,(R Z1102 u24 24)⟩⟩,⟨⟨(R Z269 u5 5),Z1532,Z2681,Z3984⟩,⟨Z563,Z1825,(R Z3205 u122 122),Z4108⟩,⟨(R Z824 u96 96),Z2042,Z3578,(R Z824 u96 96)⟩,⟨(R u85 Z1168 85),Z2375,Z3874,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1339 u74 74) u122 122),(R u127 Z2418 127),Z3920⟩,⟨Z403,(R u127 Z1597 127),(R u56 Z2813 56),Z4014⟩,⟨Z651,(R u101 Z1895 101),Z3322,Z4138⟩,⟨(R u20 Z943 20),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3658,(R u20 Z943 20)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1393 u123 123),Z2475,Z3941⟩,⟨Z515,(R u101 (R u65 Z1704 65) 101),(R u121 Z2944 121),(R Z4054 u42 42)⟩,⟨(R Z723 u74 74),(R u101 Z1940 101),Z3427,(R Z723 u74 74)⟩,⟨(R u85 Z1061 85),(R u101 Z2311 101),Z3760,(R u85 Z1061 85)⟩⟩,⟨⟨(R u20 Z158 20),Z1500,Z2623,Z3964⟩,⟨Z548,Z1798,(R u127 (R u121 Z3132 121) 127),Z4089⟩,⟨Z774,Z2009,Z3517,Z774⟩,⟨(R u85 Z1107 85),Z2361,Z3830,(R u85 Z1107 85)⟩⟩,⟨⟨Z290,Z1544,(R u37 (R u21 Z2710 21) 37),Z3992⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z1843 u44 44) u52 52),(R u127 Z3240 127),(R Z4114 u42 42)⟩,⟨Z830,Z2050,Z3610,Z830⟩,⟨(R u121 Z1265 121),Z2380,Z3879,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1362 u25 25) u28 28),(R u127 Z2425 127),Z3926⟩,⟨(R u1 Z411 1),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R u127 Z2852 127),Z4038⟩,⟨(R Z669 u69 69),(R u37 Z1906 37),Z3328,Z4151⟩,⟨Z980,Z2209,Z3666,Z980⟩⟩,⟨⟨(R u65 Z116 65),Z1436,Z2485,Z3947⟩,⟨Z519,Z1749,(R u59 (R u57 Z3003 57) 59),Z4059⟩,⟨(R Z747 u16 16),(R u37 Z1961 37),Z3436,(R Z747 u16 16)⟩,⟨(R u85 Z1066 85),Z2325,Z3764,(R u85 Z1066 85)⟩⟩,⟨⟨Z172,(R u32 Z1511 32),Z2632,Z3969⟩,⟨Z555,Z1808,(R u127 (R u121 Z3144 121) 127),Z4097⟩,⟨Z807,(R u56 Z2019 56),Z3524,Z807⟩,⟨(R u85 Z1112 85),Z2367,Z3859,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z326 u5 5),(R Z1550 u96 96),(R u101 (R u85 Z2745 85) 101),(R Z3996 u42 42)⟩,⟨Z599,Z1850,(R u127 Z3257 127),(R Z4119 u42 42)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2060 u120 120),Z3616,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1282,Z2387,Z3901,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1372,Z2430,Z3930⟩,⟨Z460,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4043⟩,⟨Z690,(R u101 Z1932 101),Z3339,Z4158⟩,⟨(R Z984 u84 84),(R (R Z2220 u108 108) u123 123),Z3718,(R Z984 u84 84)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1449 21),(R u50 Z2560 50),Z3951⟩,⟨Z539,(R Z1761 u114 114),Z3052,Z4079⟩,⟨Z754,(R u101 Z1986 101),Z3465,Z754⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2339,Z3780,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z180,(R u32 Z1515 32),(R Z2642 u123 123),Z3976⟩,⟨Z559,Z1813,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4103 u42 42)⟩,⟨Z814,(R u56 Z2028 56),Z3566,Z814⟩,⟨(R u21 Z1144 21),Z2371,Z3863,(R u21 Z1144 21)⟩⟩,⟨⟨Z335,(R u32 Z1558 32),(R u56 (R u50 Z2765 50) 56),Z4000⟩,⟨(R Z616 u108 108),(R Z1866 u108 108),(R u127 (R Z3262 u123 123) 127),Z4126⟩,⟨(R u50 (R u20 Z896 20) 50),(R u121 Z2102 121),Z3620,(R u50 (R u20 Z896 20) 50)⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2409,(R Z3907 u42 42),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1336 u122 122),Z2415,Z3916⟩,⟨Z400,(R u127 Z1592 127),(R (R Z2802 u114 114) u120 120),Z4011⟩,⟨Z645,(R u101 Z1889 101),Z3302,Z4134⟩,⟨(R (R Z932 u84 84) u114 114),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3653,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1390 u123 123),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3937⟩,⟨(R Z484 u42 42),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4051⟩,⟨(R Z719 u74 74),(R u101 Z1937 101),Z3399,(R Z719 u74 74)⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R u101 Z2304 101),Z3756,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u20 Z149 20),(R u85 Z1490 85),Z2594,Z3958⟩,⟨Z545,Z1788,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4084⟩,⟨Z763,(R u101 Z1998 101),Z3512,Z763⟩,⟨(R u85 Z1103 85),Z2356,Z3827,(R u85 Z1103 85)⟩⟩,⟨⟨Z284,Z1533,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3985⟩,⟨Z564,(R (R Z1839 u44 44) u52 52),(R Z3206 u122 122),Z4109⟩,⟨(R Z826 u96 96),Z2044,Z3598,(R Z826 u96 96)⟩,⟨(R u85 Z1170 85),Z2376,Z3875,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1340 u74 74) u122 122),(R u127 Z2420 127),Z3921⟩,⟨Z404,(R u127 Z1598 127),(R Z2832 u63 63),Z4034⟩,⟨(R Z665 u69 69),(R u101 Z1901 101),Z3323,Z4139⟩,⟨(R u20 Z945 20),Z2170,Z3660,(R u20 Z945 20)⟩⟩,⟨⟨(R u1 Z102 1),Z1423,(R Z2482 u108 108),Z3942⟩,⟨Z516,Z1712,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4055⟩,⟨Z724,(R u101 Z1941 101),Z3432,Z724⟩,⟨(R u85 Z1062 85),(R u101 Z2316 101),Z3761,(R u85 Z1062 85)⟩⟩,⟨⟨Z159,(R u32 Z1501 32),Z2626,Z3965⟩,⟨Z550,Z1799,(R u121 Z3137 121),Z4090⟩,⟨Z775,Z2011,Z3519,Z775⟩,⟨(R u85 Z1108 85),Z2362,Z3831,(R u85 Z1108 85)⟩⟩,⟨⟨Z293,Z1545,(R u37 (R u21 Z2716 21) 37),Z3993⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1844 u44 44) u52 52),(R u127 Z3245 127),(R Z4115 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2052,Z3613,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1268 121),Z2382,Z3881,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1368,Z2426,Z3927⟩,⟨(R u65 Z443 65),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z2855 u120 120),(R Z4039 u42 42)⟩,⟨(R Z670 u69 69),(R u37 Z1907 37),Z3331,Z4152⟩,⟨Z981,Z2214,Z3668,Z981⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1441 u84 84) u96 96),(R Z2486 u108 108),Z3948⟩,⟨Z521,Z1751,(R u59 (R u57 Z3013 57) 59),Z4060⟩,⟨(R Z749 u16 16),(R u37 Z1972 37),Z3437,(R Z749 u16 16)⟩,⟨(R u85 Z1068 85),Z2329,Z3775,(R u85 Z1068 85)⟩⟩,⟨⟨Z174,(R u32 Z1512 32),Z2636,(R Z3970 u42 42)⟩,⟨Z556,Z1809,Z3158,Z4098⟩,⟨Z808,Z2020,Z3525,Z808⟩,⟨(R u21 Z1140 21),Z2368,Z3860,(R u21 Z1140 21)⟩⟩,⟨⟨Z331,Z1553,(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨(R (R Z613 u74 74) u108 108),Z1854,(R u127 (R Z3258 u123 123) 127),(R Z4121 u42 42)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2093 121),Z3617,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1288,Z2389,Z3902,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1373,Z2435,Z3931⟩,⟨Z462,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z4044⟩,⟨Z701,(R u101 Z1933 101),Z3341,Z4159⟩,⟨(R Z985 u84 84),(R (R Z2221 u108 108) u123 123),Z3724,(R Z985 u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3952⟩,⟨Z541,Z1765,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4080⟩,⟨Z756,(R u101 Z1987 101),Z3500,Z756⟩,⟨Z1076,Z2343,Z3782,Z1076⟩⟩,⟨⟨Z182,(R u32 Z1516 32),(R Z2644 u123 123),Z3978⟩,⟨Z560,Z1814,(R (R Z3182 u61 61) u64 64),Z4104⟩,⟨Z816,Z2029,Z3568,Z816⟩,⟨(R u85 Z1156 85),Z2372,Z3864,(R u85 Z1156 85)⟩⟩,⟨⟨Z344,(R u32 Z1559 32),(R u56 (R u50 Z2766 50) 56),Z4004⟩,⟨(R (R Z617 u74 74) u108 108),(R Z1868 u108 108),(R u127 (R Z3263 u123 123) 127),Z4127⟩,⟨(R u50 (R u20 Z898 20) 50),(R u121 Z2106 121),Z3632,(R u50 (R u20 Z898 20) 50)⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),(R u127 Z2411 127),Z3908,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1337 u74 74) u122 122),(R u127 Z2416 127),Z3918⟩,⟨Z401,(R u127 Z1595 127),Z2806,Z4012⟩,⟨Z647,(R u101 Z1891 101),(R (R Z3316 u96 96) u120 120),Z4135⟩,⟨Z936,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3654,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R Z1391 u123 123),Z2463,Z3938⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),(R u121 Z2942 121),Z4052⟩,⟨(R Z720 u74 74),(R u101 Z1938 101),Z3412,(R Z720 u74 74)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2307 101),Z3758,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z150,(R u85 Z1493 85),(R u59 Z2612 59),Z3959⟩,⟨Z546,Z1796,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4085⟩,⟨Z768,(R u101 Z1999 101),Z3514,Z768⟩,⟨(R u85 Z1104 85),Z2358,Z3828,(R u85 Z1104 85)⟩⟩,⟨⟨Z287,Z1536,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3986⟩,⟨Z565,(R Z1841 u52 52),(R Z3207 u122 122),Z4111⟩,⟨(R Z827 u96 96),Z2046,Z3602,(R Z827 u96 96)⟩,⟨(R u85 Z1171 85),Z2377,Z3876,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1341,Z2421,Z3923⟩,⟨Z405,(R u127 Z1599 127),(R u127 Z2849 127),Z4036⟩,⟨(R Z666 u69 69),(R u101 (R Z1904 u69 69) 101),Z3325,Z4148⟩,⟨(R u20 Z946 20),Z2188,Z3661,(R u20 Z946 20)⟩⟩,⟨⟨(R u1 Z104 1),Z1424,(R Z2483 u108 108),Z3944⟩,⟨Z517,(R u50 Z1724 50),(R u59 (R u57 Z3001 57) 59),Z4056⟩,⟨Z741,Z1958,Z3433,Z741⟩,⟨(R u85 Z1064 85),(R u101 Z2317 101),Z3762,(R u85 Z1064 85)⟩⟩,⟨⟨(R u20 Z160 20),(R u32 Z1503 32),Z2627,Z3967⟩,⟨Z551,Z1800,(R u121 Z3138 121),Z4092⟩,⟨Z804,Z2016,Z3521,Z804⟩,⟨(R u85 Z1109 85),Z2365,Z3832,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1546,(R u101 (R u85 Z2736 85) 101),Z3994⟩,⟨Z596,Z1847,(R u127 Z3246 127),(R Z4117 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2055,Z3614,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1271 121),Z2383,Z3895,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1369,(R u127 Z2427 127),Z3928⟩,⟨(R u65 Z450 65),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4040⟩,⟨Z671,(R u37 Z1910 37),Z3333,Z4156⟩,⟨Z982,(R (R Z2217 u108 108) u123 123),Z3670,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1445 u84 84) u96 96),(R Z2487 u108 108),Z3949⟩,⟨Z522,Z1753,(R u59 (R u57 Z3014 57) 59),Z4062⟩,⟨Z751,(R u37 Z1974 37),Z3439,Z751⟩,⟨(R u85 Z1069 85),Z2332,Z3776,(R u85 Z1069 85)⟩⟩,⟨⟨Z176,(R u32 Z1513 32),Z2639,Z3971⟩,⟨Z557,Z1810,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4099⟩,⟨Z810,(R u56 Z2025 56),Z3528,Z810⟩,⟨(R u21 Z1142 21),Z2369,Z3861,(R u21 Z1142 21)⟩⟩,⟨⟨Z333,(R u32 Z1554 32),Z2753,Z3998⟩,⟨(R (R Z614 u74 74) u108 108),Z1860,(R u127 (R Z3259 u123 123) 127),(R Z4122 u42 42)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u121 Z2096 121),Z3618,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1305,Z2391,Z3904,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1375,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3933⟩,⟨Z470,Z1659,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z4045⟩,⟨Z707,(R u101 Z1934 101),Z3380,Z4165⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R Z2222 u123 123),Z3735,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1481 85),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3954⟩,⟨Z542,Z1770,Z3096,(R Z4081 u42 42)⟩,⟨Z757,(R u101 Z1995 101),Z3501,Z757⟩,⟨(R u21 Z1081 21),Z2344,Z3783,(R u21 Z1081 21)⟩⟩,⟨⟨Z185,Z1519,(R Z2645 u123 123),Z3979⟩,⟨Z561,Z1817,(R (R Z3184 u58 58) u64 64),Z4105⟩,⟨Z818,(R u56 Z2030 56),Z3570,Z818⟩,⟨(R u85 Z1166 85),Z2373,Z3866,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1561 32),(R u56 Z2768 56),Z4006⟩,⟨Z618,(R Z1869 u108 108),(R u127 Z3291 127),Z4128⟩,⟨(R u50 (R u20 Z899 20) 50),(R u121 Z2109 121),Z3639,(R u50 (R u20 Z899 20) 50)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2412,Z3909,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1338 u74 74) u122 122),Z2417,Z3919⟩,⟨Z402,Z1596,(R u56 Z2812 56),Z4013⟩,⟨Z648,(R u101 Z1892 101),Z3321,Z4136⟩,⟨(R u20 Z941 20),(R (R Z2168 u74 74) u122 122),Z3656,(R u20 Z941 20)⟩⟩,⟨⟨(R Z87 u74 74),(R Z1392 u123 123),Z2470,Z3940⟩,⟨Z513,(R u101 (R u65 Z1703 65) 101),(R u121 Z2943 121),Z4053⟩,⟨(R Z722 u74 74),(R u101 Z1939 101),Z3417,(R Z722 u74 74)⟩,⟨(R u85 Z1060 85),(R u101 Z2310 101),Z3759,(R u85 Z1060 85)⟩⟩,⟨⟨(R u20 Z155 20),Z1496,Z2613,Z3962⟩,⟨Z547,Z1797,(R (R Z3104 u108 108) u122 122),Z4086⟩,⟨Z773,(R u101 Z2000 101),Z3515,Z773⟩,⟨(R u85 Z1105 85),Z2359,Z3829,(R u85 Z1105 85)⟩⟩,⟨⟨Z288,Z1543,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3991⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R Z3209 u122 122),Z4112⟩,⟨(R Z829 u96 96),Z2048,Z3608,(R Z829 u96 96)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z2379,Z3877,(R (R (R Z1230 u84 84) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1358,(R u127 Z2424 127),Z3924⟩,⟨(R u1 Z408 1),(R Z1600 u96 96),(R u127 Z2850 127),Z4037⟩,⟨(R Z668 u69 69),Z1905,Z3327,Z4149⟩,⟨Z962,(R (R Z2192 u41 41) u44 44),Z3665,Z962⟩⟩,⟨⟨(R u65 Z115 65),Z1430,(R Z2484 u108 108),Z3945⟩,⟨Z518,(R Z1734 u42 42),(R u59 (R u57 Z3002 57) 59),Z4058⟩,⟨Z742,(R u37 Z1960 37),Z3434,Z742⟩,⟨(R u85 Z1065 85),(R u101 Z2320 101),Z3763,(R u85 Z1065 85)⟩⟩,⟨⟨(R u20 Z161 20),(R u32 Z1504 32),Z2630,Z3968⟩,⟨Z554,Z1801,(R u127 (R u121 Z3143 121) 127),Z4093⟩,⟨Z805,(R u56 Z2017 56),Z3522,Z805⟩,⟨(R u85 Z1111 85),Z2366,Z3854,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1547 u96 96),(R u101 (R u85 Z2742 85) 101),(R Z3995 u42 42)⟩,⟨Z597,Z1848,(R u127 Z3247 127),(R Z4118 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2058 u120 120),Z3615,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u121 Z1277 121),Z2386,Z3896,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1370,(R u127 Z2428 127),(R Z3929 u42 42)⟩,⟨(R Z455 u74 74),(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z4041⟩,⟨Z678,(R u37 Z1913 37),Z3335,Z4157⟩,⟨(R Z983 u84 84),(R (R Z2219 u108 108) u123 123),Z3716,(R Z983 u84 84)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1446 u84 84) u96 96),(R Z2537 u114 114),(R Z3950 u42 42)⟩,⟨Z538,Z1756,(R u59 (R u57 Z3015 57) 59),Z4063⟩,⟨Z753,(R u101 Z1985 101),Z3460,Z753⟩,⟨(R u85 Z1073 85),Z2333,Z3778,(R u85 Z1073 85)⟩⟩,⟨⟨Z178,(R u32 Z1514 32),(R Z2641 u123 123),Z3972⟩,⟨Z558,Z1811,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4100⟩,⟨Z812,Z2026,Z3564,Z812⟩,⟨(R u21 Z1143 21),Z2370,Z3862,(R u21 Z1143 21)⟩⟩,⟨⟨Z334,(R u32 Z1556 32),(R u56 (R u50 Z2764 50) 56),Z3999⟩,⟨(R (R Z615 u74 74) u108 108),(R Z1865 u108 108),(R u127 (R Z3260 u123 123) 127),Z4124⟩,⟨Z883,(R u121 Z2100 121),Z3619,Z883⟩,⟨(R (R Z1309 u25 25) u28 28),(R Z2408 u63 63),Z3906,(R (R Z1309 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,(R (R Z2459 u16 16) u64 64),Z3934⟩,⟨Z471,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z4047⟩,⟨Z713,(R u101 Z1935 101),Z3388,Z713⟩,⟨(R (R (R u20 Z1012 20) u24 24) u52 52),(R u37 Z2278 37),Z3746,(R (R (R u20 Z1012 20) u24 24) u52 52)⟩⟩,⟨⟨Z139,(R u85 Z1484 85),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3955⟩,⟨Z543,Z1773,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4082 u42 42)⟩,⟨Z761,(R u101 Z1996 101),Z3509,Z761⟩,⟨(R u21 Z1085 21),Z2345,Z3823,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z190 u84 84),Z1525,(R Z2646 u123 123),Z3983⟩,⟨Z562,Z1818,Z3194,Z4107⟩,⟨Z821,(R u56 Z2031 56),Z3572,Z821⟩,⟨(R u85 Z1167 85),Z2374,Z3868,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1579 u63 63),(R u50 Z2770 50),Z4007⟩,⟨Z621,(R Z1870 u108 108),(R u127 Z3293 127),Z4130⟩,⟨Z926,Z2148,Z3651,Z926⟩,⟨(R (R Z1314 u28 28) u58 58),Z2413,Z3913,(R (R Z1314 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
