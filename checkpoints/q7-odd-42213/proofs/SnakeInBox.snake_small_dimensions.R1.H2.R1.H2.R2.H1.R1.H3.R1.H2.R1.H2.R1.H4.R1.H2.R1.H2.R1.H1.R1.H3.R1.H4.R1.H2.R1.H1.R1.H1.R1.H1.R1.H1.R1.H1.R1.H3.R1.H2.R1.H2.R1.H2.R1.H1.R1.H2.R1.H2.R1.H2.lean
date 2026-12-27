import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2676384 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148170899) (lf 1612349146651181094) (lf 3359091)) (node (lf 927837190414786694) (lf 4094042145) (lf 1859795) (lf 15033172003)) (node (lf 794657) (lf 8707854109071898083468) (lf 3383707) (lf 15301697636)) (node (lf 101716168335497) (lf 1810525) (lf 3424585) (lf 101716168335497))) (node (node (lf 9592613182895642705925) (lf 846777897163456660) (lf 893035) (lf 3473789)) (node (lf 5838659603) (lf 6778560517) (lf 17249018041) (lf 123156577386536)) (node (lf 29140078370853) (lf 53331750395921) (lf 3309863) (lf 29140078370853)) (node (lf 1417261) (lf 1826911) (lf 3424597) (lf 1417261))) (node (node (lf 13355835527) (lf 9076653868811560468630) (lf 16980484269) (lf 117657408552976)) (node (lf 2214780937) (lf 1035945575395639430) (lf 1711436586065559612) (lf 138550545711156)) (node (lf 8412490009117514285188) (lf 14698602707) (lf 3326257) (lf 8412490009117514285188)) (node (lf 1433647) (lf 1008928926708973774) (lf 3293535) (lf 1433647))) (node (node (lf 92918464454791) (lf 8389107771) (lf 2105521) (lf 15302115428)) (node (lf 990895282853200020) (lf 1695939) (lf 3162371) (lf 16644595832)) (node (lf 100617059360903) (lf 8191327264458147414166) (lf 3244349) (lf 100617059360903)) (node (lf 3288670225) (lf 9445746397715736690848) (lf 3539301) (lf 3288670225)))) (node (node (node (lf 1106053) (lf 1482805) (lf 1892581) (lf 3408249)) (node (lf 7674566190327676371080) (lf 175925887369248) (lf 16712130775) (lf 15435874339)) (node (lf 123705863954577) (lf 7449747535) (lf 3375385) (lf 15435915366)) (node (lf 483373) (lf 6510321741) (lf 3162443) (lf 483373))) (node (node (lf 11074117765) (lf 1396146124410372118) (lf 1941739) (lf 3383707)) (node (lf 47832446984211) (lf 1630279) (lf 1024123) (lf 15771959336)) (node (lf 55528088969221) (lf 123709085573265) (lf 3424553) (lf 55528088969221)) (node (lf 7315267629) (lf 6510338135) (lf 3359063) (lf 7315267629))) (node (node (lf 7305658333200028598407) (lf 136901614280873) (lf 7449927759) (lf 9664552976)) (node (lf 153933775552520) (lf 5436383241) (lf 1153060609606779068) (lf 125356540198966)) (node (lf 30239321546759) (lf 186923151409220) (lf 3391797) (lf 30239321546759)) (node (lf 7449468967) (lf 53332689952801) (lf 3408225) (lf 7449468967))) (node (node (lf 9731940485) (lf 8389107757) (lf 1007699) (lf 16644292728)) (node (lf 87421577519247) (lf 1925339) (lf 3252619) (lf 126458199326806)) (node (lf 8486285992611741450374) (lf 9076798001593970114710) (lf 3408193) (lf 8486285992611741450374)) (node (lf 11879686289) (lf 8634112179769926238370) (lf 3457383) (lf 11879686289)))) (node (node (node (lf 1335431) (lf 169328347856932) (lf 1892521) (lf 3506553)) (node (lf 3422740499) (lf 1859779) (lf 16577650871) (lf 1925283)) (node (lf 319523) (lf 14966989007) (lf 3490073) (lf 16643981419)) (node (lf 1433773) (lf 12839492374438441861196) (lf 3293515) (lf 1433773))) (node (node (lf 2617319431) (lf 101717107859607) (lf 1941613) (lf 3539327)) (node (lf 118208171532435) (lf 5839052807) (lf 1007675) (lf 13087703092)) (node (lf 88255274378863047984037892) (lf 14027432081) (lf 3195179) (lf 88255274378863047984037892)) (node (lf 11879686309) (lf 12913153249393756520526) (lf 3490135) (lf 11879686309))) (node (node (lf 2751537159) (lf 8254890043) (lf 16040911055) (lf 1294371)) (node (lf 14698143899) (lf 180325276237832) (lf 25636585582) (lf 136351656640566)) (node (lf 56628540137479) (lf 1761367) (lf 3522869) (lf 56628540137479)) (node (lf 12819226791) (lf 1585320401457250336) (lf 3514795) (lf 12819226791))) (node (node (lf 13758505101) (lf 12685058221) (lf 679987) (lf 12080021539)) (node (lf 7010483411371519295630) (lf 6241787981) (lf 3326211) (lf 138552827412566)) (node (lf 26940786647049) (lf 16644833497) (lf 3522881) (lf 26940786647049)) (node (lf 3691421747) (lf 1603340847750594596) (lf 3244397) (lf 3691421747)))) (node (node (node (lf 873787397950718084) (lf 846777897163571364) (lf 16711983273) (lf 3375485)) (node (lf 12147925139) (lf 827461) (lf 3080313) (lf 98967321215016)) (node (lf 1368227) (lf 1712209) (lf 3309861) (lf 138555109113976)) (node (lf 1925295) (lf 139103322218701) (lf 3293521) (lf 1925295))) (node (node (lf 4765048839) (lf 9076653869361651925158) (lf 13429788191944845393964) (lf 92368640737296)) (node (lf 118209782210711) (lf 12027736550504854511622) (lf 2072701) (lf 126455917625396)) (node (lf 125906229469349) (lf 745555) (lf 3457327) (lf 125906229469349)) (node (lf 15906218149) (lf 123710025162911) (lf 3293533) (lf 15906218149))) (node (node (lf 2751602697) (lf 16845889723) (lf 2105581) (lf 12215107638)) (node (lf 12684894349) (lf 745551) (lf 141304224751841) (lf 15302418532)) (node (lf 100617059377319) (lf 1540278906820018198) (lf 3473719) (lf 100617059377319)) (node (lf 8781505959783715618958) (lf 9445746397716005191888) (lf 3391845) (lf 8781505959783715618958))) (node (node (lf 96217938927759) (lf 105015911309471) (lf 2023603) (lf 1597475)) (node (lf 8191210140627843072142) (lf 7315497029) (lf 3457285) (lf 15772418144)) (node (lf 1333091880732491784) (lf 6376087635) (lf 3260743) (lf 1333091880732491784)) (node (lf 3691405331) (lf 1062975421309026468) (lf 3285391) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 12550856883) (lf 1612345298024710182) (lf 3391859)) (node (lf 44533509529617) (lf 21475328048) (lf 1728691) (lf 15033720928)) (node (lf 6509830161) (lf 1695823) (lf 3326221) (lf 15772450916)) (node (lf 12416589993) (lf 6510321755) (lf 3457353) (lf 12416589993))) (node (node (lf 10000343173) (lf 1499191) (lf 909419) (lf 3506557)) (node (lf 3691175943) (lf 125907840311429) (lf 16711884985) (lf 125355600674856)) (node (lf 55528357437477) (lf 6510223377) (lf 3326247) (lf 55528357437477)) (node (lf 3288703013) (lf 53332690034775) (lf 3473749) (lf 3288703013))) (node (node (lf 11208417415) (lf 101717107974313) (lf 15906480301) (lf 123154966773776)) (node (lf 153933775552520) (lf 5436399685) (lf 14020088513050138345532) (lf 13087719478)) (node (lf 1368103) (lf 14430134419) (lf 3277107) (lf 1368103)) (node (lf 3288719399) (lf 1843297) (lf 3318163) (lf 3288719399))) (node (node (lf 92918464454789) (lf 68723570860085) (lf 1712305) (lf 15436333158)) (node (lf 990895282853200012) (lf 1794255) (lf 3187075) (lf 16913031292)) (node (lf 127005875364007) (lf 9076798002144061571222) (lf 3309885) (lf 127005875364007)) (node (lf 11215841098488869093392) (lf 9445746396616225063072) (lf 3359079) (lf 11215841098488869093392)))) (node (node (node (lf 1335429) (lf 33538661834789) (lf 16711999717) (lf 3424633)) (node (lf 7674638256168252850316) (lf 1614019) (lf 16712130743) (lf 15436374118)) (node (lf 15100813457) (lf 6375989319) (lf 3408153) (lf 15772467302)) (node (lf 483375) (lf 8389402717) (lf 3195211) (lf 483375))) (node (node (lf 11074183301) (lf 170427993604118) (lf 1958123) (lf 3408255)) (node (lf 47832446984199) (lf 5839118407) (lf 8389615707) (lf 136350717116456)) (node (lf 55528894341157) (lf 14027448465) (lf 3457321) (lf 55528894341157)) (node (lf 4094009381) (lf 6510338127) (lf 3408215) (lf 4094009381))) (node (node (lf 1122313) (lf 136351858475176) (lf 7449927727) (lf 15771762704)) (node (lf 18790744072) (lf 180325276237892) (lf 1139548160517701820) (lf 126456051843126)) (node (lf 56628540153895) (lf 22817767506) (lf 3424565) (lf 56628540153895)) (node (lf 11142328842871013425166) (lf 53332555735073) (lf 3440993) (lf 11142328842871013425166))) (node (node (lf 95117487743109) (lf 11658900734477227950124) (lf 1007667) (lf 16912728188)) (node (lf 105014032031887) (lf 1053962173398220994) (lf 3260675) (lf 14362173526)) (node (lf 1384489) (lf 136904298930391) (lf 3440961) (lf 1384489)) (node (lf 11879653521) (lf 1876069) (lf 3506535) (lf 11879653521)))) (node (node (node (lf 1597575) (lf 169328817643556) (lf 16711999657) (lf 3539321)) (node (lf 5570224147) (lf 1613893) (lf 2039929) (lf 16643981347)) (node (lf 417827) (lf 16040714439) (lf 3522841) (lf 16644923512)) (node (lf 1532077) (lf 139103322218715) (lf 3342667) (lf 1532077))) (node (node (lf 4764803079) (lf 135802102669463) (lf 68726792429645) (lf 10604380176)) (node (lf 118209782145171) (lf 6912794631) (lf 16980599003) (lf 117659824472116)) (node (lf 88255274414894044026257412) (lf 15101206673) (lf 3244331) (lf 88255274414894044026257412)) (node (lf 12685025453) (lf 123710025195735) (lf 3539287) (lf 12685025453))) (node (node (lf 1140924421) (lf 12819341499) (lf 16040911023) (lf 1335454)) (node (lf 10403094669) (lf 180325276221448) (lf 25636585566) (lf 138550679928886)) (node (lf 88858040197222780681601030) (lf 52232641372183) (lf 3359031) (lf 88858040197222780681601030)) (node (lf 11745419407) (lf 1585320401323032608) (lf 3539297) (lf 11745419407))) (node (node (lf 13758472325) (lf 139100905971885) (lf 1666398938913718322) (lf 12080930868)) (node (lf 8191075032088930599054) (lf 7315529805) (lf 3350935) (lf 125359358771296)) (node (lf 1333091880732508196) (lf 1794139) (lf 3547567) (lf 1333091880732508196)) (node (lf 3959857203) (lf 1603336999258325028) (lf 3309933) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 846777897163571348) (lf 2039977) (lf 3391869)) (node (lf 12147925125) (lf 565253) (lf 3080313) (lf 100066832859176)) (node (lf 1466531) (lf 6510223439) (lf 3326245) (lf 1466531)) (node (lf 1532067) (lf 15101305037) (lf 3342673) (lf 1532067))) (node (node (lf 10134560903) (lf 9076653869361651925142) (lf 16980484325) (lf 98965710602256)) (node (lf 118209782145159) (lf 118211393151111) (lf 68726792364093) (lf 12080472116)) (node (lf 99517413499013) (lf 679955) (lf 3178801) (lf 99517413499013)) (node (lf 15906349229) (lf 123710025097375) (lf 3342685) (lf 15906349229))) (node (node (lf 139273) (lf 9224227824150620029082) (lf 1941713) (lf 1597598)) (node (lf 12684796045) (lf 1486246157188972620) (lf 17249050849) (lf 15436636262)) (node (lf 100616656707719) (lf 1540282755446259734) (lf 3506487) (lf 100616656707719)) (node (lf 1450033) (lf 8302034753247350751392) (lf 3424613) (lf 1450033))) (node (node (lf 113810124972175) (lf 105015642808479) (lf 2056419) (lf 1597603)) (node (lf 1318945) (lf 7315628109) (lf 3514795) (lf 136354475212896)) (node (lf 11342766245) (lf 8255168603) (lf 3293511) (lf 11342766245)) (node (lf 92484965266054652776169490) (lf 1892455) (lf 3309935) (lf 92484965266054652776169490))))) (node (node (node (node (lf 155655) (lf 12282388627) (lf 1612349146650951718) (lf 3252619)) (node (lf 97316511015053) (lf 21475328032) (lf 1126035161941164210) (lf 15301640227)) (node (lf 10805829777) (lf 5436465223) (lf 3277079) (lf 136354743648356)) (node (lf 6789194545579406164104) (lf 68725987057755) (lf 3490121) (lf 6789194545579406164104))) (node (node (lf 11074084997) (lf 170427993702438) (lf 876643) (lf 3539325)) (node (lf 5838659591) (lf 112163408068740) (lf 1153058410315055288) (lf 126455112319016)) (node (lf 29139809902597) (lf 12396644407632502292496) (lf 3375401) (lf 29139809902597)) (node (lf 4094042157) (lf 6510338139) (lf 3490133) (lf 4094042157))) (node (node (lf 13355901063) (lf 136901614297269) (lf 139104127590573) (lf 125353990062096)) (node (lf 18790744086) (lf 4765294601) (lf 1153060609606910172) (lf 117659958689846)) (node (lf 30239724216359) (lf 981902380672499858) (lf 3309875) (lf 30239724216359)) (node (lf 7449485359) (lf 53332690051153) (lf 3342687) (lf 7449485359))) (node (node (lf 92368171745412) (lf 4094074925) (lf 1153052362329948336) (lf 1294443)) (node (lf 990895282853150860) (lf 1925327) (lf 3195139) (lf 123159664394326)) (node (lf 127005875298439) (lf 9076770979996205891734) (lf 3350935) (lf 127005875298439)) (node (lf 11879702673) (lf 6913040483) (lf 3408231) (lf 11879702673)))) (node (node (node (lf 1597573) (lf 1387141674136125476) (lf 15504023721) (lf 3449251)) (node (lf 7674638256168252850312) (lf 1630403) (lf 16577781975) (lf 1925155)) (node (lf 1335331) (lf 7449731143) (lf 3424537) (lf 136354877866086)) (node (lf 876603) (lf 68725987057741) (lf 3244363) (lf 876603))) (node (node (lf 1105927) (lf 105015777091735) (lf 1925347) (lf 3441023)) (node (lf 10256777044238822162438) (lf 6912860231) (lf 8389615675) (lf 138549740404776)) (node (lf 55528894275589) (lf 15101206733) (lf 3522857) (lf 55528894275589)) (node (lf 7315234853) (lf 6376087639) (lf 3424599) (lf 7315234853))) (node (node (lf 2751537159) (lf 136351858458792) (lf 7449731119) (lf 136349106503696)) (node (lf 10671579283) (lf 1477224662940811272) (lf 1153060608667254972) (lf 12214689846)) (node (lf 56627600613383) (lf 22817685572) (lf 3473717) (lf 56627600613383)) (node (lf 11879702695) (lf 1585320401457348688) (lf 3473761) (lf 11879702695))) (node (node (lf 112709673787525) (lf 12685107381) (lf 811091) (lf 11274616867)) (node (lf 122608365592731) (lf 1679437) (lf 3293443) (lf 15772336214)) (node (lf 26940786663461) (lf 15034163414) (lf 3473729) (lf 26940786663461)) (node (lf 797232803100295312) (lf 55531981545509) (lf 3539303) (lf 797232803100295312)))) (node (node (node (lf 1335443) (lf 101716973625493) (lf 2040037) (lf 3187075)) (node (lf 14161207443) (lf 630853) (lf 3080313) (lf 16644333688)) (node (lf 811043) (lf 13893165199) (lf 3178789) (lf 16912449643)) (node (lf 1925293) (lf 15101305051) (lf 3178833) (lf 1925293))) (node (node (lf 2617434119) (lf 135802505322663) (lf 68726792429613) (lf 9663963152)) (node (lf 100615985488007) (lf 56630687948871) (lf 16980598971) (lf 123157382692916)) (node (lf 99517413531813) (lf 1728595) (lf 3309867) (lf 99517413531813)) (node (lf 12684992677) (lf 123710025195679) (lf 3178845) (lf 12684992677))) (node (node (lf 2751537157) (lf 16845873339) (lf 16040714415) (lf 11275583528)) (node (lf 12684845197) (lf 647245) (lf 25636487262) (lf 14362894422)) (node (lf 88859811084653856798556166) (lf 1540282755446358086) (lf 3408183) (lf 88859811084653856798556166)) (node (lf 12819226767) (lf 123709890961617) (lf 3342691) (lf 12819226767))) (node (node (lf 13758734477) (lf 16980091061) (lf 2056439) (lf 12214255651)) (node (lf 8191210140627843104918) (lf 5436448781) (lf 3416479) (lf 126458870415456)) (node (lf 1333088032240467976) (lf 6376104027) (lf 3211591) (lf 1333088032240467976)) (node (lf 3557187603) (lf 1603340847750348836) (lf 3342701) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 828761849185206420) (lf 136354878750888) (lf 3416479)) (node (lf 1237015) (lf 6778560517) (lf 3080313) (lf 13087604776)) (node (lf 1859747) (lf 6510223437) (lf 3211559) (lf 1859747)) (node (lf 1925307) (lf 16980386013) (lf 3375445) (lf 1925307))) (node (node (lf 11208302727) (lf 9076626847213796245654) (lf 15906676909) (lf 100065222246416)) (node (lf 819742003734659206) (lf 127008023044231) (lf 1711436586065690716) (lf 15772057652)) (node (lf 125906229502117) (lf 6107619411) (lf 3211569) (lf 125906229502117)) (node (lf 15906218125) (lf 122610245099679) (lf 3211615) (lf 15906218125))) (node (node (lf 2751602697) (lf 1548349) (lf 1941681) (lf 14362591318)) (node (lf 846764701211852940) (lf 1695949) (lf 17249018081) (lf 1597547)) (node (lf 127005875314855) (lf 118211661586583) (lf 3522871) (lf 127005875314855)) (node (lf 3288719401) (lf 9445746397716005191840) (lf 3457381) (lf 3288719401))) (node (node (lf 113810124955783) (lf 105015844192430) (lf 2056403) (lf 14362001443)) (node (lf 270353) (lf 15906513101) (lf 3522821) (lf 138553498501216)) (node (lf 101716705222823) (lf 14967087323) (lf 3375433) (lf 101716705222823)) (node (lf 12282405043) (lf 61029808136231) (lf 3342703) (lf 12282405043))))) (node (node (node (node (lf 1161947396767268868) (lf 12550824083) (lf 9076870067985174806694) (lf 3375481)) (node (lf 6493974569610265067656) (lf 21475229728) (lf 16712130791) (lf 15302156388)) (node (lf 15100813471) (lf 6376005711) (lf 3293463) (lf 138553766936676)) (node (lf 385069) (lf 8389369947) (lf 3539273) (lf 385069))) (node (node (lf 13221568645) (lf 170427993702422) (lf 1007723) (lf 3359103)) (node (lf 5838921751) (lf 125357547602052) (lf 2056315) (lf 11275165736)) (node (lf 55528894308389) (lf 15101206735) (lf 3408169) (lf 55528894308389)) (node (lf 3288702989) (lf 53332690001999) (lf 3539285) (lf 3288702989))) (node (node (lf 13356032135) (lf 136901614297257) (lf 1957999) (lf 126453501706256)) (node (lf 18790662152) (lf 5436399625) (lf 1153060609606910140) (lf 123157516910646)) (node (lf 56628003282983) (lf 6241804357) (lf 3375413) (lf 56628003282983)) (node (lf 3154436111) (lf 53332690051105) (lf 3375457) (lf 3154436111))) (node (node (lf 1207006484530069517) (lf 8389107765) (lf 1007715) (lf 1925278)) (node (lf 105014166282391) (lf 1794243) (lf 3227907) (lf 125358687682646)) (node (lf 8486322024707362447522) (lf 9076798002144061472918) (lf 3375425) (lf 8486322024707362447522)) (node (lf 97318390276241) (lf 13060772241828668530722) (lf 3424615) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 169328817643570) (lf 2040039) (lf 3473785)) (node (lf 7674638256168252833928) (lf 1728707) (lf 16577781943) (lf 1335403)) (node (lf 303139) (lf 7449862223) (lf 3473689) (lf 138553901154406)) (node (lf 10994736881380318609442) (lf 8389369933) (lf 3260747) (lf 10994736881380318609442))) (node (node (lf 1543577607) (lf 135802505339063) (lf 2056427) (lf 3506559)) (node (lf 100615985488019) (lf 6912925767) (lf 1007707) (lf 100067638165556)) (node (lf 88253503491431971867082756) (lf 123709085556881) (lf 3162411) (lf 88253503491431971867082756)) (node (lf 7315365933) (lf 6376054863) (lf 3473751) (lf 7315365933))) (node (node (lf 73735) (lf 1531963) (lf 13503516619794991923246) (lf 138548129792016)) (node (lf 12550660251) (lf 180324605132808) (lf 210014909087838) (lf 15772074038)) (node (lf 56628540203047) (lf 22817767492) (lf 3506485) (lf 56628540203047)) (node (lf 12819243183) (lf 1585320401457348640) (lf 3490145) (lf 12819243183))) (node (node (lf 11611021453) (lf 16980091067) (lf 811059) (lf 11275624488)) (node (lf 105014031999119) (lf 5436448837) (lf 3318163) (lf 136353804124246)) (node (lf 22542605918217) (lf 16644776150) (lf 3506497) (lf 22542605918217)) (node (lf 1466419) (lf 1603340847750594628) (lf 3178861) (lf 1466419)))) (node (node (node (lf 1597587) (lf 103915996881045) (lf 1876137) (lf 3219847)) (node (lf 7748434236364146507923) (lf 6778626117) (lf 3080313) (lf 16912769148)) (node (lf 1351843) (lf 8781650092566125265038) (lf 3227941) (lf 16913358972)) (node (lf 1433763) (lf 16980353243) (lf 3211601) (lf 1433763))) (node (node (lf 4764917767) (lf 7010591510958326464662) (lf 13429720636300764741676) (lf 10939924496)) (node (lf 118208171532423) (lf 56630687883271) (lf 1135045110511911098) (lf 125356405981236)) (node (lf 99517145063557) (lf 712787) (lf 3326251) (lf 99517145063557)) (node (lf 11611185293) (lf 123710025162959) (lf 3277149) (lf 11611185293))) (node (node (lf 73733) (lf 12819325083) (lf 1076488969238724782) (lf 12080889908)) (node (lf 14832328845) (lf 745549) (lf 17249050873) (lf 15033983072)) (node (lf 88859811120685952352403462) (lf 1540282755446358038) (lf 3424567) (lf 88859811120685952352403462)) (node (lf 16040583343) (lf 123709890961569) (lf 3375461) (lf 16040583343))) (node (node (lf 87420906365063) (lf 16980091053) (lf 2023635) (lf 12215148598)) (node (lf 8191210140627843104910) (lf 6241755205) (lf 3449251) (lf 15033262176)) (node (lf 1333091880732508168) (lf 8255152219) (lf 3227975) (lf 1333091880732508168)) (node (lf 3959873587) (lf 15906676901) (lf 3211631) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 846776247694688404) (lf 1925227) (lf 3441021)) (node (lf 3691175955) (lf 6778626117) (lf 3080313) (lf 117659019165736)) (node (lf 1351717) (lf 5436448785) (lf 3227943) (lf 1351717)) (node (lf 1053944579064430754) (lf 16980353229) (lf 3391829) (lf 1053944579064430754))) (node (node (lf 11208351879) (lf 9076653869361651826838) (lf 16980484301) (lf 13087408144)) (node (lf 963857191810515078) (lf 1035941177349128326) (lf 1711436586065690684) (lf 136351522422836)) (node (lf 125906229436549) (lf 5839151123) (lf 3309873) (lf 125906229436549)) (node (lf 8707709976289488437388) (lf 122609976598687) (lf 3277151) (lf 8707709976289488437388))) (node (node (lf 335881) (lf 4094124085) (lf 2105553) (lf 15033679968)) (node (lf 990879889287708812) (lf 1679555) (lf 141304157634784) (lf 1925315)) (node (lf 127004935774343) (lf 9076798002144061571270) (lf 3178813) (lf 127004935774343)) (node (lf 3288703017) (lf 9445746397716005126304) (lf 3506533) (lf 3288703017))) (node (node (lf 113811198828687) (lf 105015844126878) (lf 2056371) (lf 14362632278)) (node (lf 6509830161) (lf 15906611405) (lf 3547567) (lf 126459138850916)) (node (lf 11879653543) (lf 9224371956933029675162) (lf 3408201) (lf 11879653543)) (node (lf 12550840499) (lf 1612349146651181126) (lf 3482023) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa38dc2af06a9 0x172a11bc23708f2 0xf3c11fc50d0c1a 0x4ec13882208e3b) (w 0x7f411d471f8136 0x26c09b82208e43 0x1c9625484d28e47 0x372393c33706ad)) (q (w 0xd22394c1b5036e 0x1cb625e872b88d2 0x1762397c46909a5 0x16a41ad47318c3a) (w 0x1cce06485090a02 0x16a239ac1f1041d 0x1ce62be87378c52 0x142439dc6290aa5))) (q (q (w 0x7c406282270e7b 0x1d0630e861a8e7f 0xf3c25e87438b92 0x1a3a2c433071a) (w 0x3123a3c04d00aa 0x1cdc2844749814e 0x134c23582268e97 0x13dc27d862d0ab6)) (q (w 0xbaa3a6c5ad0b62 0xd5a3a7c3bb076a 0x7c4113475188e2 0x1d5619b834a8ea7) (w 0x18643abc6290c4d 0xd8423b83668eb3 0xd9e1f283fe86c3 0x126431386290c0d)))) (q (q (q (w 0x13dc305849a8eb7 0x16723afc5cb0ebb 0x15a23b0c5a90c52 0x185c2c547638c3a) (w 0x1d9e31485c68ecb 0x1dae1e887698c4e 0x11ca3b6c7610699 0x134a300c5010c02)) (q (w 0x1dbe2b385010c4e 0x1dc62f485ff0b5d 0xfca3b9c73b0a8d 0x18742cf477588da) (w 0x16a23bcc5c90eef 0x173a3b3c3550ece 0x1d8c2a445cf8ba2 0x1df625484ce8ef7))) (q (q (w 0x8423bfc60d0b41 0x1e062d284fb0a9e 0x18ba3c1c3b906c5 0x17241e9478589f6) (w 0x126a3c3c59f09ea 0x1e2e27a87898c12 0xcdc1a6878d8b3e 0x1e4625484d08f1f)) (q (w 0x15aa3c9c6290acd 0x1e56143875d8eba 0x189c2808567050d 0x159a3ccc4d10f2f) (w 0x11e410d479b8e76 0x8443c585488f3b 0x1e7e00d878b83e2 0x8920e3c1c70449))))) (q (q (q (q (w 0x7c410845538aa6 0x1e8e21d84cc8f43 0x1642277c4ef0a0d 0x63c16d85350b86) (w 0x1e9624484a48a0f 0x12923d3c15b0479 0x80410d47a98916 0x63c27985368f57)) (q (w 0x152430e86088a6f 0x1ebe39783548f5b 0xa1a3d8c2750991 0x6c40cf47b38ad6) (w 0x1ed630e85488363 0x1b8634a86e10031 0x1ede1cf843f0999 0x168a3c0c7810699))) (q (q (w 0xd343dcc5dd0bfe 0x9d410d47bb87e6 0x1efe0ac82368f7b 0x189a3dec1fd0f79) (w 0x1e5c26a47938f26 0x1e1e3c3834e8f2f 0x13323e0c5d10b49 0x183430547c38862)) (q (w 0x18223e3c56b0f8b 0xee41b047c98eee 0x1f3631485e28f97 0x8f23e7c4af09a5) (w 0x134a3e8c4770906 0x7bc11e47d388d6 0x1f5e238834c8fab 0x1ec229ac535031d)))) (q (q (q (w 0xc4c22b47d9873a 0x194c32d80188627 0x196e248823c88af 0x1f6e08c811b0cee) (w 0x187a3cdc79b0509 0x15a414247dd8c1a 0x1f7e107854909ea 0x12a426047e183e2)) (q (w 0x1f9625484be8fc7 0x1304112873b0c31 0xe8426947e78952 0x154e28085528fd3) (w 0x186a3cdc79b0449 0x18342b547638ec6 0x1fb614487eb8a52 0x16a43f7c3a906a9))) (q (q (w 0x1d942fb47f18a02 0x1fce22785f785b6 0x13ec31685b10f5d 0x8942ab855b09ee) (w 0x18342d647af8752 0x134c1aa862d0b5b 0xea43d7846b08e2 0x1fd630685808f5f)) (q (w 0x1fe616887f78b96 0x18342ab47fb87a2 0x155e26982250c5a 0x14cc3fec60509cd) (w 0x183429447ff800e 0x1c3fe858c8a53 0x1d0c26047fd85b6 0x200623383f08e87)))))) (q (q (q (q (q (w 0x1672401c1fd0439 0x18742bf47f18fe2 0x1de41a448058b3e 0x3441cb837e900f) (w 0x81c25a84849013 0x202e2378224840f 0x67a406c1f10449 0xfca137c26f04ee)) (q (w 0x95c13e4277824e 0x13c2407c0f901e6 0x80404b44f189e6 0x204623683ee89e7) (w 0x13d42cf85d90692 0x9e40da819e8bb3 0x7f4390821d0436 0x205639b86189027))) (q (q (w 0x156c40bc5d10b61 0x1eae04c87aa9033 0x1ef2101c203033d 0x12a425e481b8136) (w 0x207e04d80e4903b 0xf3a410c46d0699 0x99c3ef47678ece 0xf3a411c1f10202)) (q (w 0x1fb40bb47438e86 0x206640c82288fdb 0x140628086270e49 0x17442c246278b8e) (w 0x144e27f85128b0b 0x17c16848258196 0x20a614c834e904f 0x187a415c2990691)))) (q (q (q (w 0x11a41a5482d8efe 0x13ec30f85a50982 0x13ee2a5854f09ee 0x152e27484e7000d) (w 0x11c427b85a10695 0x13ec260820f0c3e 0xcdc3f8834a8b43 0x1c7638e80ca8b4b)) (q (w 0xe2c3f8c2670b41 0x12a43f8482f8952 0x20c640282ce8fe3 0x32a419c299059d) (w 0x33c07a48358202 0x20e602f82ce906f 0x1b2241dc2990d6d 0xbe425e483d8532))) (q (q (w 0x58c101823a907f 0x160416541638232 0x80e1e985cb09ee 0x121227bc1fd0431) (w 0x13fc296458184b2 0x157627f855c8a5b 0x13fc2a84841844a 0x15463ff818e89ff)) (q (w 0x200a3ffc13d09ed 0x1fdc1e94843848a 0x11ac27d820e908b 0x211e3f8869889f7) (w 0x12f2299c533031d 0x167430c834b08d2 0x16362c682da9093 0x212e138826d033d))))) (q (q (q (q (w 0x186c1a484690981 0x87a2cfc4f50b3e 0x9d4426c7b108fe 0x152430e850a909f) (w 0x214e398857e90a3 0xb2a42ac7d70421 0x1cc429348578b0a 0x216e015821a90b3)) (q (w 0x13420dac1b50435 0x160a42ec34d08d2 0x217e28785838bfe 0xd32430c06f037d) (w 0x1f4c1124863900a 0x219e12284f690cb 0x21a602f805b0c71 0x21ae065823f07a5))) (q (q (w 0x322436c2450e41 0x274437c22b0e7a 0x21ce3bb850a90e3 0x138627184e1000d) (w 0x14aa271c05f02e9 0x21d6287852b8bfe 0xd6243bc05f0195 0x1e1426748798e96)) (q (w 0xcdc3f747858b62 0x206640c835890f7 0x31243ec4ff0421 0x84243fc34b10e6) (w 0x1f8a440c10f0226 0xa142b484f50c36 0x221605180c89107 0x13a42738747000e)))) (q (q (q (w 0x13a606882ea89cf 0x15ac286c60d0a19 0x1d9a443c0c50e8f 0x1d1c06447678752) (w 0x222e02f80c89113 0x22a446c12702e9 0x11ac260488f80de 0x13d42a4861b041e)) (q (w 0x152642f80c889eb 0x223230dc1e90115 0xea434f485f80be 0xe1419e8766911b) (w 0x224631485248ecf 0x16f616d87650b79 0xd123b2c1e10511 0xc542744095812a))) (q (q (w 0xa343a780f901ea 0x1d3e443828889d3 0x32a314c6290bad 0x17c443c17710ea) (w 0x225602f81769127 0x10b436f80950909 0x1e9204ac42f05d2 0xe041ef47a586d6)) (q (w 0x226603c808c912f 0x9fa44dc60d0c59 0xb4a0c9c1910326 0x1f742ed4805900a) (w 0x7f442d8866913b 0xd041d9835e90b7 0xfbc23384bc913f 0x1c9c3b0834a9143))))))) (q (q (q (q (q (q (w 0x1dc63b883589147 0x8f22a4c54905a1 0xb3a452c045008e 0x112c283485390a6) (w 0x1ce416748a78892 0xa341b582c09153 0x8ec0e881688583 0x1342455c4830fa2)) (q (w 0x22b62f3860d0c5a 0x11bc2e885eb0805 0x16c61ac88190b62 0xd222edc60d0bb5) (w 0x1ee41f748198586 0x226e44d85e68f73 0xd322f4c5ff0bd1 0x22c619b88af9076))) (q (q (w 0xf82459c3b907c1 0x178a45ac327076e 0x227426145e39122 0x27411e44c387ea) (w 0x17fc2ee48918286 0x13043ee860a8bbb 0x1f76254860b892a 0x12541ab87370c0d)) (q (w 0x33c12d48b7866e 0x22e63ad872484b7 0x22ee01180250441 0xcdc24a87c90695) (w 0x22f621d84c68f93 0xfcc2d4c6290b51 0xf94157829906b2 0x6c60e781b08c53)))) (q (q (q (w 0x8f2278c4f1000d 0x1e407c416582ca 0x2306129827e917f 0x8f2461c13f0439) (w 0x7460fe872103a2 0x231623a84b5033e 0x1c82463c3e50801 0x74446048c9891e)) (q (w 0x6d410e48c18e42 0x232e43182ce836b 0x3e22b8c5730ae1 0x233613d823703a6) (w 0x392467c333011d 0xf9420148d18052 0x204c46048d3855e 0x204e0fe821b03a2))) (q (q (w 0xc5a46ac1b90999 0xfc04348d780f6 0xcdc2d848d9807a 0x10c11c48db855e) (w 0x237e162834c91bb 0x228a2f3c60d0bcd 0x11ec1fc460d866e 0xa6438348a3898a)) (q (w 0xa40db814091c3 0x4640b348e3822e 0x12de21784b682cf 0xfa215fc28d057d) (w 0xa3c1a243e98522 0xa9614582a4868b 0x5a2145c28b054d 0x45c0a041698232))))) (q (q (q (q (w 0xa9e21583128283 0x6c2189c48b10d9 0x108421c41b1822e 0x10de21084368873) (w 0x55a0a9c11102a5 0x4440aa41578222 0x7ee08981fa82ab 0x113a097c10f025d)) (q (w 0x10941f3444f8846 0x4c6087813087cf 0x216a099c10f0265 0x123c0b1485b848a) (w 0x13a608384e882c7 0x229a436c4771155 0x13b400348a78846 0x1396272800689db))) (q (q (w 0x82003c4eb000d 0x13f401044eb89f2 0x13e6297818e8043 0x72a0c7c531031d) (w 0x150c0fd41cb8a72 0x7ee2a281fa89fb 0xb6a297c58905b5 0x163c16d45318b16)) (q (w 0x150e2c882da8a73 0xf9a16dc59305b5 0x180c23943e78baa 0x17fc27544738c3a) (w 0x72e2ff81ca89d7 0x82288c5d10a21 0x185427c40218ae6 0x14be30a852e89f3)))) (q (q (q (w 0x63a272c61709c9 0x185c298418f8c2e 0x145e30285168a63 0x15da28fc6050a3d) (w 0x17e42bc45458c0a 0x1e2fc80068ae7 0x15ea29cc5f90a71 0x170c2cc45778b86)) (q (w 0x15ee2e185b88af3 0x13b22c4c5c30b81 0x170c2a144ed8b86 0x146e2b2851a8a87) (w 0x140a291c5650a45 0x15942a045038aca 0x159636f80188a83 0x62170c2e10031))) (q (q (w 0x19e400c428f851e 0x163e36e80188b17 0x62146c28d0031 0xb7c00c42918522) (w 0xb9e173801885bf 0x622c8c69d0031 0x1b8c00c45938db2 0x16e636a80188b33)) (q (w 0x622e0c6c30031 0x1b5c00c45c38db6 0x175635880188ba3 0xbaa00cc63f0031) (w 0x19ec1754017802e 0x3600682ea8bf3 0x17e2009c01305d5 0x1a442b242eb8d22)))))) (q (q (q (q (q (w 0xfa608e83e88acb 0x163a2c5c10d0b15 0x474148458f8d1e 0xf9e08a83e68523) (w 0x164a2c8c66f0b21 0x1a5c2cc45938d0e 0x16e633f85b88b33 0x170a2e0c6770b81)) (q (w 0x1a0c2e845c38d16 0x175633985d48ba3 0x8da00cc6370031 0x1d74144416382c6) (w 0x7d40f985508bf3 0x84c10781250bff 0x6d401281408c07 0x5c3704605843a))) (q (q (w 0x1856389800d0026 0x18c430bc55d044d 0x125c3d6820e8c3b 0x18fe3e382848c6f) (w 0xabc35c46798932 0xcfc158854a8cf7 0x872348c35706b6 0x56c147469d826e)) (q (w 0x1d3439346b18fa2 0x2ec46c823c8d87 0xac10c46d58922 0xcec19c87fc8daf) (w 0x1b6e439834e8db3 0x211416946dd8196 0x1b8e3bb834e8dbf 0x83a3aec3a106d1)))) (q (q (q (w 0x1eb63da87770fae 0x50227dc4fb0b41 0x86410d802b0372 0xae26684c908fe) (w 0x152a0dcc14302e5 0xe943e745a1813e 0x1f3e23f84ca8f8f 0x231a3fec47d06c9)) (q (w 0x7dc2a848458296 0x15460ba82250252 0x157e27c855f04d5 0x2022455c101050d) (w 0x202625983bd0682 0x8041a180b1012d 0x141204bc099019a 0x312058c0ad000e))) (q (q (w 0x1342784201813e 0x804065850580aa 0x1da63b483ce91cb 0x239e1c183a50f8e) (w 0x13c40fb809f044d 0x48c0a481450a6e 0x23a60bc81770252 0x27c475c1f9044d)) (q (w 0x23b428288e891db 0x23a6295860e8a0b 0x1ddc1a6449f893e 0x23c61c1834891df) (w 0x23ce1c183a5079d 0x1ddc3ab872f0695 0x23d61e785c90b8e 0x132247bc471044d))))) (q (q (q (q (w 0x143406548f9896a 0x1fa625387e891f7 0x5e247ec50505b5 0x240608f88ff80be) (w 0x240e2ae852d0a09 0xb4a482c46b0449 0x242602f89078532 0x242e03b806f010d)) (q (w 0x1682036c06d011d 0x1d5c28445a18146 0x243e1c583d2921b 0x108421384bf0e29) (w 0x184c2b888aa9223 0x12b42604913893a 0x245e3a0881c922b 0x134248cc1c509a1))) (q (q (w 0x2476213891b8846 0x88410f81fd0495 0x14bc2f78438923f 0x248e0d489218842) (w 0x2462492c11f02e9 0x1652482c1c3120a 0x6a421c49278a5e 0x184c28988769253)) (q (w 0x24b6080892b893a 0x5d2497c46f0805 0x1762498c111021e 0x2452499c433053e) (w 0xbbc450491584c2 0x4041e748a18866 0x24de01b8402926b 0x183a49cc0550195)))) (q (q (q (w 0xa7c36c493b8bba 0xffa49ec34b069e 0x32a49fc30b061e 0xd449b417182e2) (w 0x25062898612926f 0x24a24a1c49b0192 0xf941f7494585e6 0xbdc17d83f4928f)) (q (w 0x248e17d89229293 0x252e2138423099d 0x134a4a6c05f1261 0xbec1f7494f8962) (w 0x254e4a0849c92a3 0x133a4aac3e5126d 0x255e1d583d10612 0x256621a81a5097d))) (q (q (w 0x25624adc32305a5 0x2212400c4351002 0x24c1a54885809a 0x257618e82da92b3) (w 0x3400b80130b25 0x258621b84bc92bf 0x258e094805502f1 0x5da4a9c9530189)) (q (w 0x23a40bc449f893e 0x21d40bc48e9893a 0x161430849658196 0x25a6233895692cf) (w 0x9024b5c31b07a1 0x9743ee496d8172 0xbbc17985d892df 0x25ce1d584d292e3)))))))) (q (q (q (q (q (q (q (w 0x25d6210842507dd 0x22a4bbc4b109a1 0xefc19580f301ae 0x35e05b80770026) (w 0x25e603d832b0115 0x1cb617782f30e59 0x25ee2a185f3086d 0xa122fec5fd089d)) (q (w 0x77c29a497d84c2 0x4c2dc497f83ba 0x26063768017001a 0x1fde1e887f705a5) (w 0x260e48a876312f9 0xa1c47dc8fb0ad5 0xf3a4c3c05f130b 0x51444346278c4e))) (q (q (w 0x4a402a84ea9313 0xf4c2a582ef05ea 0x144c2e788ed110a 0x189431086230aba) (w 0x14cc2838433097a 0xb6a17ac1dd03be 0x14a425e85050866 0x15a42b5873b0e82)) (q (w 0xe9417a82870ace 0xbd64c184a90756 0xbd4275c76909a5 0x242217ac4a90716) (w 0xf14282c8250b0e 0xf4a310c05f0e0a 0x20c41a447698ff2 0xd8c1b083350552)))) (q (q (q (w 0x2e431083710532 0x1c141e183a10cd2 0x1bbc368849100be 0x1dbc14247f9925a) (w 0x209431884d28edf 0x1fdc18d85070962 0x77c1c483830532 0x1c14388869303ba)) (q (w 0x20c602f898500be 0x141a4c5c05f0e39 0xce41a4498d929e 0x1fe4418871c931f) (w 0x139a3fcc92d00be 0x1574289858d11da 0x1b7c2e9829d052e 0x2392273c05f07a6))) (q (q (w 0x1a4c14c86e30a16 0xc7438882db0e0a 0xeac1d2862109ce 0x188638287110d26) (w 0x2392418c2990fed 0x263416d86310a26 0xe0c472c1df03ba 0x23f24c8c7110d26)) (q (w 0x1f1c294c73b0a52 0xa1c31885670ad6 0xbc418d8991104a 0x1c1438886931062) (w 0x188438e862100be 0x1886496805f0ff2 0x1c761cf83970c29 0x5da3fcc4b50995))))) (q (q (q (q (w 0xa7416745e38bc6 0xfcc42c81749063 0x139a47ec3e50296 0x100a273c3a50756) (w 0x52c1f28845061a 0x26461548360908b 0x1a40454993813a 0x265e3db8614932b)) (q (w 0x131a310c1010c41 0xc1c1e74999896a 0x267639e88ec9337 0xa1412e892509ed) (w 0x143c286852b0ad6 0xf1436e49258196 0x32428785831212 0xa641228721013a))) (q (q (w 0x26861c586dc933f 0x206c13a814109ed 0x267c4d081930cd6 0x914244816b0532) (w 0x77c1c1898c933f 0x24c40bb83cf03ba 0x1d5c29585cb12ea 0x1424287850d0e62)) (q (w 0x2740a180c90a16 0x9140fe87210472 0xa643fb831d0636 0x13dc42d81409347) (w 0x2744444141848a 0x50412e88c1050a 0x9140b589a30326 0x22263308489133e)))) (q (q (q (w 0x2e411e81431249 0x12240fe82451112 0x9a421a84c29113 0x201c47944c38246) (w 0xc7426185070672 0xe2c25486df0636 0x1dd63ba8348900f 0x1784218812307e9)) (q (w 0xe0c41284cd0a0e 0x2612492c6dd0702 0xe2c4c1880703ba 0x1b3433a84d70da6) (w 0x624318898c900f 0xf1418d8925104a 0x11040cf81c10a0a 0xe243d884cd096a))) (q (q (w 0x1b7413a83810706 0x20f440389a10da6 0x19d436786770d9a 0x188402f88890d92) (w 0x19de25487428a0b 0xc4c46081930281 0xeac1d285428327 0x240c0b88174900f)) (q (w 0x26220b8c5130a5a 0xe942c6488983ba 0x18c426848c18756 0xb6c2fd8171089e) (w 0x5c61d283ab100e 0x1cc41f981230aa1 0x18ac237855d0a5a 0x154626985570c62)))))) (q (q (q (q (q (w 0x16842a5899d0191 0x1d5c4bb897e924b 0x20e42c3857d1206 0x17ec2a2844f0572) (w 0xeac40388c105b6 0x157c3cd4903874a 0xa644d0479b8962 0x23c619c88f09307)) (q (w 0x160c1f789451211 0x8942aa85590e62 0x24942f8853303ee 0xa641f288fd0252) (w 0x14922acc86f0146 0x5dc0fb85538aa6 0x249409185590a66 0x28c14c88fd0252))) (q (q (w 0x9ac3f6455990de 0x15842ac818b03ba 0x23f40948123124a 0x158643780a30532) (w 0x5c41c4831d09cd 0x28c04f82990aa2 0x11ac3cd417190de 0x221c2b081df02e2)) (q (w 0x5c610482f51112 0x5c44ba88250bc1 0x21641f941718532 0x139e08781151262) (w 0x240c3fb831b11c9 0x154614c84e70712 0x159c2b5831b0a51 0x154448182870fee)))) (q (q (q (w 0x139c47386dd0712 0x160c41c45298532 0x52c29445518b46 0x139c0b88149028a) (w 0x1d5c26841718532 0x108c4ba85d70a53 0x5c614c8171084e 0x4cc0fb855302e9)) (q (w 0x13842d085150a66 0x28c04f86850e02 0xc6c1e288e48aa7 0x160c1c1838905a6) (w 0xa6c49c850f0dba 0x21bc44381df0aa6 0x1a1438082091112 0x1bfc20786208aa7))) (q (q (w 0x17c0b885530296 0x1d5c43241718a0a 0x135c13a87b68a0b 0x52c2f184028aa7) (w 0x21d4064456187ca 0x3bc07380888bc7 0x3be1c583ce81cf 0x1fda190c32107a5)) (q (w 0x45c10c479b8646 0x8fc1e847ed8236 0x4040b847f78196 0x20960f2808a82e3) (w 0x21662b3873b044d 0x1eca3b1c7630511 0x10b41f447b38a1a 0x21960a5888687d3))))) (q (q (q (q (w 0x88c1ae87db10d9 0xf3c3bc834a86bb 0x1b5e36b821a90eb 0x23960f280790115) (w 0x260a17ac10105e9 0x5c4373805f0202 0x135c1b684a49207 0x122c12289030de2)) (q (w 0x5c431083c30d8a 0x52c17a85589207 0x103c37489031112 0x404375867d0c42) (w 0x5c60b886e700be 0xfba17ac05b12b5 0xae22acc2970866 0x188616982cb009e))) (q (q (w 0xf4a444c93f07a1 0x53c11249039336 0x8a60a88228924b 0x14d429984ed0b42) (w 0xc2418283fe928b 0x8e2444c88912b7 0x6b4097498382b2 0x266e1e184de9313)) (q (w 0x182a4cec2a1069d 0x1d7c1e7499f88d2 0x268613384be8ebf 0x184212cc259096d) (w 0x75404049a38b9e 0xb8c1da80f501e6 0x269626c84a48103 0x13124d3c4db0989)))) (q (q (q (w 0x1b8c3c449a98876 0x5924d5c2990f13 0xabc3fd4165891e 0x26b621883ee8ff7) (w 0x21a4d7c4d70949 0x16424d8c079039a 0x237418949b38132 0x119246ec1fd0916)) (q (w 0x5a24dac4310632 0x6b449049b78086 0x28405284f09373 0x1a462c682db0d22) (w 0x26ee09785170b19 0x26f61f282990f75 0x1ffa3dcc7b90699 0x26c46147ff84e2))) (q (q (w 0xd841dc8192937f 0x7f4452836b0176 0x20441a649c18916 0x26ce04d89b29387) (w 0x12a44e2c75b09a1 0xdd41bc834a938f 0x2726089822486f3 0x181a4e5c0a706b1)) (q (w 0x89c4e6c4990e76 0x160c16749cf83e2 0x1b6e36d80c493a3 0x1d324e9c1010189) (w 0x24ec1f749d58752 0x42c1ed493b892e 0x136c19983de93af 0x276e03f80f893b3))))))) (q (q (q (q (q (q (w 0x277624c8967059d 0x276a36fc3230dbd 0x13fc2f049db8776 0x1e0e1b5878293bf) (w 0xa124f0c6250fc5 0x161441c485990b2 0xe041ed49e38bd6 0x17c42949e58632)) (q (w 0xd7c022836290a7 0x279e1cd83dc808b 0x27a605b82bb06c1 0x1e6a4f5c2670e69) (w 0x1ce44e540ff81fe 0x1e6e08383dc8e73 0x17b24f6c3a10e49 0x52c3d748419082))) (q (q (w 0x27be15d83688f5f 0x1124f8c47d0991 0x26624f9c47508fa 0x29c3a949998876) (w 0xdfe1ca837e93eb 0x13524fbc10107a1 0x1c404749f98ed6 0x9d43d149fb8662)) (q (w 0x27fe03480dc93fb 0x1e8a500c34106c5 0x12441204a0389b6 0x281e02382be940b) (w 0x1482504c15d0479 0x4e44014a0b8af2 0x99c14248038486 0xabc0b782ce941b)))) (q (q (q (w 0xdd416d416f91a6 0x52c43748d385f6 0x100c0e48152941f 0x9bc3fc415387fe) (w 0x1d4411347f9833e 0x284639b873b014e 0x1e922ffc5ff041d 0xcdc3144a1389ba)) (q (w 0x143c29589308c53 0x139a50ac05f0196 0x19b4342805f0532 0x100a273c4130816) (w 0x139c34482af0ee2 0x13743d2867d066e 0x139e12281150222 0x19b402f85e31261))) (q (q (w 0x139c34081010836 0x43442544e7813a 0x91424581d10d1a 0x6dc46c45e389ce) (w 0x2640cf81b10b16 0x3f4328863504f2 0x436346810d01f6 0x5ee0bd8a150cd9)) (q (w 0x6de02c81e11309 0x86411e810d02f5 0x7f42f1821b10b6 0xc4c122848b03a2) (w 0x1b8c2d5410d89ce 0x139e1c087dc82f7 0x14b44a684170cd9 0xa641f9458b8c26))))) (q (q (q (q (w 0x1cc42c586850bc7 0x45408784950c12 0x2ec3d3458b8d26 0x436086858a8c6b) (w 0x1a1408a810f0bc5 0x12644a080ca822b 0x19f602c80ca8ca3 0x444340c9cd0449)) (q (w 0x1a4c08686750226 0x149439d89c88227 0x43c088805f02ea 0x43433a841b0cda) (w 0xbe4165410d8226 0x446154875c821f 0x44e25483a9099d 0xf8a336c437097d))) (q (q (w 0xea449a43118622 0xc1423487ee8ceb 0x105408a468592ae 0x19c4440854d0bba) (w 0x2032086c58b021a 0xccc4594115939a 0x162e4c884028a9b 0x1e0a338c24511b9)) (q (w 0x124431a46898912 0x1a3621088d28c6b 0x6da349c38f1265 0x68c40041b781fa) (w 0x64e12281928ebb 0x25c206bc10501ad 0xbc4450477185e2 0x1cb61c7872c8f07)))) (q (q (q (w 0x27020c9c48b0325 0x49c3c547a7848a 0xe0c1c482da9003 0x9de1f282769103) (w 0x1822450c39d13f9 0x842469c49b0f5a 0x20141a448dd825a 0x1ec2402c3370532)) (q (w 0x12123d8c4b3072e 0x5bc1f9493187d2 0x1f342c185dd02df 0xcdc415859d0b46) (w 0x9143d4493387ca 0x31c3a589ca8f53 0x2506053805f055e 0x253619f80a106b1))) (q (q (w 0x76c4da4971855e 0x17740bc82d107e2 0xfca4c2c52b0b06 0xf724c8c21113be) (w 0x1d2c39349b586de 0x202c200474b818a 0xffa4e0c1c51017 0x27361f289c9855e)) (q (w 0x257a4efc0a7018d 0x9cc266495f8e06 0x2841ab49fd8882 0x12544d183d286af) (w 0x285615783589347 0x1ddc1c7883f0691 0x6b421c4a178e82 0x10e623683f307de)))))) (q (q (q (q (q (w 0x132a188c31107b9 0xe6c1ef4a19873a 0x9a42604a1b865a 0x10c0238360943b) (w 0xeb41d785068087 0x215c3084047821a 0x7cc10748578932 0xcbc194800c943f)) (q (w 0xf4417883ce9443 0x17662ec86089447 0x180a453c10d114d 0x4342704603821a) (w 0x1e086800689c3 0x1b62272c10d09c9 0x43427846d9821a 0x152e086854a89e3))) (q (q (w 0x14d2276c10d09d9 0x43429b4535821a 0x14ce08685328a6f 0x63a27cc10d09f1) (w 0x43449e418f821a 0x2c608680b0927b 0x141a4c6c10d1319 0x4344bf4507821a)) (q (w 0x157e086855e92ff 0x25122d0c10d0b41 0x4343484945821a 0x43608685fe8d23) (w 0x26922ffc4ed0a69 0xea447a49a586d6 0x3400985d091eb 0xb6a512c6f9002e)))) (q (q (q (w 0xaac1654a2789e2 0x2cc1b14a298636 0x1312515c3430922 0x6ec072447f88fe) (w 0xaac1aa41bb837a 0x90c27b41bd875e 0x28be0e2844e945b 0x2822518c295144d)) (q (w 0x122c4d74a09891e 0x28ce36c834c935f 0x28d6214842f098d 0x1c5a51bc12702f1) (w 0x52c4064a39946a 0x28f645384d09477 0x5da51fc513018d 0x26dc11d4a418296))) (q (q (w 0x17c24f49b78472 0x290e44a86a8893f 0x2916214842f0989 0x10bc523c3350909) (w 0x27541ad4a49885a 0x4243334a4b8752 0xa6441c4a4d87c2 0x12743088585149f)) (q (w 0x1c0c3548a518552 0x294e20787130812 0x294c2038143093d 0x1aa40ed842d0856) (w 0x127e247840f0e26 0x28e612e82671471 0x28ca529c05f0d51 0x52409483050ee2))))) (q (q (q (q (w 0x5dc0bc82cf05a6 0x14b40ed841f14a6 0x161430487770c26 0x127c36784970c22) (w 0xa64354840f0e26 0x127e20884090e06 0x1412529c7950e25 0x141630986070aba)) (q (w 0x7bc10c4a558932 0x23de47b89ca94af 0x1cdc309855d014e 0x286438b4a598c0e) (w 0xd8a50cc6bd04ce 0x7ac3254a5b8fa2 0x297e37c810314bb 0xa1c0f580fd0c95))) (q (q (w 0x1264309857103b6 0x298e1a9822a94c3 0x29960d581af07e1 0x8f2076c0ed01c1) (w 0x25624581fd012a 0x299e12f82650a6d 0x1c5a3bdc77b0505 0x4044494a69948a)) (q (w 0x1fee1d487fa9127 0x5c41c587f10d79 0x52c497822494d7 0x181c3e686130aba) (w 0x29b61348506925f 0x29a213bc29904ed 0x12f2534c3810716 0x9da537c4ab070e)))) (q (q (q (w 0x1af41aa85a98b52 0x1bb41578095066e 0xa5c224869094e3 0xfcc4e6833d053a) (w 0x16bc39887cd06aa 0x5e44c285270a4a 0x91435e805f024e 0x1aa40ed841f0856)) (q (w 0x105438183e508c2 0x261624f870b055e 0x76c539c05f0ac1 0x293253ac49f0e16) (w 0x29d436789850742 0x11840f686a90946 0xabc20a870308c6 0x127c3858199032a))) (q (q (w 0x42444b8932949b 0x29c41d086670532 0x29cc367489786a2 0x1aa40ed8a4d112e) (w 0x1c0c231846103da 0x6640ca82af082a 0x9da44bc49f0e16 0x16a443d49338e62)) (q (w 0x1b3c11e81fd0d7a 0x127c38582af0f5e 0x144c080888a8b53 0x16a404e835b0b66) (w 0x127c38582af0752 0x1b3c24584150e06 0xabc44b86f90f5e 0x261424f870b0d52))))))))) (q (q (q (q (q (q (q (q (w 0x1be41d487af0d9e 0x127c38582af112e 0x24cc293435b8d52 0x1b722d4c12702f2) (w 0xa6444bc10100be 0x261653489338e06 0x293620a84610d52 0x127c38581db0b51)) (q (w 0x16a602f84150e06 0x2743e54a698d52 0x149439d822b0cce 0x52c2b081770552) (w 0x1af425282450d9e 0x1be41b5805f14d2 0xd6c3768489149a 0x1aa423084150e06))) (q (q (w 0x106c24f870b03b6 0x2e43e8836886b7 0xd6c5308712894b 0x1f2e23c82188a4b) (w 0x97435e811f14ad 0xa0c1128a3b02e6 0x184c2b8855d0a5a 0xd6c38981db093a)) (q (w 0x1c2c29286a90296 0x60c1254525893e 0x14961ad82230a4a 0x271c50b8379114d) (w 0x131c38b84a904c2 0x1c2c214842f066a 0x1ddc1ad8713093e 0x121447f81ab04ba)))) (q (q (q (w 0x22e413386bd03fa 0x10bc20e88bd0e2e 0x1b3c248849f085a 0x1aa429686090a4a) (w 0x76c141825d08c2 0x184c2b8835b0e26 0x7f450c8a5e8fa3 0x22f612e8429085e)) (q (w 0x8f411c80b904fd 0x60c1438283117a 0x66430985710fa2 0x1b3c24881db033a) (w 0xd6c38984970a4a 0x13dc48086a8833b 0xa0c07e825d14ba 0x184c2b8852d050e))) (q (q (w 0xd6c38981db093a 0xeb450b88a68fa3 0x22e41348261138e 0x97451a87170952) (w 0x1c2c0ed8a490506 0x184c2b88461093e 0x674376849d0c12 0xf8245ec35b0e26)) (q (w 0x424231846106de 0x6540f6819d0cce 0x1c6a231c35b0332 0x127c38584630742) (w 0x1bb424e86070e6e 0xcdc1ad8713033a 0x1592231c19d0dda 0x1dc042825d103e))))) (q (q (q (q (w 0x3e42fc8381019a 0xf04080867501ea 0x8cc23181050df2 0x18442e788bd045e) (w 0x60c0f6849d0cce 0xb940cc81950fa2 0xd6c38981db05d2 0xa0a042c19d0dda)) (q (w 0x15c40ed81839472 0x1c4c35e84970c26 0x216042846106b6 0x21604285250d9d) (w 0x24bc282855d14c5 0x1af20f6c14b0c26 0x15c436781fd0306 0x118424e861303da))) (q (q (w 0x127c38581db0d52 0x674376835b0e26 0x3f42fc4085810a 0x2140f5864b03b6) (w 0x1c920c1c35b0e26 0x1c5c1308559008e 0x60c12e8a65098e 0x1c0c1f289cd0896)) (q (w 0x107c2178461082e 0x1bb424f870b0852 0x18243988085033a 0x127430387570f9a) (w 0x290a042c35b0e26 0x14b40ed80850286 0x60e530849d0c26 0x236a0cec1db1155)))) (q (q (q (w 0x5fc04241ed814e 0x60c2d4871282ff 0x1c5a117c17f0d52 0x224c37c42e5905e) (w 0x1aa40a181db0f4a 0x7f42428345048a 0x59c245842d085e 0x60c389822f0d7a)) (q (w 0x6640bf8169001e 0x1184174849f010a 0x1d4430e84d4810b 0x59e1d480a713aa) (w 0x5fe0a984ed0a41 0x292c3a883fd0aad 0x29c0b383a913aa 0x60e08f821282cf))) (q (q (w 0x179c38d846d1391 0xea4089862d0b5a 0x66620d86a88227 0x6642e587f5104d) (w 0x119418c83a913ee 0xabc04284290856 0x8be207870b0dda 0x9dc0a180950d79)) (q (w 0x15fc296873102ee 0x1b3c14c82cb0b0e 0x192c02e81e10ac2 0xabc11786f90666) (w 0x103c38581990dda 0x119418c84150e06 0x17604284290856 0x25620a89850331)))))) (q (q (q (q (q (w 0x17404a87a50df1 0x99c0a086bc80bb 0x6640b5819504ba 0x17426b8717082a) (w 0xa7442983f2812b 0xe142c6854b0252 0x1d1405280a10e86 0x107c02f81010e66)) (q (w 0x1ebc22486cf012a 0x66415783a90226 0x1be4207870b07ca 0x135c38b84a909ba) (w 0x25620a870300ba 0x137437c8a6b0331 0x105402e84d70e2e 0x1d4430e405d812a))) (q (q (w 0x25605387250e9a 0x12f4089c82d1055 0x66612e8282832b 0x832117c5e71391) (w 0xe044994277824e 0x1284214842f098a 0x5c435e82e500ba 0x119418c81010ff6)) (q (w 0x10a402e84a10856 0x1c2c20a805f010a 0xb9620d86a9081e 0x49c14487eb02f1) (w 0x1b3c12286bd1472 0x192c0f080fd10ca 0x17c17286f90666 0x1194354870b0e06)))) (q (q (q (w 0x10ac20d840f082a 0x17425080850852 0xb9619a834a80bb 0xd32174c041057d) (w 0xe2c4d543458532 0x31c049847286b7 0xb4c14e854b03ea 0xfcc4c483ee8127)) (q (w 0xf060fb8224853b 0x10be1d58449099d 0x118602e84b91335 0x16c06489550125) (w 0x14cc0c7853d03c6 0x107c4be82891232 0x1f3430985130ae2 0x18442c286070eae))) (q (q (w 0x99c25f843507ca 0x1c4c24c86090e82 0x1eb2049c4a900ba 0x11ce13384638532) (w 0x1c4c24fc4990c12 0x1d742ff44c780ba 0x271c3ca88ed0896 0x1d04398855d083e)) (q (w 0x184c2b8897d0c12 0x149602e87130932 0xfcc15684351375 0x1b8c1c382cb07de) (w 0x107c48380570532 0x15640b586110b0a 0x1264304873107ca 0x1c4a2b0c05d0e26))))) (q (q (q (q (w 0x54a2b2c05d0ca2 0xb1c29283251416 0x156402b805b009e 0xf944ad86090e62) (w 0x1c4c24c86070f9a 0x1496381856500ba 0xa642d4c387131d 0xcf41d683548c3b)) (q (w 0x18742984667855e 0x149407e83250b2e 0x1564263856112b6 0x105c385870307ca) (w 0x1ddc20f816b0822 0x181c3e686090e62 0x131e02e87130932 0x1592292c4f90bdd))) (q (q (w 0x19d6354856580be 0x5d235ec1f50161 0xfe44e3811f07fa 0x10a441382d30526) (w 0x1614309852d085a 0x17438984990c22 0x16a429846cf80be 0xb0c15683250b2e)) (q (w 0xe1c4bd4597883e 0x271c3ee84bf0892 0x47c0bc81df0502 0x165c167829307f2) (w 0x10b4214841f0e5a 0x1ddc309852d0952 0x18442c286090e82 0xfac02e87130932)))) (q (q (q (w 0x107433a80fd0d9e 0x1aa402f805d07f6 0x50c4bf8894883b 0x123415c84070aee) (w 0x10b420f842b06a2 0x5e2216c2a90e16 0x1bb22bbc12303be 0xc1421684d306a6)) (q (w 0x3244848a4f006e 0x144c2b884a912fa 0x18442c286070eae 0x17c38584090e06) (w 0x1c4c24c86130a5a 0x1614484442d80ba 0x17438984990c22 0x165e38584090e06))) (q (q (w 0xc1433ac9270649 0x107c14c861d1072 0x10b407e85970f06 0x107438584090e06) (w 0x1d042c284c70d52 0x182430887770e62 0x17438984610932 0x4a415083f2883b)) (q (w 0x11861d782da885b 0x3f437c83330c95 0x11942b284c78202 0x159604284290856) (w 0x131c18c80930ac1 0x105c38184110e16 0x21423285650d52 0x24e20e84290856))))))) (q (q (q (q (q (q (w 0x1c4c26d892d0df1 0x1aa4049871700ba 0x78402e8a52883b 0x131c35483330c96) (w 0x10a4215841d08ca 0xe045224561810a 0x127430885cf07a6 0xc6426385610df2)) (q (w 0x10a4215841d08ca 0x1c5c02e8713010a 0x1b641a2441d8126 0x15c027841f098f) (w 0x25441e9441f8196 0x107c14bc31d052e 0x144c08083e51112 0x182439887770c26))) (q (q (w 0x18442e786070f9a 0x107e02e8713093a 0x14f22b0c4170e05 0x78c02b804f09ca) (w 0x107c208870a8acb 0x1c5c26d86f90ac2 0x192c02d89068ac3 0x1be22cbc3190666)) (q (w 0x18442c28597083e 0x105c38587030936 0x10742b084650822 0x214214842b0126) (w 0x2c202ec05d0e26 0x52c271408592b2 0x107602f82d28127 0x52629981490a95)))) (q (q (q (w 0x107e25583750979 0x10a605080a509e1 0xe42215c1011419 0xebc29cc5390b6e) (w 0x165e17b85388ac3 0xf4a2dbc2bf06d1 0x63c28e464b8712 0xc1c18582ca8d53)) (q (w 0x1aa635481548d9f 0x180a376c337142d 0xb6a37cc2130242 0x23cc4904703861a) (w 0x100623384008e17 0x832190c38d0641 0x13fc141880d02da 0x31a0b6c5710aba))) (q (q (w 0xd62389c04d014a 0x1c5e21484f1056e 0xd22399c4db0fb1 0x18023a1c29f12a2) (w 0x636213818d09fa 0x13f626d839d109d 0x1df23a2c3770c01 0xebc1aa874d861a)) (q (w 0xb6616c83908ebb 0xd123a6c30b0e99 0x1e963bb8783866e 0x11823d7c49b0c12) (w 0x10940c644618852 0x1f460838654831b 0x55a21ac435097d 0x55e0ba81790386))))) (q (q (q (q (w 0x254c3f5c4291101 0xcdc1a583c7074e 0x1fee24d86090eee 0x13c440fc04d018d) (w 0x16d41c8482d8852 0x4cc0c481fa909f 0x14641bb81570c02 0x17c15586910a3a)) (q (w 0x10a427284ed07ce 0xd5405280a1014e 0x133a0c4c2f70e6e 0x2282429c4cb094e) (w 0x77c299486589b6 0x55c0bc81c30a3e 0x62400e801f02ea 0x29c3ab894b129e))) (q (q (w 0x6340c44893814a 0x29405080a7000e 0x17bc256866c8313 0x12b61c3852f0a0e) (w 0xd2c1a682af1125 0x1ddc309852d0412 0x1cdc19b83550c12 0x1ebc45b849b0c0e)) (q (w 0xd5415781888cdb 0xc1c16d41898e6e 0x10a4003818d104e 0x1e1a980a1014e) (w 0x16d41d7891d0a5d 0x6361e384b90722 0xebc29784ad109d 0xa040ef8911095b)))) (q (q (q (w 0x70c1e38757031a 0x7c0bc81750e82 0x1c49c801d0a5a 0xd341bc871305ee) (w 0x1ebc30386110b0a 0xd2c30985130412 0x126c3048777066e 0x17c06340078cda)) (q (w 0x126c3098513000e 0x6361ed86f6800f 0xabc1c883e70e89 0x10a427685bb03f6) (w 0x29405080a705ee 0x22e410483370536 0xd343ab87af129e 0xd5430487770696))) (q (q (w 0x126c3038737066e 0xb140658101116e 0x1cdc309851306aa 0x1ddc19b834d0c0e) (w 0x11820fdc49b0c12 0xd2c1a682f70d4e 0x18243bb8379066e 0xa6c00381fb0936)) (q (w 0x18243bb8337069a 0xb1406340078936 0x7406541fb86b2 0x184c28987fb078e) (w 0x1ddc19b834d0696 0x7ea1f3c49b0c12 0x1cdc3098513000e 0x1ddc19b834d0c0e)))))) (q (q (q (q (q (w 0xd32003c49b0c12 0x118619b81fb83f6 0x134a336c3fd0455 0x16ec3ab839106ee) (w 0xbdc0508513105a 0x18243bb834d0696 0x22dc24d86070c26 0x109c4d04745866e)) (q (w 0x1d141c386910842 0x14b43d781890556 0xd5445b87410c26 0xd3417b86070e6e) (w 0x18243bb83370696 0xff426a41898936 0x1d5c14082131126 0x14b4303873706aa))) (q (q (w 0xd2c45b861309fe 0x18243bb8337069a 0x24e40ba81790936 0x624150801d003e) (w 0x14b42898337069a 0x126c30487770c26 0x3ec0c682da8313 0xdbc0658319060e)) (q (w 0xd4c214805f104e 0x1cdc23083a106a2 0xd3417b838106f2 0x18442c283370696) (w 0x184c28986090eee 0x624249849b0c0e 0x12a437682da831b 0x12b23a2c3ad075e)))) (q (q (q (w 0x1d0435d81df0502 0xbdc0c4893906f2 0x70c28982a10696 0xd3400f817502f2) (w 0x14b43048777066e 0x154003849b0c26 0xa041094175831a 0xd3400f817902ea)) (q (w 0xcdc0c680551272 0x184c27f852d0a26 0x5d624d86090eee 0xd340c4c2c51069) (w 0x184c289833706aa 0x181c39b86090eee 0x5d60ba83a90936 0x636132812b0425))) (q (q (w 0x134c26a83770e05 0xb1617b86a70852 0xb1400f87d30421 0xd343ab861309fe) (w 0x18243bb86990696 0x181c39b833706aa 0x5d400388b70936 0x84c1338390858b)) (q (w 0x14bc21485b5003e 0x144c23083af05b6 0x181c39b861309fe 0xd2c1a682f70d4e) (w 0x1a641628379066e 0x126c304877702ea 0x6241aa4007800e 0x1a9c1a6800707ce))))) (q (q (q (q (w 0x144c3bb873702ea 0x126c30986090c0e 0x9a421a4007866e 0xa6c1558a2682eb) (w 0xb1612886008313 0x134a1bbc05d1189 0x19d416943e7894e 0x55e28e8156886b)) (q (w 0x12b609082650425 0x14e20bcc1a902f1 0x134c26a84af061a 0x12603b80488a3b) (w 0x16322dac30507a1 0x1bca381c38f070e 0xb5416c47af873a 0x1fee1ce866a85b3))) (q (q (w 0x60e12e81831145 0x20b621d8a0309b6 0x60e21d81830f45 0x62614a82b10311) (w 0x8e2105c20b0c01 0x23aa41ac11b0232 0x102435c40a98152 0x1740cf484f8d6e)) (q (w 0x58e02e8162833f 0x212a137c05d04dd 0x174274484b80ba 0x6c602e81b089d3) (w 0x32409c05d1025 0x174009400d80ba 0x5e02e80168027 0x1fe206bc05d01ad)))) (q (q (q (w 0x17451047f980ba 0x224e17882ca80bb 0xd62162c1f70589 0x10da055c0ab0562) (w 0x13c43a242b1835e 0x228600685d48e8b 0x20aa451c0b5046d 0xa644ba48b78eee)) (q (w 0x5c00985c2917b 0x1d8450a48c5801a 0x228600988a091b7 0x45c10e48eb802e) (w 0x5c2c849018236 0xbf42624907801a 0x24ce49b8152924f 0x14d2019c03306b1))) (q (q (w 0xfca1acc25f04ca 0x33c0cf495987ca 0x9bc07280e100de 0x4e609c8a2c930b) (w 0x262613d8279033d 0xd320a9c3e502a5 0x4d4516499b85ee 0x1bd420686f29357)) (q (w 0x994095820c881b 0x61601d8184841b 0x2822483c013120d 0x56c45149bb83fa) (w 0x27de4c487be939b 0x1a72501c29b1461 0x2d42e84a0b83fa 0x144c0fd4a0d815e)))))))) (q (q (q (q (q (q (q (w 0x181c39b87770c26 0x7ee24a8609066e 0x28660d581a30bf1 0x1ddc19b8a030699) (w 0xebc1d684950c12 0x7ee0fd80a50142 0xa0a3dfc27b0f7d 0xf7a510c4d1145e)) (q (w 0x67a513c4db064e 0xa0a41bc989106e 0x152c3814a2d9232 0x28d60fd88b89463) (w 0xd543ab82f70a39 0xcdc24a86070e6e 0x1e3c51a83c303f6 0x28d645384d48a3b))) (q (q (w 0xabc20683830d21 0xa6419b8355037a 0x181c39b82f70536 0x7ec3c7851d092a) (w 0x4c2003c0070f92 0xebc50141bd8356 0x181c3ab891a83f7 0x1c206c427092a)) (q (w 0x19cc4218694800f 0x26244c1451d822e 0x122c10d81b51096 0x2bc370478f83fa) (w 0x262439047c9816a 0x212c11081350f3a 0x282c3c787c9119a 0x260e2bf82ce9237)))) (q (q (q (w 0x274314840f0cc5 0x200c409811f0cc2 0x19a432b848b1086 0x41c48d48038a3a) (w 0x1c8442580ec9237 0x27dc42540ed83a2 0xe6c076879d036a 0x1f241dd83b50c2a)) (q (w 0x200c0838a0b1236 0x23d2076c1fd0a3a 0x1bec47ac1010716 0x1c3de871901da) (w 0x246e3e4866881db 0x9ec4c4884b1355 0x246c11b86691357 0x26404d86e102b6))) (q (q (w 0x3b6003869501da 0x1c28e878f1005 0x73c0c280be8f1f 0x212c0ac82391356) (w 0x164a05fc48b03fa 0xa4c14c843107f2 0x1ddc3a0834d097e 0x1a2c19b8a150b56)) (q (w 0x47400884a9081e 0x9d410b80bf0d2e 0x26404e835104ba 0x26f42e140bf8136) (w 0x26242c9823902ba 0x47c2458337016a 0x26f42098662830b 0x7f419b81850cc2))))) (q (q (q (q (w 0x4e43f68135023e 0x26404d80bf10ce 0x160205fc0ed0f1e 0x26c13f86b10522) (w 0x56c40989ab0132 0xc4c0e8823d0232 0x3b424581fd017e 0xea41c5860c817f)) (q (w 0x61620d86be81db 0x61205fc007017e 0x90c35f4185800e 0x2fe00380bf048e) (w 0xf6c50a838102f5 0xcdc208845f0e1a 0x19320bdc299000e 0x23bc2aa421780b6))) (q (q (w 0x47c3dd445f866e 0xe5430a45818432 0xf7450d83270d17 0x1c0bd878f87c2) (w 0xdbc05380950742 0x1c334810706a2 0x3b20bdc0070da2 0x1b440bd86fb014e)) (q (w 0x1852076c007017e 0x1d220bdc329065e 0xca619b834d10e6 0x136c3a4c33307c5) (w 0x7bc23785809007 0xd342d3855d044e 0x160613a83370532 0x246e25983bb132d)))) (q (q (q (w 0x160600385810e31 0x26d24cbc3bb0c29 0x9d439984db1236 0x289a48dc1070e32) (w 0x29c2c049ab8776 0x1c9a2c0c0070da2 0x29c4dac3a913aa 0xcdc46d882a93ab)) (q (w 0x2fc076858091b7 0x144440b846081db 0x11862aa855b0eee 0x1c2c0c4170e09) (w 0x18448540ed81da 0x27de0e780f89217 0x2852089c1130981 0xb2c2be8737014e))) (q (q (w 0x3b2505c337055e 0x11bc30b40ed8836 0x28fc2d946178b4e 0xadc0a885b09473) (w 0x242e0f3890a8b63 0x28ee14f82fb0f71 0x1ae433d88a91429 0xe541cd80169153)) (q (w 0x15c3a285aa947f 0x1ae44548a150b62 0x117c05480a7066e 0x1574476445f812a) (w 0x28542d885b31406 0x6122d8c0a7066e 0x279450540ed81da 0xd441b7829911b6)))))) (q (q (q (q (q (w 0xe843348107014e 0x1b4400380a70d86 0x3b41248007017e 0x22a61ce891a8e8b) (w 0x1d1448dc4110e19 0x1bec0768249000e 0x1c07682490e0a 0x20ac3b080aa8e8b)) (q (w 0x185c1f94761866e 0x26d43a246178692 0x3b412486d1014e 0x1b3a076c0bf000e) (w 0x322155c2ab0e72 0x105c07647398f66 0xaac02b8a3081db 0x284447680c70156))) (q (q (w 0x16742ae85130e6e 0xcdc14c88b10b4e 0x2fc35786b7014e 0x61c09740ab81da) (w 0x1484115861702aa 0x13b42ae85dd0a32 0x20ac3b085a70b46 0x15c19b829911b6)) (q (w 0x157428988ed018e 0xcdc055834b0b4e 0x2fc357816b014e 0x1b0a055c0ed0d6e) (w 0x11bc51d4155814e 0xaac2ae8539044e 0x22c40aa85a706ea 0x1adc05383370532)))) (q (q (q (w 0x3b405580bf0d5e 0x18ec1ce89d882ab 0x183407d80fd0742 0x2ac360815510fe) (w 0x2fc35780a7066e 0x117a055c0ed0d6a 0x55600386bf0816 0x144c063804f03f5)) (q (w 0x5540c489cb0b66 0x23b404a80a7066e 0xaae1c380a708c2 0x3ec07e89d90c75) (w 0xaac360838108bf 0x165c19483a10d6a 0x1b0c1ba82ab075e 0x2fc35780ab014e))) (q (q (w 0x102c35c42ab81da 0x1afc05581550b62 0x29c36183ad075e 0x1c07680bf0d5e) (w 0xe8422f86da82ab 0x213a194c0a70d86 0xebc05583eb0b62 0x1abc05386c3075a)) (q (w 0xca2055c0ed017e 0x55436080ab073a 0x3b435a80bf0d5e 0xe743cd40ab8556) (w 0x29c4da80aa82ab 0x2ae05f80ed0d5e 0x228205fc39b0d15 0x18ea076c395147e))))) (q (q (q (q (w 0x1db450a42ab80b6 0x246c194c299066e 0x4b4516810c88bf 0x169c27f8213031a) (w 0x118c1a685690c56 0xa6422f80a5031b 0x2ac2548267066e 0x1c640038705000e)) (q (w 0x13c063445f800e 0x118c0c6850b014a 0x99c25483370532 0x1dcc4fa45198156) (w 0x82c2ce45b18e6a 0x117a105c34d0f76 0x11844fa445f89ba 0x117a230c6c9014e))) (q (q (w 0x334370445f882e 0x8be117862c8c1b 0x231a30bc45f09bd 0x1464379468b915a) (w 0x1466055882f08be 0x1c6a361c8a50519 0x1c3c19b82990eda 0x1bf438384130752)) (q (w 0x104e30b845f0a32 0x104a1a9c3530805 0x27d2209c6170832 0xe1c283445f8aba) (w 0xfb41a64519871e 0x1496292843687db 0xc441da832d0c29 0x41c1b783e307ba)))) (q (q (q (w 0xd443f886690702 0x104c37d80ab000e 0x2ac41780070e32 0xf8a188c0070e32) (w 0xeec30a80bf065a 0xa12209c78f076a 0x106c188461791f6 0xd3422f85a68623)) (q (w 0xd2a22fc3370532 0x4c22cbc34d0b2e 0x1d16107821104ca 0x632188c4db0621) (w 0x636237846b0416 0x142c2d58033018d 0xc4437d4033814a 0xa843f5420b800e))) (q (q (w 0xc4619b834d0696 0x6323b0c3a90415 0x1fac1e7476d8532 0x1ddc27f85c911ba) (w 0xc4608083110b4e 0x1cdc2e485b510f5 0xc443c1859d0eee 0x82c08087610e96)) (q (w 0x1d2c052876d0156 0x1d841058101066e 0x82e00385810156 0xd44083836f0825) (w 0x19a400386fb0416 0x160c514420b800e 0xd340c685a30622 0x1d2c05283370532))))))) (q (q (q (q (q (q (w 0x82c05581010752 0xb42055c0070b02 0x106c055418d8646 0x179429089328417) (w 0x23bc05080a509da 0xa641f28329025a 0xc461578337137a 0x104e09382990f01)) (q (w 0x148620784150dfd 0x1cc42c185e902dd 0x1fbc1f285ab0b5e 0x1a6435a86b71076) (w 0x1eea0b7c2af066e 0x49c209c41308de 0x16d651c87268b03 0x104e09382990825))) (q (q (w 0x17c393ca391429 0x180c0e0826e8ec3 0x138e29684e28edb 0x1dce38082990f71) (w 0x1cd23c0c851018d 0x84a3c7c7a1037a 0x79444c479b90a2 0x1fae08088748f73)) (q (w 0x27223f7c7930fa5 0x134c23384b1114e 0x13fc2f4862f095a 0x16bc40b83890706) (w 0xabc38d85a50b66 0xea419b84130a42 0x16bc0b786b88b5f 0x104a0b7c3c3081e)))) (q (q (q (w 0x5841604413866e 0x11741ec81d9081e 0xeec22a807f062e 0x257c0cf8989064e) (w 0x12cc25a8441087e 0x19843d784c9099a 0x135c20986870de6 0xcc256876c80ff)) (q (w 0x9742d3877709fe 0x8ea019c6870e02 0xcb423f83e30946 0xe441b9895f087e) (w 0x1c9c04e84290b76 0x41c13d89ab0a42 0xd3417b829b04de 0x19843d780330696))) (q (q (w 0x104c34386f300be 0x12e419b848b00fe 0x104c230403389ae 0x232a019c16f0066) (w 0xcdc02f840f0cf6 0x3e2019c0331076 0x1054019407f9312 0xc4420786a48067)) (q (w 0x117c34d416f8446 0x1a8a0b7c69902de 0xce019816f082a 0xea419b83810fd5) (w 0xe241c1898c82df 0x7661d485a5095a 0x5bc42984490896 0x16cc27f82af0876))))) (q (q (q (q (w 0x1c3438d88170c5e 0x1aac20987050812 0x1bec1d487110d7e 0x10ba0b7c3370066) (w 0x7040ec820f08d6 0x18bc0b7825d04de 0x1c6c2d9881709fe 0xea4204870d055e)) (q (w 0x1a5438883370df6 0x1afc35584130e0a 0xe743d1416f8066 0x76626d84130e0a) (w 0xd543aa83790ac1 0x151c2a787370f82 0xcdc1498295105a 0x1be2160c3c30972))) (q (q (w 0x232c2d3805109fe 0xabc19b82c1069a 0x9bc0e084090e1a 0x1c1434a8711073a) (w 0x5bc0ec825d0826 0xce01986bf0d56 0x25920b1c98902c5 0x3220b7c05901fa)) (q (w 0x1fbc3ef404d809a 0x146028817683b3 0x26ea137c4891349 0x124425242c18486) (w 0xdce2488a5a8623 0x27021c8c9011025 0x9d43d54413829e 0x1176082890a88ab)))) (q (q (q (w 0xaa22fc05f13bd 0x1364230c275073a 0x13dc1fb84cc88ff 0x14821fbc275073a) (w 0x1ddc39b83450e36 0x404065850b0a12 0x26ba252c3370752 0xdb425286c7048a)) (q (w 0x105423044a586a2 0x232a25ac4d7048a 0x1b2c1578865107a 0xcdc25284b5081e) (w 0x102c38444a580be 0x272c1a681890e02 0x1cec39b83450152 0x142c28483ad0eee))) (q (q (w 0x29c22f89410b6a 0x2a619b805f094a 0x1ddc20a83450d45 0xcdc1d4871b0b56) (w 0x136412284608313 0x62435084d907ee 0x1a6c122840f0d4a 0xfde4ea81898152)) (q (w 0xd14266843b0d45 0x16ac3bb8275073a 0xabc0c483371396 0x1a8426c840f0d4a) (w 0x2a601980a907ee 0x82c21084250ee5 0x3f402d80ca8313 0xcdc20c818887ef)))))) (q (q (q (q (q (w 0xed44cb40a98152 0x1c4405580328313 0x102438640338152 0xd1438d870508c3) (w 0x142c28487770e6e 0xea419b805f0196 0x2a437d80a90202 0x129405586aa894b)) (q (w 0x22a2055c0a90e22 0xcc1a886690972 0x20da019c0a90156 0x842054c989117e) (w 0x76414240ab824a 0x16407e8738824b 0x7661c0880480b3 0x77c252c94f0abd))) (q (q (w 0x404455828503ba 0x153e4fb880e896b 0x67a019c0070065 0x115a2b0c27511f2) (w 0x3414845a5802e 0x13222d7c013002e 0x97c107447b88f6 0x8fe11f80c48b6b)) (q (w 0x8f22f4c25f12fd 0xf4208cc11b0232 0x4640b1411b8d0a 0x1740444163891e) (w 0x37c02ec0d101d2 0xeec03d80f881d3 0x19ee1b783e2891f 0x67a342c78506a9)))) (q (q (q (w 0x41c02e4687839e 0x29c4e7405d80d2 0x84c0d182888df3 0x42c4ec473984ca) (w 0x1dce08086788edb 0x13940ab478584ba 0x136052804c82af 0x222272c1051309)) (q (w 0x49c1f847a380ee 0x17f629b85fc87e3 0x83a3bdc77b04ed 0x14243da87370ea2) (w 0x8e23a8c0c50a16 0xd523f5c4770906 0x1e6c06547ef88da 0x7b60a581ec8f37))) (q (q (w 0x1582175c2eb051d 0x724283480593fa 0x204e0ee8286901f 0x20e20f2c1e5033d) (w 0x1fb4339482d855e 0x213e02a84288fdb 0x46e3ab87370235 0x26aa428c3590509)) (q (w 0x4241ef4875820e 0x20c602b883090ff 0x5fa19fc33f06ad 0x16d20bfc2af12e2) (w 0x23542b0435783e6 0x1f340bf456184ea 0x13e429d417f8e6e 0xfc4380453b83c6))))) (q (q (q (q (w 0x264423887ba87e3 0x1eee09382990b6b 0x4c00680170b1d 0x22864d086ba9133) (w 0x1992454c1070cc9 0x227448848ad8172 0x22a41f0489d917a 0x1c441b5832709ba)) (q (w 0x22f2454c6eb081a 0x1aea2edc61f0bb6 0x227412e885b04ce 0x176c450489d8e2a) (w 0x2ec0218373048a 0x109c210889d0b1e 0x176e38a836b1456 0x1aec26887591341))) (q (q (w 0x2ec0218373048a 0x108c21384210b1e 0x12841ec40439456 0x47c1fc82ff05fa) (w 0xbf612286bb0426 0xd841b9840b140d 0x13fc17e42ff86d6 0x1aec4d082670c4a)) (q (w 0x226415182ff048a 0x2e43448a010902 0x176c38080430cca 0x1244213842106d6) (w 0x103438840438e2a 0x1b3437580430547 0xe6444c40439152 0x249c44c42fd8726)))) (q (q (q (w 0xd8c500847d05ff 0x11f41a082fe86e7 0xaa402f854885ff 0xdcc04e82ff06be) (w 0xf74353831901f6 0xdac26c824707b2 0xbf4206871104de 0x1b3424888a90086)) (q (w 0xee433240438dd6 0x163a021c6eb0086 0x199217ec0b30176 0x9d4433813d1312) (w 0x22b434782a30626 0x90c40d82fc8547 0x231c44d891c85fb 0x282411e87090286))) (q (q (w 0x5c4353824305fa 0x124421182a30e02 0xa8e37586f703fa 0x24743ab838b1091) (w 0x1bdc15187150842 0x109421183fe8547 0xbfe1b8836085fb 0x1a9c3dd84150e01)) (w 0x1c4435d84250836 0x1b3402182a3081a 0x5260a281488087 0x151c4dd0df9)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,991319),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,15975186632399147565061),(21,633901773084911518939671339176),(25,2072663),(33,7181353014),(34,9076798002144061571207),(35,32040039493016630860300332),(36,59847953106111429574983815),(38,1261055727171272711),(40,1333091880732508167),(44,26391030710289),(46,68007944116079295816859781),(54,62871706577752443080212613),(63,549700692145365843807275499662),(64,557139212270719285252192338054),(66,102762089255492298718887940),(73,1333122118241820708),(74,68725785681975),(75,118209647992979),(84,549700692145365843807275499665),(85,1387137825644027909),(88,3173083187703512612868),(95,1117016417478754424),(107,547235391754325861582219911303),(115,62871189992352237745176712),(116,37388999907752435237147534172206727301),(118,8302030241950336450612),(119,1585335794821480480),(127,436900845464985608),(134,762603102947862041928107343876),(135,1477240606530576454),(136,9076766473643772076103),(137,4612235513113438994492),(138,66524144902182),(140,1107986675685154966),(141,124834577819939200553312288),(146,51681073471520),(151,10773132750418941878276),(152,10773348923201055662084),(153,10773348927599370608644),(156,1031427681043259561),(160,75264044833085625088704680),(164,262460819782225059435908317188),(169,886453927976558133305177079814),(170,9445872500154973225119),(171,6003845798770920023015486570676228),(177,8523224525002106986646),(178,8523224525002509566087),(179,549495785898303543),(180,1035923583082487942),(182,15975150614050240872489),(183,26391030824977),(184,1026920227353051177),(186,1711436586065633325),(188,10920963408737201324040),(189,9150598490336890331256),(191,1022569605905532865072076996612),(193,93096733982828800314474549),(194,98967388610612),(196,9150598493085333971064),(198,1477234008789229576),(199,1769972931565568044),(201,75264044810566526567694486),(202,4612235516962333753426),(204,21476384816),(206,21476286561),(207,102266259734690),(216,105015844151461),(218,828761849185280148),(219,335889),(220,1333157302144147492),(221,1067474069577007252),(222,10773348932546904498180),(227,1396146124410445839),(229,15680227885003563122702),(232,9076626847213997645974),(236,995351048825208840),(242,837766849014022289),(246,56630687752233),(253,32040039506533477794332678),(256,153935319138323),(257,3579082725450534387744),(259,9335160511064274591891),(261,11342266455),(262,1387164214124494893),(267,136349106503689),(276,11437445226701466550279),(279,1724939137335443543),(283,855785096552431766),(287,23689691158),(300,138555311210687),(301,9224227824150620029087),(311,1139547610023649464),(315,11363649245956354228265),(325,15302434948),(326,896305396087570564),(327,950348591616016516),(328,124804368744580),(331,107607384908447333017559072),(334,881501563282706316697627066372),(337,1157563659410440288),(338,13691822212),(339,131407076188334),(341,98965710602249),(344,1639370194458083389),(351,126457663250566),(352,1040432131384615062),(354,15237452002731642806327),(364,1567320846489067599),(365,1837526928123871308),(367,923326993851793540),(368,932334193106534532),(370,22818742364),(371,986377388634980484),(372,126457663250575),(373,65894242622850078675615876),(378,180326417072145),(382,196819762864198),(383,9150593988936689303702),(392,67103315980377507874783391),(393,1121500773102297238),(400,12987070831176427241489),(404,56631627538454),(415,188022797295635),(418,22817841234),(425,108202661326193491427246103),(427,20670013493),(428,1819512527668027438),(429,68727597736033),(430,569517405619501529370367164550),(432,999917878962077846),(435,1612349146651205702),(443,626473526762809314453939830934),(444,22817792091),(447,9224385468831423414426),(456,9076626847213997441172),(480,170428262178854),(499,25637642334),(500,15436906723),(502,1531279405287620645),(504,107602810147447198309589033),(507,2293777),(512,1612356293946564646),(521,13209264929289064030255),(526,180325276221481),(527,1711436585126060123),(532,224855966539780),(533,175930249846837),(534,1603336999258103813),(535,1720442134777831503),(538,6652892822303616835679901888675848),(539,1639370194458083372),(540,110025384225213620800815172),(551,1648378493358686254),(554,139100570427539),(555,86871217586308),(558,779215654939140231),(559,153937466810409),(560,136354810757222),(561,229254952878133),(569,229256563826741),(573,1153060608063275196),(575,76473745596118425104982184),(583,68009715161141307633746065),(591,68727597735989),(594,945823670625571699057339252780),(598,169328347815977),(602,945882908654869665530000080937),(603,138555311210682),(609,37783433323425291303231529),(611,102762605831893554693193732),(624,213856219611140),(625,238047019188260),(626,76472675441733133778714769),(627,121504424468540),(628,8301953676907440758934),(629,549492487162134560),(630,222652312633348),(631,3318039),(632,224851335888900),(633,7748447747163028619411),(634,1878069770264739893),(635,846777897297813668),(636,1751958533056086060),(637,68725651243061),(638,1139534412930908308),(639,3547445),(640,27716984926),(641,3350797),(642,207264250519590),(643,32039854985043497118449708),(646,3449113),(648,3514649),(649,3547417),(651,3252517),(652,37782842991578438326140972),(653,3350821),(654,824248351939559476),(655,3252519),(656,16710942820),(657,3350823),(658,32947139744644019507281964),(660,27716960366),(661,3481897),(662,3547433),(663,1751958535203831884),(664,1769972933713313868),(665,1783483730447679532),(666,1819512527466643500),(667,1842030525603495980),(668,37480611550193828399530060),(669,32038674262801896899411984),(672,3350833),(673,1824016129241759820),(674,3252551),(677,218254266122244),(678,77379554463065164230156433),(679,67102098400679855119319182),(680,187471430713385),(681,139104932700341),(683,549490835277103142),(684,1603350193599430733),(686,3547447),(687,37480611392548597437677612),(688,77380587498728999716429986),(690,14811038588914363713847305),(696,3547457),(697,3285319),(699,1333121018059104264),(700,3318097),(701,3318109),(704,454908646904995881),(705,3481929),(706,3514697),(708,3318111),(709,886432171481282684979665190950),(710,1783483732595425356),(711,80273342496875),(712,756685010740740136),(713,1026900988382969956),(715,102763269937208102918701134),(716,1134987379439861884),(719,1878069770264805436),(720,218256749289476),(722,8043708269821393158276),(724,186925366075460),(726,3449175),(727,124809201172684),(728,47832782790709),(730,454917442998018084),(731,609136020754357694537386868870),(732,963850593599782998),(734,1580821749363753036),(736,819735405523927094),(737,1035908187637710950),(743,3514721),(744,1008886589873487968),(746,810728206269186100),(748,1697916439925325892),(750,3481957),(753,195719848542244),(755,3449191),(756,14905446626656480796713),(763,1652879343401680972),(764,66524480405536),(766,33551602663459632861003820),(767,32038674249289996760563716),(768,1860053722890649650),(769,762603102947862041928107630598),(770,68915560935102388437680265),(773,563017031751532604),(774,9150301218121834332280),(778,1117012568181407864),(779,4026793992),(781,7674624745369370738828),(782,186925366157403),(784,99143944944950097314693188),(787,563003286044246048),(788,463926292795129878),(794,7932928714643804070023),(795,66524480446514),(799,25300533280),(805,1585320400517701664),(808,8120434696),(813,7932928714643804045462),(819,188023401308247),(822,11437481281888174137366),(824,1121500773102297223),(826,32040076400018327283007504),(827,4612122919274463854624),(828,8120664096),(829,77380403053827703919214752),(830,153934379614225),(832,66524144877606),(834,4501501001627026997318),(835,860289795288826018),(837,549499634591768614),(838,1837528577726980174),(840,846783026873813153361980653572),(841,229256563826765),(846,6789217068525546537093),(852,262474118076930293647676858374),(856,522466313918402277334697787524),(862,25993897608793307228454916),(865,609126650177158998776142250116),(871,180326282944580),(874,4361173682034490242070852326752391),(875,846777897163571333),(876,3911083585281550499844),(877,50582098542614),(878,50582098542600),(879,3579082718850914066440),(880,1116972980930379896),(881,27985150020),(886,1878069772278227021),(892,66526292402229),(897,1783494179029753934),(901,871547268379142867151990652960),(905,153937466695687),(907,123625283092460846325055492),(909,1540287703718486098),(910,1139547059999326328),(911,101167217877125),(912,9076653869361651949718),(913,846777897163497605),(914,25636610142),(915,463918595878076424),(916,779213455983067284),(917,186925231865924),(918,1711554783766782029),(919,25636356179),(920,3416421),(921,139104999973045),(922,169328817659957),(923,3383639),(924,1441321209106374688),(925,3383607),(926,2547993),(927,30240126795798),(928,3416445),(929,13135613059886421262413),(930,93098061459254595981475844),(931,2629913),(932,9445746396616224669841),(933,51682885238806),(934,210015110160455),(935,32988570320918),(936,3468379732013882802198),(937,170427993726998),(938,22817767511),(939,3383679),(941,3137657),(942,14094852772111974023247),(943,544988887534764064),(944,463918595878232086),(945,209460992016416),(946,1441184868859117585),(947,4612122917624860950560),(948,3579082725450534092808),(949,1724931989905735712),(950,1139534415682830481),(951,67076518019104),(952,229254953050189),(953,8120967228),(954,13135613059886018494500),(955,3416405),(956,2892117),(957,3726512548007385628713),(958,210015110414430),(959,3449173),(960,20736819208),(961,22817841239),(962,12684566625),(963,436899746759082016),(964,8120926276),(965,66524144902180),(966,2793593),(967,93098061459255695694430212),(968,25636610158),(969,3137857),(970,8120565792),(971,60479448154144),(972,67077591662624),(973,270245117116547080),(974,1112492474403037332),(975,544965795038437381),(976,169328482099236),(977,62870046294216368882516103),(978,27985223767),(979,616563056637840618469367021703),(980,1153058408301519029),(981,103366442524819),(982,229252738285621),(983,1139536064882180192),(984,140754468692149),(985,18857984032),(986,3416373),(987,140754468577468),(988,7674633752569565028488),(989,55531914305577),(990,1139511873076895892),(991,6789226074075533926550),(992,3514709),(993,1153060607593250925),(994,3449209),(995,25636380763),(996,9150409306713055330424),(997,1112492474403037348),(998,3383655),(999,1139540462862303411),(1000,123706333732904),(1001,25636356147),(1002,9076626847212990808115),(1003,22817570867),(1004,1153060609606820021),(1005,968375085894385718),(1006,68727597662268),(1007,32988906012704),(1008,32989040255008),(1009,208915598639164),(1010,208915598770236),(1011,4612100382582146220070),(1012,25637642463),(1013,950363987329343654),(1014,103366442377268),(1015,1540285504695230534),(1016,8389361717),(1017,33551602663466231273193518),(1018,3449161),(1019,436900846270414856),(1020,9335115471767049961634),(1021,123709890478204),(1022,9261373529272213880982),(1023,1031425482020004013),(1024,544991083940454441),(1025,9335065932173967360145),(1026,9445872497403442348194),(1027,1824016129711661132),(1028,139102919516319),(1029,13209264933140576002086),(1030,170427993727014),(1031,274854728576339464524724011047),(1032,1603340847750471748),(1033,175925014896672),(1034,3121495),(1035,3514711),(1036,1531274456344436807),(1037,1139511873076895877),(1038,208915598770268),(1039,153934379532295),(1040,22817824836),(1041,68725986746421),(1042,7674633752568625479820),(1043,180325276237865),(1044,22817841244),(1045,186923755470930),(1046,1477237308465381417),(1047,8389402677),(1048,180326685523973),(1049,180326685523976),(1050,1107989974287311011),(1051,549700692219197857197966221462),(1052,180324605132841),(1053,125356405727284),(1054,125356539945014),(1055,14020088513049064480837),(1056,197366028582950),(1057,1121496924677243028),(1058,13208332683068297371689),(1059,810740300292784168),(1061,103915996954786),(1062,77380587498732848476881044),(1063,1842020079101992969),(1064,14906410421715749683232),(1065,115461750888668854173417566),(1066,1531393202660483108),(1067,66525822763076),(1068,270246217567698966),(1069,1121499673590669445),(1070,210029538820164),(1071,1333121018595975206),(1072,8707709976289488437393),(1073,22079488068),(1074,139103590686901),(1075,1121499673590669476),(1076,11275468809),(1077,436899746758787080),(1078,569516195697485668369336287366),(1079,247718872373968904),(1080,680073782853107720),(1081,2793753),(1082,1139534415548506271),(1083,18790817824),(1084,1265559329550417942),(1085,188022998622278),(1086,238047824592932),(1087,77379554490089513994674321),(1088,1837526928593756238),(1089,68725651243040),(1090,1261038134985228295),(1091,216195324652552200),(1092,108211847827261846859669536),(1093,153934379614230),(1094,963862685744357416),(1095,7674638263316085088398),(1096,9076626847213795205143),(1097,1477231810236170308),(1098,162730942472230),(1099,53332488519721),(1103,9076811514592278274246),(1105,7010591510957521100935),(1106,9076694401758298259591),(1107,4095641104608263618604),(1109,21475631152),(1111,1531349229711802420),(1113,77379554463065167451390111),(1114,9445746394417134690464),(1115,229254953140306),(1116,8389599326),(1117,846777897163235461),(1118,23891632229),(1120,1783483733065326668),(1121,8449437547608159715461),(1122,1035947774888738918),(1124,8523251547150365401238),(1126,67102172214685994126139542),(1127,8301827554674377588872),(1128,8117414159882596286597),(1129,66525017374773),(1131,71939277558301698171330705),(1132,6494006103054195196039),(1134,1387164214124494853),(1135,186922480230409),(1136,138553766936645),(1137,125355601207437),(1138,7674633752569565028492),(1139,6510305312),(1140,544961945942654984),(1141,981897982156111924),(1142,20804198419),(1144,186923487027268),(1145,193520556793888),(1146,8389402711),(1147,12618969110135272038422),(1150,31133566403654604560826376),(1151,162730942472228),(1152,101167217795220),(1153,1585320401323024416),(1154,1720545485649223727),(1155,981897982156013608),(1156,180326685605929),(1158,3137817),(1159,1585335794821365792),(1160,208924121587772),(1161,8120967216),(1162,208915598639163),(1163,229256563884124),(1164,210014908588079),(1166,3129451),(1167,9150431836806961201300),(1168,4575283472122610548780),(1169,4575283473772683313201),(1170,1396172513025081391),(1172,1639378441399271473),(1173,8120508448),(1174,8120967209),(1175,1697913689065578537),(1176,9224480048822248685746),(1177,886453927976544622506294968343),(1178,193520556818524),(1179,1612345298024325127),(1180,153934379614213),(1181,544994935318528068),(1182,102762605831901251408805892),(1183,1612345298024915023),(1185,66522601144328),(1186,51509735027116656698627264127892078596),(1187,1603340847884836932),(1188,1603336998922854436),(1189,25636462686),(1190,188022327394323),(1191,25636356155),(1192,13134536697925876686916),(1193,8120434710),(1194,1612345298225651719),(1195,14094897806459651350560),(1196,1603338098971279396),(1197,1612345298024800335),(1198,15053020599039849799758),(1199,1026940575633997924),(1200,940944446718709452741915803692),(1201,1333121018260430853),(1203,3088713),(1204,14094897793815267631136),(1205,1585320401457242144),(1206,74356870862035935812698271),(1207,103912238424156),(1208,188023401275411),(1209,210014908981327),(1210,195720251220036),(1211,25636487227),(1212,7637744768021773295756),(1213,32947139744651717431099436),(1214,175930249535520),(1215,1819512527466668073),(1216,981902380337037398),(1217,228703116754952),(1219,3221561376),(1220,860288145685758111),(1221,436900847075794976),(1223,186923151482948),(1225,999917878961037335),(1226,7674638256168252850309),(1228,1153060608197230779),(1229,186923218518093),(1230,186923755470853),(1231,563016480049487932),(1232,1711436586065690677),(1233,544988887400448032),(1235,1139548160517742812),(1236,1153060609606852828),(1237,9335065932173363380383),(1238,1603411766250586180),(1240,52896666541324006669254792),(1241,815243901531111464),(1243,609136019573626447386241253544),(1244,4575283472122610548773),(1246,56631627497508),(1247,1031425481885761669),(1249,1603468391569203268),(1250,8188272750),(1251,8389599342),(1253,1540278906820018231),(1254,7010591510957722427527),(1256,233650919079944),(1257,18791276566),(1259,8302034753247350751377),(1261,68009715161149554038136982),(1262,66525151657992),(1264,237502900961340),(1265,197367035363369),(1267,9445746397715736666272),(1268,8191327264457945768071),(1269,169333179736117),(1270,25637412989),(1271,74357129229057803783684231),(1272,1153060607593439420),(1273,1130525566757953671),(1276,495449291633590304),(1277,923334691372802184),(1279,6936696432327499325573),(1280,9076798003793396162710),(1281,3911115110478472429574),(1282,7932955736241568268438),(1283,126457663250599),(1286,8264965591174996852832),(1287,3800276999705809043464),(1289,136904298913976),(1290,1540287703248683030),(1291,1878069772278186061),(1292,66523473682464),(1293,1153045214564819104),(1294,1711436586065559597),(1295,169328817692725),(1296,115465920231077999389818940),(1297,1585320401457225760),(1298,1008926177124515936),(1299,9335065933273747808416),(1302,1720550987703746607),(1303,1648378493358686257),(1305,102762605728309663215173636),(1306,115456216225864118448898092),(1307,10920927384338698674184),(1308,23018520584),(1310,115456917242671316058193964),(1311,123709890871443),(1312,10920936392637465042952),(1315,1126035161940901971),(1320,109409527963689),(1322,66526762164262),(1324,207263780880439),(1331,1842030525804879918),(1334,309517049676330112222100930606),(1335,208915598770267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676384,get4 s2676384 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676384 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fba1b9c2f9086d 0x1a2a1ccc95b060e 0x11e412d440d829e 0x116c1ec425b88ea) (w 0xe4e1c984b3098a 0xbc02b81f10d79 0x109e4a986510c6e 0x18ca0ebc1d704f9)) (q (w 0xcc359427d81fa 0x120614c894688b7 0x2042250c3b90cd1 0x1cc4266834d0862) (w 0xee422b45498eee 0x18ce01989808bb7 0x5521c9c3b30725 0xee405e46898772))) (q (q (w 0x11d43fe40bd86ca 0x32c00e834e8d17 0x17243bb85d30a26 0x9a413080468d1f) (w 0x32c017893c808f 0x1b6235ec99d018a 0xd3c1a5802f003a 0x29b23acc0c50196)) (q (w 0x167e3a0859f122a 0xd7a3adc75b1209 0x1d923f7c4790906 0x1614418476581fa) (w 0x1a623fec9330bd6 0xd12408c83b083a 0x224a424c7bb08da 0x16f41d8489385ee)))) (q (q (q (w 0x1f9244cc61d0b7b 0x1f9624a86090e82 0x226e4ad82ad0595 0x47408b843b07f1) (w 0x227619d834a823b 0x1fb41a5825d133d 0x22a605c84569143 0x22b624e89170c11)) (q (w 0xee42c548b18716 0x22822c5c09d08de 0x3f433e478d8f1a 0x2286003867e8cfb) (w 0x165a3e1c7c307dd 0x119c234837b127e 0x231e05c80a8917f 0x232e244836b06bd))) (q (q (w 0x216246ac3870981 0x16f242cc1f104ce 0xd1246dc375071e 0x117e19b845f10e6) (w 0x112439c0071301 0xf9444440458766 0x1ddc398877491df 0x15c027817e8eeb)) (q (w 0x23e61de8a0082ff 0x32602780350191 0x17e60d781a90bf1 0xd3412e846d0f85) (w 0x1f0e3bb87310f5a 0x23ee19384dd07b1 0x242e0d281a30425 0x245e1c5872d1345))))) (q (q (q (q (w 0xfda33bc3a90ced 0x105c41d491b8a26 0x24ce05c8656924f 0x202e2ae85e71015) (w 0x120447782971241 0x1f342e6857711e2 0x160c29687770e62 0xf942c3857f0afa)) (q (w 0x173621c8344852f 0x32c28587770e62 0x23c2477c5430be6 0xc7447788f30ef2) (w 0x40414b88110636 0x1ae435d883b00be 0x1adc20d8699081e 0x278c2014297882a))) (q (q (w 0xcb4475440387ca 0x13643444779864e 0x1ad4360865706d6 0xa5e360845b052e) (w 0x22d450d80ed07b9 0x3b632b83b9020e 0xb3a174c31505d1 0x14a42ce43158566)) (q (w 0x14a60fb814887bb 0x18b2344c8450db1 0x202e26886311016 0xf4a422c0cf01b9) (w 0x12441b4423f847e 0x13c2a548ef8172 0xdc4500493d80ae 0x250600386b2927f)))) (q (q (q (w 0x8a2376c4a90dd9 0x24cc1b04229926e 0x1cc18049338742 0x4cc14d834c92b7) (w 0x25964a78a348267 0xc6c165830d09a9 0x261625c89210756 0xc6c267830d0595)) (q (w 0xf2c4a1430d8756 0x41446343cb806e 0xeac18d83cc918f 0x17e450c83f4931b) (w 0x125430487310202 0x814059823c87eb 0x7dc40742058922 0xe944e382270456))) (q (q (w 0x173c49a45f98e4a 0x24d624a8611101f 0x75a4c8c06f12f1 0x3cc07c8317019e) (w 0x265e0d2828683af 0x1dc045499f8ee6 0xe6618283988117 0x1a1a08dc3a90235)) (q (w 0x32a0d9c2530366 0x138c30942538f3e 0x17c4ee44e3892e 0x1e7e003865c8d0f) (w 0x1afa0b2c0bb02c9 0xcc37749419282 0xa642ec849c9347 0xc3c1ba87f28bb3)))))) (q (q (q (q (q (w 0xa0c26984d1038a 0x181c3ab86130ae2 0x268417d84b91222 0x1d0413387e30952) (w 0x11ac34049a58c12 0x288417d85f68d03 0xdd425487dd097e 0x184c2b884a90982)) (q (w 0x181c3ab86090e82 0x271c45c830f092e 0x138419d83448bef 0x26be02780570a2a) (w 0x9a414181a9097d 0x2074179810e936b 0x161430487411126 0x3da087c4950c22))) (q (q (w 0x4242474893819e 0x1db61ce876c891f 0x1122b0c1170ac1 0x12444b640458682) (w 0x17f621185fc92db 0x1dd2054c1050151 0x7840b747758532 0x1660f0805882df)) (q (w 0xc5a0bfc05f02fd 0xdd426049bb864e 0xc9c4af49c18956 0xcc3734327865a) (w 0x1d2626e874892bf 0xe2c25489b512c1 0x18ac3a086310ae2 0x230449e80ca92c3)))) (q (q (q (w 0x192e18e864a9393 0x15c027820109e1 0x110c18042018196 0x2cc2db407580ea) (w 0x67a007c491001e 0x6cc0e781e91332 0x6ce26d833308ca 0x52202ac055018d)) (q (w 0x7e40fb846b136a 0x16de19988248887 0x16f2412c3b90cc5 0x41c331499986f2) (w 0x275601986e8939f 0xe741968a271189 0x142a462c9d51012 0x231433149d98f86))) (q (q (w 0x209426d839d07be 0x8aa412c9d5139e 0x1df2221c2270886 0xc52462c309060e) (w 0x226c2c686d9127a 0x82a18ac3390676 0x106c35649cf8e2a 0x102c22f870693bb)) (q (w 0x277e4ee81ed0e1e 0xee407d887106c1 0xc64154866b1166 0x23840a5841d0806) (w 0x103c20a870f0e0e 0x1bc41b589dd00be 0x16141e182a313be 0x8942c5866a90e3))))) (q (q (q (q (w 0x103c387814b0456 0xdac438855b0bd6 0x156e4ee89df0de2 0x160c416840f0e1d) (w 0x1c1c47087830b46 0x162e1b586f113ba 0x1c8433587ff1311 0x1c3c3938697013a)) (q (w 0xa5c122858b0812 0x17c2ad86d30916 0xdac378833713ba 0x17ae19b87608b17) (w 0x209c1bc83071405 0x1cdc2c1834d0e36 0x142c284850f0eee 0x20b2183c2af066e))) (q (q (w 0x7ea393c33710c6 0x1cdc3aa871b06ea 0xcdc2bf857d0eee 0x1d5416c832490c7) (w 0xcdc1aa85ab0eee 0xeb40fd4871855e 0x218c413887103f7 0x17ac05280a1055e)) (q (w 0x16ec1fb8727052a 0x1c9c14d84290b36 0x17ac05080a5060e 0x27741e187150e1e) (w 0xc1e205836b0de2 0xc1c38388e10b01 0xdac37883370b16 0x11bc43e430793ba)))) (q (q (q (w 0x49c42487bb0b4e 0xa5c15187a88817 0x156c36983c30816 0xa8e383830713ba) (w 0xa8a183c8a506b9 0x90c34e42a3882a 0x3441bf435d83fa 0x144c2e9811a86ff)) (q (w 0xea44b5411b8a12 0x1cdc46f887a8ab7 0x156c2e485c70eee 0x1c38c455b866e) (w 0x156c06545818546 0x46e2c086fd0236 0x1d2c2c083a90df9 0x156e2c086fd0202))) (q (q (w 0x1d5408d83831405 0x2942858777069a 0x40402f80cb0142 0x1bf419b87150ab6) (w 0x46e4e786ad0b02 0xd2c19c833b1405 0x7f432d455b869e 0x162e1f2893a8b03)) (q (w 0xd3c1a282f10629 0x1f342c287c11212 0xa641f285d70bbe 0xd1417d86d88b37) (w 0x1f8a2ddc299069e 0x8642a5825d0e06 0x188c06381ef0122 0x16743e085130c02))))))) (q (q (q (q (q (q (w 0x1bac2dd86d90b4e 0xd9a048c4a907ca 0x7be22482ad13c6 0x166c24085590121) (w 0x102c359805f0dd6 0x47c14c81ef07ca 0xacc1f28959085a 0x19a048c2991072)) (q (w 0x258c0b781a70a06 0x841c782db0a5a 0x1f04094834f0c3a 0x2442f085df0b36) (w 0xa644848839060a 0x1bac20786e900be 0x1a24058402186de 0xd14216833b126e))) (q (q (w 0x1cc434987cd018e 0x15fc2be85130eee 0x1ba41f280210b0e 0xdbc02f86eb081e) (w 0x8423f86f08043 0x102c359836f07d6 0xdbc251816b06da 0xe1c1c786748043)) (q (w 0xc1433e867480cf 0x1a4c2c2861d1212 0x1a1c30486110eee 0x2602048c299093a) (w 0xe6c1ca83e10776 0xccc377874909ba 0x3ec32080910cba 0x1bac01080cb0cfa)))) (q (q (q (w 0x1acc0b886e500be 0x2c628983eb0816 0x3ec320839d1005 0x17c01080cb0cfa) (w 0x102c35981710dca 0x2c4378851307d6 0x5be083865c8163 0xce4182831f0a71)) (q (w 0x160c1a289091072 0x1b74285850f0eee 0xf0c02f82990196 0x200a0d3c6eb01fa) (w 0xe740d386410216 0x5c437286f10042 0x8620586b307d6 0x78425d80370e9d))) (q (q (w 0x10b41f784f101fa 0x11b419d82db00ce 0xd3c30e830505e2 0x17844848839068a) (w 0x1bac05885870b4e 0xfac0b880210532 0x22aa010c40b0d66 0xe8c1d3854312fe)) (q (w 0x17241d480ee8163 0x17220d3c1010eee 0xd24177890f0dda 0x46c19b8101034e) (w 0x1aca0d3c6b308b6 0x245405841ef8eaa 0x15c42e4862301de 0x7bc2d387770f82))))) (q (q (q (q (w 0x1aec22d811b034e 0x32a058c6b30202 0x2c2077c0c5109e 0x40448740b18716) (w 0x7be1c0881c834f 0x3b2178c83b0e4d 0x652076c4dd06d6 0x23da0cac433071e)) (q (w 0x13a218fc73b0e6e 0x7a40f242dd85ba 0xd9e0f4899083cb 0x1ae40c282f10d31) (w 0x1aca0c2c415081e 0xa5a076c18501da 0x61607686b50716 0x1ad4392880f0c5d))) (q (q (w 0xe840c2829701da 0xaa42a8882a85e3 0xe8e1b18361066a 0x27405c8a0f0d5d) (w 0x17c41d86570746 0x1a640c284890202 0x3b435a82f10836 0x103c35c84150d6e)) (q (w 0x3b435a82970162 0xbc620d86988163 0x1d8c0ba40b18162 0x204a1d1c26903be) (w 0x192a1d3c7250f26 0x11fe50b83e18b92 0x1a4c274c20105b5 0x1344318862b0a26)))) (q (q (q (w 0x1ad408086bb0d5e 0x140e14b84a901da 0x13442a8c5f312c1 0xa5c25486bb100e) (w 0xa1a2acc0ed0d6a 0x7143d945879232 0x40435785030402 0x281a281c0ed0d6a)) (q (w 0x11f425b88ef05c6 0x20ac45383dc8b37 0x291c1c584a908fe 0x220c0d082610b36) (w 0x8ec11e898904f2 0xf761c584b90172 0x8021f0c69307c1 0x140c357859f0a16))) (q (q (w 0xe9416d83dd08ff 0xf8431383a10756 0xe2c41d836d0cae 0x40405886bb0ce6) (w 0xfa435b80ed0d6a 0xf7620786b9052e 0x225c34c824708fd 0x189c1d583a505b6)) (q (w 0xf740c2883b07c2 0x1ad408082970d76 0x80a123c6b701da 0xf3a101c31b055a) (w 0x160c2e488390222 0x2741a785a30eee 0x20ec17881010db6 0x120c07686b5030a)))))) (q (q (q (q (q (w 0x2c4076836d048e 0x229a088c4190163 0x1564441826104d2 0x1da418e8627074a) (w 0x404088869900be 0x103c35c80ed0d6a 0xa5c0c280b107d6 0x12f450e897a8223)) (q (w 0xd3c1d287c10c46 0x40418e82c30c4e 0x156a123c4a9055a 0xb0e0d385c90eee) (w 0x91e15682b3048e 0x17d416d843714dd 0xfac0c2824685e3 0x1aec14b80ed0d6a))) (q (q (w 0x103c35c80b10222 0x1acc25481668163 0x121c24486af0d72 0x1ad414b80b10916) (w 0x1bc30d40b181da 0x2c400386be81db 0x59e084808c8223 0x6161dc837106c9)) (q (w 0xc9214bc4090d6d 0x250c0bb83c90106 0x134c15c80370072 0x163429785450b2a) (w 0x242430e8839060a 0x184c296829900be 0x161430387570eee 0x182434984a90c22)))) (q (q (q (w 0x1afc1fd86bb0936 0xf2c41540378162 0x17cc2a284390572 0x1ddc47885430b1a) (w 0x18243b883050e62 0xdd426940398936 0xdb629c8083895e 0xdb42ec898f1241)) (q (w 0xc143b880390aee 0x20ec408805f1072 0x1ddc3ab8585006e 0x182430386110a5a) (w 0xa5c1f5849b0c26 0x1aec08884110d32 0xde05886bf07f6 0x15c4d7846d0539))) (q (q (w 0x184a01cc0cb068a 0x1afc088c4991236 0x1b447543cb8162 0xf2c31d848f0212) (w 0x56c0be81810baa 0x281411d8779049a 0x124424183430682 0x195c05889410172)) (q (w 0x4241fb863a80db 0xb7415f804101f2 0x184c289806d06d2 0x124435f80370932) (w 0x2c44a083b90172 0x105c34c406d8cae 0x1e5416781e11076 0x18442c280fd00b6))))) (q (q (q (q (w 0x5f605886bf0932 0x20c441989af0539 0x105c35b883b07ca 0x245429b418182d6) (w 0x2314225806705e2 0x10f40d986c1138e 0x1a1c41982ef1076 0x60434c805f104e)) (q (w 0xaa4153817d0c76 0x1ddc35d867306d2 0x1d5c30487410e62 0x126430885850c0e) (w 0x2c44a086bf0d72 0xc1a033c1a10d6a 0x6042418491049a 0xdc35c817d8552))) (q (q (w 0x22ba0d9c0b11282 0x59c31d42a7882e 0x50c44a81db03c2 0x21b4188803d007e) (w 0x6cc1538699049a 0x19c19a83410ef2 0xee4036827b1312 0x184c29686730d6a)) (q (w 0x161430487310eee 0x1afc01b84990c22 0x2c44a080b90922 0xe844b2403f8cae) (w 0x1d5c1b8864b06c6 0x40447983c30c0e 0x1afc24c86110b9e 0x5f449940678162)))) (q (q (q (w 0xdc4033864b12ca 0x1ddc33989890342 0x181c3ab86090e62 0x250405c84910b0a) (w 0x40447983c30cae 0x126430885cf007e 0x2c435f80370d72 0x934154818080db)) (q (w 0x120c4b2823b1266 0x6941b880670c96 0x1cc43bb89130ee6 0x161430387570c12) (w 0x195c4a080b90922 0xfc08088f30786 0x1ae424c86110b9e 0x1b405886bf006e))) (q (q (w 0x70c0e28404806f 0x19e29b82f0807f 0x17e2036c2950839 0xdc357858d0b42) (w 0x1afc35d8935074a 0xc7403641678162 0x25ec4ce816682fb 0x1aec49a83ab074a)) (q (w 0x59e05886bf0716 0xe2c3bb82f9069d 0x1ddc309855d02ce 0x12f40d786070eae) (w 0x18243a084a90982 0xe2c05886bf0932 0x5f447689c882cf 0x1abc35d8101096a)))))))) (q (q (q (q (q (q (q (w 0x144c2ae8571006e 0x161430387570c26 0x2c435f84990c22 0x59e35a81670d32) (w 0x60600e801f11d1 0x89411380350ab5 0x157435d834b08e2 0x263430487770c26)) (q (w 0x1ad424c86110b9e 0x2c435f80370d5e 0x12041fa89848367 0x105c35c86b71076) (w 0x1b041c183890822 0x181c3ab86090e62 0xe2c24a86110b0a 0x1afc35a81670366))) (q (q (w 0x24414b41678162 0x184c28983c30d76 0x1afc34c86b90932 0xd3a048c1670162) (w 0x13420d9c30906da 0x6cc182836d0e56 0x20ec40888330ee2 0x1ae404884090d6e)) (q (w 0x1ddc0b383c30d76 0x161430387570c12 0x2c435f84990c22 0x4ca048c69900be) (w 0x14cc28a85a1085a 0x11bc23881f709f2 0x89411581a303ba 0x2440a580931482)))) (q (q (q (w 0x157435786bb00be 0x1cc43bb86130a5a 0xdc34c84990c12 0x8aa048c0b10d7e) (w 0x15740a5892f1326 0xaac16941338c26 0x10c423283190666 0x59c35b883b0902)) (q (w 0x1cc435c8091082e 0x126430885850c12 0x18ea0d1c0b10d7e 0x76c0f5828701fa) (w 0x187417841b38122 0xa5e2e283b105ae 0x14dc0f182610505 0x112408882970a82))) (q (q (w 0x271c39289b50896 0x68c26d86c10952 0x5ac0b383c30d76 0x1ddc1a886b90122) (w 0x181c3ab86090e82 0x126430985710366 0x19b2088c0b10d7e 0x271c3098a590aba)) (q (w 0x116c05386c10932 0x1abc05886bf0d66 0x249c42e4037806e 0x182430387770eae) (w 0xdc08884470932 0x24405886bf0d72 0x4ba01bc0910822 0xbdc41f4091935e))))) (q (q (q (q (w 0x52c340880a8163 0x4be04f89448223 0x41407b80d511c9 0xc3c4bd416780f2) (w 0x189439284d11342 0x68e2a384ff0eae 0x6ce198843f0601 0x7e429442978516)) (q (w 0xa9e08d86f083f3 0xdfa155c14b0229 0x104c0e542dd876a 0x53e0e3844b029e) (w 0xd2a0e3c9030d79 0xec11b41cb8a32 0x1c37442f7807a 0xc1e019865c85f3))) (q (q (w 0xc2623284471389 0x1b9a1b1c0330dc9 0x204c428436d800e 0x13641b5839286ff) (w 0xf2e23589a08727 0xf8a151c2a30df9 0xe042a443dd865e 0xfd606586dd0a16)) (q (w 0xda1fdc2690a6d 0xf2c10741938326 0x104e20587068797 0x1bca0b8c171006d) (w 0xe5400644198816 0x99c09244398736 0x119608083a908b7 0x8aa0abc0c902ad)))) (q (q (q (w 0x5b223fc22703f2 0x1dec21b416d83e2 0x1fcc2f9818703ba 0xdd417d830f0a86) (w 0x244425f872509a2 0x5b431286310fc6 0x12e413381f10952 0x61e4b1814882db)) (q (w 0x14242ae80550885 0xc7c2d985670c32 0x110e19b80a71396 0xbaa23fc05508fd) (w 0x9840c342eb801a 0x843734187912a 0xf7608583dc8907 0x16f2243c32f13ad))) (q (q (w 0x34451244b5861e 0x140e349889889b3 0x23b444289390bfd 0x1574289897d1026) (w 0x1e942d545298ae2 0x151642580368a83 0x27e22a4c01305d5 0x1f7a226c31b089a)) (q (w 0x18944da455984be 0x1ed427f81a30ad2 0x99c39a838f070e 0x92401b41a38952) (w 0x19841dc86e68493 0x166e244889e8b2b 0x26521eec39b07b9 0x21a40c6459f83ca)))))) (q (q (q (q (q (w 0x1334356418d8c72 0x9741c084310976 0x1cc4231834f0902 0x95425b45d58eee) (w 0x12de45a890684ab 0x1a7a2fcc6d7006d 0xfb410845ff800e 0x184c27f846f08da)) (q (w 0x241a1f6c6090eee 0x25e40478331127e 0x1244463806f03d2 0x2742d081050d36) (w 0x314025805710d2 0xe841e1866f0196 0x230432a888d0926 0x265403240c58d4e))) (q (q (w 0xc7426345a1811a 0x20cc165804f0636 0x134a165c2991062 0x10243514601878a) (w 0x18243bb86a70596 0x127430885850552 0x312165c40f0d56 0x173c32586130a26)) (q (w 0x31624e86110202 0x12c082819d0119 0x184c2b882cb05d2 0x19541548585031a) (w 0x40406283d10632 0x32c24e86110b9e 0x127430985130202 0x6361db88fa818b)))) (q (q (q (w 0x144c3bb85cf038d 0x18c4315862f0aa2 0x9a413088a709a2 0xe2c08084a91106) (w 0xe2c31383a5100e 0x14442b7842a833b 0xba618980368597 0xb0a189c31d0f0d)) (q (w 0xb0e1c586a7009e 0x1fd416182470599 0xa54325831d0b96 0x103c35286a707c2) (w 0x91e35682d50716 0x1a9c207819d0d49 0x67608082470d5a 0x91e1be83bf120d))) (q (q (w 0xda161c2671105 0x9c401b42cd90b6 0x4ee09d803684e3 0xda09ac135006d) (w 0x87401b42198432 0xdf638f8036843b 0xda215c721006d 0x91401b421b8436)) (q (w 0x87e10f8036848b 0xda110c221006d 0x26c01b45518e46 0x26604c80368137) (w 0xda10ac215006d 0x90c01b4137826e 0x7f60fe80368487 0xda0ffc1ff006d))))) (q (q (q (q (w 0x4f401b426d84da 0x4fe09f8036827b 0xda126c2090499 0x9cc01b427584ea) (w 0x186e3de803684e7 0xda27bc4f7006d 0x824423462390ce 0x189640d80368413)) (q (w 0xda313c843006d 0x6d401b463b9176 0xe461c88036836b 0xda0e8c1d1006d) (w 0x25c01b46579186 0x18163028036812f 0xda32dc91f006d 0x154c01b41418282))) (q (q (w 0x19b642680368aa7 0xda339c7d9006d 0xac01b46718ce2 0x19f63d380368057) (w 0xda340c9b3006d 0x26fc01b46898ffe 0x13ce27980368d33 0xda34ec865006d)) (q (w 0x1f2c01b46af8f62 0xdde1bb80368d67 0xda35ac733006d 0x232401b44fd89fa) (w 0xb0616080368d6f 0xda35cc7ab006d 0x1e7401b41398272 0x1af648080368d77)))) (q (q (q (w 0xda22ac455006d 0x201401b45618ac2 0x1b063d480368d7f 0xda2c0c581006d) (w 0x1f5c46e403786ba 0x6c42a435d8542 0x28c40f401d803a 0x134425a87248daf)) (q (w 0x1d3416844b58952 0x2bc2dc46db918a 0x342d246ed816a 0x9841fd45a58026) (w 0x1ed43a083ca87f7 0x13b441884368797 0x13e429a841f0bde 0x5440fb810f114e))) (q (q (w 0x112c115822707fa 0x16143048741138e 0x184c2ae88ed0c22 0x126430387570e4a) (w 0x107e0838a1a821f 0x17e208dc0330235 0x13e60fe824304ea 0x168223cc4790439)) (q (w 0x4840bc47038666 0x268417d843682f3 0x100221bc2670982 0x1c7e405846b1082) (w 0x2562390c14b1015 0xa040b947238bba 0x4560e4811482e7 0x2392395c10907b5))))))) (q (q (q (q (q (q (w 0xe141e7473380e2 0x1f1c4bd4385874a 0xbd23a4c4bb131a 0x1aaa17ac49d12ce) (w 0x1f1424c874b882a 0x1d56199887e8e9f 0x1d3c31687250d59 0x97410782748ec7)) (q (w 0x83e267885308d6 0x288c107899f114d 0x172c2b5810111e6 0x1d3c316894f0876) (w 0x1aac24c861309fe 0x269a3b4c763082a 0x10ec3b486a107ce 0xf9e3a7862d0ec6))) (q (q (w 0x3923a7c0b70ca9 0x1a923b1c0690136 0x18e21f3c3e70812 0x15d4310476987ee) (w 0x166c02282be8ee7 0x662022c48906d6 0x100421d84cb0386 0x271c26886ad094e)) (q (w 0x181c2b887cd0eae 0x112c35584990c26 0x66620a84090d4a 0xd7a2cdc9970cf1) (w 0xf0c3558371018a 0xd7e1d0847d08ea 0x1aac1af87850995 0xd7e21d841507ce)))) (q (q (q (w 0xd7c350876d0ed1 0x184c28983e70742 0xd7e20a86ab092a 0x1ddc4568373069d) (w 0x28f21b9c4950c12 0x17d41b9838f06ea 0x1d5c130826907f6 0xdd625484950c0e)) (q (w 0x25da3b4c4a91369 0x1de64bd8525061e 0x27043ee838f0ed2 0xd7c35683750fca) (w 0x6642b887410eae 0x125430986090c0e 0xfac35384150d56 0x66620486a507ce))) (q (q (w 0xd7e48c81c30801 0x6663a581990bfd 0x11620782e30089 0xedc05b807d03ad) (w 0x196a0ebc3d507ae 0x1a042c8813f12de 0x241c32a809703ae 0x1ab4104839b072a)) (q (w 0x1a7c0cc8381073a 0x156a0ebc6ab000e 0x1a9c340802d805a 0xd0c059836885c7) (w 0xb42c843758922 0x25bc32d813f06ea 0x1a7c1db86a703ae 0x18243bb82e3000e))))) (q (q (q (q (w 0xc0c10486ab092a 0x1ab41cd8395120e 0xb60cc8381073a 0x4fc2c880970ca9) (w 0xaec0ebc96f0cb6 0xb8c003869f005a 0x1aac24a86090eee 0xe5448383030412)) (q (w 0xe041ce86ad0736 0x8240eb402d8332 0x75e35581990702 0x75c15d874f06c1) (w 0x18243bb82e3005a 0x1c34f83b7092a 0xe5448383030d56 0xe7435682090736))) (q (q (w 0xb620a81990702 0xd640680350ea5 0x173c08089170e91 0x18443bb87410eae) (w 0x12640d786090c0e 0xfac35387dd115a 0x67435581990702 0x75e01686a10972)) (q (w 0x75c08d82ff0d3d 0x6641c083cd0742 0x1aac24c86110b9e 0x1aac062802d0d42) (w 0x1a6c05c802d0d42 0xc0c353855b006a 0x1ab41cb839f120e 0x15740eb811b0d3e)))) (q (q (q (w 0x195430487770c26 0x1aac24c81990702 0x1a9c1e487588413 0x1ddc30985130606) (w 0xc5a1bac31d0c12 0x19541df807b018a 0x82418c83230c72 0x241c08d869f088e)) (q (w 0x1ab40cc8397073e 0xb435086ab03ae 0x11a440c83fe8413 0x1ddc1ba84cf08ce) (w 0x181c3ab87cd0c12 0x1a9c159855a862f 0xe5c1cf89070606 0x12641c086090eee))) (q (q (w 0xc42ad43198d56 0xc5c18c82d1080a 0x1ddc3e685850412 0x126430486070c22) (w 0x1a841c086a70d56 0x10243528303005a 0x6641cb839f120e 0xc620a81d70d5a)) (q (w 0x4fc10f80c50fdd 0x25c12389e90b22 0x46c34f83710caa 0x1ddc01882e304ea) (w 0x18442e7898d0c12 0xb435086ab0932 0xe5c1cf89070702 0x10540eb86ad0332)))))) (q (q (q (q (q (w 0xd3c1778758805b 0x316080899e8063 0x1aaa09fc5310ee5 0x1ab40ce838b0f12) (w 0x66601686a30532 0x129c23389ad0995 0x14bc2f785cc833b 0xe041c4819d061a)) (q (w 0xd3c12e88f10972 0x18820ebc7310eee 0xfbc2ba84670c02 0xe2449085310902) (w 0x8240ce830c8413 0x1cc425c86e30702 0x4fa104c77711e2 0xe2409fc30d0c02))) (q (q (w 0x12041f785d908ce 0x161430387570e62 0x18243bb88f10c22 0x6b41044247893a) (w 0x2524233813e8413 0x8241f989590eea 0x75c4698275048e 0x1cc43ab858511e2)) (q (w 0x182430386110eee 0xa641a886a7093a 0x4fe0cc802d0d46 0x20ac0ebc64b0629) (w 0x13341c08101133a 0x135c14c86a704ea 0x103c35283e50332 0xb4351813f0d56)))) (q (q (q (w 0x173c3e085d70f9a 0xf942da42098bbe 0xb4351840f0d4a 0x192c274869a848f) (w 0x82422081010282 0x226c478824704ea 0x144c3e687c10b9e 0xfcc2f085d70bbe)) (q (w 0xf940cc82990d4e 0x103c352802d0d46 0xb6a0a0c13f0d56 0x144c2e782010c96) (w 0xc4a104c5e10bbe 0x6b426689210702 0x239c10484810862 0x188c181869b0202))) (q (q (w 0x154c13a86af120e 0x135c25c82990d4e 0x1a9401686a30332 0x47c09f86ab081e) (w 0x23cc32589208413 0x4042e485e51112 0xb435183e50baa 0x103c35284d70972)) (q (w 0x4040eb834c848f 0x177c3e687c10b9e 0x4ac12384810bae 0x1a9c0a08209025a) (w 0x1a8c1f281990532 0x1aac20786a5005a 0x17541044141827e 0x5042bf873112b2))))) (q (q (q (q (w 0x1aac20784d70d4a 0x1a8c14c8199027e 0x1fc4356413f805a 0xedc47d8381073a) (w 0x1a84022836b120e 0xbec3714141827e 0x182401686a30532 0xbb40a086ab093a)) (q (w 0x18243bb87311386 0xa640a086ab093a 0x506176802d0d46 0x101c1b482310495) (w 0x11f44838453076e 0x11ec357802b0d7e 0xe7433982750552 0x1dc4356885709b6))) (q (q (w 0x1aac24e86090d26 0xa64337840f091a 0x4fc350802d0d46 0x47c27e402b85da) (w 0x1ddc35682e30eea 0x162c304843305f6 0xb43518299093a 0x66616a813f0d42)) (q (w 0xdac48387d11169 0x66435584dd008a 0x1a840a0802b0d4a 0x12da015c2ed027e) (w 0x13741dc8107083e 0x4fc350836b008a 0xce421a41418caa 0x226c01c834d0182)))) (q (q (q (w 0x6c18a403987ca 0xfdc01c834d018e 0x144c015813f0d4e 0x181c3e687770c26) (w 0x2564308858507ca 0xa6424e86090e62 0xb435181410d56 0xd7418a834c8073)) (q (w 0xac14c86a70072 0x13fc01686a307ca 0x1f3430487770c26 0x127430885850c0e) (w 0x20ca01cc1410d56 0xa74000801b0572 0xb6c298851b0aea 0x30623685e30672))) (q (q (w 0x50616983051065 0x3040a0801b0121 0x11b42f183ef035a 0x1a8c14c83510d4e) (w 0x1cc43bb802b005a 0x127430885850c12 0xe4352840f0d56 0x1ddc01686a3068a)) (q (w 0x103c355849d0c12 0x133200dc0390d4a 0x1a8a015c4db04ea 0x1274304802d08e6) (w 0xe4352840f0d56 0xe743e140918036 0x6c04886ad09b6 0x103c355849d0c12))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c14c80390d4a 0x6e09f86a1005a 0x1c5a01cc4bb069d 0x65416d85230ffa) (w 0x253425483ad075e 0x15044e58355142a 0xcdc08d86a7055e 0x1aac20786a507ca)) (q (w 0x1a8c00d869f000e 0xdec1d8401b805a 0x25d44a884c6805b 0xa641f6812d0dc6) (w 0x24630487310eee 0x134c1d08155060d 0x1cc414c839d033a 0x126c30387570c12))) (q (q (w 0x106c4af89a306de 0x1d52060c27509b6 0x106c4d1412d8742 0x1e8444d8090827f) (w 0x18442c284ff0532 0xf94309855d0452 0x24630387cd03e2 0x4fc1b680c10936)) (q (w 0x129c26d84c882ab 0xd4354811509a2 0x97412f839d101a 0x83430387570aba) (w 0x7c424d861309fe 0x5ac0aa86370dd6 0x30409f836d03e2 0xd6060813f0df2)))) (q (q (q (w 0xcc01a84830035 0xa6439185a2806b 0x13b41bf40c19052 0x17e437041159272) (w 0x1a543df85450d72 0x4fe12189cd03fa 0x4fc3e4809b006d 0x18c03086e0806f)) (q (w 0x9ec502413f8036 0xdca0aac0bb02c2 0x58625d83fb0bea 0x13820ccc4ab11a9) (w 0x1454113809f0146 0x184c2ae84ff0f1e 0x120a0ebc1f10932 0x82620d801b082a))) (q (q (w 0x6a106c41b0035 0xcb433d4229882e 0x12cc32e89ab1302 0xe7410484db1352) (w 0x161c1fd416f82de 0xc841c282db0cf2 0x184c2b884a90206 0x18442e786070eae)) (q (w 0x285c03341038932 0xefc1de8a2480cf 0x204c53382848463 0x3d403b860c848f) (w 0xc3c2fe40f581f2 0x11ac3e984d101f3 0x8e40ac8544853b 0xb5612181fd106a))))) (q (q (q (q (w 0x181c171c7570969 0x1f7424c8387071e 0xbee332866b000e 0x2e4181c1010cbd) (w 0x1904003864c861b 0xc5624583908627 0x12440e884db0ac1 0x13dc22b83070176)) (q (w 0x1fec22a862504ea 0x146417243078cd6 0xe84187844b06d2 0x22e44e389b5049e) (w 0x198c21581d104fe 0x7f40b280bb114a 0x184c2b884a90cca 0x126430487410eee))) (q (q (w 0x14b444a801a82cb 0x93e0a184990c26 0x115c04c834309e5 0x19742c0824f0aa2) (w 0x26c4ff424f800e 0x95c12780b308ae 0x197413e80fb04fe 0xbec140825d000e)) (q (w 0x93e18384b90786 0x115c034863b010d 0x7440ea81cf0166 0x3ec17d825d049e) (w 0x59425c827d0786 0x21e18380070cba 0x1f72127c1d30b6d 0x6c1c0811f02e6)))) (q (q (q (w 0x15142a887630442 0x115c04d8069049e 0x10ac11c80b30286 0x184c2968165010e) (w 0x7f400384990cba 0xc1c13e865301f6 0x21c248879e810f 0xa40748312810f)) (q (w 0x1c2dc80fd004a 0x124c07d80b5015e 0x23341d088b88053 0x139c01440e981f6) (w 0xa9c12e854501d2 0x186c35d84790d7a 0x1bb2014c491010e 0x1c2dc40e9800e))) (q (q (w 0x34c19787a282cb 0xf424780f10026 0x11dc23a82dd046a 0x1c241417380ee) (w 0x262422e86890036 0x3f41898173046e 0x26407481650022 0x3ec24880290136)) (q (w 0x372014c0870926 0x176034863b00ba 0x10ac02e88e50a89 0x26c1be80691312) (w 0xf43d140dd8cfe 0x1bc35c85b9007b 0x8f40e889890a8a 0x19fc06e86ed0856)))))) (q (q (q (q (q (w 0xc4c19981fd000e 0xa4043849301f6 0x47c27140dd81fa 0x23bc35884f70036) (w 0x26242a2837d0d86 0x160421581d10286 0x2e41dc80970232 0x7f4043802901ba)) (q (w 0x21e08086428053 0x4042e881e90da9 0x10ac4c4837d00de 0x124405c80970232) (w 0x21c18180fb03fa 0x1b9206ec02901fa 0x3740808173800e 0x6c446c40298052))) (q (q (w 0x151403785d10c46 0x262413c809b0132 0xba418a823d03a2 0x7f434186fb0916) (w 0xc0c01480fb0202 0x8e206ec0fd010e 0x26242a280251362 0x6d410d821d00d2)) (q (w 0x1bec506848b0136 0x21c06e81010d06 0x3ec0fe830301fa 0x1a42db40258052) (w 0x73438140dd80f2 0x6c603c80b502b2 0x195c03486050111 0x1f240bd80370136)))) (q (q (q (w 0x1fac23a848b05ba 0x9ec03c81b10472 0x26c02e408983fa 0x18cc12c89b680bb) (w 0x103c245841b090a 0xa3c16f82e10522 0x151402e87c905ce 0x2bc05a80b903fa)) (q (w 0x26dc03280e680bb 0x122c31180db0836 0x1a5428e8333081e 0x22402e800b022e) (w 0x6a02ec1fd016a 0x82c20786630ec2 0x115c05d865d066e 0x199404e82cd0d72))) (q (q (w 0x3ec012805d0cd2 0xec2d040898052 0x73c20d8333011a 0x1c0a01dc0fb03aa) (w 0x8e416a81cd03a6 0x2242a2803b0ce2 0x19a4245865303fa 0xa407d802500ba)) (q (w 0x191408f86288077 0x191c04d86570c4e 0x2bc20786410032 0x9f432680b9016a) (w 0x7f404e803b01fa 0xcdc4de403b8052 0x56c08f867d0c82 0x1a2400c86230c8a))))) (q (q (q (q (w 0x262404d80990a8a 0x191c08c823d03a2 0x103c24582e9062a 0x7f407e827d0c9a) (w 0x17601d80250052 0x5a40c988e30079 0x188c199841b082a 0x46411e81d10a8a)) (q (w 0x3ec0fe840f0916 0x22602e803b004a 0xbdc0c480710f45 0x1dc07689890152) (w 0x185206dc3330d2a 0x5a416e88e500e2 0x123c01b847508ee 0xccc21586b7046e))) (q (q (w 0x1ae4370403781b6 0x9ec4c4854506fa 0x19a434a80db006e 0x9401d805d0112) (w 0xec2012c0fb0052 0xcfc2a5402985ae 0xa341dc88ee806f 0x3431980170026)) (q (w 0x26ac23e84b3087e 0xe7407d86b50056 0xee1dc876c8057 0x4401980190cfe) (w 0x3f401580150016 0x29bc1c784b48057 0xbcc036405d903a 0x1b41bc84b480db)))) (q (q (q (w 0x1d5c2c284d300ba 0x181c30887770e82 0x1a5c25484990c12 0x23ba036c3510d2a) (w 0x226175800d051a 0x39425a825d1381 0xe6c16f809b00e6 0x37a039c72505da)) (q (w 0x20404d88c700de 0x2e41ca80d105ce 0x276a040c3b9012e 0x39e13885451312) (w 0x4664c489db106d 0x39c08c813b0cb5 0x20404482e10136 0xd4402183b900e6))) (q (q (w 0x1ce05c80970446 0xee403e82bb1375 0x1d414985a880fb 0x1d625a839b065a) (w 0xcd41a08a170a92 0xd4402183b911de 0x20625487770446 0x34400982ed00e9)) (q (w 0x1f4040804101e6 0x111c0398155106e 0x25c05c81fd138e 0x88c1a880430772) (w 0x1d8a020c7410eee 0x25e403b80650872 0x7a413880ed011e 0xee4463806f0666))))))) (q (q (q (q (q (q (w 0x181c3ab804080e7 0x1cc32784990c12 0x88c1a8804300da 0x3f412281010056) (w 0x94121801b01f6 0x10c03680730c9a 0x91407d822306a2 0x3f401282430036)) (q (w 0x1d8a020c02b0202 0x1b607a80a904e2 0x15143b1803d0dc1 0x1b40c4807111ca) (w 0x7f4120848f017e 0x2fc071403d8666 0x7a4076897901d6 0x9ec4c4854500de))) (q (q (w 0x23940cf406d8666 0x624076825b00e2 0x1f2407a8077007a 0x1b419987630dc2) (w 0x16dc0388188807b 0xccc2a2816700f2 0x1f24449859e80e7 0x2fc0c4848f00f6)) (q (w 0x38203ac3330736 0xf403ec0cd0132 0x1934036807300ea 0x3a403b80f0807b) (w 0x1b603e876302ca 0x1ce0b280d30115 0x1d605a848f0025 0x1cc072807102ca)))) (q (q (q (w 0x1b406880cf03ca 0x1b603e87630666 0x7a4072807301c5 0x1f4036898900de) (w 0x1212036c3330ec6 0x3c400b828f0466 0x1c400985af04aa 0x3741dd83b501aa)) (q (w 0x26240b380790b6e 0xccc0fe82710a8a 0x3dc11680f280e7 0x1d42cf828c80f3) (w 0x1e44c480cd019e 0x21cc03d89bb01da 0x271c39284470742 0xa9c24c86070eae))) (q (q (w 0x1cc03683950736 0x3f401e802b0666 0x10407d8025048a 0x3f401282450626) (w 0x228434a402b8082 0x9412280410056 0x1c43b182968057 0x231a01ec275073e)) (q (w 0xf41188a2506ce 0x165a01ec6831012 0xf420486f50892 0x1cbc25786fd0dee) (w 0x1ddc3ab84d509a6 0xd8c24e86090c0e 0x21c07d88b90dfa 0x91401586fb01fa))))) (q (q (q (q (w 0x139201ec101004a 0x25e410a8a25073e 0x110403781e9037e 0xd8c40488c70322) (w 0x1362020c68304ea 0xc2410a87290662 0x12a440e8431037e 0x7a4037897904e2)) (q (w 0xcc4076406d81f6 0x174406880770026 0x1b41c0876301c6 0x9c403781e912f2) (w 0x137c3418097118e 0x1bf424b86090e82 0x21c01e83a10082 0xac37d80fb01fa))) (q (q (w 0x5cc0808025048a 0x94122802b0df6 0x187425a402b8202 0x181c3ab87770cca) (w 0x125c3048693000e 0xbec2258160807b 0x19944e389b500ba 0x184c2b884a90972)) (q (w 0x181c3ab86090e82 0x10243318007092e 0x19a4080803d0cc2 0x960158025048a) (w 0xecc1db87b70b49 0x197401ec76d09b6 0x9433582750066 0x96015830304fa)))) (q (q (q (w 0x197a015c92b0035 0xcc0b8865d04de 0x91420d84150036 0x19a4012802a8083) (w 0x67a015c66b0082 0x4e409a83e9040e 0x744160827509ee 0x13e422b80b30686)) (q (w 0x124401582430c6a 0x19ac32980330cba 0x9fc41a402b83fa 0xce433a4041832e) (w 0xb3c18283f7069a 0x144c3bb8585083a 0xbb430986090c22 0x6c02f82a50936))) (q (q (w 0x163c20a86e1082e 0x17614583c30526 0x6a036c4150515 0x1744039c417125a) (w 0x1b4370828b00ba 0x6401d865280bb 0x102c0b885d1036e 0x16e402e811d0b26)) (q (w 0xee2cc801b0236 0xccc0f584310611 0x11a4236801907de 0x136c14c834507ee) (w 0x1cc43bb86130a26 0x4742c984990c12 0x16ec240406d80ba 0x170c1f2888900eb)))))) (q (q (q (q (q (w 0x194401780570822 0x1824398877712a6 0x18442e786070f9a 0x1b42e881010932) (w 0x4742c9803b0b1e 0x1a52017c59900ba 0xbe01d802f0836 0x105408f878b0dc1)) (q (w 0x174148843b07f2 0x144c04e89d28077 0x164a036c49d0c26 0x17042e1803b0122) (w 0x1b41b28491091a 0x18cc147828d093a 0xb8416f859905ce 0x124c1e18371005e))) (q (q (w 0x1b614c87c28077 0x1741ce81830b26 0x184c27f860909b6 0x166401d85d10936) (w 0x1854205820c8077 0xb8416f82e70076 0x185420a8593005e 0xb8416f82e70076)) (q (w 0x5c42e8403b805e 0x6c08d826f00f3 0xb7c17386330836 0x166401d802f05c2) (w 0xdac05e88ca80fb 0x1f412281710ba2 0xa34244841b0036 0x16641738633051e)))) (q (q (q (w 0x46c01782e105be 0x54017407d8076 0x20605c86ec805f 0x21a044c3b90461) (w 0xe6c243408781fa 0x3e1a1800e8117 0x1492048c00b0b3d 0x66c02040b58842)) (q (w 0x2f6225840c8083 0x25ea066c4230fe5 0x7141af40cf8842 0x35613383ca81a7) (w 0x6a06ec4a91459 0x4d400d40e183ce 0x396208801a81c7 0x6a073c1eb0035))) (q (q (w 0x18400d406380c6 0x3a609b801a80c3 0x6a075c2430035 0x57c00d40f182b2) (w 0x3de0ae801a81eb 0x6a08cc15b0035 0x5ac0b4401b8492 0x4d60b5824a823b)) (q (w 0x932032c16b00c9 0x248c1a7413782d6 0x1d6209cc7770b16 0xb1409c8347053e) (w 0xda424685c307ca 0x12c44a789730742 0x24144a9855f013a 0xa1c14288f3018a))))) (q (q (q (q (w 0x18cc147828d0202 0xbc16f82e105ce 0x163c01d85990b26 0x184c289855d0ae2) (w 0x181c3ab86090eee 0x1b8424c86110b9e 0x11d435a40c580fa 0xa3c146809d06d2)) (q (w 0x174401d84570772 0xb841738633018a 0x4e62cc802f05be 0x254c07e876d0031) (w 0x174422b83b90272 0xb841738633018a 0x1b842cc802f05be 0x23bc22b40c580fa))) (q (q (w 0xb841738633051a 0x1664017828f05be 0x1d5c3f480c50b82 0x124424284990c0e) (w 0xb7c17082e70c66 0xa4406285c103fa 0x166401d802f051e 0x24a01dc07d0dc2)) (q (w 0x184c29683f9023e 0x10242e182290936 0x17421d84150dc2 0x1f601d85990522) (w 0x1244040818511dd 0x105403e85c108ae 0xcc147828d0076 0xb7c17082e70c66)))) (q (q (q (w 0x4ca017c599005e 0x126c303875713da 0xd9201dc5c3005e 0xec2e084911152) (w 0xf7a01dc28f051a 0x424218845903de 0x47c00c83f90666 0x225404983b903c2)) (q (w 0xec02e829106e2 0x1d04309852d08ae 0x1b84017849b0c12 0x10242e1814b082a) (w 0x23ba01dc5c10452 0x181c3ab803b13da 0xbc147828d0936 0xee22b84150dc2))) (q (q (w 0x1f6a03ec267005d 0x124409b80410172 0x1f431b81f10b82 0x164c01d84150dc2) (w 0x1f611480418816 0xa64240803908c5 0xba01cc7310eee 0x1f603e8593093e)) (q (w 0x1f437080410419 0x1f607e82848083 0x99c02085b10b71 0x5fc4c14093805e) (w 0xa6401c82af0b3a 0x10542c9878307ca 0xbc20785c30126 0x59201cc0410b72)))))))) (q (q (q (q (q (q (w 0xe437040418082 0x224420140398082 0x10542c982990652 0x17040fe848b048a) (w 0x170c157803903da 0x106370820d081e 0x1b82049c20d0dc1 0x284c03c40c5882a)) (q (w 0x10401c85b9048a 0x1e637080c50126 0x3f400c854d08ad 0x17441b584dd01f6) (w 0x16e4062809302e2 0x6601c86e10082 0xdac04e85db06c1 0x174414c84030552))) (q (q (w 0xe402085b902e2 0x17040a580c50b26 0x1b8420785c300f2 0x17c00c886f0126) (w 0x24c03c85c10296 0x66370840f0b86 0x127400c40418ca2 0x1e5448c853a80f3)) (q (w 0x12a44be81750127 0x8a42c9802f0b1e 0x10402f805b0032 0x18243a086130ae2) (w 0x10603c86070eae 0x28c4cc838f0ab5 0x7dc0e4829c80f3 0x1e408782270456)))) (q (q (q (w 0x1c944e389b5061e 0x184c2ae85710952 0x1d5c30487410eee 0x942e084990c0e) (w 0xbc00c80390b1e 0x10602083c306a2 0x8a403cc35b0b25 0x6402085d1005e)) (q (w 0x5c43c6803a818b 0xe41c58351018a 0x6402085d1005e 0xfe421888b0818b) (w 0x3ac0b8803b022e 0xe4148805d018a 0x1042e8802f06a2 0x124c09a405d8032))) (q (q (w 0x71a02ec01900ba 0x17411485930202 0x184c289838b0b1e 0x18442e786090eee) (w 0x6402085d10932 0x1e42e8405d805e 0xbe01780190082 0x1fb412e81010c7d)) (q (w 0x126402e802f0076 0x6401c80410ba2 0x16e40038018805f 0x42c467402f805e) (w 0xee03480e70073 0x23a020c2ad00e9 0x17603580e100c6 0x1c22035c89d09d9))))) (q (q (q (q (w 0x6203ac711081e 0x11400b8013001a 0x137424989e7116a 0xdac0c6401986d6) (w 0x8e011806480f3 0x1412062c1f50421 0x1e82084c1330742 0x98c50f401f803e)) (q (w 0x43e1e0897e8217 0x84a08bc44b0f21 0x21e438941338f02 0x28f2052c0a5056e) (w 0x226c4dc41398952 0x4ee1f2848112b2 0xba0a8c1510ab5 0x3600b8013001a))) (q (q (w 0x11c419e80ab0d21 0x38c27b40138e36 0x46405d8580802f 0x9cc00b40bb81d6) (w 0x11bc3a2401781d6 0x56653382da82ab 0x4c609885170be1 0x1c3a097c739025d)) (q (w 0x4c421b415b904a 0x57603d800c8263 0x86201ac16f0069 0x384047415f83fe) (w 0x122047c10500de 0xaf407a8061016e 0x1e542f486788093 0x1460a6805081c3)))) (q (q (q (w 0x3d604d88d1043d 0x9d409e844510c1 0x182c0d784bc829b 0x59605a84bc82c3) (w 0x59e276809f13a5 0x7c4492812f13a5 0x2dc4f7412f8202 0x16e02d856482d3)) (q (w 0x94c39a825f025d 0x44017412f8202 0x382005c0150016 0x222c442809f09da) (w 0x13fc05585130202 0x460f8849b0c26 0x145c49e81bd0189 0x741d588c1098e))) (q (q (w 0xb245194015809e 0x23200ec3d10636 0x22f40eb408d82ba 0xd4421380150086) (w 0x18243bb873109fe 0x184c30885cf0c96 0x2ae3288057093a 0x13c055894b0039)) (q (w 0x1ddc325865100ae 0x173c30387570c12 0x23200ec49d0c22 0x32046c10513f6) (w 0x39c4fd808d0656 0x76080801c811b 0xefc03f40ab925a 0x2e4195807b01da)))))) (q (q (q (q (w 0x220203fc00b020a 0xeac1e380e1848e 0xf2412382da81db 0x15620aec3a5063a) (w 0xb1c01f416b83e6 0x141c28985e70196 0x135418d86310c5a 0x99445389f90f2e)) (q (w 0xfe080816b024a 0xd64100873d1249 0x1f841d588071102 0xe241c18101007e) (w 0x13fc39c412583e2 0x414046417b8ae2 0x1fda0c1c04b02ff 0x14cc403831b127a))) (q (q (w 0x99408083590a0e 0x143c15c89d0830b 0x280c1008575127a 0xe0c44085310b1a) (w 0xeac226418d8712 0xe0c0928185031a 0x5ac0f887df0712 0x40439f80a3013e)) (q (w 0x496106871106a2 0x1b420b5c8090cd1 0x1932092c20d024a 0x60e1fb80cb0306) (w 0x15a423182290e09 0x541684185850a 0xaa43da87770b06 0x60c1b0850b0a1e)))) (q (w 0xe841e286690172 0x1c3200ac7110712 0x5401f818d81ca 0x8343888125030a) (w 0x8340b583830712 0x5610683c306e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,991319),(5,163),(6,14631420108),(7,8486502191234995904659),(8,4464589500728218132521),(9,56830744064437499917863764471274971177),(10,626462644068862183402092429344),(11,1139511322648936488),(12,1121520017173307552),(13,136901613223976),(14,968340446848131112),(15,1387146622072692741),(16,117654522871849),(17,81922811281449),(18,12281348129),(20,12913153249393488019533),(21,100615918157876),(22,12913274847133786882126),(23,9798992004),(24,102769025321356900671537184),(25,2072663),(26,1139534415144861751),(27,14648255077280829718532),(28,1013406682913538184),(29,1013389639879270440),(30,9335065929423309226129),(32,881516070577031669126172557316),(33,7181353014),(34,136904298946775),(35,37782843000590586591289390),(36,8523364123394603802664),(38,1261055727171272711),(40,1333122117772058631),(42,153934379532293),(44,2751643665),(45,1807988108998335414281),(46,7674624745369370665000),(48,79723788034088),(49,79723788017704),(50,75325540171817),(51,567654128889528430427140149752503820730412),(53,1824144772235837444),(54,15385737618081358585909),(57,15368921185),(58,8053940326),(60,1121520017039089871),(62,21475328017),(63,968387731620356241),(64,824246153117728854),(65,25636347995),(66,102762089255492298718887940),(67,15033565217),(68,1004420928095117408),(69,1013431976446238865),(70,8043501079498650091560),(71,7674624744819614875688),(72,7674683292164526555269),(73,7748182562538440749054054665289744),(74,68725785681975),(75,118208171499572),(76,10000425012),(77,10000310324),(82,463918595878232071),(84,67102135271651103913197713),(85,118205620953141),(88,1711436586065436741),(90,4021840609816753848364),(93,968374534258720808),(94,549495786166476847),(95,1117016417478754424),(96,56631627579428),(98,169328347742227),(100,153934245396487),(102,4095636601008770613294),(103,4021840617514677665836),(105,1720571877149515823),(106,229256563884085),(107,547235391754325861582219911303),(109,41210631867110462402804975848762957944),(110,1720550987905073199),(112,792313665255950391558078275616),(113,95118829191208),(114,1892392),(115,11879456808),(116,90718635196456),(117,101717106917416),(118,96717976715815357300252713),(119,1842126185061228576),(120,100617059360808),(122,8117414167029421744180),(123,127005875298344),(124,4095636603756207259692),(127,436900845464985608),(129,4612231012262926204945),(132,113949228460449190667165734),(133,169333179768885),(134,762603102947862041928107343876),(135,122112945239815046927032358),(136,544996034964021289),(137,4612235513113438994492),(138,792366253860964856926480515078),(139,210015110357039),(140,100616522227752),(141,1015895),(142,1035923583015108649),(150,9445746396612399341663),(151,53175408141029460405740483468774006837),(152,7707625171273383191944584199708676),(153,270245117116465160),(154,136351858475049),(155,136351857418281),(156,115457027923135758315503660),(157,7261984150551761667385009428332612),(158,125905692565556),(159,9150242665829321605160),(160,1477236208416882696),(164,262460819782225059435908317188),(166,9335083922380335226932),(167,128461577598983638876569647),(168,102762605840908450663948327),(169,886453927976558133305177079814),(170,93098061459279884950241284),(171,402940847483183102285829031993510476185604),(172,32039854985043497319833646),(173,126458937704550),(174,792313665255959400408278278185),(175,846779546632224820),(176,14020088513051010760749),(177,8523224525002106986646),(178,7707625171273383367602563061235756),(179,14943123760930405531652),(180,74357129229057803783757959),(182,563006032205750313),(183,1139536614907363414),(184,1026874047126208553),(185,123159664599136),(186,1711436586065633325),(188,10920963413135516311560),(189,238047824551968),(190,180326417145897),(191,981872139673075752),(192,544973491284549637),(193,84633957939956740161601568),(195,49183971407716159712440243665362034706),(196,9150598493085333971064),(198,136347495743528),(199,1769972931565568044),(202,563017030409273421),(204,208915598630972),(206,107603732989098573951705156),(209,4612163454969712140341),(211,193522435891280),(217,9335043405928150999180),(219,335889),(220,1333157302144147492),(221,1067474069577007252),(229,841837009557000625773829537836),(236,995351048825208840),(242,102266460979345),(246,56630687752233),(252,32038563591343554183880708),(253,3911137633424411607046),(254,12282388532),(256,224868918812704),(257,3800466178930859606048),(258,968375087236694163),(260,16711860310),(262,2039848),(263,115463780107086954129899614),(267,136349106503689),(268,846777896962129972),(270,828760198978109492),(271,846774597487591476),(272,846777896022474804),(276,1876008),(279,1724939137335443543),(283,855785096552431766),(287,436899746758787094),(290,136901614297140),(310,12685107252),(312,12684992564),(314,16980090932),(315,11363649245956354228265),(318,10604380193),(325,15302434948),(337,138555176222816),(339,16913186940),(341,544992183452082217),(344,1639370194458083389),(351,126457663250566),(353,68725651185696),(357,154489773105205),(364,1567320846489067599),(365,1837526928123871308),(369,124826203038663232776224844),(376,1010273924621897149057988132908),(378,66526963597329),(380,126458199482470),(382,196819762864198),(383,9150593988936689303702),(390,1008924526313136161),(392,67103315980377507874783391),(399,1860034479557894166),(403,1026944424730042468),(404,56631627538454),(418,22817841234),(425,108202661326193491427246103),(427,20670013493),(428,1819512527668027438),(429,68727597736033),(432,999917878962077846),(433,139103255052384),(443,626473526762809309505466318900),(446,101166680678452),(457,1139547610023682263),(460,13209409044479287631951),(465,4612235513110284541984),(467,563001633622269984),(494,1153045214162165905),(496,563005485268705312),(504,107602810147447198309589033),(506,77380587354569824060833800),(507,2293777),(509,1842040974185308206),(513,3800484181234002763814),(517,6778429481),(521,1135032458744864809),(524,1026943866785669161),(526,180325276221481),(527,1153045214564819103),(532,224855966539780),(533,9076653869361651695668),(534,1603336999258103813),(535,1720442134777831503),(545,4612163447821343055913),(551,1648378493358686254),(554,139100570148916),(557,68725785403424),(559,55531176124457),(560,136354810757222),(561,229254952878133),(562,68725987008565),(575,93702081674226838412795926),(576,195720318345317),(592,1117016417613045880),(594,945823670625571699057339252780),(598,169328347815977),(602,115457027936649856672251980),(609,37783433323425291303231529),(628,84628718488134521171927072),(629,549492487162134560),(631,3318039),(632,224851335888900),(634,1878069770264739893),(637,68725651243061),(639,3547445),(640,27716984926),(641,8458606641732303652990068623851598),(643,32039854985043497118449708),(646,3449113),(648,3514649),(649,3547417),(651,3252517),(652,37782842991578438326140972),(655,3252519),(656,16710942820),(660,130870832136713835574009888),(661,3481897),(662,3547433),(665,1783483730447679532),(666,1819512527466643500),(667,1842030525603495980),(668,37480611550193828399530060),(673,1824016129241759820),(674,103915527094324),(677,218254266122244),(679,67102098400679855119319182),(681,139104932700212),(683,549490835277103142),(685,1531282153596895238),(686,3547447),(687,37480611392548597437677612),(696,3547457),(697,3285319),(699,1333121018059104264),(700,3318097),(701,3318109),(705,3481929),(706,3514697),(708,3318111),(714,1026944425064693846),(717,175929980985376),(726,3449175),(728,47832782790709),(734,32040076422541273759072332),(743,3514721),(750,3481957),(757,56630687637526),(763,563016480989167676),(764,846777896961876020),(766,4095636594410358423596),(769,762603102947862041928107630598),(778,1117012568181407864),(779,4026793992),(782,186925366157403),(784,99143944944950097314693188),(786,1139511873076502580),(795,66524480446514),(805,193520556679200),(808,8120434696),(819,188023401308247),(822,77380587498732847335899188),(826,32040076400018327283007504),(827,4612122918174616682528),(834,4501501001627026997318),(835,66525151658025),(837,1130522268155822230),(838,1837528577726980174),(839,194069976580101),(841,229256563826765),(844,1031425481684066356),(846,139103590686772),(855,140754468692020),(857,1112492474402897972),(861,1112492474402766900),(864,1153058408301518900),(871,180326282944580),(875,153935319212039),(876,3911083585281550499844),(877,1720555385951739912),(878,50582098542600),(879,3579082718850914066440),(881,27985150020),(901,871547268379142867151990652960),(909,1540287703718486098),(910,1139547059999326328),(911,60480052191270),(912,549499634591391785),(914,25636610142),(915,56630687858729),(917,68010268698602297355395217),(918,1711554783766782029),(919,25636356179),(920,3416421),(921,7674768868804790575249),(922,169328817659957),(923,3383639),(924,1441321209106374688),(925,3383607),(928,3416445),(929,13135613059886421262413),(930,93098061459254595981475844),(931,2629913),(934,210015110160455),(936,3468379732013882802198),(939,3383679),(941,1396182408629723183),(942,14094852772111974023247),(943,544988887534764064),(946,175925887311889),(947,4612122917624860950560),(949,1724931989905735712),(950,139103322226833),(951,67076518019104),(952,229254953050189),(954,229254953140260),(955,3416405),(956,7748150371563726311341640764473388),(958,210015110414430),(959,3449173),(963,436899746759082016),(968,25636610158),(972,67077591662624),(973,270245117116547080),(976,169328482099236),(982,229252738285621),(983,1139536064882180192),(986,3416373),(987,140754468577468),(988,7674633752569565028488),(995,25636380763),(996,9150409306713055330424),(998,3383655),(999,1139540462862303411),(1002,9076626847212990808115),(1009,208915598639164),(1010,68727597793340),(1011,4612100382582146220070),(1015,999917878962077875),(1016,8389361717),(1018,3449161),(1020,9335115471767049961634),(1024,544991083940454441),(1027,1824016129711661132),(1028,139102919516319),(1030,170427993727014),(1033,175925014896672),(1034,3121495),(1035,3514711),(1038,208915598770268),(1040,22817824836),(1041,68725986746421),(1043,180325276237865),(1044,22817841244),(1046,1477237308465381417),(1047,8389402677),(1051,549700692219197857197966221462),(1054,125356539945014),(1058,6936818032816711434380),(1068,562980193548107798),(1071,1333121018595975206),(1072,8707709976289488437393),(1077,436899746758787080),(1079,247718872373968904),(1082,1139534415548506271),(1083,18790817824),(1088,1837526928593756238),(1089,68725651243040),(1090,1261038134985228295),(1091,216195324652552200),(1092,108211847827261846859669536),(1095,7674638263316085088398),(1098,162730942472230),(1102,22817767443),(1105,7010591510957521100935),(1107,4095641104608263618604),(1113,77379554463065167451390111),(1114,9445746394417134690464),(1115,229254953140306),(1116,8389599326),(1119,886467831398346051622787612767),(1120,1783483733065326668),(1123,67103315912816914985115793),(1126,67102172214685994126139542),(1131,71939277558301698171330705),(1133,37782843005098585406226510),(1138,7674633752569565028492),(1139,6510305312),(1142,20804198419),(1145,193520556793888),(1146,8389402711),(1148,9076784491345179041942),(1150,31133566403654604560826376),(1151,162730942472228),(1156,180326685605929),(1157,169328347848749),(1158,3137817),(1161,8120967216),(1162,208915598639163),(1164,210014908588079),(1166,3129451),(1172,1639378441399271473),(1173,8120508448),(1174,8120967209),(1175,1697913689065578537),(1176,9224480048822248685746),(1179,1612345298024325127),(1180,153934379614213),(1182,26642366473),(1186,51509735027116656698627264127892078596),(1187,1603340847884836932),(1189,25636462686),(1191,25636356155),(1193,8120434710),(1194,1612345298225651719),(1195,14094897806459651350560),(1197,8707854109071898083461),(1198,15053020599039849799758),(1204,14094897793815267631136),(1206,7932955736241568268447),(1208,188023401275411),(1211,25636487227),(1214,175930249535520),(1215,1819512527466668073),(1219,3221561376),(1220,860288145685758111),(1221,436900847075794976),(1222,193520556802127),(1223,186923151482948),(1228,102762605809384903076855884),(1229,186923218518093),(1233,139104865665144),(1234,207266331279413),(1236,1153060609606852828),(1242,1711543788650840109),(1251,8389599342),(1258,139103657705574),(1260,84936484700425097595879477),(1264,237502900961340),(1269,169333179736117),(1272,1153060607593439420),(1273,1130525566757953671),(1276,495449291633590304),(1289,136904298913976),(1291,1878069772278186061),(1294,1711436586065559597),(1299,9335065933273747808416),(1303,1648378493358686257),(1307,10920927384338698674184),(1308,23018520584),(1311,123709890871443),(1320,109409527963689),(1322,66526762164262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676384 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xeac18d844913f1 0x18c44b48888807f 0x52092c5d30bda 0x1cbc1a240158202) (w 0x1c620b5c7770eae 0x5610680150716 0x1c3420584090e09 0x3b41074185802a)) (q (w 0x10ec1ab84ad114e 0x1c143da87570ade 0x102c28585090a22 0x404388838110ee) (w 0x1c640c283890706 0x1482076c0150716 0x61607680150816 0x382064c0c90229))) (q (q (w 0x1444289856f024a 0x1c0408088770202 0x3b40c2840b082a 0x105420c4015802a) (w 0x1eb428540e1841a 0xafc345809d0186 0xc04149828b0012 0xf8c02f80fb01b2)) (q (w 0x1edc19684c504ba 0xe4c106800d087e 0x38420a836b00f2 0xe04004c40f09ae) (w 0x1d1c3b240c3802a 0xa6c09840d987ee 0x4562b7873901db 0x4964f582e30a8d)))) (q (q (q (w 0x116a070c01501c1 0xf641f183a101f6 0x1374022800d065a 0xa8c070836b00f2) (w 0x30e00a83810186 0x41c20f8a270019 0x19a4070c4db0772 0x102c38289a90966)) (q (w 0x12843b6413189b6 0xa644ec83f70c9a 0x136c09882290e0a 0x5437d83810263) (w 0xafc18841858186 0x233406d807f023a 0x102408383b90172 0x1c140d1864d0da2))) (q (q (w 0x5437d840b01b2 0x61438c82670e22 0x30c33480c3026e 0x64e030802e8323) (w 0x231c007808f00ba 0x492007c00b00fe 0x3a02ec38f070e 0x3e08383b90666)) (q (w 0x1d043d684630229 0x1e6c28585110f6a 0x193410b80fd07ee 0x174368411584ce) (w 0x4543888351001e 0x12a40c880150df6 0x39406181850e32 0x3e06186690322))))) (q (q (q (q (w 0x5618d876b085d 0x21aa02ec1190479 0x30e32682170646 0x172434787770109) (w 0x70c18e8158810b 0xa1414383d3131a 0x15bc2e9880d0f8e 0x1444289873b0eae)) (q (w 0x60a08ac1010a12 0x3c08a86691012 0x20bc38c81010e22 0xa4c0d941258df6) (w 0x185402580710dba 0x41403f808d0e3a 0x1c6433480b911f2 0x3c1b8882f0186))) (q (q (w 0x1b4424886fb0202 0xc6c0ae408d824a 0x144c2b785d307a6 0x30e4c580cb0a22) (w 0x23e4006412580be 0x4920acc49100fe 0x1bec00781010e22 0x2c2a2408d811a)) (q (w 0x57600587f8824b 0x26220c1c00b06ed 0x2c41b41858016 0x2a600580a88323) (w 0x7920cbc00b118d 0xee40cb400b8016 0x67e3f887188337 0x67c046839d0261)))) (q (q (q (w 0x1c2c4a3408d801e 0x80c2ee85c9063a 0x4ac2d187770f0e 0x30606088290532) (w 0x4ae406803f02a1 0x4ac065804f0109 0x17242ae85130eee 0x40411f83d30ba6)) (q (w 0x51c0698176810b 0x4c63f882a28257 0x156a0a3c8230e1d 0x8044ae41518b4e) (w 0x45404288e7007e 0x30a01fc1010e2a 0x10c042c05f0202 0x1c2406087008187))) (q (q (w 0xb0c01f81468183 0x304042403f8202 0x404046840f001e 0x23410684150972) (w 0x21401f80c2810b 0x234106840f06a2 0x1ebc004403f801e 0x4c410684150816)) (q (w 0x26007808d007e 0x1bba007c82f0e1d 0x1caa01fc0090236 0x18c01740858312) (w 0x15c16580ca811b 0xe3416d87510852 0x12a41d48677002a 0x85a00ac2670202)))))) (q (q (q (q (q (w 0x5fa060c04b02fe 0x1d9c00a40c3827e 0xcc2328718802b 0x45637d80090dde) (w 0x1bbc36880a710b1 0x14da098c03f0012 0x374144868d0352 0x15bc3f184bf12fa)) (q (w 0x142428887410eae 0x12a41d780cb0a16 0x99c00486ef0e22 0x1f240c84147807e) (w 0xccc0bbc08f0f72 0x51c02582170076 0x45408383a10262 0x64613385b08263))) (q (q (w 0x1a340d680dd0a6d 0x3543ab856f0216 0x142428887b509ea 0x99c06381330a16) (w 0x28fc1b783da8217 0x23c447813f00f6 0x42c04e81338152 0x1c441d781910da2)) (q (w 0xe8401f80090dde 0x39c08a8333020e 0x67e09880fd0c9a 0x12c368803b02ed) (w 0x1934199819f0322 0x1bbc083813101fa 0xe8401f81150012 0x7b40b641318cd2)))) (q (q (q (w 0x3444ad861482db 0x1940dd80df004e 0x1ec01c80bf0046 0x8e0f4888f00de) (w 0x42c04e80a901b6 0x1934199816d0da2 0xebc083814701fa 0x45400486ef0e22)) (q (w 0x4dc02f83a1007e 0x116c013c6690262 0x4fc01d4039807e 0x4ca032c0af0f92) (w 0x6b4076406f820e 0x3543d684630426 0x2be13387b50e82 0x1d74066c0cd0ef9))) (q (q (w 0x16ac31580dd0e36 0xcdc1c380af0ad2 0x1bc0c482ed0fe2 0x193419980e700ca) (w 0x254368803901fa 0x99c00486ef0952 0x19a408a8027007e 0x1be28085088073)) (q (w 0x8e19981070045 0x8dc0c487330239 0x8c0c280a902c6 0x8e199810701b6) (w 0x8c04e806f018d 0x1b4422d80fd0c9a 0x2437780950cd2 0x4dc013803f022a))))) (q (q (q (q (w 0xed405440238072 0x1b440bf808f00ca 0x2437780950cd2 0x17c0258027007e) (w 0x45401182170666 0x9e08c82368047 0x822007c00f0de9 0x64a01cc0230012)) (q (w 0x834011403f80c6 0x46c15780148097 0x1094117894a802b 0xea400a80658846) (w 0x37430140158202 0x13fc06a862f02f2 0x16ac40b85710a5a 0x3a037c2670b66))) (q (q (w 0x103c004801513aa 0x261e180390046 0x12c20585210045 0x7ec037871a801f) (w 0x4b200ac3370236 0x1994032864909ba 0x29405080150dee 0xe0400785eb0e4e)) (q (w 0xcdc13380d909f6 0xe4011805f0236 0x1a12004c0090096 0x3e1d78449056a) (w 0x2200ac0b905fd 0x24ac00440238156 0x244d2849a8073 0x1961df81688097)))) (q (q (q (w 0x32c02780570219 0x22027c4ff0a26 0x12a40574057800e 0x1bd400e86e880df) (w 0x1bc200ec0e50012 0x20240704035806a 0x1912050c39d011f 0x182403685950eda)) (q (w 0xfdc26d8009093a 0x74072815a80db 0x404064401d8236 0x2a642f8127018a) (w 0x1bd2055c0230dd1 0x2ae05580af82b6 0xfc2008c0110011 0x1b22064c421084a))) (q (q (w 0x144c2b880110152 0x32430984ff0a5a 0x2424d86090e62 0x1bcc40086c68153) (w 0x2a600e80090152 0x144c02f893902ad 0x49c062852d10be 0x2424d861309fe)) (q (w 0x1f5413b40c58202 0x50c09b8281061a 0xe4379885f146e 0x123420480a90046) (w 0x13fc296805f0926 0x2400e849b0c26 0x1bac00840238156 0xd8c20486e7018a))))))) (q (q (q (q (q (q (w 0x46055801d0046 0x184c28987af00d9 0x102c1e180090936 0x7405580110812) (w 0x1c3c20484128023 0x12c08d801d0022 0x126403786088023 0xa426a401d8012)) (q (w 0xb3c15683fd064a 0x162449e801f05a6 0x4bc29989450af2 0x23b40d5825f06b2) (w 0x53c3d08735101a 0x15742b8860f03e2 0x18442c287cd09fe 0xfdc3038757123a))) (q (q (w 0x2424a86130a26 0x14f40f18912803f 0x244a011c009031e 0x8a01cc00901a6) (w 0xfdc48e804f04be 0x404309817b0a26 0x181c3e687570072 0x24da011c009092a)) (q (w 0x2b4000895502aa 0x13fc289893d018e 0x125430387cd0c26 0x54a000c5170012) (w 0x140fa87450082 0x145c28f80010006 0x13fc29a853309de 0x1f3430487310eee)))) (q (q (q (w 0x4424a86130c0e 0x22fc26840018012 0x18243bb844b09aa 0x1d5c48e80230f9a) (w 0x2400884950c0e 0x97c0f986368007 0xc00040058012 0x12543038757123a)) (q (w 0x240088005003e 0x99448582828003 0x184c27f85710002 0x15c00e8009092a) (w 0xe15580088003 0x76090890b11fd 0x134200fc92d0011 0x22541fe84d5005a))) (q (q (w 0x180c1ac82810b12 0x7449582b3055a 0x4ac001804309fe 0x181c3e6875700be) (w 0x2424a86130a5a 0x11bc49b4023803e 0xb600486030c6e 0x152c19282d91139)) (q (w 0x15e42bd80510302 0x141ac82810a66 0x209c34382ef07ee 0x161430487770046) (w 0xb400f892b0c22 0xc02187570256 0x144c063852d003a 0x13fc30387cd00be))))) (q (q (q (q (w 0x99c00484950c26 0xc021812b005a 0x31c30387570f9a 0x13fc00e805f0a26) (w 0x2424a86130a5a 0x3ba001c0010022 0xea416d867501fa 0xbbc00985130cce)) (q (w 0xe6430984ff105a 0x1cdc3088585104e 0x181c3e682af05fa 0x40018009092a) (w 0x6144b640018022 0x2c421989468007 0x181c3ab86da800b 0x1272004c6110b0a))) (q (q (w 0x2252008c14b0212 0x2c420e4013828a 0x20740b080cf05e6 0x255c517401d8952) (w 0x43c12889770296 0x2474143828512fe 0xc200fc5fb0202 0x78a011c3d30756)) (q (w 0x152c29f80cb00a6 0x157c4a788c1100e 0x40d2838b0712 0xb4011875e805b) (w 0xa14476875b0146 0x40448e828712a6 0x184c289855d0ae2 0x181c3ab86090eee)))) (q (q (q (w 0x8e24c86110b9e 0x13a2016c6d70ab5 0x1d5c252403191e6 0x14240ef86170742) (w 0x21dc4c3805f13e6 0xbc0ae81c106e2 0x1f3c10c8699027a 0x10ec13a84550996)) (q (w 0xe2c08d87190dde 0x40438883c30702 0x15bc00f40398002 0x1424288873b0eae) (w 0x26343258031100e 0x230200fc101079e 0x25fc2a5894f02fa 0xa1c476888502ce))) (q (q (w 0x157428987570fea 0x171c2e5868f0ae2 0x4d401c801f0ba6 0x1b4411487110202) (w 0xac4260401f80e6 0x10f44304039897a 0x4136815e8083 0x7e20a801e8097)) (q (w 0x187c289877f0059 0xc2016c4c113c2 0x15bc28685cf0c96 0x9c2018c1010ad6) (w 0x410e404f8002 0x14e000837c80a3 0x87a02bc0010855 0x4110406d8002)))))) (q (q (q (q (q (w 0x1ce000826a80df 0x4f2054c00103f9 0x413a40ab8002 0x2c60008624815b) (w 0x25a062c0010249 0x42a940978002 0x326000855e818f 0x5c2067c0010cd9)) (q (w 0x42fc40d38002 0x366000869c81ab 0x1aca06dc0010d5d 0x40c140dd8002) (w 0x38600086ba81bf 0x1b02073c00108a9 0x404c40ed8002 0x3be00082448133))) (q (q (w 0x6a04dc0010135 0x4015401b8002 0x3a600080e88057 0x3aa012c0010049) (w 0x407140eb8002 0x5e000801681c7 0x53205dc0010175 0x407a41098002)) (q (w 0x4600886fa8003 0x26d423881f700cd 0x24bc11281170e9a 0x15742b884a90296) (w 0x1d5c30487410c26 0x1de2033c4970c0e 0xbc41fd87e50332 0x181c3ab86090e82)))) (q (q (q (w 0x9a407c40f5892e 0x17dc45c89c704c2 0x26644cd834a81f3 0x2954185810b88e2) (w 0x8a40a5892f044a 0x1ddc309855d0dee 0xd4400f84990c12 0x11c40fb81ca821b)) (q (w 0x4340b94115844a 0x102437a410d803e 0xa0a086c01f021a 0x18c42b8855d021e) (w 0x150c16d83fb096a 0xe1c0a5844b0892 0x26d40b2410f871e 0x14ac3a08a170ada))) (q (q (w 0x105437d411d8a4e 0x26d2086c01f021a 0x162401441218e82 0x26d425e8535016a) (w 0x1ddc0858224824b 0x127430986090aba 0x444211844914aa 0x42e0a58351003e)) (q (w 0x42c088c0d90e31 0x26c017410b882a 0x7c20480ae8137 0x77400940af8216) (w 0x14b4211806701f2 0xfac24c8613138e 0x4e0868229015e 0x77c051852902a1))))) (q (q (q (q (w 0x19e02f888710de 0xb408e82811129 0x12a4112847103ee 0x245409287248217) (w 0x15743a085670c62 0x19c08585550e76 0x1c842258449021e 0xd4400f83eb0296)) (q (w 0x2bc00987110952 0x2be08684150452 0x18ac2b881210a51 0xe3c25484b50c62) (w 0x2bc230410b870e 0x5ba009c4150026 0x45c08a40af8066 0x1ddc2ae84230296))) (q (q (w 0x15c43048741136a 0x1c9418784a90c26 0x271c24c86070eae 0x11c450b8998822b) (w 0x102417c411d844a 0x2bc1538229022a 0xa9a057c013021a 0x114446b411581b2)) (q (w 0xccc0458085017e 0xaa4386864d0742 0x7b43348059012a 0x1bbc1b78443014e) (w 0x8a420a80598e22 0x43400980af022a 0xe3c48a81248027 0xe1c2de80cc810b)))) (q (q (q (w 0x18c01d408b871e 0x4c06c86c68077 0xe3c00e401f803e 0x1614304874105ae) (w 0x1c9200ec4990c22 0x18e25489b501ea 0x45c02f8009003a 0x1d04309857107d6)) (q (w 0x126430387570c12 0x1b44114801f0da6 0x2600986cd082a 0x4c00484090d95) (w 0xb6c1c380388013 0x28e44b840138bea 0x199a00ec4f10852 0x7416d8013102a))) (q (q (w 0x294393829b052a 0x17c19b84a9001e 0x7615187188027 0x2400fc0251255) (w 0x23940ae40398452 0x424198839f00e2 0x2e421d8159020a 0x76c0f0864d0012)) (q (w 0x944c340a58452 0x19a405282290012 0x29601c871906e2 0x29605280390221) (w 0x19340cb80ab0081 0x8a400481db03c2 0x1cb445340418072 0x1ddc3a085cf034e)))))))) (q (q (q (q (q (q (q (w 0xa1c3cc85690ade 0x97413482610082 0x13ac47388830742 0xe2c33484a9004a) (w 0x24204870d014a 0x102055c0390df6 0x19a41dc819b009e 0x78432680ab0012)) (q (w 0xa2020c0390452 0x12f41fd80b50b8a 0x236c4418a1d122a 0x11243ab87410e4a) (w 0x1e642b385690896 0x941f58041050e 0x12a411183510086 0x24204870d014a))) (q (q (w 0x105401c80ab0786 0x2401c86ee8013 0x4a004c0090412 0x1c3408d822907d6) (w 0x2400387110812 0x3440bf4009882a 0x2dc03b806101e6 0x40c0494029820a)) (q (w 0x12a44be817512ae 0x18243a086130ae2 0x18442e786070eae 0xa040c340398932) (w 0x14607480508083 0xfe043803f02fd 0x1ddc30e86930969 0x1dc42b9862080c3)))) (q (q (q (w 0xc3c1d885390b7e 0x20c0ce84d309a2 0x1de14c87310702 0x2024024808d02fd) (w 0x18f409d86d30d96 0x20f417a864b0072 0x23cc3648659012e 0x1cc406981010046)) (q (w 0x173c2c287cd0c12 0x181c3ab891d0c22 0x194201cc0090932 0xa1c2cd875b00b6) (w 0x184c2ae88ed0ae2 0xfe01f80498932 0xfc0088077069d 0x1bf404b8809015a))) (q (q (w 0x197c1b8829900c2 0x1ddc01c86f30d8e 0x247430885850c12 0x2424c86070eae) (w 0x172423488b68023 0x155a01cc4eb079e 0x4a4238833b0292 0x1d043ba8349122a)) (q (w 0xa64392862b0eee 0xa6407f403f8952 0x1de061864c80b7 0x25c40480c100b6) (w 0x16e00487050cd2 0x62c4bb8481089d 0x142403987310eae 0x80449481a50a16))))) (q (q (q (q (w 0x17cc2fd8287050a 0x201c01888810ac6 0xe2438c805b0756 0x40438287110716) (w 0x243448c405b8012 0x25f416d85070402 0xa1c0d284a907c2 0xc60808031050a)) (q (w 0x30403b81010dbd 0x25c01887191012 0x16c01c86690756 0x1b4408088e70e22) (w 0x1bec00487050532 0x2400886fb01a6 0xbc02981848023 0x2a405c80970476))) (q (q (w 0xc605d80eb0922 0x24015835b0cc1 0x2400880d30062 0x39c058802e8073) (w 0x1ce018865e80b7 0x77c09181b90005 0xa2a001c0a90342 0xe7c03881b30002)) (q (w 0x190c03f8105001a 0x2b440480c90eca 0x22e400480a90dfa 0x1bcc4a7865f0006) (w 0x204c30387570a5a 0x12643098571004a 0x294400a40018012 0xe8432f80090de6)))) (q (q (q (w 0x1cc11180430002 0x19a2000c0110072 0x437d80d30062 0xa9a000c0090022) (w 0x34c011400386b6 0x2400086ef0dca 0x61404080268023 0x3ac00b80b100b6)) (q (w 0x4436280d30006 0x1bbc37386e50cba 0x26a000c0090002 0x208421640038132) (w 0xc433040118542 0x83400040158d92 0x9e3ab80608047 0x2401cc0d30045))) (q (q (w 0x1a4422809080b7 0x1a60828003005e 0x1fbc05b800300d9 0x44a036c4a306c2) (w 0x1c625487e708e2 0xe84038825d00d9 0x100c08f803f0552 0x17c14c88fd0986)) (q (w 0x12a438f810f0cbe 0x1b1c0a586f30dee 0x103c02d86f501de 0x1b600480230002) (w 0x27c406780650005 0x21c1fa4065815a 0x35a039c0090de6 0x1ec03480b70a9e)))))) (q (q (q (q (q (w 0x19403981050656 0x197c08f80970112 0x3402f829911fa 0x2b426b80db018e) (w 0x3bc363806d0dfa 0x420786f50912 0x24011805b0de6 0xa04293889480d3)) (q (w 0xa6403380710dc6 0x1bdc38f8449021e 0x16c37a814b0de6 0x240118001081e) (w 0x2c06b800280db 0x12c032806f00e6 0xa6447e865f023e 0x36c063800d00be))) (q (q (w 0x1b437e80ad09ae 0x420786f50912 0x24011805b0de6 0x142c01385088017) (w 0x17c01286f70196 0x12e00486f30046 0x1bf405684d707e9 0x9402f82990096)) (q (w 0x1bcc034800b0d8e 0x2402d80230002 0x2e0a5871e8003 0x2400080390dc9) (w 0x3c413d82368003 0x464451402381d6 0x46c000403981d6 0x1c92025c00111ea)))) (q (q (q (w 0x27411e814306a6 0x1f3424580ef0152 0x1c000405b8eae 0x103c19486f480cb) (w 0x1bcc05380650df6 0x1a600480010096 0x12c032820d0df5 0xf9402d832880db)) (q (w 0x408d80690d8e 0x19437d840f0dea 0x1c6004804b0de6 0x13428c806b0a69) (w 0x16744be88131272 0xe8c03885670a12 0x1bdc012800f00da 0x46c25486f3066e))) (q (q (w 0x1bd403486c70002 0x12c03286fb081e 0x1ebc04740018012 0x433080090786) (w 0x2438380090dce 0x12e0778a12801f 0x243838033001d 0xc3c0428062801f)) (q (w 0xf0c39284d1022e 0x184c2b884a90e02 0x181c3ab86090e82 0x2400780010932) (w 0xf0c0e4811c8067 0x1ddc309855d0002 0x1344392830f0c12 0x12a424c86070eae))))) (q (q (q (q (w 0x22c48a85fc80c7 0x1c0401983c300c6 0x15c43048741136a 0x1344392830f0c26) (w 0x424c86070eae 0x18e004800f0952 0x19c33080fb1165 0x52c0058449021e)) (q (w 0x1bfc022801b064e 0x103c26e8a1306d6 0x41e180630e0a 0x24373800f0e02) (w 0x2c00a86e68017 0x204c07c40158012 0x1b243808025002a 0x184c2b880330016))) (q (q (w 0x56004800f0932 0x1b2400a804b0e09 0x2400086e70016 0x83200ac0070017) (w 0x103c37f87010026 0x3c00580150e0a 0x1e4006400b8012 0x3e022839d018e)) (q (w 0x2b4024803d04f9 0xba009c0010cd6 0x193c00ac03b0052 0xee4024809701fa) (w 0x4c05080010026 0x78414340138002 0x20c4c7401b81fa 0xa640a087710cea)))) (q (q (q (w 0x247400d805f1212 0x15c43bb87570b0a 0x184c30486070c22 0x41e18013092e) (w 0xf0c28140138016 0x1ddc45c830f0002 0x125c30489c70846 0x4e009801b8016)) (q (w 0x81406f80f71261 0x35401783430166 0x124407580bb002e 0x19aa00bc0090152) (w 0x5a014c6d30062 0x28432c4017815a 0x40148017005f 0x7c36940178026))) (q (q (w 0xbc050802a803f 0x4c0008017003e 0x41e18060802f 0x181c3ab86090086) (w 0x4c00b800b092e 0x4c01a80008027 0x21d432e40178036 0x2b406d87b7001a)) (q (w 0x1bc400084db073a 0x187409c401b8026 0x1ddc07286e9000a 0x25f430387570e62) (w 0x5d401286130ae2 0x12a424b86090e82 0x1b14005801b0042 0x19a2002c013002e))))))) (q (q (q (q (q (w 0x41e1801d001e 0x41e1801d0142 0x824377400f800a 0x3e002800f0027) (w 0x142200bc0050cd1 0x32c1c3838f05c6 0x85c00083c30dba 0x5200dc2990e22)) (q (w 0x6a00ac0970772 0x400a864d01fa 0x3c0058005002e 0x14a42d3834e802b) (w 0x41e183a30216 0xc1436c401b8952 0x441a282cf1212 0x18b43bb87310fea))) (q (q (w 0xe1c1c784b50c56 0xa6402f80010786 0xfc367802c8023 0x130c293857f0082) (w 0x28c04f80110dc6 0x4614c801b0952 0x144c3a089b508fd 0x18c431585710aba)) (q (w 0x1542bb81f88037 0x142c293822b044e 0x4400d80610aaa 0x1c4425480010786) (w 0x2c007801500be 0x11240334011800a 0x198c085814b0e42 0x103c25483c30cca)))) (q (q (q (w 0xf7400640158002 0x5407d827d116a 0xdac26e820d001e 0x360008011008a) (w 0xee400ac1070031 0x360008011001a 0x21dc285816b0a11 0x3407686588023)) (q (w 0x400b836b09ba 0x460128010802f 0x1b3c2bf80270af9 0x41e180110b7a) (w 0xc41c783870532 0xc402f82990dba 0x5436880250086 0x400680170772))) (q (q (w 0x36005800f000a 0x1600680050025 0xff43c84007800e 0x1cec3ab831f0456) (w 0x14fc03e81e2801b 0x1d0c02385430506 0x18642ce85d702ea 0xf9405e800d0ace)) (q (w 0xcdc25480a70016 0x1404a83ad075e 0x268c38c8711031a 0x1b44002800d86a2) (w 0x32007c00701d6 0x1f22006c005000e 0x384037805701d2 0x1f22008c0390006))))) (q (q (q (q (w 0xc062802300a2 0x4605480390022 0x1bc3e4805d0005 0x38c027805301ba) (w 0x1b440548011030a 0x1c0078669001a 0x3600386688007 0x44d180590e31)) (q (w 0x1c368800306a2 0x13401b400f800a 0x144c2d685331272 0x1dbc318862d04c2) (w 0x46c25483a70e4a 0xf6c33a81d88023 0xdbc199805f032a 0x19341d083af075a))) (q (q (w 0xe8c08381b70022 0x9408d83370952 0x1c388800f001a 0x2c00083c30006) (w 0x834001c00506a2 0x1c22f800a800f 0x20f4393400d800a 0x103c002800d0d96)) (q (w 0x2600480070006 0xca4416805b0af9 0xa64002811b07ca 0x160c484400d8016) (w 0xebc1d6850f0cea 0x1d400880cb036e 0xe8c02f8195001a 0x124c00583c3004a)))) (w 0x46c2548337000e 0x1400480030002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h116 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2676384 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1271 121),(R (R Z2616 u52 52) u59 59),Z3833⟩,⟨(R Z349 u69 69),(R u32 Z1620 32),(R u121 Z2942 121),Z3999⟩,⟨(R u32 (R u12 Z796 12) 32),Z1957,Z3341,Z4142⟩,⟨Z1023,Z2329,Z3654,Z1023⟩⟩,⟨⟨(R Z61 u10 10),(R Z1340 u122 122),(R u37 (R u21 Z2710 21) 37),Z3877⟩,⟨(R u12 Z516 12),(R u42 Z1732 42),(R u116 Z3096 116),Z4025⟩,⟨Z894,Z2026,Z3505,Z894⟩,⟨Z1076,Z2382,Z3710,Z1076⟩⟩,⟨⟨(R u65 Z127 65),Z1393,(R u120 Z2794 120),Z3908⟩,⟨(R u12 Z570 12),(R Z1815 u100 100),(R (R Z3181 u58 58) u64 64),Z4048⟩,⟨Z932,(R u121 Z2102 121),Z3551,Z932⟩,⟨Z1129,(R Z2429 u127 127),Z3755,Z1129⟩⟩,⟨⟨Z173,(R u32 Z1504 32),(R u120 (R u116 Z2903 116) 120),(R Z3973 u15 15)⟩,⟨(R u78 Z720 78),(R u101 Z1894 101),Z3317,Z4098⟩,⟨Z979,Z2218,Z3601,Z979⟩,⟨(R u32 Z1199 32),Z2486,Z3783,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1288,(R u120 (R u116 Z2674 116) 120),Z3859⟩,⟨Z401,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u121 Z3028 121),Z4003⟩,⟨Z812,(R u37 Z1961 37),Z3432,Z4148⟩,⟨(R u21 Z1046 21),(R u42 Z2340 42),Z3661,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2736 85) 101),Z3881⟩,⟨Z528,Z1765,(R u63 (R u57 Z3106 57) 63),Z4029⟩,⟨Z899,Z2046,Z3510,Z899⟩,⟨(R u21 Z1080 21),(R u63 Z2388 63),Z3716,(R u21 Z1080 21)⟩⟩,⟨⟨Z139,Z1435,(R u63 Z2823 63),Z3912⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u36 Z1831 36),(R Z3207 u122 122),Z4057⟩,⟨Z944,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3564,Z944⟩,⟨(R u21 Z1142 21),Z2444,Z3759,(R u21 Z1142 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u32 Z1515 32),(R u57 Z2924 57),(R Z3978 u15 15)⟩,⟨Z761,(R u101 Z1901 101),Z3322,Z4126⟩,⟨Z985,Z2222,Z3615,Z985⟩,⟨(R u120 Z1224 120),Z2537,Z3789,(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u120 (R u116 Z2680 116) 120),Z3863⟩,⟨(R u1 Z420 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3041 121),Z4008⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1986 101),Z3437,Z4156⟩,⟨(R u85 Z1060 85),(R Z2353 u14 14),Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1375,Z2753,Z3886⟩,⟨Z551,(R u36 Z1774 36),(R u63 (R u57 Z3118 57) 63),Z4037⟩,⟨Z906,(R u120 Z2053 120),Z3519,Z906⟩,⟨(R u85 Z1103 85),(R Z2404 u15 15),Z3722,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1456 21),(R u120 Z2838 120),(R Z3961 u15 15)⟩,⟨(R u78 Z648 78),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4062⟩,⟨Z956,Z2170,Z3570,Z956⟩,⟨(R u85 Z1166 85),(R (R Z2460 u44 44) u64 64),Z3763,(R u85 Z1166 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1543 78),(R u57 Z2928 57),Z3983⟩,⟨Z771,(R u37 Z1907 37),Z3327,Z4131⟩,⟨Z1001,(R (R (R Z2275 u76 76) u100 100) u106 106),Z3619,Z1001⟩,⟨(R u57 Z1239 57),(R (R Z2563 u52 52) u58 58),Z3813,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1336 u122 122),(R u116 Z2688 116),Z3873⟩,⟨(R u78 Z491 78),(R u42 (R u36 Z1726 36) 42),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨(R u85 (R u65 Z868 65) 85),Z2011,Z3495,Z4165⟩,⟨(R u85 Z1068 85),Z2369,Z3694,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1389,(R Z2777 u56 56),Z3900⟩,⟨Z557,(R Z1791 u33 33),Z3158,Z4043⟩,⟨Z924,(R u57 (R u42 Z2070 42) 57),Z3540,Z924⟩,⟨(R u85 Z1109 85),Z2415,Z3747,(R u85 Z1109 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u85 Z1488 85),(R u120 (R u116 Z2896 116) 120),(R Z3965 u15 15)⟩,⟨(R u78 Z711 78),(R u37 Z1879 37),Z3302,Z4088⟩,⟨Z967,(R (R Z2194 u44 44) u59 59),Z3577,Z967⟩,⟨Z1180,Z2482,Z3776,Z1180⟩⟩,⟨⟨Z334,Z1591,(R u121 Z2938 121),Z3990⟩,⟨Z775,(R u37 Z1911 37),Z3334,Z4136⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z2287 37),Z3647,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),(R Z2592 u122 122),Z3823,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1274 121),(R (R Z2618 u52 52) u59 59),Z3835⟩,⟨Z373,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z2944 121),Z4000⟩,⟨(R u32 Z797 32),Z1958,Z3380,Z4143⟩,⟨(R u116 Z1033 116),(R u42 Z2330 42),Z3656,(R u116 Z1033 116)⟩⟩,⟨⟨(R u65 Z63 65),Z1341,(R u37 (R u21 Z2716 21) 37),Z3878⟩,⟨(R u12 Z520 12),Z1757,(R u116 Z3098 116),Z4026⟩,⟨Z896,(R u36 Z2029 36),Z3506,Z896⟩,⟨(R u21 Z1077 21),Z2383,Z3712,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1422,(R u120 Z2795 120),Z3909⟩,⟨(R (R u12 (R Z586 u10 10) 12) u28 28),(R u36 Z1819 36),(R Z3183 u58 58),Z4052⟩,⟨Z936,(R u121 Z2106 121),Z3559,Z936⟩,⟨(R u21 Z1130 21),Z2435,Z3756,(R u21 Z1130 21)⟩⟩,⟨⟨Z179,Z1507,(R u120 (R u116 Z2904 116) 120),(R Z3974 u15 15)⟩,⟨(R u78 Z721 78),(R u101 Z1895 101),Z3318,Z4100⟩,⟨Z980,Z2219,Z3603,Z980⟩,⟨(R Z1205 u56 56),Z2487,Z3784,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1293,(R u116 Z2675 116),Z3860⟩,⟨Z403,(R u101 (R u65 Z1692 65) 101),(R u121 Z3029 121),Z4004⟩,⟨(R u78 Z818 78),(R u37 Z1969 37),Z3433,Z4149⟩,⟨(R u21 Z1050 21),(R u42 Z2341 42),Z3663,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u101 (R u85 Z2742 85) 101),Z3882⟩,⟨Z532,(R u36 Z1770 36),(R u57 Z3111 57),Z4031⟩,⟨Z901,(R u120 Z2047 120),Z3512,Z901⟩,⟨(R u21 Z1081 21),(R u63 Z2390 63),Z3718,(R u21 Z1081 21)⟩⟩,⟨⟨Z141,(R (R Z1445 u76 76) u96 96),(R u63 Z2824 63),Z3913⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3209 u122 122),Z4058⟩,⟨Z945,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3566,Z945⟩,⟨(R Z1154 u31 31),Z2450,Z3760,(R Z1154 u31 31)⟩⟩,⟨⟨Z285,(R Z1525 u14 14),(R u57 Z2925 57),(R Z3979 u15 15)⟩,⟨Z764,(R u101 (R Z1904 u69 69) 101),Z3323,Z4127⟩,⟨Z989,Z2255,Z3616,Z989⟩,⟨(R u120 Z1227 120),Z2541,Z3791,(R u120 Z1227 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1314 u10 10) u28 28) u58 58),(R u116 Z2682 116),Z3864⟩,⟨(R u1 Z421 1),Z1712,Z3052,Z4011⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1996 101),Z3439,Z4157⟩,⟨(R u85 Z1062 85),Z2358,Z3670,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1377,Z2770,(R Z3897 u15 15)⟩,⟨Z554,(R u36 Z1775 36),(R u121 Z3137 121),Z4040⟩,⟨Z908,(R u120 Z2057 120),Z3521,Z908⟩,⟨(R u85 Z1104 85),Z2409,Z3724,(R u85 Z1104 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1475 85),(R u120 Z2839 120),(R Z3962 u15 15)⟩,⟨(R u78 Z702 78),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4063⟩,⟨Z957,Z2188,Z3572,Z957⟩,⟨(R u85 Z1167 85),(R (R Z2461 u44 44) u64 64),Z3764,(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1544,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩,⟨Z772,(R u37 Z1908 37),Z3328,Z4133⟩,⟨(R (R Z1011 u28 28) u52 52),Z2276,Z3620,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),(R (R Z2565 u52 52) u58 58),Z3816,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1337 u122 122),(R u120 (R u116 Z2691 116) 120),Z3874⟩,⟨(R u78 Z502 78),(R u42 (R u36 Z1727 36) 42),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4018⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z2016 36),Z3496,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1069 85),(R u78 Z2370 78),Z3696,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1390,(R u120 Z2790 120),Z3901⟩,⟨Z558,Z1809,Z3178,Z4044⟩,⟨Z926,(R u57 (R u42 Z2074 42) 57),Z3545,Z926⟩,⟨(R u85 Z1111 85),Z2417,Z3749,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1496,(R u120 (R u116 Z2897 116) 120),(R Z3968 u15 15)⟩,⟨(R u78 Z714 78),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z3304 120),Z4090⟩,⟨Z970,(R (R Z2195 u44 44) u59 59),Z3578,Z970⟩,⟨Z1182,Z2483,Z3778,Z1182⟩⟩,⟨⟨Z335,Z1596,(R u121 Z2939 121),Z3992⟩,⟨Z777,(R u37 Z1913 37),Z3337,Z4138⟩,⟨(R u116 Z1019 116),(R u37 Z2290 37),Z3649,(R u116 Z1019 116)⟩,⟨Z1256,Z2594,Z3824,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),(R (R Z2619 u52 52) u59 59),Z3854⟩,⟨Z382,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R u121 Z2945 121) u122 122),Z4001⟩,⟨(R u78 Z805 78),(R u37 Z1959 37),Z3427,Z4145⟩,⟨Z1036,Z2332,Z3658,Z1036⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 (R u21 Z2719 21) 37),Z3879⟩,⟨(R u12 Z521 12),(R (R Z1760 u100 100) u106 106),(R Z3101 u122 122),Z4027⟩,⟨Z897,(R Z2035 u56 56),Z3508,Z897⟩,⟨(R u21 Z1078 21),(R u63 Z2385 63),Z3713,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1424,Z2797,Z3910⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u36 Z1822 36),(R Z3205 u122 122),Z4055⟩,⟨Z941,(R Z2112 u106 106),Z3560,Z941⟩,⟨(R u21 Z1133 21),Z2437,Z3757,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1511 32),(R u120 Z2909 120),(R Z3975 u15 15)⟩,⟨(R u78 Z723 78),(R u101 Z1896 101),Z3319,Z4124⟩,⟨Z982,Z2220,Z3613,Z982⟩,⟨(R u120 Z1218 120),(R u57 Z2490 57),Z3786,(R u120 Z1218 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1310 u28 28) u58 58),(R u116 Z2677 116),Z3861⟩,⟨Z404,(R u101 (R u65 Z1698 65) 101),(R u121 Z3039 121),Z4006⟩,⟨Z830,(R u37 Z1970 37),Z3434,Z4151⟩,⟨(R u21 Z1057 21),Z2343,Z3665,(R u21 Z1057 21)⟩⟩,⟨⟨Z88,Z1373,(R u101 (R u85 Z2745 85) 101),Z3883⟩,⟨(R Z538 u15 15),(R u36 Z1771 36),(R u57 Z3112 57),Z4032⟩,⟨Z903,(R u120 Z2051 120),Z3515,Z903⟩,⟨(R u21 Z1083 21),(R u63 Z2394 63),Z3719,(R u21 Z1083 21)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1446 u76 76) u96 96),(R u63 Z2826 63),Z3915⟩,⟨(R u78 Z645 78),(R (R u36 Z1840 36) u44 44),(R Z3210 u122 122),Z4059⟩,⟨Z946,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3568,Z946⟩,⟨(R u85 Z1156 85),(R (R Z2456 u44 44) u64 64),Z3761,(R u85 Z1156 85)⟩⟩,⟨⟨Z286,(R u78 Z1532 78),(R u57 Z2926 57),Z3981⟩,⟨Z766,Z1905,Z3325,Z4128⟩,⟨Z990,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3617,Z990⟩,⟨(R Z1229 u96 96),Z2551,Z3792,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1328,(R u120 (R u116 Z2684 116) 120),Z3866⟩,⟨(R u65 Z447 65),(R u42 (R u36 Z1723 36) 42),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4012⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1997 101),Z3488,Z4158⟩,⟨(R u85 Z1064 85),(R u78 Z2359 78),Z3689,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1385,Z2771,Z3898⟩,⟨Z555,Z1782,(R u121 Z3138 121),Z4041⟩,⟨Z920,Z2064,Z3524,Z920⟩,⟨(R u85 Z1107 85),Z2412,Z3742,(R u85 Z1107 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),(R u120 Z2842 120),(R Z3963 u15 15)⟩,⟨(R u78 Z705 78),(R u37 Z1873 37),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4084⟩,⟨Z959,(R (R Z2191 u44 44) u59 59),Z3574,Z959⟩,⟨(R u85 Z1169 85),Z2472,Z3774,(R u85 Z1169 85)⟩⟩,⟨⟨(R u78 Z293 78),(R u78 Z1545 78),(R u121 Z2935 121),Z3985⟩,⟨Z773,(R u37 Z1909 37),Z3331,Z4134⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z2278 37),Z3644,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),(R (R Z2567 u52 52) u58 58),Z3817,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1338 u122 122),(R u116 (R Z2697 u100 100) 116),Z3875⟩,⟨Z512,(R u36 Z1728 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4021⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2022 36),Z3500,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1073 85),(R u78 Z2371 78),Z3707,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1391,(R u120 Z2792 120),Z3902⟩,⟨(R Z559 u76 76),Z1811,(R (R Z3179 u58 58) u64 64),Z4045⟩,⟨Z927,(R u57 Z2076 57),Z3546,Z927⟩,⟨(R u85 Z1112 85),Z2421,Z3752,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z160 36),Z1500,(R u120 (R u116 Z2898 116) 120),(R Z3971 u15 15)⟩,⟨(R u78 Z718 78),(R u101 Z1889 101),(R u120 Z3307 120),Z4093⟩,⟨Z971,Z2211,Z3579,Z971⟩,⟨(R u32 Z1187 32),Z2484,Z3780,(R u32 Z1187 32)⟩⟩,⟨⟨Z344,(R (R Z1601 u96 96) u127 127),(R u121 Z2940 121),Z3997⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z1934 101),Z3338,Z4139⟩,⟨Z1020,(R u101 Z2304 101),Z3652,Z1020⟩,⟨(R u121 Z1265 121),Z2613,Z3825,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u121 Z1280 121),Z2646,Z3858⟩,⟨Z400,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u121 Z3027 121),Z4002⟩,⟨(R u78 Z807 78),(R u37 Z1960 37),Z3428,Z4146⟩,⟨(R u21 Z1044 21),(R u42 Z2335 42),Z3660,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u37 (R u21 Z2720 21) 37),Z3880⟩,⟨(R u12 Z522 12),(R (R Z1762 u100 100) u106 106),Z3105,Z4028⟩,⟨Z898,(R u120 Z2045 120),Z3509,Z898⟩,⟨(R u21 Z1079 21),Z2387,Z3715,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1429,Z2806,Z3911⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u36 Z1825 36),(R Z3206 u122 122),Z4056⟩,⟨Z943,(R u42 Z2122 42),Z3563,Z943⟩,⟨(R u21 Z1141 21),Z2439,Z3758,(R u21 Z1141 21)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u32 Z1513 32),(R u57 Z2923 57),(R Z3976 u15 15)⟩,⟨Z756,(R u101 Z1898 101),Z3321,Z4125⟩,⟨Z984,Z2221,Z3614,Z984⟩,⟨Z1220,(R Z2511 u33 33),Z3787,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u10 10) u28 28) u58 58),(R u120 (R u116 Z2678 116) 120),Z3862⟩,⟨Z405,(R u101 (R u65 Z1703 65) 101),(R u121 Z3040 121),Z4007⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1972 37),Z3436,Z4152⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u42 Z2346 42),Z3666,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1374,(R u101 (R u85 Z2746 85) 101),Z3885⟩,⟨Z550,(R u36 Z1773 36),(R u63 (R u57 Z3117 57) 63),Z4034⟩,⟨Z904,Z2052,Z3517,Z904⟩,⟨(R u21 Z1085 21),(R u63 Z2399 63),Z3721,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1447,(R Z2829 u56 56),Z3916⟩,⟨(R u78 Z647 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4060⟩,⟨Z954,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3569,Z954⟩,⟨(R u85 Z1157 85),(R (R Z2458 u44 44) u64 64),Z3762,(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u78 Z1536 78),(R u57 Z2927 57),Z3982⟩,⟨Z767,(R u37 Z1906 37),Z3326,Z4130⟩,⟨Z992,(R (R (R Z2273 u76 76) u100 100) u106 106),Z3618,Z992⟩,⟨Z1235,(R (R Z2562 u52 52) u58 58),Z3810,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1331,(R u120 (R u116 Z2686 116) 120),Z3868⟩,⟨Z455,(R u36 Z1724 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4014⟩,⟨(R u85 (R u65 Z862 65) 85),Z2009,Z3491,Z4159⟩,⟨(R u85 Z1065 85),(R u78 Z2365 78),Z3690,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1388,(R Z2776 u56 56),Z3899⟩,⟨Z556,Z1785,(R Z3155 u127 127),Z4042⟩,⟨Z923,(R u57 (R u42 Z2067 42) 57),Z3525,Z923⟩,⟨(R u85 Z1108 85),Z2413,Z3746,(R u85 Z1108 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1487 85),(R Z2858 u127 127),(R Z3964 u15 15)⟩,⟨(R u78 Z706 78),(R u37 Z1875 37),(R u120 Z3301 120),Z4086⟩,⟨Z962,(R (R Z2193 u44 44) u59 59),Z3575,Z962⟩,⟨(R u85 Z1170 85),Z2474,Z3775,(R u85 Z1170 85)⟩⟩,⟨⟨Z331,(R u78 Z1546 78),(R u121 Z2937 121),Z3986⟩,⟨Z774,(R u37 Z1910 37),Z3333,Z4135⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z2284 37),Z3645,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1248 57),(R u116 Z2580 116),Z3820,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1339 u122 122),Z2700,Z3876⟩,⟨(R u12 Z515 12),(R u42 Z1729 42),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4024⟩,⟨Z883,(R u36 Z2024 36),Z3501,Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u78 Z2375 78),Z3708,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1392,(R u120 Z2793 120),Z3905⟩,⟨(R Z560 u76 76),(R Z1814 u100 100),(R (R Z3180 u58 58) u64 64),Z4047⟩,⟨Z929,(R u57 Z2080 57),Z3550,Z929⟩,⟨Z1128,Z2426,Z3754,Z1128⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1501 32),(R u120 (R u116 Z2902 116) 120),(R Z3972 u15 15)⟩,⟨(R u78 Z719 78),(R u101 Z1890 101),(R (R Z3313 u96 96) u127 127),Z4094⟩,⟨Z972,Z2217,Z3598,Z972⟩,⟨(R u32 Z1193 32),Z2485,Z3782,(R u32 Z1193 32)⟩⟩,⟨⟨Z346,(R (R Z1603 u96 96) u127 127),(R u121 Z2941 121),Z3998⟩,⟨(R u12 Z795 12),(R u101 Z1939 101),Z3339,Z4141⟩,⟨(R u116 Z1022 116),Z2325,Z3653,(R u116 Z1022 116)⟩,⟨(R u121 Z1268 121),(R (R Z2615 u52 52) u59 59),Z3830,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
