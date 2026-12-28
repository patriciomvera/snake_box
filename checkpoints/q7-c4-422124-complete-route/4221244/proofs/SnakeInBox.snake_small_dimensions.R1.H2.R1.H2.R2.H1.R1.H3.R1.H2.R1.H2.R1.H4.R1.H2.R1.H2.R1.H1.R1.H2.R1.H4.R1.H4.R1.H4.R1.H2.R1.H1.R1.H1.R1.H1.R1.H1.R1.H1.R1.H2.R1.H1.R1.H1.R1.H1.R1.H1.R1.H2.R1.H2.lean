import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2080645 : Store4 := (node (node (node (node (node (lf 57349) (lf 8560118009301034107016) (lf 5436448837) (lf 3252619)) (node (lf 110512261177481) (lf 62126769446953) (lf 53332555767885) (lf 3293511)) (node (lf 1253401) (lf 105565532782744) (lf 132506789388489) (lf 12080873524)) (node (lf 55528088969221) (lf 106115557105825) (lf 1007715) (lf 15772155968))) (node (node (lf 4630585349) (lf 1417261) (lf 14832738445) (lf 3326229)) (node (lf 2951623176328392572936) (lf 132503030833297) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 155037179535378) (lf 35738221977645) (lf 68727060930661) (lf 548899)) (node (lf 1026919682631049348) (lf 1614019) (lf 2056371) (lf 16107044931))) (node (node (lf 2617434119) (lf 15906349229) (lf 132505178579145) (lf 3211559)) (node (lf 12013756563) (lf 12148170899) (lf 9003056068993060733092) (lf 10470162448)) (node (lf 1269903) (lf 139101174472885) (lf 139104127590573) (lf 13423149096)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 2056379) (lf 15435874388))) (node (node (lf 22541666230281) (lf 11745419407) (lf 50583239802948) (lf 3326269)) (node (lf 86321931657349) (lf 9002839869819446395028) (lf 62129454243941) (lf 92369177608216)) (node (lf 10805780625) (lf 12953575599) (lf 508967238281003088) (lf 12080382004)) (node (lf 101716705222823) (lf 8560262142083443769540) (lf 9445872513900345000124) (lf 16107044960)))) (node (node (node (lf 286727) (lf 385059) (lf 7315497029) (lf 3326211)) (node (lf 1207006484530044932) (lf 91882494649641645491191824) (lf 12839492374438441861196) (lf 3244363)) (node (lf 17593863946260) (lf 8254890043) (lf 1080992019110461608) (lf 1278036)) (node (lf 88255274378863047984037892) (lf 141300197630113) (lf 811059) (lf 688195))) (node (node (lf 10000343173) (lf 4094009381) (lf 7449747535) (lf 3162395)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 59930162520101) (lf 3309933)) (node (lf 102265051635858) (lf 11658630518499585720364) (lf 68727060930605) (lf 704547)) (node (lf 2751782919) (lf 1613893) (lf 16980549861) (lf 1638484))) (node (node (lf 10134560903) (lf 4228259887) (lf 131955422757064) (lf 3195179)) (node (lf 46730922074131) (lf 29140480991253) (lf 61029808365639) (lf 13087408144)) (node (lf 855771900466610318) (lf 103915996946589) (lf 1957999) (lf 125355600674856)) (node (lf 22542605918217) (lf 109964519030918) (lf 68727731888189) (lf 16912449620))) (node (node (lf 84122371432583) (lf 35737416622121) (lf 5839142982) (lf 3277119)) (node (lf 702645114753925252) (lf 3422871575) (lf 62129454243881) (lf 13423018008)) (node (lf 106113677893785) (lf 1564847) (lf 508966138500743216) (lf 15772057652)) (node (lf 128104447402121) (lf 8560262142083443769480) (lf 17249034479) (lf 15772450916)))) (node (node (node (lf 1597573) (lf 10994736881380318609442) (lf 3984911095072614285324) (lf 3293449)) (node (lf 112711552966797) (lf 106114751783057) (lf 53332555735073) (lf 3342673)) (node (lf 119307280507017) (lf 12819341499) (lf 909419) (lf 15436316774)) (node (lf 99517145063557) (lf 9445602264933595480224) (lf 2056437) (lf 786499))) (node (node (lf 11074183301) (lf 7315365933) (lf 62128917192783) (lf 3211553)) (node (lf 1204243) (lf 8855301943827497320592) (lf 59930162274341) (lf 3309935)) (node (lf 121508719730837) (lf 106115557187765) (lf 110016824881924623630434348) (lf 876579)) (node (lf 6912532487) (lf 11953940561512599404548) (lf 2023655) (lf 15436677222))) (node (node (lf 13355901063) (lf 7449468967) (lf 5704933395) (lf 3326251)) (node (lf 46732801155093) (lf 29140413874196) (lf 468430992672604198) (lf 9664462864)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 13503516619794991923246) (lf 131952670539816)) (node (lf 26940786647049) (lf 110514274869385) (lf 68727664771132) (lf 876630))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 1777864) (lf 3178821)) (node (lf 1677910023) (lf 3355754518) (lf 7047258153) (lf 125354526933016)) (node (lf 319523) (lf 35738356162593) (lf 141303419314353) (lf 13087801408)) (node (lf 101716705222793) (lf 745551) (lf 17249050817) (lf 15772467302)))) (node (node (node (lf 106662426886276) (lf 1532079) (lf 14832738501) (lf 3244303)) (node (lf 11745239183) (lf 97318390276241) (lf 6510215200) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1548349) (lf 1958123) (lf 16912711804)) (node (lf 125906229502117) (lf 565315) (lf 2056439) (lf 15436636262))) (node (node (lf 1105927) (lf 15906250925) (lf 62128917192721) (lf 3227941)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 486445941139210276) (lf 3219847)) (node (lf 8117414157133615939724) (lf 139100906021045) (lf 132507057823917) (lf 98967321215016)) (node (lf 127004935774343) (lf 1026932878448541828) (lf 8255135803) (lf 16913072252))) (node (node (lf 22541666164743) (lf 12819243183) (lf 51132995625029) (lf 3195197)) (node (lf 10182981059645083369476) (lf 103915996881045) (lf 9076843046387410583718) (lf 131951059927056)) (node (lf 1297089473536073752) (lf 4362592315) (lf 16040911023) (lf 13087703092)) (node (lf 468400752277372936) (lf 119311039013061) (lf 141304224653501) (lf 15301640288))) (node (node (lf 110511187370117) (lf 35737416605713) (lf 1810525) (lf 3293509)) (node (lf 5838659591) (lf 101716973658265) (lf 128108608659625) (lf 131951596797976)) (node (lf 29140078370853) (lf 35738289045536) (lf 8892402629997261095088) (lf 12885688384)) (node (lf 8560118009301034123428) (lf 1679555) (lf 3162371) (lf 16108052592))))) (node (node (node (node (lf 155653) (lf 385069) (lf 6241787981) (lf 3260675)) (node (lf 110512261243017) (lf 62125695639569) (lf 68725987057749) (lf 3342663)) (node (lf 18143619768341) (lf 1531963) (lf 132506789388457) (lf 12886179904)) (node (lf 55528894341157) (lf 141300197728433) (lf 1007699) (lf 131954281152576))) (node (node (lf 2483200005) (lf 3288703013) (lf 15906480269) (lf 3211543)) (node (lf 2951695233922430500872) (lf 106114751733905) (lf 15504023779) (lf 3178861)) (node (lf 155037179789339) (lf 68723839311925) (lf 62129722662989) (lf 1597475)) (node (lf 1368103) (lf 1630403) (lf 1859763) (lf 16107724912))) (node (node (lf 4764917767) (lf 15906218125) (lf 114912724066449) (lf 3227943)) (node (lf 14161240211) (lf 12550824083) (lf 9003074083391570215076) (lf 9663963152)) (node (lf 1564827) (lf 106115557073053) (lf 139104127393965) (lf 11274977320)) (node (lf 126455515504774) (lf 12027664488512300269574) (lf 2072701) (lf 876628))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 50583239802900) (lf 3162431)) (node (lf 99516339658901) (lf 9002857884217955877012) (lf 7047274597) (lf 98966247473176)) (node (lf 12953329817) (lf 12953575599) (lf 508967238281003056) (lf 125356405981236)) (node (lf 97318121824393) (lf 7969930299079227113608) (lf 9445872513899808129212) (lf 16912449632)))) (node (node (node (lf 9518817198302440767492) (lf 483375) (lf 5167947789) (lf 3350935)) (node (lf 86321394720901) (lf 106114751783081) (lf 139103053652125) (lf 3293515)) (node (lf 13745371906056) (lf 4228341787) (lf 1080992019110232232) (lf 1278038)) (node (lf 88255274414894044026257412) (lf 7121298999747529801888) (lf 679987) (lf 1597524))) (node (node (lf 11074084997) (lf 3020201997) (lf 7449731143) (lf 3195163)) (node (lf 7674638256168252850316) (lf 7084346957107568115856) (lf 55531981545509) (lf 3342701)) (node (lf 86322065875085) (lf 11658900736126696767532) (lf 68726792429645) (lf 786467)) (node (lf 6912548903) (lf 55531042086981) (lf 16980549813) (lf 1638486))) (node (node (lf 11208302727) (lf 7449485359) (lf 114912656949392) (lf 3244331)) (node (lf 46732801122323) (lf 33538661720085) (lf 61029808136231) (lf 13422952464)) (node (lf 1318945) (lf 139100905971885) (lf 62129856897103) (lf 126455112319016)) (node (lf 57727112241189) (lf 126457193447558) (lf 68726792364093) (lf 786518))) (node (node (lf 110510650499207) (lf 26941189333009) (lf 5839142934) (lf 3309887)) (node (lf 1237015) (lf 4228177943) (lf 7047274537) (lf 10201235480)) (node (lf 106113677893777) (lf 1581121) (lf 132507192107217) (lf 131953475846196)) (node (lf 101716705222821) (lf 8560262142083443753096) (lf 2105535) (lf 131956697071716)))) (node (node (node (lf 1204359) (lf 1433773) (lf 14027432133) (lf 3326217)) (node (lf 918828891648401540) (lf 132504104607919) (lf 6510313552) (lf 3178845)) (node (lf 119309428007061) (lf 12685107355) (lf 876643) (lf 1278059)) (node (lf 125906229469349) (lf 9445602264933327044768) (lf 2007267) (lf 1597536))) (node (node (lf 13221666949) (lf 3984766962290204639244) (lf 53331750412305) (lf 3244321)) (node (lf 1543675923) (lf 1466419) (lf 486445941139456068) (lf 3342703)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 110016824868412175078228012) (lf 1925155)) (node (lf 88859811084653856798556166) (lf 125907840344261) (lf 2056315) (lf 1638507))) (node (node (lf 13356032135) (lf 4228243471) (lf 6107619411) (lf 3178801)) (node (lf 46732801122309) (lf 32988905898004) (lf 495453140528185382) (lf 125353990062096)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 16175194343) (lf 138549740404776)) (node (lf 216195324652584968) (lf 119311039013063) (lf 68726725247036) (lf 1925206))) (node (node (lf 84122371432581) (lf 35737416605737) (lf 1777816) (lf 3195205)) (node (lf 47830433718279) (lf 4161060886) (lf 7584161833) (lf 126454038577176)) (node (lf 417827) (lf 35738221944865) (lf 141303419117745) (lf 13423345728)) (node (lf 128105521225897) (lf 876623) (lf 17248952513) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 1925295) (lf 15906480325) (lf 3178773)) (node (lf 11745222791) (lf 132503030833321) (lf 53332488618016) (lf 3162467)) (node (lf 7969822190145161576596) (lf 35738222026805) (lf 1925347) (lf 11274616867)) (node (lf 125906229436549) (lf 581699) (lf 2023651) (lf 876611))) (node (node (lf 1543577607) (lf 12684992677) (lf 12396716473473078771788) (lf 3309861)) (node (lf 10134659219) (lf 483379) (lf 9003074085041039229124) (lf 3309947)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 139104396091597) (lf 105564391079976)) (node (lf 127005338427527) (lf 1630279) (lf 13946297033705294348346) (lf 704596))) (node (node (lf 13745036271621) (lf 11879702671) (lf 51132995624981) (lf 3244349)) (node (lf 86321931657363) (lf 6936804533563976614036) (lf 9076870068535266164902) (lf 138548129792016)) (node (lf 10805813401) (lf 4362592303) (lf 1080995317913796782) (lf 13423247412)) (node (lf 468400752277356552) (lf 114912455598217) (lf 141304224522429) (lf 15435874400))) (node (node (lf 110512261111941) (lf 62126769446957) (lf 53332555817045) (lf 3342661)) (node (lf 10256777027746147745798) (lf 106115288604825) (lf 132506789404873) (lf 138548666662936)) (node (lf 55528357437477) (lf 35738154827808) (lf 9445818464107209818288) (lf 125357211287616)) (node (lf 8560081976655523119240) (lf 1925325) (lf 3187075) (lf 16912449643))))) (node (node (node (node (lf 286725) (lf 368675) (lf 7315529805) (lf 3293443)) (node (lf 1206988890464952324) (lf 62126769446929) (lf 68725987057741) (lf 3162443)) (node (lf 18143619768329) (lf 4228358203) (lf 128108474212521) (lf 1597596)) (node (lf 55528894275589) (lf 141300197728417) (lf 1007667) (lf 138551351017536))) (node (node (lf 4630683653) (lf 4094042157) (lf 8707854109071898083468) (lf 3277079)) (node (lf 2951695242168969052172) (lf 132504104607913) (lf 1876069) (lf 3244397)) (node (lf 10537361555) (lf 68723839311917) (lf 62129722662957) (lf 1638435)) (node (lf 3154452519) (lf 1728707) (lf 1728691) (lf 16912449603))) (node (node (lf 4765048839) (lf 1433647) (lf 132505178579089) (lf 3309863)) (node (lf 1220629) (lf 102266662445202) (lf 9003074085041038983332) (lf 92368640737296)) (node (lf 1564823) (lf 139101174472877) (lf 8855504637150434525356) (lf 11274993704)) (node (lf 1384489) (lf 12027736546106338197510) (lf 68727732019293) (lf 1925204))) (node (node (lf 9740061023700435124228) (lf 8781505959783715618958) (lf 46734747664404) (lf 3211583)) (node (lf 99516071190661) (lf 9002857885867424645268) (lf 57731273498665) (lf 105563317338136)) (node (lf 12953329809) (lf 1581247) (lf 4169459615997977296944) (lf 126455917625396)) (node (lf 128104984289447) (lf 8560226109437932765320) (lf 9335178535360133824700) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 483363) (lf 7315628109) (lf 3178761)) (node (lf 95118293082253) (lf 97318524493969) (lf 16913244364) (lf 3342667)) (node (lf 17593863946248) (lf 8254906427) (lf 1925227) (lf 1278048)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 67076786634802) (lf 704579))) (node (node (lf 11074117765) (lf 7315234853) (lf 5302181903) (lf 3244315)) (node (lf 7674638256168252850312) (lf 8855301943827497320616) (lf 59930430971973) (lf 3211631)) (node (lf 121506840682645) (lf 11658900734477227950124) (lf 68726792429613) (lf 15301640227)) (node (lf 56627600613383) (lf 55531042021381) (lf 16443547829) (lf 1638496))) (node (node (lf 11208351879) (lf 4228243495) (lf 5839167571) (lf 3260715)) (node (lf 29138736029701) (lf 32988906012708) (lf 495453140528414790) (lf 9664364560)) (node (lf 35736342700049) (lf 139100905971869) (lf 62129856897071) (lf 11275165736)) (node (lf 26940786663433) (lf 114912455614661) (lf 68727664902236) (lf 15301640278))) (node (node (lf 92919001325703) (lf 62125695688745) (lf 47834259308566) (lf 3326271)) (node (lf 1677910035) (lf 4161159206) (lf 7584161893) (lf 10201251864)) (node (lf 106113677861009) (lf 35738356260913) (lf 132507192107185) (lf 138550545711156)) (node (lf 128104984289445) (lf 647245) (lf 1153058960071049406) (lf 138553766936676)))) (node (node (node (lf 1597575) (lf 1532077) (lf 14832771277) (lf 3178765)) (node (lf 1216014783430647814) (lf 132503030849681) (lf 53332488618016) (lf 3277149)) (node (lf 119309428007049) (lf 12550824091) (lf 1007723) (lf 1925276)) (node (lf 125905424130181) (lf 9445602263833815416992) (lf 2007251) (lf 15301640259))) (node (node (lf 13221798021) (lf 11879686309) (lf 62128917192781) (lf 3277089)) (node (lf 1812127763) (lf 434227) (lf 486445941139456036) (lf 3252619)) (node (lf 8117288054694580748428) (lf 139101174472891) (lf 139104396091621) (lf 16107044899)) (node (lf 96218610196615) (lf 125907571875973) (lf 8389615707) (lf 1925320))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 5839151123) (lf 3244337)) (node (lf 10182836929063844724740) (lf 99517816152213) (lf 9076870068535266394310) (lf 126453501706256)) (node (lf 1297071879269580816) (lf 9298010295745849426076) (lf 132507192058031) (lf 105565196386356)) (node (lf 468400752277372964) (lf 119310502125705) (lf 139105067180221) (lf 16107044950))) (node (node (lf 110510650499205) (lf 26941055115281) (lf 8255152219) (lf 3227973)) (node (lf 5838675991) (lf 106115288703145) (lf 132506789404901) (lf 10201423896)) (node (lf 811043) (lf 35738289143856) (lf 9445818464107210014928) (lf 12885590080)) (node (lf 128104984289417) (lf 876635) (lf 141304224686273) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 1925307) (lf 13758931085) (lf 3227925)) (node (lf 95667176464518) (lf 106114751766673) (lf 1859683) (lf 3228003)) (node (lf 7969822190145161576584) (lf 68723839311931) (lf 2056427) (lf 12080021539)) (node (lf 810742502202318980) (lf 680003) (lf 2023603) (lf 1925187))) (node (node (lf 2617319431) (lf 11611185293) (lf 12396644407632502292496) (lf 3326245)) (node (lf 10403094675) (lf 417811) (lf 9003074085041039229092) (lf 3342715)) (node (lf 10403111055) (lf 106115557138605) (lf 139104396091565) (lf 11274838056)) (node (lf 95668787273862) (lf 56630687948871) (lf 2072827) (lf 786516))) (node (node (lf 22541129293829) (lf 16040468655) (lf 46734814781461) (lf 3277117)) (node (lf 99516071190675) (lf 9002857885867424759972) (lf 9076870067985174806694) (lf 10470227992)) (node (lf 10805813393) (lf 1432179870104240174) (lf 1974385) (lf 12080283700)) (node (lf 97318121824421) (lf 128107668906181) (lf 9445872513900345131228) (lf 876640))) (node (node (lf 92919001391241) (lf 62125695672337) (lf 68725987057755) (lf 3211591)) (node (lf 10268893331) (lf 105565532881064) (lf 132506789404841) (lf 1277987)) (node (lf 29139809902597) (lf 106115557171377) (lf 9445818464106941382832) (lf 126456722931776)) (node (lf 8560118005452542083208) (lf 15705145538) (lf 3195139) (lf 16913358972))))) (node (node (node (node (lf 155655) (lf 483373) (lf 6241755205) (lf 3318163)) (node (lf 1207006482650996740) (lf 91882494582086001678942224) (lf 68725718556749) (lf 3195211)) (node (lf 18143619751945) (lf 4094124083) (lf 132506789159081) (lf 1638556)) (node (lf 88253503491431971867082756) (lf 141300197695665) (lf 811091) (lf 1638595))) (node (node (lf 4630814725) (lf 7315267629) (lf 5436465223) (lf 3293463)) (node (lf 114910844559501) (lf 132503030800529) (lf 59930162520133) (lf 3260781)) (node (lf 12550643867) (lf 68723570810925) (lf 68727060930637) (lf 688163)) (node (lf 56628003282983) (lf 1859779) (lf 9224480056518695862450) (lf 16913031292))) (node (node (lf 9597689991) (lf 3288719399) (lf 132505178546321) (lf 3162411)) (node (lf 29138736029715) (lf 1482805) (lf 1892455) (lf 98965710602256)) (node (lf 1564815) (lf 139101174472861) (lf 9298240007368015970476) (lf 11275075624)) (node (lf 26940786663461) (lf 127007083520135) (lf 68727732019261) (lf 16107044948))) (node (node (lf 9740061028098481635332) (lf 1450033) (lf 50583239688212) (lf 3244351)) (node (lf 99516339626117) (lf 4228276247) (lf 7584161895) (lf 13087473688)) (node (lf 88521223381137) (lf 1564859) (lf 508967238012370992) (lf 12080472116)) (node (lf 128105521160359) (lf 8560262138234951729288) (lf 9445872510601273245884) (lf 15301697636)))) (node (node (node (lf 1204357) (lf 876603) (lf 6241755149) (lf 3211529)) (node (lf 112710479126669) (lf 132503030849705) (lf 14832730268) (lf 3178833)) (node (lf 17593863929864) (lf 4501284810151336230938) (lf 893035) (lf 15302099044)) (node (lf 125905692598437) (lf 9445602264933595545760) (lf 2023669) (lf 1597526))) (node (node (lf 13221601413) (lf 4094009357) (lf 1712209) (lf 3293467)) (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 57731139018789) (lf 3285391)) (node (lf 121508719763613) (lf 11658900736126696718380) (lf 110016382146554406048989228) (lf 15435874339)) (node (lf 6912598055) (lf 11953868503918561476612) (lf 138554908639412) (lf 15302459492))) (node (node (lf 11208417415) (lf 3154436111) (lf 6107603027) (lf 3309867)) (node (lf 46730922074117) (lf 32988906012692) (lf 495453140528414758) (lf 9664380944)) (node (lf 53328528744465) (lf 139100905906333) (lf 13503521126143666798638) (lf 15771959336)) (node (lf 57727649128487) (lf 119310502125765) (lf 68727664902204) (lf 15435874390))) (node (node (lf 110511187370119) (lf 62126769446959) (lf 5839044630) (lf 3350935)) (node (lf 47830433718291) (lf 4161159190) (lf 62129454227497) (lf 10201333784)) (node (lf 303139) (lf 35738356260897) (lf 141303419347153) (lf 12885450816)) (node (lf 128104447385737) (lf 745549) (lf 17249050865) (lf 15435915366)))) (node (node (node (lf 1597587) (lf 1925293) (lf 15906513101) (lf 3244301)) (node (lf 9731956871) (lf 106114751766697) (lf 6510313504) (lf 3342685)) (node (lf 6789122479188201341064) (lf 9224227824150620029082) (lf 1941739) (lf 16107405424)) (node (lf 99517413499013) (lf 1597507) (lf 2007219) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 53331750395921) (lf 3178789)) (node (lf 3422740499) (lf 3959857203) (lf 468429893160960036) (lf 3187075)) (node (lf 8117414157133615939732) (lf 103916399665309) (lf 132507057823949) (lf 16912449571)) (node (lf 127005338443943) (lf 918844288368394372) (lf 8389615675) (lf 16107765872))) (node (node (lf 1122313) (lf 11879702695) (lf 14161559698) (lf 3178813)) (node (lf 10182981044251920580612) (lf 103916265447589) (lf 9076870068535266394278) (lf 15771762704)) (node (lf 1297089471455625232) (lf 1564735) (lf 16175194287) (lf 12080144436)) (node (lf 468396903785332744) (lf 128106595147913) (lf 141304224653533) (lf 16912449622))) (node (node (lf 92919001325701) (lf 62125695672361) (lf 549489738181656602) (lf 3260741)) (node (lf 5838659603) (lf 106115288703129) (lf 128108608659657) (lf 15771828248)) (node (lf 1351717) (lf 35738289143840) (lf 9445818464107210014896) (lf 12885606464)) (node (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 141304157569216) (lf 16107044971)))) (node (node (node (lf 2483101701) (lf 128655344124076) (lf 15906611405) (lf 3293461)) (node (lf 1187857) (lf 132504104607917) (lf 6913040483) (lf 3309923)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 1941613) (lf 12885426211)) (node (lf 1026915284316102788) (lf 811075) (lf 2056419) (lf 1925315))) (node (node (lf 4764803079) (lf 15906218149) (lf 12396716465226540220432) (lf 3162407)) (node (lf 10403111059) (lf 12550840499) (lf 8707908163813707907236) (lf 83572547584016)) (node (lf 1269911) (lf 106115557138589) (lf 139104127590605) (lf 13087604776)) (node (lf 126455515512999) (lf 56630151012359) (lf 16980598971) (lf 15301640276))) (node (node (lf 22541666164741) (lf 12819226791) (lf 51132995510293) (lf 3309885)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 1908841) (lf 10200834072)) (node (lf 12953329821) (lf 12953575611) (lf 62129722499121) (lf 12080300084)) (node (lf 101716168335525) (lf 128107668971721) (lf 9445872513900345131196) (lf 1925216))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 68725718605909) (lf 3227975)) (node (lf 10268893319) (lf 101716906541208) (lf 128108608430249) (lf 11275567144)) (node (lf 55528894308389) (lf 141300197728441) (lf 9445818463007429755056) (lf 12885778496)) (node (lf 8560118009301034123400) (lf 1679437) (lf 3227907) (lf 138554572243056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ea224c3df0891 0xef423445bb8a2a 0xb6c2cb82e49003 0xb96073819105b7) (w 0x672401c44d08d5 0x1182402c0e101c6 0x87a403c5cd0b06 0xf92404c35f06c6)) (q (w 0x1074049480b89fe 0x179c2c885e2901b 0x179e06882ce8bc7 0xbdc16f480f856a) (w 0x3440844811867e 0x12fc2c984c49027 0x13160d282ec897f 0x20562ce85a309ad))) (q (q (w 0x11aa40bc0f50211 0xad417748198b16 0x20762de85dc9037 0x4ca40fc44d08c5) (w 0x62410c12501be 0x70a411c0fd01fe 0x14d43b1482584be 0x1cea413c76b0eda)) (q (w 0x472414c2f905ee 0x127c266482b82c6 0x20ae17d882a905b 0x20be2de85f10bc1) (w 0x1a1a418c55704c9 0x1abc35348338d72 0x20d61b281488d4f 0x20ba41bc5bd0bc1)))) (q (q (q (w 0x1de241cc3410b56 0x1bc2415c7471056 0x58c41a483b8a0a 0x1b8417a86e4906b) (w 0x16f42ef483d9052 0x64c3f4821e907f 0x138c3ec4841831a 0x18ae35c862a9087)) (q (w 0xb7a422c15b0291 0x188c07d48478b3a 0x212614b821e8c47 0x212e38182fb0dfd) (w 0x93e129824f05d9 0x1792426c2b505a1 0x178a427c4790a3e 0x181c31348518a6a))) (q (q (w 0x1d5417d87388c0f 0x1a6434546279052 0x20a610883f70c9e 0xe32429c2c105bd) (w 0x63416d4855854a 0x21662ab857690af 0xd941c9485b8a6a 0x182c328485d82c6)) (q (w 0x162425b46518422 0xd342d585e090bf 0x1c24071875c90c3 0xf9c20983e890c7) (w 0x122c29d85e290cb 0x21a6226846490cf 0x21ae37c84ed0de1 0x1de2436c2a50401))))) (q (q (q (q (w 0x147c2f1486f82d2 0x21ce0b1811690e3 0x84243ac58b08c9 0x6e40ff464f8c9e) (w 0x634100487789fe 0x38c08f4879852e 0x1e3c411487b82d2 0x208e3c5882290fb)) (q (w 0x21fe0b483470729 0x47a440c07f0231 0x20cc356488381c2 0x5dc0ea483387ee) (w 0x221e35a85fe910b 0x151a444c00b0c96 0x222e25d84c1047e 0x223619c834b043d))) (q (q (w 0xfdc00588870d11 0x223e15a82cc910f 0x12d2448c6b50d11 0x54c24d48938b02) (w 0x225e29f84ba912b 0xbb244cc53f0979 0xd3c10f489b856a 0x182c304489d8676)) (q (w 0x11842c384b28c13 0x11841d484ba8c17 0x214e06f8852913f 0x13bc450c17f03a9) (w 0x229622684689147 0x229e12b81e10379 0xdea454c5c1043d 0xd0c40448ab8646)))) (q (q (q (w 0x22b60af83950726 0x126a457c4390931 0x17fc00548b1885e 0x162c23145ff8c02) (w 0x184086460185a2 0x22d619185d09167 0x87a45bc4090b99 0x34442648b9836e)) (q (w 0x22f61d687ae9177 0xb3a444c8890421 0xc8c06888bf8b0a 0xc8c45f48c1916a) (w 0x52c1c548b5916a 0x192e3258210917f 0x1732461c58905d9 0x12ca462c4630b06))) (q (q (w 0x1a241fb48c78b02 0x2326198821e8d13 0x232e1a48337043d 0x1184466c5830ba1) (w 0x234614c821e919f 0xb7a469c2811145 0x344168423b8476 0x30606082c491ab)) (q (w 0x12f2162c08b0275 0x54438148d78a82 0x17ec2fc800a91b3 0x17ee18c838a8bf3) (w 0x22a246dc0f508d9 0x5cc46a48a98a3a 0x18436748dd82de 0x23861d4846091bf)))))) (q (q (q (q (q (w 0x17b2471c0f10219 0xad417848e58b7a 0x23a62c582f091cf 0x33408748eb88da) (w 0xb3c2c285d091db 0x18a635b862891df 0x45a478c0730151 0xc9c2e748f381d6)) (q (w 0x22c47848f58a52 0xc4e189835091e3 0xdea130c2610139 0xcf4464435184fe) (w 0xb442c484b49193 0x15f420b857691ef 0x23ee2c384cc91f3 0x177c1c785411011))) (q (q (w 0x202247ec5bd0682 0x23fe1c78395053a 0x4ea480c0990159 0x156410f4903811a) (w 0xccc1a1821e920b 0x241e1d484c28687 0xb72339c6b90ce5 0x85610a82bf033e)) (q (w 0x1342484c17705b5 0xa4c1c9490b8b0e 0x243e03c8882921b 0x1372488c5210b9d) (w 0x38c16d49138776 0x17842d082de922b 0x11842328479018a 0x68c1dd84d8922f)))) (q (q (q (w 0x242e485846c9233 0xb6a48dc127062d 0x2422014c0290056 0x49c09b491d818a) (w 0x248627587b0923f 0xb72491c5350bbd 0x1362492c5930b46 0x168c17049278b62)) (q (w 0x9742f649298b26 0x1826304800a9257 0x1faa496c5b109ad 0x2b2497c4f309e2) (w 0x127c2674931812e 0x8ee11d82e09267 0x1342484c3191211 0x22a42f64935893e))) (q (q (w 0x1b3414187c6926f 0xd1419a821e9273 0x84c10c83549277 0xfdc448867486ab) (w 0x149c49ec3b11123 0x13cc3db493f8a42 0xcf414f83949283 0xb411e819e9287)) (q (w 0x2036017880c847b 0xf2a026c04d04c1 0x14642ad42618746 0xf261d183c88797) (w 0xee21d2c3a508ad 0xe841db43b98742 0x115e28b8544876f 0x3022a2c5170a8d))))) (q (q (q (q (w 0x38c40840c1862a 0x14ce2878532862b 0x14ba298c50f0a61 0x5c40d9452f8a1e) (w 0xec61cc83b08367 0xf121e1c39b0785 0x5bc0c343c58736 0x151e288854e830f)) (q (w 0x15421d7c399075d 0x144c250454f8a22 0x6260b781888943 0x21ea0c5c16f0315) (w 0x1c443b455185ee 0x204617a88788ab7 0x235a43bc5a91131 0x59c47848798b52))) (q (q (w 0x22660b288fe90f7 0x23f246bc50f127d 0x16ac48b48f18b52 0x1816302800a91fb) (w 0x2a2fec5fd0015 0x191c108400b8c06 0x191e32482108c07 0xfda108c64d0421)) (q (w 0x1a1c1fb46498d0a 0x1a1634583f68c9b 0x12821fbc68d07ed 0x1a8425046878d3a) (w 0x1a3634f84a08d17 0x16ea250c69b0941 0x1aec2dd469b8d7a 0x198e35b86628b77)))) (q (q (q (w 0x180a31fc6b70c7d 0x1adc32446038d6e 0x128635b84a08c93 0x17f232cc6b90cb1) (w 0x1ae432345fd8d72 0x193635c864c8c8f 0x18e230ec6b50c39 0x1ad432146398d6a)) (q (w 0x19d635a86748c87 0x1a1a33fc6b50cfd 0x1abc33b46878d6a 0x2e357800a8cef) (w 0x1842108c6af0421 0x1a6430f46118d32 0x18be34c862e8c3f 0x1a0233cc6990cf1))) (q (q (w 0x1a6430246818d32 0x1a1634c86848c0b 0x18f2336c66f0cd9 0x19bc309463d8cde) (w 0x188633786208c27 0x62330c66f0cc1 0xe8400c466f8f3e 0x1a6639180188743)) (q (w 0x621cbc3970031 0xe9c00c43a38746 0xfe61fc8018874f 0x6234ec73f0031) (w 0x1e1c00c469f8f2e 0x1abe3c580188d43 0x6235ac7710031 0x1e8c00c46b78f4e))))))) (q (q (q (q (q (q (w 0x1aee3c780188d73 0x6235ec7990031 0x1e4c00c46e78dce 0x1cfe3ac80188e47) (w 0x62364c6c90031 0x5c1fe40198e0a 0x4600883fc802f 0x1a2a00ac01507f9)) (q (w 0x5d434643fd82ea 0x12860ba84a08d17 0x235a343c1750d0d 0x17c4478468d8732) (w 0x1d660bf88f68e0b 0xb323b8c17f0971 0x1eba3c3c17f10be 0xadc444478b89e2))) (q (q (w 0xac0cf478f8572 0x682015c2e10476 0x13fc2ad81fd046a 0xad416741a18372) (w 0x64c16082e08477 0x1e5e2a985768f27 0x13b43b1479989fa 0x13b43d7479f8ed6)) (q (w 0x1fb427687fe8f47 0x1efc27687c68f4f 0x138c27687f290bf 0x23c60bf82cc91af) (w 0x2ba47bc3630725 0x23c247fc08f0886 0xbba48bc9110b0a 0xc416e493f8566)))) (q (q (q (w 0x85610a82bf0063 0x4ea4a2c671075d 0x17324a3c2db047a 0x221a4a4c4b50b02) (w 0x126a443c451089e 0x5dc25b494b886a 0x1184062858705b6 0x8fc22b494d88ce)) (q (w 0x21d4167494f883e 0x69c0d6888892a3 0x180c32b832c834f 0xafc10a82de835b) (w 0xa74148821e842b 0x254e07685fe853b 0x2556218843507ed 0x255e0ec82eb0215))) (q (q (w 0x4824acc0df0d5d 0x6ac49940b5816a 0x126c42785688243 0x256e15f891a909f) (w 0x25761c8829d0b7e 0xdea4afc3650721 0x221c23149618502 0x258e2488431086a)) (q (w 0x259602f8059020e 0x259e28785110ac5 0x25a60b8816f03a9 0x6040d480c91111) (w 0x76c0ec895702f6 0xc2c186847692d7 0x221c304896b12aa 0x33c06481a9034a))))) (q (q (q (q (w 0x10d44b2895703b2 0xb8a185c4910862 0x11de0628103127e 0x182249fc40908cd) (w 0x43406780c901e2 0x3240844957821e 0x164304496b81da 0x255e4b5895700be)) (q (w 0x3b44b5c2bd05dd 0x25be23d846092db 0x15a44b8c51f107d 0x15a423c887092e7) (w 0x25c425948718936 0x25c61cc839f0f2a 0x11dc4b1802708cd 0x76c0ec81770352))) (q (q (w 0x25c44b9849112ca 0x11ec24b44778b56 0x21c44abc95712aa 0x11de2d5897108ee) (w 0x25c423b830b092d 0x15a42de85e108f2 0x1f342d5883f0a3e 0x17c43dd896912ce)) (q (w 0x107c22b430b89e6 0x21c60a8877688ef 0x1e54232891d096d 0x255c1ce8399073e) (w 0x13cc0e281010602 0x16ac2de8871109e 0x1eec4b389690616 0x12044a5430b89e6)))) (q (q (q (w 0x12d40c083ae90e3 0x107c2f0491d8966 0x5400b86b49297 0x12c42b449578022) (w 0xc641bd870292c7 0xc2c1a0834d11b2 0x23660d482f08617 0x25960458075015d)) (q (w 0x1582498c06b1261 0x17c44af49718a3e 0x25d623c882e92e7 0x1cb24b9c26712e5) (w 0x25de0b78175096a 0x59414089730eed 0xa0414187770d9e 0xd3438149738616))) (q (q (w 0xa044b989798682 0x3c44a9430b8616 0x25ce29084b292a7 0xe641cf87950f4a) (w 0x25ee241849a8f2b 0x180c4bec6570651 0x19444aa497f8612 0x173424d85b50612)) (q (w 0x120c4a449818ba6 0xcfc38c49838a42 0x261e2da8954930b 0x16d4184864912f9) (w 0x174c2e68431086a 0x260c290817b0ad2 0x19a24bec48312ce 0x846182835d0422)))))) (q (q (q (q (q (w 0x19a64b389550931 0x16042da88911239 0xde412a89809123 0x14844be817b0ac6) (w 0x260624189671306 0x174c2e6851512fd 0x262628a85cc92ff 0x76c25c805f075d)) (q (w 0x9541bc83289317 0x262c0bd854f0416 0x19c4356891d093e 0x19a4324864d0cc2) (w 0x24442e6847d0922 0x158c21884351122 0xca64b385210ad2 0x17422a7c2bb0b19))) (q (q (w 0x120c3dd464d8b6e 0xa04136827712fe 0x1f342908729058e 0x26040a8897c8cd3) (w 0x1f343eb86690652 0x13cc16387950e52 0xe64230430b8616 0x17c441f4329873a)) (q (w 0x1e560af895e8cd3 0x1a8c29848918be6 0x89c48ec50f0c92 0x257e2f9895e92fb) (w 0x1a3a4c0c0250971 0x262e21f868f8c92 0x19ea4c6c2270a61 0xe6401283af0c12)))) (q (q (q (w 0x17e430d80d8931f 0x264628984b481b3 0x264e124824705e5 0x26224cac24905d9) (w 0x5bc0eb49898a1e 0x8942e9499782e2 0x14ac1d5860a9333 0x193618e864c9337)) (q (w 0x17324cec4fb0af1 0x267e2958401118e 0x24ca4d0c04309a1 0x43a4d1c24b048e) (w 0x12d24d2c05f019e 0xeac44349a7893e 0xca6194846308ce 0x26824c2c3411309))) (q (q (w 0x10041d749a18082 0x26ae202898c9353 0x12ca4d6c5530af9 0x6044c049af893e) (w 0x101c20684b89303 0x26ce206897c9363 0x143c4c686510d55 0x17bc2f88782936b)) (q (w 0x26e6197830e936f 0x26dc3ff85f30f09 0x26ee20684b2936f 0x26424dec49f1341) (w 0x12a42c649918a1e 0x231c2e749bf8b8a 0x270601a83a0918f 0x1a7a471c05911c5))))) (q (q (q (q (w 0x270e0088017002a 0xbc24ccc2271331 0x13ec1f249c58392 0x27262d587c8938f) (w 0x12ca4abc78112ad 0x20fa259c50f0a26 0xd2e2d5834b0a7a 0x20da4e5c419006d)) (q (w 0x27362d588378bde 0x273e2008405100d 0x111c4b289310d3d 0x274624184969263) (w 0x1742498c15d1261 0x9cc32749d38b6a 0xd344e649d584d2 0x125c24187d70e16))) (q (q (w 0x275e3dd830b0faa 0x275e4eb8479092d 0x5c00880150d75 0xaa444849d98fa6) (w 0x1c2c3bb86cf067e 0x1f544eb8151029e 0x113c230430b8616 0xa4c404893693af)) (q (w 0x134249bc5f3053e 0x127c27281210856 0x154c47c49db8356 0x17cc2a9893709f6) (w 0x277e2aa84da93bb 0x87c446853d0bbd 0x278e00a89c093c3 0x15a24b7c44f12dd)))) (q (q (q (w 0x10dc24d49e58a42 0xa7c149821e886f 0xd2e1a5880893cf 0x3a24f4c5a105c1) (w 0x279c1c640e9825a 0x120c290860a825b 0x5c00a86b88c17 0x16d42e649eb8ff2)) (q (w 0x27be192837a93db 0x136426a82630379 0xc601882de93e3 0x27ce0bb81ab03a9) (w 0x27d614a80990155 0x27de2ab83690bd9 0xde2096c2150259 0x5cc17842159326))) (q (q (w 0x268c1bc49f982e2 0x18e40c349a386b6 0x19e435449fb8046 0x94354c52f0762) (w 0x201a4fec4630462 0xbb24ffc52b0756 0xbc2500c35b035e 0x18144a98a038362)) (q (w 0xf0a502c64f0c96 0x1332503c4cd0362 0x1264504c429084e 0x9e613c837a9417) (w 0x1c22506c51f0ba5 0x13ec26a4a0f8906 0xc8c2e74a118aa6 0x285607182de9427)))))))) (q (q (q (q (q (q (q (w 0x177250bc3a50b4d 0x154c49b4a198a6a 0x14dc2bf49378b62 0x1d2427687509437) (w 0xe342b68668943b 0x287e47285571276 0x15a2510c5f111c9 0x10e424d4a238872)) (q (w 0x58407f811c944b 0x9741574a2780d2 0x250c404838e9453 0x46c024811e9457) (w 0x28b649484c08093 0xec2517c42f07c9 0x200a518c5f90ce2 0x2340574a3381d6))) (q (q (w 0x28de25184bc946b 0x22b21a5c34b143d 0xcce44c8333053a 0x22660b2829d0715) (w 0x1d0a456c1771291 0x138425a4a1f9006 0x26641bd44e1893e 0x5cc1764a39864a)) (q (w 0xc8c48b4a3b82e2 0x220e03b8882947b 0xb6c16f82c11381 0x28fe0a881089383) (w 0x1e22520c5ef0bb9 0xb6a521c39b114a 0x153a522c2f90326 0x290c3c64a478612)))) (q (q (q (w 0x292e0ee84d69493 0x178a3c9c5ad0f25 0xa9443f4a4d868e 0xbec0b1811a90ff) (w 0x64c17a82da949f 0x16f41a285de94a3 0x27da529c5410b52 0x5844404a558b7a)) (q (w 0x58403e81169103 0x296613f837894af 0x12f252dc41b08ad 0xedc2604a5d8a6a) (w 0xa9c2be487790ee 0x298606282ce94bf 0x1632531c14f115d 0x20241c54a65856a))) (q (q (w 0x28662d48a1894cf 0xf1c25181b9124d 0x29ae0c982e094d3 0x20762d485351039) (w 0x1512030c061021d 0x128c2604a6d8486 0x248e2d4892294df 0x1512538c5bd0bc9)) (q (w 0xa042b34a738482 0x29de19182cc94eb 0x2ba53cc0eb05dd 0x248a53dc445011e) (w 0x295253ec5bd069a 0x5dc25f4a558bde 0x2a06241846094ff 0x2902541c0eb05e1))))) (q (q (q (q (w 0x29062d485bd0a6a 0x1792542c2510a8d 0x3741704a8788f2 0x205a544c5ad0326) (w 0x20641784a8b81a2 0x4400b86ae951b 0x256a547c7c5002a 0x22a4465895b86ce)) (q (w 0x2a461508295043e 0x2a4e06d80e10d5d 0xbc41ac80b31111 0xb7254ac2ed1402) (w 0x212254bc193057e 0xa3c2bb48498516 0x2a662f1889d0aaa 0x135254dc44d08d9))) (q (q (w 0x16c426d4a9d8b62 0x67254fc55309b7 0x95c0fe4aa1806a 0x2a8e44682d90402) (w 0x2a9606580d30c11 0x1b9a553c483119d 0x1bdc0088015002e 0x3d440c82ee9553)) (q (w 0x904188821e9033 0x27aa555c5e10bba 0xb3a4f5c7f90022 0x1fc238478f8f1e) (w 0x262a556c1170236 0x124c2da8405084e 0x120c2e885d308d2 0x117c11d498b889a)))) (q (q (q (w 0x3e446c8188955f 0x193c32586050c72 0xb3411685d29563 0x1142364ab3864e) (w 0xf1255ac0f905e2 0x5cc53b4ab7884e 0x1a142dd4ab982de 0x2aee1dd846e8b77)) (q (w 0x25da55ec28112d1 0xcfc37e4abf8a42 0x2b0e1a686fc9583 0x1a6606e80e50d31) (w 0x1262562c5211291 0x2a1c2304ac7829e 0x2b2607186fc950f 0xb8255ec4f31579))) (q (q (w 0x1a644e045a58b4a 0x20c55149c1911a 0x12f43928929124a 0x64c2d587330a6a) (w 0x6dc0dc89c09547 0x270625181fd0982 0xbc2565c19910f1 0x5c436f872901ea)) (q (w 0x16c44724acd82e6 0x184c0314acf8aa6 0x25a42a3827f0d66 0x133c26883bd03ae) (w 0x2b3c397861389d6 0xd5c3948abd0e6a 0xbdc38d871f1476 0x5c4566810105f2)))))) (q (q (q (q (q (w 0x5d40b78009000a 0x5c43094ad18412 0x5d40b78009000a 0x54c36146138412) (w 0x2b4e21784470932 0x15d428f853512ed 0x1524392850715a6 0x2b4e0ba8171099e)) (q (w 0x137c2718aa30e59 0x1b7c309871b15a6 0x2b44395872901ea 0x5cc0b882f10aba) (w 0x248c152812c8c27 0x16ac3998341071a 0x184c38f412d95a2 0x28ec2de8357025a))) (q (q (w 0x184e1ab8a3a825b 0x4b6096872f159e 0x1cb404181931381 0x13b4392871b0e5e) (w 0x1ccc26f84f309ce 0x4b439a8ad10b56 0x1c7c1a0838c9383 0x2b444b48abd04ce)) (q (w 0x28ec1ab812d0e6a 0x2b0c41f412d9382 0x5d40b784b50a3e 0x1c9a4b4c9c10b56) (w 0x17840628479103e 0x16ac3948ac3148a 0x1cb42de812d0e36 0x1792096cacd12d2)))) (q (q (q (w 0xdec23c851f0632 0x10e40a9849b0ad2 0x2b2452b4969850a 0x2af438d89f901d6) (w 0x17bc39a89690d86 0x4b42de85f10e3e 0x1ca24e0c5ab0e56 0x2704551c6df01ea)) (q (w 0xbe455149c193f2 0x2af438d89c11547 0x17bc38f873513f2 0x27e24e0c12d0be2) (w 0x11e42494ac381ea 0x15640db881495a3 0x1ccc54b82dd043e 0x17641788aa30326))) (q (q (w 0x128c0c984bd10f2 0x13b438d872f0e5a 0x17bc39a84f309ce 0x5cc0b889c109be) (w 0x1cba096c12d0b56 0x106c1db49c189d6 0x5cc226858c9547 0x120c40f4ad582ea)) (q (w 0x2b66241872695af 0x125a56dcad50e4d 0x2b66096873715b2 0x1c9c38d8abd1315) (w 0x38c03f811705f2 0x54c1b786fd0d86 0x1c843928ad90296 0x3ac56186df0e62))))) (q (q (q (q (w 0x1cdc51d817305e2 0x295a361c171025a 0x1b0c3954abd85f2 0x2b6627584ce8d87) (w 0x1caa361c6c30e51 0xc5437e4add8926 0xe2c0af86fc862b 0x277a56fc6c30e3e)) (q (w 0x13b455f49df836e 0x2afe09687370e5a 0x1c7c56183150dbd 0x168c2c987290d86) (w 0x20c34c8116862b 0x3ac07a86df02c6 0x5cc0b8855b05e2 0x1c7c15282f50e52))) (q (q (w 0x27c22adc7250d86 0x45c1ea806f0b62 0x58c17b8ac90236 0xbc407580f50dbe) (w 0x1b0c38f817302e2 0x1c9427d83150e52 0x1bc4f843158ab6 0x46c08b83d50106)) (q (w 0x16c40b182f71592 0xbc407580f50dbe 0x1c7c0b9817109ee 0x2afc25187290d86) (w 0xc5639283150e6a 0x2a5a1eac16314cd 0x156e17a85ad0662 0x1b0c38f8ac115bd)))) (q (q (q (w 0x156c42482f50c26 0x184e39986c30e3e 0x1b0c38f8ac910e5 0x27e44cb805701d6) (w 0x1cbc309871b09d6 0xd7234ccacd062a 0x10ac1e186830cda 0x5c451d84cf09a2)) (q (w 0x83410481750012 0x1a6417b86df1586 0x1c6c27586c30e3e 0x2618a872f0c26) (w 0x250c46488091219 0x20cc2a346139456 0x1cc439082090b6a 0x1cdc4bb85210a56))) (q (q (w 0x1344267842b025a 0x2439684e302ea 0x2b6c0b883150e5e 0x2ae438e40098e52) (w 0xf1c26c412d8012 0x270438d43158372 0x2b72295c2a5126e 0x199433983b1139e)) (q (w 0x171c1ae8461096a 0x2b5409682cd0b92 0x5d40b7800502e6 0x2438e820d0412) (w 0x2242002c727089a 0xb3438f83190a56 0x1ccc0b986fd025a 0x14ae004871d02de))))))) (q (q (q (q (q (q (w 0x45c09682fb0e3d 0x31437e808302b6 0x1cd4279884d0e36 0x28ec0b780050a56) (w 0x2438e82f101d6 0x16392817302e2 0x1c9c00288dd0dbd 0x1c72002c0090e3a)) (q (w 0x2382096c00911ba 0x90c22b452b88f2 0x4ec2d485c78846 0x20c238466d8bc6) (w 0x3ac339c11b022e 0x1a660b9817105e2 0x99c1b6838b0e3d 0x3ac08b805703a6))) (q (q (w 0x5c451d82f106ae 0xb3418c816f02e6 0x5bc0b986990e36 0x17920b8c0090e3a) (w 0x10741dc85a90a6a 0x118423c813b005e 0x198c1ae402f8752 0x28ec1b5832b0cae)) (q (w 0x834104820505fa 0x5c40b782cd000a 0x4b436f80090e3a 0x10c42dd41d382e6) (w 0x125c24c84750902 0x8163988721041a 0x1cbc39684e315a5 0x1cd42f78acf1246)))) (q (q (q (w 0x28ec1ab836f040a 0xc640e982fb0e3e 0x1cdc0b78171059a 0x5cc2c685b3000a) (w 0x1cac09686df02ea 0x1622680090e3a 0x1c740b7817305a1 0x56c00280c50012)) (q (w 0x1609686df0dfa 0x1c9a004c3190719 0x8e422b4005800a 0x5be0a8837a825b) (w 0x5c617d8077023d 0x2132002c0050e51 0xd41db4173818a 0x74e1a3886682eb))) (q (q (w 0x1a1a102c39f0d15 0xe7c1fe4209873e 0xe7e1cf84a0841b 0x26aa1fec42314d9) (w 0x17c4529441d8abe 0x195e2f78ace8943 0x24d20e9c5f503a5 0x138c4de466389c6)) (q (w 0x1a2e2f78a7c8d0f 0x2a2234cc5ad152d 0x13f44ef46c385f2 0x1bf627189a68dbf) (w 0x68238dc48713fd 0x16c44ee41a1801a 0x184e2f986128e3b 0x278238fc4ed12e5))))) (q (q (q (q (w 0x17cc1a547218b56 0x1c9627e8a988697 0x1b0a393c15f12b9 0x139409046c38582) (w 0x68603881a08243 0x266a38ec3fb0e39 0x100c4cf4729890e 0x1cb624389ce8e57)) (q (w 0x1c9a1a5c5ab0695 0x13c43f24727868e 0x138c36a472f89d6 0x5fc42647318da6) (w 0x3400980e88e67 0x11ec24083f68027 0x127c0bf84b681d3 0x1cde00b89e28e6b))) (q (q (w 0x4ea419c9210e81 0x21ce2f185c78b8e 0xc1405989a11111 0x75416882cd0492) (w 0x6ac15a889b05e2 0x8941664889800a 0x6ac15a888903aa 0x222400e82d09113)) (q (w 0x1444444ca49056a 0x6ac27281d70242 0x61416848dd893e 0x24360028a3091c3) (w 0x24d622a80ef08d9 0x7f4100825711a1 0xbb2468c1930d32 0x133a183c305060e)))) (q (q (q (w 0x92c12488c39186 0x250e07a810a8497 0x29324aec7e91385 0xbe450a49738be2) (w 0x265e077846a92ef 0x266e1fb847f08c1 0x267e0028609121a 0x26ae07b82bd05e1)) (q (w 0x270624388b708c1 0x142fc861b01a9 0x273e17c86729387 0x2a324eec6370315) (w 0x1e8c3db49df81ea 0x27862ac84da8f47 0x1c8a449c8931221 0x2412488c0ff01fa))) (q (q (w 0x24162d884dd0a32 0x5400880170d91 0x3e44e146c98dae 0x159a4f1c0f501ee) (w 0x17424f8c24704a2 0x53413c49f9864a 0xbb402080fa84f3 0x149441449ff85de)) (q (w 0x1425b84b50812 0x28ae34183c4942b 0x125a2f3c2b70bcd 0x69a518c4990806) (w 0x142fc41a7800a 0x2e002800a8bf3 0x221a2fec0050bf9 0x143044887800a)))))) (q (q (q (q (q (w 0x17fe00285fe8c13 0x193a302c0050c09 0x14328464f800a 0x192e002864a8ca3) (w 0x191a301c0050c05 0x141944647800a 0x25fe002897e8653 0x2752414c0051051)) (q (w 0x140d649d5800a 0x36600280d8835b 0x26d24c7c005131d 0x1410849b5800a) (w 0x254e00289528423 0x2a52502c0051409 0x143c74a3b800a 0x29360028aa48f1f))) (q (q (w 0x6ca002c0051561 0x193a322c6050c8a 0x10242984a538c0a 0x29b62fc860c94cf) (w 0x181431d406580ca 0x11d42dd4a7d8312 0x1c8a2ddc58d0652 0x1f7c00b8011002a)) (q (w 0x14ec22085749513 0x2a5e30483f6952b 0xddc1bd835913a9 0x119c16588cc9533) (w 0x107c5544aa58906 0xd042d586691072 0x2ae60b583909563 0x11e424185e50df5)))) (q (q (q (w 0x2b060bf82d0957f 0x147c29084c30de1 0x1772561c5a30b2e 0x2b262de88e50b1e) (w 0x168c2ce84ff09ad 0x90c120813a959b 0x90e45c84da8483 0xb34167802314f9)) (q (w 0x2b3e05989c294fb 0xbba489c1a31225 0x1d3a569c2b501ea 0x13c456ac7f9054a) (w 0x24c0994adb89da 0x46c337807f017e 0x1c544878049023e 0x85c06280d10dee))) (q (q (w 0x16a42ef4add87f6 0x1bda56fc5170a3a 0x31406880eb0236 0x12f2570c81f1006) (w 0x145c1fd84bb02ea 0x120c23141758a36 0x120c2f187fc95c7 0x12fa572c51708f2)) (q (w 0x135c26a81dd079e 0x2b9e28d85170a32 0x12ec0ee83cf09b5 0x1464573858f097a) (w 0x19c2573c51b0a2e 0x117c4d482510c06 0x12e42b485630042 0x252445181db0eb2))))) (q (q (q (q (w 0x148448b8327063e 0x148425c49a982fe 0x7240b9811695d3 0xad4177889b01d6) (w 0x13d426b417380ae 0x14640f68a4a95d7 0x14c26a4a4b8a36 0x146c28c8aed89ae)) (q (w 0x2bc607186f695df 0x19fe344867f0789 0xc2579c0e30e29 0x762018c58f0b3a) (w 0x6ac1764af58356 0x2ec08f4af7856a 0x13ac56a4af9823a 0x53c24d4ad589ce))) (q (q (w 0x154419f8aa915ca 0xf6c54487c50e2a 0x2a84217817507b2 0x85c25d84bd0aea) (w 0x1b2428d85170a32 0x1ed20bac3fb0552 0x12f20bac1750a02 0x99c0ba857113e6)) (q (w 0x2b543a7851b0a2e 0x42e068810a82eb 0x17cc28c851d0bd9 0x5d61b281750b1e) (w 0xf662418aa508c1 0x16d423182cb0ba1 0x10c41ec893d089e 0x2a242418493086a)))) (q (q (q (w 0x1fe43ce850d07f6 0x1f140ea817d0ffa 0x16b42d481ab0ed2 0x1d3c3fc84e904ce) (w 0x27621ecc7e902ea 0x1da21edc3fb10d2 0xf6c0628add05b6 0x131c28583dd0f8a)) (q (w 0x5dc25e84c30752 0x13a428d851703aa 0x1d3a1eec74f0ff2 0x1a3c21e450b8356) (w 0xf6428583dc8aa3 0xe0c3f4817504ce 0x1bda1ecc389070e 0x3ac07a80c5155a))) (q (q (w 0x1f4c4018165103e 0x17721eec7c50906 0x2b7c2d48347091e 0xfec28e83dd0ffa) (w 0x267a1eec7df0a2e 0x3e421a8461004a 0x200440f81ab1356 0x1f4c4018493089a)) (q (w 0x2b7c3fe8a8915ca 0xfec3e283dd06fa 0x85c157879d0a1a 0x1fa40ba87f90436) (w 0xb820bac3d90e9e 0x5fc3b482f715e6 0xdf613381d502ee 0x1f4c0d589df0dee))))))))) (q (q (q (q (q (q (q (q (w 0x13942f6858f0b3a 0x147428c83650e9e 0x6ac4ef43d982ea 0xfec5798aa907bb) (w 0xe0c0bf876905b6 0x14843a784e102ee 0x1fe40ba85f10ffa 0x27641ec83870be6)) (q (w 0xeec517417587f6 0x177c1a3871487b3 0x145c2f88a210b1e 0x142e28e851906ca) (w 0x1f12347c5211445 0x120c3e249f39006 0x28be1fd8a890926 0x28ba552c31f0475))) (q (q (w 0xfec3648a890872 0x5d415287f90546 0x5d428587fc82eb 0x142e2d885ec82eb) (w 0x142a364c6091455 0x1fc41b285190a3a 0x13fc3da4a2b82ea 0x2b560ba87f1145f)) (q (w 0x154256eca9b0f89 0x1e74286847f0906 0x15a42b18429118a 0x15463fe85210e36) (w 0xc2a56fc5ab0f8a 0x17945448479103e 0x154428b83fb0a3a 0x15461fd895d15be)))) (q (q (q (w 0x1da416d80c50f8a 0xfec4ae817702fe 0x117446d87d295bf 0x11e426e894d0776) (w 0x1c540cf89470062 0x1da42a880c505b6 0x7540d187c51176 0x99c27b895d15be)) (q (w 0xe1c1c1851b0a32 0x5d43f887f90712 0x1d3c1fd8aa909be 0x86c10b82af013e) (w 0x2b543da8a2b0ae2 0x154657781bc8063 0x28ae178858b11b5 0x13541dd80f515b9))) (q (q (w 0x16c428c851b0fa6 0x2aa40ba87f10062 0x163c525403187f6 0x146c28b84bf0976) (w 0xe045728a889497 0x1184062811f0712 0x2b9c52583a908ca 0xc43e282fb0106)) (q (w 0xe261fd81750fe2 0x12f2525c4fb0f69 0x5fc26b87e90b1e 0x7640ed81a302ee) (w 0x2b5628d85170a32 0x2a8625e8aa10975 0x2b7e28d8517042e 0x24b628c851b1259))))) (q (q (q (q (w 0x1542573c1750fe2 0x2bbe3f484bd0b1e 0x68c0ea817702fe 0x145c10d826715ce) (w 0x5d43f882a50e9e 0x154426b4ae78a36 0x1fa456f858f0aa3 0x86c1528ae715b6)) (q (w 0x146c0ba87f1058e 0x11343e94ae78a32 0x1d3c1c4c7c50712 0x2b6c27987b50fd2) (w 0x2bee22687c495b7 0x28821c4c3890f69 0x3843374afd8b62 0x52408b80bd0252))) (q (q (w 0xad417880eb02c6 0x68404e892d0346 0xbec1c487b50106 0xd9410e821b0546) (w 0xb1c0ba87f10062 0x228c0bb8aee817b 0x145c10d81a303aa 0x2b721c4c51b0e9e)) (q (w 0x136c1dd817305d6 0x1ff20b9c5190fa6 0x5cc1c385df1352 0xdf40bf82cd0632) (w 0x163c56f895d056a 0x2b541c484d7102a 0x2f43a782af02da 0x99c57387f915b6)))) (q (q (q (w 0x86c28c851d042e 0x146c28b850d07f6 0xb1c01881750fe2 0x5ce06587c4817b) (w 0xdf60ba8a4b0fe1 0x1ed21c4c4df1351 0xe243f484db89ee 0x1fe42d88a210ffa)) (q (w 0x143428c826706fa 0x2f40ba87f106ca 0x3dc235437d8e9e 0x2f4517837c8713) (w 0x229205ec1750fe2 0xdf63e287d30776 0xc405e8af30ed1 0x45c1c082da902b))) (q (q (w 0x1d3c0ea8177102a 0x6f4027804b09be 0x137426a81a303ca 0x2f43b482f70b62) (w 0x99c28d821b0a32 0xdf40ba87f10062 0x13ec27f82ac8063 0x2f6018821b042e)) (q (w 0x86c28d85190aa1 0xd343fe41758b62 0x5d405e87b48703 0x1fa442084bc817b) (w 0x146c28b821d0436 0x1376578871482eb 0x146c10e82171209 0x15440f28a9c8aa3)))))) (q (q (q (q (q (w 0xdf405e851b0a32 0xc644bb8714817b 0xb7c0f582e286fb 0x1bdc07a8109018a) (w 0x1e0418c836f06fa 0x5443ef45518062 0x45a40ac0310f02 0xdea420c08315e6)) (q (w 0xc43c08267102a 0x17fc22a846a902b 0x192c3ce82f10362 0xbac51d48a38a1a) (w 0x60c0c288a301f2 0xdd416682cf06b2 0x2804133879d0a1a 0x1e0405e87f1056a))) (q (q (w 0x32c2ff48a38062 0x2ad440f8461004a 0x1f142f2844d08f2 0xc8c18d864b0ffa) (w 0x147445183190642 0x28043ce85170a1a 0x1e0405e87f1056a 0x14ac2f2492d8062)) (q (w 0x1f142d4844d0976 0x147418c83230ffa 0x223a295c51b0a2e 0x2a9c3ef49a982ee) (w 0x16a41d487c50ffa 0x14ac4d484bd097e 0xc43c0851b0a2e 0x15a43fc452b8fa6)))) (q (q (q (w 0x15ce133842f0ae6 0x15d436b842f1129 0x1e0428b8519054e 0x10bc24945758062) (w 0x17fc06988e0912b 0xad4500864b1353 0x1434235868701ee 0x1fc401887810f3a)) (q (w 0x26a2517c44d017a 0xbbc55a864b01ee 0x1f1422682b51402 0x14341ba83210636) (w 0x2f43f882670f3a 0x1f124d4c0310f02 0x1e04190831b145e 0x14ac3f487d30062))) (q (q (w 0x14ac3f487d31146 0x28be0c8866e8a57 0x2af40fe80ff01fa 0x1c5436b80e300fa) (w 0x99c17c837b02a6 0x1bda525c0310f02 0x99c3ef8a4b02de 0x14ac3b480310f02)) (q (w 0x1fa42d681749497 0x1ed417c884082eb 0x11ac40c80eb0dee 0x1da413383790296) (w 0x1f7a420c0310f02 0x1e04420836f13a2 0x2bec3fe87c50062 0x1bda420c7690b56))))) (q (q (q (q (w 0xdf61be85511032 0x4222a8c023030d 0xd641b7864b13f6 0xbe437b80f505de) (w 0x14340bb822903fa 0x1f7a4fdc769038a 0x7f256dc36f0932 0x1bdc17c811705aa)) (q (w 0xbbc0a580eb01ea 0xc43c0826706f2 0x292c420837d0566 0xb5629587690fa6) (w 0x1a141dd845308d1 0x193c2178a0907ca 0x8c416a835915b6 0x12dc25a83a90812))) (q (q (w 0x127c3ce850d13f6 0x21041be82b31402 0x1fc40ba84e31496 0x1e042958769017a) (w 0x19ba16ac7d30062 0xb540f8802900e2 0x210418c837d0582 0x14ac3b487d31496)) (q (w 0x8c425a41f18f6a 0x20c3da42d58452 0xc6c190865086fb 0xb8407183528a57) (w 0xd4e10e821705ba 0x18a311c5fd0c45 0x54407c884194da 0x242a4fdc37905e6)))) (q (q (q (w 0xdea485c3c101f2 0x210432581510452 0xd641ad890b0bfe 0x14343e989ab13f6) (w 0x1fc404f82670f3a 0x7c0188781017a 0x29b64e887c49497 0x99c0ea8a4b03b1)) (q (w 0x2f43f8874f09d6 0x85c0f882ab0fbe 0x1fc40d580310436 0x7c60f8874f017a) (w 0x75256ec15106f1 0xaac0d58af51496 0x99c10d8217038a 0x137c05e87f10062))) (q (q (w 0x38c3b442ab83e2 0x5143e98a571352 0x85c28382b103e6 0x1c540a886f70436) (w 0x7c428287e906f2 0x99c1ab82ab0e9e 0x13720a2c0310f02 0xb741708319102a)) (q (w 0x16743e9892d0ed2 0x1fa40a285ed0b1e 0x7b428c851d0a0a 0x7c4155874f03e6) (w 0x36c33741458f6a 0x1e04133837883db 0x220c33742ab8062 0x295a26ecaf9144e))))))) (q (q (q (q (q (q (w 0x52240ac0db01fa 0x2a408b812b0bd6 0x17da095c09701fe 0x4f409a81330bb6) (w 0x21ec04580e114ae 0x112440a812b0cde 0x54437b871509ba 0x176e3c083fb0296)) (q (w 0x384099813d14ad 0x19bc18c887b0116 0x2054224812b06f6 0x1e0413383fb09ba) (w 0xab40fa81f30bb6 0x5142b882b102ce 0x85c10d803103e2 0xb5454581ac8257))) (q (q (w 0xdec2e1849f0f8a 0x143428285f70fd2 0x137c05e87f104ce 0x86c10b8571055a) (w 0x1f4c3da80310f02 0x4ac37b835906b6 0x7cc2ed82ab0f02 0x86c15882ad03ea)) (q (w 0x7c40a28571042e 0x192a095c7150062 0x11fc2e6413d8c72 0x4ac3ef41458b6a) (w 0x1ed428087e88257 0x12c0f181c083e3 0x7940ee84bc8383 0x78e095851b0a2e)))) (q (q (q (w 0x7d60f281dd097d 0x85c0f285010559 0xaae09580310436 0x24f2158c1770599) (w 0x16d448684d1077e 0x9406584090b02 0x23bc55385d10ba6 0x68c3ce850d0646)) (q (w 0x129405e87f10256 0x1f1424180310f02 0x221425e45718fbe 0x145c0ba85ad0e9e) (w 0x4ac0d182670a36 0x78c56f45db894a 0x1da42b887fd0b52 0x15c63da82ab0bb6))) (q (q (w 0xea43fe8323154d 0x78c0fa87690b52 0x15c4275874f02ea 0x145c25287b50556) (w 0x1f1405e87f10256 0x5d601887810fbe 0x1f1425b82cb07b5 0x5d43f484e3093e)) (q (w 0x15d20f1c0bd0fe2 0x15a42b987f915ca 0x1fa427187c504ce 0x1f7c05e87f102ea) (w 0x153441441f5885e 0x1e74286891d0557 0x15c423d84928ae3 0xeac1f2842f03ea))))) (q (q (q (q (w 0xb5418d81e30752 0x1f1410d81c10632 0xeec499842b093e 0x1e043ef84e30cc6) (w 0x2f43f887e90062 0x16bc2e1812b0346 0x1f4a0f1c175058e 0x1fa40f185739146)) (q (w 0x15cc3f441e382ea 0x22541f2457382ea 0x113423c84610752 0xc8c3fe87d30bca) (w 0x14740f185730632 0x1f1410d81c10a2e 0x1e043ef86630776 0x1fc40ba87e90062))) (q (q (w 0x1ed409581a3017a 0x99c450874f03ca 0x1fa4271812b0346 0x78e05e87f102ea) (w 0xdc4e7804f0cdd 0x1c54053881501c6 0x54c0a886d70dee 0x1ed41f281e10296)) (q (w 0x1f7c33183bb03ba 0x5d43f480310f02 0x7040f281a30fe2 0xea410d80bd0256) (w 0x11ec2418570809f 0xde424d82d5060a 0xf94217804f06f6 0x12dc20483a90f6a)))) (q (q (q (w 0x86c0e082670dfa 0x24cc215849f0f8a 0x1f7c27186630776 0x5d43f480310f02) (w 0x1da40d180bd0fe2 0x29e09581e503c6 0xea425881f507c9 0x198c1dd821b0382)) (q (w 0x2f43f881750fd2 0xf6c09581e50346 0xb6c06280a70f8a 0x7840ee81e30ed2) (w 0xe02053c7b50256 0xdec0278715154e 0x1f1413380a70632 0x1da401887810fbe))) (q (q (w 0x2f410d81bf03c6 0x120c46040318256 0x14840bf84e0809f 0x2f60b48714814f) (w 0x1b5c38a807d09b9 0x52c0a881530dee 0x5d615b82cc8257 0x18120dfc2bb05d9)) (q (w 0x11fc4eb41c18d0e 0x79630186a283c7 0x7d60bd827303b5 0x86e0c083ad096d) (w 0x17fa1c0c2510ca1 0xdd21edc64b0352 0x3d440144dd8502 0x126423e895489c3)))))) (q (q (q (q (q (w 0x3cc3044571892e 0xc7c2e7457381de 0x13843e245758b6e 0xdd22edc7d30dee) (w 0x21a237bc32504f6 0x16a4261487b8752 0x28aa261c51b0a2e 0x220e07a803f007a)) (q (w 0x1582442c6470c81 0x22140d948a38a42 0x24764c187c4910b 0x176a496c44d1381) (w 0xf4425f49a995e6 0x54c36b43d187ae 0x1f7c21784470932 0x273a515c57907af))) (q (q (w 0x56c38a4a4b81c6 0x16042674a578bb6 0x14642838a2a9517 0x1256fc0310a2e) (w 0x8c0bf817902e6 0x1e74286823b059a 0x21ec3e24173856a 0x85c06288050986)) (q (w 0x262c3e244c38bb6 0x944f1846a900b 0x11e4226881f08c2 0x1c541a685e50f8a) (w 0x16ac3ce85170a3a 0x54c54c498b8ed2 0xb8c30288410632 0x26ac0ea8177003e)))) (q (q (q (w 0x16740d5890b15ea 0x142c2f687f10b1e 0x1e7428685190a3a 0x2b9e3ef85db0202) (w 0xfec0a1848d026d 0xde418c814b0e2a 0xa04573835706ea 0x1e044d487f90bee)) (q (w 0x14641eb899c8287 0x24121ebc0310a2e 0x85c0d182eb1576 0x20124cec51b043a) (w 0x1f7c3ce850d02a6 0x1ff43ef8a6d0aba 0x1fc05648059316 0x10cc0a087b50dae))) (q (q (w 0x11e423e8829026e 0x2b6c21784971462 0x1e74286835b06de 0xc643ef89a90062) (w 0x1c540ad8325063a 0xf5c3da4abb8bb6 0x75400f89fa87af 0x1fc40d58af51356)) (q (w 0x1e740a9837307ae 0x29b43a78abb0fbe 0x1ff43b488050fbe 0x112405743d79316) (w 0x19bc0c8808b0402 0x205403e8abd01fe 0x54c09587150dae 0x1f7c01883fb0296))))) (q (q (q (q (w 0xd4a095c5db05f2 0x167407e80ff145e 0x1b5c2f68abd0b1e 0xdec1bb828506ae) (w 0x1e044d485190a3a 0x24721a9c5db05f2 0x291416d87e902ee 0xbe409583530632)) (q (w 0x50c2fb89a90e9e 0x176c3fc898b0ffa 0x4ae3ef87810ed2 0x10da0a1cadf0f69) (w 0x50c1eb4353890a 0x159a095c7810256 0xcfc38a43d784aa 0xc41b281630716))) (q (q (w 0x1da409585db05ee 0x6ac4ce87f08257 0x130c39987e8886f 0x5ca224c74f018a) (w 0x4ac1ba835906b6 0xdbc53c8aac82e7 0x54c36b82b50bb6 0xbf422481730fbe)) (q (w 0xa0438a8a57058e 0x1fe43c0812b0e9e 0x1ff419181728893 0x1fe43c082810256) (w 0x126421880e88987 0x1f7c3ce850d092e 0xc6c1ad87c50ca2 0x11241bd83790642)))) (q (q (q (w 0x14343c082810986 0x11263fc874f0256 0xe445648347091d 0x145c1fd85190be2) (w 0x3e42ff43fb8062 0x14764d58a8d0987 0x1e742b384391081 0x19be3ef85db0202)) (q (w 0x176c080848301ad 0x261c2e846d78fbe 0x182430d86d70926 0x26ac54680f90bf2) (w 0x1b5e3ef879d0a1a 0x71c3f884db15a9 0x1fa436b81ab0392 0x8ec166891702fa))) (q (q (w 0x19ba26dc12b056a 0x3e40ec81d502fa 0x26ac546826d04aa 0x4ac28684370422) (w 0xa0c02e81da886f 0x18c4302815502fa 0x3dc0d286470c9e 0x10dc17782ed01f2)) (q (w 0x143426d831f064e 0xad42ed81010f3a 0x1314328466f8256 0xfdc18f8327086e) (w 0x28c426d847d0862 0x1e7428684970932 0x19bc3ef812b056a 0xd940b183fb0ffa)))))))) (q (q (q (q (q (q (q (w 0x176c3fc844906d6 0xd6432543fb8e9e 0x9a40e3851d1136 0xb340b9817d02f2) (w 0x4ac15a879d0a1a 0x15ec1ef847082e7 0x17bc5728ae10aee 0xc6419187fd0f8a)) (q (w 0x1e0417e8a5702e6 0xb1c01885170a32 0xfec3ef812b0e9e 0xb340bf81f082e7) (w 0x17cc4af85770632 0xc428b851902c6 0x4ac3a782b50bb6 0x71c44d41f187f6))) (q (q (w 0x7c40b943df86ea 0x7c617589f282e7 0x10d44aa890d12dd 0x60c30d856901ae) (w 0x17e4304827b045a 0x2a3428e80f90c96 0xd641ad81f11356 0x176c080879d0a1a)) (q (w 0x1f7c16782cd0046 0x10420f8c12b056a 0x3a44aa85230756 0x163440085b90d12) (w 0x21406b849f089a 0x185430d864f0366 0x182430285ff0c82 0x3dc53e85fd0bf2)))) (q (q (q (w 0x9ec142826f01f2 0x7c41ba889b05de 0x176c080879d0a1a 0xb340118173038a) (w 0x4ac15a87df059e 0x2140a187f8810b 0x34c231408582e6 0x194432780e90c0a)) (q (w 0x1e742868a011002 0x50e22682b50fbe 0x7a427f84710239 0x1fc44828a9d03ce) (w 0xeec07580f70286 0x2294401815b156a 0xc6c3e28715089a 0x146410b80850642))) (q (q (w 0xad42ed851b043a 0x2172042c1730256 0xc436b87fd0be2 0xdf40fb41438bb6) (w 0xbec01881430346 0x5cc2ed80850f02 0xb3c166802302ee 0x2172095c12b056a)) (q (w 0xe2a0a1c5db0062 0x1fe40958319017a 0xd9417d81430be6 0x176c01880850f02) (w 0x6c4485408582e6 0x226c0e382cc817b 0x50e15a83750257 0x2e4ff800b0c49))))) (q (q (q (q (w 0x15a20b9c4830ba1 0x22240eb41e98462 0x7b20f8c17f093e 0x29620f6c5db01c2) (w 0x68c44d421782a6 0x7dc1bec357043b 0x213418c81770716 0x7b403682b5059e)) (q (w 0x5a417d8031018a 0x2143e941ed8bb6 0x1fe451587b4810b 0x145c28c874f09e6) (w 0xfee04284df0062 0x1fe454e84e70fe1 0x14642348adf0776 0x113404284df0a36))) (q (q (w 0xfee3e987b507f6 0x15da208c0d30bfd 0x146427987f90be6 0x21426f80310a2e) (w 0x21652585da8063 0x19ca21bc1771099 0x5a4042876903da 0x176c018874f05f6)) (q (w 0x28cc38a83fb0f02 0x159a018c7c50fa6 0x1140ec40858856 0x2b3a0f6c3c5007e) (w 0x113440184690086 0x6040ed43c59492 0x9c0ed4181803a 0x7b455b808487f7)))) (q (q (q (w 0x11a402186090d06 0x200c07b844d1006 0x3e430440859492 0x1126486846083db) (w 0x136e1d589bb08c1 0x143633d83b11335 0x145e24484750b19 0xf94056809704c1)) (q (w 0x14661f8848884c3 0x274a28dcab708d1 0x11ec344452388fe 0x11a45188497084e) (w 0x2a5a2edc44d0932 0x6ac09089ab0a22 0x189652486c88c2b 0x27342f289710f05))) (q (q (w 0xd72337c5ab0b7a 0x1222332c6470cca 0x16dc2e746938d26 0x1c561cc890c8daf) (w 0x43a3a7c0211219 0x284c3bf47698042 0x20ba3c0c50f0a2a 0x1ed62d4879d868e)) (q (w 0x1f16190818305a5 0x7540bd832d06e9 0x163417382bb13aa 0x1b2432f849f0356) (w 0x29243bc80f70c0a 0x11d423f84690086 0xeb4401844d07e2 0x15641b488e485cf)))))) (q (q (q (q (q (w 0x138437743f18b62 0x1bf40e389328cbf 0x1f4e140897d0a8e 0x292407b85f90d25) (w 0xb9c1d68043080e 0x11a4401846308ca 0xef430a4693889a 0x45401547df8086)) (q (w 0x2a2422083e507c2 0x154c26a85930b46 0x16c445187e109f6 0x19fc3ed84270856) (w 0x1eb438680e30fbe 0xb9c32f86930ec2 0x118c20383a91492 0x200c23480430776))) (q (q (w 0x113423283ad094a 0x1b8c55886fa8057 0x38c19f8946822b 0xb9a349c2f705cf) (w 0xdac17b870d10de 0xac377876105cf 0x1294231847909c2 0x1854364402b889a)) (q (w 0xfd4289858d016e 0xeb4015851507e6 0x118c23284071492 0x200c22684690086) (w 0x292407b890c8057 0x2a7a1fac043080e 0x1f6c3f0861589ee 0xa040d587d90f5a)))) (q (q (q (w 0x76c0eb81a30ef2 0x200c1fa8021004e 0xfd622684690776 0x1b5a3efc18b03a9) (w 0x9c0eb46d7863a 0x1fa63a781ab121a 0x113423183f508c9 0xa0c21e43f58056)) (q (w 0x1fc62518926887b 0x1eb43ed87f989ee 0x113423483bb05ce 0x75c0d182e78ec2) (w 0x3dc3f4890d004e 0x10c20384791492 0x1ff6401844d08d2 0xfd43fe80f70e9d))) (q (q (w 0x101c2708a490dde 0x11a4021846308ca 0xae0158803089a 0x14221fac28112cd) (w 0x109c1f0867f098e 0x147c1408569085e 0x16f44e68abf0df2 0x1b9437485ab069a)) (q (w 0x1b8c23986fb0dba 0xeec23c84e11492 0x200c22684690086 0x1426252848308f6) (w 0x1a1433f86b10fa5 0x25e433746b184d2 0x71c25a466f8f0a 0xaec18782ed0b02))))) (q (q (q (q (w 0x1f4e4ea837106e6 0x193c1ba83090b19 0x69417582e90956 0x14c43e981d903b6) (w 0x54c42081f583ea 0x2d433785db14ea 0x3a431684270856 0x18242ff86050d56)) (q (w 0x101c23c8a4901ee 0x200c22684690086 0x19be1d6848308f6 0x1fc22389c70ec9) (w 0x1ac4363876b1002 0x1ac61dd827f0502 0x54c031808503e9 0x176c3078801016a))) (q (q (w 0x181435580e90c5a 0x3dc30485ff0bfa 0x19bc3aa875b0d62 0x138452483ad0a12) (w 0x11a402184070752 0x120c23d8803089a 0x109c2158970810b 0x1a2c33f85e50f06)) (q (w 0x16b407b87e90b7a 0x1dec3c289790e06 0x1c3a0fac0430eaa 0x16f42f7881d10c2) (w 0x1edc3fc87f28a13 0x18543fa462d8fd6 0x14243f686158f72 0x29d40d185098c5a)))) (q (q (q (w 0x9c213842b03ae 0x1fa43a7890d0cfe 0x101c23c8a4901ee 0x120c23d80430776) (w 0x13dc41384ba8cdf 0x10ac3b28a750946 0x1d8c2d48801084e 0xc3f446b18eda)) (q (w 0x1d6c358893d0cfe 0x292404281f50cde 0x10c20383a908f2 0x11ec401844d08d2) (w 0x5a434940858906 0x7d441c871883eb 0x15b42b0876a83eb 0x28841c884270856))) (q (q (w 0x3dc304836501d2 0xd1c2f0851f0b1e 0x16f42f8897302d2 0x4540fa876d0e02) (w 0x138452484a5075a 0x1134234804308f2 0x7d604284831006 0x55429986a70c69)) (q (w 0xa0c13b86358ac2 0x12640a58395136e 0x109c21581db04ce 0x1d3c486867f004e) (w 0x261417b80f70fd2 0x10c20384e11492 0x11ec401844d08d2 0x1c02337c36b0906))))))) (q (q (q (q (q (q (w 0x19bc3b687630f6a 0x138404281f5022a 0x75a042c48308f2 0xba40bb89910e9e) (w 0xd3415980b705c6 0x1c4c2c685ab01c6 0x144c37a87670ff6 0xac24180850a2a)) (q (w 0x119423484070086 0x2924226880308c6 0x8c0ed402b89c2 0x144c2c64085803a) (w 0x13ec54f40b78a2a 0x1f6c3f087ad03eb 0x75c14081a30356 0xf1400e8023010a))) (q (q (w 0x19be22684690776 0x1dec09384a31209 0x56c4c081370482 0x6ac2f2877d0a3e) (w 0x1c0c2de85ab12f2 0xeec06286e50f0a 0x1a4e0d1844d08d2 0x1b7437c85ef10c1)) (q (w 0x10ac2b046b18b7a 0x9ac325474f884e 0x5e419082d284d7 0x107620e81da8fa7) (w 0x1d6416982310a61 0x29442047e982fe 0x8bc3fec1db0ff3 0x2a72117ca49044a)))) (q (q (q (w 0x201627a85530946 0x122434a86770761 0xef41cf4489880e 0x16341d8893d0ce2) (w 0xe7e20384890b92 0x158c031843b0149 0x103429940a583b2 0x121c23f86888913)) (q (w 0x9ae13a826a8cef 0x9ac123884103ad 0x9d652485ff0c96 0x14620bac31f02e9) (w 0x284144451987da 0x158221dc43b0d2b 0x76221dc43b087a 0x9d40ea443d8ff2))) (q (q (w 0x14620d3ca49034e 0x1cd43c386c90b96 0x1a5c069845f0ee2 0x292421e4735949a) (w 0x2842b08288887b 0x20560d2864a8ff3 0x101c486486f83aa 0x28ea444c46308ca)) (q (w 0x146422448a38356 0xc2434d444987da 0x5f4426447588ea 0x1ccc444490b81a6) (w 0x21ba48bc90b089a 0xb34190831b13aa 0x1a5c224486f856a 0x22405244498c12))))) (q (q (q (q (w 0x103c201843c814b 0x93c12a80a5123b 0x17fc30b86090d22 0x249e52485fd0c1e) (w 0x24742c684c90149 0x249c0028095061a 0x185c3048691016e 0x17f430785ff0c32)) (q (w 0x29652486c90356 0x1fe221dc0890875 0x132421d840f0806 0x1404a830d0b1a) (w 0x1224052824b03a2 0x18243558691016e 0x6ac32a86190c2e 0x17fc31981590d92))) (q (q (w 0x94c04a40a59492 0x1634264856084a7 0x14050830d0512 0x102c21e824b03a2) (w 0x118448684010812 0x5e44518159014a 0x195431982b5016e 0x1b2457b82530356)) (q (w 0x17fc30c844d0892 0xc1c13a40a19492 0x2840ea82cd044a 0x292422486c90356) (w 0x28622682b5016e 0x1a52052ca490ff9 0x129c2b080a5039a 0x82c18383090b1a)))) (q (q (q (w 0x10b411780890656 0x2adc0ac83ab0856 0xb3443784610d92 0x2840bf873511ba) (w 0x181422682b5016e 0x18cc30b86090d06 0x29242ff865b0caa 0xc341ad864a8143)) (q (w 0x81413f858d06ea 0x5e454c88a302ae 0x2dc524886f0646 0x10f20e8c633056a) (w 0x163404485b7102a 0x2adc10283ed085a 0x1a0c30280b70d92 0x29242ff86170c12))) (q (q (w 0x118420485d28417 0x8be2ff8677133e 0x16dc44d82490c95 0x814105858d038e) (w 0x5e4165822f077a 0x17fc22682b5016e 0x82a0e3ca490c0a 0xc7c1938275034e)) (q (w 0x7440ac81c7059a 0x181422682b5016e 0x71e52485ff0c66 0x56421682750149) (w 0x1b2455b8089063e 0x1c6c166886f1566 0x71c0bf873511ba 0x185c31989170142)))))) (w 0x18242ff86050d06 0x113415a80b71216 0x3e407b84e11492 0x113)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,144296340689158281091032394228289358675972),(4,9445602264933327044669),(5,212945636320730506980732485636),(8,15705145477),(9,995384038536683655),(10,15705145479),(11,15705145491),(12,85771705958532),(20,846777897163235461),(21,50778721738441657239805972),(23,42041906565845522867054632059185832018),(24,235),(36,7969822190145161560199),(38,11208360079),(39,4612122914324849532953),(48,184665178586120209),(50,19948751844240868136501252),(66,468400752277233669),(68,257520545601146162109219151895),(83,4612194981816908029993),(90,155037179535383),(91,7181320242),(94,57181517570055),(96,12081062043),(108,25389877416323669033009156),(116,123314344747336099095494722),(133,382835107062530056),(138,869278299288141848),(144,60480052568105),(149,2287666510258040610857),(150,1080994217999302833),(158,1319612968828518444),(161,292768064666509353),(162,68726725238869),(183,436884902009765913),(184,65289115463598735545761925),(185,563017030140862524),(186,68723436593188),(192,3837377657284981858309),(195,10773132750418941878276),(196,10773348923201055662084),(197,10773348927599370608644),(208,69823878703367138647023751),(211,144297005627654915935194551739055584886788),(214,37480611392548597437677612),(217,10847144907794660253702),(223,4161232934),(224,122407539720160235898421252),(233,1139543210634780829),(241,68725584339012),(242,1643872141999194156),(244,4169432579004164341805),(246,15089828501747421822980),(248,32040371606481295229919270),(250,1085494517279801510),(258,222108194734179),(260,218259904036963),(262,224307217989731),(264,3910998008641286946860),(266,292768063793922070),(267,436884902143926289),(269,3837377684775725506565),(270,11207688245),(285,4026966036),(286,125355601207437),(288,8744747577974843482260),(289,589330189420618157237992784041),(295,3355828239),(304,4706088543336817907162858946437256),(309,14610298719827592028177),(314,144297004714924200850162245816481092780036),(316,292766964148019217),(334,1053948428160475281),(341,18777597050402363529304283675741339692),(344,90713736257586),(354,66497856775238581375606917),(362,468429893160902701),(365,846777897163456660),(370,6936804533563372576901),(371,36557684805136720543811401953575608372),(387,4094124070),(389,8412530502476195242009),(393,9298023808193998979227),(394,74357498236005667703169159),(404,262473817100029646078455365636),(409,9445786914167316521105),(417,1053948428361777309),(421,76473634974205726409818293),(424,292766963879641105),(425,563003284902903825),(426,1135011022027219100),(446,12819161141),(448,15089936610131060293671),(452,5839142931),(459,80273342496835),(463,9683563515261041362980149100702408300282771816452),(464,108311694327940),(465,109411205955716),(466,1728658),(467,124804368744580),(471,1459212463857246212),(472,1459221259950268420),(475,112163609419908),(476,125358017388676),(481,1468220762757849094),(482,3210116303382701580292),(484,13423403142),(485,131957436235950),(488,8707894637619850805385),(490,70729281737446155435212953),(491,4169432579004298559535),(492,8560194581487600410695),(493,2150098843603384418182525842767876),(494,56630687637529),(495,2398355985748044619813),(504,140754468790447),(506,508965588744806441),(507,15053020595190753755202),(508,112709740839044),(509,3837233542096905895941),(510,138554573168781),(520,119989023840511190087385094),(526,901257829322023520593879793672),(539,11073396756),(555,1080994217999302828),(570,1837536825943236669),(571,1080994217999442092),(580,13429788191944442880044),(592,139103590424749),(601,58830852235332),(607,1062977070777794724),(609,14647106643978392584196),(610,34088216289321),(621,3837377684775725842509),(622,508942496182009897),(624,5839167513),(644,544753465792107265498001752164),(645,1153058959534121150),(646,67793163348704680587203968074812768260),(651,861643747659026959978300276786),(652,1567320846489067599),(653,12027736551054878842886),(654,1787976885251391492),(657,68725584339004),(661,15089914069593136472110),(663,13429734148748914294828),(664,13429788193594314162220),(665,13429788191944442740780),(674,1135039063399170220),(675,1648379043718479918),(679,67076786634811),(680,10773132750418941878293),(685,1031430430090764457),(696,123315045795675641727172640),(697,15089828501747556081668),(698,68726724976693),(722,9002961468658854166676),(733,92797499525532719041088924540588278242945100880592900),(739,594282856124500891624589729940),(749,119687567288488913036394528),(753,1153060608667254972),(755,382838957635182617),(764,1751936540138848260),(765,7121298997547969544253),(766,1769950938648330244),(767,1787965337157812228),(768,414377898519330836),(769,1751958533056086060),(770,1823994134176776196),(771,3318039),(772,1842008532686258180),(773,37783101295547713162223684),(776,3318025),(777,8892384591956030169248),(778,76171218997798343470448742),(782,3252501),(783,3318037),(784,3350805),(785,25994340200031293565616132),(786,3763487110841554223108),(787,833250047998459944),(788,3186971),(789,3219739),(790,8855328959373786267748),(791,3318043),(794,1382800028217741459214262182039896500383973392),(796,3252517),(798,3350821),(799,3186983),(801,3252519),(802,252559716987521837668862312452),(803,1769972931565568044),(804,14352044320389790793794),(805,1783483730447679532),(806,68725651284027),(807,1819512527466643500),(808,1842030525603495980),(811,139104396042430),(812,3219773),(815,83569326874709),(816,3350845),(817,56631627399206),(818,3910998008641085620268),(820,1139544861982597308),(822,5192923330250267910396295674830996),(823,2109608309564589332976575772295189),(825,6789163015433339715732),(826,3252549),(827,119688268305299409180672066),(828,3318085),(831,262474119257666047147430658054),(832,3318087),(834,14942340130748496445506),(835,56631627014151),(836,14610298737421724516418),(837,1139543212245295261),(838,37783101318059662709923844),(839,37783101295547713161920529),(841,20097788631224012859402393660960705532686353211397),(844,8449455565305607004329),(845,1837536825943212090),(846,756685010740740136),(847,1026900988382969956),(848,109960961769604),(851,3285357),(852,33853944789819434383802372),(855,80273342496852),(856,9335043392731058405400),(858,864771401797632064),(859,1134987379439861884),(860,1080944183911415920),(861,80273342496854),(862,1035908187637710950),(865,1031423831812808851),(868,30830486412040401280090116),(875,68726725025851),(879,9076883578782177681577),(883,684627416702812184),(891,563012080190865453),(894,59380540940324),(898,76473192198282221259759776),(906,3689691126247949647876),(909,68726255427661),(910,1085494517548261569),(911,563012082607079492),(912,633901773896662859063968047278),(913,80273342496864),(914,5192923329041194579903115133526173),(915,633901773306150851733557059729),(916,563007134804648013),(917,563007134804615245),(918,68725181653069),(919,126459138875433),(920,1035953268285317136),(921,55528894308372),(923,128656552272037),(927,810728206269186100),(935,508966138500735047),(940,3984965149811403989012),(948,310765968152494085),(952,3984965149812410720297),(960,105561505751093),(963,3837377668281373466665),(965,125357748199465),(967,2150098844208105591415719610859524),(969,8449437547607555735699),(970,1153027620096835741),(971,9445818463007429943472),(972,9445818463007362384041),(974,1139544860908855453),(975,1080989266974941236),(977,131956697792617),(979,1135039062794535017),(986,1139536614571647133),(994,454899300049461268),(1001,292763115857453076),(1007,5922721126019523290836145675747332),(1012,7383104138712711135507270292807700),(1016,1044962122512515238),(1024,56630687973455),(1025,5839167510),(1026,132506655170758),(1027,563009333223923780),(1028,128655814025388),(1029,69823140833611887920095368),(1030,108313439240333),(1031,46733271146521),(1032,8560158544446727987336),(1033,382835107532316694),(1035,47830903496724),(1036,5838979097),(1037,4161183766),(1038,1153060609002873052),(1039,50583374045204),(1040,6936791011218812985484),(1041,84122774044756),(1042,126456656355462),(1043,8744567407048492089396),(1044,262470492037476332793191841836),(1045,65287639638491247896166440),(1046,495453140528439366),(1047,1139544860908855484),(1048,8892186424225972928654),(1049,126457260343401),(1050,869279400746729614),(1051,1139544862318362812),(1052,139102986444981),(1053,8597088054792686436376),(1054,833265441161150488),(1055,1153060609204256956),(1056,19948161548430509430849540),(1057,125351372841056),(1058,7010469897823791005838),(1059,9113790554088039424148),(1060,1053948428160475305),(1061,833251703238688808),(1062,3557064724),(1063,42041906573270440252408935167459459104),(1064,9445872508951536042172),(1065,9002857885867424587923),(1066,77380144655278989490192553),(1067,6936804533563641110676),(1068,9445818463007429492911),(1069,77380587593332633128796335),(1070,1153027619828400281),(1071,131956697014356),(1072,9445872513898734067869),(1073,84122639433780),(1074,8560262140434176327816),(1075,9445872508949925167261),(1076,47834460618772),(1077,1080989265095893016),(1078,72846340790327503502999688),(1079,1000375239309907264132144767012),(1080,508960089911697440),(1081,5192923328738667914020240177209492),(1082,46733808001044),(1083,626471412913719610252750782596),(1084,9335097462319832473764),(1085,108307734503444),(1086,84122774044758),(1087,633901773564405265466150592665),(1088,7969898747490334834833),(1089,47830433603591),(1090,262474118076930293647676858374),(1091,262468981064678267941168398340),(1092,247613700556306142509884555268),(1093,5111771407403575510474127448834244),(1094,1139539361270243502),(1095,4026966052),(1096,1085473625686278301),(1097,37783101313563761207377956),(1098,14026547292),(1099,76473561146694288360972484),(1100,70729281746455554384396433),(1101,4161183782),(1102,1139539361270186141),(1103,604186074354943536038968729682),(1104,3837377660034230853670),(1106,5839167558),(1107,101716705206406),(1108,16845750444),(1109,562985691106377760),(1110,6087988553658181394524),(1111,62128916791313),(1112,114905475416096),(1113,184665178586136593),(1114,563000535318700052),(1115,563017029805252677),(1116,8634116660276118233255),(1117,46732801245209),(1118,1026930671908069381),(1119,7121298999747529801761),(1120,4612100396326712680473),(1121,495453140528119846),(1122,563009333223923732),(1123,4612172464368527114300),(1124,1053948428361834670),(1125,1053946228801650845),(1126,68725651431484),(1127,563000536661000252),(1128,4746658320650659273122293618974856),(1129,4169419059958408093734),(1130,382835108740366361),(1131,131956831232101),(1132,27490542338055),(1133,47834259308569),(1134,463926290513469476),(1135,648565628093014025),(1136,454892702778163205),(1137,22542136057863),(1138,1153060609338491070),(1139,3557081110),(1140,5570347030),(1141,47833453740054),(1142,238708374114467845),(1143,563000534983155732),(1144,454896551270432809),(1145,6789122479188067024919),(1146,563017031214342189),(1147,9445602261634255282336),(1148,9445818464106941358256),(1149,495453140528291910),(1150,633901771609009859601386586180),(1151,61964864639088882328150152),(1152,7674638264415596716168),(1153,66497856833787026402869393),(1154,8523413684433733386406),(1155,9003074083391569952837),(1156,828761847171096613),(1157,46732801286149),(1158,30225949706249592599789572),(1159,65289410679057909577621637),(1160,84122774044768),(1161,9076870067985173766183),(1162,6936804533563037032601),(1163,215427258944531909753652264966),(1164,9076843046387409543207),(1165,9224227824150620029085),(1167,8117414171977224265876),(1168,126457259827241),(1169,9445872513900143747260),(1170,1022420481855627428),(1172,1022418282630906004),(1173,9445859000898815402159),(1174,563017029469773901),(1175,131956697014313),(1176,596756015123655163851454947428),(1178,47833453633555),(1179,1085496168560468145),(1180,1080943081043664937),(1181,1139539361538744494),(1182,262473514794756239832709087236),(1183,490942942623146004),(1184,131954817966121),(1185,47830433693704),(1186,1747442840008957956),(1187,4624934140076169162931527503552660),(1188,4612172464368527310884),(1189,77380587633871627382005948),(1190,465521072037195040879723323460),(1191,1080994217999442085),(1192,382843355748802580),(1193,1787965337627713540),(1194,123314603042287727034376258),(1195,13691781184),(1196,6678428501746964791380),(1197,1126003273486475421),(1198,15302492260),(1199,1085473625686278304),(1200,508942496047636512),(1201,34155991781788153232621605),(1202,62871559003799854209179781),(1204,626473226744648405331644784657),(1205,4160929811),(1206,4160954387),(1207,53332421550148),(1209,1139540462862344349),(1210,1139544859096875101),(1211,73751411787513494880100505),(1212,139100905971776),(1213,563003285440167968),(1214,307042983687519092713074475057),(1215,37782916774043436552929324),(1216,3984965149810598518789),(1217,37783101295547713162223652),(1218,106115557138556),(1220,8389484636),(1222,13429788193594314162225),(1223,3099395315889445421062),(1224,58830852235300),(1225,3288719382),(1226,27491079413798),(1227,47834258939923),(1228,68725651152941),(1231,170158797759864816824706172686144343425028),(1232,468430992672219143),(1233,3837386693622905561120),(1234,382828510462550021),(1235,486445941273698340),(1237,5838782483),(1238,9445818460808339390640),(1239,486445941273698372),(1240,468429892825489444),(1241,307042983687532610109160570929),(1242,307042983687456031321362907180),(1243,141295566585920),(1244,52507021154371744473241575591072071706),(1246,468430992873545735),(1247,37782953708079925550268453),(1248,563017029335531597),(1249,19949194593122984313012228),(1250,225202523840102409),(1252,134702322122836),(1253,66800715437450194964250757),(1254,1139543211641372853),(1255,6678482550991082406036),(1256,68725986992160),(1258,14905446628855839596585),(1259,50583642480708),(1260,1671254),(1261,56631627472937),(1262,14315123789751604518916),(1263,5838782489),(1264,1044962120431952038),(1265,3210030734989714432004),(1266,4612194982366664065072),(1267,1085496166010273969),(1268,9261364504478491115668),(1269,16107798640),(1270,68726725247067),(1271,562985690770808864),(1272,508963937866604583),(1274,8892267488468502978700),(1275,1153058960071073967),(1276,563017029805154349),(1278,2271899776764091374508365482336317),(1279,10256777048638680662034),(1280,56629211316271),(1281,56628204453895),(1282,17614360195764927892965315670062546948),(1283,807170154911494033511581073447),(1284,468430992672694351),(1285,3837386691975785865248),(1286,130300517253180),(1287,85770296369245),(1288,9076883578784056942790),(1289,563017030878896181),(1290,153825244228829027910474014717492913881124),(1291,9224480056518695600274),(1292,9445872513900143747292),(1293,77380144830940816776732848),(1294,1080989266169634856),(1295,92364815532054),(1296,1139545961628442814),(1297,4169450606599229276177),(1298,508960090381090833),(1299,972878684850626695),(1300,8855513613009849483408),(1302,604184865318294815096062640276),(1304,6510190624),(1305,10134151253),(1306,62870636653085369849487496),(1307,9003074085041173471396),(1308,563000535318634528),(1310,4612194980714980483113),(1311,436884899660742676),(1312,139104396026076),(1313,712771),(1314,8449455562006065258644),(1315,53881573187643),(1316,67),(1317,6678482550991350866070),(1318,15089819494550180372486),(1319,7969862727489610236052),(1320,8449478083853298245780),(1321,262463237744553761983627837444),(1322,139104731668655),(1325,1080994217999245484),(1326,76473561187228334476247204),(1327,77380144857964063808102545),(1328,81917643235378),(1329,62128916733969),(1330,67076786634805),(1331,13429788193594314104876),(1332,8560329707622726180999),(1333,73752924434039987816964244),(1335,9003056070092773687460),(1336,1139544861982818492),(1337,1135039063399170237),(1339,562985691106394148),(1341,72845344589573134576918664),(1342,2028404386586195586886435954900998),(1343,1062977070777794597),(1344,563003285440184388),(1345,10133848102),(1346,1648379043718479911),(1347,626473226745202394264494555204),(1348,1671264),(1349,554003234286264358),(1351,1671252),(1352,8892384585358490443921),(1353,707149264137011284),(1354,77380587593335931865243849),(1355,262470492037476332790507159556),(1357,47834460635158),(1358,1071984270166999238),(1359,1085495069048881318),(1360,604186074354943536044875022504),(1361,130305551278212),(1362,68723436593172),(1363,563003285440069692),(1364,13691453464),(1365,633901773896676369865131942062),(1366,6789122479188201341073),(1367,418881499220639797),(1369,563000534513369133),(1370,47834259144711),(1371,1468229559052197894),(1372,77378373754336014173970577),(1374,6678482547142590365841),(1376,454892702778335252),(1377,485326600881513494463178973208),(1378,4612194982366664163364),(1379,53331682861073),(1380,9445872507302738362558),(1381,9335097462319832539309),(1382,8781690621112601616550),(1384,14831853648),(1385,47832916992025),(1387,563003285574426644),(1388,495452590436589606),(1390,436884902143983641),(1393,563003285440184340),(1396,4612194982366663966756),(1397,74357830308926942525276326),(1398,9076870068535266394247),(1402,468430989316923400),(1403,56629010014249),(1404,7969822190145161552008),(1406,1139541563112169662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080645,get4 s2080645 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080645 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x286176830d0b19 0xbb4052c5850b99 0xac27083c482b3 0x200c22684690112) (w 0x1de417386ee838f 0x6ac0d184e10cde 0x11e4011801d03ae 0xac0e3802508c2)) (q (w 0x113440184690112 0x71e52087f68113 0x1e143bd881d0f05 0x1f9c3da87fa83a3) (w 0x1fea105c7130efe 0x2da0e3c7e7038e 0x3dc48b422f856a 0x11a44018a490086))) (q (q (w 0xdd2125c45f089a 0x21bc0ec82cb05d6 0x17fc2ed81531082 0x292405980d30c0a) (w 0x200c22684690086 0x4aa117c44d045e 0x176c15b831b06e2 0x34c30285ff13aa)) (q (w 0x11a40218a490166 0x8bc14081c7089a 0x92c23284791006 0x7d43f241c7889a) (w 0x286430a422f8f5e 0x15944db862d045e 0x81c44d84890346 0x16342d9869b061a)))) (q (q (q (w 0x109c2158205056a 0x181423c83bb1002 0x11a402180b30d56 0xc34095422f9492) (w 0xad42c6869b08ea 0x3a4400822f040a 0x293430281c70416 0x92c23280b301a6)) (q (w 0x10c524847908f6 0x4ae401844d08d2 0x34c48684010925 0x4ac23184610166) (w 0x113423480431492 0x4ae27080891006 0x293421384010a19 0x11844c4849301a6))) (q (q (w 0x10c095848308c6 0x2924226880308d2 0x29043b5412b8112 0x14220e3c7630eda) (w 0x68c1dd81c70356 0x76c0eb84690502 0x11341e2801d0046 0x224241847909c2)) (q (w 0x1c62102c12b0056 0xbdc1ca88fd02d2 0x71c3498985022a 0x99c0eb844d136e) (w 0xf1400e802303b6 0x10ac31a8498845f 0x9dc141867f084e 0x75c23481ab045e))))) (q (q (q (q (w 0x400e802303b6 0x1384524844d078a 0xac22f848108f6 0x11e4102820b0256) (w 0xf12000c0890906 0x8162268461004a 0x4095802b09c2 0x2adc4f887e88003)) (q (w 0x9d434186ab1142 0x182430281a70c9e 0xeb411882b9056e 0xb4416984810906) (w 0x292423184650eb2 0x21ba095c17f1322 0x11a402186050bfe 0x82e5248803089a))) (q (q (w 0x12642b3828302a9 0x109c21582310a62 0x117c07487710f0e 0x18cc52686ab0902) (w 0x32c1058a490bfe 0x200c021812b01a6 0x5fc4c8844d08d2 0x1bc4fb81bc845f)) (q (w 0x45c2d884fb153e 0x1dcc17e877d0b7a 0x26dc37287850f06 0x27400680928497) (w 0x87c09388450266 0x22440e9829f0526 0xc40fa871106ca 0x21cc24589ea84a7)))) (q (q (q (w 0xd9432b42758e2e 0xc1c13542898f62 0x7d4379426b83aa 0x94e13a828904a6) (w 0x1ffc3dc81f50fe9 0x92c13581a304a6 0x12540a58155013e 0x23741668ab70632)) (q (w 0xb1c25289b7056a 0x1a0c06283bb01d6 0x29242ff8633149a 0x4ac06980cb0416) (w 0x264423488030086 0x1384044822f02fe 0x1bf2105c001089a 0x10e455b8841083a))) (q (q (w 0x5fc117820b0926 0x1aac34180cb01a6 0x224000812b149a 0x11a402184e11492) (w 0x148a105c803089a 0x2adc0d383f7063e 0x2524249852d084e 0x1a0c10584830e36)) (q (w 0x4ac0698a4d0196 0x200c4c884690086 0x1384524844d02fe 0x1262095c0010112) (w 0x2d4187832f06e6 0x1aac314866105d6 0x26344da84270d46 0x69e113824712fa)))))) (q (q (q (q (q (w 0x196432380b51371 0xbac0aa86310c56 0xa04141855f0932 0x89c2c48581034e) (w 0x86c4c081d7048e 0x12cc00e80230302 0x11ec240845f078a 0x404484e11492)) (q (w 0x11a4401812b0056 0xbdc16d40b5889a 0x69e55b84928303 0x2d423083ad0789) (w 0x4ac015800109c2 0x120c1024001889a 0xac04484e10002 0x17bc3f040018256))) (q (q (w 0x226048813a8057 0x762048c03b03ad 0x3dc05c40b580ae 0x128c2a98aea8257) (w 0x824352420b8b62 0x18ea104c58d0a5e 0x292449e422f8cf2 0x1fda129c0250497)) (q (w 0x13d425d426b8416 0xa0e07b896a84eb 0x9ae3f3826b0fdd 0x15a20cec5410339) (w 0x128c13a42898502 0xa7e018880884eb 0x227210fc031043d 0xc446542b78062)))) (q (q (q (w 0xc36018888a85cf 0xd0a187c0311191 0xc4382432b8062 0xd0e018893a865f) (w 0x421e2c0311119 0xc439340118062 0xa76018829c87db 0x5a00ac0310029)) (q (w 0xc439040178062 0xd2e018834a881f 0x184a20ec03113cd 0xc449b443b8062) (w 0x11260188898887b 0x2aaa199c0310665 0xc442444958062 0x1426018872489f7))) (q (q (w 0x2342286c0311521 0xc41ea452d8062 0x14c6018873687ab 0x22e2121c0310485) (w 0xaec05040318062 0xcbe0b1832e8143 0x1fea2b2ca491385 0x8b40c545b39312)) (q (w 0x153e2db854e8317 0x184e0bb826703a9 0xdea30ac0110e7d 0xd6c327462b82ae) (w 0x60e280008c5b 0x252431ac9090ba5 0xec0ec46558a42 0x108c12084568cb3))))) (q (q (q (q (w 0x115e09d89cd0bca 0x115a32dc0170d6d 0x56c1a685bd0b56 0x1384370445781c6) (w 0x2041f146618002 0x1a4e2f987e08cdf 0x293434ac2b51569 0xe5419e829e8d4b)) (q (w 0xa7c1c747058726 0xa2c14b830f0e27 0x2b0c2e947058e0a 0x64c2d6831905c2) (w 0x28b2390c6f114a2 0xbd439047258b5a 0x185600a86148e43 0xe3c1ca8297053d))) (q (q (w 0x192c13881548e4f 0x13ec1c547358c66 0xcd427d4737853e 0x1dc60b1885d0e4e) (w 0xe4a3c3c2fb0be2 0xd1419a829f09f6 0x211a3dac5f10e4e 0x113435247e98b1e)) (q (w 0x161415884be8d4b 0xda158c5d10a3e 0xc8c2e947f98116 0x64c28287248ffb) (w 0x20262c282cc8e4b 0x196a40ac4f914dd 0x29f232dc011002a 0xc8c55982cd0962)))) (q (q (q (w 0x32c34a82b50ffa 0x211e226846108c6 0xb3453e822306e9 0xc6c190864e9093) (w 0x1bbc068876090df 0x223640485d09117 0x14d425f48998962 0x14fc554489d8a06)) (q (w 0x228e01889e09143 0xada45cc49f096d 0xd9c10f48c986d2 0x56c38648cb86d2) (w 0x56c0b086c091a3 0x24260ad867291fb 0x1cec3818a4508ad 0x1bfa48bc83912f2))) (q (q (w 0x38c48b491d82b6 0x236a48bc8390e06 0x64c40a48db889a 0x3ac54d49278b5a) (w 0x36c07087229267 0xa3c14d821e926f 0xb3c18d85ba9277 0xeb424f85ff0572)) (q (w 0x49c10f45bb88ca 0xadc09d8137011a 0x259e31b8188927b 0x1b92463c9bf118d) (w 0x16ec41d496b822a 0xea4374867f07c2 0x109c0748a4d10d2 0x11cc24c85db085e))))))) (q (q (q (q (q (q (w 0x113423483bb1492 0x1be22ddc48108f6 0x141428386f112c6 0x20ee1d4808107ce) (w 0x10ec37c86550e41 0x274406283a90296 0x20f42418ad71502 0x113437186e512d6)) (q (w 0xf82390c6610002 0x10e437486f90a0e 0x27442498155085e 0xea41dd84730cc2) (w 0x1be421c849287c3 0xe4415182a50d7e 0xf8437d85f1068e 0x118406985ff0c66))) (q (q (w 0x1b740af866108c6 0x246a1f0c6e5089a 0xe442f084fb0b2e 0x1bec2de85f1068e) (w 0x57c1f084790906 0x3dc1b284690dba 0x1b9439086951006 0x13845248661089a)) (q (w 0x1134102846287c3 0x4ec2118aa8840b 0x11e42d585e5018a 0x120c37d834d0b7a) (w 0x108e36e815d0dc6 0x132c1d6851d0d11 0x158437886f30a96 0xf9c217850509fe)))) (q (q (q (w 0xea4374808107c6 0x147c35f842310d2 0x1ac41a685e512d2 0x1bec36e85bd0b56) (w 0x11e423d84830902 0x11cc33086e3040a 0x11a41dd84e11492 0x1ba2211c44d07c2)) (q (w 0x54c21786bf0cde 0x118424b84930752 0x14761dd8473089a 0x13fc04088651551) (w 0x3a440086f30dd2 0x2924239844d0d4a 0x20ec374466f8776 0x213411d886906e6))) (q (q (w 0x12440a986bf0cde 0x108c28e84830b76 0x200c07c84690776 0x198423984e107c2) (w 0x141c1f243e1889a 0xea41dd87730106 0x52c3394423885e 0x124640f80c5092e)) (q (w 0x20d442e825b0139 0x1bfc3a881250be6 0x1e4362869d0872 0x58c08b8aad00de) (w 0x20d400a809c80f3 0xe44149841d024e 0x26dc3a8834703a6 0x16d404f84390ea6))))) (q (q (q (q (w 0xad42c6884b02aa 0x1b2424f80790c4e 0x100434483b10e82 0x11a424b8493084e) (w 0x31439d816306ca 0x182433d85ff0c66 0x11342318461004a 0x1d4203cc1011492)) (q (w 0x28842a4856d0ac6 0x20bc28f82670b1e 0x17c41a389730722 0x11e424187530dfe) (w 0x3e41b2816300f2 0x1cec40180eb01ee 0x124203cc3e10002 0xbec0e9c80301d6))) (q (q (w 0x12ac23a858c8923 0x9c444851d8c12 0x15b6426823b08ca 0x29240418117018a) (w 0x292c3b687b9056a 0x3e43c381630e32 0x113440180eb01ee 0x1e4248848305f6)) (q (w 0x10e40aa449187c2 0x17fc21186330f06 0x118423484970926 0x3dc07c862701a6) (w 0x1134401881f03a6 0x74e0808a490002 0x177c2bf825d0789 0x16ac29d8441152a)))) (q (q (q (w 0x24ec2ab857a8847 0x177c20a8339078a 0x16ac2de853b0bba 0xf9422089568b6b) (w 0xf822ddc0830a0e 0x74e248807903a6 0xb32313c001122d 0x6cc18380a10952)) (q (w 0x9f413887350912 0x19042b3856102aa 0x200421584990c66 0x3a44aa85ff0bfa) (w 0x435280d30d56 0x1a54241847b1492 0x11a440180f7056a 0xad42b64271889a))) (q (q (w 0x16c436f82b684fb 0x20042dd877d005e 0x1a9413880e90f06 0x16f403c827d018a) (w 0xeec401815b01ee 0x113434a84690ee6 0x1e1438186270eaa 0x29240e984790906)) (q (w 0xbe24883e10202 0xb4416788e10a39 0x9ec119407988ca 0x192c19085250306) (w 0x127c043858d0b72 0xad430b843f1402 0x243434886c907ee 0x293420084270bfe)))))) (q (q (q (q (q (w 0x8140a980b3004a 0x125c40f849308c2 0x113423480431492 0x56c52540879006) (w 0x1d4c38c876d03a7 0x5434e420581d6 0x4944b486c50116 0x4dc09d853f0ea2)) (q (w 0x38c22b85e50bde 0x24742d58861069a 0x8ce2de86ff0e72 0x17fc3b288010d11) (w 0x20740d0c3ad0342 0x11343b581c70bde 0x113425281a084e3 0x1b1c22180148343))) (q (q (w 0x16a4282896907ca 0x1d6c13881a10ec6 0x119439f83a900da 0x19cc06280e101b6) (w 0x11a402183bb1492 0x3dc240847b089a 0x8cc0e9815b0b7a 0x11e424180eb040a)) (q (w 0x200c0008101010e 0x1d920d0c3e1005e 0x12e424f851f0a12 0x117c4e18023096e) (w 0x1b1a138c4791492 0x176c1f28153088e 0x1d6c2ff80830a0e 0x9c423283a9075a)))) (q (q (q (w 0x29243b581c70bde 0x113423480430776 0x81411981d301ee 0x21c23c80010906) (w 0xbc40180eb0202 0xdc417641c787c2 0x136424c85670346 0x16c427f84270856)) (q (w 0x127424f87650cfe 0x1d6c1dd84b70b12 0x10fe04c884484e3 0x56c09b82b70bd6) (w 0x6d404d805488af 0x87c12085e48137 0x49439f809b056e 0xda421f4489824e))) (q (q (w 0x1b1c2448137056e 0x9c43b185a912d2 0x8c00d875b0106 0x2924062845f1386) (w 0x113423480430776 0x16f407b848108f6 0x81411981d302b6 0x21c23c848301d6)) (q (w 0x9c640180010202 0x202c09284430c29 0x2004363876508ae 0x17fc2ed868902a6) (w 0xea424080430776 0x9c4232875b0106 0x1134234847b01ee 0x81411981d31492))))) (q (q (q (q (w 0x40404384790906 0x10fe000880301d6 0x25a424484570d8d 0x6c1d687630b52) (w 0x56c2de83bb087e 0x9c4232875b0106 0x8cc0e9844d08d2 0x21c23c8483040a)) (q (w 0x440180eb0202 0x54c04b86c6887f 0x10bc0f3849900aa 0x36c1f183e70e7e) (w 0x44e041811301c2 0x20043b284ff1145 0xcec1a782b70d12 0x12941d688730bfe))) (q (q (w 0x6c24441e7889a 0xadc04c83690292 0x16a44b485e10d8e 0x10fc0f387631112) (w 0xea43ad80830226 0x71c2ae827108ca 0x29240e9815b0342 0x113423480430776)) (q (w 0x16f407b848108f6 0x11e424182050466 0x200c0758101010e 0x44e00083e1005e) (w 0x4400b80150031 0x71e2f785b50343 0xeb438785050a59 0x1c4440080e90c12)))) (q (q (q (w 0x25c1e280550372 0x119400c84710136 0x31406e80e5023a 0x23f436089cf00fa) (w 0x16ac0e3871712d2 0x8cc089870105f2 0x407b82050b7a 0x10c1dd80eb1492)) (q (w 0x11e4401844d08d2 0x40401780870906 0x23c1dc401987c2 0x2594057880b0946) (w 0x154c153844709aa 0x226a02ac4ff0b62 0x159c13783710366 0x1b6c02a87ff0137))) (q (q (w 0x109c21581530fea 0x3a42ed86411002 0x29340ad85ff0bfa 0x20c07b827d01a6) (w 0x43a987190f72 0x200c02184830776 0x21c00c844d08d2 0xf840808a49005e)) (q (w 0x1b140a985da80ab 0x3140698aad0bfe 0x3dc13e82fd123a 0x120c075836b0002) (w 0x11a44018043058e 0xbc0438019089a 0x44e1f081011492 0x2bc09d828d056d)))))))) (q (q (q (q (q (q (q (w 0x27ac0f3c443011e 0x195a102c0830db2 0x982119c1f506fa 0x79c130c9650772) (w 0x8cc36a82a7088e 0x8142f7881d0a0e 0x1f408c42058106 0x54c10284710d96)) (q (w 0x3a42ed88010296 0x3140698a4d0bfe 0xeec07580f704fa 0x200c021848308f2) (w 0x21c00c844d08d2 0xf840808a49005e 0x26a089c11300aa 0x176c32088010856))) (q (q (w 0x17fc2fe80e912aa 0x3dc13e80d3149a 0x120c23d80010226 0x113423488030086) (w 0x292401780870032 0x1c5a089c3e10202 0x10ac38882330136 0x176c3208801084e)) (q (w 0x29342ff85fd01d2 0x1c1c07b827d01a6 0x120c00c80550226 0x11a41dd8043010e) (w 0x404524802f1006 0x66000844d07c2 0x105c1fc807107c9 0x90409a8545024a)))) (q (q (q (w 0xbe28284bf07fa 0x1c3202ac0190cbd 0x3ac000874703a6 0x1d8400c80551006) (w 0xeec23440878032 0x44e07187188137 0xe7a08cc0271111 0x172423f858d0956)) (q (w 0x118c2328469004e 0x1f8c062884d059e 0xad40b187b50ce6 0x11343bc82fb1466) (w 0x74e00087470f22 0x9c2e784b11111 0xb4c23285850572 0x18aa102c44d059e))) (q (q (w 0x19c11582230146 0x231c213842d14fa 0x211c1668aaf0cee 0x17fc3078631056a) (w 0x81405980d30bfa 0x43c8844d0646 0x462102c0430202 0x119423182d100f2)) (q (w 0x16342dc864e80f3 0xef424f8a0107ee 0xb34184864e8233 0x129c258826f0b1a) (w 0x2adc215874f0ace 0x181415a81190d92 0x60c16642718d06 0x9c43f0427d8642))))) (q (q (q (q (w 0x9f408c87db0466 0xad41dd844d0756 0x1e440698605149a 0x24341ff8a888467) (w 0x34c3f187910466 0x127c26d81188467 0x46615a844d04fa 0x16f43f0802b1431)) (q (w 0x29f418d864e8057 0x100c264851684e3 0xb3411685690ac6 0xac138832104f6) (w 0x1b2450081190fb2 0x8cc23084790a32 0xad43f18001089a 0x293434b80d30c0a))) (q (q (w 0x3dc03c87ad0f22 0x11a40218205056a 0x1e4402a81d31006 0x660438019089a) (w 0xde2015c0990151 0x87a02ac35b04de 0x6ca03cc2b7123e 0x26ac1418087849a)) (q (w 0x74e09387368233 0xa8c0494205826e 0x814099838b0842 0x802049c1d3053e) (w 0x64c2ad850509f6 0x1b407f811683a7 0x209c2818576840b 0x29ba119c76b0ec6)))) (q (q (q (w 0x234408b43098326 0x21fa1bec0c5069f 0x1ee43db87070bea 0x8a40c4439f8ee6) (w 0x1f9c0628a6a8757 0x1f9a1dcc4b308ca 0xee625983b90b5a 0x143c2e684830fb9)) (q (w 0x16ac18443e18a2a 0xf841d687fb0fce 0x1fbc3d986c909fe 0x11a41dc84cf0752) (w 0x3e42c682b305d2 0x1454226880301ee 0x1e6c289851107e6 0x1d9c27086f505f2))) (q (q (w 0x600080190e9a 0x144c28a844d14c9 0xda000c0010032 0xde25f801987fa) (w 0x24a174c18f10f1 0xb9619f82e510ae 0x256a184c55509ad 0x24521dcc21f1152)) (q (w 0x150410f43e1869a 0x249443c821e87c7 0x80412b83c50d32 0x20c28283e783fa) (w 0x5ac1c543f38326 0x1dc03686b687ef 0x108607e869e882f 0x10ae07182e705b5)))))) (q (q (q (q (q (w 0xb6c49485d90979 0xf9e0c983e6885b 0x130425e80331545 0xafc0c6821e8067) (w 0x133a21fc2df05b6 0x158a22bc54d035e 0x12fa244c5690852 0x8ca248c5370766)) (q (w 0xcec15b893b0aae 0x12fa119c55d0b86 0x129e2828195076a 0x660ca83b50032) (w 0x1302254c02712a1 0x2292259c58f0b36 0x95c0e141a7834e 0x12e60d182f0896f))) (q (q (w 0x132621782670acd 0x84226dc4ab08c9 0x7942974509849a 0x14560a78a2483cb) (w 0xdf228bc51b0925 0xcac393437d80ae 0x5a419583948a33 0x14660b485188a37)) (q (w 0x14641b1828b0725 0xef454b451982d2 0x6c452943c18782 0x14b621c85668a3b) (w 0xb44444802708c9 0x15862828a688a83 0x11ec09186290c6d 0x2e4190831b0312)))) (q (q (q (w 0xb44231800301ee 0x113415a8541059e 0xb4419081888173 0xa3410f456d859e) (w 0x4f40c4458d8532 0xd641ad8a528b6b 0x79e24581e68b73 0x285a2ddc3590c59)) (q (w 0x28fa2e7c0c1024a 0x255a2edc0f501a2 0x128414f45eb8916 0x18560a788b28c1f) (w 0xa7a030c14f00c1 0x195c41f86178a7a 0xb42eb813a8c4f 0xed407084c10976))) (q (q (w 0x1bc08b402d8b52 0x12ec0ce84c08c53 0x185c2bb419d8b52 0x185e21e85530cae) (w 0x1302315c0831021 0x20fa316c3b50336 0x2bf42ac83431142 0x1bc42d484a1053e)) (q (w 0x1bcc30b86f909da 0x1a0a250c00109be 0x11342318517149a 0x12ec1d985308a2f) (w 0x13c43ec465f897a 0x16a452e46618e8e 0x19de4978a1c8cdf 0x1c5a348c9410e81))))) (q (q (q (q (w 0x7fa34bc6ff09e6 0x167c32f46b189f6 0x197e29a85a91246 0x672360c4df0c2d) (w 0x5400b80110742 0x128c417883f083e 0x137c36086770b52 0x1b1e2ac8afc8d8b)) (q (w 0x1b0433b860f0686 0x13b43ec46c58d8a 0xbec3b846c98fc2 0x1b7e2ac84d68d97) (w 0x1b8e16386cb0d89 0xcd41a1841d10b1 0x13cc3f985351246 0x1bd62de84df0e5e))) (q (q (w 0x1d2c17d85190e21 0x425086e30dea 0x1b8427986f88943 0x1dac27987388a33) (w 0x1b0419786768dc7 0x1d2a197c6c505ee 0x25ac365832f0dea 0xcbe00085c30942)) (q (w 0x12863a584f30fe5 0x1b061da81951029 0xcba362c0310d61 0x20c362432f8be2) (w 0x197c37846c585f6 0x1d2237ac6e90df2 0x1b2c3a087510cbe 0x26dc00084df0dea)))) (q (q (q (w 0x427584e709c6 0x1b72365c32f0b86 0x98c2bb46f59096 0x20c1a185350d62) (w 0x1c5c1cf870f09f6 0xd1c19a85c30dfe 0x1b2c1a386f4873f 0x1ac6197800109d6)) (q (w 0x1bc41a184fb10b5 0xe7c19a86e10df2 0x13ac26f86cb0d62 0xcbc00084e309ce) (w 0x170c00084e7136e 0x167c44f432f865e 0x14d4428892308f2 0xa7c36343358b52))) (q (q (w 0x197a1a1c343068a 0x5435043458a02 0x24321cfc0170022 0x203a32fc8690ed2) (w 0x21a21d5c8bb0756 0xcba358c84d095e 0x139c3f2432f89c2 0x1ac400046c78fd6)) (q (w 0x154c54a89568d63 0xcbc000877309be 0x7442f587028d97 0x170c365877d09c6) (w 0x7462ae832f0002 0x16c410f80310dbd 0x1b2e1d988968bd7 0x16a436fc4a312ae))))))) (q (q (q (q (q (q (w 0x13b4273877b0efa 0x137c3b981d10f06 0x26da0e8c32f0002 0x74400085c309da) (w 0x170c2ae89b68dc3 0x1b7c3be41d183a2 0x7443c184e70ee6 0x137c370877b0b52)) (q (w 0x24020e8c32f0002 0x95c2bb432f852a 0x1b7e27289a68aef 0x18a2bbc2630aed) (w 0x8d425e46e182a6 0x13d451b46f59542 0xf2e1e588e48dff 0x21ba381c4330931))) (q (q (w 0x16fc1f147218c0a 0x14fc24585dc87c7 0x1c9e02c810c8bbb 0xadc2f083e30bc5) (w 0x87c2a185e287c7 0x152c1554543856e 0x110c04784248557 0x109629f83b30916)) (q (w 0xb122f1c1790599 0x30c1d242c581c2 0xe962e484748187 0xfd223ac5010921) (w 0x16b431643f589e6 0x17262d485dc8923 0x2bd21cec39d110d 0x292442045dd89d6)))) (q (q (q (w 0x4ae15e812a8c5b 0xee20e9c2f503a5 0xbd438243b985ce 0xfce17c83f28e0b) (w 0x185a00cc07b0031 0x13fc36246178be6 0xf8e2d483e28d8b 0x19fa39bc4f103a9)) (q (w 0xbd4172467f8736 0xf061cd83c085cb 0x462155c5110555 0x2040f34119800e) (w 0x8ce2f7823283cf 0x24a39cc17f11b9 0x264450a409382be 0x1d3e1ce899e8e77))) (q (q (w 0x214a017c019005d 0x4aa3aac5ab069a 0x57c172412b88aa 0x8ce1a6823285cb) (w 0x1fa232ac4ed0ca9 0x103a3b3c34d01c6 0x2184383440f86ce 0x4b41ca476988f2)) (q (w 0x103c32b412d8bbe 0xe562f785bd07e2 0x6b2207c94b107d 0x13a40ea47718452) (w 0x168c15f85ea8f0f 0xd341f08977031a 0x5f4168479b8b56 0x202e0a886dc8f67))))) (q (q (q (q (w 0x123a40ec5490241 0x1a2c50c85010846 0x982211c5ef0b7a 0x111c0ae808103ce) (w 0xed403883a083cf 0x1c96392879307ce 0x1d0221fc3c5087d 0x138c3a547418f16)) (q (w 0x1f6a3a4c72f0e92 0x1d423a5c74709d6 0x1f823c9c4e709d6 0x197a413c74709e6) (w 0xe543a440ef81de 0x7441b582fd0002 0x14d42d48a868cbf 0xf3420983b69077))) (q (q (w 0x13540dd88a70af2 0x16fc10f85550612 0x2b2c16b883b0b32 0x12ec1d4803505fa) (w 0x137c22684a30dfe 0x16a400081d106d6 0xbf201ac65f0a6a 0x197c01a88330846)) (q (w 0xd600081d106d6 0x156416bc09b1539 0xbf4565844d0772 0x1e4c25084a306d6) (w 0xd400084df0cee 0x401a869703a2 0x11e42eb889e806b 0x40c2b243b78b52)))) (q (q (q (w 0x145c24b80250166 0x125423c846108c6 0x7d454e825f0b26 0x11a41cd83bb0086) (w 0x131c26f844d08d6 0x17bc2a986570e82 0x198400087490b7a 0x1bd43cb41f58002)) (q (w 0x14d42d4800109be 0xe6e2f781f50946 0x15dc50c85990611 0xcd423083c508f2) (w 0x16a425184bb0752 0x11341cd85ef0a6a 0xc260fa800109be 0x2cc02184010e29))) (q (q (w 0x9423584690926 0x290423c846308c2 0x422683090e96 0x145a0fac1f5094a) (w 0x19dc1f883e308f2 0x434b87930942 0x21ec0ce430983ea 0x176409b802d018a)) (q (w 0x1a4426f8309076e 0x56c22686951492 0x16f42e785db0a32 0x128425185b10b52) (w 0x1b8c34b86770f26 0xb60fa800103a2 0xb425d85310979 0x128c26f85a90d96)))))) (q (q (q (q (q (w 0x1a4433b87930942 0x4413800103ea 0xf1c1d1402d83ea 0x1d541dc8559153a) (w 0x124456580350d2e 0x137c34886770946 0x7d401687930942 0x154c16b402d8002)) (q (w 0xd600084df089a 0x24ec10f853d0f31 0x17bc32b8a5506ce 0xd601a859b005a) (w 0x4de3b184e30ec9 0x67639882a703cd 0x1914123837902a6 0x9f430285bb1136))) (q (q (w 0x31438880cb01a6 0x1f6c3588695056a 0x113427187ef0f62 0x292401681c509be) (w 0x79e0e88001026e 0x8ac20080a30339 0xb3403387150446 0x21bc3068461012a)) (q (w 0x17e4074861904e2 0x34c52685ff0c0a 0x2e450080c50196 0x176c34a82b50f5e) (w 0x1f9c3ec870f1002 0x137c22681e70fca 0x4dc524802d038a 0x2560e88001006a)))) (q (q (q (w 0x299209bc8430fb5 0x11e4520419d874a 0x2540f3c44d08c2 0x20fc18c888e83eb) (w 0xea444e81770bde 0x14d42d4802d03ea 0x22c42bf41f5812a 0x1c02115c37b04ce)) (q (w 0x7d42f7883f0466 0x25429a85a9094a 0x16ac21f4095805a 0x11e443081c683eb) (w 0x1bca0e3c5ef0b7a 0x15f2119c6f109c6 0x7d41478557112a 0x314270823305f2))) (q (q (w 0x17bc09b81c708c6 0x426f844d006a 0x79a01ac095005a 0x2540c9889d0752) (w 0x1ec201ac02d006a 0xe9a04ac7af09c6 0x71e00a80170022 0xd400084e110d5)) (q (w 0x8ce46b86c683cf 0x113435886950171 0x7143cf86c90173 0x401a8a49005a) (w 0x13b438b427183a2 0x8cc26f879b0e1e 0x79c13882f9006a 0x1e2138c001005a))))) (q (q (q (q (w 0x1b6428b84791206 0x91c15b837902a6 0x56c44d8645048a 0x13b413e87170b76) (w 0x181405b80c5038a 0x1b24524844d0d2a 0x34c0658233098e 0xb40f382b504e2)) (q (w 0xd4000879f03a2 0x2924263851685af 0xc2601a80010466 0xe9434d820714f9) (w 0x834532830908f6 0x1b2434a86a505ae 0x131c0e2844d0b86 0x9c40658a490466))) (q (q (w 0x43cf802d056a 0x52c4e742d7806a 0xc6454d837b01d6 0x90c56683bb05be) (w 0x6dc0ff826704ba 0xbe40fa82130432 0x9c406282d70b56 0x1e8c11981e70106)) (q (w 0xb400084df03a2 0x3cc07741e7806a 0xe64379880302a2 0x21a42268463080e) (w 0x1dac273876481df 0x1f6c27387e083eb 0x1ba43658aa88487 0x16a400084df09c2)))) (q (q (q (w 0x2052138c1e70946 0x21a41d4802d086e 0xc5a16bc1e70b52 0xd9c19d873f0586) (w 0x16c42f585610b9e 0xb5c380875b0b7a 0x21a41d48815032a 0xb425182e90b52)) (q (w 0xb5e00084df03ce 0xba6103831b14f9 0xfbc23d83b113ad 0x299417483098d36) (w 0x1a54352867b041a 0x170c06580d3056a 0x129401681c5089a 0x131c0e88a4903ce))) (q (q (w 0x5c39f42d785ae 0x1d6c36086cb0ac2 0x79c01684a30b52 0x2a2219ac00109be) (w 0xcd416b87ad0d96 0x16a400084df0946 0x127453242d783ce 0x5dc1f784c10d36)) (q (w 0x118416683a90e2a 0x200450080e910de 0xba400084df089a 0x34c30284a5056a) (w 0x299219ac0b90196 0x19ec19a820d0612 0x32c06986a505d2 0x2dc34a84a50172))))))))) (q (q (q (q (q (q (q (q (w 0x7d4121844d056a 0x42e18a4905ae 0xd401681c503a2 0x249a05cc1e70b52) (w 0xb40f380b910f6 0x1be404187b683eb 0x13841f986f88487 0x79c01a802d0f6e)) (q (w 0xfcc07742d78172 0xb5c27387db0f62 0x129400081d103ea 0x3be01681e70172) (w 0x10b439285d50ed1 0x118413882f9148a 0x12f407780c5089a 0x16a400084df0946))) (q (q (w 0xb449383a90326 0x1be20e8c1e70172 0x138437941f589c2 0x7d600081f509ce) (w 0x24a4392807710ed 0x7440fa82f907ce 0x426f80ef018a 0x2e40c985a9006a)) (q (w 0x1ec2016c02d03ce 0x1e3a01ac7b709ce 0x2e63e282d3030a 0x87a077c4f10eb1) (w 0x2dc32341d184b2 0x6cc322864108aa 0x7c4418229060a 0xbc44a1823b049a)))) (q (q (q (w 0x292415a884d15a6 0x21344e280b781ea 0x1d720f3c0f5056a 0x131c4a181e7005a) (w 0xbc4022846e83cf 0x79c37541f581f2 0x3cc39341e7805a 0x9660d480d881e7)) (q (w 0xad40bf81790009 0xb43de40059492 0x195c1ab881884e3 0x164126872085af) (w 0xdec16581db03aa 0x3340a8828106f2 0xcca174c4f3018e 0xbfc3ba86cd0be2))) (q (q (w 0x19140e282e90c2a 0x2b4c178824d03ea 0x1c243e380f5056a 0x131c01687890f86) (w 0x9c40f380c7019a 0xb43ae81e785ae 0xba6229846a85af 0x29242fc861b01ad)) (q (w 0xcce22a83888613 0x1baa19ac15d1279 0x2a216bc02d05ae 0x3e446c433b812e) (w 0x81617d82048713 0x23c21cdc51f120d 0xd0c31343a5856a 0xf1604c8830876f))))) (q (q (q (q (w 0xad41e6c1ab05e1 0x18521f3c0f507c7 0x99c05a43f381ea 0x104e07a810c816b) (w 0x151a0f8c1ab03e1 0x10b6356812113b6 0xe4214ac295043d 0xc2221fc36502c6)) (q (w 0x147c25d447b8666 0xddc13d85ba892b 0x1a408b427b86f6 0x128602f8572893b) (w 0x7b6521833303d9 0x11b21fac3f50fed 0x11b62b9860908aa 0x1822261c0f70985))) (q (q (w 0x8aa28bc0cd018e 0x290449184790632 0x1be2115c5bd0a6a 0x1dea28cc6f309ce) (w 0x1c5a298c77d09c6 0x1ba229ac71109ce 0x13b43bd453d82a2 0x11544cb45558f06)) (q (w 0x158616a81ac88ab 0xb322b2c0b30611 0x19040c286470636 0x3e413e81b30c8a) (w 0xad444d828305de 0x4ec20a848c8367 0x144456c4573815e 0x7c0ea45118a26)))) (q (q (q (w 0xf6e0d283da8a27 0x14ba2bbc0230b69 0x161c234452f8812 0x13bc2b145999412) (w 0x11c04e44ef8a42 0x6f22dfc111108a 0x173e26b84d500a6 0x17562c7859b0619)) (q (w 0x175e3ae802d0ebd 0x1f322ecc02d0d5d 0x2a3a2edc74509e2 0x42230cc9d9005a) (w 0x192a313c10d003a 0x82a320ca390c9a 0x178a029c80500a6 0x841ce45e3864e))) (q (q (w 0x43c23384630076 0xfc268465f8212 0x1346343810d007a 0x43415d803d14a5) (w 0x85417782f30c4e 0x43bb468792da 0x1aac29946978eea 0x284323469b8ca2)) (q (w 0xf0c1ce867d0143 0x1b7c11381d48787 0xaec323467d82f6 0x151c4d086ad05e2) (w 0xdd21e1c0010786 0x435746b18646 0x13be14084ee8d83 0x1b1e2de85ef1245)))))) (q (q (q (q (q (w 0x20dc2f2853f0b8d 0x34c005453f8916 0x1042005c2b50196 0x114423144118196) (w 0x179646684628b8f 0x27b2267ca07099d 0x120c46246d988fa 0x139c26c86bc8dbf)) (q (w 0x1b8e1d183a709be 0x1bfe06480cf0c09 0x137c276830d12b9 0x16b44ae47018aba) (w 0x20ba390c4ed0e02 0x13cc360466d8cda 0x3ba392c3f913b2 0x60c40440ef8a42))) (q (q (w 0xba393c8f5064e 0x56c339848d03be 0x3d42a08aa9018a 0x68417889ab01d6) (w 0x1b8c0d182b5156a 0x15744ae85d50002 0xe7c1d183a1072e 0x1abc22687250d3a)) (q (w 0xbe1fc861913b2 0xe9c00085af0e01 0x186435789d90742 0xb1c01784a507f2) (w 0xbc26f8000805f 0xbe35783f913b2 0xe9c2ec87210d81 0x1cfc1fc89d90742)))) (q (q (q (w 0x16ec1bc402f805e 0x37407286ba8343 0x1cc03486ba872f 0x1b403b86ba80d3) (w 0x1ae035833a873f 0x1e1a19dc15306a1 0x89c1bd43518502 0xc7c1ed45af8462)) (q (w 0x176615a8a768bab 0xc4e09a83130275 0x126a34ec34114e5 0x11ba360c4830e5a) (w 0x1b8e07a89df1232 0xf6a380c4830eb9 0x23dc28d47218576 0x110450d472582d2))) (q (q (w 0x201402983c88e63 0x1d064d08a028e7f 0x169a3a4c15306f1 0x141c52f40c18182) (w 0xaa455c474b888e 0xbec0b186728eb3 0x166621385988eb7 0x746188823703a1)) (q (w 0x23b4066801f1099 0x1ae221806a846f 0x119423184070e29 0x1ae601786b88623) (w 0x1bb23b1c0df01ce 0x1d123b2c6eb005a 0x23aa3b4c743005a 0xe2a01fc03f007a))))) (q (q (q (q (w 0x17aa3b5c16305ee 0x12723c3c59f0b82 0xb04017449d81fe 0xb6c2d6819b05be) (w 0x198c542882c8f1f 0xbbc04382f08f27 0x59e0b382c4810f 0x812162c5a90d95)) (q (w 0x1404398420582c6 0xede2f883b68d97 0xd122a1c48b0a85 0x143c34d43458bea) (w 0x14fe2de853e8beb 0x85233ec4e50cf9 0x13940f8421586b6 0x13964c4864083e3))) (q (q (w 0x1342005ca490015 0x138c3f644d189c6 0x13cc3ff46418fea 0x139c3fa469b8ea6) (w 0xb427086fa8e63 0x1e6620487148f2f 0xea422f82b10ff9 0x90418942b18646)) (q (w 0x2034189424187fa 0x117e39887fe87fb 0x1184231898904a5 0x5144fe89d684a7) (w 0x11341f7847f0a46 0x1e6e1d188048e63 0x51439884ad13ad 0x1d4a23fc00108fe)))) (q (q (q (w 0x1ae2256c7ed09e2 0xb43df47318022 0x54424b479f8f9a 0x1ec611184b48f5f) (w 0x5c23dbc99503a9 0xed426047c581ca 0x3940c047e789ee 0x2056047806a901b)) (q (w 0xa7c195808d0271 0xb43e0436186c2 0x54437048198f9e 0x93412a84d28dc3) (w 0x1f5c00087c8904f 0x156c27d81f89063 0x1a1a41bc2f50326 0x83e107820706b2))) (q (q (w 0x4e21e4c3c91209 0x65c4e5448d891a 0x1adc093821f0cb6 0xb9c41081330276) (w 0x12fc3d38830832f 0x106405781f3054e 0xdac17e8415083e 0x196c0b08135022e)) (q (w 0x4cc18c888f02ee 0x5840cb876d0282 0x1f5a0cbc0970132 0xf7c1ad8359000a) (w 0x1db411d888f0046 0x494099831905ce 0x1f435b87530162 0x5843fd819700e6))))))) (q (q (q (q (q (q (w 0x1e5a058c0970132 0xbec1c941978202 0x10dc10041f3854a 0x36c07184170eda) (w 0x426f8719018a 0x26aa1efc1970df6 0x7f42a084178346 0x213404181770d2a)) (q (w 0x1e943ff87b909da 0x1bec00084df089a 0x4f221bc2b5032e 0xdec1ad856d0642) (w 0x54c3a484af004e 0x1b6c181884d10d2 0xa94153893b0f0a 0x1f8c3fd82b5086e))) (q (q (w 0x10de13381c50002 0xf7c21b81130ed9 0x44e06281970df6 0x15b431b83330bf1) (w 0xad434a84af004e 0x1e143b6884d10d2 0x31408982fb05f2 0x1bec000844d0f4a)) (q (w 0x1502089c1c5032e 0x11344268869095e 0x2a21efc2b50002 0x1f40588313082a) (w 0x54c32d86db011e 0x624110822306f6 0x18dc0ad8785038a 0x2a7a03ec7a50bf2)))) (q (q (q (w 0x1e9c32085bb043a 0x137c3fd84a504fa 0xb2c03e40b1856a 0x68c3f8407d8eda) (w 0x16ec500889b0fea 0x1f4447832110de 0x34c30280b10fda 0xccc1dd80eb07be)) (q (w 0x1e943fd84691006 0x1a54089800109be 0x1e143f18719089a 0xbe43b682b505f6) (w 0x1c6203ec1970df6 0x1bec40180eb1212 0x1f603e8113032e 0x13ac3fa809b1009))) (q (q (w 0x1f43a9869b095a 0xfa03ec44d0002 0x17cc4d6403f8076 0x1f5c03e87c88137) (w 0x44e0a5837a8163 0x27a20cbc1610939 0x16542d2421d8b22 0x10de27189ae87bf)) (q (w 0x127608484a1021d 0x1aca250c27313dd 0x19244a243818702 0x12be0a8897a895b) (w 0x1ae22a0c7010ec1 0x4744878af900a2 0x148436c8954823b 0xa5615082948b2b))))) (q (q (q (q (w 0x302150c15113a1 0x156413240c18186 0x124c20285cc8187 0xd6c3014405890a) (w 0x8601083fa8b4b 0x7ca1fdc5370af1 0x15043b641f38be6 0x278c40145418bae)) (q (w 0x118401287570af3 0x15043ae844d08c6 0x6943db44638ebe 0x118c17b843a8a83) (w 0x11d430986ca8b9b 0x128c27a85ce8baf 0x17722e7c5b10aa6 0xaa613382a911be))) (q (q (w 0x1c2a187c30f08c5 0x195c3e74613868e 0x156e2ad84628c83 0x22da32dc34108c5) (w 0xcac3854407880e 0xfa626483e88d0f 0x1c52264c0ed1409 0x1ff420487cd156a)) (q (w 0x120c0b9858308c2 0x1f6415a80cb01a6 0x1b2e0fa847a8d37 0x1a6e11d869b0f7d) (w 0x2572210c0ff0841 0xb0c48d46db811e 0x13c1b2877a8df7 0x10544ae470188c6)))) (q (q (q (w 0x4d40e880ab0e93 0xb43e641d18266 0x1efc0ae86db091a 0x1f6438087ec891b) (w 0x744098848d0916 0x4c63df815d0db6 0x1f6402788c90fd9 0x4c409c83610ef6)) (q (w 0x37c3df86f108c6 0x5740a381d101b6 0x1eba06fc1250db6 0x1bc409a87d908f2) (w 0x1b6c0ae84210176 0xc6434d4131824a 0xadc3f682e708c6 0x57409281490132))) (q (q (w 0x4d2098c0df0262 0x52405580bb0e92 0x1dec19580990522 0x49436d815d0262) (w 0x207c3e640bb81be 0x4cc23c80c50f7e 0x57409280bb0272 0xaf439040bb8db6)) (q (w 0x49607e86b881bf 0x254a098c0d115ad 0xb43e34139846e 0xd720a4c7d5028f) (w 0xf0433580cd154a 0x114c1de84050d0a 0x11ac22a846f0b06 0x3d417881af15a6)))))) (q (q (q (q (q (w 0x1f543f081d1856a 0xdac3f981490ffe 0x1f1a148c7a10fee 0xd863ea87ff0262) (w 0xb1c1b081e70fa9 0xa463f082910202 0x12c41b0c4090d51 0x1184559888d0ba6)) (q (w 0x5cc477858301a6 0x1f1c1e0c2b50906 0x24417844058ffe 0x34c32783db0c0a) (w 0x5fc39985410196 0x1f52048c2b509e2 0x90c08b80eb1006 0x1c52121c75105f6))) (q (q (w 0x102401384b10072 0x231423386b908a2 0x36c070884d15c6 0x1aa201cc483018a) (w 0x231423380270962 0x1a543ea4421909a 0x34c065845d0e2a 0x118422687d488a7)) (q (w 0x90a229c42108a6 0x27ac1ff84530122 0x5a43e384830072 0x101418f83270e2e) (w 0x1be43d087f70ffe 0x93428e40918522 0x90e15a881b05e2 0x2463f081490121)))) (q (q (q (w 0x2b5c01287a10af1 0x1ffc241844d08c2 0x2443f087d5028e 0x1d6c10281248123) (w 0xa460c081910293 0xc5a048c0910f8d 0xc5e10f829f1152 0x19a441c894f05b5)) (q (w 0x20c0e943418682 0x51e0a387fe83a7 0x29fa202c0d10c01 0x117628f84538752) (w 0x1ef2246c5070c55 0x9c43e5451d8002 0x1806204898e84e3 0x284a2f3c31b0bcd))) (q (q (w 0xc94328462b8b0a 0x1a6e31582ce8cd7 0x1aa6384802d0e15 0x118a36dc49d0ae1) (w 0x101c1d747018616 0x1484449440795d2 0x1c862458a8e8e2f 0x25623a4c04f0e01)) (q (w 0x20a2073c70901ce 0x2b5c03e47518e5a 0x91c0d94757805a 0x3e401186048367) (w 0xb34167827d0b76 0x292444d82f11356 0x1040054247856a 0x2e15a82ef05da))))) (q (q (q (q (w 0x292417780df05e5 0x292419385d481bf 0x16e2166c0cb01a6 0xad452481430712) (w 0x148431a89828b73 0xc6455345d58906 0x1d76241894d0c6b 0x1cc2185c30b0e89)) (q (w 0xc2c3e54731802a 0x1cc600b87308617 0x1d7e3ba802d0eed 0xaaa245c48b0e61) (w 0x100e2b185690806 0xd423b0c44d1501 0xd642d243518356 0x1db619f84628b4b))) (q (q (w 0x1e5e0cc833d05b9 0x1d123d0c4310925 0x138c31247a5943e 0x9439684270e9e) (w 0x1d843ab88a50926 0x3e43a184830002 0x1e94199874d0e7a 0x109e3a287690ea6)) (q (w 0xbfa1ebc99307ad 0xcfe1c88393067e 0x2352213c4270e8d 0x3442c4858709b6) (w 0x38e071846289b7 0x118a160c2c108c5 0x88c40442f785ee 0xc842d7837b1426)))) (q (q (q (w 0xd261a484628b13 0x118a0c6c18d08c5 0xb8423142dd85ba 0xb7e16f846285c3) (w 0x118a198c33108c5 0xb8c231433d867a 0xb6e16d846285c7 0x118a2d7c82108c5)) (q (w 0x39423140dd81ba 0x16ae2d5846281cb 0x118a2d6c5ad08c5 0xbe423142f585ea) (w 0x6460c8846285f3 0x118a15fc2bf08c5 0xce42314337866e 0x64e0c984628673))) (q (q (w 0x118a0ccc19908c5 0xb1c17f419b8336 0xbf616382fc85ff 0x118a16cc2d908c5) (w 0x2044231434d869a 0xb9e17384628e7b 0x118a014c02908c5 0xb1c1aa47439252)) (q (w 0xfb61f6846286ab 0x118a3a3c9c908c5 0xd2c231474d9072 0x1d4e4a384628697) (w 0x118a21dc43b08c5 0x1a64231468b8d16 0x1b0e36184628d33 0x118a286c50d08c5)))))))) (q (q (q (q (q (q (q (w 0x19542314769957a 0x1e96163888a8cab 0x118a1dcc3b908c5 0x1fa423147058e0a) (w 0xb9617284628f4f 0x118a215c42b08c5 0xb1c37a43e187c2 0x1d9e3b384628deb)) (q (w 0x118a3aac75508c5 0x12442314395872a 0x79e16381e68923 0xb5a211c42308c5) (w 0x60423142d7858e 0xc4e16383128303 0x118a34ec69d08c5 0xb1c1fe476b8ed6))) (q (q (w 0x1d8e3b1846287fb 0x9023c7c78f08c5 0x1f142314241858e 0x1ede41b84628f5f) (w 0x118a10ec21d08c5 0x203423143df87be 0x30616380c08f8b 0x118a148c29108c5)) (q (w 0x39c23142c7872e 0xe5e246846281cf 0x118a0e9c1d308c5 0x175423143418682) (w 0x17563ae8462891b 0x118a185c30b08c5 0x21d447044638f2e 0xd943ba475d875a)))) (q (q (q (w 0x173e2e787ce8f2f 0x1a323f3c4a30fcd 0x116c2e840218042 0xf6c10685b70a9e) (w 0x178c1d281a90c12 0x2bdc11d80d30196 0x1f3a0d4c2b51136 0x45a154c43d0552)) (q (w 0xb4a05ac393016a 0x1fe222dc0d30952 0x3343d944a981c2 0x135c47c81c68c13) (w 0x170415f85a68f67 0xb6c23c88ac8b4f 0xc6438b45c18ea6 0x20a22e0c5210b82))) (q (q (w 0xa2412a84290e56 0xee2144c52109de 0xb8a214c2e71206 0x130219bc2bf066e) (w 0xc7433547178e86 0x14a409e818a8cd7 0x2443c1413d8a42 0x1cae45c87be8317)) (q (w 0x1732113c2270f61 0x28c4344475382da 0x40e06681030bfe 0xb8203ec02d00f9) (w 0x10822cec58f0b3a 0x188a210c8c5127e 0x162c22882f10e82 0x14dc28084ba8bff))))) (q (q (q (q (w 0x2fc35c43b38766 0x2fe1f2811700a2 0x38607080db07f1 0x1f2a344c05903b5) (w 0xa4c1c647b18906 0x16944b347e98be6 0x34c005888f0fdb 0xc8c1588aa68fe3)) (q (w 0xf323fbc483116a 0xb7a1e6c7450566 0x17fa3fcc34d01c6 0x170438547fb8b0e) (w 0x176c2e787d49007 0x173e3a284f309d6 0x94612882551135 0x1f5c38580390125))) (q (q (w 0x14843e684a70f76 0x1f5c3ea8a230a3e 0x27943e640938f56 0x1b3c21c80930d32) (w 0xa8c14b84fb0f96 0x1f54343838b04ce 0x1ed43eb836503e6 0x195406285e48127)) (q (w 0x74c50787bb0f9a 0x129e3e583190eda 0x34c55985b70485 0x3ac3d881730196) (w 0x8ec06281170f76 0x20c3e784a7056a 0xc643c687d10d8a 0x5c443e44a78f96)))) (q (q (q (w 0x16d20b8c4710ce6 0x2acc2e985b70a42 0x29840b844fb8ba2 0x1f5c2538319056a) (w 0x129e3b6870a82e3 0x864145838b02e2 0x1f543da80930426 0x21f2049c36503e6)) (q (w 0x1f2c01c86730032 0x1f340e987bb0e16 0x1f5404984ed0f56 0xd943da81f30fae) (w 0x165c48d829c8127 0xe3c37a86cf0bd2 0x159c195851f0872 0x135c2a485590ac6))) (q (q (w 0x1f3c2d884f70946 0x3ac47381a30356 0x1d142798365022e 0x147c1e8417184ce) (w 0x16c427b84a309b2 0x68c3e781771446 0x7642ee81db0d9e 0xe40b8805700fe)) (q (w 0x1d1438584f30aba 0x24c3d582670f96 0x9142db86648073 0xc6419581730352) (w 0x1c2c3e580390716 0xd941b5878d0fa2 0x24c3a282b50bc6 0x9b412885668073)))))) (q (q (q (q (q (w 0xe43dd417189e6 0x19e420340398f9a 0x252432785810f62 0x15040ba84b51302) (w 0xe40bf8ac10a42 0x1d143e884f30bc6 0x2d201cc2b50126 0x6ac06288e701d6)) (q (w 0x173c05ac7cf0476 0xe3c149843d0632 0x1d141b285f30726 0xc641a180b48353) (w 0xe43eb85f1071e 0xd940d487d509e6 0x241201cc0930e8a 0x128c02882df057e))) (q (q (w 0x1f32028c78f0b5a 0x45c3e780511006 0x75402b81a30356 0x5dc11a87d703b6) (w 0xe2c0c085f104ce 0x1f542798365071e 0x14625387450876 0x14405ac0e30e15)) (q (w 0x1c2a01cc0930072 0x1aec037811702b6 0xb7c0cd82c110fa 0xc642d680b505b6) (w 0x1be0cd887c80a3 0x1f52028c0510f55 0x99c14282010a06 0x68c54187688127)))) (q (q (q (w 0x99c04981f70d9e 0xb8415986c3073e 0x24e0c985ad016a 0x6a62c684b903ed) (w 0x1b3c1bd81530f95 0xe7c02880eb0352 0xb8415f82b30d86 0x24c0c985ad016a)) (q (w 0x6a408981168353 0xe7c02880b50126 0x3443e40938d86 0xf241a4870a801b) (w 0x68c1e687cf057e 0x1f3c3f382b305e2 0xb6c07586bb079a 0x3416382e10e86))) (q (q (w 0xb8416085ad0126 0x1bc2d6800d058e 0x45c04b82c6801b 0x584223807f015a) (w 0x9fc3ea86cf0f56 0x1441bd896104ce 0x1be00680930e8a 0x1eaa04bc0b5032d)) (q (w 0x340a5811700fe 0x3404b82c6801b 0xcec3e5400d80de 0x1d14028800d0d9e) (w 0xe43bb400d8126 0x343bb8163001a 0x13d41d287cc801b 0x257c4ec831911f2))))) (q (q (q (q (w 0x1462f9843d0aa6 0x17cc4ec85d70f55 0x13ac39c87cd0356 0x1d142e680510f9e) (w 0x1ddc0b1836503e6 0x57c38540518faa 0x1bc343839080df 0xa94037c5f306ca)) (q (w 0x31c30040938faa 0x235425a884d1172 0x25e15a849f09c6 0x1f542ab80930eed) (w 0x155c03787d48127 0x1b3c2178ac680df 0x1eac283874b0afa 0x17cc15280930f96))) (q (q (w 0x14437687d50eee 0x184c1aa86868127 0xbfc1c9838d02d6 0xc2c28087aa815b) (w 0x31c23e8102816b 0x18430a84330fae 0x1f4405686cf0c26 0xe343a286ed0f1a)) (q (w 0x126424b80b505fe 0x1bb43a288e30be6 0x52c19f870a80c3 0x17cc2be836500c2) (w 0x2b1c36740618f96 0x1f2c3d5842f088e 0xaa43a240ad8dda 0x2d40568060816b)))) (q (q (q (w 0x24c05a806f0dda 0x14437687d50eee 0x17cc14f885480a3 0x1be1d98a8880c3) (w 0x283425f40938b3e 0x2d614f85ec815b 0x3ce24e80f30a2d 0x152c1de88fb08d1)) (q (w 0x44e0cc82e28207 0x16240638a051109 0x85410782b511ce 0x6a61418848832f) (w 0x2a0f9c39b08cd 0x10440d420f81a2 0x2acc3f840419136 0x84e19188b5056a))) (q (q (w 0x85623384010cbd 0x1f4226892d04a5 0x1ff444c8aa68433 0x133a128c4830646) (w 0xc8c1e042538a8e 0xaa6069875c8527 0x109a163c5790ead 0x64416d430b85f6)) (q (w 0xd64121433f85ea 0x3d456980c71032 0x1f0c524810103ce 0xc6c1ed41e7805a) (w 0x177c23b85e086ab 0x104402284cc871f 0x23bc32585811516 0x116191864d0ba2))))))) (q (q (q (w 0x193447785771119 0x1e1c37d43938646 0x1eda1cdc29f0bd6 0xc627c855b0062) (w 0xe7e07680f10bf1 0x239c085803d010d 0xeac31b863f073e 0x21e17d886c807b)) (q (w 0x2acc44d835b0725 0x283c38c410b856a 0x136026884485f7 0xe4e366802d0d9d) (w 0x1e7c2d4848b105d 0x144309855d0e66 0x122a1cfc70b06d6 0x1c2c1b580510aba))) (q (q (w 0x1c2c3b281690cda 0x1eec1cf80c501a2 0x17c4028855d0c26 0x5a4385439f86d6) (w 0xe21d9c7770757 0xece1d9877705ee 0x80421343bd86d6 0x16ac32d82de8793)) (q (w 0x1d3420f8668879b 0xb7a1e8c5ab0cb6 0x1c32200c5930b46 0x64c213440781c6) (w 0x37416082e0883f 0x24e434787be85c3 0x66c3e244338d9a 0x337)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(2,2150150837085292667578302660231172),(4,9445602264933327044669),(5,3173222820734786797589),(6,1031425480005959732),(8,1671301),(9,995384038536683655),(10,1671303),(11,1671315),(12,76171182104311845520310405),(16,2535581007852403211568362258038825),(20,846777894210412596),(21,7674633752568625463432),(22,16979255381),(23,80273342496881),(24,8523427192482896879668),(25,73753035317191153793925269),(26,131956832010345),(27,5111761501465224958596606862622853),(28,869295893890932822),(30,2069053393272436335044469805228036),(31,5838544903),(32,4161183751),(34,1393946316763989729062277889450565578938236972),(36,7969822190145161560199),(38,57430138351365318950174864),(39,4612122914324849532953),(40,7516897344),(41,132506655170695),(42,62126769430560),(48,8892199941622528835753),(50,19948751844240868136501252),(52,689131017068421206),(53,7564070381716679786631),(55,9003096601389707108448),(60,76472675441738631404036244),(62,8322211925),(66,468400752277233669),(67,72846340790319256830156936),(68,66498484090646673965162644),(72,16107708528),(73,9261364535817794035808),(74,126459139653737),(75,3800484171886006312966),(77,8892375605649107067056),(80,118780872928278789386240038),(82,68726725247027),(83,4612194981816908029993),(86,70126147029229946415054908),(88,2064508),(90,9445859000902036758700),(91,3763527633344072458260),(92,2150185501824687082370019671310342),(93,8412422443576889213028),(94,57181517570055),(95,2676405240424182547944638776835283380780204164),(96,9224480056518695411765),(97,8523251542751781896334),(108,25389877416323669033009156),(110,84122639949876),(111,3910988990995329368068),(112,923324245542609030),(113,86321931657268),(114,84122639835188),(115,81922609545268),(116,123314344747336099095494722),(119,4612194980714175078420),(121,123615875086331373792002073),(129,508963939410436175),(133,309517050045328038043224178726),(137,73752924452052736723288116),(138,869278299288141848),(140,1324114371378741267),(142,4868313155729237254552852064575624),(144,60480052568105),(146,1080948033342980228),(149,47830500802579),(150,348491185633614272747026863485177120096416),(152,4612122915425703338009),(155,126459138875488),(156,14647012061239996260375),(158,2535581007852476854415173825634308),(161,292768064666509353),(162,68726725238869),(163,131949717749847),(164,8855306443027668697220),(172,563009333223735334),(179,8117414155484079988869),(183,436884902009765913),(184,508950741915131945),(185,563017030140862524),(186,68723436593188),(192,7121289979352054923316),(195,10773132750418941878276),(196,10773348923201055662084),(197,16107044928),(198,95119098552372),(200,92919806599220),(201,125905424130100),(203,1393940865599187877338018776058716717678903300),(204,125905692565556),(205,8449478083851418902580),(206,15052984568043270545461),(208,14905446628855168466976),(211,98531217871283061716066310),(212,16617114680374698624529915933180100614),(214,37480611392548597437677612),(217,144296673280162957671179105700873991684135),(223,4161232934),(224,122407539720160235898421252),(227,1859788),(232,2535563674878206218888141687136281),(233,8449514115398290841652),(241,68725584339012),(242,277331515939669825596911108140),(243,626423956413294481836932767748),(244,4169432579004164341805),(246,224855966539780),(248,477438192128532521),(249,604183958513105483256189067284),(250,5838880775),(258,869287647083921543),(260,2474731303161295887597871634464812),(261,132506655170726),(262,224307217989731),(263,387356301359226901),(264,3910998008641286946860),(265,20771337617173113915336937560414158872),(266,262471096758663081733174534164),(267,436884902143926289),(268,36875927261441581319364686),(269,3837377684775725506565),(270,1130504672546816052),(271,12483674284),(275,468429893160804397),(277,633901773564580930585797074976),(279,2662693),(281,131956832239721),(283,29139205824517),(285,4026966036),(286,125355601207437),(288,5111761502976050173704969630416949),(289,2150190453584585937943940529537028),(291,32040260853939468195242022),(293,32040223973969267557703684),(295,3355828239),(296,4612140935321771057205),(297,7424169085695885779005520139108398),(300,207993875794613580256837255172),(304,315820256432414144776914379189220323500168),(309,747659117976141924),(312,2072672),(314,9003096605238333579460),(316,292766964148019217),(317,14905478176593689411616),(318,454899300049502253),(321,5838979091),(324,1393950400152392775371474128913746846206492713),(328,72542670466859851316363316),(329,4612190474917672132661),(330,132503634845841),(334,106115355779217),(335,12953575596),(336,563003285440045081),(340,55531041890309),(341,279808000370424893023302664236),(344,574473393843658247406673633301),(347,139100905914525),(351,12550823988),(352,12013690932),(354,9335097462319832735945),(355,3579060210200908038148),(358,309517049491786097645614063637),(362,468429893160902701),(363,1139537709519003701),(364,103914923008052),(365,846777896022474804),(366,9002857885867223318580),(367,9002857885867223187508),(368,9002839860471919697972),(369,9002857882567748780084),(370,869287647352356916),(371,103915527053364),(372,6107619350),(378,106115288604724),(379,106115288473652),(380,101716168220724),(381,138548934877277),(382,105565532782645),(383,101716101103669),(387,4094124070),(388,3099161102320341663748),(389,106115288473640),(390,623995533130310267332200071364),(391,106115557081140),(392,30226281806164425760096260),(393,5111711971772292256281481385705525),(394,74357498236005667703169159),(395,7121289987050045800602),(404,262473817100029646078455365636),(405,106115557081245),(407,8892267488468502978696),(408,106115557187636),(409,712723),(410,9335043388883103547537),(411,9002853371271070253108),(412,139100906020916),(413,436884902009708561),(414,106115557072948),(415,7121289982100498325556),(416,626471413208862993689460506676),(417,139103724642493),(418,9335137994714801250492),(420,103915459944500),(421,9335160519309470924852),(422,139100905775156),(423,6789090952341407989856),(424,508963387104108580),(425,563003284902903825),(426,17613609744134619507625035638522396676),(432,4132561619850535206916),(446,6789090952337917386761),(448,13540410107939457957927),(452,47832111587335),(455,633901773896676373164203671724),(457,16979722256),(458,139104396042292),(459,72845197092188886196756532),(461,4706091024656767482253065239896211),(462,32039670540121858879045636),(463,1139516814368612393),(464,108311694327940),(465,109411205955716),(466,55529364168745),(467,124804368744580),(469,106113677860950),(471,1459212463857246212),(472,1459221259950268420),(473,84118411411508),(475,1139544862318452929),(476,95669055627316),(478,106113140441140),(480,4612190474917672091701),(481,83818490240793350183027610358336598539728236778405892),(482,8892186424225972928657),(484,8560118009300698333224),(485,77380587615855029379383470),(486,9334921797192131969076),(488,139101979811892),(490,7121289990348714901657),(491,4169432579004298551318),(492,8560194581487600410695),(493,262463237744544753136515039236),(494,56630687637529),(495,950360687451996212),(496,9334881253798960111668),(497,56628405936150),(499,463918593932075033),(500,4706053878899986966134732150915176),(502,77380587377136756438736948),(504,140754468790447),(505,436896995362414609),(506,131948576514089),(507,58337681405931764137042065),(508,112709740839044),(509,72846562326921515114274992),(510,41875144485144063628145144922815725621),(512,1022420481855356980),(513,18777536198221792527885992874081648684),(514,414377898519330841),(515,84122639532084),(519,9445872513900344877244),(520,14647097636781151133702),(521,47830903496712),(523,11207893011),(526,132504104681649),(527,125905154768936),(528,37783064348007571168526356),(529,1139543212245458996),(530,9335083938325132976273),(531,1376296),(532,66497340266404517508161588),(533,6789185535630768283700),(534,14462751813578181165097),(537,4868342849060256736261710994374697),(539,59380540940356),(541,1085473625417711668),(542,132506654875825),(543,1153027620096835737),(548,7121298999747664085137),(553,1062977070776754213),(554,5838675987),(555,508963939410526255),(557,46733271146501),(558,1044961014946766885),(559,1135039062928752745),(561,73752924474574033730773044),(566,123615875104352918053109764),(570,1085493418036633764),(573,3210111784389709971460),(575,563011532180086869),(580,508966138500735024),(581,139104328851613),(582,3732329835106637126115377539620916),(584,8560320698774203703348),(586,9003056068993060733037),(592,562985690569449504),(596,59243416400322270162124933),(598,262470492258846274375257702404),(599,4612122914325856264217),(601,1112516666678870180),(603,126455716831366),(607,1062977070777794724),(609,1787976885251268612),(610,34088216289321),(612,17614360195764927892965315670062587908),(616,3800484196624749502471),(621,454917993894682649),(622,508942496182009897),(624,5839167513),(626,14610384306913283522592),(631,4612194985665198825513),(637,170159960956072910758540519196124294455300),(644,3910998008641286930471),(645,1153058959534121150),(646,1085464827512627252),(648,58830784634918),(649,3837138962656239099909),(650,508960090381033489),(652,1080990364607520792),(653,77378373727307819205763225),(654,6980108375),(657,68725584339004),(661,15089914069593136472110),(662,4169459613798484017169),(663,13429734148748914237484),(664,1035953271506542656),(665,13429788191944442740780),(666,131956831649897),(670,900803494867902497),(671,76473561025074554004021396),(673,9445872489157440684189),(674,1135039063399170220),(675,1648379043718479918),(679,68726054076475),(680,10773132750418941878293),(682,1080989267780247616),(688,2515281265576933626857288125284398),(690,3099161103420054618116),(694,722987208486467894123423760388),(696,123315045795675641727172640),(697,5111632738773631978111855227928712),(698,68726724976693),(708,562985691106353184),(714,1010196855158174859230102298690),(716,468430991934496847),(718,1112490274037334068),(722,1751958533525987372),(723,9076897086833086128180),(725,16980549684),(726,16443547700),(727,6936696433976699617332),(729,16912310364),(730,262473513614020486333089488900),(732,2150150839201171137847782577160196),(733,1819512527936544812),(735,537323407446460821657103761545),(736,2542535428371578334621905728170892783631368228),(739,50583239294995),(740,9445872513899338244253),(742,1085473623807041588),(746,455599717226260582550557196340),(747,633898146344278616346611490854),(748,68723839246372),(750,56628070391816),(753,562979093835259945),(754,563000536660934676),(755,382841706414252057),(762,37480722248663321169739820),(764,1751936540138848260),(765,7121298997547969544253),(766,1769950938648330244),(767,17282053276055325211179734344141045764),(769,1751958533056086060),(770,1823994134176776196),(771,3318039),(772,238718270792998917),(773,37783101295547713162223684),(775,139103590424767),(776,3318025),(779,1139543212447031489),(780,2072780),(782,3252501),(783,3318037),(784,3350805),(785,25994340200031293565616132),(786,3763487110841554223108),(787,17593863946245),(788,60755311558114304230326407),(789,563009331411722291),(790,885524789128048197636),(791,3318043),(794,851249055560015940),(796,3252517),(798,3350821),(800,1139543209627402326),(801,3252519),(802,252559716987521837668862312452),(803,1769972931565568044),(804,14352044320389790793794),(805,1783483730447679532),(806,68725651284027),(807,1819512527466643500),(808,1842030525603495980),(810,55616048501530842670792756),(811,139104396042430),(812,3837138962656239214599),(813,139101174472756),(816,125355600715872),(817,56631627399206),(818,3910998008641085620268),(821,15089999660526313381934),(823,9335137996365948010660),(826,3252549),(827,131956697530473),(828,3318085),(830,463926289976598566),(831,32040297760945562395926534),(832,3318087),(834,14942340130748496445506),(836,3837138962656105013255),(837,1139543212245098548),(838,37783101318059662709923844),(840,131954818482281),(841,141300197097568),(842,47834259169287),(843,12885753920),(845,4612172442925298786324),(846,8855504620655411175476),(847,1026900988382969956),(848,109960961769604),(850,15089828512195668254741),(851,3285357),(852,2072732),(855,80273342496852),(856,562985691710398512),(858,864771401797632064),(859,1134987379439861884),(860,131951194325124),(861,80273342496854),(862,1035908187637710950),(864,563003285440143392),(866,69822882543159460287029401),(867,139104396026044),(868,131956697014368),(869,3210111798683562582020),(875,68726725025851),(876,68726725288027),(877,20771479608897131142536893335381155860),(879,563009333559468052),(880,79792683055667943508590596),(881,9076843046387409674265),(883,684627416702812184),(891,563012080190865453),(893,9224227824150619857043),(894,59380540940324),(895,14942245541958624911366),(896,8412152194057900466201),(897,53331615809553),(898,1153027618821636148),(905,9445602263833815384224),(906,3689691126247949647876),(907,604184865318294815094921658420),(909,68726255427661),(910,1085494517548261569),(911,563012082607079492),(912,139103053258836),(913,80273342496864),(914,9445602261634255134873),(915,563012082606710829),(916,563007134804648013),(917,8412183728603288600612),(918,68725181653069),(919,126459138875433),(920,1966284),(921,55528894308372),(922,8032114009533835648090066039087128),(923,454889953395261476),(925,18777455061154226417482989511427604516),(926,8560158540048412770356),(927,132506655170760),(928,468430992672440327),(929,1022418281489924148),(931,134698496589876),(932,564538440425052069116923682841),(934,139102986444852),(935,20771337617170997999964174930765987844),(936,20771337592412197324946041076980236332),(937,1085473623337214004),(938,1139511871331786804),(939,53332153114644),(940,77380144655278989489971345),(941,869287647083937940),(943,16980115520),(944,563003285574426692),(945,1080950232232017972),(947,9335164991570600730676),(949,7121298999746992742452),(950,106115556941876),(952,37480611392548597437677605),(960,105561505751093),(965,125357748199465),(967,69217939977452939333476404),(969,110620845033842073299173446),(970,1153027620096835741),(971,12818481216),(972,4021840605965778468868),(973,8892371100945806835844),(974,1139544860908855453),(975,16980410468),(976,62128917282895),(977,131956697792617),(978,684599925623136277),(979,1112492474402766900),(983,65289115463598735545638964),(985,633899657944423628240766501030),(1001,292763115857453076),(1007,5922721126019523290836145675747332),(1012,8892199942722308997295),(1014,262473513872351464558688509956),(1016,144296340668922915324862718987061113847829),(1019,70126146709437536547643445),(1020,76473560930493464069742644),(1021,2109625640422907954469256739094532),(1022,563009333223759925),(1024,56630687973455),(1026,132506655170758),(1027,563009333223923780),(1029,702645111263600673),(1031,46733271146521),(1033,382835107532316694),(1034,7564070381717485133959),(1035,47830903496724),(1036,16980426854),(1037,4161183766),(1038,131398552559657),(1041,84122774044756),(1042,126456656355462),(1043,468430990793498671),(1044,262470492037476332793191841836),(1045,65287639638491247896166440),(1046,495453140528439366),(1049,126457260343401),(1050,869279400746729614),(1060,16616688747296235092697038377055305734),(1062,3557064724),(1063,42041906573270440252408935167459459104),(1070,1153027619828400281),(1071,131956697014356),(1073,84122639433780),(1075,9445872508949925167261),(1077,1080989265095893016),(1079,14905446628856040955950),(1080,508960089911697440),(1086,84122774044758),(1088,7969898747490334834833),(1095,4026966052),(1096,1085473625686278301),(1101,4161183782),(1108,16845750444),(1109,562985691106377760),(1111,62128916791313),(1116,468430992873914404),(1117,46732801245209),(1118,1026930671908069381),(1119,7121298999747529801761),(1120,4612100396326712680473),(1121,495453140528119846),(1125,1564844),(1126,68725651431484),(1127,563000536661000252),(1129,4169419059958408093734),(1133,47834460635161),(1136,454892702778163205),(1137,22542136057863),(1139,3557081110),(1140,5570347030),(1143,563000534983155732),(1145,6789122479188067024919),(1148,9445818464106941358256),(1151,61964864639088882328150152),(1157,46732801286149),(1160,84122774044768),(1161,9076870067985173766183),(1168,126457259827241),(1169,9445872513900143747260),(1173,9445859000898815402159),(1175,131956697014313),(1176,596756015123655163851454947428),(1177,83018967064646),(1178,47833453633555),(1179,707149264137011296),(1180,1080943081043664937),(1185,47830433693704),(1188,4612172464368527310884),(1192,382843355748802580),(1193,1787965337627713540),(1194,123314603042287727034376258),(1200,508942496047636512),(1204,626473226744648405331644784657),(1206,4160954387),(1207,53332421550148),(1210,1139544859096875101),(1213,563003285440167968),(1215,37782916774043436552929324),(1217,37783101295547713162223652),(1223,3099395315889445421062),(1228,68725651152941),(1233,3837386693622905561120),(1234,382828510462550021),(1237,5838782483),(1240,468429892825489444),(1241,307042983687532610109160570929),(1246,468430992873545735),(1248,563017029335531597),(1256,68725986992160),(1258,14905446628855839596585),(1260,1671254),(1261,56631627472937),(1262,14315123789751604518916),(1263,5838782489),(1264,1044962120431952038),(1266,4612194982366664065072),(1274,8892267488468502978700),(1276,563017029805154349),(1279,10256777048638680662034),(1280,56629211316271),(1282,17614360195764927892965315670062546948),(1285,3837386691975785865248),(1288,9076883578784056942790),(1296,1139545961628442814),(1297,4169450606599229276177),(1298,508960090381090833),(1299,972878684850626695),(1300,8855513613009849483408),(1306,62870636653085369849487496),(1308,563000535318634528),(1310,4612194980714980483113),(1311,436884899660742676),(1312,139104396026076),(1315,53881573187643),(1316,67),(1318,15089819494550180372486),(1319,7969862727489610236052),(1322,139104731668655),(1325,1080994217999245484),(1329,62128916733969),(1331,13429788193594314104876),(1336,1139544861982818492),(1339,562985691106394148),(1341,72845344589573134576918664),(1342,2028404386586195586886435954900998),(1348,1671264),(1353,707149264137011284),(1354,77380587593335931865243849),(1357,47834460635158),(1362,68723436593172),(1363,563003285440069692),(1366,6789122479188201341073),(1369,563000534513369133),(1370,47834259144711),(1376,454892702778335252),(1378,4612194982366664163364),(1380,9445872507302738362558),(1384,14831853648),(1385,47832916992025),(1390,436884902143983641),(1393,563003285440184340),(1396,4612194982366663966756),(1398,9076870068535266394247),(1403,56629010014249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080645 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee2234c76100f9 0x11de197850d146a 0x224ec0ff0c51 0x1a7c35784a789e2) (w 0xa4415283d4896b 0xa460c082f7031a 0x12e62c885a105bd 0x1efc3e382fb0ca9)) (q (w 0xb942e044cf8f7a 0x5a40bb82f709da 0xe6c18a869e85cb 0x1e8c33b818d067e) (w 0x1efc00084df0466 0xc541728090862b 0x10043d381690b9a 0x16b41e680b10302))) (q (q (w 0xb961de82f705be 0x62c213818d00c1 0x1861b5800109e2 0x1f1c18ac1630b99) (w 0x1861de82f700c2 0x18603083150fd5 0x133c00082910ced 0xef417280610aba)) (q (w 0x16b41e680b10302 0xe3216fc2f705be 0xb9614f821f1256 0x17cc172819900c1) (w 0xbdc25c87a70aba 0x18616f82bf0302 0x2882172c4f30a39 0x133a19fc3410c1e)))) (q (q (q (w 0x66c497839b8002 0x4a441a80ff0d72 0xcfc05882c1077a 0x96c21387a70b2e) (w 0x1841488235055e 0xafc17b81810892 0x3fe1b2876b05be 0xa4099813f022d)) (q (w 0x122014c19f047a 0x66c35c849d08e2 0x1dac11a80ff0052 0xbdc1b281630522) (w 0x18416f82c10302 0x112411a8a288053 0xbdc14883650ed6 0x18416f82bf0302))) (q (q (w 0x58c38240298052 0x23e4225857c8093 0x1a443a9841d0aae 0x124000830f09be) (w 0x1260148331077a 0x74c36282330001 0x186198833d077a 0x109c07fc4f30001)) (q (w 0xef41b5818b00c2 0x107417b885c80c3 0xa4198804900c2 0x126014876d0e12) (w 0xe1452787af0249 0x18610280290092 0x44435c81910401 0x137c1cd411181fa))))) (q (q (q (q (w 0x52423881110032 0x2c43b682f700c2 0xa402483830cb6 0x17cc1de875b040a) (w 0x13cc0c540198092 0x109c024836b0be6 0x1c241de80010032 0xef200cc0290eda)) (q (w 0x6443184e90002 0x13ac0004029884e 0xa418a818a8093 0xb641ea402986d6) (w 0x640418507010e 0x62c1cb82a505ee 0x2014c02906d6 0xa41de806189ce))) (q (q (w 0x62014c01910c6 0x64c043411190c6 0xd404a883300da 0xef4350800109be) (w 0x131c00c80dd01ca 0x1c3a014c1110052 0x1cf400c80e30062 0xef407f842700da)) (q (w 0xd40e987e48063 0x3fc27684270062 0x37407286b90122 0xef426f80290032) (w 0x1b42134029862a 0xef401480008063 0x109a00cc01910c6 0x24c39f402983fa)))) (q (q (q (w 0x16c41b285ed0b22 0x2a22036c5f30aa6 0x17cc2a9843d11f2 0x1b4330851c810f) (w 0x1b604384fd0f96 0x192043c1b31135 0x42408780ed01e2 0x2bc20a80108127)) (q (w 0x22c1bf83870276 0x37601185648117 0x1c32076c81b0082 0x54436841119016) (w 0x54c37741258d7e 0x16f42074129829a 0x4fe28384268277 0x49208ac0190229))) (q (q (w 0x1f438441258252 0x5260ae88148253 0x2ea0a6c13100f9 0x16b4231400f801e) (w 0x1ce03984a88177 0x1fa20c0c5ab0ff1 0x274403e419386c6 0x67e28781e48337)) (q (w 0x24c20d9c5ad0e2d 0x11fc03e400f801e 0x7961cc84ac83a7 0x1a6a0fec5ab0681) (w 0x143c09e42018646 0x8162718792827b 0x2b1211ec15d0851 0x5f4002429189da)))))) (q (q (q (q (q (w 0xabe5248622800b 0x109a16cc49f09a1 0xa642134297852e 0xa6e14d84268533) (w 0x109a0c6c18d084d 0xa8c213428b8516 0xa9615284268547 0x109a16fc503084d)) (q (w 0x141421342f789f2 0xcc627e8426862b 0x109a19ec4ff084d 0xa9c21342f585ea) (w 0x7760ee8426854f 0x109a147c28f084d 0x784213428d851a 0x206040842683c3))) (q (q (w 0x109a041c083084d 0x1c4213407780ee 0x6460c8842680e3 0x109a0dac1b5084d) (w 0x6e421341b7836e 0x63e0c784268373 0x109a0cac195084d 0x7ac213407b80f6)) (q (w 0x77e0ef842683d7 0x109a0f7c1ef084d 0x7e421342f985f2 0x7de0fb842683f3) (w 0x109a0ffc1ff084d 0x7140de41fb83f6 0xc060e28300837b 0xbfa156c1c50559)))) (q (q (q (w 0x71417e42ff838a 0x1adc1fc8618838b 0xcfe28f80a485fb 0xd062d6841f0981) (w 0x126c18c88bf0d69 0xbc1e085d9104a 0x1c8c0bb82fd0906 0xf941e481ff085e)) (q (w 0x1a7c35083410106 0xe9c1d084df09c6 0xbe35784c70746 0x28421bfc62b14ed) (w 0x435d43838b62 0xe1e34f84e3070b 0x1ad418582a5005d 0x1aec00084eb0fee))) (q (q (w 0x1abc17e83870a02 0x12435d402f8d72 0x1abc0178387083e 0xe9c1d183830d7a) (w 0xd0434f402f8d72 0xe1426f84e309d6 0xe8c1c186bd0742 0x2d2024c6b9074e)) (q (w 0x164429c856f0ad6 0x12fc25983e50d6a 0x1a7c04187f70982 0xbf426f84e309d6) (w 0xe8c1c186bd0742 0x12401786b9074e 0x1c92017c6af070a 0x97c0de40498616))))) (q (q (q (q (w 0xbe01786a0816b 0x1c8a12fc2df0681 0xe8c26a402f805e 0xcc41d386b90aa6) (w 0x1c8a17ec5b10d72 0x1aec01786e7029a 0x1e6c35e414d8d5e 0xe8435c825f09d6)) (q (w 0x1aec000814d074e 0x138c17e86bc84bf 0x412f869f096a 0xd06357825f8d76) (w 0x2924042825903b1 0x1bfc2e3860484b3 0xe1617a838c8707 0xe1e14d828f043d))) (q (q (w 0x3ec31b80030311 0xc6c19086070c06 0x6c416782d110de 0xad4176820f05de) (w 0xe3624187fc81f7 0xda1cbc3230475 0x2aa01bc195076a 0x2062023c0af008e)) (q (w 0x8c0c442d785ae 0xe6e2458a708733 0x13c43f088050fb1 0x207409f43a189e6) (w 0x1c321d1c57f0af6 0x64416d43a7926e 0x12dc01440e581ca 0x129c3ec43b58792)))) (q (q (q (w 0xacc17185ad0f7a 0xb6c17c81a505da 0x69439b87d88567 0x5dc0c6819904d2) (w 0x9141ad82b30772 0xb9c38641998e1a 0x66612284070332 0xa0c50080871091)) (q (w 0xad40a1804106ea 0x137c28e408786b6 0x66419180868287 0x1f8c3ee87910ef2) (w 0x146c386408784e2 0x1f84349830b054a 0x1ef4000806109d6 0x66604382450fb6))) (q (q (w 0x49c47380eb1069 0xa5c04e821f0e1a 0xa41e481b90546 0xc2c1268019048a) (w 0x2fc1618316813b 0xf3c3918937017f 0x136408e83c707a6 0x16c4195838b03ba)) (q (w 0x87c041830b00da 0x2740c781950e1a 0x128c3d6808302c6 0x91400080ff0d92) (w 0x1b43f0814306ae 0x2763de80870332 0x1b40a1c2e50fc1 0x13ac28e42b3810e))))))) (q (q (q (q (q (q (w 0xace15982c38fb6 0x5dc014833d08e1 0x20ac08b80c5109a 0xc5e04187ac85c7) (w 0x68c0b180eb05c6 0xc2c0cc889b1036 0xdac00c809d0566 0x944264087810e)) (q (w 0x58c171409d804e 0xc2c00c836b01d6 0x15d43324199862e 0x1ef2159c5210e4e) (w 0x128c26c83bb1536 0x1472171c5b105ee 0x1b40cc82e30d92 0x58c1d381168333))) (q (q (w 0x68c0dc88e701d6 0x6418583170332 0x8ec18f80048333 0xb940cc42e3909a) (w 0xb0c0ccc06d0fc2 0xa94392870c8587 0x1f6c27387e10d26 0x1474161830b0332)) (q (w 0x137c18b81fe8333 0x5dc18b81fa8587 0x137c16182f90bb2 0x6643bc82710fc6) (w 0x7bc17083408587 0x14720f7c03100ee 0x4fc3d642c38586 0x644488834e874f)))) (q (q (q (w 0xf240bb85d9080e 0x6643bc82710fc6 0x14dc5444317862e 0x1c3404f83fd097e) (w 0x11e4318814b02ae 0x42c2fe82210b12 0x8c07c87d914fa 0xe5c4738247018a)) (q (w 0x77c19182b50bb2 0x26ac1d3831705f2 0x1f743c882c30346 0x1f8c0cc87790202) (w 0x3ac026410b84e2 0x10ac09388cb11ce 0x7840ee81a30e1a 0x16fc488811a809b))) (q (q (w 0x232c014815b00ee 0xe5c0bb80c5074e 0x1c341dc81270bb2 0x9c43f181990ef2) (w 0xe1c153828f009a 0x1a52026c10b0536 0xccc06b8605089a 0x1e440c185bb0c3e)) (q (w 0x176401181010fba 0x6643bc82710fc6 0x1eb423a8a88824f 0xdd409387d903d6) (w 0x99c19182b5059e 0x9c43f181990ef2 0x136085804d05f2 0x17640bc82c90411))))) (q (q (q (q (w 0x1b5c002410b8b8a 0x233c243810b06fe 0x13c427587d90562 0x422680cb09be) (w 0x21c3ee83230f7a 0x6643bc804d0aba 0x1ba002c2710fc6 0x1f6c3d685ad0946)) (q (w 0x13427884eb0fb2 0x16002806f8a3a 0x9cc4ea85bb037d 0x5fc206819e8217) (w 0x1f4c10088ef154a 0x14037832305a6 0x1de4043855d009a 0x1613887e30332))) (q (q (w 0x17643f1404d8286 0x1be0cc877904e2 0x18dc2d280410351 0xad41cb80230312) (w 0xc8c3ee87910446 0x6643bc82710fc6 0x1eb2020c04d00de 0x27c1fe84bf062a)) (q (w 0x1de43f188ab0296 0x1b440478a88824f 0x1fb41108313024e 0x13ec23c870d0482) (w 0xad41cb80c50046 0x5dc19180870fba 0x1ac43ec804d00de 0x22ac0a580050fc2)))) (q (q (q (w 0x1de413887e30082 0xd2438640418332 0x13620f82f905b6 0x98c0fb81ef03f1) (w 0x232c10f85ed04ba 0x8743a185a7009a 0x107c17c83df0b3a 0x101c13880050bee)) (q (w 0x1f6402085ad0332 0x10600287e105ca 0x1f8402084ed0a39 0x9c43f14005800a) (w 0x1360c6829e8083 0x12c10f818d0791 0x6ac461404b836a 0xb7c20f84be80df))) (q (q (w 0x20b41c08204810f 0xbd405d41278cc6 0x12e02581f88177 0x5c00a80110681) (w 0xc403b814c8023 0x8e411f83c8802b 0xc600087aa802f 0x1eea002c0050f95)) (q (w 0x43d441438062 0x7a20a1c0350286 0x120c109414d844a 0xd4018415784a2) (w 0x6660c6842a806b 0x33e06783b103c5 0x6a62f782df0455 0x8ec1bd82230fe1)))))) (q (q (q (q (q (w 0x2c20dfc001111e 0xea431a41dd93a2 0xb7c20f81b305b6 0x147c1d480868367) (w 0x77e2e48010810f 0x2542f785bd0e0e 0x3617c800c83c3 0x31436f808708cd)) (q (w 0x120c3fb82f90366 0x137c04a81e10f72 0x2742043c1430062 0x1eaa0a1c7b90a7a) (w 0x21e0438143005a 0x12c1e480770681 0x38c2158337051e 0xbe42d682e105be))) (q (q (w 0x21c3d4404b883e 0x1b7c22e846680ef 0x21e24180d1080a 0x90a03bc0770ee5) (w 0x16ec3f681438382 0xc8c2c4837706b2 0x1dc3d641b38bb2 0x7061df84cc80ef)) (q (w 0x11602285270555 0x66617c81990771 0xd1c0b482970e25 0x7862f8830b0092) (w 0xe2c14b828b0771 0x21720afc36502be 0xeac01c41e38616 0x1c1a0f4c30b0073)))) (q (q (q (w 0x7ae2f982a50092 0x1ba406887570f59 0xd42ae805103d6 0x1c220f5c07706d6) (w 0x7ac3d441ef9526 0x52c02b841283d7 0x1ba420f843b0792 0x14400084df012a)) (q (w 0xdac01a855d054a 0x1dc0f582f50032 0x2acc21040358f52 0xa142964077856a) (w 0x282c0748328812b 0xad42b6849f0e82 0x6742e340e99492 0x3ec4ff849f08a2))) (q (q (w 0x8dc5318092833b 0x4220f5c0d11492 0x62209cca490272 0x8b425883b1045e) (w 0x116c1698951090e 0x34419188c10402 0x6ce06381b283ef 0x9ec24f87410c09)) (q (w 0x8ec06582b5037e 0x16ec0a187f0837f 0x2c1ac80cb1492 0x50e21289d88017) (w 0xe4c005827d0f9a 0x55c05881bf02a6 0x1c2c52482b50476 0x40422d80010fa2))))) (q (q (q (q (w 0x6fc40786ec837f 0x100c23341bf8002 0x61404e85f512de 0x18e4524884d01d2) (w 0x21c415a8a010c96 0x134c4b782aa8403 0x26f40d880430762 0x32c06984110486)) (q (w 0xdb407d41b19492 0x21340748201030a 0xc8c00088710362 0x18e443786790a56) (w 0xc8415a8a010c96 0x83c0ce40e98636 0x14ac30380e906de 0x40415a8a0110de))) (q (q (w 0x3a60df80010fa2 0x3a4376815103d5 0x43e587d50f9e 0x1fdc03e40e9806a) (w 0x1fd207dc7e10faa 0x139c3ed88190fee 0x3a426f823301f6 0x17bc0ef87cc81d3)) (q (w 0x2c058827d0b7a 0x116c15a823b02ae 0x404000870b0fa2 0x1a04359825281f7) (w 0x268c505886f0a56 0xa9c130419d893e 0x52c0a98393088e 0x1b1c43387cd033a)))) (q (q (q (w 0xc6419180b10bde 0x4fc2ae808301f6 0x1f443e7803501d2 0x3ee00087cb0e16) (w 0x1f340ce89a30171 0x43c058803b0352 0x544068804f1026 0x1f3c3e880fb0dda)) (q (w 0x157452480010f96 0x1f44005404f81d2 0x66c11d888f0446 0x92a005c45b06f6) (w 0xe343c088010812 0x1f422681d308d2 0xa9c53d80108173 0x54c05c870b0d9e))) (q (q (w 0x116c2ae800b0296 0x2c436387cc8017 0x3ee18c832300fa 0x203c37680830015) (w 0x3ec22d855d0172 0x1f8c0fb86ee8017 0x2a05cc271000a 0x1fdc3f2400b89c6)) (q (w 0x2c40c87f504a2 0x3a409f804f0172 0x924051400b806a 0x6bc12780671136) (w 0x18cc325860d02aa 0x2acc34a84110bf2 0x1cb420585850b6e 0x92c06582190d82)))))))) (q (q (q (q (q (q (q (w 0x11a43ab8801004a 0x1dfc524810103a6 0x1b92027c483089a 0x138c058804f010e) (w 0x1de426f853109ce 0x1df434b875f0eee 0x1094008400b8016 0x1b34384804f8f7e)) (q (w 0x16f401a87c712d2 0x3a63e487bf0b52 0x1c24223832f056d 0x6a40a581530d9a) (w 0x1efc07485ef1246 0x1f242de80350106 0x66e011847a81d3 0x48a0cec23b111e))) (q (q (w 0x1814261812b05d2 0x48e31782b511c2 0x1cac1f78025075d 0x19e409182cb0e76) (w 0x67418d886f0c96 0x127c25287890f86 0x9f405e8a010206 0x1bf2095c101056a)) (q (w 0x48c165872b14ce 0x21bc295864b0d56 0x1e243e1819d0636 0x9f405e8a01094a) (w 0x1f04074812b056a 0x66a074c1010f7a 0x3a42ec8397017a 0x1dd43dd87c10202)))) (q (q (q (w 0x9e403240e98016 0x4340f380c70642 0x3d405e8817046e 0x5443dd87c10f12) (w 0x2f411b819680cb 0x1943e480f5072e 0x1ef407486eb02a2 0x1eec3e087890f86)) (q (w 0x1c22032c00b0eea 0x19bc2cd8a55056e 0x1b1c18c888f02ee 0x8c15a86ca81d3) (w 0x6ca091c3970bb2 0xe5c011812302a2 0x1ef407487c90bb2 0x1dd43dd87890f86))) (q (q (w 0x139c27187bf0f8e 0x2c3e0806509be 0x26cc22c84368017 0x9ec523864e80cb) (w 0x1494049839d0dfe 0x292445c86fd075a 0x4ae16c8055093e 0x2924087801f0125)) (q (w 0x9ec16a85508127 0x4ac04986ff0c76 0x2892049ca0b05b2 0x147c1cd412b82a6) (w 0xd342d581770dfa 0x113c0328496832f 0x15841ac8a4715ba 0x54450589a31492))))) (q (q (q (q (w 0x20423b4065893e 0x254a092c125088e 0x43c084828700b6 0x192c30186ff0ca6) (w 0xdec1ac82270c9e 0xf8202dca4906ee 0x1c2c087c2f9032e 0x400687cd0aba)) (q (w 0x67606286de832f 0x2c40d7c48d0a42 0xbe400687cd032e 0x24a0cbc0010f96) (w 0x1b3c0a187cd093e 0x21c42de85ab12d2 0x1e343e8870b02a2 0x1bb40a881dd0002))) (q (q (w 0x1a5c0058035032e 0x24e00087cb0f9e 0xbe40cc876714a9 0x11da0a1c0010e16) (w 0x1b3c3858197888e 0x49a0d8c14b02a6 0x126c51c83a907b2 0x2c424185d50c9a)) (q (w 0x127c0d88a0b0286 0x20c17c800d0f9a 0x1f2c3e887cf0016 0x24c3ea813f0d2e) (w 0x16a006c0350002 0x19424f82d91346 0x1f4405881a90f9a 0x27440a880010faa)))) (q (q (q (w 0x24c00686ed02a2 0x2c34b87cf0f96 0x1d442b4400d8002 0x2b8a02dc1450912) (w 0xed2032c483119a 0xbe42158029036a 0x139c3ea40938106 0x1f3a093c02d1032)) (q (w 0x13843ea414389c2 0x24c28c814309ce 0x50e119841f09be 0x2b646783a90159) (w 0x2c01a81430a69 0x138c3e64143801a 0xb440c868b0353 0x27440a581248367))) (q (q (w 0xb1a025c04b0dde 0x4962348757004a 0x4dc09281a90f9d 0x13843e541379492) (w 0x2c409b804b0542 0x3400580350366 0x108c0d4404b8286 0x2b20d4c02d1032)) (q (w 0xe1c15f82dd0632 0x1417c83c905f6 0x16b420f80b10106 0x6ce4e886ee815b) (w 0x4440d982a10e19 0x4dc05884df015a 0xd40a1804b0352 0x492006c00d0016)))))) (q (q (q (q (q (w 0x1ddc3bc804b8ede 0x24a006c00b001a 0x792056c315083e 0x208c23e84850036) (w 0x1f2408b86550e3e 0x1f1c3e1810f02b6 0x127c07182f90f7a 0x20c05687bf0206)) (q (w 0x139c3dd800b006a 0x2b600687c10f8e 0xeec26583e903f5 0x15c4d589350346) (w 0x205c313810d01b2 0xc5427380f5017a 0x36205ec789083e 0x3d440b86270666))) (q (q (w 0x2f4081c7bf05b2 0x2b423986eb02a2 0x1dd400580350f7a 0x1f043e387bb0f12) (w 0x2b60068709001a 0x56c0c88823022d 0xbe404180e30126 0xd4056813f0e12)) (q (w 0x7ea049c00d0016 0x3641c389ab0346 0x15c01f801d066e 0x4240868709018a) (w 0x4fc3c4841f0b5a 0x40c3ba815101ea 0x1ef43c4877502a2 0x2b404986eb0f76)))) (q (q (q (w 0xd4005800d0f82 0x24403080388017 0x97a006c00b0616 0x45c24e803701fa) (w 0x1f3c3ab8163018a 0xc5400687db1032 0x2c18580350106 0x8cc0008038801b)) (q (w 0x36005830b001a 0x63c447829f0bf5 0x1cc200ec3c902ee 0xe441af83630a86) (w 0xd1c2f882a302d6 0x8442c38456806f 0x68c058889b15c6 0x2043ca81fb0be2))) (q (q (w 0x53c38586cf0546 0x7ac18c822902ee 0x1f3c068880f1176 0xdac00086ed0fa2) (w 0x3401a800b0122 0x146409887ce8127 0x24c273812708be 0x24e006800b0122)) (q (w 0x1863ed80610f95 0x28142f8831f0161 0x844151896d0f2a 0x53c38584570d9e) (w 0x136c15482d50632 0x1f3c3e6880f03d6 0xc5400086ed0fa2 0xad4030809309be))))) (q (q (q (q (w 0xd4005809106d6 0x702006c00d1492 0x1a342c087150a96 0x148c2e985d10a4e) (w 0xfda049c483154e 0x2041e440ad8546 0xbd40af40bd8546 0xa7c05641038eda)) (q (w 0x6bc38740ad831a 0xbd404881030e32 0x2c2084c00b001a 0x25ec24d876d12ea) (w 0x1b3c0a784390e16 0x43e00c80010dda 0x16b408781030a69 0xbd420f8315017a))) (q (q (w 0x2c0488061001a 0x4c3b1410f806a 0x16ac0fe870b025a 0x16f41e8874d0cb6) (w 0x18417a81090be2 0x43c11980010122 0x36005800d0032 0xa8c040816b0039)) (q (w 0x14543664013862a 0x78423c86eb006e 0x2c04885a90f3a 0x11f42494037801a) (w 0x14a429383030556 0x10e4511821f0ace 0x1b3413382970516 0xc2c0b48013003a)))) (q (q (q (w 0x1f2418a87890106 0x2443e084e7006e 0x7600680350016 0x1f2400e81d10dd5) (w 0x1e243e1836b006e 0x1c24005800d0f82 0x7600687bd0f76 0x213455283270b69)) (q (w 0xacc17740378476 0x2742ba864b0986 0x1f2438f85210e4e 0x1f0c1b581e10f76) (w 0x127c22b82b50f12 0x244273801d0f7e 0x1c2400687c10016 0x25b45024109801a))) (q (q (w 0xad429082b30aea 0xe3c2c783ca821f 0xd1c3ca82970516 0x4a42de85f106ca) (w 0x61408787c90f76 0x115c3a080970306 0x1e243e1836b056a 0x1bac00e87bf093e)) (q (w 0x2c04884e70212 0x1c2200ec00d0f82 0x3400e80978206 0x241e0400d8016) (w 0x1f442e86ef06ca 0x2242004c36b00a2 0x1bbc36e83c10632 0x14403e80090616))))))) (q (q (q (q (q (q (w 0x17cc152855d06d6 0x70a004c00b001a 0x64c1e481f900e2 0x14200ec2a5027e) (w 0x2c1b5800909c2 0x1f22004c00d0aba 0xdac448834703a2 0x1bac38487890f86)) (q (w 0xa943de87bb03c6 0x1f04005800d0be6 0x13400e40098012 0xbd42f982a5070a) (w 0x155c47c8010803b 0xa9400e85f3061e 0x2c0068009027e 0x36c17e4009806a))) (q (q (w 0x3603e87aa8017 0x7600482f70fee 0xc201ac0050ddd 0xd400e80318f46) (w 0x34405b87aa803b 0x242638773003a 0x2c41628010803b 0x2419e84a30fee)) (q (w 0xcd2026c01d0172 0xadc36781670016 0xf1c2a48559012a 0x16c426c84d70916) (w 0x1e2005c7d5067a 0x2bc070828d0532 0x71c221808f0292 0x164c4b486cf0916)))) (q (q (q (w 0x56c2de87d50106 0x3840448078812b 0x6e40db82b70e62 0x56c04a800b0916) (w 0x1f440ab870b0162 0x1e62005c0090002 0xe3434a80cb01a6 0x1f4226875708d2)) (q (w 0x51c3ea40898f9a 0x22604484ed04a2 0x2e000800b0dd9 0x9f402a81390c95) (w 0xad406881510bce 0x1f443ea800b0f9a 0x2e402680890002 0x1cd4051400b803a))) (q (q (w 0x102c033824f02aa 0x1363278871086a 0x1c54319860d063e 0x10442fc8a7d0c0a) (w 0x2acc04e87570196 0x1dbc15a869508c2 0x21c241844d0efe 0x1ddc27685550f0a)) (q (w 0x1e0c3bc86970ebe 0x2400e833d0016 0xc8c1e087ac8017 0x76005855d001a) (w 0x2c42f78a950021 0x19e00483310aa6 0x19c19183c10171 0x76005855d003a))))) (q (q (q (q (w 0x1dc3528683034d 0x1e1422684830d2a 0x1dbc3bc875f0eee 0x157400484c7003a) (w 0x27401e400b8016 0x34436f84670a42 0x1c2a00ec2b50906 0xa8c367403d83c2)) (q (w 0x1bb4354879514c6 0x1f542f88343007a 0x2403e80b10f96 0x1bec17e403d8016) (w 0xf1c454821f0656 0x136414b828b032a 0x128c2d881ff0052 0x47c07e801480cf))) (q (q (w 0x1d5c0b180c50236 0x14185847103d2 0x18944998116802b 0x2740b180c50196) (w 0x2ad423487570f42 0x20c0488039089a 0xc2c0028483002a 0x743764005856a)) (q (w 0x13200aca490faa 0x181438a854f0c1a 0x13b410686330bf2 0x2934208809d0196) (w 0x2ad423487570df2 0x54000844d0262 0x170c2418ab30b66 0x1f2a00aca49056a)))) (q (q (q (w 0x5437787a5016e 0x24263803d000a 0x1b7a002c00b06d6 0x120c249401581a2) (w 0x26c30b842f0162 0x14152833100da 0x2bb2002c00b0012 0x63417e821f0ab2)) (q (w 0xf840728401057e 0xd3407181810eaa 0x201a005c2f90b62 0x12f4260851f0752) (w 0x128c20f85ad003b 0x1c403d82fc8073 0x23414c80ae807b 0xbdc01c404d82ba))) (q (q (w 0x180c13784888073 0xb540c386370c92 0x12ac01381450ba6 0x1ca44c1860b0a42) (w 0x16cc32686f110d6 0x33a013c5c30906 0x85441486750b2a 0x28e421884e50ca2)) (q (w 0x54425780550d82 0x16cc3268a49004e 0x7fa013c5c30906 0x1c6198828f036e) (w 0x2e19e800b0e15 0xcf425182c513b1 0x122c52d8a7080ef 0x10bc040804d07d6)))))) (q (q (q (q (q (w 0x13b44b484990d9e 0x1aa41a680770f9a 0x2c23986ed02a2 0x16f42d5800d067a) (w 0x1f405887d50eee 0x1f32005c0050012 0x67432a400d824a 0x1f5203bc4830a42)) (q (w 0xbe403b407b824a 0xe4006807b004e 0xe42aa400d8906 0x120c524800d0d2e) (w 0x2e00280090016 0x137c36484a30dc5 0x2c3e580350002 0x2c2005c0090b62))) (q (q (w 0x240058005072a 0x11a445e82c6801b 0x120c01c87ab1492 0x120c0d88496804f) (w 0x1ee52481248073 0xa8437680830071 0x2c002802700f6 0x1dda005c00d0012)) (q (w 0x2e002800b0096 0x363e584e10069 0x1a7416d400b8016 0x12f426080330836) (w 0x128c17b841f0b5a 0x40c387402785ea 0xbd405680bc8067 0x9c01840398eda)))) (q (q (q (w 0xc600480050016 0x1c2c01c85150d9d 0x1f408a874d08f2 0xb0401e40398162) (w 0x106c2a280bb002e 0x107c2d684bd0982 0x5e19e82f50946 0xe42e180770066)) (q (w 0xbd4018833d0122 0xc600480050016 0x43648017004d 0x2401887cb04e2) (w 0x25ea00bc00b000a 0x26c0a580b1085e 0xcc4036843b0696 0x2c17a8017054a))) (q (q (w 0x1600280090b62 0x169430d400b8f52 0x5e01180d701da 0x1e2011c153115d) (w 0x13405781ef051a 0x1cc4221808f00d6 0x2c041815b0e42 0x143dd84c705ae)) (q (w 0x8c36640278012 0x1f1c38480270063 0x9e00287750f7a 0x5d455285210731) (w 0x9bc31e86510dae 0x5440b785710b12 0x9c05881230646 0x1e243e187750f76))))) (q (q (q (q (w 0x9e00287c70f7a 0x9c00281e10e11 0x62439a89e48067 0x8ec552863b0452) (w 0xccc23d8605109a 0xf5c15980368073 0x130c08c881b01ae 0xe201bc61d0c86)) (q (w 0xdac01b849903ea 0x1efa01bc439056a 0x2a4c47081b900ce 0x6c4118117018a) (w 0x1f0c2638365006e 0xad418581010f12 0x2419e870902d2 0x6e00287a90106))) (q (q (w 0x26ac47380f9131d 0x21344a489b115d2 0x1efc0bb81a30a42 0xa8c00980bd03fe) (w 0x1c24185801b0d9a 0x1ea40418009067a 0x2a4c4794013800a 0x6e0d181b911ce)) (q (w 0xcac17e8a93017d 0x4741e983cf043e 0xa5c1458195078e 0x6c0ff802909b2) (w 0x20c009885f0946 0x1c240b487a9067a 0xc2c01987c90f76 0x1f1c3de80090b62)))) (q (q (q (w 0x1912009c027000a 0x31c473824d03ea 0x2dc07a8ad3019a 0x1bac15a87bb0037) (w 0x1e2400484c70026 0x68c3d94013800a 0xd5c465889b0536 0x154c2d885ef0cae)) (q (w 0x48c3e440278662 0x1eec0098009004e 0x1243844027800a 0x9c3ba82a50be6) (w 0x4e00280130202 0xad4009801b0dd5 0x143c484c70f76 0x25c3ba40138012))) (q (q (w 0x26414682648037 0x9e2ac81b706d2 0x1bac21781510931 0x9c1dc8199009a) (w 0x1c2400980090102 0x1f1c3d48031000a 0x1400d80050f7a 0x1c40cc401b8026)) (q (w 0x362013c2f90106 0x434313803f08aa 0x1bac0a880f5102e 0x1ef40058709004e) (w 0x4c00d87bb0f12 0x1ef2005c0050012 0x26c0a5842f0932 0x1dd417a82a50876))))))))) (q (q (q (q (q (q (q (w 0x4c00d83310016 0x192a002c0050012 0x26944a987d300aa 0x3442f381511026) (w 0x184403140099492 0xec2d485bb12d2 0x17743cf817902fa 0x7c457b83e306a2)) (q (w 0xa0427980091032 0x1f5400285bd07ea 0x112005c271005a 0x148c1c68a010c9a) (w 0x1f3c24183230bc6 0xad427980ff0162 0x2c00283f51492 0x4c14987fe8027))) (q (q (w 0xdf43d240138016 0xa041cb80eb0bba 0x1f6c3f087e307c6 0xdac0e2800b0026) (w 0x114c233400b800a 0xe7c3bb401385a2 0x14005802d0037 0xa62938714804f)) (q (w 0x1fea018c0cb0b8d 0x29244268ae302fa 0x209c10840338356 0x34c15780930086) (w 0x178c05380ff0066 0xc41f18af7056a 0x119a019c4f30906 0x5430480f10052)))) (q (q (q (w 0xf8c018803301a2 0x1f3c3e88483014e 0x1407f82b50162 0x2c0c580270016) (w 0x2c03087e08017 0x4407083348017 0x32c1aa40278916 0xe9415488d304fa)) (q (w 0xa615a8a490e66 0x5ca019c14d0421 0x196201bc31f0b6e 0x239c33282af04da) (w 0xb1201cc3db1136 0x38201ec4a309ee 0x23c2388135144e 0xe4c2458011007a))) (q (q (w 0x128c2d480c112d2 0x56c0e280290f9a 0x16f400d839f0d52 0x1f2c3e8800b0b62) (w 0xa600284f301fe 0x1fdc01ec4f70f55 0xe201fca3d0f9a 0xdc15a890b0bc6)) (q (w 0x2c42418031007e 0x1e3400581010052 0x13cc07f87cb0fa2 0x2400d4029800a) (w 0xa437687cb0fa2 0x4a004c00501fe 0x147c3e6858b007a 0x120c00a80ef15c6))))) (q (q (q (q (w 0x1bb406880090162 0x3fc00587cb0052 0x1fdc0c54009800a 0x1f43f084df125e) (w 0x1400487d50002 0x2e35385328013 0xc42009c0750115 0x41408382f1057a)) (q (w 0x6ac2ee805f00b2 0x6e09e805a802b 0xd442ee854d003e 0x13cc37b828100de) (w 0xe6064874e8053 0x1b7c233855f0041 0x2b8c22784f30906 0x7cc36f40218862))) (q (q (w 0xc7400d403d8906 0x13cc4b08055064a 0xc74014401b8502 0x172c1c1402989ba) (w 0xc9418e85bb00b6 0xa0402a896106f2 0xfe27989a511c6 0x10e2d683490225)) (q (w 0x42022c7630f1d 0x38c2d5834d0a7e 0x4f42e9404982b6 0xa4326836f06b6) (w 0x177400f84830036 0x1c2a00dc3510502 0xa607f86ed0092 0x5bc02a83070ee1)))) (q (q (q (w 0x6c058802902a2 0x1e34004828106a2 0x6ac07f87cb0fa2 0x122c3a6401b800a) (w 0x5408288e88053 0x124a00ac1ab0bba 0x9b413b897f0abe 0x2c424189d1002a)) (q (w 0x1c04252870b0052 0x6c3bb83b30dda 0x3fc3e580090f9e 0x14fc3984015800a) (w 0x2407185ab069a 0x12542b1401b82b6 0x135c26c8549079e 0x72024c4f70946))) (q (q (w 0x1240d181d502ee 0x13dc248887d1102 0x13cc07f85ad0946 0x5ec14484c4803b) (w 0x1b642e980a50cd6 0x14844f285950522 0x1b3c3d5801d0f9a 0x2c4241812b0c9a)) (q (w 0x1e3400480e30036 0xa0400a85b10fa2 0x3fc37687cb09e6 0x3fc385401b800a) (w 0xf1c0dd89e0803b 0x8843d583b909ee 0xc641828045035a 0x2b741808055007e)))))) (q (q (q (q (q (w 0x404380815102de 0xdac140801d0036 0x1f2c3e8878d0012 0x6e00a800501fe) (w 0x25ec21880390041 0x7643888e3134a 0x1d8c12f82c10085 0x13642ac83c70772)) (q (w 0x13dc24885b109ae 0x5dc01e40218946 0xe60ec81d5020e 0xea40eb810708cd) (w 0x147c25e84bb02ee 0xe4136827712fe 0x1eac27b80210346 0xa40588483003a))) (q (q (w 0x12942d684a30e16 0x1ddc1d986ed0e02 0x243e580150036 0x3fc3e8878d09e6) (w 0x7b433d4015800a 0x941ff83b108d6 0x11841d48757061a 0x120c3f985ad0946)) (q (w 0x137c27584f1125e 0x1f4226802d0fc2 0x2400a87d50002 0xac0134009800a) (w 0x440a4808f0886 0x15c200ac16100fe 0x54384401b81e6 0x8c3668009002b)))) (q (q (q (w 0x1f243de87c70f52 0x2b44564401d8012 0x159c28f854906ca 0x1b3449c84391446) (w 0x143de87c709e6 0x1ea2010c5f10012 0x743ba8021002a 0x176200ac0090f92)) (q (w 0xad41c483970336 0x174184823a803b 0xf8c2ee803301ee 0xad41c484f315ee) (w 0x75406e82e28043 0x135c0d189ab11ce 0x1f042d884a309ee 0xad41c487c30042))) (q (q (w 0x159c2a487a902e2 0x1eec00287c709e6 0x24e421984390012 0x5400e84f30d9a) (w 0x1f1c3dd87bd0202 0xb8a010c0050012 0x9e15a83890612 0x440de825711fd)) (q (w 0x128c27b84d715da 0x27942b387bf0a92 0xccc01340298b62 0xf6a013c7c302fa) (w 0x75404285090506 0x178c426888f02ea 0x18b40ec402b856a 0x5f401381a51356))))) (q (q (q (q (w 0x13cc3c487c30056 0x1415a83890f8e 0x15ca015c0090f76 0x31418c8011011e) (w 0x9b4013884d111e 0x1ea403f802b04ce 0x5b404f85c30e12 0x5400e87750042)) (q (w 0x143e387bb0202 0x26406140158012 0xc0c14e84490656 0x178c0a887750cca) (w 0x68c0d287c90036 0x1f0416b86cd0e12 0xf9c1f9835711ce 0x1bac17f8ad301ea))) (q (q (w 0x1e243e182b5002a 0x1ef43dd80050f8e 0x1cc01740158012 0xb9c11e85af0832) (w 0x52405780a904b6 0x1fc0ad80e3011e 0x96c11a82ac8037 0x110c05780a90036)) (q (w 0x1b3403f8011011e 0x1c240ad87a90046 0x143e380190eea 0x6e00a80090f7a) (w 0x268c32e800b0ac5 0xc140d6832d04aa 0x8a437e804e8017 0x1b3456e800b0462)))) (q (q (q (w 0x10d43e1870912d2 0x5bc18c884f0f52 0x1f242de80150e8e 0x6c375815109e6) (w 0x1ef43e380050502 0x10d433f400b8012 0x213c49a800b0862 0x238c313831901b2)) (q (w 0xa040a8816f147e 0x543a387890f86 0x3d417487c90b7a 0x1f1c279801b0dd6) (w 0x243dd87bd000a 0xd941f6848e8017 0x1dd42f883d10e9a 0x1f241f986cd0016))) (q (q (w 0x1bac00a87bd0f76 0x2e00280090036 0x95412684ef0fbd 0xc9431e866b010a) (w 0x5440b785710db6 0x76279828115ba 0x7244a1833304b1 0x1bac3e384f3002a)) (q (w 0x2400287bb0036 0x1eec00d86eb13be 0x19fc23640218012 0x8e218843512aa) (w 0x1ea401180290e11 0x76c344805700be 0xba41ee87c10042 0x743ba816501ea))))))) (q (q (q (q (q (q (w 0x1f0c3c480150016 0x1f1c27983f30d9a 0x1ef43dd801b0dd6 0x1992010c009000a) (w 0x8e17982f10576 0x23c0a485af0d71 0xe2c3d480130e62 0x314384876d0722)) (q (w 0x9dc01181cd1286 0x594010826704da 0x3d41f986cd06ca 0x1bac005801d0eea) (w 0x1f0c3de80150036 0x1eec00287c70f12 0x144c0ec40098012 0xec2005c2eb0986))) (q (q (w 0xae42328ac10902 0xc06584510062 0x4e32080b08007 0x169415786710005) (w 0xec28881d502f2 0x242c2ee83e30356 0x178c204819e8007 0xad4128838d154e)) (q (w 0x16944ee40158646 0x2a9c29785d28037 0xdbc24b401d8906 0x1694351801d0043) (w 0x8e2e184830b66 0x198c33e821b0785 0x6ac09089db093e 0x76c00386e0804f)))) (q (q (q (w 0x174c04284b101aa 0x120c2f2837b154e 0x1694010861b0c1a 0x1e2e184830b66) (w 0xf8c00181790991 0xd6c1ac8a49056a 0x13ac0d581d5003e 0x10b400d40038bba)) (q (w 0x6e1ad83590c8e 0x1f34010c68b0e15 0x7c001801b0cfa 0x13ac2ee81ab03aa) (w 0x1f400980b10fa2 0x141ab80090aba 0x129438080068007 0xd641ad80150046))) (q (q (w 0x68c1e240078002 0x1c2c28681d50772 0xcec2e986cf045a 0x40038221064a) (w 0xc00a848306ae 0x242ae835906b6 0x82c3e64007800a 0xbc423581a30f9e)) (q (w 0x19ec31080d50166 0x160c01284090762 0x19455385d30b0a 0x8c19289f902de) (w 0x5400384eb09e2 0xd641ad80030906 0xe00280090aba 0x242ae807d00a1))))) (q (q (q (q (w 0x941b040078006 0x120c0328aa70ba6 0x1940128aa68037 0x1c543968492803f) (w 0xd844d580a50712 0x242ae801b0a12 0x13c42e184830b66 0x1d5c23480250002)) (q (w 0x130c235401b800a 0x81c101835d0cce 0x1d5c23480250036 0xc0038051089a) (w 0xe52480090aba 0xeec3e588db0069 0x1427587db0742 0xe001800c800f))) (q (q (w 0x226c01b803107b5 0x170c24185b31492 0x82c02980b4801b 0x17bc43380108047) (w 0x14400183750632 0xa600080090aba 0x29ec04785af00d1 0x2c4191850d0022)) (q (w 0x1bb4367870b0052 0x2b7410b814b0632 0x1443e5837906ea 0xc004855d000a) (w 0x157402840298002 0x178a015c0010012 0x1fc0cb402d856a 0x1bcc36a871101f6)))) (q (q (q (w 0x13c427580091242 0x3ec004402f800a 0xa4001837509e2 0x27040cf4031800a) (w 0x9142c2858b014a 0x14c0d181bd05da 0x3a019c55d0416 0x1e2c38786d30a1a)) (q (w 0x3e00284f10012 0xc1c24183250065 0x82c36381a30162 0xc640178031001e) (w 0xde41ba82170296 0x13c4001800915ba 0x3e0028029000e 0xc6416683450fe9))) (q (q (w 0x226c0e5888f109a 0x13ac3f789210e5e 0x1441f986d4805f 0x1c441b2876d0eb2) (w 0x17cc01780190de6 0xc004855d0efa 0x14014800709d6 0xedc058402f801e)) (q (w 0x21343bd8593059a 0x82c13584d7111e 0x157444d81a30396 0x13c427584df0006) (w 0x16c400780050052 0xc6004802f0aa6 0x68c13a833f05d9 0x42019c20b0b5a)))))) (q (q (q (q (q (w 0xcc3c5877b0e3a 0x1f423484830752 0x3c017803100a2 0xc004855d000e) (w 0xe002802909e2 0x125a007c0230f99 0x180c351801d06e6 0x2ab200ec4830c9a)) (q (w 0x3ac06286ed025e 0xf8c11d880f0e16 0xc641b58001038a 0x1b3c3638a410042) (w 0x4001800504fe 0x17fc05040218012 0x1c042a3821b0d5a 0x276c0f88121093e))) (q (q (w 0x2c40d580210f9a 0x9cc02087cf0fa2 0xc004855d04d2 0x14400080051492) (w 0x8600080090aba 0x3412480150cc9 0x170c2d9890b006e 0x1f3a006c4831332)) (q (w 0x9a400e871b004e 0x26642e185b30002 0x242ae80030906 0x242ae8051000a) (w 0x401087cb0002 0x8603e87ce802b 0x120c4cc82690039 0x941b08158803b)))) (q (q (q (w 0x1443ab84690036 0x120c00dc999003a 0x73c00387ef0042 0x1400a84eb09e2) (w 0x5600180090aba 0xe94399836d041d 0x2c4011879f072a 0x131c00180090026)) (q (w 0xac0028001002a 0x35405980de8043 0xdc41b98065003e 0x129430e8749092e) (w 0x9a400e864d0c96 0x26642e185b30002 0x1400680510906 0x400180090aba))) (q (q (w 0x600087cb0042 0x1f4263800f0025 0x427880150012 0x16cc00d400d800a) (w 0x157400685c30906 0x40e784f10012 0x400380050006 0xe19d86cc8003)) (q (w 0x7c43df850101d1 0x43e18009000a 0xb400b8396800f 0x682006c3e70bb2) (w 0xa54001400f8216 0x4ec1d183190672 0x1c21185ab0f7e 0x1ef400285ef0a76))))) (q (q (q (q (w 0xe00484410002 0x3c23e85990d09 0x6ac25084970932 0x1b3403f8476800f) (w 0x56c006800702a6 0x110400187c90e12 0x4437587a907fe 0x1eec0d589ab13be)) (q (w 0x1e243e180090f82 0xe00087bd000a 0xd9c00885430e11 0x1e2f7865707e2) (w 0x1efc2dc84170415 0xc8c016817f02fa 0x1eec00387c90bb2 0xc00087c30012))) (q (q (w 0x43dd4007800a 0xba43818684801b 0xd6c2dd864b0016 0xcec10b8353063a) (w 0x2e0a984a104fe 0xb9c07381410265 0x23c4fa80470156 0x5742868011088a)) (q (w 0x1f24384800b0d9a 0x24003800d072a 0x1ef400287890f86 0xfea001c0030002) (w 0x6f412b80110882 0x14c105855309be 0x1ea400484f10f7e 0x1400184eb0f82)))) (q (q (q (w 0x175c00840038002 0x1f0c00c81f10f7e 0xc3ba80090be6 0x140d584eb0002) (w 0x1c4ef86ea800f 0x1f040d587bb0f52 0x1efa003c001000a 0xc6438e83a50e7e)) (q (w 0x10f42f9843f0022 0x1400187750032 0x160008009000e 0x2e00080030f2d) (w 0x167c4ef891308dd 0x1bac07a800b0a16 0xc3ba85f3000a 0x2400385530b62))) (w 0x10f76 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h36 h44 h58 h60 h64 h79 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080645 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1041,(R u37 Z1906 37),Z3322⟩,⟨Z186,Z1200,Z2340,Z3649⟩,⟨Z565,(R (R Z1445 u91 91) u124 124),Z2685,(R Z3944 u14 14)⟩,⟨Z899,Z1646,(R u57 Z2923 57),Z4074⟩⟩,⟨⟨(R u1 Z39 1),Z1076,(R u101 Z1940 101),Z3420⟩,⟨(R Z375 u136 136),Z1224,Z2511,Z3774⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1511,Z2764,Z3989⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1692 65) 101),(R u121 Z2941 121),Z4095⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1111 85),Z2049,Z3500⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),Z2591,(R Z3896 u14 14)⟩,⟨(R u111 (R u79 Z765 79) 111),Z1539,Z2797,(R Z4022 u36 36)⟩,⟨(R Z985 u81 81),Z1785,(R u127 (R u121 Z3144 121) 127),(R Z4117 u106 106)⟩⟩,⟨⟨Z158,(R u85 Z1167 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3604⟩,⟨Z496,Z1338,Z2648,Z3922⟩,⟨(R u79 Z808 79),(R u79 Z1587 79),(R (R Z2880 u64 64) u184 184),(R Z4041 u112 112)⟩,⟨Z1020,Z1865,Z3207,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1049 21),(R u37 Z1911 37),Z3327⟩,⟨(R (R Z272 u5 5) u14 14),Z1206,(R Z2353 u14 14),Z3665⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R Z2695 u124 124),(R (R Z3950 u14 14) u106 106)⟩,⟨Z906,Z1652,(R u57 Z2927 57),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1081 21),(R u37 Z1961 37),Z3441⟩,⟨Z401,Z1228,Z2548,Z3816⟩,⟨(R (R Z669 u69 69) u109 109),(R Z1521 u14 14),Z2768,(R Z3997 u107 107)⟩,⟨(R u27 Z944 27),Z1712,(R u121 Z2977 121),(R (R Z4103 u36 36) u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R (R Z2058 u103 103) u112 112),Z3519⟩,⟨Z463,Z1296,Z2606,Z3905⟩,⟨(R u79 Z771 79),Z1543,Z2806,Z4026⟩,⟨Z992,(R (R Z1813 u103 103) u107 107),Z3168,(R Z4122 u106 106)⟩⟩,⟨⟨Z172,Z1187,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3610⟩,⟨(R Z507 u106 106),(R u27 Z1355 27),Z2654,(R Z3928 u36 36)⟩,⟨Z815,(R u127 (R u79 Z1599 79) 127),(R (R Z2885 u64 64) u184 184),Z4045⟩,⟨Z1025,Z1869,(R u127 Z3239 127),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 (R Z1059 u5 5) 21),(R Z1931 u166 166),Z3357⟩,⟨Z293,Z1216,Z2450,Z3696⟩,⟨Z600,(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),(R Z3954 u14 14)⟩,⟨Z923,Z1656,(R u121 Z2931 121),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1085 21),Z2019,Z3470⟩,⟨Z406,Z1232,Z2560,Z3824⟩,⟨Z716,Z1527,Z2777,Z4005⟩,⟨(R u27 Z956 27),(R Z1735 u36 36),(R u127 (R u121 Z3036 121) 127),(R Z4107 u36 36)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1142 21),(R u57 Z2074 57),Z3525⟩,⟨Z475,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),(R Z3909 u112 112)⟩,⟨Z796,Z1548,(R Z2832 u63 63),Z4030⟩,⟨Z1001,Z1848,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4127 u107 107)⟩⟩,⟨⟨Z177,Z1192,(R (R (R (R Z2270 u106 106) u107 107) u112 112) u124 124),Z3632⟩,⟨(R u27 Z520 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u60 Z2662 60),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),Z1614,Z2903,Z4066⟩,⟨Z1032,(R u37 Z1879 37),(R u127 Z3294 127),Z4149⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1066 85),(R u101 Z1936 101),Z3385⟩,⟨(R u79 Z334 79),Z1220,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3756⟩,⟨Z613,Z1500,(R u101 (R u85 Z2742 85) 101),(R Z3959 u14 14)⟩,⟨Z927,(R u37 (R u1 Z1666 1) 37),(R u121 Z2935 121),Z4090⟩⟩,⟨⟨Z88,(R u85 Z1106 85),Z2031,Z3491⟩,⟨(R Z429 u137 137),(R u57 Z1245 57),(R (R Z2567 u58 58) u178 178),Z3868⟩,⟨Z721,Z1533,Z2792,Z4017⟩,⟨Z972,(R Z1763 u106 106),(R u57 Z3124 57),(R Z4112 u36 36)⟩⟩,⟨⟨Z149,(R u85 Z1157 85),Z2122,Z3599⟩,⟨(R Z484 u14 14),Z1331,Z2644,Z3914⟩,⟨(R (R Z800 u14 14) u15 15),(R u27 Z1554 27),(R u127 Z2850 127),Z4037⟩,⟨(R (R Z1014 u28 28) u148 148),Z1855,Z3199,(R Z4133 u112 112)⟩⟩,⟨⟨Z182,Z1196,Z2329,Z3639⟩,⟨(R u27 Z532 27),Z1434,Z2677,Z3936⟩,⟨Z894,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2908,(R Z4070 u112 112)⟩,⟨Z1037,(R u101 Z1890 101),Z3317,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u37 Z1907 37),Z3323⟩,⟨Z187,Z1201,Z2341,Z3651⟩,⟨Z566,Z1447,Z2686,(R Z3946 u14 14)⟩,⟨Z901,Z1647,(R u57 Z2924 57),Z4075⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R u101 Z1941 101),Z3424⟩,⟨(R Z376 u136 136),Z1225,(R u121 Z2516 121),Z3810⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1513,Z2765,Z3990⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),(R u121 Z2943 121),Z4096⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1112 85),Z2050,Z3501⟩,⟨(R u65 Z450 65),(R u121 Z1280 121),Z2592,Z3898⟩,⟨(R u111 (R u79 Z766 79) 111),Z1540,Z2799,(R Z4023 u106 106)⟩,⟨(R (R Z988 u81 81) u91 91),(R Z1787 u36 36),Z3158,(R Z4118 u106 106)⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3606⟩,⟨Z497,Z1339,(R u60 Z2649 60),Z3923⟩,⟨(R u79 Z809 79),(R u127 Z1588 127),(R (R Z2881 u64 64) u184 184),Z4042⟩,⟨Z1021,Z1866,Z3208,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1050 21),(R u37 Z1912 37),Z3328⟩,⟨Z284,Z1213,Z2375,Z3668⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R Z2698 u124 124),(R (R Z3951 u14 14) u107 107)⟩,⟨Z908,Z1653,(R u57 Z2928 57),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1082 21),(R u37 Z1970 37),Z3443⟩,⟨Z403,Z1229,Z2551,Z3817⟩,⟨Z702,(R Z1524 u14 14),Z2770,(R Z3999 u112 112)⟩,⟨(R u27 Z945 27),Z1729,(R u121 Z2979 121),(R (R Z4104 u36 36) u107 107)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R (R Z2059 u103 103) u112 112),Z3521⟩,⟨Z469,Z1305,Z2613,(R Z3906 u36 36)⟩,⟨Z777,Z1544,Z2812,Z4027⟩,⟨Z993,(R (R Z1817 u103 103) u107 107),Z3178,(R (R Z4124 u107 107) u112 112)⟩⟩,⟨⟨Z174,Z1188,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3611⟩,⟨Z512,(R u27 Z1358 27),(R u60 Z2656 60),(R Z3929 u106 106)⟩,⟨Z817,Z1606,Z2888,Z4046⟩,⟨Z1026,Z1870,(R u127 (R u111 Z3247 111) 127),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1060 85),(R u101 Z1932 101),Z3359⟩,⟨(R Z296 u69 69),Z1217,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3742⟩,⟨Z607,(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),(R Z3955 u14 14)⟩,⟨Z924,Z1657,(R u121 Z2932 121),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1102 u150 150),Z2020,Z3471⟩,⟨(R u1 Z408 1),Z1235,(R (R Z2562 u58 58) u178 178),Z3825⟩,⟨Z718,Z1529,Z2778,Z4006⟩,⟨Z959,Z1750,Z3105,(R Z4108 u36 36)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1143 21),(R u57 Z2076 57),Z3545⟩,⟨Z479,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2619 u59 59) u179 179),Z3910⟩,⟨Z797,Z1550,(R u127 Z2837 127),Z4032⟩,⟨(R (R Z1010 u28 28) u148 148),Z1849,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4128 u107 107)⟩⟩,⟨⟨Z178,Z1193,(R (R (R (R Z2272 u106 106) u107 107) u112 112) u124 124),Z3633⟩,⟨Z521,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u60 Z2665 60),Z3933⟩,⟨(R u21 (R u1 Z847 1) 21),Z1620,Z2905,(R Z4067 u36 36)⟩,⟨Z1033,(R u37 Z1880 37),(R u127 Z3299 127),Z4150⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1068 85),(R u101 Z1937 101),Z3412⟩,⟨(R u79 Z343 79),Z1221,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3765⟩,⟨Z614,Z1501,(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R u121 Z2936 121),Z4091⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R Z2032 u36 36),Z3495⟩,⟨(R u65 Z434 65),(R u57 (R u27 Z1248 27) 57),Z2588,Z3871⟩,⟨Z723,Z1536,Z2793,Z4019⟩,⟨Z981,Z1765,(R Z3129 u63 63),(R (R Z4114 u106 106) u107 107)⟩⟩,⟨⟨Z152,(R u85 Z1158 85),Z2124,Z3601⟩,⟨Z486,Z1335,Z2645,Z3916⟩,⟨(R u79 Z804 79),(R u27 Z1558 27),(R Z2855 u103 103),(R Z4038 u36 36)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1857,Z3200,(R Z4134 u112 112)⟩⟩,⟨⟨Z183,Z1197,Z2330,Z3641⟩,⟨(R Z534 u15 15),Z1437,Z2679,Z3938⟩,⟨Z896,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2909,Z4071⟩,⟨Z1038,(R u101 Z1892 101),Z3318,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1045 21),(R u37 Z1908 37),Z3325⟩,⟨(R (R Z268 u5 5) u14 14),Z1202,Z2343,Z3661⟩,⟨Z570,(R u21 Z1449 21),Z2689,(R Z3948 u14 14)⟩,⟨Z903,Z1648,(R u57 Z2925 57),Z4077⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1078 21),Z1957,Z3427⟩,⟨(R Z377 u136 136),Z1226,Z2541,Z3813⟩,⟨(R u79 Z645 79),Z1515,Z2766,(R Z3993 u36 36)⟩,⟨(R u27 Z941 27),(R u101 (R u65 Z1703 65) 101),(R u121 Z2944 121),Z4099⟩⟩,⟨⟨(R u1 Z104 1),Z1129,Z2053,Z3505⟩,⟨Z459,(R (R Z1282 u81 81) u91 91),Z2593,Z3900⟩,⟨(R u111 (R u79 Z769 79) 111),Z1541,Z2802,(R Z4024 u107 107)⟩,⟨Z989,(R Z1788 u36 36),Z3166,(R Z4119 u106 106)⟩⟩,⟨⟨(R Z164 u36 36),Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608⟩,⟨Z499,Z1340,Z2651,Z3925⟩,⟨(R u79 Z811 79),(R u127 (R u79 Z1589 79) 127),(R Z2882 u184 184),Z4043⟩,⟨Z1022,Z1867,Z3209,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1053 21),(R u37 Z1913 37),Z3351⟩,⟨Z287,Z1214,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3670⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2700,(R (R Z3952 u14 14) u112 112)⟩,⟨Z920,Z1654,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4083 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),(R u37 Z1971 37),Z3445⟩,⟨Z404,Z1230,Z2553,Z3820⟩,⟨Z710,(R Z1525 u14 14),Z2771,Z4001⟩,⟨Z946,Z1732,(R u121 Z2981 121),(R (R Z4105 u36 36) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u57 Z2067 57),Z3522⟩,⟨Z473,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2615 u59 59) u179 179),(R Z3907 u106 106)⟩,⟨Z794,Z1545,Z2813,Z4028⟩,⟨Z995,Z1845,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4125 u107 107)⟩⟩,⟨⟨Z175,Z1189,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3612⟩,⟨(R u27 Z515 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u60 Z2658 60),(R Z3930 u107 107)⟩,⟨Z820,Z1608,Z2889,Z4048⟩,⟨Z1028,(R u37 Z1873 37),(R u127 Z3259 127),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),(R u101 Z1933 101),Z3372⟩,⟨(R (R Z326 u5 5) u15 15),Z1218,(R (R (R Z2457 u44 44) u47 47) u176 176),Z3746⟩,⟨Z611,(R u85 Z1490 85),(R u37 (R u21 Z2720 21) 37),(R Z3956 u14 14)⟩,⟨Z925,Z1658,(R u121 Z2933 121),Z4087⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),Z2025,Z3472⟩,⟨(R u1 Z417 1),(R u57 (R u27 Z1239 27) 57),(R (R Z2563 u58 58) u178 178),Z3854⟩,⟨Z719,Z1530,Z2790,Z4009⟩,⟨Z968,Z1754,(R u57 Z3111 57),(R Z4109 u36 36)⟩⟩,⟨⟨Z139,(R u21 Z1144 21),(R u57 Z2080 57),Z3547⟩,⟨(R Z480 u14 14),Z1322,Z2641,Z3911⟩,⟨(R (R Z798 u14 14) u15 15),Z1551,Z2839,Z4035⟩,⟨(R (R Z1011 u28 28) u148 148),Z1853,Z3193,(R Z4129 u107 107)⟩⟩,⟨⟨Z180,Z1194,(R u37 Z2284 37),Z3635⟩,⟨(R u27 Z522 27),Z1431,Z2674,Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2906,(R Z4068 u106 106)⟩,⟨Z1034,(R u37 Z1885 37),Z3305,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1073 85),(R u101 Z1938 101),Z3415⟩,⟨(R (R Z349 u69 69) u103 103),Z1222,Z2488,Z3769⟩,⟨Z616,Z1504,(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R Z2033 u36 36),Z3496⟩,⟨(R u65 Z437 65),(R u57 (R u27 Z1251 27) 57),Z2589,Z3872⟩,⟨(R u79 Z761 79),Z1537,Z2794,Z4020⟩,⟨(R (R Z983 u81 81) u91 91),Z1782,(R u127 (R u121 Z3132 121) 127),(R (R Z4115 u106 106) u112 112)⟩⟩,⟨⟨Z153,(R u85 Z1159 85),Z2126,Z3602⟩,⟨Z488,Z1336,Z2646,(R Z3918 u14 14)⟩,⟨(R u79 Z805 79),(R (R Z1577 u15 15) u63 63),Z2859,(R Z4039 u106 106)⟩,⟨Z1016,Z1858,Z3205,(R Z4135 u112 112)⟩⟩,⟨⟨Z184,Z1198,Z2332,Z3644⟩,⟨(R u79 Z539 79),(R (R Z1442 u91 91) u124 124),Z2680,(R Z3941 u14 14)⟩,⟨Z897,Z1643,Z2910,Z4072⟩,⟨Z1039,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3319,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1046 21),(R u37 Z1910 37),Z3326⟩,⟨(R (R Z269 u5 5) u14 14),Z1205,Z2346,Z3663⟩,⟨Z576,(R u21 Z1452 21),Z2692,(R (R Z3949 u14 14) u36 36)⟩,⟨Z904,Z1650,(R u57 Z2926 57),(R Z4080 u36 36)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1080 21),(R u37 Z1959 37),Z3428⟩,⟨Z395,Z1227,Z2547,Z3814⟩,⟨(R u79 Z647 79),Z1518,Z2767,(R Z3995 u106 106)⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),(R u121 Z2945 121),Z4100⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),Z2056,Z3517⟩,⟨Z462,Z1288,Z2594,Z3901⟩,⟨(R u111 (R u79 Z770 79) 111),Z1542,Z2803,(R Z4025 u112 112)⟩,⟨Z990,Z1801,Z3167,(R Z4120 u106 106)⟩⟩,⟨⟨(R Z165 u36 36),Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3609⟩,⟨Z502,(R u27 Z1353 27),(R u60 Z2652 60),Z3927⟩,⟨Z814,(R u127 (R u79 Z1595 79) 127),(R (R Z2884 u64 64) u184 184),Z4044⟩,⟨Z1024,Z1868,Z3210,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1057 21),(R u37 Z1914 37),Z3352⟩,⟨Z288,Z1215,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3689⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u37 (R u21 Z2710 21) 37),(R Z3953 u14 14)⟩,⟨Z922,Z1655,(R u121 Z2930 121),(R Z4084 u107 107)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1084 21),Z2011,Z3447⟩,⟨Z405,Z1231,Z2557,Z3823⟩,⟨Z713,(R Z1526 u14 14),Z2776,Z4003⟩,⟨(R u27 Z954 27),(R Z1734 u36 36),(R (R Z2998 u106 106) u124 124),(R Z4106 u36 36)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1141 21),(R u57 Z2070 57),Z3524⟩,⟨Z474,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),(R Z3908 u107 107)⟩,⟨Z795,Z1546,(R Z2830 u63 63),Z4029⟩,⟨Z996,Z1846,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4126 u107 107)⟩⟩,⟨⟨Z176,Z1191,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3613⟩,⟨Z516,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2660,(R Z3931 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1609,Z2899,Z4065⟩,⟨Z1031,(R u37 Z1875 37),(R u127 Z3292 127),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1064 85),(R u101 Z1934 101),Z3375⟩,⟨(R u79 Z331 79),Z1219,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3749⟩,⟨Z612,Z1496,(R u101 (R u85 Z2736 85) 101),(R Z3957 u14 14)⟩,⟨Z926,Z1659,(R u121 Z2934 121),Z4088⟩⟩,⟨⟨Z87,(R u85 Z1104 85),Z2026,Z3488⟩,⟨(R u1 Z420 1),(R u57 Z1242 57),(R (R Z2565 u58 58) u178 178),Z3866⟩,⟨Z720,Z1532,Z2791,Z4013⟩,⟨Z969,(R Z1760 u106 106),(R u57 Z3112 57),(R Z4110 u36 36)⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R (R (R Z2112 u106 106) u107 107) u109 109),Z3598⟩,⟨(R Z481 u14 14),Z1325,Z2642,Z3913⟩,⟨(R (R Z799 u14 14) u15 15),Z1553,(R u127 Z2841 127),Z4036⟩,⟨(R (R Z1013 u28 28) u148 148),Z1854,Z3198,(R Z4131 u107 107)⟩⟩,⟨⟨Z181,Z1195,(R (R Z2299 u47 47) u173 173),Z3637⟩,⟨(R u27 Z528 27),Z1432,Z2676,Z3935⟩,⟨Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2907,(R Z4069 u107 107)⟩,⟨Z1036,(R u37 (R Z1888 u5 5) 37),(R (R Z3316 u112 112) u124 124),Z4154⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1939 101),Z3418⟩,⟨Z353,Z1223,(R u57 Z2490 57),Z3773⟩,⟨Z617,Z1507,Z2753,Z3987⟩,⟨(R Z932 u81 81),(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),(R Z2034 u36 36),Z3498⟩,⟨(R u65 Z443 65),(R u121 Z1268 121),Z2590,Z3895⟩,⟨(R u111 (R u79 Z763 79) 111),Z1538,Z2796,Z4021⟩,⟨(R (R Z984 u81 81) u91 91),Z1784,(R u121 Z3138 121),(R Z4116 u106 106)⟩⟩,⟨⟨Z155,(R u85 Z1166 85),Z2135,Z3603⟩,⟨Z491,Z1337,Z2647,Z3920⟩,⟨(R u79 Z806 79),(R u127 Z1583 127),Z2875,(R Z4040 u107 107)⟩,⟨Z1017,Z1861,Z3206,(R Z4136 u112 112)⟩⟩,⟨⟨Z185,Z1199,Z2335,Z3645⟩,⟨(R u79 Z543 79),(R (R Z1444 u91 91) u124 124),Z2683,(R Z3943 u14 14)⟩,⟨Z898,Z1645,Z2911,Z4073⟩,⟨Z1040,Z1905,Z3321,Z4163⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
