import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076005 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040730831) (lf 141838207991812) (lf 141838207991812)) (node (lf 7969822190145161560200) (lf 7047258153) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7315267629) (lf 68726725247036) (lf 7315267629) (lf 7315267629)) (lf 106115557187765)) (node (node (lf 1677795335) (lf 753684) (lf 1677795335) (lf 1677795335)) (node (lf 104464343285902) (lf 139104396091597) (lf 104464343285902) (lf 104464343285902)) (node (lf 16040583343) (lf 17248952545) (lf 16040583343) (lf 16040583343)) (lf 1564735)) (node (node (lf 6493974569610265067656) (lf 139103322218715) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 15101075617) (lf 1974385) (lf 15101075617) (lf 15101075617)) (node (lf 106114751766673) (lf 3326251) (lf 106114751766673) (lf 106114751766673)) (lf 9445602264933595545760)) (node (node (lf 99516071190661) (lf 1153045214430625952) (lf 99516071190661) (lf 99516071190661)) (node (lf 1026915284316102788) (lf 2056371) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115288703145) (lf 131951059927056) (lf 106115288703145) (lf 106115288703145)) (lf 181425459019852))) (node (node (node (lf 11074084997) (lf 6510223439) (lf 11074084997) (lf 11074084997)) (node (lf 10403094669) (lf 860201) (lf 10403094669) (lf 10403094669)) (node (lf 15906218149) (lf 9445872513899808129212) (lf 15906218149) (lf 15906218149)) (lf 139100906021045)) (node (node (lf 84122371432583) (lf 14497136790) (lf 84122371432583) (lf 84122371432583)) (node (lf 1319065) (lf 139104127590573) (lf 1319065) (lf 1319065)) (node (lf 35737416605737) (lf 1157563658807279808) (lf 35737416605737) (lf 35737416605737)) (lf 1581247)) (node (node (lf 7748434236364146507923) (lf 15101305037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 55528894308389) (lf 508966138500743216) (lf 55528894308389) (lf 55528894308389)) (node (lf 12148170899) (lf 3293515) (lf 12148170899) (lf 12148170899)) (lf 1613893)) (node (node (lf 10268893331) (lf 486445941139210276) (lf 10268893331) (lf 10268893331)) (node (lf 95668787273862) (lf 16980549861) (lf 95668787273862) (lf 95668787273862)) (node (lf 105565532881064) (lf 138548666662936) (lf 105565532881064) (lf 105565532881064)) (lf 14027432133))) (node (node (node (lf 7231862348606289805445) (lf 62128917192721) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 990879889287708812) (lf 131957033566376) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228259887) (lf 17181917422) (lf 4228259887) (lf 4228259887)) (lf 139101174472885)) (node (node (lf 92919001391241) (lf 6376104027) (lf 92919001391241) (lf 92919001391241)) (node (lf 10805780625) (lf 1135039063399170220) (lf 10805780625) (lf 10805780625)) (node (lf 62125695639569) (lf 3293443) (lf 62125695639569) (lf 62125695639569)) (lf 35738356260897)) (node (node (lf 1677893637) (lf 192420910940238) (lf 1677893637) (lf 1677893637)) (node (lf 125905692598437) (lf 9445818464107209818288) (lf 125905692598437) (lf 125905692598437)) (node (lf 3557064724) (lf 3178861) (lf 3557064724) (lf 3557064724)) (lf 1630279)) (node (node (lf 1237139) (lf 9003074083391570215076) (lf 1237139) (lf 1237139)) (node (lf 468400752277356552) (lf 16980599003) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 12819325083) (lf 1835104) (lf 12819325083) (lf 12819325083)) (lf 15906611405))) (node (node (node (lf 11208417415) (lf 132505178579089) (lf 11208417415) (lf 11208417415)) (node (lf 855771900466610318) (lf 68727060930605) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 12819243183) (lf 16779165886) (lf 12819243183) (lf 12819243183)) (lf 12685058221)) (node (node (lf 13758505101) (lf 8389369947) (lf 13758505101) (lf 13758505101)) (node (lf 10805780625) (lf 16175194319) (lf 10805780625) (lf 10805780625)) (node (lf 106114751783057) (lf 3178789) (lf 106114751783057) (lf 106114751783057)) (lf 35738289045536)) (node (node (lf 99516071190675) (lf 53332622835744) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517413499013) (lf 2007251) (lf 99517413499013) (lf 99517413499013)) (node (lf 9002857885867424759956) (lf 3219847) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 57179973926980)) (node (node (lf 6789122479188201341064) (lf 1908841) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1433773) (lf 68726792364093) (lf 1433773) (lf 1433773)) (node (lf 68723839311931) (lf 123158187999296) (lf 68723839311931) (lf 68723839311931)) (lf 6375989319)))) (node (node (node (node (lf 9798992004) (lf 13893165199) (lf 9798992004) (lf 9798992004)) (node (lf 1269907) (lf 925801) (lf 1269907) (lf 1269907)) (node (lf 11879686309) (lf 9445872513900345131228) (lf 11879686309) (lf 11879686309)) (lf 12953559227)) (node (node (lf 2751602697) (lf 557076) (lf 2751602697) (lf 2751602697)) (node (lf 1318945) (lf 139104396091565) (lf 1318945) (lf 1318945)) (node (lf 1450033) (lf 17248952513) (lf 1450033) (lf 1450033)) (lf 12953575611)) (node (node (lf 7674638256168252850316) (lf 15101305051) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 106113677861009) (lf 508967238281003088) (lf 106113677861009) (lf 106113677861009)) (node (lf 132504104607917) (lf 3162443) (lf 132504104607917) (lf 132504104607917)) (lf 9445602264933595480224)) (node (node (lf 12147925125) (lf 1153045214162190496) (lf 12147925125) (lf 12147925125)) (node (lf 1368103) (lf 1859795) (lf 1368103) (lf 1368103)) (node (lf 106115288703129) (lf 1245208) (lf 106115288703129) (lf 106115288703129)) (lf 14631420108))) (node (node (node (lf 11074183301) (lf 7584096337) (lf 11074183301) (lf 11074183301)) (node (lf 12684845205) (lf 16175145189) (lf 12684845205) (lf 12684845205)) (node (lf 12684992653) (lf 9335178535360133824700) (lf 12684992653) (lf 12684992653)) (lf 16980091067)) (node (node (lf 92918464454791) (lf 14094483606) (lf 92918464454791) (lf 92918464454791)) (node (lf 1319057) (lf 130307497500845) (lf 1319057) (lf 1319057)) (node (lf 62125695672361) (lf 3195139) (lf 62125695672361) (lf 62125695672361)) (lf 1564859)) (node (node (lf 1220629) (lf 16980386013) (lf 1220629) (lf 1220629)) (node (lf 55528894275589) (lf 132507192107185) (lf 55528894275589) (lf 55528894275589)) (node (lf 1482805) (lf 3342667) (lf 1482805) (lf 1482805)) (lf 827461)) (node (node (lf 10268893319) (lf 9003074085041039229124) (lf 10268893319) (lf 10268893319)) (node (lf 1384489) (lf 16980549813) (lf 1384489) (lf 1384489)) (node (lf 101716906541208) (lf 1376296) (lf 101716906541208) (lf 101716906541208)) (lf 14832771277))) (node (node (node (lf 4764803079) (lf 132506252353743) (lf 4764803079) (lf 4764803079)) (node (lf 990895282853200020) (lf 1941613) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 7449485359) (lf 140754267521214) (lf 7449485359) (lf 7449485359)) (lf 12953559213)) (node (node (lf 756683911430455428) (lf 1126020867820241050) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12953329817) (lf 1957999) (lf 12953329817) (lf 12953329817)) (node (lf 62126769446929) (lf 3326211) (lf 62126769446929) (lf 62126769446929)) (lf 35738221944865)) (node (node (lf 3556974613) (lf 1843297) (lf 3556974613) (lf 3556974613)) (node (lf 99517145063557) (lf 9445818464106941382832) (lf 99517145063557) (lf 99517145063557)) (node (lf 32988905898004) (lf 3342701) (lf 32988905898004) (lf 32988905898004)) (lf 1695943)) (node (node (lf 1237127) (lf 130857454813382) (lf 1237127) (lf 1237127)) (node (lf 128104447402149) (lf 2056411) (lf 128104447402149) (lf 128104447402149)) (node (lf 9224227824150620029082) (lf 1867876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906480269))) (node (node (node (lf 13356032135) (lf 1794259) (lf 13356032135) (lf 13356032135)) (node (lf 87971266216078) (lf 13429734148748914294828) (lf 87971266216078) (lf 87971266216078)) (node (lf 16040468655) (lf 17249050865) (lf 16040468655) (lf 16040468655)) (lf 139100905971885)) (node (node (lf 9731956871) (lf 6510321741) (lf 9731956871) (lf 9731956871)) (node (lf 12953329817) (lf 16175194287) (lf 12953329817) (lf 12953329817)) (node (lf 132504104607919) (lf 3309861) (lf 132504104607919) (lf 132504104607919)) (lf 35738154827808)) (node (node (lf 12147925139) (lf 53332488618016) (lf 12147925139) (lf 12147925139)) (node (lf 125906229502117) (lf 2007219) (lf 125906229502117) (lf 125906229502117)) (node (lf 9002839869819446395028) (lf 1179664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 57179302821896)) (node (node (lf 7969714099905612644488) (lf 7584161893) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12483674284) (lf 8389492828) (lf 12483674284) (lf 12483674284)) (node (lf 35738221977645) (lf 125357211287616) (lf 35738221977645) (lf 35738221977645)) (lf 7449731143)))) (node (node (node (node (lf 2483200005) (lf 16040714383) (lf 2483200005) (lf 2483200005)) (node (lf 1532059) (lf 7584161833) (lf 1532059) (lf 1532059)) (node (lf 12685025453) (lf 9445872513900345131196) (lf 12685025453) (lf 12685025453)) (lf 139101174472891)) (node (node (lf 2751668233) (lf 14497235142) (lf 2751668233) (lf 2751668233)) (node (lf 53330676293657) (lf 132507057627309) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737416622121) (lf 17248821441) (lf 35737416622121) (lf 35737416622121)) (lf 12953575611)) (node (node (lf 7674638256168252833928) (lf 16980353243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123708011454617) (lf 508967238281003056) (lf 123708011454617) (lf 123708011454617)) (node (lf 132503030833297) (lf 3195211) (lf 132503030833297) (lf 132503030833297)) (lf 9445602264933327044768)) (node (node (lf 1237015) (lf 1876195) (lf 1237015) (lf 1237015)) (node (lf 11745435815) (lf 1859763) (lf 11745435815) (lf 11745435815)) (node (lf 101716973658265) (lf 105563317338136) (lf 101716973658265) (lf 101716973658265)) (lf 7315529805))) (node (node (node (lf 13221666949) (lf 6510223377) (lf 13221666949) (lf 13221666949)) (node (lf 14832328853) (lf 15638241449) (lf 14832328853) (lf 14832328853)) (node (lf 15906349229) (lf 9445872510601273245884) (lf 15906349229) (lf 15906349229)) (lf 106115557138605)) (node (node (lf 84122371432581) (lf 15101272217) (lf 84122371432581) (lf 84122371432581)) (node (lf 1581217) (lf 139104127393965) (lf 1581217) (lf 1581217)) (node (lf 35737416572945) (lf 3227907) (lf 35737416572945) (lf 35737416572945)) (lf 1564847)) (node (node (lf 1677893651) (lf 16980353229) (lf 1677893651) (lf 1677893651)) (node (lf 10773132750418941878276) (lf 9445818464107210014928) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4026966052) (lf 3211615) (lf 4026966052) (lf 4026966052)) (lf 125907840311429)) (node (node (lf 1253527) (lf 9003074085041039229092) (lf 1253527) (lf 1253527)) (node (lf 468400752277372964) (lf 16443547829) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 105565532782744) (lf 1474612) (lf 105565532782744) (lf 105565532782744)) (lf 14832738501))) (node (node (node (lf 10134560903) (lf 132506252353741) (lf 10134560903) (lf 10134560903)) (node (lf 990895282853150860) (lf 68727060930661) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 7449468967) (lf 17181917374) (lf 7449468967) (lf 7449468967)) (lf 139101174472877)) (node (node (lf 9731940485) (lf 1810525) (lf 9731940485) (lf 9731940485)) (node (lf 15100813465) (lf 201218077605934) (lf 15100813465) (lf 15100813465)) (node (lf 106114751783081) (lf 3350935) (lf 106114751783081) (lf 106114751783081)) (lf 35738289143856)) (node (node (lf 3556941829) (lf 53332622934096) (lf 3556941829) (lf 3556941829)) (node (lf 125906229469349) (lf 2056437) (lf 125906229469349) (lf 125906229469349)) (node (lf 6936804533563976614036) (lf 3342703) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 13893165191)) (node (node (lf 1253401) (lf 130857454813350) (lf 1253401) (lf 1253401)) (node (lf 97318121808009) (lf 2056379) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548349) (lf 1966192) (lf 1548349) (lf 1548349)) (lf 5436465223))) (node (node (node (lf 7305658333200028598407) (lf 1728659) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 104464343318678) (lf 13429788191944442740780) (lf 104464343318678) (lf 104464343318678)) (node (lf 12819226791) (lf 17249050849) (lf 12819226791) (lf 12819226791)) (lf 16980091061)) (node (node (lf 11745239183) (lf 8389402717) (lf 11745239183) (lf 11745239183)) (node (lf 15100813465) (lf 1958095) (lf 15100813465) (lf 15100813465)) (node (lf 132503030849681) (lf 3162411) (lf 132503030849681) (lf 132503030849681)) (lf 7121298999747529801888)) (node (node (lf 10268876933) (lf 141302345474265) (lf 10268876933) (lf 10268876933)) (node (lf 125905692565637) (lf 2056419) (lf 125905692565637) (lf 125905692565637)) (node (lf 9002857884217955877012) (lf 105562780467216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 57179973926920)) (node (node (lf 7969822190145161576596) (lf 7584161893) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3288703013) (lf 8389492796) (lf 3288703013) (lf 3288703013)) (node (lf 68723839311925) (lf 125359358771296) (lf 68723839311925) (lf 68723839311925)) (lf 7449862223)))) (node (node (node (node (lf 10000343173) (lf 1712209) (lf 10000343173) (lf 10000343173)) (node (lf 1794203) (lf 7584161833) (lf 1794203) (lf 1794203)) (node (lf 15906250925) (lf 9445872513900345000124) (lf 15906250925) (lf 15906250925)) (lf 12685107381)) (node (node (lf 79790579942186610048679940) (lf 14497235094) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 53330676293649) (lf 139104127590605) (lf 53330676293649) (lf 53330676293649)) (node (lf 62126769446959) (lf 141304224686305) (lf 62126769446959) (lf 62126769446959)) (lf 12953575599)) (node (node (lf 10403111059) (lf 139103322218701) (lf 10403111059) (lf 10403111059)) (node (lf 1351717) (lf 508967238012370992) (lf 1351717) (lf 1351717)) (node (lf 12550840499) (lf 3244363) (lf 12550840499) (lf 12550840499)) (lf 9445602263833815416992)) (node (node (lf 10268893331) (lf 57181383196708) (lf 10268893331) (lf 10268893331)) (node (lf 11342766215) (lf 1728691) (lf 11342766215) (lf 11342766215)) (node (lf 106115288604825) (lf 125354526933016) (lf 106115288604825) (lf 106115288604825)) (lf 7315497029))) (node (node (node (lf 13221798021) (lf 7583965201) (lf 13221798021) (lf 13221798021)) (node (lf 846764701211852940) (lf 16175145129) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 15906218125) (lf 17248936127) (lf 15906218125) (lf 15906218125)) (lf 12953559221)) (node (node (lf 92919001325701) (lf 15034163352) (lf 92919001325701) (lf 92919001325701)) (node (lf 1843361) (lf 1080994217999302828) (lf 1843361) (lf 1843361)) (node (lf 62126769446953) (lf 3252619) (lf 62126769446953) (lf 62126769446953)) (lf 1581121)) (node (node (lf 3556941843) (lf 1135030266232520908) (lf 3556941843) (lf 3556941843)) (node (lf 99517413531813) (lf 8892402629997261095088) (lf 99517413531813) (lf 99517413531813)) (node (lf 4026966036) (lf 3318163) (lf 4026966036) (lf 4026966036)) (lf 13691822212)) (node (node (lf 10268893319) (lf 9003056068993060733092) (lf 10268893319) (lf 10268893319)) (node (lf 468400752277372936) (lf 2072827) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 12819341499) (lf 1572928) (lf 12819341499) (lf 12819341499)) (lf 15906480325))) (node (node (node (lf 13355786375) (lf 123709085556881) (lf 13355786375) (lf 13355786375)) (node (lf 12819062927) (lf 62129722662989) (lf 12819062927) (lf 12819062927)) (node (lf 11879702695) (lf 17181819070) (lf 11879702695) (lf 11879702695)) (lf 16980123837)) (node (node (lf 11611021453) (lf 6510321755) (lf 11611021453) (lf 11611021453)) (node (lf 15101075617) (lf 1974511) (lf 15101075617) (lf 15101075617)) (node (lf 97318524493969) (lf 3211529) (lf 97318524493969) (lf 97318524493969)) (lf 35738289143840)) (node (node (lf 10268876947) (lf 53332622934048) (lf 10268876947) (lf 10268876947)) (node (lf 125905424130181) (lf 2007267) (lf 125905424130181) (lf 125905424130181)) (node (lf 9002857885867424759972) (lf 3187075) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1630343)) (node (node (lf 13745371906056) (lf 130857051930790) (lf 13745371906056) (lf 13745371906056)) (node (lf 163831125229612) (lf 2072701) (lf 163831125229612) (lf 163831125229612)) (node (lf 35738222026805) (lf 2064508) (lf 35738222026805) (lf 35738222026805)) (lf 6376005711))) (node (node (node (lf 1122313) (lf 753732) (lf 1122313) (lf 1122313)) (node (lf 104464343318670) (lf 139104396091621) (lf 104464343318670) (lf 104464343318670)) (node (lf 12819226767) (lf 17249050817) (lf 12819226767) (lf 12819226767)) (lf 16980091053)) (node (node (lf 13892722831) (lf 8389369933) (lf 13892722831) (lf 13892722831)) (node (lf 12953329809) (lf 1958063) (lf 12953329809) (lf 12953329809)) (node (lf 106114751766697) (lf 3309867) (lf 106114751766697) (lf 106114751766697)) (lf 9445602264933595545776)) (node (node (lf 12147957909) (lf 1153045214430691488) (lf 12147957909) (lf 12147957909)) (node (lf 125906229436549) (lf 2056403) (lf 125906229436549) (lf 125906229436549)) (node (lf 9002857885867424645268) (lf 125353990062096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 57179973910536)) (node (node (lf 7969822190145161576584) (lf 860261) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094042157) (lf 8389361724) (lf 4094042157) (lf 4094042157)) (node (lf 68723839311917) (lf 131956428636256) (lf 68723839311917) (lf 68723839311917)) (lf 14027448519)))))
set_option maxRecDepth 65536 in
private def p2076005 : Prog := (q (q (q (q (q (q (q (q (w 0x5560aa82db02bd 0x36603180d90332 0x57e0d281a701f5 0x69618682d50611) (w 0x5620d3c053029d 0xc4216dc18f02c6 0xc7c183430985be 0xd641a2430d85de)) (q (w 0xe061778306868b 0xc360c882eb0619 0xc521c1c32504bd 0xbbc18243858352) (w 0x39e073801c870f 0x26a1c4c13f01f5 0xa4c185438b8152 0xd3c1a4438d846a))) (q (q (w 0xe3e07b81e1067e 0x7121c8c14902b1 0xd021c9c0b30352 0xdaa1a0c0f7066a) (w 0x3ea0b2c36d02ca 0xa840d243958206 0xe6614981a4872f 0x3da1cdc2f10465)) (q (w 0x65c0e3433f867e 0xbbc188439d8176 0x6240cd80fa873f 0x21c12282328313) (w 0x62c0cf80fa8743 0x67e19a83328317 0x99a199c05b0721 0xdea133c0c90502)))) (q (q (q (w 0xa541ba42818396 0x82c12d433586e6 0xb4c08382cc86f7 0xe4617a80fa859b) (w 0xbea1d1c1cb043d 0xcb400043a58526 0x21404e432d865e 0xe9e0be82fe865f)) (q (w 0x7721d4c1cb06e5 0x7821d5c20b050e 0x60407d4347868e 0x6640c380fa8303) (w 0x666155826c830f 0x272155c0350129 0xbbc18943ad8106 0x10e0a28042875f))) (q (q (w 0x9440f083450699 0x6060c6818084a3 0x2521a2c02501dd 0xafc07d434d806e) (w 0x71c08181548763 0x60c0c980fa8207 0xece06381548307 0x98a09dc13b0389)) (q (w 0x1c03e43b58426 0x17c0aa400780fe 0xee60428172876f 0xc121d9c04b0765) (w 0x4641ca43bb853e 0xb5c1728156872b 0x67e0cf8000877b 0xe421dfc02303bd))))) (q (q (q (q (w 0x61407d411b8236 0xaec1c84185832a 0x71a1e0c317062a 0x9c21e1c18d0286) (w 0x17c16d43c585ba 0xcc6198800085b7 0x3da000c32b0001 0xd0c0f040f7867a)) (q (w 0xcf61a481e08657 0x3da0f0c34b03c1 0xd5c19540f786ae 0x61ac80008657) (w 0xcf2198c34f0661 0x3240a8433d869e 0xd2606482688687 0x6e2064c0c90299))) (q (q (w 0x9ec1ba414d8266 0x41408d427b86e6 0x7140e08315062e 0x2941bd41058352) (w 0x46408f80408237 0x2e0058156838b 0xaba1a5c20b03bd 0xc52084c1f10212)) (q (w 0xacc162434f85de 0xb161c383af0526 0x4e60a0813901f5 0x50612d838d0591) (w 0x70a1abc1470771 0x86c1d043598352 0x1c402442f185e2 0x16c0418149043a)))) (q (q (q (w 0xe8609c835a871b 0x87a05fc0bf06b5 0x8d41cc43b9846e 0x6a417582c48733) (w 0xb1a162c285063e 0xdba1e3c3190566 0x82c0a043c9814a 0xb141e482eb05de)) (q (w 0x6a41a74141850a 0x2ac1ae42c5863e 0xf260f8830686bb 0xd620a0c19d0281) (w 0x4bc1b78123063e 0x2fe09880be8797 0x2fc097813106b9 0x2fe0ce81410796))) (q (q (w 0xdcc14a823d05f5 0xb1a05fc0bf06ee 0x8f41bd41418416 0xdee18f838686bb) (w 0xd621e5c15f069d 0xc6c1cf4359815a 0xf3e1ba82b7079b 0xc021e8c31b069d)) (q (w 0x5e417f40ff81fe 0xf3e1e7837682f3 0xc5a169c2b705a5 0x2fc1e743d3856e) (w 0xbe617c8268817f 0xdcc1d1823d017d 0x3fe08080fe817f 0xbac0cd82a3070d)))))) (q (q (q (q (q (w 0xe0618d83808203 0x70a1e7c1e505f5 0x6a405683c10286 0xc6c08041c38646) (w 0xc8c0af83c087ab 0xf6610e822a87af 0x56a080c10102bd 0x8f41bb415b85c2)) (q (w 0xf7611e821e87b7 0xa005c00b02b1 0x7e412c43df843a 0xbf2104c20903b2) (w 0x83412c43e182fa 0x57c0c6810287c7 0x72c0ed4103864a 0x6fc165837a831b))) (q (q (w 0x6fe1d782bb030a 0x962165c31f075d 0x57c0e043af8416 0x9b21f3c3c307cb) (w 0xb403c43e984ca 0x16c00143eb80ba 0x40608081be87db 0x6ea0dfc06307d9)) (q (w 0xe5207fc17f01fe 0x71e0e381c102e2 0xc421f6c31b0605 0xae418b43ef856e) (w 0x76e14481da87e3 0x5520e3c1c702a9 0xc121f9c0d502c2 0xaa417482ef032a)))) (q (q (q (w 0xc1609681b88553 0x1640a4821d0091 0x464168404980d2 0xeee17483ba87eb) (w 0xac21fbc2ef0615 0xe402242b1821a 0x86c11340458432 0x536053814c87f3)) (q (w 0xba4177829f07d9 0xfee10e822687db 0xe440c381ab06ad 0x51409e835781f6) (w 0x89c0eb83de827b 0xec07341458452 0x4d41c440e783ae 0xc9405b81048713))) (q (q (w 0x13c02a819e816f 0x90410d839a820b 0x5be0b780fa833f 0x4361838303021a) (w 0x8d414981750615 0x29c12d82c90376 0x39a099c1330422 0x7bc0e7402b8056)) (q (w 0xc6416f822a81cf 0x6040af813a8423 0xaba09dc3e70786 0xe62087c1f3021e) (w 0x3c0e7418182ea 0x7ce18f82a8801f 0x4ea015c0730055 0xc8c080413b8646))))) (q (q (q (q (w 0xaa611f83ce8203 0x782080c2eb0201 0xd22157c2370476 0x9fc06483a30302) (w 0x43e08780948193 0x32c0a84181834a 0x54618e839e8197 0x282007c1ed001d)) (q (w 0x16403e41ed8152 0xafc18c407d80d2 0xd261d88276860f 0xe6610a824904c1) (w 0x24c08f810b02dd 0x24604e838b0122 0x5600a80170451 0x9a2085c06f00f6))) (q (q (w 0x6c139411f852a 0x1b403c416f84ea 0x8e611c82fa84d3 0xd521cdc02501e1) (w 0x8f41d343558682 0x1b40038144874f 0x8f41d14007816a 0xb0c0fe82508763)) (q (w 0xf3e11e82fe8787 0xc12133c1cb04cd 0x75c13b4305814e 0xcb602a832c87bf) (w 0xf9e0fe81f7058d 0x88a1a7c31d069d 0x9240f143fd8396 0xc341bb42498486)))) (q (q (q (w 0x266042809887ff 0x64e0e181930781 0xdb20e1c2c506d1 0x7ec16143c187fe) (w 0xec00e41fb83ea 0xffe0b18154803b 0x7e60fc81f703b1 0x9aa200c2bf02a1)) (q (w 0xb6a135c2650516 0xc8c1bf42db85da 0x14c1b14403864a 0x42203c36d080b) (w 0x5ec19f4011806a 0x6b4183433f82ee 0x6b40d580fa860f 0x4de09b80408813))) (q (q (w 0x24c01b808501f5 0xd92049c18b012a 0x20c04841c38386 0x102e10782c68123) (w 0x982048c0670121 0x6741db440d8426 0x9b400680e6876f 0x19c001400d84de)) (q (w 0x39e15e815080cf 0xef61f983bd0019 0x57a197c1ab065d 0xe741c381c1020e) (w 0xf2a0e0c1970176 0xafc16541f383e6 0x6160c2819502be 0x6560b080d50779))))))) (q (q (q (q (q (q (w 0x906120824703c5 0x692165c28b07d1 0x62e0c580fb055a 0xe12155c05d0555) (w 0xc7c0e042ad864a 0x65617681948383 0xcca0c9c1a90325 0x1a199c2eb033a)) (q (w 0x15c0484007845a 0x246191819280af 0xe1a064c1cb0191 0xd5415a41938792) (w 0x276043809c856b 0xdd20f4c1e9039d 0x1ac03343558506 0xe1601f80a080cf))) (q (q (w 0x6ea19fc33f029d 0x3f60bd815301fa 0xb2a049c0ab0125 0x12c1a1415385d2) (w 0xd0e014807882f7 0xa4c063826504e1 0xefc16480f10392 0x502078c1310046)) (q (w 0x79c14d4271850e 0x9cc00d80e883cf 0xacc13b401b84ea 0x74c139438783a2) (w 0xb9c112439d857a 0x3c610780f0877b 0xa761a083530539 0x54a1dfc17d0369)))) (q (q (q (w 0x8b41314153853e 0xbbc18d83ba8793 0xc2c153810e8777 0x842087c24d0702) (w 0x80e0508203040a 0xf22102c04f0659 0xa5417e4211864a 0xa9e036822a852b)) (q (w 0x13602680510661 0x23a028c23d04a9 0x3141c14255806e 0xcb609783be8617) (w 0x15a144c2890735 0xc8416940578152 0x8f4154825a85a7 0xcc602e807a8553))) (q (q (w 0x51403980710005 0x84c10a81e28703 0xa1c09582c88707 0x7fc18482248257) (w 0xc7c0f941ff8402 0x80615c83cc83e7 0xc540868121073d 0x68c04c410d85de)) (q (w 0x76a04cc0ab0272 0x66c0ae4121804a 0xe3a06dc2ed01b6 0x6dc180811103ca) (w 0x3fe07f81790376 0xa7c135800f02a5 0x1ae0358342801f 0xb4c1f781190721))))) (q (q (q (q (w 0xcec02683fc8223 0xc7408640218042 0xaaa026c24b05d2 0x31410841198172) (w 0x54e126818a8273 0x43a0c5c27f0319 0x45c00d410f85de 0xfba00dc2cf04ea)) (q (w 0xbfa08bc32105e6 0x7a400d418d8462 0xb2c13280df01aa 0x6e176828b04d6) (w 0x2720cdc29d0585 0x90c11941a38152 0xc2411541b7810e 0x76e17983148377))) (q (q (w 0x56a0f2c0b100d5 0x1a41fd415b85aa 0x74c1144069845a 0xe0c166811083d3) (w 0xc8415b8117062e 0x51603381448223 0x8e2108c2d50621 0x7861a981e10536)) (q (w 0xca2021c0370085 0x29c1f1422585de 0x3fe07f825a8453 0xf62095c2990255) (w 0x19e033800303a2 0xe040b4802f0661 0x4ea118c00700da 0xdb209dc36d02c6)))) (q (q (q (w 0x75c1a442338322 0xc34084815483af 0x78a084c19106f6 0xea41114191839a) (w 0x2fc1b641cd880e 0x88e0378002817f 0x90e05e824904bd 0x27e01e81ad013d)) (q (w 0x27c1ab818704a9 0xd5a02dc05b0106 0x20e04f808f006e 0xff408f81750765) (w 0x23e13e81cb052a 0xd8208fc2bd073d 0x9340f1420d841a 0x85c1304245848a))) (q (q (w 0x92e05e8262842f 0xb420c7c18f06d9 0x1c41d6424d874a 0xdb2038c0ad0352) (w 0xfd4189400b8016 0x17c1b640ad8576 0x5260a4836c80bf 0xdb212ac2d50789)) (q (w 0xa340ca416382c6 0x4e419281fe832b 0x33e067836c83ff 0xdb20abc15706d9) (w 0x5641b640d981b2 0x5760ae836c82b3 0xdb20aac15506d9 0x1641b6406380c6)))))) (q (q (q (q (q (w 0x186030836c80b3 0xdb212fc2eb06d9 0x5841b6426385da 0x34e069836c82c3) (w 0xdb20a3c14706d9 0x37c1b640d581aa 0x5ae0a5816a81bf 0xdb20b4c14b02d1)) (q (w 0x61c1b6419d833a 0x6260c4836c830f 0xdb2135c38d06d9 0x40c1b6428787aa) (w 0x406080836c8207 0xdb20dfc1bf06d9 0x1241b641c7838e 0x4f609e836c8093))) (q (q (w 0xdb203ec07d06d9 0xd5c1b6429985b6 0xa761db836c8537 0xdb214fc33306d9) (w 0x36c1b642ab87fe 0x6e00d836c81b7 0x8c20adc15b06d9 0x4241b642318296)) (q (w 0x52e0a581cc8213 0xdb202dc05b06d9 0x23c1b640838106 0x6560ca836c811f) (w 0x77416b80e3070d 0x83c07880ef058e 0x8e14181310046 0xc5a008c05d0021)))) (q (q (q (w 0xa6a077c319044a 0x61a098c187069a 0x1da041c083013e 0x30c09d404b8096) (w 0x27e179831080ef 0xc2a0e6c22d0461 0xe8a09cc13903d6 0x562107c1cb05f2)) (q (w 0xfc2112c19d00be 0x5f40d342318642 0xbcc10d81b6858f 0xd40318094836f) (w 0x14610580508437 0x5720f0c1f703c1 0xb9c11542cb81be 0x7e41148026859b))) (q (q (w 0x8140008347066e 0xee41fe8053009e 0x764009829704fa 0x32a000c27d0416) (w 0x7d40c5402780aa 0x91c1cb404f83be 0x32e0b3836a80ab 0x59e0b080d302a9)) (q (w 0xf1a0c5c17d0529 0xf409b41df8722 0x97c0808108826f 0x4ec047837e8203) (w 0xaac06f837d02c6 0xddc0c780bb00c2 0x40406f82aa8213 0x1840b181090466))))) (q (q (q (q (w 0xc94081831481bf 0x8b4040800902b6 0x58c03080df018a 0x31403e800281bf) (w 0x56203ec22d02c6 0x100a080c25f0466 0x564131837d011e 0x4041bb8049038e)) (q (w 0x1f400180590292 0x2cc0c7816301be 0xb5c17281588093 0x1f606a836a80b3) (w 0x314116801500fd 0x58c024806f06e2 0x12603383aa802b 0x19e02f818f0555))) (q (q (w 0x19a019c0770065 0x1241ba40778012 0xdac00f80770066 0xce1d18372803f) (w 0xf6c01982cd0531 0xbdc00f806f002e 0x58c1344017802a 0x126105820c803f)) (q (w 0xc8c0a182b70499 0x96c103804907ae 0x8f400f80a30186 0x5600a801700be) (w 0x541bb825f0381 0x11c111401582c6 0x51c17a817300f2 0x57c0de838901ea)))) (q (q (q (w 0x2ec0338167019e 0x540b1805f031e 0x5e133836a802b 0x25200fc22d03fd) (w 0xc9c02a4047837e 0x15617781928093 0xef41c080630595 0xdac01281dd03a2)) (q (w 0x18e131818f032a 0xdcc03180530441 0xdbc141820b0762 0x18e17b83db0236) (w 0xdbc03182c506ed 0xa4c1e140638236 0xdbc1fb80a5075e 0x82c1e0825f033a))) (q (q (w 0x72c0cd40678506 0xf9c10481fd024e 0x3f40a7825102ee 0x14c10580a504b2) (w 0xb141b740538506 0x8ec11e805300df 0x8dc1ed8067046e 0x18c11a823d0476)) (q (w 0x14e1298075045e 0xabc19e8105067d 0xd2c0ec801303f6 0xb0c08982370476) (w 0x57a009c20b0592 0x2640508041006e 0x46400180290076 0xde02b80b9032e)))))))) (q (q (q (q (q (q (q (w 0xdcc08382e907ed 0x71400b804101f6 0x284044808b010a 0xa401d806b0716) (w 0x2e40b483eb0006 0x5e036803700ae 0x78c08e81d50039 0xf401c802903da)) (q (w 0x86c04980950006 0x15c00b819d00be 0x5e03682f10172 0x4dc049401d8056) (w 0xc018805d006a 0x2e400e8057002e 0x7605c83ea802f 0x42014c3210819))) (q (q (w 0x97c1124011805a 0xc611681388057 0x20a007c2e9001d 0x2ac09840358156) (w 0x10613f804e806f 0xdaa027c13f06d5 0x4d41b54057819e 0x18e146836a80bb)) (q (w 0xdaa033c28f06d5 0xbc1b5406b82c2 0x1de069836a805f 0xdaa03cc0e506d5) (w 0x35c1b5407f81a2 0x216079836a8107 0x382044c0eb01d1 0x3ac0b6408b81d6)))) (q (q (q (w 0x25607582908127 0x5a204cc0eb02d5 0x32c1c940ab81d6 0x7dc0c680fe8167) (w 0x19a05cc25704b6 0xb7413982770112 0x3ba044c3ef056e 0x552061c1ad057e)) (q (w 0x2b2030c06100ee 0x154181818903d6 0x15612f82ef0542 0x66203bc2130495) (w 0x78c15f80fb00fe 0x76c18b82d505ea 0x76a03fc265062a 0x7c01881e30352))) (q (q (w 0xc60608398803f 0x22413b80190455 0xfbc16e82b70612 0x85415282d08033) (w 0x6600c81d303c6 0xdc41ba805306c5 0x2b612a83108113 0x2e2060c1b1079d)) (q (w 0x5a05cc17d047a 0x78a062c35b048a 0xd8a04ec203013a 0x7241ee40a5814a) (w 0x136026814a819f 0xbc00140d186ee 0x17c05e810b0102 0x692017c165045a))))) (q (q (q (q (w 0xc8410082a30482 0x3ec0b8819e8103 0x12404082bb03c6 0x1261a781510402) (w 0xc8411881db03c5 0x34e120810c8103 0x65c05d804f07c9 0x2ce18f80cb0166)) (q (w 0x48c027805d03bd 0xe140f1405d837a 0xe8a058c0b10346 0x9c1a580010026) (w 0xdd41b883730752 0xb8c153400186de 0x9e403180008027 0xba409980c4804f))) (q (q (w 0xe741d3837705de 0xd8c1aa800104ca 0x61b7837506e2 0x4e1ce81d30025) (w 0x222000c0270001 0x9ba000c00100ea 0x89c1fc82d90322 0x8b40a2808300da)) (q (w 0x18c1ce800106c6 0x2f40e6402784ca 0x6ac0a981e28107 0xd3c0738401036e) (w 0xd9c0c58369063a 0x401383750106 0x1d416380d0804f 0x61b78001004e)))) (q (q (q (w 0xdc2007c00f07d9 0x9e0078377074e 0xdc41d483db043d 0xf341bb407585ee) (w 0x40138075056e 0x4033811106de 0xd8c05983768003 0xdc41ba80530002)) (q (w 0xce11e8032804f 0x6f402783910631 0x9d403c81830196 0x60c02e404f8176) (w 0x18c0d4804f057e 0x32c05d803304ca 0xdd41aa80890416 0x2441b880270002))) (q (q (w 0xc9400f40278002 0xe740d4807e803f 0xff41b9826500c6 0x9c00f8325080a) (w 0x75c00140018002 0x1640a38057010a 0xac14f829d00c2 0x40b2819d00be)) (q (w 0x3ec15f816e804f 0x1640a380570006 0xac14f829d00c2 0x9c0b2819d00be) (w 0x9e044800106ee 0x340f782b102a9 0x1f4131826d04de 0x59403a826500c6)))))) (q (q (q (q (q (w 0x9c000808905ee 0x98c1d2826c801b 0x78a013c26500fa 0x80418d8055013e) (w 0xf6c01380328057 0x19c015837706e2 0x36000800d056e 0xc7412f80e701a5)) (q (w 0x56c183829a804f 0x9c1bb404f81b2 0x642029c001001a 0xe740f781cf036e) (w 0x1f4131826d04de 0x4006826500c6 0xbe034802e80ab 0xce401080410655))) (q (q (w 0x83c1fe8005019a 0xbc1b182fd02fe 0xdcc11c82fb047e 0x9ec1b783a9066a) (w 0x14c006800100aa 0x140338110800b 0x1ac05b4005801a 0x6000800d000a)) (q (w 0x792002c2c506f1 0x26c10e8003011a 0x740e9803f054e 0x5341ad80c5002e) (w 0x9c415980ef0342 0x2ac09780a900da 0x361b8800106de 0x2ec122817b0301)))) (q (q (q (w 0x7cc18f8373023e 0x36000800d030a 0xdbc05c80c10659 0x4200bc37706e2) (w 0xec07d800301ba 0x1b419780a1007a 0x8c1ad81a900e2 0x5c05d8033019e)) (q (w 0x4006837706e2 0x3b408a82b4801b 0x222008c27107ce 0x1bc1bb400d801a) (w 0x360068374802f 0x3400f80ab000d 0x13400640078002 0xd8a00ec377000e))) (q (q (w 0xdba00fc17d034e 0x7400f8099016e 0x1e0038001001a 0xa9c04a82e701b5) (w 0xa6c0f181d30026 0x2a402f82f1021e 0x54061818904be 0x36000800706ee)) (q (w 0xa6c06c822f0701 0x6bc009c0930186 0x7600680070002 0x70c05f81f30025) (w 0x340038001003a 0x3400e8004801b 0x361ae800586ee 0x31c12781f10159))))) (q (q (q (q (w 0x4401b83730566 0x144105812b0282 0xd406180870762 0x5e41ad805f019e) (w 0x8f417b812f014e 0xca400a836f002a 0x41428007002a 0x224006800505ee)) (q (w 0xc1c0c3400586e2 0xb64173800902ba 0xc113807b05be 0x1a4116805f0216) (w 0x2d4002800700da 0x74c0dd4009800a 0x61c023400d857a 0x28401c803d0076))) (q (q (w 0xf7c0014011813a 0x44204830f01b2 0x13c001401184d6 0x9ac03280730096) (w 0x9740f482488027 0x85c0f140118022 0x4c008800d0492 0x99413180f106b6)) (q (w 0xa241b980e3018e 0x24c097808f068a 0x9c1bb828506de 0x9400281b7000e) (w 0x2600483630002 0x48c159840b0741 0xab41ac831705ea 0x24192818f0352)))) (q (q (q (w 0x40028285000e 0x161ba8005015e 0xdda003c0870069 0x684004c00507a2) (w 0x461b883a7001b 0xbec1b982930035 0x8f400282b70762 0x361b8800d0022)) (q (w 0x46002809106dd 0x79c180400d801a 0x96a009c23d07ba 0x56154825703c2) (w 0x14006832107a5 0xb4001400d8342 0x28405880450076 0xd6c036813d00b6))) (q (q (w 0x5f41b88305014a 0x6e40da80a30012 0x4400680050002 0xeec06483728007) (w 0x6d40ba80050636 0xddc143800d0002 0x2600180050812 0x2400dc1a906dd)) (q (w 0x7ac02140098006 0x3e401b824f012e 0x102402f8007006a 0xdc418280a506b6) (w 0x6e40da80a302fa 0x6c17b80050002 0xe001800d0012 0xdda003c02b06ed))))))) (q (q (q (q (w 0x140da81750092 0x55a004c003001a 0xbd41268093072a 0x84411a822d05c2) (w 0xae401483b50622 0x2040db81e30426 0x6d405181750732 0x400283210372)) (q (w 0xc00483bf035e 0xc4004c36f001a 0x1400183210102 0xc0d480088007) (w 0x8b403b82428007 0x52004c0050642 0xd041a880130366 0xec411e817901ee))) (q (q (w 0xdda006c129024a 0xd7a007c005001e 0xa8416882190192 0xc6c100809f03c6) (w 0xadc00181230002 0xc0968377000a 0xadc003800f0002 0x42003c017000a)) (q (w 0x40018007001a 0x361b880050582 0xc8415b81170031 0x461eb800f81f2) (w 0x24c0ab800b0115 0xbf413080bd02ea 0xb4414981f107c2 0x9dc0e981e3042a)))) (q (q (w 0xb741708391023a 0x3c10883170516 0xadc088811707de 0x1c00283210246) (w 0x340018001035e 0xd940e88120800f 0xe4408e800904ee 0xb740088281001e)) (w 0x4441f783170516 0xc840018123056e 0x3400280070002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076005 : (runProg 5 (evenMask 217) (s2076005,get4 s2076005 0) p2076005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h59 h60 h64 h79 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3945 u14 14) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u107 := (R (R (R Z4055 u27 27) u43 43) u91 91)
  have u115 := (R (R (R Z4058 u27 27) u51 51) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2076005 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1987 101),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z617,(R u36 Z2663 36),Z617,Z617⟩,⟨(R u21 Z1080 21),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1080 21),(R u21 Z1080 21)⟩,Z1527⟩,⟨⟨(R u36 Z150 36),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R u79 Z775 79) u111 111),Z2793,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u85 Z1170 85),(R u127 Z3298 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1553⟩,⟨⟨Z400,Z2358,Z400,Z400⟩,⟨(R u78 Z819 78),Z2859,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1222,Z3525,Z1222,Z1222⟩,Z1655⟩,⟨⟨Z499,(R Z2485 u111 111),Z499,Z499⟩,⟨(R Z932 u81 81),(R u121 Z2941 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1431,Z3914,Z1431,Z1431⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z2016 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u78 Z702 78),(R u60 (R u36 Z2667 36) 60),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u85 Z1109 85),Z3208,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1533⟩,⟨⟨Z172,(R (R (R u107 Z2221 107) u111 111) u123 123),Z172,Z172⟩,⟨(R u79 (R u78 Z804 78) 79),Z2797,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1193,(R Z3316 u124 124),Z1193,Z1193⟩,(R u127 (R u79 Z1589 79) 127)⟩,⟨⟨Z455,(R u78 Z2370 78),Z455,Z455⟩,⟨Z898,(R (R Z2885 u64 64) u184 184),Z898,Z898⟩,⟨(R u121 Z1271 121),Z3668,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z1712⟩,⟨⟨(R u107 Z542 107),(R (R Z2567 u58 58) u178 178),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z983 u81 81) u91 91),(R u121 Z2977 121),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R (R Z1442 u91 91) u124 124),Z3938,(R (R Z1442 u91 91) u124 124),(R (R Z1442 u91 91) u124 124)⟩,(R u101 Z1932 101)⟩⟩,⟨⟨⟨Z87,Z2031,Z87,Z87⟩,⟨(R u78 Z719 78),(R (R Z2699 u100 100) u124 124),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u21 Z1131 21),(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z1539⟩,⟨⟨Z184,(R u37 Z2278 37),Z184,Z184⟩,⟨(R u79 Z808 79),(R Z2803 u117 117),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1201,Z3325,Z1201,Z1201⟩,Z1609⟩,⟨⟨(R u42 Z474 42),(R (R (R Z2408 u15 15) u43 43) u63 63),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z922,Z2909,Z922,Z922⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3810,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩,Z1765⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z2592,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z3137 121),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u85 Z1487 85),(R (R Z4056 u27 27) u91 91),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 Z1939 101)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2053,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z771 79),Z2768,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u85 Z1157 85),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R u78 Z1543 78)⟩,⟨⟨(R u78 Z288 78),(R u42 Z2335 42),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u78 Z814 78),(R u127 Z2840 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1216,Z3488,Z1216,Z1216⟩,(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨⟨Z488,(R (R (R Z2460 u44 44) u64 64) u176 176),Z488,Z488⟩,⟨Z926,(R u121 Z2933 121),Z926,Z926⟩,⟨Z1337,Z3868,Z1337,Z1337⟩,(R (R (R u36 Z1839 36) u44 44) u164 164)⟩,⟨⟨Z612,Z2647,Z612,Z612⟩,⟨(R u85 Z1060 85),Z3178,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1504,Z4070,Z1504,Z1504⟩,(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1997 101),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u60 (R u36 Z2664 36) 60),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1103 85),Z3205,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u78 Z1529 78)⟩,⟨⟨(R u36 Z160 36),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z777,Z2794,Z777,Z777⟩,⟨Z1182,(R u127 Z3299 127),Z1182,Z1182⟩,(R u79 Z1582 79)⟩,⟨⟨Z403,(R u78 Z2359 78),Z403,Z403⟩,⟨Z820,(R (R Z2880 u64 64) u184 184),Z820,Z820⟩,⟨Z1223,Z3661,Z1223,Z1223⟩,Z1656⟩,⟨⟨(R u78 Z502 78),(R Z2486 u111 111),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z936,(R u121 Z2942 121),Z936,Z936⟩,⟨Z1432,(R (R Z3924 u27 27) u91 91),Z1432,Z1432⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u36 Z2028 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u78 Z703 78),(R u115 Z2674 115),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u85 Z1110 85),Z3209,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u78 Z1536 78)⟩,⟨⟨Z173,(R (R (R u107 Z2222 107) u111 111) u123 123),Z173,Z173⟩,⟨(R u79 (R u78 Z805 78) 79),Z2798,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1195,Z3319,Z1195,Z1195⟩,(R u127 (R u79 Z1595 79) 127)⟩,⟨⟨Z459,(R u78 Z2371 78),Z459,Z459⟩,⟨Z903,Z2889,Z903,Z903⟩,⟨Z1288,Z3670,Z1288,Z1288⟩,(R u42 (R u36 Z1726 36) 42)⟩,⟨⟨(R u79 Z543 79),Z2588,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z989,(R u121 Z2979 121),Z989,Z989⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z4018 u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,(R u101 Z1933 101)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2045,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u78 Z720 78),Z2753,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u21 Z1133 21),(R u127 (R Z3259 u123 123) 127),(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u78 Z1540 78)⟩,⟨⟨(R Z190 u100 100),(R Z2325 u111 111),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u79 Z809 79),Z2806,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1202,Z3327,Z1202,Z1202⟩,Z1620⟩,⟨⟨(R u42 Z475 42),Z2435,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z923,Z2910,Z923,Z923⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3817,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,(R u115 (R u107 Z1808 107) 115)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R u115 Z2641 115) u123 123),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1019,(R u127 (R u121 Z3143 121) 127),Z1019,Z1019⟩,⟨Z1496,(R (R Z4057 u27 27) u91 91),Z1496,Z1496⟩,(R u101 Z1941 101)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u121 (R u107 Z2102 107) 121),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u79 Z772 79) u111 111),(R Z2776 u53 53),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u85 Z1159 85),(R u127 Z3292 127),(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z1544⟩,⟨⟨(R u79 Z331 79),(R u42 Z2340 42),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u78 Z815 78),(R u127 Z2841 127),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1217,Z3495,Z1217,Z1217⟩,(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨⟨(R u78 Z491 78),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z927,(R u121 Z2934 121),Z927,Z927⟩,⟨Z1338,(R (R Z3902 u27 27) u91 91),Z1338,Z1338⟩,(R (R (R u36 Z1842 36) u44 44) u164 164)⟩,⟨⟨Z613,(R u60 Z2658 60),Z613,Z613⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1511,Z4071,Z1511,Z1511⟩,(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u101 Z2000 101),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u60 Z2665 60),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1104 85),Z3206,(R u85 Z1104 85),(R u85 Z1104 85)⟩,Z1530⟩,⟨⟨(R u36 Z161 36),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z796,Z2795,Z796,Z796⟩,⟨Z1187,(R u127 Z3300 127),Z1187,Z1187⟩,(R u127 Z1583 127)⟩,⟨⟨Z405,(R u78 Z2365 78),Z405,Z405⟩,⟨Z822,(R (R Z2881 u64 64) u184 184),Z822,Z822⟩,⟨Z1224,Z3663,Z1224,Z1224⟩,Z1657⟩,⟨⟨Z512,(R u121 (R u115 Z2516 115) 121),Z512,Z512⟩,⟨(R u115 Z969 115),(R u121 Z2943 121),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨Z1434,Z3925,Z1434,Z1434⟩,(R u37 Z1908 37)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u36 Z2029 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u78 Z704 78),(R u115 Z2677 115),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u85 Z1111 85),Z3210,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1537⟩,⟨⟨Z178,(R u107 Z2256 107),Z178,Z178⟩,⟨(R u79 (R u78 Z806 78) 79),Z2799,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1199,Z3321,Z1199,Z1199⟩,(R u127 (R u79 Z1599 79) 127)⟩,⟨⟨(R u42 Z463 42),(R u78 Z2375 78),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R Z904 u17 17),Z2906,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z3752,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩,Z1757⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z2589,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2981 121),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R Z1445 u91 91) u124 124),(R (R Z4034 u27 27) u91 91),(R (R Z1445 u91 91) u124 124),(R (R Z1445 u91 91) u124 124)⟩,(R u101 Z1936 101)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2051,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u78 Z723 78),Z2764,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u21 Z1142 21),(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z1541⟩,⟨⟨(R u78 Z284 78),Z2329,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u79 Z810 79),(R (R (R Z2832 u51 51) u53 53) u63 63),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1213,Z3328,Z1213,Z1213⟩,(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨⟨(R u42 Z479 42),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z924,(R u121 Z2931 121),Z924,Z924⟩,⟨Z1335,Z3825,Z1335,Z1335⟩,(R u107 Z1809 107)⟩,⟨⟨Z565,(R (R u115 Z2642 115) u123 123),Z565,Z565⟩,⟨Z1027,(R u127 (R u121 Z3144 121) 127),Z1027,Z1027⟩,⟨Z1500,(R (R Z4061 u27 27) u91 91),Z1500,Z1500⟩,(R u37 Z1959 37)⟩⟩,⟨⟨⟨Z139,(R u121 (R u107 Z2106 107) 121),Z139,Z139⟩,⟨(R (R u79 Z773 79) u111 111),(R Z2778 u53 53),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u85 Z1166 85),(R u127 Z3293 127),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u78 Z1545 78)⟩,⟨⟨(R u79 Z334 79),(R u42 Z2341 42),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u78 Z816 78),(R u127 (R u115 Z2849 115) 127),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1218,Z3517,Z1218,Z1218⟩,Z1653⟩,⟨⟨(R u78 Z496 78),Z2473,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z928,(R u121 Z2939 121),Z928,Z928⟩,⟨Z1339,Z3903,Z1339,Z1339⟩,(R (R (R u36 Z1843 36) u44 44) u164 164)⟩,⟨⟨Z614,(R u36 Z2659 36),Z614,Z614⟩,⟨(R u21 Z1077 21),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1513,Z4133,Z1513,Z1513⟩,(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z2011,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z2666 36),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1106 85),Z3207,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u78 Z1532 78)⟩,⟨⟨Z162,(R (R (R u107 Z2219 107) u111 111) u123 123),Z162,Z162⟩,⟨Z797,Z2796,Z797,Z797⟩,⟨Z1191,Z3304,Z1191,Z1191⟩,(R u127 Z1588 127)⟩,⟨⟨(R u65 Z443 65),Z2369,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z883,(R (R Z2884 u64 64) u184 184),Z883,Z883⟩,⟨(R u121 Z1268 121),Z3665,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z1658⟩,⟨⟨(R u79 Z539 79),(R (R (R Z2565 u49 49) u58 58) u178 178),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u115 Z972 115),(R u121 Z2944 121),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1437,Z3932,Z1437,Z1437⟩,(R u37 Z1911 37)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u36 Z2030 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u78 Z718 78),(R u115 Z2680 115),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u85 Z1112 85),(R u127 Z3246 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u78 Z1538 78)⟩,⟨⟨Z181,(R (R (R Z2275 u100 100) u106 106) u124 124),Z181,Z181⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z2802 u117 117),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1200,Z3322,Z1200,Z1200⟩,Z1606⟩,⟨⟨(R u42 Z469 42),(R Z2376 u106 106),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z920,Z2908,Z920,Z920⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z3756,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩,(R (R (R Z1760 u97 97) u100 100) u106 106)⟩,⟨⟨(R u107 Z547 107),Z2591,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u127 (R u121 Z3132 121) 127),(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u85 Z1475 85),(R (R Z4050 u27 27) u91 91),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u101 Z1937 101)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2052,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z764 79),Z2765,(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u85 Z1156 85),(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,(R u78 Z1542 78)⟩,⟨⟨(R u78 Z287 78),(R u42 Z2330 42),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u79 Z813 79),(R u127 (R u115 Z2837 115) 127),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1214,Z3352,Z1214,Z1214⟩,(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨⟨(R u78 Z486 78),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z925,(R u121 Z2932 121),Z925,Z925⟩,⟨Z1336,Z3866,Z1336,Z1336⟩,(R u115 (R u107 Z1811 107) 115)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R u115 Z2646 115) u123 123),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3158,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1501,(R (R Z4063 u27 27) u91 91),Z1501,Z1501⟩,(R u37 Z1960 37)⟩⟩,⟨⟨⟨Z141,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z141,Z141⟩,⟨(R (R u79 Z774 79) u111 111),Z2790,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u85 Z1169 85),(R u127 Z3294 127),(R u85 Z1169 85),(R u85 Z1169 85)⟩,(R u78 Z1546 78)⟩,⟨⟨(R u79 Z335 79),(R u42 Z2346 42),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u78 Z817 78),(R u127 (R u115 Z2850 115) 127),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1219,Z3524,Z1219,Z1219⟩,Z1654⟩,⟨⟨(R u78 Z497 78),(R Z2484 u111 111),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z929,(R u121 Z2940 121),Z929,Z929⟩,⟨Z1340,Z3910,Z1340,Z1340⟩,(R (R (R u36 Z1844 36) u44 44) u164 164)⟩,⟨⟨Z616,(R u60 (R u36 Z2661 36) 60),Z616,Z616⟩,⟨(R u21 Z1078 21),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨Z1515,Z4137,Z1515,Z1515⟩,(R u101 Z1985 101)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076005 ok2076005)
