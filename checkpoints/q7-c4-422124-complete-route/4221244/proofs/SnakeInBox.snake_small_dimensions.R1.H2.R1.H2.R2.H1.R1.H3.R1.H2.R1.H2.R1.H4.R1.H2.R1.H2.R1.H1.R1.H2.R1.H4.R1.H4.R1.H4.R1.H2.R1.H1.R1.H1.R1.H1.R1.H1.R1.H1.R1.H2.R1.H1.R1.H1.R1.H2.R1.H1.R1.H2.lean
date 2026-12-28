import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2060365 : Store4 := (node (node (node (node (node (lf 57349) (lf 68723570860085) (lf 1071983720075411622) (lf 11275567144)) (node (lf 46732801122323) (lf 1026932878448541828) (lf 508967238281003056) (lf 1597526)) (node (lf 1368103) (lf 14966972615) (lf 141304224555201) (lf 1368103)) (node (lf 62126769446959) (lf 123709890977949) (lf 3195211) (lf 62126769446959))) (node (node (lf 11074117765) (lf 139101174472885) (lf 7584161865) (lf 13422362659)) (node (lf 6936696433977169445004) (lf 44535120453701) (lf 2007219) (lf 13422649416)) (node (lf 468396903785332744) (lf 62128917192721) (lf 3211535) (lf 468396903785332744)) (node (lf 97318390276241) (lf 1827035) (lf 3342687) (lf 97318390276241))) (node (node (lf 40133852209157) (lf 35738289143840) (lf 2056427) (lf 123156577386536)) (node (lf 15100813469) (lf 745539) (lf 13946297033705294348346) (lf 917590)) (node (lf 3288703013) (lf 5839151123) (lf 3195179) (lf 3288703013)) (node (lf 33538661834773) (lf 9445746396616225063072) (lf 3219847) (lf 33538661834773))) (node (node (lf 112710479093893) (lf 1859779) (lf 1957999) (lf 138550545711156)) (node (lf 55528894308389) (lf 14832738501) (lf 141304224653501) (lf 16913358972)) (node (lf 7449485359) (lf 6376087635) (lf 3326269) (lf 7449485359)) (node (lf 12953526453) (lf 9003056068993060733092) (lf 11274616856) (lf 12953526453)))) (node (node (node (lf 9518817198302440767492) (lf 68723570810925) (lf 57731273498697) (lf 1278036)) (node (lf 46732801122309) (lf 56630687899719) (lf 508966138500743216) (lf 15302418532)) (node (lf 10846892702916925472774) (lf 16040714383) (lf 3195139) (lf 10846892702916925472774)) (node (lf 62126769446957) (lf 139103322218653) (lf 3342667) (lf 62126769446957))) (node (node (lf 13221798021) (lf 103915996946589) (lf 128108608659657) (lf 15301640227)) (node (lf 1319067) (lf 468414498119122952) (lf 1859763) (lf 15033172052)) (node (lf 128104984289447) (lf 114912858284177) (lf 3326241) (lf 128104984289447)) (node (lf 797232803100295312) (lf 53332690051105) (lf 3178861) (lf 797232803100295312))) (node (node (lf 40134926082057) (lf 1153027620096901296) (lf 62129722662957) (lf 11275206696)) (node (lf 106113677893777) (lf 1794253) (lf 2056411) (lf 15033262176)) (node (lf 7315234853) (lf 50583239802900) (lf 3326251) (lf 7315234853)) (node (lf 32988906012692) (lf 1876069) (lf 9663963152) (lf 32988906012692))) (node (node (lf 13892722831) (lf 55531042054213) (lf 13503521126143666995278) (lf 12885590080)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 9445872513899808129212) (lf 88253503491431971867082756)) (node (lf 4058562945784431820814) (lf 9224371956933029675162) (lf 3350935) (lf 4058562945784431820814)) (node (lf 105565532881064) (lf 56631493189671) (lf 1597464) (lf 105565532881064)))) (node (node (node (lf 2483101701) (lf 106115557187765) (lf 7047274569) (lf 15436316774)) (node (lf 18143619751945) (lf 56630687883271) (lf 1007699) (lf 1597552)) (node (lf 15503532199) (lf 62127843434569) (lf 3293443) (lf 15503532199)) (node (lf 62126769446929) (lf 53332690001999) (lf 3178845) (lf 62126769446929))) (node (node (lf 4764852231) (lf 9298023808194401697964) (lf 128108541542568) (lf 16912449571)) (node (lf 1318945) (lf 128107668971721) (lf 16980549813) (lf 1925204)) (node (lf 483373) (lf 123709085556881) (lf 3260709) (lf 483373)) (node (lf 3959857203) (lf 53332622934048) (lf 3342701) (lf 3959857203))) (node (node (lf 110510650499205) (lf 1597507) (lf 68726792429613) (lf 109963242962996)) (node (lf 303139) (lf 5436448837) (lf 68727732019293) (lf 15301697636)) (node (lf 11611185293) (lf 51682885648454) (lf 3162419) (lf 11611185293)) (node (lf 6936804533563976614036) (lf 59930162274341) (lf 9664380944) (lf 6936804533563976614036))) (node (node (lf 7674638247921714299016) (lf 97926090784102505085681668) (lf 16040911023) (lf 126456722931776)) (node (lf 125905692598437) (lf 7449747535) (lf 140754267521246) (lf 125905692598437)) (node (lf 11745419407) (lf 68725718605909) (lf 3293509) (lf 11745419407)) (node (lf 8254890043) (lf 4353900032388126785574) (lf 15033171992) (lf 8254890043)))) (node (node (node (lf 4630683653) (lf 139100906021045) (lf 62129454227497) (lf 11274616867)) (node (lf 17593863929864) (lf 113263121064130) (lf 679987) (lf 13422477384)) (node (lf 26940786663461) (lf 62128917192781) (lf 3211529) (lf 26940786663461)) (node (lf 106114751783081) (lf 15101321435) (lf 3211615) (lf 106114751783081))) (node (node (lf 22541666164743) (lf 1581121) (lf 876643) (lf 13087604776)) (node (lf 53330676293649) (lf 8560262142083443769480) (lf 7986798679) (lf 15301640278)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 3227943) (lf 10994736881380318609442)) (node (lf 1482931) (lf 8302034753247350751392) (lf 3309935) (lf 1482931))) (node (node (lf 86321394720901) (lf 811075) (lf 139104127590605) (lf 125356405981236)) (node (lf 1351717) (lf 7315497029) (lf 68727664902204) (lf 15435956326)) (node (lf 8707709976289488437388) (lf 1835225) (lf 3326259) (lf 8707709976289488437388)) (node (lf 9002857884217955877012) (lf 486445941139210276) (lf 9664593936) (lf 9002857884217955877012))) (node (node (lf 3422724115) (lf 112713432342661) (lf 62129856946225) (lf 13423370312)) (node (lf 99517413499013) (lf 6375989263) (lf 16779165918) (lf 99517413499013)) (node (lf 1450033) (lf 68725718556749) (lf 3227975) (lf 1450033)) (node (lf 1126003273486450842) (lf 128108608413863) (lf 1925144) (lf 1126003273486450842))))) (node (node (node (node (lf 155653) (lf 35738221977645) (lf 1908841) (lf 12080873524)) (node (lf 29138736029701) (lf 1630279) (lf 4169459615997977296944) (lf 15033172035)) (node (lf 25841275035655) (lf 16040714439) (lf 141304157438144) (lf 25841275035655)) (node (lf 35737416605737) (lf 139103053766813) (lf 3244363) (lf 35737416605737))) (node (node (lf 13221601413) (lf 106115557073053) (lf 7584161833) (lf 688163)) (node (lf 8117288054694580748428) (lf 40136939708425) (lf 2056419) (lf 13422690376)) (node (lf 468400752277372936) (lf 101553310987325458780586000) (lf 3178773) (lf 468400752277372936)) (node (lf 106114751766673) (lf 1827023) (lf 3162467) (lf 106114751766673))) (node (node (lf 22541666230281) (lf 35738289045536) (lf 1941613) (lf 125355600674856)) (node (lf 12953329809) (lf 12175328519692063703106) (lf 2072827) (lf 16912449622)) (node (lf 4094042157) (lf 14631461058) (lf 3244331) (lf 4094042157)) (node (lf 29140480991253) (lf 6913040483) (lf 3309947) (lf 29140480991253))) (node (node (lf 112711552966797) (lf 1613893) (lf 62129856897103) (lf 12885450816)) (node (lf 55528088969221) (lf 15906480325) (lf 139104127525053) (lf 16912449648)) (node (lf 4228243495) (lf 8255168603) (lf 3211583) (lf 4228243495)) (node (lf 12416622761) (lf 9003074083391570215076) (lf 12080021528) (lf 12416622761)))) (node (node (node (lf 1597573) (lf 11658630518499585720364) (lf 7584161895) (lf 1278038)) (node (lf 10182836929063844724740) (lf 47833655336967) (lf 1007735) (lf 15436636262)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 3227907) (lf 10847144907794593103878)) (node (lf 35737416572945) (lf 139103053652125) (lf 3178833) (lf 35737416572945))) (node (node (lf 7231862348606289805445) (lf 139100905971885) (lf 128108608659625) (lf 15435874339)) (node (lf 1319055) (lf 468418346611163144) (lf 1728691) (lf 15301640276)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 3178789) (lf 8560118009301034123400)) (node (lf 864788446912512144) (lf 53332689952801) (lf 3244397) (lf 864788446912512144))) (node (node (lf 79791760533807327459983364) (lf 1153027620096901280) (lf 68727060930637) (lf 138549740404776)) (node (lf 123705863938193) (lf 1695939) (lf 2056379) (lf 15033303136)) (node (lf 7315365933) (lf 46734747664404) (lf 3211569) (lf 7315365933)) (node (lf 29140413874196) (lf 59930162520133) (lf 92368640737296) (lf 29140413874196))) (node (node (lf 13892968591) (lf 46734143692805) (lf 13503521126143666798638) (lf 12885606464)) (node (lf 88255274378863047984037892) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 88255274378863047984037892)) (node (lf 11879702695) (lf 1810525) (lf 3178821) (lf 11879702695)) (node (lf 1531963) (lf 61029808136231) (lf 13422362648) (lf 1531963)))) (node (node (node (lf 4630585349) (lf 106115557187741) (lf 7047274537) (lf 1278059)) (node (lf 2147688468) (lf 98530627489893313900199942) (lf 1007667) (lf 16912449603)) (node (lf 15503581351) (lf 62128917192783) (lf 3326211) (lf 15503581351)) (node (lf 91880723694654925561987088) (lf 1576312652513886286) (lf 3277149) (lf 91880723694654925561987088))) (node (node (lf 4765048839) (lf 174826644299834) (lf 128108541313192) (lf 98967321215016)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 16443547829) (lf 917588)) (node (lf 876589) (lf 123709085524113) (lf 3309861) (lf 876589)) (node (lf 3557187603) (lf 53332622835744) (lf 3211631) (lf 3557187603))) (node (node (lf 110512261111941) (lf 565315) (lf 110016382146554406048989228) (lf 12080283700)) (node (lf 319523) (lf 6241787981) (lf 68727731888189) (lf 15301738596)) (node (lf 15906218149) (lf 64877494984786) (lf 3227955) (lf 15906218149)) (node (lf 9002857885867424759972) (lf 486445941139456068) (lf 125353990062096) (lf 9002857885867424759972))) (node (node (lf 7674638256168252850316) (lf 97926681079912863791333380) (lf 131407143362735) (lf 12885778496)) (node (lf 99517145063557) (lf 6375989319) (lf 17181917422) (lf 99517145063557)) (node (lf 16040452263) (lf 53332555767885) (lf 3342661) (lf 16040452263)) (node (lf 4228341811) (lf 4353927054535982366758) (lf 15301640216) (lf 4228341811)))) (node (node (node (lf 4630814725) (lf 139100906021021) (lf 7047258185) (lf 12080021539)) (node (lf 12550643867) (lf 126457260597442) (lf 549504032302579762) (lf 123158724870216)) (node (lf 22542605918217) (lf 53331750395921) (lf 3227913) (lf 22542605918217)) (node (lf 97318524493969) (lf 15101321423) (lf 3277151) (lf 97318524493969))) (node (node (lf 40133852209159) (lf 35738356260897) (lf 1007723) (lf 109962437656616)) (node (lf 1297089473536073744) (lf 647245) (lf 2056315) (lf 15435874390)) (node (lf 1433773) (lf 6107603027) (lf 3309863) (lf 1433773)) (node (lf 12550840499) (lf 9445746397716005191840) (lf 3342703) (lf 12550840499))) (node (node (lf 95118293082253) (lf 1614019) (lf 139104127590573) (lf 126455917625396)) (node (lf 29140078370853) (lf 7315628109) (lf 68727664771132) (lf 138553901154406)) (node (lf 1433647) (lf 1777864) (lf 3178813) (lf 1433647)) (node (lf 9002857885867424645268) (lf 9003074085041039229124) (lf 138548129792016) (lf 9002857885867424645268))) (node (node (lf 1220629) (lf 125907571875973) (lf 62129856716849) (lf 688195)) (node (lf 125906229502117) (lf 14027448519) (lf 17249050849) (lf 125906229502117)) (node (lf 35737416622121) (lf 12839492374438441861196) (lf 3260743) (lf 35737416622121)) (node (lf 1548349) (lf 1071984270166999238) (lf 917528) (lf 1548349))))) (node (node (node (node (lf 548869) (lf 68723839311925) (lf 62129454243941) (lf 12886179904)) (node (lf 46730922074117) (lf 47834058006599) (lf 508967238280806448) (lf 15033983072)) (node (lf 56628003282983) (lf 13893165199) (lf 3162371) (lf 56628003282983)) (node (lf 26941055115281) (lf 139103322218701) (lf 3260747) (lf 26941055115281))) (node (node (lf 11074183301) (lf 139101174472877) (lf 62129453998121) (lf 704547)) (node (lf 8117414157133615939732) (lf 57729259986953) (lf 2056403) (lf 138551887888456)) (node (lf 468400752277356552) (lf 101553901350691461298487312) (lf 3227925) (lf 468400752277356552)) (node (lf 106114751733905) (lf 1843297) (lf 3309923) (lf 106114751733905))) (node (node (lf 40133852274697) (lf 35738154827808) (lf 68727060930661) (lf 126455112319016)) (node (lf 15100813457) (lf 1695949) (lf 16980599003) (lf 125359358771296)) (node (lf 7315267629) (lf 51132995510293) (lf 3260715) (lf 7315267629)) (node (lf 33538661720085) (lf 106993846205060452603936802) (lf 3342715) (lf 33538661720085))) (node (node (lf 1216014783430647814) (lf 46734412161093) (lf 62129856897071) (lf 13087801408)) (node (lf 55528894341157) (lf 13758931085) (lf 9445872513900345131196) (lf 55528894341157)) (node (lf 7449468967) (lf 14967087323) (lf 3277119) (lf 7449468967)) (node (lf 12953526441) (lf 9003074085041038983332) (lf 12885426200) (lf 12953526441)))) (node (node (node (lf 1589380) (lf 11658900736126696767532) (lf 62129454243913) (lf 15033663584)) (node (lf 99516339626117) (lf 56630687948871) (lf 974931) (lf 1597547)) (node (lf 11745435815) (lf 1712209) (lf 3252619) (lf 11745435815)) (node (lf 62126769446953) (lf 1826911) (lf 3211601) (lf 62126769446953))) (node (node (lf 2617319431) (lf 139100905971869) (lf 128108608430249) (lf 1925155)) (node (lf 1269903) (lf 468418346611146760) (lf 1126034062429536434) (lf 15435874388)) (node (lf 8560118009301034107016) (lf 123709085556937) (lf 3195173) (lf 8560118009301034107016)) (node (lf 864788446778294416) (lf 53332555735073) (lf 3260781) (lf 864788446778294416))) (node (node (lf 79791760605864921497911300) (lf 1153027620096835744) (lf 68727060930605) (lf 105565196386356)) (node (lf 123708011454621) (lf 1794243) (lf 16846119099) (lf 138553498501216)) (node (lf 12685025453) (lf 50583239688212) (lf 3244337) (lf 12685025453)) (node (lf 32988905898004) (lf 55531981545509) (lf 98965710602256) (lf 32988905898004))) (node (node (lf 2951623176328392572936) (lf 55531042086981) (lf 13503516619794991923246) (lf 123158187999296)) (node (lf 88255274414894044026257412) (lf 5436465223) (lf 9445872510601273245884) (lf 88255274414894044026257412)) (node (lf 11879702671) (lf 53332555817045) (lf 3227973) (lf 11879702671)) (node (lf 4228358203) (lf 4353927054535982596166) (lf 688152) (lf 4228358203)))) (node (node (node (lf 4630618117) (lf 139101174472891) (lf 7584161893) (lf 1278064)) (node (lf 1677885448) (lf 98531217785703672605851654) (lf 811091) (lf 16913031292)) (node (lf 126455515512999) (lf 53331750412305) (lf 3350935) (lf 126455515512999)) (node (lf 91882494582086001678942224) (lf 1576312102422495310) (lf 3342685) (lf 91882494582086001678942224))) (node (node (lf 1122313) (lf 174826644299822) (lf 893035) (lf 105564391079976)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 974951) (lf 16912449620)) (node (lf 483375) (lf 941365585509941392) (lf 3326245) (lf 483375)) (node (lf 3959840787) (lf 53332488618016) (lf 3244399) (lf 3959840787))) (node (node (lf 110512261177481) (lf 581699) (lf 110016824881924623630434348) (lf 12080300084)) (node (lf 417827) (lf 7315529805) (lf 68726792364093) (lf 138553766936676)) (node (lf 15906349229) (lf 64877025181766) (lf 3277107) (lf 15906349229)) (node (lf 9002857885867424759956) (lf 486445941139456036) (lf 126453501706256) (lf 9002857885867424759956))) (node (node (lf 7674638256168252850312) (lf 97926681115943859833552900) (lf 16040714415) (lf 12885819456)) (node (lf 125906229469349) (lf 7449731143) (lf 17181917406) (lf 125906229469349)) (node (lf 16040452239) (lf 68725987057749) (lf 3162439) (lf 16040452239)) (node (lf 8254906427) (lf 131407277777095) (lf 15435874328) (lf 8254906427)))) (node (node (node (lf 11074084997) (lf 106115557138605) (lf 7047258153) (lf 12885426211)) (node (lf 14698127515) (lf 126457663250626) (lf 2056437) (lf 125357748158536)) (node (lf 26940786647049) (lf 62128917192777) (lf 3293449) (lf 26940786647049)) (node (lf 106114751783057) (lf 15101321423) (lf 3293535) (lf 106114751783057))) (node (node (lf 40134925950983) (lf 35738221944865) (lf 1941739) (lf 11274977320)) (node (lf 10805813393) (lf 745549) (lf 8389615707) (lf 876630)) (node (lf 128655344124076) (lf 5704933395) (lf 3326247) (lf 128655344124076)) (node (lf 1532083) (lf 9445746397716005126304) (lf 3252619) (lf 1532083))) (node (node (lf 112710479126669) (lf 1630403) (lf 1067481769849749676) (lf 12080472116)) (node (lf 55528357437477) (lf 14027432133) (lf 563017030879117372) (lf 917611)) (node (lf 3288719399) (lf 1794139) (lf 3244349) (lf 3288719399)) (node (lf 1515687) (lf 9003074085041039229092) (lf 1277976) (lf 1515687))) (node (node (lf 29138736029715) (lf 125907840311429) (lf 62129722499121) (lf 1597524)) (node (lf 125906229436549) (lf 14966989007) (lf 17249050817) (lf 125906229436549)) (node (lf 26941189333009) (lf 12839492372788973043788) (lf 3342663) (lf 26941189333009)) (node (lf 35738222026805) (lf 1071984270166999206) (lf 16912449560) (lf 35738222026805))))) (node (node (node (node (lf 155655) (lf 68723839311917) (lf 7047274597) (lf 1278019)) (node (lf 46732801155093) (lf 56630151028807) (lf 508967238012370992) (lf 15301640259)) (node (lf 56627600613383) (lf 16040845519) (lf 3187075) (lf 56627600613383)) (node (lf 62125695672361) (lf 123709890863261) (lf 3293515) (lf 62125695672361))) (node (node (lf 13221666949) (lf 139101174472861) (lf 7047028777) (lf 15033172003)) (node (lf 8117414157133615890572) (lf 468418346611163204) (lf 2056371) (lf 704596)) (node (lf 128104447402149) (lf 123709085573321) (lf 3293461) (lf 128104447402149)) (node (lf 864788446912544936) (lf 53332690051153) (lf 3342691) (lf 864788446912544936))) (node (node (lf 40134926016521) (lf 869298094524989600) (lf 62129722662989) (lf 11275165736)) (node (lf 15101075617) (lf 1679555) (lf 16980598971) (lf 126458870415456)) (node (lf 4094009381) (lf 50583239802948) (lf 3309867) (lf 4094009381)) (node (lf 32988906012708) (lf 15504023779) (lf 9663873040) (lf 32988906012708))) (node (node (lf 11745239183) (lf 55530505183301) (lf 62129856700463) (lf 109964048269376)) (node (lf 55528894275589) (lf 15906611405) (lf 9445872513900345000124) (lf 55528894275589)) (node (lf 7449600047) (lf 14698569883) (lf 3326271) (lf 7449600047)) (node (lf 106115288703145) (lf 1892455) (lf 548888) (lf 106115288703145)))) (node (node (node (lf 1409359877) (lf 11658900734477227950124) (lf 62129454243881) (lf 15302099044)) (node (lf 12080873621) (lf 56630151012359) (lf 1007715) (lf 917571)) (node (lf 127005338443943) (lf 53331750412361) (lf 3260675) (lf 127005338443943)) (node (lf 62125695639569) (lf 53332690034775) (lf 3244369) (lf 62125695639569))) (node (node (lf 4764803079) (lf 139100905906333) (lf 128108474212521) (lf 917539)) (node (lf 122056529363086) (lf 128107668906181) (lf 16980549861) (lf 876628)) (node (lf 385069) (lf 114912724066449) (lf 3227941) (lf 385069)) (node (lf 1466419) (lf 53332622934096) (lf 3309933) (lf 1466419))) (node (node (lf 92918464454789) (lf 1153027619828400288) (lf 68726792429645) (lf 12080144436)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 2072701) (lf 126459138850916)) (node (lf 12684992677) (lf 531476438915366982) (lf 3309873) (lf 12684992677)) (node (lf 103916265447589) (lf 57731139018789) (lf 9664364560) (lf 103916265447589))) (node (node (lf 7674566190327676371080) (lf 55531042021381) (lf 16040911055) (lf 125357211287616)) (node (lf 99517413531813) (lf 6376005711) (lf 17249034479) (lf 99517413531813)) (node (lf 16040468655) (lf 68725987057755) (lf 3260741) (lf 16040468655)) (node (lf 4094124083) (lf 4353927054535982596134) (lf 704536) (lf 4094124083)))) (node (node (node (lf 2483200005) (lf 103916399665309) (lf 62129454227529) (lf 16912711804)) (node (lf 2147688456) (lf 127007486189767) (lf 811059) (lf 13422461000)) (node (lf 1384489) (lf 62127843418185) (lf 3178761) (lf 1384489)) (node (lf 91882494649641645491191824) (lf 15101321435) (lf 3162463) (lf 91882494649641645491191824))) (node (node (lf 13745036271623) (lf 174826577149998) (lf 909419) (lf 11274838056)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 974935) (lf 15033172054)) (node (lf 876603) (lf 1728595) (lf 3211559) (lf 876603)) (node (lf 11289668610479358230546) (lf 141302345474265) (lf 3285391) (lf 11289668610479358230546))) (node (node (lf 109962438246537) (lf 680003) (lf 110016824868412175078228012) (lf 123157382692916)) (node (lf 811043) (lf 6241755205) (lf 68727664902236) (lf 15435915366)) (node (lf 15906218125) (lf 64877494984774) (lf 3309875) (lf 15906218125)) (node (lf 9002839869819446395028) (lf 468429893160960036) (lf 9664552976) (lf 9002839869819446395028))) (node (node (lf 7674638256168252833928) (lf 125907840344261) (lf 1076488969238724782) (lf 138551351017536)) (node (lf 125905424130181) (lf 7449862223) (lf 17181819102) (lf 125905424130181)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 3211591) (lf 1071953480082833550)) (node (lf 12685107355) (lf 131407277777063) (lf 876568) (lf 12685107355)))) (node (node (node (lf 13221568645) (lf 106115557138589) (lf 57731139051561) (lf 1597475)) (node (lf 120409073885339) (lf 1646665) (lf 2007267) (lf 126457259802696)) (node (lf 468400752277372964) (lf 62127843385361) (lf 3326217) (lf 468400752277372964)) (node (lf 106114751766697) (lf 1843423) (lf 3318163) (lf 106114751766697))) (node (node (lf 22541666164741) (lf 35738289143856) (lf 1958123) (lf 11274993704)) (node (lf 12953329821) (lf 745551) (lf 8389615675) (lf 1925206)) (node (lf 1417261) (lf 6107619411) (lf 3162411) (lf 1417261)) (node (lf 1482805) (lf 9445746397715736690848) (lf 3187075) (lf 1482805))) (node (node (lf 95118293049477) (lf 1728707) (lf 1135037413930401964) (lf 12080513076)) (node (lf 29139809902597) (lf 14832771277) (lf 68726725247036) (lf 16912449643)) (node (lf 4228259887) (lf 6376104027) (lf 3277117) (lf 4228259887)) (node (lf 12349489318) (lf 8707908163813707907236) (lf 286744) (lf 12349489318))) (node (node (lf 46730922074131) (lf 918844288368394372) (lf 508967238281003088) (lf 704579)) (node (lf 1026915284316102788) (lf 16040730831) (lf 17248821441) (lf 1026915284316102788)) (node (lf 62125695688745) (lf 139103322218715) (lf 3162443) (lf 62125695688745)) (node (lf 68723839311931) (lf 1044962122311188646) (lf 1277987) (lf 68723839311931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a260c43b0981 0x76a372c28d0722 0x8a40e8c1d10942 0x7420edc08d01f2) (w 0xd4a373c08d01e6 0x12441a346e98672 0x10b415b46eb89ae 0x1bbe27f83c08ddb)) (q (w 0xd461ab848d06a1 0xd5e276849d09d1 0xf92246c0870391 0xff21efc3df093e) (w 0xce41a443e58952 0x1b340638676893f 0x13b61e183ec89d3 0x1bc626184fd09cd))) (q (q (w 0x1484379c5c10b01 0x1400080650586 0x1962db85ac800b 0x1bc2290c4c309cd) (w 0x12c437845ad8442 0x13fc1dd46f58442 0x121a37bc0c7073e 0x7942f246f98816)) (q (w 0x4441ff46fb8bc2 0x1bfe26184e48dfb 0x4f2290c4fb0a41 0x110c2754701833e) (w 0x54c09e470386d6 0x151c2cf85868e0b 0x1522383c1390586 0xd2a2a4c1390a2a)))) (q (q (q (w 0x10542f947098672 0x8b40ea470b8bf6 0x1c3e22183568e1b 0x4e2388c4990695) (w 0x127427a45478a8e 0x6e4258870c8e27 0x1c560b582468e1b 0x13c238bc1910489)) (q (w 0x16f428547198986 0x1c7600485430e37 0xf6c1f0815308bd 0x864115813c8e3f) (w 0x2438d85828e43 0x16f42c1471b8586 0x1c9622c83da8e47 0x86e10d822f0279))) (q (q (w 0x144a117c02502b1 0x12541e945138a2a 0x12b2393c3470a2b 0x38408f4729837a) (w 0x234386472b8832 0x38420f83d68e5b 0x1cc618e83b48e5f 0x912399c4cb0279)) (q (w 0x113426c4735840a 0x1ce605f824e8e6f 0xd1a39dc3210765 0x142c004473d84d2) (w 0x5ac124450b8a1a 0x72c24c83488a1b 0x1d0602180968e7f 0x194632882690cb1))))) (q (q (q (q (w 0x135a3a1c20509b5 0x6e40e9474585b2 0x1d2622286488e8f 0x1d2e18e84250555) (w 0x1c7409c474d8092 0x1d3e07d87468e3b 0x21c3a8c4930391 0x1d423a9c743040a)) (q (w 0x4e23a8c743040a 0x124426b45438a86 0x123c1e947558692 0x160e2c182c28eaf) (w 0x4f23acc2110279 0x136a10bc229042e 0x1d761a3875b8922 0xda23afc38d09f1))) (q (q (w 0x1d8626483a1013a 0x752395c18d0e55 0x21c0e5414f829e 0x180e04386028ec7) (w 0xd2a3b2c45b07b9 0x2dc302476784c6 0x1dae1b983468ed3 0x141628385050011)) (q (w 0x13e2283c4410e65 0x1db626487338742 0x13ca3b7c1bd03f1 0x20c04c47718986) (w 0x38420f81208ee7 0x72424984da8eeb 0x1dd602487748eef 0x135a3bcc1110c69)))) (q (q (q (w 0x1bcc2cc477b888a 0x8c21cac3950586 0x132c27c41f783ee 0x1bce10e87588463) (w 0x1d660e5849707a9 0x1df602484250245 0xfb23bfc0490245 0x1e0e1aa8781892a)) (q (w 0x93c125819d0de5 0x1e1e03580ae8f0b 0x92c0b7814d0351 0x1b843794789849e) (w 0x88c09e46e18442 0xe7c27a42138426 0x1e2e06c81d08447 0xff23c6c49507e1))) (q (q (w 0x111426c478f878e 0x13cc1fb81de8f23 0x11c18f82ac8f27 0x1e5e0b5824e8f2b) (w 0x1e123ccc06702ed 0x26c0fc479b819e 0x1e7e27f824a8f3b 0xd523d0c1b903bd)) (q (w 0x12dc37447a38512 0x144e28980088f4b 0x77a3d3c0470559 0x107436947978f2e) (w 0x3f40eb47a98846 0x5cc0ef47ab8966 0x1eb626184f302e7 0x75a3d7c3c307dd)))))) (q (q (q (q (q (w 0x7ec3c5414f829e 0x1ec623084f88f17 0xa243d9c3c307e1 0x1a418547b58972) (w 0x6e43d687208f6f 0x173c0c786b28f73 0x89410a813c8f77 0xb0c391856c844b)) (q (w 0x112c3dec2730e47 0x108c35147bf888a 0x128c1f147c1884e 0x840a880fe8f87) (w 0x54612e829c8043 0xa6214ec43f08ed 0x97c1a1429984ba 0xa0612d828084bf))) (q (q (w 0xa6a13fc25b04fd 0x10f422e429b84ba 0x10f621e845e8687 0x115222bc43508ad) (w 0x10d42294455886a 0x426069810888a7 0x6da085c0d30215 0x94c13a41b781aa)) (q (w 0x9ce129827284eb 0xa52149c2550525 0x344074429584aa 0x117621b846a81d3) (w 0x11b2138c25304e1 0x10dc234445f886e 0xf1621c83c488d3 0x3b2075c0d101d5)))) (q (q (q (w 0x12bc3b240ed81a2 0x102620487b488d7 0x1e6a236c4b90dc9 0x12e41f9447789fe) (w 0x1d9621a87be8dcb 0x223cdc4b90f45 0x142400445118a22 0x2628780088a13)) (q (w 0x4e2287c53f0271 0x151409c453f8a82 0x15062a981b68273 0x6da2a2c555036d) (w 0x15440db45538aae 0x6de2ac81b68aa3 0xb0a2aac57f0585 0x161416145578b02))) (q (q (w 0x15fe2c382c28ab3 0xf12161c5890585 0x16941e245818b4e 0xf162d183c48b0b) (w 0x13022c3c5c50981 0x16fc2ba44c18b86 0x16262df85968aeb 0x1542287c5bf0a1d)) (q (w 0x16fc2aa45518b7e 0xf162df83c48aab 0x1422296c5c10a59 0x170429f45098b82) (w 0x155e2e085568a7f 0x149228dc5bd0a35 0x16f429745258b7a 0x14e62de85388a5f))))) (q (q (q (q (w 0x15e22b6c5bd0ad9 0x16f42a045798b7a 0x14c62db85308a83 0x15ea2b7c5b70add) (w 0x16dc004457b8b6e 0x4e62db81388013 0x14722acc5b70ab1 0x167c293451d8b3e)) (q (w 0x15c62cf85708a4f 0x14422cbc59f0b39 0x167c2bf45118b3e 0x159e2b485668aff) (w 0x14f229ac5690a69 0x15a428f453d8ad2 0x15862b485608a3f 0x6da294c5690a51))) (q (q (w 0xb2c00641b78ad2 0x96e12d800c8597 0x322b4c61f0019 0x944006459d8d1a) (w 0x97612e800c84a3 0x32130c2610019 0xb3400642c7858e 0x167e31c800c859b)) (q (w 0x322d1c6890019 0x19f400645a58cf2 0x16de332800c8b4f 0x322dec6950019) (w 0x1a0400645bf8d22 0x170e345800c8b83 0x322e2c5e90019 0x2c167400d8d0a)))) (q (q (q (w 0xb3e06b85808017 0xf122c0c0d70b09 0x10943ca43c581ae 0x17a612987648b0b) (w 0x1c7230fc0e10eb1 0x37c31cc1b30362 0x3fa332c1cd0392 0x3fe0eb814f003a)) (q (w 0x10d40a282d90e0d 0x142a33cc3d507ae 0xd4c1a883410516 0x1a060c882428cfb) (w 0x1a1632f84150cb1 0x1a2620a84210d39 0x1a2e36a84150dc5 0x1a3620384150db1))) (q (q (w 0x1a460c780430249 0x1e4424980e1038d 0x1a7605b87308d2b 0x9c2012c02503a5) (w 0x8405347598ad6 0x123c26b476583a2 0xcec38d479587aa 0xc641da471b867a)) (q (w 0x74406c83d68f47 0xd341a3807b092a 0xb9c0a983428f6b 0x1c4638881c88f7f) (w 0x1c7608281070e39 0x83a3e2c4c309e9 0x4f23e3c50f0ab6 0xb0a0d1c1a3033a))))))) (q (q (q (q (q (q (w 0x12223e4c3130632 0x1e72381c3b50e06 0xe3427847cb8376 0x63412244f188c2) (w 0x10d421b84808f9b 0x34c068811e8f9f 0x15fc2d784568fa3 0x1f561b683468fa7)) (q (w 0x8ce11981350469 0xd0c0a981e10e8d 0x130c37f84e705ce 0xd0a0a9c4fd0962) (w 0x2dc335423585ce 0x1f6625a83ec8faf 0x15dc0b1810b0526 0x1444284811f0a76))) (q (q (w 0xd1c03f83d10796 0x110c275836b0692 0x3640ec42938902 0xf5c0dc807b0fb7) (w 0x94c12c86870696 0xdb41d847dd84ae 0x13e42b1838d0aae 0x7b42308167046e)) (q (w 0x19ac12182450526 0xfc01c871b0d72 0xc4c18c87dd012e 0x130c3eb8703063a) (w 0x1f3c3e881530962 0x139a0a9c4230d4e 0xdcc3d14293898e 0xf5407182708ac7)))) (q (q (q (w 0xf44244471b87a6 0xc7415681250f47 0x91430247d78092 0x884116876903f6) (w 0x9a4156415382a6 0x14403b47698092 0x13f412647dd80b2 0x1f8627e87c48fbf)) (q (w 0x1f7a3f1c36b0de1 0xf5431447df82f2 0x11fa3f2c0d101ae 0x1f7c33547e785ee) (w 0x19ac2e880c3031a 0x1f7e0a9818d031e 0x1fa6110822d0c09 0x54e0a9818d0fbe))) (q (q (w 0x1a4c3efc44507a5 0x1a1e12982590d0e 0x1b7a3f5c3750769 0x1fb621a843b09b2) (w 0x143c3f7c55b0415 0x15243e447f183e2 0x135c1da84bd03e2 0xdd43ca47f389be)) (q (w 0x18a431887f5888a 0x87c30b47f781a2 0x7c42aa87ee8ff3 0x135c1898319097a) (w 0x111406e848909be 0x1fee1ba87cf0fea 0xb0c24382f70765 0x1c6a3fec7cf0f92))))) (q (q (q (q (w 0x1c8e24784bd0e46 0x120412181670fe5 0x1fd422287fb01ba 0x1fc23f9c3750f9e) (w 0x1fc626f84d70876 0x9c23ffc43b09ad 0x9c609283d9007e 0x4d40b382430415)) (q (w 0xf0c13880dd08be 0x15842b585b30e36 0xeb43fe85550aae 0x1c8c3c884d706de) (w 0x122424083130632 0x9c63e784450fae 0x1a9a1d6c4bf09b5 0x5fc0c387f106ea))) (q (q (w 0x111431281bf031a 0x2dc3fd471b8d72 0x1b0c38d82710fe6 0x6fc34386250d72) (w 0xd1a0a9c1530846 0x1bfa138c25704a6 0x6e43ed468789fa 0x1c8e0dc81d88e37)) (q (w 0x11523ebc0bf0499 0x51421a85550b52 0x162e2aa858a8fb7 0x75222ac14508a9) (w 0xf523f9c1b903c2 0x130c27c47fb8872 0x1ffe21a87fe8ffb 0x1c9a400c14309bd)))) (q (q (q (w 0xeb2401c44f04da 0x5743d743ad83fe 0x21404c480582c2 0xf0c1ea4807807e) (w 0x202e17b83ec9013 0x8843fc480d85e6 0x12c411087f28ff3 0x20460248120901f)) (q (w 0x78425882210e8d 0xb5c16d83d89027 0x164c03f837c87b3 0x20562c185590a16) (w 0x205e36f86f50ce5 0x20660f087f903a1 0x1eca40dc2db07a5 0x12415547b3896a))) (q (q (w 0x1fee21a87fa903b 0xaaa3abc75709b1 0xa412d481f861e 0x208602480988053) (w 0x13d2400c1451001 0x12c435a48238a06 0xb4416a8726904b 0x10d421c83d28e4f)) (q (w 0xb4416a86ea904f 0x15fc2d784529053 0x20b61ba83b09057 0x151a417c4bd09b5) (w 0x1702418c17b0306 0xe8c419c6bf0016 0x54e0a986c0906b 0xd1a11bc565046d)))))) (q (q (q (q (q (w 0x2ac03845658676 0x164039407180ee 0x2ae081812280e7 0xed23eac33b0fa9) (w 0x84050431b8636 0x12ec26b402183b2 0x20e625e84d6906f 0xae615c801f0565)) (q (w 0x137a140c2810565 0x940ea483b83f6 0x9e419782b4804b 0x2014121483d80a2) (w 0x203640683b2907f 0x210613985710b5d 0x113e227826d0dd5 0x203417882ed07d9))) (q (q (w 0x210e08681de901b 0xd32422c3750c11 0x1362423c26f010a 0xc0414c4849840a) (w 0x212e27d87b88603 0x1922426c00b0b3d 0x1dc2427c643082a 0xc741d9485189fa)) (q (w 0x2156190848890a7 0xfb242bc3210769 0xada143c463050e 0x15ac1394859861a) (w 0xdac3da485b8a0a 0x19223dac76504d2 0x12e4374485d8842 0xfdc183829c90bf)))) (q (q (q (w 0x77c42887c50f5a 0x218e043834890c3 0x84a432c3c30fbd 0x2fc12584f702de) (w 0x5cc28347398e72 0x1d3a433c4f709ea 0x2343d5474f8452 0x21ae0c8848690d3)) (q (w 0x21b61e1840507a9 0x1cc2437c08d0b3d 0x2004122487186ee 0xd841a44873840e) (w 0x21c1a5436186be 0x1a5243ac25304ae 0xdd41384695840a 0x11bc14b83fa90ef))) (q (q (w 0x95c12a835490f3 0xaa621382a890f7 0x21f607a81e703a1 0xa0243fc39f09ed) (w 0xe2429042818572 0x1482440c22d0573 0x62c1214883845a 0x221623083ec8317)) (q (w 0x1cea443c045012d 0x87c43e473b816a 0x222e03d87089113 0x10f2446c0430131) (w 0xf1c1f0488f82ae 0xe5c26483689123 0xbf417f84f69127 0x1cde1038736912b))))) (q (q (q (q (w 0x225e1c380c10771 0x121a44cc1550879 0x8140e3489b831a 0x227e06c83de913b) (w 0x1a02450c375068d 0x12dc43d46818172 0xe3423087fc90f7 0x21dc1a783ed0d26)) (q (w 0x1ff612c825704aa 0x75a451c4fb0f89 0x8fa452c1b90966 0x78c0ea41f583ea) (w 0x78c07a88a4914f 0x22ae10f86069153 0x22b60dc81e303bd 0x169a457c2050481))) (q (q (w 0x74a458c6b10016 0x1c020ddc0f50376 0xce41aa47018332 0xb6c1af82c29167) (w 0x22de1e386fc916b 0xa1a3dbc3290f6d 0x2242894287881a 0xdd43ae48b98102)) (q (w 0x17e400585c48ebb 0x129427d82228bf3 0x104421086d8894b 0x18e631c81c89177) (w 0x137a45bc42b116d 0xc2414e48bd8292 0x22f40e3430982ea 0x129c3cb48bd8412)))) (q (q (q (w 0x23061768294917f 0x34c25c828907e1 0x34c40848c381ae 0x49c0ef481181a2) (w 0x78c0dc81d7118b 0x23260c6862e918f 0x233630e88cb8fa2 0x78c0f088cf8c32)) (q (w 0x100c46548d18806 0x18bc22287e491a7 0x234c30c842f0c52 0x9a41eb47e58806) (w 0x189246ac0d701a2 0x18a4215862b1186 0x1f94310840311aa 0x20442ef48c38c46))) (q (q (w 0x1f9431088c30c32 0x1bcc0e947e58806 0x77c316810d024e 0x6e446887e50c3a) (w 0x2c40fd8246824f 0x189c1ba83b509be 0x63c23d85c908ee 0x5ac3e883ef08f2)) (q (w 0x18bc3158115096a 0x186440886210852 0x34c25985df024e 0x188c20180d70c5a) (w 0x18740dc88d103be 0x942b441278fca 0x11ee10f85fe82d7 0x452310c7e50c3a)))))))) (q (q (q (q (q (q (q (w 0x14360ef850d0f26 0x13fc31387f70c5d 0x5ac24e850d0f27 0x188c26784030c42) (w 0x1f9430e81b911a2 0x1e4c124450d824e 0x143408681290de6 0x1f9430e81df024e)) (q (w 0x18b4267862311a2 0x204a093c4030372 0x78c0938631118a 0x1ec04941298372) (w 0x18c425880b7118e 0x177c094861d024e 0x143627e88608253 0x18bc3e8818d0c3a))) (q (q (w 0x49c31884030372 0x2332310c1290c32 0x1864201862103c2 0x78428641298252) (w 0x143609386310372 0x143628688d30c39 0x18b407a884b03a5 0x49c31884b10372)) (q (w 0x74e0f181290c4e 0x18b427d87b90dfd 0x189c09386310962 0x18a41ea84430252) (w 0x100c06b80d103a6 0x35e286861903c6 0x49e0e882170bfd 0x4a62b4808d0bfd)))) (q (q (q (w 0x4342b480f3024d 0x78c0dc862d03be 0xe341a941278252 0x1e3a0e9c4b709f2) (w 0x232430e450d8226 0x11ec09388ce8ad3 0x74a23dc1b903aa 0x11ec24e86230672)) (q (w 0x74e31281b902e6 0x1074315850d0c51 0x6e40b981d30826 0x4a4093861901ae) (w 0x4a6211862e81af 0x187409386191196 0x186206bc0d703c2 0x188a094c1270252))) (q (q (w 0x13f4259862f0fee 0x11dc124862702d6 0x17243e881790372 0x34c09085df0086) (w 0x49c30c812901a2 0x35c31686f303c2 0x186409487d10ad2 0x3ec23540d3824e)) (q (w 0x49e0fd84ea81af 0x1224122836b0886 0xc8405c8129876a 0xb8c13f416b8322) (w 0xb8e1ba849e83a7 0x79c25982110375 0xff418182988377 0x11de230847e87fb))))) (q (q (q (q (w 0x77a23dc3fd0df9 0x17260888569837a 0xd0a2ffc1fb0e1d 0x72a30cc2e902ae) (w 0x34c30d80d101aa 0x35617e83c081a3 0x91217ec1bd0f39 0xdd43bb461d816e)) (q (w 0x34404386228c43 0x3462ef80d30c36 0x1602069c4bb09e9 0x964167458184b2) (w 0xf1612c83c4859f 0x179a174c2e9111d 0x101c3d945df90ea 0x188e259874e8c37))) (q (q (w 0x2022312c4351169 0xde42274627880e 0x18a620f8768889f 0x1e0a315c4350fa5) (w 0x10543ef462d8972 0x18c625b88b28c5f 0x4ee0d5813b0359 0x1c9a0d5c3791005)) (q (w 0xde441441ad85a6 0x1c9e25b87fc8dff 0x1d3e1b683730585 0x18661ab8619014d) (w 0x1c623b4c0d110b5 0xd041aa471989f6 0x1e0e25c82890eef 0x72a3c7c4950691)))) (q (q (q (w 0x16641c94793892e 0x111c1e947b38aae 0xd1a133c49504ce 0x1da4223c2c306e2) (w 0xd1a3e8c0d10a26 0x22a3e9c3790e8a 0x148e06885050a46 0x1a8a3efc14101d9)) (q (w 0x106e34486d30836 0xeea344c47109f1 0x59424340d581aa 0xe6c1de47e582ba) (w 0x4440ef47f7864e 0x21c30f47fd83ca 0x121c0a2862a9007 0x6e4453480988fe))) (q (q (w 0x204e10384da9023 0xf5416c84490e0d 0xa52414c0d107ae 0x6c4246484b8afa) (w 0xcc4195800a891b 0x1996068866490b7 0x19e238ec0d10e39 0x344282467981a2)) (q (w 0x2606880088a0b 0x144a284c0d10a11 0x344285451381a2 0x144606885108a17) (w 0x15222a3c0d10a8d 0x3442a1454981a2 0x143e068850e8a87 0x4e229fc0d10a7d)))))) (q (q (q (q (q (w 0x34433e413981a2 0x1fc606887f08cfb 0x20c2383c0d10e0d 0x3443e3483181a2) (w 0x205606888148f8f 0x22e231cc0d10c71 0x15642c940d181a2 0x218618e86988ab3)) (q (w 0x13443ac5050a2d 0x3ac2888532911f 0x150c29c8108914f 0x22e618e8486916b) (w 0x17e2461c5130585 0x1ef2462c38b0706 0xf8c2f948c7863a 0x12a42508443088a))) (q (q (w 0x55c0aa80a69193 0x72400b88a682af 0x34416748a7838e 0x8da465c2890516) (w 0x78c3a341398272 0xe441c78582846f 0x233e0808400919b 0x492468c3750691)) (q (w 0x15e414a48d381c2 0x21c04a48d58b06 0x23662c5832291af 0x77a46dc44d0e0d) (w 0xa241534115822a 0x237e021812291bb 0x126a425c5131095 0x11043af43418682)))) (q (q (q (w 0x2dc049443f887e 0x51c0a583d48883 0x7f410185488ebf 0x128625081de91c3) (w 0x90a43ac8750095 0x12409248e3816e 0x239e2a485ba91cb 0x1c1a474c0d9038d)) (q (w 0xdd43a948eb88ca 0x23be144835091db 0x71a478c0870e21 0xdc42b248f38362) (w 0x143c2d448f584d2 0x3740c1812491ef 0x162e2c5832491f3 0xf5a47dc07f0129))) (q (q (w 0x186a071c0e304de 0x41e08388fd8522 0x135a156c0490559 0x1afa47fc4bd06be) (w 0xdbc3e446bf8f4a 0x1ac2480c3b10766 0x136221fc43f0d7e 0x71a358c4bf0402)) (q (w 0x9a431746bf87a2 0x62411f49038786 0x241e1318708920b 0xd6a457c0b7115d) (w 0x24261de83bb0666 0x112c26b82d308fd 0x2436222847e9217 0xc6a487c3390fa5))))) (q (q (q (q (w 0x59c1f7431b86ee 0xdd426d491182c6 0x9a43c9872e9227 0x2e40c5472f81c2) (w 0x1e4e044850a8317 0x48a48ac0390129 0xa5401789178066 0x15dc48dc3551233)) (q (w 0xbbc243491d8aae 0xd8448e891f85ee 0x15e448c86309243 0x23fa491c5e70b06) (w 0x24843744925888a 0xd241a582d704a6 0x228a490c7cf0672 0x24a62fe8927873e))) (q (q (w 0xd52495c01b0249 0x24be374892d85e6 0x24c6289829106a9 0x1bfe37f844b0911) (w 0xb0c139835f0ac9 0xa4431845658ae6 0x7cc0f7823e9267 0x18941e949358aa6)) (q (w 0xd8c2c1826d068e 0x12dc374835505e6 0x24d424d843b0672 0x12dc49885110a16) (w 0x24cc03f80850672 0xd1a49bc87b0786 0x126a40dc26d1036 0x4de21d81370a8a)))) (q (q (q (w 0x1ebc30d82f508b9 0x16ec22a86270232 0x12dc49888050b62 0x46417b87ae85eb) (w 0xdc41eb858310be 0x60c2a383ad068a 0x142c28883c302f6 0x2409b807f010a)) (q (w 0xf0c03f80850672 0xdc4497858288ab 0x14442858547075a 0x186e03f80850672) (w 0x111e2b98273088d 0x10dc3fd811b0f5d 0x217c146880a925f 0x126c21d82c31017))) (q (q (w 0xce44988511126a 0x1664497855690bf 0x1ba41aa82f30726 0x12dc1b8885f11f6) (w 0x217e08383c30672 0x189a49ac0b30099 0x4741b082f30fb6 0xbd447d86e906aa)) (q (w 0xd2416b8253096e 0x24e619c834b04de 0x142c09b880b0b05 0x126a405c3390012) (w 0x189c33c84d1036a 0x1ba41aa811d05e6 0x24e41b8880b11f6 0x94c25b83c3020e))))))) (q (q (q (q (q (q (w 0xd2c137834905ae 0x47a0dac17b0672 0x16241c944d182c6 0x248436e458985e6) (w 0x16441bd885f123a 0xb5c12984b70b12 0xd2c13782690692 0x110417983610672)) (q (w 0x6d436e88d48b13 0xbcc01c8589031a 0x1ba41aa809506c2 0xb5c12981bf096e) (w 0xce41a582690692 0xd442c8488836b 0xd5404a84450506 0x10c41cf88a30c96))) (q (q (w 0xf2425b83e70c92 0xd2c134863b04c6 0x16260da86410672 0xd5404a802f0529) (w 0xd8448f85830af2 0x12dc2c486490dd2 0x9a41a482d704a6 0x6d432383390696)) (q (w 0x16263ee859e8af3 0x172c19980c50c02 0x15e40bc86490322 0xd2c134863b0c82) (w 0x6d622081b50672 0x1b74347861b05e9 0x24dc0c6818302f6 0x12dc1e181071036)))) (q (q (q (w 0x1fc04281bf0672 0xe448b4579836a 0x246230dc51306aa 0xce4374835505e6) (w 0xce425b861b0afa 0x4da33cc07f010a 0xdc41d641378872 0x20ba347c5830a86)) (q (w 0xd7c40a482f86e2 0x1cf414581ad104e 0x21419c862904d2 0x8b438d481585e6) (w 0x1b8c090871b8962 0x63401c80330c2a 0xbcc40a86791096 0x1ec19c84b706aa))) (q (q (w 0x15e43d2807f010a 0x209c1614859836a 0x19e430d826911ea 0x1fc0428339096e) (w 0x20bc3d946798356 0x142c01c8097047a 0x60c0bd86dd0d1e 0xd541798679031a)) (q (w 0xce425b88590356 0x15e43d2807f010a 0xbd20c1c87b036a 0x24dc40d818d08aa) (w 0x12dc39383c3020e 0xbd603f80850672 0xe4401c80491095 0x12dc3748355012e))))) (q (q (q (q (w 0x1a4a22ac0b70672 0x21dc30383d70e36 0xbd422a825304b2 0x21403d81bf0306) (w 0x192a0c1c1b500fe 0xbd609881350d1e 0xd8c24d85531146 0xa44161850b0a22)) (q (w 0x1ba41aa838d051a 0x12dc1e189311036 0x115632386370672 0x15f416188f50529) (w 0x19e625888808af3 0x23622bcc5130af1 0x1924222848911fe 0x1622347c6470c6e))) (q (q (w 0x172c199868f02f2 0x18ec04b80b10166 0x6ac2bc828b005e 0xd5417986790c96) (w 0x12dc32084550dd2 0x1fc04281bf0672 0x6d430086470c6e 0x9b41a344558306)) (q (w 0xe3c289874f0586 0x1ba41aa802f0722 0x191c22a80b7012e 0x21403f81830c6e) (w 0x60e19c84b7036a 0x20540d688270af1 0xbcc425862904d2 0xada0d6c07f010a)))) (q (q (q (w 0x19b20dac3330862 0x12c42d682b7924e 0x7ce0f9855288ab 0x484092815d0215) (w 0x12c43f487228af3 0x14a41d480ba8b13 0x10c179892f0586 0x202c47d83550126)) (q (w 0x6fc25b834906c2 0x38c08387a50306 0x2ee19c83c31036 0x12c43f487f3056d) (w 0x14a64178676856f 0x1b343fc84e90f3d 0xadc29481e109b6 0xd8c24d855303de))) (q (q (w 0x202c288838f06be 0x206c05d807b00fe 0x12dc1e1810701c6 0x1e940c181bf0672) (w 0x164417985548177 0xb5c1b0837b1166 0x38e19c83490696 0xd24083c3a90125)) (q (w 0x245428942b78672 0xd5400382948a53 0xb0c2ab85290aee 0x12dc339892d0a53) (w 0xd241a582d706c2 0x12dc49645ad8672 0x2342ce45cb8672 0x784309821f03a2)))))) (q (q (q (q (q (w 0x14a22cec7fb01b2 0x9bc2d6859d0b96 0xd2c1b082d704d2 0x167619c84b70692) (w 0xd542d6c0330241 0x6b41aa45cb8072 0x1fba0d6c3390b96 0x137424d81ef0aa2)) (q (w 0xd8c1a383d1079a 0x117c23f43cd86be 0x6ac33987b28aa3 0x1fc0d680dd079a) (w 0x12dc19c81bf0b3a 0x184e19c84b7125a 0xd1c1e888371045 0x19dc30983a506ea))) (q (q (w 0x1ec1c683390b12 0x60c2ce81ad01b2 0x162625b87a50176 0x209c309c92d0f65) (w 0x184a33cc339068a 0xf340d586790ffe 0x37403d80d91032 0x6fc2ce807f035a)) (q (w 0x82a33cc4b70672 0x1a3e26f84d7097e 0x1ffc16183d10ac2 0x19e41ba8391068e) (w 0x162440c81ab079a 0x1fc0d680d901ba 0x1e9405d859d00f6 0x60c0df8339096e)))) (q (q (q (w 0x36445581d08177 0x7841a583d700f6 0x37612982590cc6 0x2ee0c183390176) (w 0x87c066886f0ec9 0x60c31a81e10792 0xadc320834906d6 0x180405d87a50672)) (q (w 0x1d243ca41ad8176 0x364066876506d6 0x9661e4821f03a2 0x96432087f50c91) (w 0x192c10f81d101b2 0x6b403d880f0c02 0x2ec0c1863503c2 0x14041c486188177))) (q (q (w 0x4c42a94183819a 0x12fc26c41ad81da 0x48c097810a84b3 0x4be2bc87df01da) (w 0x1b721e6c1e103a1 0x163c191850188fe 0x9cc21a84370ada 0xfc02183a90f7a)) (q (w 0x25404982f30092 0xd8412982d706aa 0xce425b83490696 0xe4a191c7a50176) (w 0xed22b6c2bd0576 0x16263a7834705a2 0x172a2c7c18d0245 0x14d430d85130fbe))))) (q (q (q (q (w 0x2407685ca8b3b 0x2609981370a62 0x21ec2ce85a10725 0x6fc05d808500fe) (w 0xce425b835505e6 0x1d3c19187a506be 0x1e941aa82f30012 0x21403f887b0b3a)) (q (w 0xce40df80bb0646 0x14cc0974133896e 0x4de28485110a6e 0x186602482890516) (w 0x241c982bd0aca 0x16742d0835505e6 0xce4042807f10f6 0xc8c3d28009896e))) (q (q (w 0x13e2331c1bf0176 0x11de261867508ee 0x82c0a381430249 0x1f4c26f8679897e) (w 0xe340df84770cee 0x11de1a382d905a2 0x246238dc0910769 0x14c414885cb0fbe)) (q (w 0x15f42ad855f0a0a 0x1c6c23b857d8b3a 0x19cc161826505a2 0x21ec2ce835505e6) (w 0x2ec191808500fe 0x4cc1a384b7037e 0x198c3d2838f0672 0x124168827288ef)))) (q (q (q (w 0x11dc05b8097076a 0x21ec2ce85730cc6 0x2ec191808500fe 0x4cc1a384b7037e) (w 0xd7c1c941338672 0x16742d0835505e6 0x6fc042807f10f6 0xe4a23bc4b70672)) (q (w 0xd541798273057a 0x21ec2ce85a10ae6 0xce41a384b7037e 0x21ec1aa84770c32) (w 0xce40df808500fe 0x20043f84477896e 0x205a30cc48902fe 0x198e1b5874f06ea))) (q (q (w 0x1fca38dc80f0da9 0x1c6e3fc871b0966 0x135c26f80910cf1 0xb4416c871b076a) (w 0xd5403d82730afa 0x6fc43d859d0ae6 0x1b722bec239096e 0xb0c21b87ff1012)) (q (w 0xd1c2be82650542 0x8e423b838f0cc6 0xd54179859d0266 0xc8c042807f10f6) (w 0x6fc19c84b70f4a 0xa8c3b441338176 0xa8c3de42a18026 0xd5404a82f30026))))))))) (q (q (q (q (q (q (q (q (w 0x11de00980988647 0x15f63d283610645 0x191c31b80bb096e 0xce41a4834b05ae) (w 0xb5c2be46638266 0x15f619c83490696 0xf840f581130e09 0x10a40db83ff07b6)) (q (w 0xf14322849b078e 0x1ef42b5829106c6 0x18ec13987690aca 0x190c32386370672) (w 0x10fc13182f30506 0x154c49382f4836f 0x160416183630936 0xa2c28885130a16))) (q (q (w 0xce425b81b70512 0x6fc17986470c6e 0x6de31a86430966 0x10a41f080fd0b3d) (w 0x16844988645078e 0x12dc25986370ada 0x6dc132863b04c6 0x12dc1aa86e90c86)) (q (w 0x21405d86410672 0x6de099866300fe 0xbcc32386370f65 0x7ae1af84b706aa) (w 0x7ac1bc88830c95 0x19040db834706d6 0x180405d86430966 0x4cc19c84b70dd2)))) (q (q (q (w 0x7ae2c482c2836f 0xe3c04b802f0a26 0x18dc31a81b7016e 0x198c03f80850c8e) (w 0x1ba419c835505e6 0x1fca0dbc4b70266 0x18040db82f5843e 0x190c259866300f6)) (q (w 0x73205dc0bb0266 0x4ce40180e109aa 0x10d421d88490ce5 0x19844938656836f) (w 0x198e1b882c28b13 0x12dc401843501c5 0x162419c834b04a6 0x94c32e83228cf3))) (q (q (w 0x10e40d9849a8647 0x2542be82a10876 0x19e4191c32306aa 0x94c1b08915096e) (w 0xce41a4834b05ae 0xd8448a83228cf3 0xd241a582d704a6 0xf9c0da43238672)) (q (w 0xd402185290b9a 0xd5404a828305e6 0x4cc32e86570ca2 0xc8c1e482690cf2) (w 0xd84131825305ae 0xce425b83490696 0x1622099c7a50176 0x14442a941b5810e))))) (q (q (q (q (w 0xf4424d85cb0647 0x23fc1a383ad0796 0x1ecc19c835f06c6 0x6d40d5835505e6) (w 0x193c03f8339096e 0x60a0dac0870cba 0x249432f4183844e 0x93423882128a53)) (q (w 0x196c0bc84ff09ee 0x14a416189310c36 0x19840d5835505e6 0x6d432680cd0306) (w 0xe3419c84b70792 0x193c03f860300f6 0x10fc04386570cba 0x6d614f835a8307))) (q (q (w 0x1e940c180870011 0xb0a004c1330176 0xfb42bc4133925a 0x1c1c29f82f70a6e) (w 0x60e090812502ba 0xfe042803f0129 0x89c37840098012 0x1736136876a8a53)) (q (w 0x140621a84370a01 0xf443f0868f0cc1 0xea405b83470c9a 0xe42e58141012e) (w 0xb0c285855b0c36 0xce425b88cd0aaa 0x2141c78391071a 0x1e9432e82b700fe)))) (q (q (q (w 0x156e19c85cd0c9e 0x197a2e5c0b70769 0x19343f086610c32 0xd1c16882d90b96) (w 0x156c2ce82c30e9e 0x197415b808500fe 0xe3419c84b70c9e 0x2ec3d2838f0722)) (q (w 0x21c15b455b8012 0x2600487a50ab6 0x39610180e50399 0x254049802f1269) (w 0x4cc25b851f06aa 0x18dc25b826f04d2 0xd241a582d70c8e 0x18d43d283610672))) (q (q (w 0x2405d8633010e 0x191c31b84b70afa 0x2ec0048633010e 0xef4196884c8a3f) (w 0x132430080cd0fee 0x9a431d84ff09ea 0x21c1a4836b0696 0x190405d83390c66)) (q (w 0x147c3d2838d0012 0xac438f455b887e 0x1274251835b065a 0x249c27a83bb077a) (w 0x156c32180c709fe 0x19043d2838d0a3e 0xd241a5826306d6 0xce40048633010e)))))) (q (q (q (q (q (w 0x1e92158c43f0176 0x18cc04382b1056e 0x1eba05dc0bb0012 0x1f6c22e86270232) (w 0x226c32f4119831a 0x14ac29e812e8563 0x47a28fc3c5059e 0x7fc12c455b81da)) (q (w 0x9ac14288c284b3 0x17f422a858884d7 0x16760c687ce88ab 0x173614681050e0d) (w 0x15fc46a85b90231 0x7c40fa411982f6 0x5c09241f18982 0x10e424d41f5801e))) (q (q (w 0x5f42a144c18876 0x36c10181cc8b73 0x6413481368c33 0xa8c1448578826f) (w 0x173429c85788c37 0x120a29cc1210a86 0x120e0bf812302ca 0x9ca31bc4fb0d95)) (q (w 0x164c2aa856f050a 0x15be16b837b0b22 0xa14144857f0b01 0x15ac14683c48b03) (w 0x126c2c082730f7a 0x15be16b856f09a6 0x16060c3817f0a85 0x16461bc83710b05)))) (q (q (q (w 0x4820c2c1850b71 0x150c0c2815d10ea 0x23ca0c2c5e70a16 0xa8c09b45938402) (w 0x61408f41378512 0x47a0c2c5e70e3a 0x161c0a1849b07d2 0x15740c28209041a)) (q (w 0x42a106c5e70a16 0xa1414482c30a7a 0xd2c16b87688217 0xb6426f453d8692) (w 0x16443e883470abb 0x18dc3e245878a16 0x994145826a8b73 0x194605d85fa8c6f))) (q (q (w 0x1f122d6c02f0b59 0x16b41aa4679871a 0x16641d383928b5b 0xb5c31585570912) (w 0xd241a583610c32 0x1a3e0c6891f0b3a 0xb44378c2d90911 0x13ec2f847058f7a)) (q (w 0x1c6e2fe838d0f8a 0x1bc63e486f10585 0xeac24482d90c55 0x16b406d81c5048a) (w 0x247c2ce86f101a2 0x12dc19c868f031a 0x7142d64727871e 0x1d3c1d480d1048a))))) (q (q (q (q (w 0x247c2ce8727068e 0x12dc19c868f031a 0x1e9405d85e70e36 0x1c741f7468f8ca2) (w 0x1f1427e85e48e37 0x2ec38ec5fd071a 0xaaa347c68f0f4a 0x6cc2894727807a)) (q (w 0x187c0e5826f0c4a 0x24b407083490696 0x6123a4c5e70672 0x126c22481858362) (w 0xb0c1e1862706c6 0x9b41aa82f31096 0x20404487fb04d2 0x16b42f3874901a2))) (q (q (w 0x1d9625b833901c2 0xf641af88cd06f5 0x142c2ca8765068e 0x1d24044808101a2) (w 0x1a3c07087fb0b5a 0x179c19c84b70ca2 0x114a1bdc7a50176 0x16a41ecc2c3123e)) (q (w 0x1994282851302f6 0x6cc0e680df0c32 0x20c405545958392 0x1ef42bf8707007a) (w 0x6c426c8595125a 0x7243f680df0926 0x12dc1028619039a 0x9ac1aa40ab899e)))) (q (q (q (w 0x12dc0d987690bee 0xaaa135c5e70672 0xb3c13983f30236 0x46c0b442cf8ae6) (w 0x4141f9411b823a 0xaac139856b078a 0x159c2a482330236 0xbbc17c82f7059e)) (q (w 0x134c2b7849b0f66 0x72c0e480db0402 0xdd425b826b0982 0xd841a483790156) (w 0x2ae19c85e70696 0x48c0bf817d0649 0xf42c681030556 0x1ef42ab87070516))) (q (q (w 0x179c0d885f7125a 0x40e25b85ad01b6 0x13040e4856f06a9 0xdd425b80ab0206) (w 0xd2c1b0834906f2 0x60a055c3390bce 0x8240ae85f70a72 0x48409284970362)) (q (w 0x37c00981cb039a 0xd841bc80ab0002 0x179c25b83490696 0x186c1aa40ab8672) (w 0xd1426e82d90ed2 0x142429b81c10926 0x22419c81c30b5a 0x1642081c5e70102))))))) (q (q (q (q (q (q (w 0xce42d6850b125a 0x46e2f380810112 0x70408183470fda 0xce426784b70386) (w 0xb641ec41038156 0x20c441788bd09be 0xce42608205075a 0x126a0bec5b1096e)) (q (w 0xd5431b88cb06c6 0xce426080810bce 0x7060e284de8307 0x714100820d1095) (w 0xaec15e858706aa 0x15cc0be818304e6 0x2242f380d10a22 0xce408184c10102))) (q (q (w 0x5f60558345096e 0x13040c1c5e70c25 0x714417855d0672 0x40c1a2817d0b5a) (w 0xdec05584b70672 0x114a0e1c0bb0f4a 0xa2c01e85af0e96 0x137c16c87bd0afe)) (q (w 0x7140e18391071e 0xd140be85ad01b6 0x130405580890bce 0x2ec3d2837b0206) (w 0x4ca01ec4b70672 0x2ae2f3833901a2 0xde41af83750f65 0x13042f38133925a)))) (q (q (q (w 0x70e2f387b282fb 0x40c01e817d068d 0xdec3d280bb096e 0x11440c2403d8672) (w 0x212c1e186270936 0x1cf415f836306aa 0x224040811b0156 0x6ac3fd85ad0e92)) (q (w 0xce425b803d01c2 0xdec3d280bb0bce 0x1e6c151812e807b 0x46e139810386aa) (w 0x1b41f58809032d 0xea400283550482 0x4d40f781c3074e 0x48409285790262))) (q (q (w 0x4c00a855303e6 0x15ac08d80030036 0x1554299853b0a9e 0xd842f384b70afe) (w 0xce41a4834b05ae 0x1619c84b7125a 0x1c9a00ac5330359 0x15fc13982f305de)) (q (w 0x42d680150ae2 0xd8416b8005000e 0xce425b83490696 0xf43d280bb0bce) (w 0x1405d85f6800b 0x5616b87b2800b 0xbdc2fe889b0b71 0xe342f3801505de))))) (q (q (q (q (w 0x12dc00284c10176 0xd241a587a506c2 0x15c429940058672 0x1ef41458354802b) (w 0x1152000c001125a 0xce41a4836b000a 0x2022002c03d0176 0x4a2036c4c30f62)) (q (w 0x1b42fd411b831a 0xce41a483a706e6 0xe3c1c8838d0bce 0x1e9405d80050bfa) (w 0x14cc29d8102800b 0xce409b835480db 0x249c2f841038bce 0x1b2097c5fd0253))) (q (q (w 0x6413280010afe 0x1c14000c5e70672 0x1ef2036c1f50bce 0x4c600c85e70002) (w 0xd1a097c0bb025d 0x226c0c683a700da 0x13e432684610cbe 0xce432e84c30fc2)) (q (w 0x4de1c78391071a 0x17dc2fd818d00d9 0x17ea036c38f0722 0xe9c1d484c30236) (w 0x12c419c806d068e 0x1792036c4b7026e 0x12dc09b806d101e 0x1f84326406d80f6)))) (q (q (q (w 0x4bc03685fc8237 0xf43d280bb000a 0x1b621f813c800b 0x85a097c43f0435) (w 0x10fc38f4137887e 0x5f621f86f2827b 0x8920c2c43f0425 0x10fc3904197887e)) (q (w 0x7ce21f87b8835b 0x2a106c43f0f09 0x10fc0d1400b887e 0x84e21f87388347) (w 0x216a10bc43f0e01 0x179c291421b887e 0x133c00242258032 0x1ffc36f4233822e))) (q (q (w 0xb3e0a480ec84d7 0xf1424d81ef0a89 0x20bc167852b0a62 0x1ffc098836311fe) (w 0x641a280050012 0xf449685ad000e 0x12dc19c81170f4a 0x126c151851e83df)) (q (w 0xce4081807906aa 0x45c01e8009096e 0xf1424d41038032 0x1f4413980790ad6) (w 0xce409883630206 0x179c01e87a5096e 0x6408b80050012 0x17dc3d2892d03de)))))) (q (q (q (q (q (w 0xce425b81170012 0x16b43ef891a8207 0x7bc14a835483df 0x16642cd852d0af6) (w 0xaec15e82650726 0x1e9425b83390206 0x40e00c8117007a 0x1b820f7c17d0799)) (q (w 0x13fc27b824b08e2 0xf44998522852b 0xa8e08b80090bce 0x177215dc0c70be1) (w 0x17cc2f284b305ea 0x45c01e80090bc6 0x242f242f580f6 0x242f842f9822e))) (q (q (w 0xbd617a82e3022e 0x13fc0dc862310cd 0x178c2f981e10bba 0xe3401e800905ea) (w 0xbd617c81170f4a 0x12109c4ff0425 0x246217ac11705ea 0x14fc2ba82f9820a)) (q (w 0x12c1aa85190a2e 0xc962d6811f024a 0x12c1aa82f90245 0x1474293808b000e) (w 0x14ac29985750a1e 0x81c11e832501da 0xb641da84df0172 0x24098800105a2)))) (q (q (q (w 0x1e941c78391007a 0xdd41d6823304d6 0x228400c82f5022e 0x47a000c339096e) (w 0x81c29f80ed020a 0xb64296883109be 0xe4c3d985990b2e 0x179c01e87a50206)) (q (w 0x641d680010012 0xce408b82f5068e 0xb3c0bd811e8263 0x15941f485350a92) (w 0x204c1aa879b0936 0xaf41b188ff00f2 0x12dc08181310546 0x242f3803d0f4a))) (q (q (w 0xd1c00c83ad0002 0x24b419c811705ea 0x40e3d284b70672 0x4c625b83390c25) (w 0xd7c00080090bce 0x40c1bc81170f4a 0x608b80090bee 0xd8400484b70305)) (q (w 0xd241bc82e30f4a 0x17dc08b83390002 0x45c00281170012 0x163c584de8003) (w 0x82a081c4450f2a 0x201408f417b8ebe 0x1144105c5cd0e0e 0x12fc0bd84df07a2))))) (q (q (q (q (w 0xd5446a83c30936 0x1584045800700f2 0x9b446682c30a4a 0xe3c450826f04d2) (w 0xf425b83390722 0x45c3d280090bce 0x82c46a417b8002 0x11442d6835505e6)) (q (w 0x136c26f84bf07a2 0x242f387a5105e 0xd1c39e81ab022e 0x82e0008339096e) (w 0x16b424d80790a45 0xd8c47f83d10796 0x240c1c1830bce 0x5ec08b87a5007a))) (q (q (w 0x12dc1a3826f0356 0xce41a480010672 0x24b41af81c282f7 0x1e940e1c4b70672) (w 0x45c004837506f2 0x87c125417b82f6 0x242fb817a8467 0x62c025417b822e)) (q (w 0x4143d7812302ce 0x22c4918549000e 0x146c2928831040e 0x1cf41d6826f0416) (w 0xb8c46682c30afe 0xe441c783751142 0xf43d284b70672 0x40d580090bce)))) (q (q (q (w 0x9bc0c1404b822e 0x12dc19c849f068e 0x6ac01e87a50012 0x41602581170002) (w 0x70a0c1c17309f1 0x45c0d587a50012 0x40bd81050096 0x12e08b80090bee)) (q (w 0x45c3d280090e39 0xa5436d41058096 0x46c330417b8d9a 0x110c09382448237) (w 0x118444d84810756 0x130c2fd84f9031a 0x126a093c4b1071a 0x46446a83c303e2))) (q (q (w 0x12dc112835500f2 0x22a08cc5e70afe 0x23342928119000e 0x1cf41a3826f04da) (w 0x179c01e83390692 0xe4402580010012 0x41408b87a5071e 0x13e423082b08003)) (q (w 0xdac1d381270986 0xf400485fd0002 0x1e94082804b071a 0x242fe4001822e) (w 0x6b2003c1170096 0x130c0ea84f902e6 0x40048128807b 0x17da000c007022e)))))))) (q (q (q (q (q (q (q (w 0x600081170012 0x1e00080bb0bc1 0x4342e280f303dd 0xb8c0dc81df00f6) (w 0x437d85e50bfa 0x24c41614009800e 0xd1c138807f04da 0x12dc19c88470692)) (q (w 0x22e0dc87fc8097 0x3a205dc6d90cea 0x11143fa84df028e 0x19dc04586da81d3) (w 0x160c29780bb01d2 0x211c1a3804b04da 0x6fc000833901ba 0x1c004838f0722))) (q (q (w 0x1e5c0be824a8013 0x17c415d84ff0372 0x8ca025c6fb0bca 0x2ee06081e709fe) (w 0x184a082c4e902f5 0xce406e834704da 0x4d408440dd896e 0xa4428883230a76)) (q (w 0x4261e184ed07de 0x4d40b288fd0645 0x24c42dd810908ba 0x126c423834900f2) (w 0xf0c00084b70672 0xf0c084849a8233 0x49e0df81188213 0x13dc27f877b0d99)))) (q (q (q (w 0x4a43bd86768253 0xd2403c810908c2 0x12dc19c849b108e 0x6fc09383c30002) (w 0x22c3bc88ac80f3 0x79c082408b8db2 0x1e4045877b0cee 0x37415f82c106c6)) (q (w 0x4025838d0002 0x85a004c009000e 0x13fc127824b0422 0x1fd422281c08097) (w 0x17f42f182e30bf6 0x22e043865e80f3 0x9b4466852f01d1 0x22c32786611142))) (q (q (w 0x1e415b8087010a 0x1e600480010672 0x13d412784cb042d 0x17c437d82bb09fe) (w 0x195c0f2821281bb 0x3741a480870c06 0xe3400380010672 0x1e603c800901bb)) (q (w 0x3a632688630bc9 0x93c12581990309 0x3340f2810589fe 0x2403c80e88213) (w 0xbbc3f340098672 0x1e622288ff0f66 0x49e17982ef054d 0x1b4c43e821f0c29))))) (q (q (q (q (w 0x158c463412980f6 0x1fc209ac253076a 0x1bfc23f880102c2 0x6412987bd0bd2) (w 0x24431b82aa82f7 0x137a0c5c25300fe 0x12cc0fd81d71192 0x62c2f9887d01ea)) (q (w 0x6fc09a83ab02f6 0xe3c1c8800703ce 0x228400c826300f6 0x4a600381290672) (w 0x4a436a87f910f9 0xce41a4800700f6 0x31c30641298012 0x222430641c1817e))) (q (q (w 0x79c0e0804b0d8a 0x4a4004800700f6 0xbf2025c3390692 0x6640cf82170a0e) (w 0x236a094c0bf048e 0x137c0ad84bf05b2 0x7060fd818509b6 0x1bec2ee8129000d)) (q (w 0x22842ee85fb0382 0x419c85e70bfa 0xeac0c5817a8253 0x1984450865f026a) (w 0xe3c0948085010e 0x12c06e83390722 0x12e19c83490012 0x12a4221883b03b1)))) (q (q (q (w 0x22a206ec3e107be 0x431a812980f6 0x12c337833901d2 0x2619c83490012) (w 0x93a025c38d0fc2 0x4d61258215042e 0x18120bdc2d908fd 0xce4074807b0e1a)) (q (w 0x431a849f03c6 0x24025833901d2 0x6f405481f88013 0x24cc2fa404b80da) (w 0x196c03f89308153 0x3a625b83390bc6 0xf7a0c5c1e3000d 0x136c221849311d2))) (q (q (w 0x8e41d285028383 0x75e02c802a8387 0x3aa0e1c1c30011 0x71c45e852f07a2) (w 0x136c16c8493119a 0x192c319820509be 0x7c610284de83df 0x25c289802f06a9)) (q (w 0x12dc19c80b700fe 0x219c389814e8417 0x127c03d838d0372 0x124c0e3414f8386) (w 0x3a43a185fc8427 0x172c2fe42158416 0x85416182d1121e 0x129c25d81df0222)))))) (q (q (q (q (q (w 0xd1c00c827109ea 0x53c0f7849f0672 0xe3c1c8838d0002 0xce41a3801904e2) (w 0x53e0e18009093e 0x7be2fe87430bc5 0x172c10582d10585 0xce41a3801904e2)) (q (w 0x62c0a74215893e 0x7bc0e180d2829f 0xe441c78215071a 0x2242069c14f0012) (w 0x80c2a3414f8856 0x40c2fd41c383fa 0x184a112c8a90be6 0xce425b827101a6))) (q (q (w 0x118423f86d28467 0xb6448784bb09f2 0x22a4119826d05a2 0x127c03d838d000e) (w 0x5a2135c339068e 0xc404b823b047a 0xd542348033005e 0xc8c2a085b50a86)) (q (w 0x40c08c83cb0936 0x641d6827100f6 0x136c0df8339068e 0x127c03f84b71026) (w 0x1c11280f30b46 0x7ec0ea84b303a2 0x127c03d818b09b6 0xafc1b188ff0372)))) (q (q (q (w 0x195a018c00904d6 0x1afa079c5f1010e 0x178c24981f1040a 0x243432f411983de) (w 0x21c3d982ef05ee 0x9c4069826d0232 0xc4004849f068e 0x16842b641198672)) (q (w 0xd5414188b701d2 0x8cc16c81f10cb2 0x6413880d30232 0x127c19c84b7068e) (w 0x46600380310012 0x34c13880790cbd 0xd8c0f78087057a 0xc4004849f0232))) (q (q (w 0x196c3cd844680f3 0xce414188b701d2 0x21c03c83550cb2 0xafc15e836303de) (w 0x6413880070232 0x127c19c84b7068e 0x136a00cc0310012 0x1e61e880318426)) (q (w 0x4342de81370dcd 0x34e30b81b903be 0x62c00c80010c96 0xd2404385fc81d3) (w 0xce400c80e90cc2 0xe441c782148033 0x6b4261818281d3 0x127c03d803c8233))))) (q (q (q (q (w 0x62c0dc84b1071a 0x22c2fd403d8032 0x5a630185dc8117 0x2f41da83210b8d) (w 0x18c2fc41838162 0x29404d809d00da 0x11bc09788c5014e 0x5ea031c4c30d12)) (q (w 0x14c15a80ab061a 0x171414182910bd6 0x18c2fa83550f36 0x13e404584610306) (w 0x1c0b483590bc6 0xe3c1d284c3071a 0xd1c131849f00f6 0x2ae0748339096e))) (q (q (w 0x2ac24f88a301e5 0xf400c8009071a 0x66042820a8013 0x12c40dc81191021) (w 0x3d41638342807b 0x1cb411b84eb01de 0x2ae25884c3045a 0x1ec05582b70bb9)) (q (w 0xe3400380d3007a 0x62c004837506d6 0x12cc07a814e807b 0x44437286c681d3) (w 0xbcc17b81df0202 0xd7c1bc86830f66 0x19040c581b90012 0x183208cc03d0002)))) (q (q (q (w 0xdac08c86cd0156 0x4320818b0012 0x9440984119807a 0x77c08681370dce) (w 0x24003837906be 0x4c20bdc1b90316 0xde41af817b0c0e 0x34a01ec03d0012)) (q (w 0x7cc29040ab8156 0x2ac30b84b109f6 0x46401e80070316 0x1eca003c00906d6) (w 0x6415b403d86be 0xdd43a7811b0bc6 0x193c004838d0722 0xdc04b4019800e))) (q (q (w 0x24b401e80088157 0x6432784b70672 0x34e003800906f2 0x162201ec3790079) (w 0x1e003801901a6 0x1a0c25b83390265 0x21aa00cc00906ea 0x13e4069c5fb08c2)) (q (w 0x2fc26185c70bca 0x46604385fd017a 0x2f427c80d30b8d 0xadc2fe85e50986) (w 0xe9c1c68119017e 0x2a2069c0070012 0x17f426184f900c6 0xe3403d808701a2))))))) (q (q (q (q (q (w 0x242ef83910e9e 0x20a2031c0d3000e 0xf2c0c081cb0362 0x202423f848707a2) (w 0x13f423085e50bf6 0x17f426187c509f2 0xe3419c834b056e 0x5a2054c5df0722)) (q (w 0xe9c1b980a900c6 0x1c0df800906be 0x1a0c25b80e280c7 0x1c0df806301e6) (w 0x26c03640198032 0x29c052805b00c7 0x30408240a5825e 0xd7c1bc81308153))) (q (q (w 0x177c00c83a50012 0x21c0714009800e 0x641d28007096e 0x1c00489290bbe) (w 0x3d411b40078032 0x1c3d240098966 0x6640cf804a800f 0x66c09740198492)) (q (w 0xcbc02e8077014e 0x34600d853c8097 0x34e230831f10d5 0x1bf2071c465090d) (w 0x4b2079c5c3085a 0x3d40dd842f042e 0x1fc0428512820b 0x98407985a48233)))) (q (q (q (w 0x1b54386860e81e7 0x4c616982a68237 0x40408883ef0dad 0x4ce0ef8439086e) (w 0x6e40008647096e 0x5ee003865d0316 0x6bc00081330c8d 0x12dc21c843b0936)) (q (w 0x1b22099c0070672 0x19cc42486df124e 0x4323813303ca 0x1c21a843b02f6) (w 0x17dc0438863020e 0x1e94003817b0672 0x1e1fe83fe8003 0x1ec2083c2e90055))) (q (q (w 0xc240574133871a 0x1b428387ca82f7 0x32606482468307 0x74a0c5c1410901) (w 0x6ee1f083dd004e 0x236a0e9c15b00d9 0xbc446c41ef8896 0x1202105c4890902)) (q (w 0x37210ac48905e2 0x13e206ec34704c6 0x11bc38c422588ea 0x3dc13d83de8467) (w 0x3dc13d8107085e 0x8de00d8710820f 0x215a11dc8f708a5 0x2cc38b423d816a))))) (q (q (q (q (w 0x9860c2824a84a3 0x3aa135c321090d 0x9b60e481cb0406 0x12a138c19110a9) (w 0x3440e6404b8716 0x130c00c40d18e22 0xfb200cc1e5026a 0xc1c3e24135892e)) (q (w 0x1d0214ac4c309e6 0x68c12642a3816a 0xac605a888c854f 0xad60e685ff0c3d) (w 0x1b215bc1b30ec5 0x3f41f042bb8f3a 0x107436242bd84f6 0x1ea442742bf8c82))) (q (q (w 0xb3e3e0863a8583 0xb4e30084230c29 0x214210bc2170255 0x1b120cbc19708e2) (w 0x1b62174c6cb082a 0x10742f942f18846 0x178421185fa85eb 0x197c211863285ef)) (q (w 0xbc6178864485f3 0x3de13d80f7029d 0x17ea183c16f0539 0x131c3b743238816) (w 0x19e43d243258136 0x1b4c20586ce8687 0xd0e27e834286c7 0x19d21bdc4230ce9)))) (q (q (q (w 0x9dc39243938842 0x12bc07b85b6874f 0x1054205866f0ce2 0x18d41c986670cea) (w 0x3de1a1800106f6 0x1ba17ec2fd00d9 0xa743b843438652 0x1bc0b681a686f7)) (q (w 0xc541d9416d80ee 0xc5628881c2834f 0xbf6275845b05f9 0x25a1c9c1670909) (w 0xa541bd43a98072 0xeae238850c86f7 0xbaa1e5c46311d5 0x9dc1c5832f00ba))) (q (q (w 0x36c0e342eb88b2 0x7e41b3825e81b7 0x1e1a0fcc1bd0e52 0x105c13343678746) (w 0xf3627f822284cf 0xaf21ecc4230b39 0x94c3b442bd8966 0xfae12a884a87d3)) (q (w 0x412150c2550541 0x4dc0c1410583ce 0x41e02981068307 0x23521fec2530f79) (w 0x41784aa 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(2,55617266090229096470249509),(3,1044962122311205030),(4,125906699329705),(5,119860593524869),(6,15033466976),(10,2662693),(12,1153060605781311657),(16,40546078726349731936860903593536077972),(18,9002857885867424759941),(20,1613989),(24,563000534983155748),(30,309517049897767611647740461122),(31,46731995848709),(37,5131957245894737778965655049085064),(49,95669055627419),(50,3285357),(54,12483674284),(56,936845489248239752),(57,62870636594536924620898437),(60,37782953708079374922121269),(69,98963563388949),(82,76472675441732034132869265),(84,1013416031379857565),(85,17593863905287),(93,1013416031178530973),(100,7121289990348714778769),(104,16617074155171688346079515024168206342),(105,8818052631170562662417),(106,9445746396616225054880),(107,9335097462319832539309),(109,270245118056177705),(110,40546159957499229248344856622038425682),(113,4169432591649823129647),(114,454899300049461268),(116,1040457421158785193),(117,10773348923201055662084),(118,10773348927599370608644),(121,891805643811110984),(123,139094060081216),(127,604183654732200676539210301577),(129,455616643811156761033868877916),(130,8449514115399096279176),(131,9298190447976543060101),(132,123708011520157),(133,17614096576439003086086871210206224390),(138,1035929081311772840),(140,15089819494548301324294),(141,8412544059458727149668),(147,468426593351049284),(148,125906229469205),(151,139100905914525),(152,3837341644433029382212),(153,16778125407),(154,4353927054535982366771),(155,103915996954781),(156,477416199010238508),(157,105564995911824),(158,76171329691790631067287748),(167,9003051565391419875492),(168,15436726471),(169,8412530502476195242009),(171,8744747577974843482260),(180,98966516178965),(181,626473226744648405331644784657),(182,515041091128496350622567727240),(185,131403989008559),(189,1076486769678221466),(190,106115557138606),(193,99517480665245),(194,106115557081245),(197,4169459615997977010213),(203,139103724642493),(209,106115355779217),(211,436900846203306001),(213,563007134804648013),(214,139100905971886),(218,1777737),(219,105561505751093),(221,73753035317191153793925269),(224,574473396463276071850569334837),(225,14905446628856040955950),(232,846777897163456660),(233,12483657775),(235,59243416400319521383055493),(237,828761848849604741),(245,8275485590897981956027835883208736),(247,2535581007852476998544656895000622),(248,563009333223759925),(249,1153060605512843445),(250,468400752277233669),(251,9298023808193998979227),(252,1126034062429356219),(261,153825576576400220382518374987587110961168),(262,9445602261634590703761),(265,67623992074276),(266,508966138500735024),(267,70124818818631641123307656),(269,1013429776952729733),(273,17181917409),(274,137453853335727),(279,71333560125763488272449669),(280,15973728443),(281,1139537714419056847),(282,130307430523052),(283,3136216737647807332357),(285,277331515939669825596911108140),(286,508960090381033489),(296,508942496047505425),(300,68726725025851),(301,1613956),(302,1630340),(303,1786067),(304,9445602261634120941725),(307,508962288800735305),(309,4169459613798484017169),(310,722987208486467894123423760388),(312,4169450606599229415441),(313,11953940561512800755716),(314,11953940565911115702276),(319,112163609419908),(320,70126110225837986101665990),(323,4353940564784773193801),(329,9445872510600199241915),(330,17181941967),(332,13826064583),(333,15436677319),(334,131407076245678),(336,30225949715258441121996806),(337,53329065615377),(339,9445602263833949503633),(340,328801260268757000),(342,3837283095438514528281),(344,436871705521192977),(346,5192923322689463487414233655967764),(347,382835107800752147),(348,1139544861244358813),(349,9224218811452934684829),(350,8560320698774204096645),(351,1026943871617933408),(352,15302197353),(353,15053020595190753755202),(355,1679492),(357,1695876),(358,1794180),(359,109962437926984),(361,11275567209),(369,563003285574426644),(372,125359358812256),(373,9335083938325132976273),(376,126455112343654),(378,125351372333080),(379,11275149336),(380,98967321649204),(382,626473226745170886666201972893),(384,14966915271),(387,131407076245681),(388,16040902799),(394,2150098845719558045365482201071620),(397,563003284902903825),(401,7047274520),(402,139100838912157),(416,4501537032623068954643),(417,62569327476830355533693064),(424,6308945990),(427,1153060608667254972),(432,52232909922324),(433,126459138875492),(435,113811198836890),(445,140754468782254),(457,4169450593402808041519),(458,32040039506532928642973762),(467,76473561146694288360972489),(468,22542136057863),(469,127558852845743),(470,68725651284027),(482,213861857525859),(485,2292187139941694766759676633104428),(486,16779059393),(492,62129588150313),(495,1062977070777794724),(498,1071984270166614182),(500,30225949719762040749342724),(501,30830486416546749686530052),(510,262473514794756239832910438404),(516,463926292795432998),(523,262474119257666047147497807878),(525,15302459497),(542,138554371571884),(544,53330676228116),(551,68726255427661),(553,13429734148748914294828),(555,13429788191944442740780),(559,1648378493358686254),(565,9335097462319832473764),(566,463924093772251215),(571,310765968152494085),(573,8560329705973391630502),(577,34156139369251540314693640),(582,382838957635182617),(592,16443179174),(594,16980386003),(608,64878367359026),(616,3837206520499544596516),(632,140754266480735),(640,7181500496),(642,1751936540138848260),(643,16845750444),(644,1769950938648330244),(645,1787965337157812228),(646,1071984270167023791),(647,1751958533056086060),(648,1823994134176776196),(649,1842008532686258180),(650,486445941139333188),(654,3318025),(660,1139544860908855453),(662,3219749),(663,3252517),(666,3350821),(671,1769972931565568044),(673,1783483730447679532),(675,1819512527466643500),(676,1842030525603495980),(680,906206264896267624863316426798),(682,14352044320389790793794),(684,12876304794493026664514),(685,5922721126019523290836145675747332),(689,508960089911697440),(692,12550865062),(700,88859885123832280323784710),(702,292185889495310207192488157204),(704,14610330271413866733609),(705,14610298737421724516418),(706,508946894631018513),(709,2271892347914856037619194541916176),(711,4169432570756484874248),(713,68723436593188),(719,11275370536),(723,1081428),(735,1081456),(736,1081430),(738,1081368),(740,127006143873193),(751,5704802357),(756,309519165997544756919897989124),(780,292763115857453076),(782,436884902009765913),(783,3984965149811403989012),(784,4612122914324513988628),(786,15053034108739421585474),(787,59380540940324),(788,3726625152843020312601),(789,307042076661112988414421516332),(790,495453140528324678),(791,563012082607079492),(792,5839167558),(796,2150098844208105591415719610859524),(817,1010196854899861886605644628034),(830,119990241451739539671891972),(832,508960088569397265),(834,125356406022196),(835,1139544861982597308),(836,137454457438383),(837,138553766936681),(838,15435898981),(840,4169432557562009690129),(842,4612194980714980483113),(846,4169401060404647960601),(856,68726724976693),(883,6936804533563372576901),(884,64877494984789),(885,563009333223923780),(886,69823140833611887920095368),(887,8302025743848535761056),(888,67792919959790646135736381902550482992),(890,139102986444981),(891,123709823844545),(892,508967237945262128),(897,42041906573270440252408935167459459104),(899,262470492037476332793191841836),(900,47834460618772),(901,15301681176),(902,1139511872942481556),(903,1153060607593250925),(904,382843355748802580),(906,7121289990348647751840),(909,1315893708569132548068715563213403113769811972),(913,1098981675319459988),(916,1126034062429536443),(917,4169419059958408093734),(919,3726625148993387438100),(920,508960090381426720),(921,16779165915),(922,562985691106377760),(923,563017031214440493),(925,508960090515251217),(926,454914145604223049),(927,414377898519330836),(930,563017029805252677),(931,1098981675520925860),(934,4169401049959085973529),(936,563000535318700052),(937,4612100396326712680473),(938,563009333223923732),(939,4612172464368527114300),(940,14315051745353585434628),(941,68725651431484),(942,563003285440069692),(944,120960977617053),(947,108307600261140),(949,436895898602676292),(950,1949915),(951,137451571470490),(953,238708374114467845),(954,3726571094801937383449),(955,64877025083411),(957,563017031214735452),(958,4169292949822187552793),(959,3837251556495415623705),(960,4353927054535982473286),(961,56630687899667),(964,77380070868299394774728848),(966,4353900032387120152614),(967,54432000286740),(968,563017031214735420),(969,119989023840511190087385094),(972,1071953480082833553),(973,56630687973449),(975,1013416031648415904),(976,12349513894),(977,34155991781788153232621605),(978,6308946005),(979,3837283095438514528273),(980,15301681193),(981,8449437547608159715461),(982,1153060605177249967),(984,16779034735),(985,32040076422541273222185026),(986,2542540875548331019047138395537585344434839625),(987,8781650092015966797969),(989,79170474745897),(991,130307430523045),(992,13422633001),(993,9261364533069014925476),(995,37480611392548597437677612),(996,123314603042287727034376258),(998,508942496047636512),(999,62129588469808),(1002,53332421550148),(1003,1153027620096835741),(1004,495453140528414790),(1006,62871559003799854209179781),(1008,16980361409),(1009,1139544859096875101),(1010,508963937866604583),(1013,563003285440167968),(1014,16912310332),(1018,37783101295547713162223652),(1023,8389484636),(1027,382828510462550021),(1030,35667149065323536439697440),(1038,3837283095438648746009),(1039,3837359659931050491912),(1040,328785314934104084),(1042,134702322122836),(1045,2271899778577775274351287710793772),(1046,563003286044188704),(1047,68725584339004),(1048,14905446628855839596585),(1049,119860593524822),(1050,122610177900630),(1052,68726725247067),(1054,7969916788280344584325),(1055,292185285143143903719556767776),(1056,13466573575556983988228),(1057,101167016566953),(1058,85770296369245),(1060,563017030878896181),(1064,16980492481),(1065,508960090515644448),(1070,92366023761960),(1072,900782054391332945),(1074,4612194982366798454852),(1075,1153043562747019436),(1076,8449437547608159789189),(1078,508966138433806372),(1079,815243902068105256),(1080,4612194978516762697760),(1081,563000535318634528),(1084,1044962122311262409),(1087,17181819105),(1088,1139544861244301469),(1090,8818075149170713051206),(1091,40134322102289),(1093,81919455436868),(1095,178283314408939000453610389508),(1097,1013430877135978650),(1098,17181581519),(1099,8302034751047790600349),(1100,138554371571901),(1101,4169459613797343305769),(1102,562985691106394148),(1103,1062977070777794597),(1105,16980386014),(1106,1031425481885646996),(1107,2028404386586195586886435954900998),(1110,12148088998),(1111,4612122903329531928601),(1112,119860593524820),(1114,32038674249289998237229062),(1115,127008962560169),(1116,4169459613798484222000),(1117,15435898953),(1118,563000534513369133),(1119,9445863475360981967008),(1120,12027736547755672788998),(1126,119687567288493311217205314),(1127,1071983720075411495),(1128,563003285440184340),(1129,3837377660034230853640),(1131,46732801155080),(1134,3837386685927331012676),(1135,3837138962656239230993),(1136,15089914069593136472110),(1137,436884902143983641),(1138,3837251556495415607321),(1139,1652879341253935148),(1142,4612122914324849532953),(1143,56631157776457),(1144,382843355748802585),(1146,563005484866117705),(1148,3837377666631099293704),(1152,1010196855158174857030877593632),(1153,4612194981816908292169),(1154,508942496182009901),(1155,108307734503444),(1156,9445746397716004733073),(1157,4612235519711716900941),(1160,4353900032388126728239),(1161,563017030140862524),(1162,22541666254855),(1167,508963938873499696),(1171,2072801),(1173,3837233542096905895941),(1176,1012670619247540833864292384772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060365,get4 s2060365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2a0f7c43503dd 0x15402543cb886e 0x6627e80188097 0x24c2085c28b0215) (w 0x12bc17e44398972 0x10ee12986f085fb 0x42a150c02f0541 0x4bc17e410b84aa)) (q (w 0x10ee3e7843a85fb 0xd2a081c4150205 0x11404c443f84d2 0x11bc3db44478166) (w 0x239c22f44518746 0x117605b85dc88ab 0x10a4200830109f1 0x1b41d5811308e2))) (q (q (w 0x8920fcc3c703f2 0x1a41a142258746 0x1ec38686148687 0x190420986c688bf) (w 0x178420985f488cb 0xbd617a85e088d3 0x121620584130c91 0x130c1d581ad03f1)) (q (w 0x35e1e380d70962 0xb3e3e0885d059d 0x116c235802907b5 0xf1c257812f03f2) (w 0x100c16983ab0986 0x424282f10582 0x191c21186dc83f3 0xeae141863085a7)))) (q (q (q (w 0xf6e2f984070be9 0x12c40d6829300d9 0x117c20a811a8527 0x1ec043868503c6) (w 0x7e407b84cf0882 0xd8a08dc0010e16 0x249c17443638d1a 0x185208dc0010236)) (q (w 0x22da22fc60f082a 0x46c0fc846b8756 0x1b5c2be85f48937 0x127e38484b704a6) (w 0x17ec1fe80b708ed 0x127c205846d0dba 0x424d836d1176 0xd2416b811b0792))) (q (q (w 0x3de07b87090672 0x3dc364857d0be1 0x46c1e4870904a6 0x21c2fa40f7896e) (w 0x22c205849b0cb6 0x196a07bc00101ee 0x3da236c65f0816 0x210c14940f7924e)) (q (w 0x3d41ef84e109c6 0x2411581e30372 0x7e420183390ece 0x4a400080f70236) (w 0x3de0fc811b01ee 0x46e351840b0d3d 0x18e2094c0e10569 0x39607281cd01ce))))) (q (q (q (q (w 0x1aca0fcc32b0771 0x3dc334429381ee 0xc940d142b5816e 0x173c3048227049a) (w 0x2c415a80f7064b 0xad223bc093016a 0xad6049847709fa 0x1b223bc0f70bd9)) (q (w 0xad423b449b8226 0x3dc49386a8856b 0x187a15ac2b508ef 0x86c037441d883a) (w 0x234a24fc09d015a 0x11640bc86ab0582 0xd5e31e8357049a 0x182222cc11108f5))) (q (q (w 0x30424f447b8712 0x99c2c1449f80b2 0x99e1a9867d067e 0xf5a00cc1970031) (w 0x6c40e443d78026 0x18e03180ae898f 0xfaa26cc0b70481 0x1642d344dd805e)) (q (w 0x107c2bc44e1814e 0xcc445840e181c2 0xe40b1831489c7 0xc560e28125023e) (w 0x11c4087819b0f31 0x1372052c0bd014a 0x43e1a983550722 0x29427c80d30b9d)))) (q (q (q (w 0x1a74429836b071a 0x130c00c8669016e 0x120c2a840d38842 0x16cc070827505b2) (w 0x1414284856b0a6e 0x1d3415682850516 0x1084069863d0092 0x3dc33d83e7063a)) (q (w 0xe44312839281a7 0xecc28885130386 0x8f43408037048a 0xde05b81910642) (w 0x1a414b83290615 0xd44458838d08de 0x294017804b0706 0xdc2e7888f017a))) (q (q (w 0x1a5c357867b012e 0x19a405b811701ee 0x1f4041807b0032 0x91200cc0f70c12) (w 0x2dc0c68243062a 0xde211807d0106 0x22c4021838b06ad 0x2fc1d083a3064a)) (q (w 0x19a40cb87e109fa 0x34c00c863d006e 0x19ec03e808300f6 0x1acc07b86090d5e) (w 0x194c23b82b501ee 0x6607b85ed01ee 0x46a01bc4ab03bd 0xe6c119404b9176)))))) (q (q (q (q (q (w 0x95412b834e814b 0x3862ac837c81a7 0x120208dc3d90db9 0xf1c21942338f62) (w 0x110c06c83e307be 0x1e9c244812504c6 0x11e14f818f008e 0x144a092c28504cd)) (q (w 0x16fa0c7c08300fa 0x39c1eb425780a6 0xc8c2fa40e78ee6 0x19c4203866e84cf) (w 0x18442058614856b 0x19d420a866e85b3 0xc8e24b8910862b 0xd42148c2910c59))) (q (q (w 0x4444564125824a 0x1b7418e8500864b 0xd5e05b88208653 0x1f621bec4150db9) (w 0x110c42443938826 0x7e61ce81f88737 0xe7622284190901 0xdfc04e84a506d1)) (q (w 0x3421ebc609098a 0x1002068c4990366 0x22c21ecc3c70936 0x237220cc83301ee) (w 0x3c049440d881a 0xeb42a1400f812e 0x82406d443390e6 0xb401783f081b7)))) (q (q (q (w 0x4335402d812e 0xc7c02343f18cd2 0xf5e1cc83d6808f 0x7be25f84bd03dd) (w 0xd4631684f106a1 0xf7a130c0cd04c1 0x72406c84930736 0x1aa21cdc205039a)) (q (w 0x81411f446f81ee 0x11de1988896847f 0x169a098c2d70261 0x6341ce449b8002) (w 0x2060408792898b 0x126a26ec33d0691 0x21c39744e98842 0x99422586ea89d7))) (q (q (w 0x13c6210800089db 0x722280c36f1071 0x1d52269c49309a6 0x9a43ab451786ea) (w 0x1c3c1e94519888a 0x146e1b584da87a7 0x1442276c37909d9 0xeba28fc07f010a)) (q (w 0x108c24d452186ea 0xb3416382cb1066 0x1076222841c8937 0x974000840b01e5) (w 0x20cc2d3849b0b3e 0x13a416582c7059a 0xb3416582c71066 0x135c248873c81e7))))) (q (q (q (q (w 0xb2e03e8508858f 0xb361e18911107d 0x61224dc3770769 0x63411f44e9833a) (w 0x149624987908a47 0x149e0a581450489 0x79408885c9042d 0x14c621388e4842f)) (q (w 0x7de05181f7014d 0xf4a168c2d104e9 0x23c41a581fb092a 0x50c0a081cc8697) (w 0xf4e3c484f28287 0x92627983070491 0x61e21281870911 0xc1e12784e90495))) (q (q (w 0x106020803b0a15 0x109632a80010ca5 0x2ba0bdc17b09f1 0x13f414a4489817a) (w 0x13a6132876a852b 0x9fa279c0b5110d 0x10fa011c02305ca 0x9fe13484450a2a)) (q (w 0x36a165c0830595 0x233a06dc7370926 0x63444d812308c2 0xf740aa81d885cb) (w 0x1b20aac4b301f6 0x5540ec843d0432 0xf841ee81bb04fa 0x143412e80fd057a)))) (q (q (q (w 0x12cc0dc83c707f6 0x4f401483dc8377 0x12b412f82c9087a 0x12cc0dc83c70a0e) (w 0x9c12d402981ae 0xf1c07d815507c2 0xa601484b30372 0xffc12e82bd0531)) (q (w 0xf1c014811308e6 0x3cc2df40298376 0x44e02482a881af 0x6e409ec1e103bd) (w 0x155419f835482ab 0xb4418b83110ad6 0x44c298881d0036 0x19a20ddc4b7031a))) (q (q (w 0xa0c2f681bb02aa 0x1a5c353867b0d5e 0x10a420183c90c7a 0x55601483f90856) (w 0x6ee01483f90f41 0x23410cc0010c15 0x7c062806e84b7 0xf8c09d85030046)) (q (w 0x4dc44c817709ee 0x96c0ec8219045a 0xc04259825d01fa 0xa6417d8305058a) (w 0x10a420181b9078e 0xa41fc83f50856 0x5560aa81bb03c2 0x1acc0ddc0010d81))))))) (q (q (q (q (q (q (w 0xa4201815504b7 0x9760b983d882ab 0x97e31f858f0d81 0x8440be821d04b9) (w 0x6e40f080d7004a 0x96a108c1550966 0x35a10ec0290806 0x5b212dc1b90f56)) (q (w 0x2c42e882190452 0x7ec011801f0f9a 0x35c07e81d907c6 0x226c240830d0886) (w 0x96c0ee840108c2 0x55421481b9078e 0x11c0c680010422 0x10ac10e84030966))) (q (q (w 0x10a434c401f8052 0x7c01484030002 0x10ac20180010c7e 0x5d4039401f8052) (w 0x76409b80d702de 0x40406c830d0802 0xb9430480b10b9e 0x25c023877d11ca)) (q (w 0x6e41e385ed0092 0x1a5c0aa84030966 0x10ac31e818d0852 0x7e10e801f0052) (w 0x8e31e80010c7d 0x17bc04a80490d31 0x252039c07b0002 0x1cc34b85ed0092)))) (q (q (q (w 0x100c00f807b0046 0x7e014842b0852 0x844014840307e1 0x1ce04680d68053) (w 0x17ba00fc01f0051 0x18fa014c5ed01ee 0x1c1a0aac63d01ee 0x90426f815f05aa)) (q (w 0x5b643983ad048a 0x3ce0e880fd01e5 0x12ec247888509f1 0x26e04d80ae82eb) (w 0xe9a108c48505e1 0xcac2714219895e 0x97620a851884b7 0x10ca13ec0bd09c1))) (q (q (w 0x34c09242998ffe 0xb6203802c81a7 0x5b2092c0870695 0x45c023416d8ffe) (w 0x192c21186e2808f 0x405d845e8553 0xaf620586da8177 0x35c02981050175)) (q (w 0x25415086308177 0x1c2419c834905ae 0x2ec054808e8543 0xbcc1fe408f83ca) (w 0x18c415087a50006 0x41c10b83628007 0x100c07b80d700a6 0xa047c08f0002))))) (q (q (q (q (w 0x1c241a482d706e2 0xf2400f82f9010e 0xb4c10882a905ee 0xce407b808f0582) (w 0x18d2047c29f0002 0xe6a05dc6750846 0x100c04382a1920e 0x7c17c42c58002)) (q (w 0x84407b82a9058a 0x2ee00080bb0582 0xa8600084030541 0x98c1a281c103e1) (w 0x2ec17b41c1840a 0x1b8a05dc08f0002 0xa0c1aa42bd857a 0x434582bd116e))) (q (q (w 0xb1625b80f70672 0xdc433980030bc9 0x1c241a482a105ae 0x1712150c3c90672) (w 0xa8403d8087020e 0x23c05d82c5053e 0xf3c001410781ee 0x1fb40e6870905ae)) (q (w 0x8140438753105e 0x408383150e16 0x2ec16280f7053e 0xccc2eb4107811e) (w 0xbc05986ed082e 0xdc404a8093006a 0x1c241a4826305ae 0xc54162829f0672)))) (q (q (q (w 0xbcc141836307ce 0x2ec38586310f4a 0x1b4201ac08f0002 0xdc43d942a186fa) (w 0xccc3768263068e 0x105422785d900aa 0xf41a342c9874a 0x15419986ed04c6)) (q (w 0x2cc15082c90ba6 0x1fc1f5802f012e 0xbcc01a8255010a 0xf9c31887a50506) (w 0xe9418a870b06c6 0xb1414f83390002 0x2ea017c08f0176 0xf201ac02f08d6))) (q (q (w 0x1ec06e82f304aa 0x18c400084030672 0xf607a84b30f4a 0xd241b082d70005) (w 0xd4236803d0e12 0xce400083a50f4a 0x41c05d82c5053e 0x55a001c02f0792)) (q (w 0x1ec1b585dd0182 0x9dc3848347087a 0x3d407483dd04c6 0x99c2f183c70966) (w 0x3dc00084030672 0xd601781070176 0x53c0ec82631115 0x3d40fd81af0dae)))))) (q (q (q (q (q (w 0x1fb4260840b0966 0xd400186dd0cba 0x12dc05d8107005e 0xe19c80f70002) (w 0x13340c2809f0edd 0xd61e38458805f 0xf635284210dc5 0xb3c20d80350095)) (q (w 0xe00084030006 0x27401ac00b01ad 0x12f41af84da811f 0x1ae407b86aa813f) (w 0x19a4001866a8177 0x1aec07b86ac81bb 0x41e043844681d3 0x53e1dd82df077d))) (q (q (w 0x55e15982e10501 0x95604e838106d1 0x25c31882a5021d 0x12dc00083390872) (w 0x1ba41c8838f03d6 0x1b7c049808500fe 0xc36683390d26 0x15410b410f896e)) (q (w 0x100c15e803d0552 0x19dc05a85db0002 0xc366810f016e 0x5ea087c5fd007b) (w 0x6a204ec4c9013a 0x92c0a683d3117e 0x43c35a414d849e 0x107c13f417b8d86)))) (q (q (q (w 0x87c1e487b48353 0x54c35b80cd03c2 0x1ec20f83c9022e 0x19ac30580870caa) (w 0x162c059809683d7 0x6ac47a862905da 0x124134841f0226 0x1af433f825d0357)) (q (w 0xf24275865502a6 0x5941ce81aa842f 0x7fc41885430efe 0x19fc28f850b042e) (w 0x13ac32a81530d7a 0x107c02488f90792 0x97a0b2c08500fe 0x107c08b81130066))) (q (q (w 0x44e0b2804904d2 0x19fc08981a90355 0x13ac32a81530d7a 0x220430541138792) (w 0x1adc08986c30962 0xf24275865502a6 0x1bba0b2c1eb0227 0x182c0668629061a)) (q (w 0x1adc134834d06d6 0x13ac32a83c902a6 0x594089866b036a 0xb0c3e4849a8227) (w 0x5964808391071e 0x4ce1d78133090d 0x1faa0d4c5550eb1 0xa1440f41ab816e))))) (q (q (q (q (w 0x5ce0b98114836b 0x22dc14186310ca5 0x7ac342842483d7 0xbe421241eb8caa) (w 0x1b42838728842f 0x7ae0f582168497 0x109210bc4c30a05 0xed20f5c1eb08da)) (q (w 0x104466416d82da 0x5841f9425f8556 0xc1c0a6415d82ba 0x24aa054c4ff0152) (w 0x11340c3414d8026 0x5f60be81ea82c3 0x1a9a0c3c4150d71 0x8840f542778226))) (q (q (w 0xa0616b874484ff 0x876211821d0f51 0xa0e38381811055 0x1882150c0030d71) (w 0x21c17142a5810e 0x9561cc82548553 0x742159c0030d65 0x88434386f50f7e)) (q (w 0xaf600086b28443 0xb160d781fb0391 0xb26160832506c5 0x84400042bd857a) (w 0xa4c171803c85a3 0x95c08282bc807b 0x410e8210820b 0x41608286490d66)))) (q (q (q (w 0xf62fd808b0079 0x22e16188cd034d 0x1b04082803d0d65 0x7aa01ec6a30d96) (w 0x6cc1a0410583c2 0xf415986c0834f 0x12dc25a86ba807b 0x182c00186088423)) (q (w 0x95e043873e843b 0x110c15ec263113d 0x20cc00188b08587 0x1aec00186ac85a7) (w 0xb7e00086a885ab 0x11bc35b42e18d6e 0xb960fe848c85c7 0xbb60e4807d114d))) (q (q (w 0x17ec37188ed0d65 0xbde179839485e3 0xb1a17cc4931091 0xcc41e042c7888a) (w 0xc06103854885f7 0x2a2182c2f90391 0x3dc30540a9819a 0x144c0b243078c12)) (q (w 0x54e0a981ea862f 0xcae33586950d85 0xce61c383810015 0xcfe1c1838b1161) (w 0xd0635280190d31 0xd1e304808d0b4d 0xd3a1a5c36f075d 0xe1420c4285850a)))))))) (q (q (q (q (q (q (q (w 0xa5e14b845086bf 0xdd422280050fe9 0xda603380ae800b 0xda4050805b0305) (w 0xe1c1c0803486fb 0x9de13b86b88703 0xcd217dc0cb05f5 0x28e04780a300b2)) (q (w 0xcd633480f70cd5 0xd21b2c3650069 0xd21c1c3830716 0xe5c01a4385865a) (w 0x35617d83bb01aa 0x1d5c0e4834509bd 0x7aa17dc4450a4a 0x10144324387843e))) (q (q (w 0x190c16487f48717 0x7840e880f301b2 0x7ac01e821f10de 0x9601281ea83c3) (w 0xa7c0f082a90bc1 0x192c31f8001059e 0x55631e860102aa 0x78631e80030c7d)) (q (w 0x190210fc32d06b5 0xe020aac15503c2 0x13fc1df86f7112a 0xf520f0c39f019a) (w 0x69a0c5c4490316 0xdbc1d841a7897e 0xb3e24e87c28593 0x91442481410425)))) (q (q (q (w 0x7aa0a0c2030a4e 0x3e40f542138452 0x3be07781ea81f3 0x7aa0edc1db03d5) (w 0x7640f541d583aa 0x7460e881ea83b3 0x7aa114c6e703d5 0x12c40f5408d811a)) (q (w 0xcb625981ea848b 0x7aa0f3c1e703d5 0x6e40f541e383c6 0x3d607a81ea8373) (w 0x7aa07dc0fb03d5 0x6fc0f440fd81fa 0x73e0e781ea83d3 0x7aa116c22d03d5))) (q (q (w 0x1d1c0f5422b8456 0x4de09b81ea86df 0x7aa0d6c1ad03d5 0x3fc0f541f383e6) (w 0xe5e41281ea81ff 0x7aa1ccc72303d5 0x840f543a78dea 0xeb643481ea8043)) (q (w 0x7aa1d8c8a503d5 0x6fc0b441038206 0x60e0c181ea82d3 0x7aa004c00903d5) (w 0x6fc00c4325864a 0x7de0df81f68033 0x7aa039c07303d5 0x7c0f540f381e6))))) (q (q (q (q (w 0x4f609e81ea803f 0xd021a3c34703d5 0x8840f541bf837e 0x83610681ea8443) (w 0x7aa002c00503d5 0x5342f441eb86fa 0xd061c3821c829b 0x8de04482370399)) (q (w 0xa7c1ad81e10439 0x34401c88d683c3 0x1a9c043867f0392 0xde426a820a81a3) (w 0x1244140420b86e2 0xd241a6833d07d2 0x47415b850a86e3 0x10c1b8820b0b02))) (q (q (w 0x80446b803f0072 0xe94211841d01a2 0x249c0bd867f0d7a 0xfe353808703c2) (w 0x87401f81090c7d 0xd043cf403f8bde 0xfe063803f020a 0x1b02021c3ad0439)) (q (w 0x34635b803f807e 0x42627c821709ed 0x1c6a08ec3270709 0xc020f0c3cb01be) (w 0xda409b420b83fe 0xf433a41eb83d6 0x43e07b810e842f 0x114a15bc01f02a5)))) (q (q (q (w 0x81426d884905b6 0x3461ba80d085b7 0x1d4410281c10eb9 0x21841da41c186ea) (w 0x38e0bf80e28603 0x63e04983a9031d 0x118c1468781069d 0x3c18b428d8722)) (q (w 0xc5e00f8644801f 0xc9e09b80f90731 0x7621a0c0f903b1 0xcc45a40fb81f6) (w 0x62425d82328067 0x1482119c737089a 0x1a2417e434f863a 0x75603d81d486d3))) (q (q (w 0x70418b84850045 0x100c32081550c6a 0x18fc08780230006 0x60448f41558c7a) (w 0x16c41878453075e 0x14ac29a850f0aaa 0x13a40f8840301d6 0x12f425f81c10062)) (q (w 0x8141e489130922 0x22f2018c7510112 0x81448980310926 0x7c403c875c8063) (w 0x8a03cc375040a 0xd7a011c1550582 0x1e8c355415586fe 0x11c2c2831f0d22)))))) (q (q (q (q (q (w 0x11e35985cf0f76 0xb0612282b90439 0xb06160822d060d 0x8d6272823509cd) (w 0xf6c187c0010bd9 0xbee10282fa862f 0x71a004c0090045 0x204075828f026a)) (q (w 0x4ca040c52f0112 0xc3c2f740898a0e 0x4d600185ec8267 0x19d20e3c8450c2d) (w 0x12bc05d428f85e2 0x2ee27e85290252 0x182c05d82950705 0xa205dc6c10846))) (q (q (w 0x2ee35380bb010e 0x4a6399883509f1 0x8a110c2450441 0xb9c343412d825a) (w 0x9fe122827f074e 0x40a07ac0f50045 0x1aa435586b3038e 0xb9e21180008207)) (q (w 0x2178c4130001 0x1114355431f8816 0xafe15f82de86bf 0xdc634c831f0d3d) (w 0x6e40ef810d026d 0xeb418b437d83c6 0xc5e0dc85ef0b8a 0xc5c0f184690265)))) (q (q (q (w 0x4d42f7413388ba 0x4ce09985f1026b 0xb7e35b846505bd 0xc5e0c181370681) (w 0xb7c0f1837d0451 0x35a006c60d001a 0x8a60f1837d0452 0xce40a7821f0779)) (q (w 0x11d418b414f8016 0x88c43f849d029e 0x4ea0a7c08d073e 0x840358177093e) (w 0x3e400e80fd0306 0xa6a00ec08d03b2 0x86c24f830b00a2 0x1ac0bb83670276))) (q (q (w 0x1274277801d026e 0x44c34c401d873e 0x8601182a105a2 0x1a5c1e182890725) (w 0x8435386ad0d56 0xedc196843102ae 0x17c07c80a70732 0x4dc23082ff0606)) (q (w 0x7411284f90306 0x53c11c808d0046 0x76058839f013a 0xaa010c35b112d) (w 0x8419882dd00ae 0x173a010c061011a 0x17542e885d9063e 0x9e4015805100af))))) (q (q (q (q (w 0x18405381cf0042 0x77400e800b0672 0x27404682290372 0x2dc006839f01ae) (w 0x2e05881330166 0x2bc07f849f00ad 0xeb427c8171093a 0x2c0ef8173022a)) (q (w 0xe7c11480d7011a 0x2cc05b800d0372 0x3410e80b10266 0xc9a005c133016e) (w 0x13e40ad806d093a 0x85423084550462 0x63422284c504b2 0x46c35582330046))) (q (q (w 0x8c00f83e70006 0xacc1cf8073064a 0x5ec01182b30846 0x1a62006c927064a) (w 0x7ac24f805104ee 0x4d4059800d0ba2 0x35c011821d00e6 0x7c058839f064a)) (q (w 0xafc35b400d8016 0x34192801f016e 0xbd4187400d8016 0x7c192800d0bde) (w 0xc2e7400b8016 0xc1a3400d8ba2 0x91415c401d8b82 0x10404a4021845a)))) (q (q (q (w 0xa1c19e82650b06 0x1e3c1a4834d06c2 0x21c220402b896a 0x17e04f82c880af) (w 0x43a030c10f0cf5 0x3140fc406b8552 0x29e0dc813c811b 0x8ea07cc43708a9)) (q (w 0x103c07140fd886a 0x3fe12981a881c7 0xa3206ac0cb01a9 0x81418241138972) (w 0x46e2458174822b 0xa0a04ec3a10139 0xf0c0164133828a 0x4d60cf8022805b))) (q (q (w 0x8a09dc1a10045 0x66401140ef81de 0x5160d28022827b 0x8a0a7c42b0045) (w 0x10b40114157885e 0x5ce0f2802282e3 0x8a0bac1e70045 0x15401141778336)) (q (w 0x13e027802280ab 0x8a0ccc1e30045 0x444011410d821a 0x3c607880228223) (w 0x8a029c0530045 0x45c0f440238256 0x4ae08883fe822f 0x6120cdc2f91139))))))) (q (q (q (q (q (q (w 0xddc045419f821a 0x144c2a58299032a 0x20c03e82cb0a16 0x2dc102805f01ca) (w 0x5b202fc8af02be 0x22e1da82ef013e 0xb4166850b0531 0x25400881ca813f)) (q (w 0x5cc0ef40118106 0x4262388108812b 0x5b628f84dd0a21 0x252033c0670911) (w 0x1e343cd41a18222 0x6a600c80e8834b 0x72400bc01701d5 0x14fc10081b10b26))) (q (q (w 0x80c48241cf8a5a 0x1b40de809483b3 0x4440118135027a 0x3d41d8409582e2) (w 0x77610084c6837b 0x78e1aa82f306a5 0x3e60b080f908fd 0x136c0f7891f0509)) (q (w 0x12dc102875b03e2 0x164c09c823e83cb 0x1020cdc19b089a 0x43405340418f06) (w 0x33c10640a782fa 0x16c09d815883cf 0x3c41ee415981e2 0xdba0f4c4af08b6)))) (q (q (q (w 0x15c35341eb81de 0xe3c09880e083df 0x1a5c429869d0512 0x3dc14980610226) (w 0x18605b84cf03de 0x184070c3290d41 0xfc4014c02901d2 0x186281804b05c6)) (q (w 0x9140cc822b03d5 0x6b401280d68263 0x6e412281df021a 0x9628180610332) (w 0x204297849704d9 0xf2c3838543050e 0x1a6401886b880c3 0xc6000837500f2))) (q (q (w 0x7cc09880090469 0xdd418086c080f3 0x12c01440818002 0x19fc01886a68053) (w 0x2dc438825e8063 0xa244778783063a 0x1a5c33d85ed0d5a 0xa3c0bd80310002)) (q (w 0x12c1f880e10052 0x1e2014c04b05c2 0xc60cc84c3048a 0xa2403cc1010349) (w 0x1a5c35686a703be 0xb8402582110102 0xc40bd83f10016 0x9401481990372))))) (q (q (q (q (w 0x14bc2d540258096 0xb0c1a6402981d6 0xdd404382570a2e 0x206493817a8063) (w 0x87427d838901a9 0x17bc0bd8107001a 0x36012800306b6 0x113424b891100c1)) (q (w 0x20bc0ee81150392 0x119c24340d5840a 0x155428783110302 0x7340a480eb0a56) (w 0x13b404382e5022a 0x177c36c85f504ba 0x182070c205105e 0x35411f81d90302))) (q (q (w 0x240c276808705ca 0x38425a86c10bde 0x6dc1028237105e 0x177c0128003001a) (w 0x3601280dd0096 0x34030c0030d31 0xb040bd400d804a 0x7206ac00d004a)) (q (w 0x6640dc81bd0086 0xc36089030d72 0x3401280d505aa 0x340308024801b) (w 0xee404e825a801b 0x46c26d836b0c12 0x249c35a839f018a 0x17b4128835b0b9e)))) (q (q (q (w 0x1ab435382890096 0x1ad200ec6970d66 0x7600e8205124e 0x6640dc807903bd) (w 0x743568289096a 0x1a5c35380250cd2 0xb6a006c04b001a 0x4f4044401d8052)) (q (w 0x961238179026a 0x130c14a82270491 0x4f40c1402989fa 0x10e05f8247026a) (w 0x1af4068802b069d 0x5ec01483068057 0x5cc2f780870056 0x1b0435d85df001a))) (q (q (w 0x1adc02580010d32 0x50a015c04b0002 0x57439881930122 0x1534466843b05ae) (w 0x10401d838f0a26 0x17b44778777008a 0x44c20682ab0026 0x19ec3578239063a)) (q (w 0x1acc20882890d52 0xac34b86ad0d4e 0xd42009c211001a 0x93c09a813d0a0e) (w 0xee09e82608057 0x13fc0b980c70055 0xc34b84110512 0x3400982d5007e)))))) (q (q (q (q (q (w 0x182c1c380428027 0x4c0ba804b0002 0x1024355402b801a 0x29c0ef80090202) (w 0x1ab435381750372 0x34009802b0d2e 0x4e0c8826a801b 0xf44139801501d5)) (q (w 0x73438883790292 0x8143a98115046e 0x3f408a4015810e 0x742c9402b83ba) (w 0xac0418139097e 0x73c2a581950636 0x50430e824102be 0x17ba00ec205016e))) (q (q (w 0xae00086b700ae 0x1b2c36081c1021d 0x3a40e086da8083 0xd8c020840b0d8e) (w 0x17c2015c02b0806 0x10617186cd002a 0xa7c2f780150101 0x116015800d0006)) (q (w 0xc60bd80310bc9 0xcd43368403056a 0x11602280dd07e2 0x75a025c45b02b1) (w 0x18941da405784f6 0x2e419082710766 0xa441d187b080c3 0x6c404e82ed006a)))) (q (q (q (w 0x6240af8139017a 0x19ec35784d90c3a 0x1e62e786b30d5a 0xe8c034822500c5) (w 0x2740fd80350096 0x173c17580bd00f2 0x1aac25786b302d6 0x25a025c4c3001a)) (q (w 0x944072807d111e 0xf0c073802d059a 0x1f404c4063816e 0x14742888061009a) (w 0xb3403181c311c2 0xf0c40680e7005a 0xa7c02586b3016e 0x1ab433d8609001a))) (q (q (w 0x12e10886a70d5e 0x7417684790521 0x4e412c81b1040a 0x2dc39a815f0282) (w 0xb402f401d915e 0x4e412c801d088a 0x2dc39a815f0282 0x17b402586b5115e)) (q (w 0x1ab433d86af0d52 0x84402286690d4e 0x12e08e83bc803b 0x11ec1cf83d70182) (w 0x4e2026c4fb0c12 0x17e0ee81c90646 0x1d402e806905a5 0x26a02ec0c500ee))))) (q (q (q (q (w 0x141c03684f90612 0x27402e813b02ee 0xccc02a80c50c12 0xe7c10282510b9e) (w 0x1acc006804d0d6a 0x7402286690bda 0x7420586b2803b 0x27a00ec0450d5a)) (q (w 0x24c04281190cc6 0x116005802d089e 0x118c0a5836d0c55 0x4c138823d04a2) (w 0x24c0d681d48027 0x6e412281df021a 0x3bc0e8404d8332 0x24c43381fb00f6))) (q (q (w 0xdd4416838d0116 0x17bc026817b0a06 0x740dc81990016 0x41f886b70cfe) (w 0x111403d8516809b 0x43409b4005800a 0x6640dc800903be 0x118c0c585468013)) (q (w 0xb41e180450a22 0x111412c800b059a 0x24a016c38b04de 0x2435c802d00fe) (w 0x433f86bd0016 0x17bc160817b043a 0xfc435d86c10002 0x74000804d0422)))) (q (q (q (w 0xdd43ad88d0805b 0xb640048362808b 0x60a004c02d003a 0x77c08680d703b6) (w 0x182400e81b90332 0x11143aa40098012 0x7630781c70c2e 0xb6363831f0d6d)) (q (w 0xcc078856903a5 0xfbc1f683df0202 0xa0426b83cb0886 0x98c24884950676) (w 0xd3446882010412 0xce25a8375008a 0x8a022c1450191 0x51402a8045033e))) (q (q (w 0xb143d6404d82e6 0x130c14a837b0492 0x5a400e805d89fa 0xcc02e817a803b) (w 0x5cc0ab85ef010e 0x2401e802d0bbe 0x1aec35e800d053e 0x7141a440338002)) (q (w 0x11143fa84df0922 0x17600080d10ef6 0x1740bd80290039 0x5cc00080330d72) (w 0xa7c004803d005a 0x1ac133401d801a 0xb400e840b0d76 0x3414f8009007a))))))))) (q (q (q (q (q (q (q (w 0xce001803e803b 0x4b200ec009003a 0x10a01fc14500aa 0x183a021c38702ea) (w 0xf40218617000a 0x740ba800d053e 0x1f8c0bd40058012 0x182c3f583b5070e)) (q (w 0x17bc2e880b50642 0x10c16c405d8002 0x55c01f832d00ba 0xb400e817501ea) (w 0x3414f8009007a 0x182a01fc0090066 0x5d4002822100e6 0xa7c01e8033005a))) (q (q (w 0xfc1b18001001a 0x3a002c009003a 0x2d4049807d0156 0x1ad42e786a70bda) (w 0x19ec3578029009a 0x1aa4006829f007a 0x18240048173000a 0x3e0068157000a)) (q (w 0x76066803b049d 0xee0b980a90c11 0x3e0048005001e 0xc6426f81fb0049) (w 0x6c07f80bf06ee 0x18bc089886d0a02 0xa435a86a7088a 0x1abc35481730c12)))) (q (q (q (w 0xa7c004803d0816 0x3c35583c3001a 0x1401d80050d5a 0x10c304400d8012) (w 0x160048005001a 0x199c33a842107e1 0xf1c0a780068013 0x42f7400d8222)) (q (w 0x1ae2007c00d0836 0x182c1b4812704d2 0xdb41b9838d072a 0x1a74429842106d6) (w 0x19fc35e86c10986 0x23b4087817b037e 0x13c4365401b816e 0x3c00d869b0d6e))) (q (q (w 0x12004c0050012 0x4942f7400d801a 0x5ec27d80a502aa 0x3435c82fb04d2) (w 0x37434c86c10842 0x2600280090006 0x424255812f0575 0xe0c01a87610742)) (q (w 0x182c26181e90432 0x70443c810f02f6 0x1040028171078e 0x1c2c006c009053e) (w 0x1ada007c5ef0002 0x9604380010882 0x23b408781870d81 0x3c006802505d2))))) (q (q (q (q (w 0xcd40188314801b 0x5c4006866d07e2 0x12a006c0050012 0xe7c06084a504aa) (w 0x130c0528155043a 0x17bc00a817b09f6 0xc0028009053e 0x2600680dd001a)) (q (w 0x1f5c39d81450ba1 0x17bc18387e1071a 0x1adc36084fd032e 0x24002810f02f6) (w 0x1ae41638698801b 0x3e201814f0002 0x6842548111000d 0x100c00781ba800f))) (q (q (w 0x3e0048005000e 0x92c02981350045 0x12a41f2847101ae 0x4440d084a1006e) (w 0xdd4007817102e6 0x4aa007c009000a 0x425484030756 0x1400786b70342)) (q (w 0x145a006c00d0012 0xcc006400f810e 0x4440ef40098012 0x3600281b90332) (w 0x14c06b40098012 0x16c09d8076802b 0x640024023817a 0x5a012c0090d4e)))) (q (q (q (w 0x9642c981dd088a 0x5040c085350a92 0x81405b861d02ca 0x1a9c012817b0bda) (w 0x1aa433d86af0cd2 0x1a2200bc0090d66 0x1140698185071a 0x13cc0a785cf0d56)) (q (w 0x129c3578697000e 0x1e35381730342 0x4400380150129 0x6bc30486a7096e) (w 0x1acc00281730342 0x2435480090bda 0x11140994007802e 0x77426981e31216))) (q (q (w 0x118423f84870ea2 0x1db4186807b066e 0xee4051835d1126 0x2bc034838105a6) (w 0x11dc06b804f093e 0x1abc34b835b0842 0x9442e780cb0cf6 0xe7c25b8609040a)) (q (w 0x9435a86a7000e 0x4600486b30bda 0x9c08a839b06bd 0x35c02c81f700f6) (w 0x15414b80230702 0x32c00881710666 0x81412886090b9e 0x1435980070472)))))) (q (q (q (q (q (w 0x242f680250d6a 0x5cc00e821c800b 0x24002866909fe 0x1b02002c00d000e) (w 0x1b2a003c6d905e2 0xaf41a64009805a 0x2ec335400d8396 0xac00280f70023)) (q (w 0x125419d81e0802b 0x234426e82090896 0xa94007825703ba 0x5ec1ba85ef010e) (w 0x108c2ef8015096a 0x1aec00282e70d7a 0x1200ac00505ce 0x1e0048015000e))) (q (q (w 0x5ec102805f0a45 0x17bc0438619124e 0x19ac16a84130d7a 0x1c00186c10066) (w 0xd2003c0050422 0xbf435c400985d6 0x58c14b872b0706 0xc1c09c801b02b6)) (q (w 0x634172861911c6 0x1af400384c30022 0x21c35b82b10ba2 0x4600282e70bde) (w 0x1a641a782f70e99 0x126419d800d0852 0x2344221844b0d72 0x5ec1ba800f083a)))) (q (q (q (w 0x1adc2f780870022 0xb9c35e867f000e 0xfdc27c400d800a 0x3641cd82cf03be) (w 0x7342218263035e 0x45435c87110392 0x228c0bd832b040a 0x17bc08b8087073e)) (q (w 0xb9c00680330cd6 0x85a003c007000a 0x100c21387a90382 0xc000810f0d96) (w 0xe00280070d82 0x1f52003c06508ad 0x52c31584571082 0x1be445c84810626))) (q (q (w 0xd3423e814c801b 0x108c18e83750a2e 0x3e18988d10676 0x46196821301f5) (w 0x15a00ac07301e5 0xd14156401780a2 0x6e18e869d06ae 0x174423082eb0251)) (q (w 0x5ec009800d0986 0xdc41e4818d0cfe 0xb9c35b86bb0036 0x60a006c0050846) (w 0x4e403d815b0022 0x340d58207001e 0x1f340f685630372 0x90c2f7880702a6))))) (q (q (q (q (w 0x1af400586b7031a 0xb9c305800505ce 0xe1c00a400d800a 0x4142f781530c16) (w 0x3e17386b70cd6 0x3c00682b70bdd 0x1417386b70006 0x3b40b68532801b)) (q (w 0x48c08f84d50072 0x59c0b184c50902 0x7b40c682070272 0x5ec010860a801f) (w 0x90c2f78807001e 0x1af433f84230f9a 0xcc335800b031a 0x34001800505ce))) (q (q (w 0x1ea400f86d8801b 0x3436080010826 0x115a000c0050006 0xb3407184810632) (w 0x16c409c81a902ce 0x63c10181fd0d6a 0x238c05b861d0e6a 0x108c33d86af031a)) (q (w 0x1822001c5ed096e 0x173c061824d044e 0xe3414e873b02de 0x1f84428829509fa) (w 0xc33485ed0032 0x1435986a70d52 0x63c0b2400d8002 0x42c1c7834a801f)))) (q (q (q (w 0x1412009c31d0fca 0x15ac28783c5034e 0x4840bf80df04ea 0x12400987750efa) (w 0xa2c144831d02c2 0x1ac424180f88027 0x6d414480130896 0xc74024874d055a)) (q (w 0xd40a8883c8027 0x35c02880590686 0xc343ee4015813a 0x118401784870346) (w 0x23c1d0876d00ce 0x1dba00cc0bf006a 0x68c05681850996 0x2fc038806f033a))) (q (q (w 0x1b4221822e8037 0x614017847f0142 0x1db4033817908c2 0xd404780190742) (w 0x16400d830d065e 0x5414b80d700a2 0x2d42e780130d2e 0x1ad430480bf001e)) (q (w 0xd640018669001a 0x108c33d86af0bda 0x12dc00286a90d66 0x1202001c0010d4e) (w 0x59c166855f000e 0x1e0f687c7041e 0x189c11280090d55 0x4fc0a581470306))))))) (q (q (q (q (q (w 0xf9c05e809d000e 0x5ac2e788e3096e 0xc6435386af0c12 0x7ec381831d0d2e) (w 0x130c00183970c3a 0x17b405b84230d6a 0x1aa43598005031a 0xcfc13e40078002)) (q (w 0x1c3568297068e 0x1824381831d0d2e 0x18740b581fb0b9e 0x17b4354818d016e) (w 0xe5c00286b30846 0x435a84c30006 0x9fc1b283a6800f 0x1c33487e1052a))) (q (q (w 0x1e00086b50006 0x59c0b184c50ab5 0x81c29a820b03ea 0x2dc30e81650126) (w 0x26211818d11c6 0x3638a83870c11 0x7441d883870205 0x91a007c105099e)) (q (w 0x5e4061800d02fa 0xd1c00780d9023e 0x77c08082a30b9e 0x19a421181b9020a) (w 0xc2f680070012 0x19ec35986a70d52 0xe00080050d5e 0x1e00086b5124e)))) (q (q (q (w 0xee2004c0010bd9 0x35c03d808d0146 0x4e40f281dd06d6 0x1dfc1ad816308ee) (w 0x2c406d8423053e 0xd52006c5230e6a 0x142444d85771182 0x4e424c81b302ce)) (q (w 0x77448a805f0392 0x148c06d82050846 0x5c06b400f896e 0x36406f800f00f6) (w 0x3c268819a801f 0x173c1cf800d0d2e 0x148c05986ab0c12 0x19ec35787350d2a))) (q (q (w 0x1a9c00180070846 0x400480050d66 0x242425d851a801b 0xc27f800709ea) (w 0x132c0fd82a6801f 0xc27f84f5001e 0xb3c15783dc801f 0xc3422180d9077e)) (q (w 0x120434886970d56 0x173c023839d090e 0x1274251800f08c2 0xe7c1e680c710fe) (w 0x108c006866909fe 0x43598003000e 0x3a006c009000a 0x19a43dd80cf073e))))) (q (q (w 0x14359800d031a 0x42006c0010006 0x60c26286ab068e 0x7fc09c815b02ce) (w 0x18243e68243040e 0x1c357818d0016 0x40dc80050d66 0x1eec46f4007801a)) (q (w 0x77c0f381010b9e 0x1c33484ff020a 0x435984230372 0x2400680050006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h75 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2060365 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1507,(R Z2646 u123 123),(R Z3943 u14 14)⟩,⟨Z469,(R Z1763 u106 106),(R (R Z2881 u64 64) u184 184),(R Z4084 u107 107)⟩,⟨Z936,(R u101 Z1995 101),Z3306,Z936⟩,⟨Z1191,Z2359,Z3663,Z1191⟩⟩,⟨⟨(R u65 Z67 65),Z1539,(R u60 Z2664 60),Z3993⟩,⟨Z718,Z1819,(R u121 Z2934 121),Z4108⟩,⟨(R (R Z1013 u28 28) u148 148),Z2031,Z3384,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1220,(R u127 (R u79 Z2424 79) 127),Z3757,Z1220⟩⟩,⟨⟨Z156,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4025⟩,⟨(R u79 Z807 79),(R u37 Z1882 37),(R Z3129 u63 63),(R (R Z4129 u107 107) u120 120)⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),Z3519,(R u21 Z1077 21)⟩,⟨Z1294,Z2487,Z3868,Z1294⟩⟩,⟨⟨Z291,(R u101 (R u65 Z1704 65) 101),Z2806,Z4048⟩,⟨Z898,(R u101 Z1936 101),Z3199,Z4159⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3604,(R u21 Z1133 21)⟩,⟨(R u91 Z1421 91),Z2591,(R Z3922 u76 76),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1518,Z2650,(R (R Z3950 u14 14) u106 106)⟩,⟨Z479,Z1773,(R (R Z2885 u64 64) u184 184),Z4088⟩,⟨(R Z957 u27 27),(R u101 Z2000 101),Z3319,(R Z957 u27 27)⟩,⟨Z1197,Z2371,Z3670,Z1197⟩⟩,⟨⟨(R u65 Z71 65),Z1543,Z2676,Z4001⟩,⟨(R u79 (R u75 Z751 75) 79),(R (R Z1842 u44 44) u164 164),(R u121 Z2943 121),(R Z4115 u106 106)⟩,⟨Z1022,Z2044,Z3475,Z1022⟩,⟨(R Z1231 u120 120),Z2439,Z3810,(R Z1231 u120 120)⟩⟩,⟨⟨Z161,(R Z1654 u95 95),Z2766,(R Z4030 u120 120)⟩,⟨Z817,(R u101 Z1891 101),(R u127 (R u121 Z3143 121) 127),Z4135⟩,⟨(R u21 Z1083 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3525,(R u21 Z1083 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2541,Z3898,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),Z1726,(R Z2827 u63 63),(R Z4068 u106 106)⟩,⟨Z904,(R u101 Z1941 101),Z3208,Z904⟩,⟨(R Z1154 u151 151),Z2325,Z3613,(R Z1154 u151 151)⟩,⟨(R (R Z1446 u76 76) u124 124),Z2610,(R Z3927 u76 76),(R (R Z1446 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1527,(R u60 Z2655 60),(R Z3954 u14 14)⟩,⟨Z576,Z1785,(R u57 Z2924 57),(R Z4096 u120 120)⟩,⟨(R u91 Z971 91),Z2017,Z3325,(R u91 Z971 91)⟩,⟨Z1202,Z2387,Z3742,Z1202⟩⟩,⟨⟨(R u1 Z101 1),Z1548,(R (R Z2695 u120 120) u124 124),Z4013⟩,⟨Z777,Z1861,(R u121 Z2979 121),(R Z4119 u106 106)⟩,⟨(R u21 Z1046 21),Z2052,Z3493,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817,(R u57 Z1242 57)⟩⟩,⟨⟨Z180,Z1659,Z2771,Z4038⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z3166,Z4142⟩,⟨(R u85 Z1108 85),(R (R (R Z2192 u11 11) u44 44) u171 171),Z3553,(R u85 Z1108 85)⟩,⟨Z1335,Z2560,(R Z3908 u107 107),Z1335⟩⟩,⟨⟨Z402,Z1734,(R u127 Z2850 127),Z4072⟩,⟨Z922,(R u37 Z1961 37),(R u127 (R Z3258 u123 123) 127),Z922⟩,⟨(R u85 Z1167 85),Z2335,Z3639,(R u85 Z1167 85)⟩,⟨(R u21 Z1456 21),(R Z2618 u179 179),(R Z3931 u76 76),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1533,Z2660,Z3981⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1813 u67 67) u107 107),(R u57 Z2928 57),(R Z4104 u107 107)⟩,⟨Z990,Z2025,Z3352,Z990⟩,⟨Z1213,(R u79 Z2412 79),Z3752,Z1213⟩⟩,⟨⟨Z149,Z1606,(R u37 (R u21 Z2719 21) 37),Z4021⟩,⟨Z797,Z1869,(R u57 Z3013 57),(R Z4125 u107 107)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3501,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2483,Z3824,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1678 1) 37),Z2796,Z4042⟩,⟨Z883,(R u37 Z1911 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4150 u120 120)⟩,⟨Z1128,(R (R (R (R Z2272 u76 76) u106 106) u107 107) u124 124),Z3561,Z1128⟩,⟨Z1339,(R (R Z2567 u58 58) u178 178),(R Z3914 u120 120),Z1339⟩⟩,⟨⟨(R u1 Z414 1),Z1751,Z2863,Z4080⟩,⟨Z926,(R u37 Z1973 37),(R u127 (R (R Z3263 u95 95) u123 123) 127),Z926⟩,⟨Z1182,Z2346,Z3645,Z1182⟩,⟨(R Z1496 u95 95),Z2630,(R Z3935 u76 76),(R Z1496 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1511,Z2647,(R Z3944 u14 14)⟩,⟨Z473,Z1765,(R Z2882 u184 184),Z4085⟩,⟨Z942,(R u101 Z1996 101),(R (R Z3316 u120 120) u124 124),Z942⟩,⟨Z1193,Z2365,Z3665,Z1193⟩⟩,⟨⟨(R u65 Z68 65),Z1540,(R u60 Z2665 60),(R Z3995 u106 106)⟩,⟨Z719,Z1822,(R u121 Z2939 121),(R Z4110 u120 120)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2033,Z3412,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1222,(R u127 (R u79 Z2428 79) 127),Z3765,Z1222⟩⟩,⟨⟨Z158,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4026⟩,⟨(R u79 Z811 79),(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3132 121) 127),(R Z4131 u107 107)⟩,⟨(R u21 Z1078 21),(R (R (R Z2112 u73 73) u106 106) u107 107),Z3521,(R u21 Z1078 21)⟩,⟨Z1296,(R u57 Z2490 57),Z3871,Z1296⟩⟩,⟨⟨Z293,Z1712,Z2812,Z4065⟩,⟨Z899,(R u101 Z1937 101),Z3204,(R Z4163 u120 120)⟩,⟨(R u21 Z1140 21),(R u37 Z2290 37),Z3608,(R u21 Z1140 21)⟩,⟨(R u91 Z1422 91),Z2592,(R Z3923 u76 76),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1521 u14 14),(R u60 Z2652 60),(R (R Z3951 u14 14) u107 107)⟩,⟨(R Z480 u14 14),Z1774,(R u57 Z2919 57),Z4090⟩,⟨(R Z962 u27 27),Z2009,Z3321,(R Z962 u27 27)⟩,⟨Z1199,Z2375,Z3689,Z1199⟩⟩,⟨⟨Z87,Z1544,Z2677,Z4003⟩,⟨(R u79 (R u75 Z755 75) 79),(R (R Z1843 u44 44) u164 164),(R u121 Z2944 121),(R Z4116 u106 106)⟩,⟨Z1040,Z2046,Z3488,Z1040⟩,⟨(R Z1233 u120 120),Z2444,Z3813,(R Z1233 u120 120)⟩⟩,⟨⟨Z163,(R Z1655 u95 95),Z2767,Z4032⟩,⟨Z818,(R u101 Z1894 101),(R u127 (R u121 Z3144 121) 127),(R Z4137 u120 120)⟩,⟨(R u21 Z1085 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3546,(R u21 Z1085 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2547,Z3900,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),Z1727,(R Z2830 u63 63),(R Z4069 u107 107)⟩,⟨Z906,Z1957,Z3209,Z906⟩,⟨(R u85 Z1156 85),Z2329,Z3632,(R u85 Z1156 85)⟩,⟨Z1447,Z2613,(R Z3928 u76 76),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1529,(R u60 Z2656 60),(R Z3955 u14 14)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1787,(R u57 Z2925 57),Z4099⟩,⟨(R u91 Z980 91),Z2019,Z3327,(R u91 Z980 91)⟩,⟨Z1203,(R (R Z2406 u15 15) u63 63),Z3746,Z1203⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1576 u15 15) u27 27) u63 63),(R (R Z2698 u120 120) u124 124),Z4017⟩,⟨Z794,Z1865,(R u121 Z2981 121),(R (R Z4120 u106 106) u120 120)⟩,⟨(R u21 Z1048 21),Z2055,Z3495,(R u21 Z1048 21)⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3820,(R u57 Z1245 57)⟩⟩,⟨⟨Z183,(R u37 (R u1 Z1666 1) 37),Z2776,(R Z4039 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z3168,(R Z4144 u120 120)⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u11 11) u44 44) u171 171),Z3557,(R u85 Z1109 85)⟩,⟨Z1336,(R (R Z2562 u58 58) u178 178),Z3910,Z1336⟩⟩,⟨⟨Z403,Z1735,Z2851,Z4073⟩,⟨Z923,(R u37 Z1969 37),(R u127 (R (R Z3259 u95 95) u123 123) 127),Z923⟩,⟨(R u85 Z1168 85),Z2340,Z3641,(R u85 Z1168 85)⟩,⟨(R u21 Z1458 21),(R Z2619 u179 179),(R Z3932 u76 76),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1536,(R u60 Z2661 60),Z3983⟩,⟨(R u79 Z647 79),(R (R Z1815 u67 67) u107 107),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4105⟩,⟨Z992,Z2026,Z3353,Z992⟩,⟨Z1214,(R u127 Z2416 127),Z3754,Z1214⟩⟩,⟨⟨Z150,Z1609,(R u37 (R u21 Z2720 21) 37),Z4022⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1873 37),Z3105,(R Z4126 u107 107)⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),Z3505,(R u85 Z1060 85)⟩,⟨(R u121 Z1268 121),Z2484,Z3825,(R u121 Z1268 121)⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1692 65) 101),Z2797,Z4043⟩,⟨Z894,(R u37 Z1913 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4152⟩,⟨Z1129,(R (R (R (R Z2273 u76 76) u106 106) u107 107) u124 124),Z3598,Z1129⟩,⟨Z1340,Z2588,Z3916,Z1340⟩⟩,⟨⟨Z459,Z1754,Z2869,(R Z4081 u106 106)⟩,⟨Z927,(R u101 Z1985 101),(R u127 Z3293 127),Z927⟩,⟨Z1187,(R Z2353 u14 14),Z3647,Z1187⟩,⟨Z1500,(R Z2641 u123 123),(R (R Z3936 u76 76) u120 120),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1513,Z2648,(R Z3946 u14 14)⟩,⟨Z474,Z1770,(R (R Z2883 u64 64) u184 184),Z4086⟩,⟨Z943,(R u101 Z1997 101),Z3317,Z943⟩,⟨Z1194,Z2369,Z3666,Z1194⟩⟩,⟨⟨(R u65 Z69 65),Z1541,Z2666,(R Z3997 u107 107)⟩,⟨Z720,Z1828,(R u121 Z2940 121),Z4112⟩,⟨(R (R Z1015 u28 28) u148 148),Z2035,Z3415,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1225,Z2435,Z3773,Z1225⟩⟩,⟨⟨Z159,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2764,Z4027⟩,⟨(R u79 Z812 79),(R u101 Z1889 101),(R u121 Z3137 121),Z4133⟩,⟨(R u21 Z1080 21),Z2135,Z3522,(R u21 Z1080 21)⟩,⟨Z1305,Z2511,Z3872,Z1305⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1723,Z2813,Z4066⟩,⟨Z901,(R u101 Z1938 101),Z3206,Z901⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3610,(R u21 Z1142 21)⟩,⟨(R u91 Z1425 91),Z2593,(R Z3925 u76 76),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R Z1524 u14 14),Z2653,(R Z3952 u14 14)⟩,⟨Z502,Z1782,(R u57 Z2921 57),Z4093⟩,⟨(R u91 Z967 91),Z2011,Z3322,(R u91 Z967 91)⟩,⟨Z1200,Z2382,Z3690,Z1200⟩⟩,⟨⟨(R u1 Z91 1),Z1545,Z2683,Z4006⟩,⟨(R u79 (R u75 Z761 75) 79),(R (R Z1844 u44 44) u164 164),(R (R u121 Z2945 121) u123 123),(R Z4117 u106 106)⟩,⟨Z1041,Z2048,Z3489,Z1041⟩,⟨(R Z1234 u120 120),Z2450,Z3814,(R Z1234 u120 120)⟩⟩,⟨⟨Z164,(R Z1656 u95 95),Z2768,Z4035⟩,⟨Z819,(R u101 Z1898 101),(R u121 Z3150 121),Z4139⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3547,(R u85 Z1104 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2551,Z3901,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z375 u136 136),Z1729,(R Z2832 u63 63),Z4070⟩,⟨Z908,(R u37 Z1959 37),Z3210,Z908⟩,⟨(R u85 Z1158 85),Z2330,Z3635,(R u85 Z1158 85)⟩,⟨(R u21 Z1449 21),(R Z2615 u179 179),(R (R Z3929 u76 76) u106 106),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1530,(R u60 Z2658 60),(R (R Z3957 u14 14) u120 120)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1788,(R u57 Z2926 57),Z4100⟩,⟨(R (R Z985 u67 67) u81 81),Z2020,Z3328,(R (R Z985 u67 67) u81 81)⟩,⟨Z1205,(R (R Z2408 u15 15) u63 63),Z3749,Z1205⟩⟩,⟨⟨Z141,(R (R (R Z1578 u15 15) u27 27) u63 63),(R u37 (R u21 Z2710 21) 37),Z4019⟩,⟨Z795,Z1866,(R u60 (R u57 Z3001 57) 60),(R Z4122 u106 106)⟩,⟨(R u21 Z1050 21),(R Z2060 u120 120),Z3496,(R u21 Z1050 21)⟩,⟨(R u57 Z1254 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3821,(R u57 Z1254 57)⟩⟩,⟨⟨Z186,(R u37 (R u1 Z1672 1) 37),Z2777,(R Z4040 u107 107)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z3178,Z4146⟩,⟨(R u85 Z1111 85),(R (R (R Z2194 u11 11) u44 44) u171 171),Z3559,(R u85 Z1111 85)⟩,⟨Z1337,(R (R Z2563 u58 58) u178 178),Z3911,Z1337⟩⟩,⟨⟨Z404,Z1737,(R u127 Z2852 127),(R Z4075 u120 120)⟩,⟨Z924,(R u37 Z1970 37),(R u127 (R (R Z3260 u95 95) u123 123) 127),Z924⟩,⟨(R u85 Z1171 85),Z2341,Z3642,(R u85 Z1171 85)⟩,⟨(R u21 Z1462 21),Z2626,(R Z3933 u76 76),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1537,(R u60 Z2662 60),Z3987⟩,⟨(R u79 Z648 79),(R (R Z1817 u67 67) u107 107),(R u121 Z2931 121),Z4106⟩,⟨Z1001,Z2028,Z3357,Z1001⟩,⟨Z1216,(R u79 Z2417 79),Z3755,Z1216⟩⟩,⟨⟨Z151,Z1620,(R u101 (R u85 Z2736 85) 101),(R Z4023 u106 106)⟩,⟨(R u79 Z805 79),(R u37 Z1875 37),(R u57 Z3111 57),(R Z4127 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2074 57),Z3506,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2485,Z3854,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z288,(R u101 (R u65 Z1698 65) 101),(R Z2802 u120 120),Z4044⟩,⟨Z896,(R u101 Z1932 101),(R (R Z3183 u58 58) u190 190),(R Z4154 u120 120)⟩,⟨(R u21 Z1130 21),Z2276,Z3601,(R u21 Z1130 21)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2589,(R (R Z3918 u14 14) u76 76),(R u91 (R u75 Z1375 75) 91)⟩⟩,⟨⟨Z462,Z1757,Z2875,(R Z4082 u106 106)⟩,⟨Z929,(R u101 Z1986 101),(R u127 Z3294 127),Z929⟩,⟨Z1188,(R Z2354 u14 14),Z3651,Z1188⟩,⟨Z1501,(R Z2642 u123 123),(R Z3938 u76 76),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1515,(R u60 Z2649 60),(R Z3947 u14 14)⟩,⟨Z475,Z1771,(R (R Z2884 u64 64) u184 184),Z4087⟩,⟨Z946,(R u101 Z1998 101),Z3318,Z946⟩,⟨Z1195,Z2370,Z3668,Z1195⟩⟩,⟨⟨(R u65 Z70 65),Z1542,(R u60 Z2667 60),Z3999⟩,⟨Z723,(R (R Z1839 u44 44) u164 164),(R u121 Z2941 121),(R (R Z4114 u106 106) u107 107)⟩,⟨Z1019,Z2042,Z3418,Z1019⟩,⟨(R Z1230 u120 120),Z2437,Z3774,(R Z1230 u120 120)⟩⟩,⟨⟨Z160,(R Z1653 u95 95),Z2765,Z4028⟩,⟨(R u79 Z813 79),(R u101 Z1890 101),(R u121 Z3138 121),Z4134⟩,⟨(R u21 Z1081 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3524,(R u21 Z1081 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2516 121),(R Z3895 u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),Z1724,Z2816,Z4067⟩,⟨Z903,(R u101 Z1939 101),Z3207,Z903⟩,⟨(R u21 Z1144 21),(R u101 Z2320 101),Z3612,(R u21 Z1144 21)⟩,⟨Z1431,Z2594,(R Z3926 u76 76),Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1525 u14 14),Z2654,(R Z3953 u14 14)⟩,⟨(R (R (R Z508 u73 73) u76 76) u106 106),Z1784,(R u57 Z2923 57),(R Z4095 u120 120)⟩,⟨Z969,Z2016,Z3323,Z969⟩,⟨Z1201,Z2383,Z3691,Z1201⟩⟩,⟨⟨(R u1 Z92 1),Z1546,Z2689,(R Z4009 u120 120)⟩,⟨(R (R u79 Z774 79) u95 95),Z1858,(R u121 Z2977 121),(R Z4118 u106 106)⟩,⟨(R u21 Z1044 21),Z2050,Z3491,(R u21 Z1044 21)⟩,⟨Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816,Z1235⟩⟩,⟨⟨Z179,(R Z1657 u95 95),Z2770,Z4036⟩,⟨Z823,(R u101 (R Z1904 u69 69) 101),Z3158,Z4141⟩,⟨(R u85 Z1107 85),(R (R Z2191 u44 44) u171 171),Z3550,(R u85 Z1107 85)⟩,⟨Z1325,Z2557,(R Z3907 u106 106),Z1325⟩⟩,⟨⟨Z401,Z1732,(R u127 Z2849 127),Z4071⟩,⟨Z920,(R u37 Z1960 37),(R u127 Z3239 127),Z920⟩,⟨(R u85 Z1159 85),Z2332,Z3637,(R u85 Z1159 85)⟩,⟨(R u21 Z1452 21),(R Z2616 u179 179),(R (R Z3930 u76 76) u107 107),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1532,Z2659,(R Z3959 u14 14)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1797,(R u57 Z2927 57),(R Z4103 u106 106)⟩,⟨Z989,Z2023,Z3351,Z989⟩,⟨Z1206,(R u127 Z2411 127),Z3750,Z1206⟩⟩,⟨⟨Z146,(R (R (R Z1579 u15 15) u27 27) u63 63),(R u37 (R u21 Z2716 21) 37),Z4020⟩,⟨Z796,Z1867,(R u60 (R u57 Z3002 57) 60),(R Z4124 u107 107)⟩,⟨(R u21 Z1057 21),Z2064,Z3500,(R u21 Z1057 21)⟩,⟨(R Z1256 u27 27),Z2473,Z3823,(R Z1256 u27 27)⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u37 (R u1 Z1677 1) 37),Z2778,Z4041⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4148⟩,⟨(R u85 Z1112 85),(R (R (R Z2195 u11 11) u44 44) u171 171),Z3560,(R u85 Z1112 85)⟩,⟨Z1338,(R (R Z2565 u58 58) u178 178),Z3912,Z1338⟩⟩,⟨⟨Z405,Z1750,(R Z2855 u120 120),Z4077⟩,⟨Z925,(R u37 Z1972 37),(R u127 (R (R Z3262 u95 95) u123 123) 127),Z925⟩,⟨(R Z1180 u95 95),Z2343,Z3644,(R Z1180 u95 95)⟩,⟨(R u85 Z1481 85),Z2627,(R Z3934 u76 76),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1538,Z2663,Z3990⟩,⟨Z654,Z1818,(R u121 Z2932 121),Z4107⟩,⟨(R (R Z1011 u28 28) u148 148),Z2030,Z3359,(R (R Z1011 u28 28) u148 148)⟩,⟨Z1219,(R u127 (R u79 Z2418 79) 127),Z3756,Z1219⟩⟩,⟨⟨Z155,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),(R Z4024 u107 107)⟩,⟨(R u79 Z806 79),(R u37 Z1879 37),(R u57 Z3112 57),(R Z4128 u107 107)⟩,⟨Z1076,(R u57 Z2076 57),Z3517,Z1076⟩,⟨Z1288,Z2486,Z3866,Z1288⟩⟩,⟨⟨Z290,(R u101 (R u65 Z1703 65) 101),(R Z2803 u120 120),(R Z4046 u120 120)⟩,⟨Z897,(R u101 Z1933 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4158⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3602,(R u21 Z1131 21)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2590,(R Z3920 u76 76),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩⟩,⟨⟨Z463,(R Z1760 u106 106),(R (R Z2880 u64 64) u184 184),(R Z4083 u107 107)⟩,⟨(R Z932 u81 81),(R u101 Z1987 101),(R u127 Z3300 127),(R Z932 u81 81)⟩,⟨Z1189,Z2358,Z3661,Z1189⟩,⟨Z1504,(R Z2644 u123 123),(R Z3941 u14 14),Z1504⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
