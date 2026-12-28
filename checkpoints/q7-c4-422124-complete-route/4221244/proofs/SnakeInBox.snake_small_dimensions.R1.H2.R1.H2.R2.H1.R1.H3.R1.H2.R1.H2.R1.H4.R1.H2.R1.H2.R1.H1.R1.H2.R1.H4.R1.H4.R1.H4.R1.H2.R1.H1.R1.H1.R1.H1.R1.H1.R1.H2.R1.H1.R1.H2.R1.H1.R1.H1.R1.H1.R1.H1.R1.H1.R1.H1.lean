import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076012 : Store4 := (node (node (node (node (node (lf 57349) (lf 12886417576) (lf 1859683) (lf 126458870415456)) (node (lf 10403111059) (lf 35738356162593) (lf 139104127590605) (lf 10403111059)) (node (lf 10773348927599370608644) (lf 647245) (lf 16577781975) (lf 10773348927599370608644)) (node (lf 12819226791) (lf 679955) (lf 3178821) (lf 12819226791))) (node (node (lf 13221601413) (lf 33539064504349) (lf 8707908163813707907236) (lf 13221601413)) (node (lf 188423) (lf 55530505183301) (lf 16040911023) (lf 188423)) (node (lf 127005338443943) (lf 15906480325) (lf 1139548161054703836) (lf 127005338443943)) (node (lf 35737416572945) (lf 9076798002144061472918) (lf 3309923) (lf 35737416572945))) (node (node (lf 11208417415) (lf 106115557187741) (lf 9076843046387410583718) (lf 11208417415)) (node (lf 8117414157133615939724) (lf 56629748359175) (lf 1085498367919587504) (lf 8117414157133615939724)) (node (lf 1433773) (lf 16040714383) (lf 3195139) (lf 1433773)) (node (lf 132504104607913) (lf 123709890863261) (lf 1376296) (lf 132504104607913))) (node (node (lf 112711552966797) (lf 9298023808194401697948) (lf 68727060930661) (lf 112711552966797)) (node (lf 106113677893777) (lf 1646665) (lf 2007219) (lf 106113677893777)) (node (lf 15906349229) (lf 114912858284177) (lf 3326245) (lf 15906349229)) (node (lf 32988906012692) (lf 15101321431) (lf 138550545711156) (lf 32988906012692)))) (node (node (node (lf 1204357) (lf 8254890043) (lf 15436906723) (lf 138553766936676)) (node (lf 3556941843) (lf 35738289045536) (lf 1135039063399170220) (lf 3556941843)) (node (lf 125905424130181) (lf 1794253) (lf 1702428837122097210) (lf 125905424130181)) (node (lf 16040452239) (lf 671812) (lf 3211591) (lf 16040452239))) (node (node (lf 1105927) (lf 35738221977629) (lf 1892455) (lf 1105927)) (node (lf 10134634630) (lf 6778560517) (lf 62129856946257) (lf 10134634630)) (node (lf 1384489) (lf 8707854109071898083468) (lf 9335178535360133824700) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 15034163400) (lf 3309933) (lf 91882494582086001678942224))) (node (node (lf 40134925950983) (lf 106115557138605) (lf 128108608659657) (lf 40134925950983)) (node (lf 6375858209) (lf 12027736546106405347334) (lf 1085497268139327664) (lf 6375858209)) (node (lf 1417261) (lf 62128917192783) (lf 3326211) (lf 1417261)) (node (lf 434227) (lf 1135028616763637916) (lf 1753174) (lf 434227))) (node (node (lf 2951695242168969052172) (lf 4362592315) (lf 68727060930605) (lf 2951695242168969052172)) (node (lf 105563922071696) (lf 43985364631620) (lf 2056419) (lf 105563922071696)) (node (lf 3288719399) (lf 132505178579145) (lf 3162411) (lf 3288719399)) (node (lf 6936804533563976614036) (lf 1843297) (lf 125357211287616) (lf 6936804533563976614036)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 59930162274341) (lf 2483101701)) (node (lf 3556941829) (lf 106115288670369) (lf 62129856897071) (lf 3556941829)) (node (lf 1368103) (lf 5436448837) (lf 2056411) (lf 1368103)) (node (lf 62125695688745) (lf 1761367) (lf 3195211) (lf 62125695688745))) (node (node (lf 2617434119) (lf 68723839311901) (lf 60480052543558) (lf 2617434119)) (node (lf 102265051635858) (lf 112163609419908) (lf 62129789829168) (lf 102265051635858)) (node (lf 26391030841352) (lf 7449747535) (lf 137455464202462) (lf 26391030841352)) (node (lf 106114751783057) (lf 549490837693284378) (lf 3252619) (lf 106114751783057))) (node (node (lf 9740205138888510980100) (lf 139101174472877) (lf 128108608430249) (lf 9740205138888510980100)) (node (lf 4362346525) (lf 113812943986823) (lf 811091) (lf 4362346525)) (node (lf 4094009381) (lf 53331750395921) (lf 3326217) (lf 4094009381)) (node (lf 417811) (lf 53332690001999) (lf 1966192) (lf 417811))) (node (node (lf 7674638256168252833928) (lf 516155) (lf 13429788193594314162220) (lf 7674638256168252833928)) (node (lf 55528357437477) (lf 114912455614661) (lf 1859763) (lf 55528357437477)) (node (lf 3154436111) (lf 132506252353737) (lf 3309867) (lf 3154436111)) (node (lf 9002857884217955877012) (lf 53332622835744) (lf 117661166649416) (lf 9002857884217955877012)))) (node (node (node (lf 4630814725) (lf 1548349) (lf 59380406452260) (lf 4630814725)) (node (lf 85771907383428) (lf 869299194036617376) (lf 132507192058031) (lf 85771907383428)) (node (lf 56627600613383) (lf 14027432133) (lf 8389607532) (lf 56627600613383)) (node (lf 26941055115281) (lf 47834259308566) (lf 3178833) (lf 26941055115281))) (node (node (lf 10134560903) (lf 68723570745373) (lf 131407277777095) (lf 10134560903)) (node (lf 103914654638235) (lf 56630151028807) (lf 132507192107217) (lf 103914654638235)) (node (lf 8560118009301034123428) (lf 14027448519) (lf 135255903944894) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 139103322218715) (lf 1179664) (lf 132503030833321))) (node (node (lf 900799099506311300) (lf 139100905971869) (lf 132506789159081) (lf 900799099506311300)) (node (lf 6510092321) (lf 127008023109831) (lf 2023669) (lf 6510092321)) (node (lf 12685025453) (lf 62128917192721) (lf 3178789) (lf 12685025453)) (node (lf 102266662445202) (lf 6376054863) (lf 123155772080156) (lf 102266662445202))) (node (node (lf 3422740499) (lf 105565935583406) (lf 132507057823917) (lf 3422740499)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 16980549813) (lf 55528894341157)) (node (lf 4058562945784431820814) (lf 8855378520966094717072) (lf 3178813) (lf 4058562945784431820814)) (node (lf 3355754518) (lf 8302034753247350751392) (lf 125358687682646) (lf 3355754518))))) (node (node (node (node (lf 155655) (lf 1531963) (lf 6913040483) (lf 131956428636256)) (node (lf 1220629) (lf 35738221944865) (lf 139104127590573) (lf 1220629)) (node (lf 99517413531813) (lf 745549) (lf 2056315) (lf 99517413531813)) (node (lf 11745419407) (lf 14698602707) (lf 3227973) (lf 11745419407))) (node (node (lf 11074183301) (lf 68723570860085) (lf 9003056068993060733092) (lf 11074183301)) (node (lf 5838659591) (lf 6778593349) (lf 16040714415) (lf 5838659591)) (node (lf 127004935774343) (lf 13758931085) (lf 1139548161054703804) (lf 127004935774343)) (node (lf 62126769446953) (lf 9076798001593970114710) (lf 3342691) (lf 62126769446953))) (node (node (lf 13355901063) (lf 139101174472891) (lf 9076870068535266164902) (lf 13355901063)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 8892402629997261095088) (lf 8117414157133615890572)) (node (lf 1532077) (lf 1712209) (lf 3227907) (lf 1532077)) (node (lf 132503030800529) (lf 139103322218653) (lf 1474612) (lf 132503030800529))) (node (node (lf 113811198713999) (lf 9298023808193998979228) (lf 62129722662989) (lf 113811198713999)) (node (lf 123705863938193) (lf 40136939708425) (lf 2056439) (lf 123705863938193)) (node (lf 15906218125) (lf 132506252353743) (lf 3211559) (lf 15906218125)) (node (lf 29140413874196) (lf 15101321423) (lf 109964048269376) (lf 29140413874196)))) (node (node (node (lf 1204359) (lf 4228341787) (lf 1876069) (lf 131956831289446)) (node (lf 29139004465157) (lf 35738154827808) (lf 1135037413527748780) (lf 29139004465157)) (node (lf 125906229502117) (lf 1794255) (lf 2072827) (lf 125906229502117)) (node (lf 1450033) (lf 671764) (lf 3227975) (lf 1450033))) (node (node (lf 1543577607) (lf 68723839311925) (lf 61029808365639) (lf 1543577607)) (node (lf 1269787) (lf 11953940561512800755716) (lf 62129856946225) (lf 1269787)) (node (lf 26940786663461) (lf 1695823) (lf 1139544861982818492) (lf 26940786663461)) (node (lf 91882494649641645491191824) (lf 1794139) (lf 3342701) (lf 91882494649641645491191824))) (node (node (lf 40134925950981) (lf 106115557138589) (lf 128108608659625) (lf 40134925950981)) (node (lf 6375858199) (lf 12027736550504854511622) (lf 1007715) (lf 6375858199)) (node (lf 3288703013) (lf 53331750412305) (lf 3350935) (lf 3288703013)) (node (lf 3959857203) (lf 1826911) (lf 1835104) (lf 3959857203))) (node (node (lf 7674638247921714299016) (lf 4362592303) (lf 68726792429645) (lf 7674638247921714299016)) (node (lf 123156108116112) (lf 40136872591368) (lf 2056403) (lf 123156108116112)) (node (lf 4228259887) (lf 114912724066449) (lf 3195179) (lf 4228259887)) (node (lf 9002857885867424759972) (lf 53332689952801) (lf 126456722931776) (lf 9002857885867424759972)))) (node (node (node (lf 4630585349) (lf 16845873339) (lf 59380406698052) (lf 4630585349)) (node (lf 10182836931262867980292) (lf 869299194305118384) (lf 1648379043718479918) (lf 10182836931262867980292)) (node (lf 3154452519) (lf 7315529805) (lf 2056379) (lf 3154452519)) (node (lf 35737416622097) (lf 52232641372183) (lf 3244363) (lf 35737416622097))) (node (node (lf 4764917767) (lf 33538661785629) (lf 60480052543526) (lf 4764917767)) (node (lf 119859250946194) (lf 125358017388676) (lf 62129789599792) (lf 119859250946194)) (node (lf 26391030824968) (lf 6375989319) (lf 137455464202430) (lf 26391030824968)) (node (lf 132504104607919) (lf 14967087323) (lf 3187075) (lf 132504104607919))) (node (node (lf 110510650499207) (lf 139101174472861) (lf 132506789388489) (lf 110510650499207)) (node (lf 6509830173) (lf 127008023060679) (lf 811059) (lf 6509830173)) (node (lf 7315234853) (lf 62128917192777) (lf 3178773) (lf 7315234853)) (node (lf 12550840499) (lf 6510338135) (lf 2064508) (lf 12550840499))) (node (node (lf 1543675923) (lf 516143) (lf 13429788191944442740780) (lf 1543675923)) (node (lf 29139809902597) (lf 119311039013063) (lf 1728691) (lf 29139809902597)) (node (lf 7449468967) (lf 123709085524113) (lf 3326251) (lf 7449468967)) (node (lf 9002857885867424645268) (lf 6510215200) (lf 123158724870216) (lf 9002857885867424645268)))) (node (node (node (lf 10000343173) (lf 35738222026805) (lf 130307766132933) (lf 10000343173)) (node (lf 1237015) (lf 869298094524989600) (lf 16175194319) (lf 1237015)) (node (lf 6912598055) (lf 14832771277) (lf 68727664902204) (lf 6912598055)) (node (lf 62125695672361) (lf 9076798002144061571270) (lf 3293521) (lf 62125695672361))) (node (node (lf 13355786375) (lf 95507501207548606221221916) (lf 131407143297191) (lf 13355786375)) (node (lf 121506840682645) (lf 43435608825863) (lf 132507192074449) (lf 121506840682645)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 1126035162746568894) (lf 8560081976655523119240)) (node (lf 106114751766673) (lf 123709890977949) (lf 117657408552976) (lf 106114751766673))) (node (node (lf 86321394720901) (lf 139100905906333) (lf 1049465172316979368) (lf 86321394720901)) (node (lf 53328528777233) (lf 127008023044231) (lf 2056437) (lf 53328528777233)) (node (lf 15906250925) (lf 101553901283135817486237712) (lf 3195173) (lf 15906250925)) (node (lf 1482805) (lf 123710025195735) (lf 125354795368476) (lf 1482805))) (node (node (lf 10134659219) (lf 1581121) (lf 139104396091597) (lf 10134659219)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 16443547829) (lf 55528894275589)) (node (lf 11879702695) (lf 1728595) (lf 3277117) (lf 11879702695)) (node (lf 4161060886) (lf 1013431976714764448) (lf 126458199326806) (lf 4161060886))))) (node (node (node (node (lf 141838207991812) (lf 4228358203) (lf 194620404039779) (lf 138553498501216)) (node (lf 29139004465171) (lf 35738289143856) (lf 130307497500845) (lf 29139004465171)) (node (lf 125905692598437) (lf 181425459019852) (lf 8389615707) (lf 125905692598437)) (node (lf 16040452263) (lf 14430134419) (lf 3293509) (lf 16040452263))) (node (node (lf 13221666949) (lf 68723570860061) (lf 9003074083391570215076) (lf 13221666949)) (node (lf 712727) (lf 4899512325) (lf 1080995317645164718) (lf 712727)) (node (lf 95668787273862) (lf 15906611405) (lf 1139548161054572732) (lf 95668787273862)) (node (lf 62125695639569) (lf 123709622509769) (lf 3178861) (lf 62125695639569))) (node (node (lf 13356032135) (lf 139100906021045) (lf 9076870067985174806694) (lf 13356032135)) (node (lf 4228128791) (lf 56630687883271) (lf 1085498367919390896) (lf 4228128791)) (node (lf 1532079) (lf 53331750412361) (lf 3252619) (lf 1532079)) (node (lf 8855234388183685070992) (lf 139103053652125) (lf 1572928) (lf 8855234388183685070992))) (node (node (lf 113261375774854) (lf 1564735) (lf 62129722662957) (lf 113261375774854)) (node (lf 123708011454621) (lf 44535120453641) (lf 2023635) (lf 123708011454621)) (node (lf 8707709976289488437388) (lf 132505178595473) (lf 3227943) (lf 8707709976289488437388)) (node (lf 32988905898004) (lf 14967070935) (lf 117660629778496) (lf 32988905898004)))) (node (node (node (lf 9798992004) (lf 8254906427) (lf 59930162520133) (lf 138553901154406)) (node (lf 1946329093) (lf 106115691421857) (lf 1957999) (lf 1946329093)) (node (lf 125906229436549) (lf 14631420108) (lf 16980599003) (lf 125906229436549)) (node (lf 35737416622121) (lf 5503483924) (lf 3342663) (lf 35737416622121))) (node (node (lf 2617319431) (lf 35738221912093) (lf 56631493189671) (lf 2617319431)) (node (lf 120407060603027) (lf 125907840344261) (lf 62129722499121) (lf 120407060603027)) (node (lf 26391030841380) (lf 5436465223) (lf 16577847487) (lf 26391030841380)) (node (lf 106114751783081) (lf 6376087635) (lf 3211631) (lf 106114751783081))) (node (node (lf 40134926016521) (lf 139101174472885) (lf 132506789404873) (lf 40134926016521)) (node (lf 6375858191) (lf 118211393167559) (lf 1007699) (lf 6375858191)) (node (lf 4094042157) (lf 53331750395977) (lf 3178761) (lf 4094042157)) (node (lf 3557187603) (lf 53332690034775) (lf 1867876) (lf 3557187603))) (node (node (lf 7674638256168252850316) (lf 532543) (lf 68726792429613) (lf 7674638256168252850316)) (node (lf 1351717) (lf 43985364631560) (lf 2056371) (lf 1351717)) (node (lf 7449485359) (lf 132506252353741) (lf 3244331) (lf 7449485359)) (node (lf 9002857885867424759956) (lf 6510329936) (lf 131954281152576) (lf 9002857885867424759956)))) (node (node (node (lf 2483200005) (lf 12819325083) (lf 59380406698020) (lf 2483200005)) (node (lf 99516339626131) (lf 869299194305118368) (lf 16175194343) (lf 99516339626131)) (node (lf 2751782919) (lf 7315497029) (lf 16846119099) (lf 2751782919)) (node (lf 62126769446959) (lf 51682885648454) (lf 3293515) (lf 62126769446959))) (node (node (lf 4765048839) (lf 68723570810925) (lf 56631426072614) (lf 4765048839)) (node (lf 1286173) (lf 1630279) (lf 62129655382064) (lf 1286173)) (node (lf 101716705222823) (lf 7449731143) (lf 137455464071358) (lf 101716705222823)) (node (lf 106114751766697) (lf 14832853147) (lf 3219847) (lf 106114751766697))) (node (node (lf 110512261111943) (lf 103915996946589) (lf 132506789388457) (lf 110512261111943)) (node (lf 4362346513) (lf 118210990497927) (lf 679987) (lf 4362346513)) (node (lf 7315365933) (lf 53331750363153) (lf 3227925) (lf 7315365933)) (node (lf 12148170899) (lf 6510338127) (lf 105563585773596) (lf 12148170899))) (node (node (lf 3422724115) (lf 12953575611) (lf 139104396091621) (lf 3422724115)) (node (lf 55528894308389) (lf 119310502109321) (lf 9224480056518695862450) (lf 55528894308389)) (node (lf 4228243471) (lf 132505178546321) (lf 3178801) (lf 4228243471)) (node (lf 4161159206) (lf 123709890961569) (lf 138551887888456) (lf 4161159206)))) (node (node (node (lf 11074084997) (lf 35738222026781) (lf 9003074085041039229124) (lf 11074084997)) (node (lf 188435) (lf 1613893) (lf 16175194287) (lf 188435)) (node (lf 6912532487) (lf 15906513101) (lf 8389607484) (lf 6912532487)) (node (lf 35737416605713) (lf 8191327264458147414166) (lf 3318163) (lf 35737416605713))) (node (node (lf 10134610055) (lf 95509714830349899919622172) (lf 9076870068535266394310) (lf 10134610055)) (node (lf 6936696433977169445004) (lf 56630687899719) (lf 132507057856721) (lf 6936696433977169445004)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 3162371) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 139103053766813) (lf 123154966773776) (lf 132504104607917))) (node (node (lf 95118293082253) (lf 7084401006900703232156) (lf 1080992019110232232) (lf 95118293082253)) (node (lf 53330676293661) (lf 963883583378350214) (lf 2007267) (lf 53330676293661)) (node (lf 12684992677) (lf 123709085573321) (lf 3227941) (lf 12684992677)) (node (lf 33538661720085) (lf 15101321435) (lf 126454307012636) (lf 33538661720085))) (node (node (lf 12013707411) (lf 35738356260913) (lf 139104396091565) (lf 12013707411)) (node (lf 10773132750418941878276) (lf 8560262138234951729288) (lf 2023655) (lf 10773132750418941878276)) (node (lf 12819243183) (lf 712787) (lf 3326269) (lf 12819243183)) (node (lf 106115288703145) (lf 1013431976714698912) (lf 138552827412566) (lf 106115288703145))))) (node (node (node (node (lf 1106053) (lf 4094124083) (lf 15504023779) (lf 126459138850916)) (node (lf 1946329107) (lf 35738289143840) (lf 1080994217999302828) (lf 1946329107)) (node (lf 125906229469349) (lf 1695949) (lf 8389615675) (lf 125906229469349)) (node (lf 16040583343) (lf 14698569875) (lf 3342661) (lf 16040583343))) (node (node (lf 13221798021) (lf 35738221977645) (lf 9003074085041038983332) (lf 13221798021)) (node (lf 5838659591) (lf 6778626117) (lf 1974385) (lf 5838659591)) (node (lf 126455515504774) (lf 15906480269) (lf 1139548160517701820) (lf 126455515504774)) (node (lf 62126769446929) (lf 14564376776) (lf 3244397) (lf 62126769446929))) (node (node (lf 22541129293831) (lf 139100906021021) (lf 132506789404901) (lf 22541129293831)) (node (lf 6375612439) (lf 12027664488512367419398) (lf 1085498367650955440) (lf 6375612439)) (node (lf 12483674284) (lf 62127843434569) (lf 3293443) (lf 12483674284)) (node (lf 1466419) (lf 1008927827197264028) (lf 1638472) (lf 1466419))) (node (node (lf 26940249612297) (lf 4362592315) (lf 68727060930637) (lf 26940249612297)) (node (lf 123708011454609) (lf 44535120437257) (lf 2023603) (lf 123708011454609)) (node (lf 1433647) (lf 123709085556937) (lf 3309863) (lf 1433647)) (node (lf 101716973740181) (lf 14967038159) (lf 123158187999296) (lf 101716973740181)))) (node (node (node (lf 1409359877) (lf 12819341499) (lf 55531981545509) (lf 1409359877)) (node (lf 3557007381) (lf 106115691389089) (lf 62129856897103) (lf 3557007381)) (node (lf 1026915284316102788) (lf 1679437) (lf 16980598971) (lf 1026915284316102788)) (node (lf 26941189333009) (lf 557076) (lf 3162443) (lf 26941189333009))) (node (node (lf 4764803079) (lf 68723839311917) (lf 61029808136231) (lf 4764803079)) (node (lf 120409073885339) (lf 125907571875973) (lf 62129789829200) (lf 120409073885339)) (node (lf 22542538801160) (lf 6376005711) (lf 16040845503) (lf 22542538801160)) (node (lf 132503030849705) (lf 8255168603) (lf 3285391) (lf 132503030849705))) (node (node (lf 9740061023700435124228) (lf 106115557073053) (lf 132506789404841) (lf 9740061023700435124228)) (node (lf 1318945) (lf 127007486189767) (lf 1007667) (lf 1318945)) (node (lf 7315267629) (lf 62128917192781) (lf 3211529) (lf 7315267629)) (node (lf 483379) (lf 6510338139) (lf 1884262) (lf 483379))) (node (node (lf 7674638256168252850312) (lf 4362592303) (lf 13429734148748914294828) (lf 7674638256168252850312)) (node (lf 29140078370853) (lf 43985364615176) (lf 1859795) (lf 29140078370853)) (node (lf 4228243495) (lf 123709085556881) (lf 3260715) (lf 4228243495)) (node (lf 9002839869819446395028) (lf 6510329888) (lf 138551351017536) (lf 9002839869819446395028)))) (node (node (node (lf 4630683653) (lf 16845856923) (lf 55531914428452) (lf 4630683653)) (node (lf 99516339626117) (lf 869299194305052832) (lf 132507192058063) (lf 99516339626117)) (node (lf 6912548903) (lf 5167947789) (lf 2072701) (lf 6912548903)) (node (lf 35737416605737) (lf 51682885648406) (lf 3342667) (lf 35737416605737))) (node (node (lf 9597689991) (lf 68723570810909) (lf 60480052314150) (lf 9597689991)) (node (lf 270233571774644236) (lf 47834058006599) (lf 132507192107241) (lf 270233571774644236)) (node (lf 6789194545579406164104) (lf 7449862223) (lf 137454927200446) (lf 6789194545579406164104)) (node (lf 97318390276241) (lf 9224371956933029675162) (lf 3309947) (lf 97318390276241))) (node (node (lf 110512261177481) (lf 139100905971885) (lf 128108474212521) (lf 110512261177481)) (node (lf 6509830161) (lf 127007083520135) (lf 67076786634802) (lf 6509830161)) (node (lf 11879686309) (lf 62127843385361) (lf 3326229) (lf 11879686309)) (node (lf 12550824083) (lf 6376087639) (lf 117658213859356) (lf 12550824083))) (node (node (lf 5570207763) (lf 12953575599) (lf 132507057823949) (lf 5570207763)) (node (lf 55528088969221) (lf 8560262142083443769540) (lf 16980549861) (lf 55528088969221)) (node (lf 7449600047) (lf 132506252353681) (lf 3244337) (lf 7449600047)) (node (lf 4161159190) (lf 1013431976714764496) (lf 123159664394326) (lf 4161159190)))) (node (node (node (lf 13221568645) (lf 68723839311931) (lf 9003074085041039229092) (lf 13221568645)) (node (lf 5838659603) (lf 5167980613) (lf 16040911055) (lf 5838659603)) (node (lf 10847144907794660253702) (lf 14832738501) (lf 8389492796) (lf 10847144907794660253702)) (node (lf 62126769446957) (lf 9076798002144061571222) (lf 3195235) (lf 62126769446957))) (node (node (lf 11208351879) (lf 106115557187765) (lf 9076870068535266394278) (lf 11208351879)) (node (lf 8117288054694580748428) (lf 47833655336967) (lf 1085498367919587536) (lf 8117288054694580748428)) (node (lf 163831125229612) (lf 16040845519) (lf 3187075) (lf 163831125229612)) (node (lf 106114751733905) (lf 139103322218701) (lf 1277980) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 9298023808194401697964) (lf 1941613) (lf 112710479126669)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 2007251) (lf 53330676293649)) (node (lf 15906218149) (lf 132505178595529) (lf 3309861) (lf 15906218149)) (node (lf 32988906012708) (lf 123710025162959) (lf 138548935098396) (lf 32988906012708))) (node (node (lf 14161191059) (lf 35738356260897) (lf 132507057627309) (lf 14161191059)) (node (lf 10773348923201055662084) (lf 8560262142083443769480) (lf 2023639) (lf 10773348923201055662084)) (node (lf 16040468655) (lf 745555) (lf 3350935) (lf 16040468655)) (node (lf 12416614568) (lf 1013431976446263456) (lf 125359358771296) (lf 12416614568))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344307c26d050d 0xb0c1e883948c23 0x7a427081f28587 0x7ce1be839683d3) (w 0xe5628c84cd0711 0x9d613a8277028d 0xe5e29584db0a4d 0x149e27f83e70735)) (q (w 0x14ae21a84d303f1 0x108621084dd084d 0x109e27284eb0a61 0x294309c1c903ed) (w 0x185e28585208c2b 0xe7a30cc37d0715 0x2941cc461b89fe 0xe7427283a08c3b))) (q (q (w 0xe862018430873b 0x13e4272c50b0a49 0x134420b461f849a 0x188e16984408c43) (w 0x18962e081fd0b89 0x7d2313c50b0a45 0x78a0b8c17502e2 0x11d41cb41758392)) (q (w 0x15c42ce85948c53 0x7b2315c13f060a 0x704149462d83aa 0x18c616a800c8c5f) (w 0x15ce09f854b0ae5 0x1492319c4d3082d 0xa2231ac25909f2 0x55c0a3463784ca)))) (q (q (q (w 0x18e623d839682af 0x11842e6463b878a 0x18fe22f83968c7b 0xe32320c50d076d) (w 0x15c409f464389aa 0xe1c05683b68ae3 0x1916230851e815b 0x14c228ac51509e9)) (q (w 0x1342dc46478a16 0x192e2d885428c93 0x51a326c0050ada 0x164a122c24504ae) (w 0x192e18280050c96 0x164a327c1c903bd 0x120420e46518b62 0x1956240841e8ca7))) (q (q (w 0x195e0eb850f09e9 0x51a32cc1c903e9 0x1522123c24704b6 0x1344209425b8a96) (w 0x18b22a5c3890a93 0x3d4096462d812a 0x197628684f48cb7 0x105a32fc08f0715)) (q (w 0xa8c2f1466181ea 0xd4c1f946638bd2 0x131c0ad84be8ccb 0x19a625f848b0ccf) (w 0xe22335c513028d 0xd0c1f9466d8546 0x19c622f85188cdf 0x150e2a285430009))))) (q (q (q (q (w 0x15160c0817b052d 0x1304263831d0915 0x19d610c851c8ce7 0x147233bc3830a29) (w 0xc5428c46798456 0x1936326813e8cf7 0x19e411584cf03c1 0x15b62b6813e8cf3)) (q (w 0x146233ec4d303e9 0x104a33fc38b099a 0x164c18246818996 0x1a0e11f81468b27) (w 0xe24342c4cd0a39 0x1a2615182e88d0f 0x7b2345c485083d 0x14f4002415d82ba))) (q (q (w 0xa741c4453d8a7e 0x1a3613681fa8a7f 0x7ea347c50b0a65 0x7240fc469184ca) (w 0x1a5602e806c8d27 0x1a5e0f084cf0a39 0x196234cc08f03c1 0x20c1c5469b84da)) (q (w 0x1a7e06983ee8d3b 0x97a350c4610a31 0x924341425f8422 0x9840a182628d07) (w 0x131c18e84c084c3 0x60e0c1806484c7 0xa6414a81b10d05 0xa6c0dd8274863b)))) (q (q (q (w 0xf6c1cd46a3852a 0x93c0a346a58706 0x3b40f442418482 0x1aa61e483f68d4f) (w 0xa62355c4d10869 0xd5c17742998366 0xa6a357c04d0d5b 0xc941fa848702b6)) (q (w 0xe621fac5230a4a 0x740f446ab8d56 0x10ec29d401d8036 0x1ac604186a68877) (w 0x1ace0c080410249 0xe6235ac4750a45 0x5f40ab42bd857a 0x1ade222845c82af))) (q (q (w 0x1ae626e84f103d5 0x1aee2298371098d 0xe7212dc25b0009 0x13417746bd87c2) (w 0x1b061ab84b48d7f 0x7ba361c4030865 0xf8430d415d82ba 0x1a9e10c86a68d8b)) (q (w 0x1742363c4030869 0x14ca364c5b9034a 0x1c04c46cb8cd6 0xd5c2dc46cd8016) (w 0x94412181468d9f 0x1b46203843c8487 0x14e429a849d0cd5 0x7dc13285348da7)))))) (q (q (q (q (q (w 0x160a36ac4cf0a06 0x194615583050ca2 0xa6a36bc46108ce 0x109236cc249037a) (w 0x138c29c46db89d2 0xa8c30445378a6e 0xfc0c145398bea 0x60e27b8654807f)) (q (w 0x1232ac0a50d19 0x150400245478a8e 0x15062b4813e800b 0x4fa2b4c56b027d) (w 0x163c182413f8ade 0x15be2c883048ad7 0xc122c7c5950609 0x168c20243058b2e))) (q (q (w 0x16562cf84048b23 0x1422202c5a10809 0x16cc2a045098b6e 0x15ae2d9856a8a83) (w 0x122adc5b50ab5 0x16d42b440058b6a 0x15be2da856e8ad3 0x15522cac5b50b29)) (q (w 0x16c42ae45558b62 0x15962d885648abb 0x162a2c1c5b10b05 0x16bc09f458b8b62) (w 0x16162ce8584827f 0x151a2cbc59d0b35 0x16742c745478b3a 0x15862bf85608b1f)))) (q (q (q (w 0x155a2a8c57f0aa1 0x15fc2be45578afe 0x15fe13686148afb 0x166e07a863303bd) (w 0x72e0e681cb0c99 0x7360f281e101e6 0x167613680a503ed 0x9e22cfc1c903c1)) (q (w 0x142c3238535030e 0xf641eb858e8b43 0x16be11886108b47 0x7aa2d8c0f503bd) (w 0x132c28c40238046 0xdfc32545b3882a 0xd3c1f945b58702 0x7a407684168b6f))) (q (q (w 0xe3c1c4808309a2 0xc940af84868c67 0x139c291852503d6 0x190c0f0468d89c6) (w 0x1b7e28585348dbb 0x68c370c26d0511 0x6ec0d881468dc7 0xd241a783048363)) (q (w 0x1b9e08b86c28dcb 0xaca374c3cf07dd 0xa2a375c025063e 0xc541c746ed8346) (w 0x1bc60e881f68ddf 0x121a379c4ff0dbd 0x3b40f846f5864a 0x45c21a46f78106))))) (q (q (q (q (w 0x1bee19285248df3 0xfca37ec2cd0a4d 0x1ba437246ff8692 0x1184209470187e6) (w 0x15042bc823a8e07 0x16ca104c2090af3 0xf541f8470588c2 0x1462384c6e50e0f)) (q (w 0x1472104c51f0412 0x896112870b8a0e 0x7d2386c4ff0a75 0x11c2387c38b09aa) (w 0x19b2388c56b0b4a 0x15042ba471386fe 0x15ac2cc41ab8356 0x134c21a457586b6))) (q (q (w 0x5ac0b481fa8b33 0x1c5e0b581f48e2b 0x152a38cc14d0a3d 0x1c2a38dc46b054e) (w 0xcc21a471d843e 0x5b40b486c28e3f 0x1c8e24a860c8e43 0x16d2392c4030829)) (q (w 0x1c9e1c5838f054e 0x7d238fc0310e3d 0x1254263472984ca 0x1cb620184128e57) (w 0x10f2397c4950a6d 0x1254226873185a6 0x1cd6201871e8e67 0xa1a340c6810a35)))) (q (q (q (w 0x4ba39bc21f04d2 0x53c38c4739802a 0x32e06583ee8e33 0x189a39dc49b0c8d) (w 0x95e27c825708fa 0x1cf618883130729 0x147239fc45f0991 0x125421f47418a0a)) (q (w 0x65c2b84743889a 0x13bc21e4197831a 0x113416984950746 0x1d1e1d4839e8e8b) (w 0x1b4a3a4c37f0711 0x9d4365474b84ea 0x10d2365c1bd0366 0x45c20186e7066a))) (q (q (w 0x113424a82628e9b 0x148a3a7c4950d96 0x10c054450f8a1e 0x95c13a47518736) (w 0x26605d80988ea7 0x1d5604d82b50745 0x18ce31982190d0d 0xc322a5c4610a95)) (q (w 0x141428c4757859a 0x1d6e117828a8eb3 0xbde17f801f05ed 0x1292011c02303d9) (w 0x1bcc323875d830e 0x186e3a8861a8ebf 0xfc2334c49b0cd1 0x1d861a282e90666))))))) (q (q (q (q (q (q (w 0xa2233ac5030ce9 0x11ac20947218e42 0x16142d4446b8542 0x7d23b1c46f0556) (w 0x7e23b2c26b0236 0xcb42184767823a 0xad417447698662 0x1db61f2839a8ed7)) (q (w 0x1cca3b7c15301f9 0x1234219473389fe 0x147428184cb0a76 0x1dce115851a8ee3) (w 0x10e621c833d05bd 0x148201ec03d00c9 0xa8c319477588ea 0x13f424a86ca8c67))) (q (q (w 0x1de615182ea8eef 0x104a3bdc4770991 0xae4218477d88be 0x9d414a477f891e) (w 0xf4c0f947818db2 0x7ce05281f28f07 0x1e1629e85810555 0x107a3c3c0830c31)) (q (w 0xfb23c4c4790216 0x101c20f478b86a6 0xd142ab83048f1b 0x25604a800c8f1f) (w 0x1e4607e855d0b25 0x13223c9c66f05f5 0x69c259479586e2 0x1e66151838e8f2f)))) (q (q (q (w 0xa2a04ac0970129 0xffa3cdc22f0e32 0xe2a3cec3a506e2 0xe941fb43ad875a) (w 0xddc1fe479f86e2 0x127c167843c8f43 0x125429847a389fa 0x140439847a589fa)) (q (w 0x126c1f185368f4f 0x23c11481e08f53 0x94c1cb42298392 0x41c0fe81e88f57) (w 0x142c12885228f5b 0x13923d7c48309ee 0xfba3d8c2590786 0x123421847b381b2))) (q (q (w 0x85c10a85348f6b 0x1ede07283fc842f 0x10e1cd8043073d 0x1ee613680d90511) (w 0x14d23ddc475083d 0x7da3aec5310eba 0x13dc3ba47bd899e 0x138c27580428eeb)) (q (w 0x3540d386e089c7 0x1efe1b383f88dc3 0x185e27b84750c2d 0x1312287c4750a1d) (w 0x58c24447c182fa 0x1ec03f86c48f87 0x1f161ed864080ff 0xeda35ac4f70d69))))) (q (q (q (q (w 0x14a21dbc3dd0a22 0xb4c22147c78a16 0x58424447c98a02 0x1f361c180428f97) (w 0x7da3e7c22b03bd 0x96435a47d18136 0xd7c26347d38a16 0x1f56076842086bf)) (q (w 0x131a22dc12908b5 0xb7c1cd47d78936 0x1f6e06c82868fb3 0x1f761c183e5073d) (w 0x1cea3efc383073d 0x8ac143473b87c6 0xc1c1b186688fc3 0x41c0e981ea8cd3))) (q (q (w 0x1f9627e843c8fc7 0x1254221c4fd0885 0x224048825a8fcf 0x1fae0b1806c8fd3) (w 0x1f161dc83830f89 0xd9e1ae83670619 0x14840b0820f028d 0x2ec14d47ed8a4a)) (q (w 0x79c0ec40bb83d2 0x72c0f0407d80fa 0x13fc1c1876c8397 0x79e242842483b3) (w 0x1292242c1530a3d 0x77a3b6c1890682 0xe62242c235090a 0x1fbe05381f9006a)))) (q (q (q (w 0xa1a3f8c34300d5 0x105a3f9c23101a2 0xf8436f47f58546 0x13f434747f789fe) (w 0x1423fdc4950ff3 0x37c1f947fd8aa2 0x101c39847ff86b2 0x200619082b08e63)) (q (w 0x14ec401c4eb0745 0x13ec11f87e2900b 0x9d414c423f83fa 0xa663c086d90d06) (w 0x18fa1afc49b06bd 0x58c243463f8432 0x127412146d9864e 0x1f8e1a183f08f03))) (q (q (w 0x1322013c0270561 0x1eca403c47b06da 0x94c31d48098796 0x203628185349017) (w 0x143a3e1c3270f85 0x13fc3a2450f89ee 0x1a3626c868c8e8b 0x1d7a3a7c4fd0e9d)) (q (w 0x92c05d475f89fe 0x1d6e0cf875a8177 0x5d2407c4fd0a69 0x2c04c481181ea) (w 0x19242e34099800e 0x204e36c80c28c93 0x1c7c3264815872e 0x77c0b5820500e6)))))) (q (q (q (q (q (w 0x19640fc812d03c6 0x77a40bc1170392 0x72440b812d029a 0x3c0f14817822e) (w 0x45c09781c9102e 0x3ec0f148178806 0x14341de863481f7 0x206e18f80269033)) (q (w 0xfec1fe8371074d 0x81410381f4903b 0x19f633e8432903f 0xe2a410c16d02d6) (w 0x134c0f1482389a2 0xa842318412904b 0xe0c1d142a189a2 0x1e141c4446389fe))) (q (q (w 0x27c0e881f8904f 0x19ee33d83889053 0x20ae29e85530125 0x11c2416c14b0201) (w 0x134420b841302a6 0x27c053882a905f 0xe3c15285b49063 0xe8a419c4670716)) (q (w 0xff241ac4ff07c2 0x12ca41bc36d0782 0x147241cc16902e6 0xec1ce483b845e) (w 0xb4c352483d8072 0x163416446a58a02 0x151c2b3811e907f 0x1cc622487308acf)))) (q (q (q (w 0x6762ba819d0c55 0x1532420c7e90609 0x151c2af48438a7a 0x12fa423c0ff108b) (w 0xc32424c47b06d2 0x18d4425c3c5077a 0x21360ea800c8c6b 0x18ba00ec1eb003a)) (q (w 0x18be13d85c10c4a 0x213e1d9833f0619 0x187c192874b0d1e 0x1d4c12684f90c4e) (w 0xb14393425784ae 0x7c4041874d086a 0x45c39280ed01ee 0x95c27384ff0b92))) (q (q (w 0x1fec31785cf0806 0x13e4313845f0ea6 0xc3212bc5cd049a 0x1a3c36f849f0766) (w 0x189c30f832509fa 0x1b7a317c24d09f2 0x187c192868f109e 0x1c9e12684f90c4e)) (q (w 0xd3c427c3530ca1 0x33c1f983890586 0x121c14b808d0816 0x12940a0817f0c32) (w 0xc341d585cf0ba2 0x1ad412b42c386fa 0x172a12bc24d0a16 0x18d41dc85bf0586))))) (q (q (q (q (w 0xb0e192824d061a 0x62c36480e1052d 0x20c0f684b10c4a 0x9ec1f483c70c32) (w 0x134c21946358ba2 0x1894428c11703f2 0x214e126827b0526 0x1a340a3823f0389)) (q (w 0x294429829102b6 0xe2a0e2c24d01ce 0x62c08b812d0dee 0x71414a82970c4a) (w 0x9ec1be86350b96 0x117c192824d09f2 0xb0c18584a309ce 0x13e4313850b091a))) (q (q (w 0x187c27f85c9049a 0x18bc2e7872704ae 0x14dc1e581f2838b 0x1c9c27f85c9038a) (w 0x8fe0528782838b 0x13e4273869d03e1 0xf8c186429186fa 0xa441dc86470587)) (q (w 0x187c192823f0b96 0x93427c862702be 0xc32148c1c504ea 0x13fc32383b307ce) (w 0x128c14885c88947 0x13e4313861f064a 0x1e1c0f44291849a 0x1b9c31244a3849a)))) (q (q (q (w 0xc3424f85cf0946 0x57c30f832504f6 0x173412684f90c4e 0xa4424682750f5e) (w 0x8fc2e544a3838a 0x8fe30f84a30772 0x19400e87f107e5 0x3ac1e380990616)) (q (w 0x75430d83f50b96 0x2ec0f480cf09e6 0xc94285829b03d6 0x17240b182770c3e) (w 0xa44296852f047e 0x13e4313815b02be 0x9d43d78257049a 0xf41d1401d838a))) (q (q (w 0x171c2dc82d300da 0xfcc1a1835306b2 0x1d7c2e585bf01a6 0xc2c1dc83831032) (w 0x1b9c2e7403d8ba2 0xf4186849f00db 0x172400e8625051e 0x1234296852f047e)) (q (w 0x56c0b185cd0522 0x71413a82770f5e 0x187c313832504ae 0x7613d84f9049a) (w 0x16fa01ec2650c29 0x3d40f14099811e 0x7163c0868e8177 0x117c23084250b99)))))))) (q (q (q (q (q (q (q (w 0x171a0f1c4f109c2 0x30a11fc5d10d9e 0x211a12bc16302c2 0xa460ef81e1002a) (w 0xce416f849506f1 0x5040a2825c87eb 0x128e039882a828b 0x13861e883cd0b25)) (q (w 0x192a296c08f0d2d 0x44432c461b853e 0x18be23084188c3f 0xb2231ac447087d) (w 0x4c2346c5930b16 0x45c0fa469d822e 0x26c30946cf8392 0x1c9e06b83f28def))) (q (q (w 0x14ca3c0c4690c55 0x96c41f478389fa 0x5440aa84148f0f 0x86c11385728fe3) (w 0x1f6602187d89033 0x20fe163825b0b19 0x1aaa421c84300a1 0x15b2355c2c5014e)) (q (w 0x214e07e88478aba 0x166608b859903e9 0xe2a42ac4910c55 0x1dbc209485786f6) (w 0x1cd42a3476f882e 0x21662a085a48e6b 0x216e07b82a9082d 0x46608c82c50d8d)))) (q (q (q (w 0xfe242ec34d07e5 0x4542a143f986e6 0x68c142485f8ada 0x100c151870290c3) (w 0x8bc0cf828490c7 0x219e01a825a90cb 0x158e08f85690ac5 0x1eaa434c37d0cf5)) (q (w 0x354143486b8786 0x21be0a581de90db 0x20aa438c4cb0865 0x5dc2194873822a) (w 0x4ac0ef487582de 0x21de0e482850cb2 0x198243cc26d0d9d 0x209607a82a3104a))) (q (q (w 0xa8c33084d10711 0x19b415186208cc3 0x197e26a865e8c43 0x150a30fc2650c3d) (w 0xd4098487b8122 0x12ca43ec2c9005e 0x4ca43fc337065e 0x13e43d848818032)) (q (w 0x220e236851a8f63 0x2052442c035025d 0x221e07283c3103a 0x4ba28dc5070a35) (w 0x157c08b869d105a 0x4c2444c5470f0e 0x822416c12f105a 0x82625a81910e32))))) (q (q (q (q (w 0xb8e00982e30f09 0x4fe11e813f0af5 0xc3211ec253110d 0x120428683a706ba) (w 0x13dc29283fd07f6 0x3941e1886b04a6 0x15ee1178882874f 0x172c2df87b10ba5)) (q (w 0x742e947b18b86 0x87c28d401d8b86 0xa9415b864a8a37 0x1ce60078738856f) (w 0x220e00780150265 0x12ba3f3c44d0fcd 0x15b2443c32d066a 0x1a4421418f831e))) (q (q (w 0x125420387e480d3 0x6442b6488b888e 0x6640c7419b8336 0x1a60348130831f) (w 0x5d20b8c17102f1 0x135a0bcc09101e6 0x2da0ccc1f5041a 0x73c40f81f50416)) (q (w 0x45c4218067031e 0xc0418b87871112 0x1462033c5430f0a 0xafc15b40b7899e) (w 0x28c3f4420b853e 0xa7c10583050732 0xf641eb808906fa 0xe640178884841b)))) (q (q (q (w 0xe9c2e640a38146 0x150c2d342b78b7e 0xc4418a84b4874f 0x24443f820d0ca2) (w 0x8cc0f2488587ae 0xadc2e5488981de 0x7e408b8786856f 0x2941ec820d0732)) (q (w 0xe2404481c906fa 0x1fbc0bc81f30c32 0x1e0a106c37d0392 0x125431a488d892a) (w 0x10da31ac4fd080e 0x20742e8488f822e 0x16142af481d8b96 0xc4176882d0556))) (q (q (w 0xccc19783990056 0xc41cc45858002 0x157c15f8049105a 0x42c2858f0ca2) (w 0xafe1eb83d90c96 0x1bc22afc4470839 0x82c3c34585813e 0x45c1c486f1802e)) (q (w 0x9b432a8585022a 0x22461be80a50732 0x2244449c01d0b89 0x224630c83d907ae) (w 0x45444ac02f1059 0x45444a8398912f 0x162ad8005014e 0x22560f9820d1121)))))) (q (q (q (q (q (w 0x6aa2afc4070abd 0x157438a818f0296 0x28c44b887d039e 0x1624378820b0fde) (w 0x63e00b837d000a 0x21f40e7855d0335 0x82c2c487ef112e 0x5c1be80050de2)) (q (w 0x6660e78198800b 0x173a0cdc1530201 0x135c2aec6d509fa 0x168c15f840500ea) (w 0x7cc10680170796 0x135a202c37d014a 0xb242c4855d0b2a 0xf2c0c7800300ea))) (q (q (w 0x101414f83d707b2 0xdf4052839903e6 0x21c002418f841a 0xe641eb83d90412) (w 0x101418a8311014a 0xdf410681f31122 0x161be8389031e 0x155c15e80730125)) (q (w 0x63e00b83050ca2 0x324066806700d1 0xaf41cc8311062e 0xdf405282bf03f6) (w 0x83439c882b03e6 0xe2408b88290d56 0xdf41c5800506fa 0x21ca033c5af000b)))) (q (q (q (w 0x5c13686550b0a 0x14106837d0712 0x9ac2b8400580ce 0x2254002861880cf) (w 0x16cc353851e800b 0x1a32066c46100d3 0x9c4315420987ae 0x45c1998208841b)) (q (w 0xc04f88290732 0xf5c2c9409f86fa 0x832104c2a707b2 0xccc43e816b07ae) (w 0x4641cc81fb01e2 0x150c05381150146 0xaa404f82090b16 0xdf43368389054e))) (q (q (w 0x1704002c1f3000a 0x21c1628542813f 0xe2c2c98399011a 0x28e052837d0e36) (w 0x98c08cc5110619 0x113c24a86690a62 0x16fc05185cf09fa 0x102c0e0829901ca)) (q (w 0x1a2051c09f0ba6 0x174423086190106 0x17142e985cb0146 0xf4c1e580050c4a) (w 0xc32034c3d707b2 0x207441b849b0776 0xe2a051c5cb0ba2 0x7243f7871b1082))))) (q (q (q (q (w 0xf5c1be85d30b86 0x1fba034c06907b2 0x92413a42098392 0xfcc2db884e841b) (w 0x7bc0f1851e857f 0x1eb408384fb0432 0xe2414e81fd0b9a 0xb26041809f06fa)) (q (w 0x7bc12484e70e95 0x173408384fb0f5a 0xf2c16485d103fa 0x1a42e9809f0106) (w 0x1e02164c37d0716 0x147c0b38507062a 0x59e10c82410a3a 0x14dc260847904e9))) (q (q (w 0x174405181c108aa 0xa5a051c5cb01ca 0x22140b3818b007a 0x28c1c483d907ae) (w 0x170c04785bf01ca 0xe442e985cd0b96 0xdf41e9809f0796 0x9d201ec0690592)) (q (w 0x1a614a829b036a 0x17141be803d0715 0x28e28b801c807b 0x23c2e5823d0b7d) (w 0xf2c1c880830146 0xdf41e9838b0816 0x23c00e4167807a 0xf4c1c58517056e)))) (q (q (q (w 0xf41e5837d0722 0x168201ec5c502ce 0x147a0b3c4e703a6 0x63c26b850908da) (w 0x9fc08f842d0ae2 0x1614414826b04ce 0x1594049800303a2 0xf44270858f0aaa)) (q (w 0xe06e8017079a 0x96a08fc22b0a3d 0x133c0ef418f810e 0x155c2c28092847b) (w 0x9fe182826d0b5e 0xd42a0826b03f5 0xa56049882b0aa6 0x103421685730b21))) (q (q (w 0x161441484d704d6 0x20c41cc829500ea 0x1d643a0883b0462 0x1d61ec827f075e) (w 0x19542c288670731 0x296182826d014a 0x167213fc3d907ae 0x1d214ac869099e)) (q (w 0xdf41c4801703b6 0xa5401e871d0c32 0xa4214dc5d3007a 0x8ac24281df0822) (w 0x22410481c9023e 0x1d41be83890716 0xe2c1c48017000a 0xa5401e871d06fa))))))) (q (q (q (q (q (q (w 0x52c1424075807a 0x15c2104c1df0522 0x178214ac21b044e 0xf414d80750afe) (w 0xa6e11e851c80eb 0x1fb415bc3bf0619 0x191c36f84a1093e 0x5c13f42c989fa)) (q (w 0xf41c58389054e 0x1a4436f427f86fa 0x173c3c384fd006a 0xb2628582c8854f) (w 0xc540fb82810969 0xe640f88003038e 0xfac2df883104b2 0x76c00282bf01ba))) (q (q (w 0x1734083807509f2 0x5c041809f04fe 0xf441be83890716 0x1082001c03d079a) (w 0x1952002c45508ea 0xc5415384af085e 0xf2c052820b0622 0xdf41c4838b002e)) (q (w 0x2961c98075007a 0x173c16282bd0f09 0x29418183ab0592 0x5c03a83cb0726) (w 0x172c1be83890716 0x1ec404384f90c3a 0xa7400285d10006 0x9fc2e681070712)))) (q (q (q (w 0x76c03a8517013e 0x11ca052c37d0716 0x12bc0cf80a7074e 0xcbc19b887f0732) (w 0x21c05283010666 0x142e880030f62 0xe2c1c48017053a 0xf41be85cd020e)) (q (w 0x27c0ed80750a2e 0x18542e1400384fe 0xe01e800304da 0x16e2002c48d0a6d) (w 0x16e201ec3f306b2 0xa941c6407581aa 0x2962ac80fe813f 0x14c2001c00303e5))) (q (q (w 0x5fc12240a7867a 0xda442485230992 0x1fea0bfc4f908f6 0xec20f9c7e70c3e) (w 0x62c31b420b8a0a 0x89c07c81de84ff 0xa9e1ab87968503 0xaf613581950511)) (q (w 0x186a15fc2a505d5 0x53443742c5854a 0xbae24c843e8593 0x2002180c14b0961) (w 0x96211841f004a 0x1244181c11b0865 0xc5e23387808623 0xcce1dd83c10619))))) (q (q (q (q (w 0xcde25a83310961 0x191a1bec187048d 0x1e921c9c49f09fa 0xee415b43998796) (w 0xeae00c86dc874f 0x13221d7c85908dd 0x47432643b186d2 0xf461ac84b2879b)) (q (w 0x19a1e9c55b0a9d 0x91c272406784ce 0xd5435f43d78786 0xfae3d7827487b3) (w 0xcfc36f44058a6a 0x73219fc50b0a66 0xacc17d41cd9112 0x130423e8274881b))) (q (q (w 0x10b63bb84950ff6 0x10be157810d0845 0x1fe2239c4f70f75 0x72434c44d78942) (w 0x94413a84d689c3 0xab432942438486 0x139e223878c89af 0xa52252c4a50d1d)) (q (w 0xf1429045058a8e 0xcfc25245098902 0x976107825c894b 0x215214ac1950529) (w 0x17c194454f891e 0x120415683c506d6 0x77e07781de8653 0x1a92024c0490261)))) (q (q (q (w 0xf942314553874a 0x1556280873088c7 0x1422217c4fb085d 0x46c410450989ee) (w 0x157607a88168ab7 0xb8a2b2c5b5104d 0x8dc29642e3805e 0x15fe151838c8a5b)) (q (w 0x189a2c2c1550961 0x1bac17c45918df6 0x37606e85be8b2b 0x14da2cec1170c15) (w 0x13041e3817d0766 0x1dd423a845302fe 0x1ad4122849d0fa6 0x83c13c417f8a16))) (q (q (w 0x15ca0a2c145094a 0xac2252c19f032a 0x12fa178c2f10632 0x1ad41b88245093a) (w 0x5fe23a850b02fe 0xa2c0c5866f0991 0x13a426e85248b47 0x178612184e48b5f)) (q (w 0xa5614382950511 0x1fb20bec17d028d 0x8b42b8460b89d2 0x8cc2b8421d843a) (w 0x38c3d0422d8442 0x1866056830c8c2b 0x186e18c833b0619 0x8b4042808b0a8d)))))) (q (q (q (q (q (w 0x187627b84e6845b 0x16c230fc1c90b61 0x22c07d45b18432 0x72408b81f88117) (w 0x94413a81c48c4b 0x5040a18278838b 0x19361ee87a48c6f 0xe4a329c35d07ed)) (q (w 0x36c2dc439387c6 0x67c03340db8b7e 0x11720cfc28b050e 0x3b42128421080e) (w 0x12d4099829d08be 0xb840d2804d0d7e 0x67c15e821c884b 0x8642d1419f8b1e))) (q (q (w 0x87628584750d6a 0xb721fcc0e307f1 0xb7621e843f008a 0x152a22ec3210a51) (w 0xe941cd45298546 0x125c36845a387c2 0x195626f839a892f 0x11ba337c11310bd)) (q (w 0x37c1f8468d862a 0x10f4022812481bf 0x2e405843f1887e 0x1722348c0810422) (w 0x154c3af46998006 0xfdc1b8830b0d32 0x2c16f46a58772 0x84434880b1073a)))) (q (q (q (w 0x1a9e02182de8423 0x84429284d90fb1 0x13643a887de8423 0xe0c3e280b90a4a) (w 0xee428680ad07f6 0xddc1fd80e90d32 0xe6a05cc3b907ee 0xa8c10885010ed6)) (q (w 0x17242e683830f8a 0xfdc1a1830b0b8e 0x14343ba86a50006 0xee41fd80b901ca) (w 0x3a627b84868173 0x2c429283970286 0x14043ef80810d22 0x1a641c187c50422))) (q (q (w 0x1a9405c837901c6 0xfdc28683090616 0xe5a058c3b907f6 0xe6a05cc47d04a2) (w 0xf7c3294211859a 0xb36151872c84a3 0x842184c33d0989 0x1ada108c3df074a)) (q (w 0x11121bcc2b5091a 0xf7e280839b09de 0x2c21fdc4ff0c8d 0x136432a465387b6) (w 0x168e27f85a28cab 0x1a4624f82d90fc9 0x1a9623484610521 0x1aae3cd871d0ad9))))) (q (q (q (q (w 0x11644580450c69 0x15d20efc23503bd 0x17920c9c193032a 0xd5c21245758006) (w 0x1ade1f2830c884b 0x6642b446bf87ce 0x66616385b50b12 0x3c4392814f0259)) (q (w 0x7e40e785688da3 0x664249871f0b5a 0x1e441f41998006 0x1a740fd81f5005e) (w 0x1e608b855b10ea 0x124e1f084270b45 0x18722b4c22b0509 0xf841fd45ad88ea))) (q (q (w 0x1da415c82e88c3b 0x73604781cc8573 0x1efa35ac50b0d69 0x15dc0d446dd8782) (w 0x15de044887a8353 0x10de08e82c1086d 0xfca36fc3810715 0xe2a064c3ed0192)) (q (w 0xf541f646eb8d0a 0xa7c23383948de3 0x1184151868088cf 0x1bee1ed80428d03) (w 0x1374274831f08b9 0x100c43a872088bb 0x125e16c84968e2b 0xa2a390c1a30259)))) (q (q (q (w 0x2f20a7c155029e 0x2ca03dc07b0102 0x14c17d4081876a 0x11a428f405385ae) (w 0x7243e740b38472 0xfbc197835a8473 0x97c061435b87e6 0x9343e540bf817e)) (q (w 0xed639e83f284bf 0x1921d8c47f0761 0xdb418641898312 0x90612082968e4b) (w 0x662398c1cf0cdd 0xda43bd407980f2 0x125e28084968ea3 0xb7a3b4c4770abd))) (q (q (w 0x62216fc1d90f9a 0xf5418241898682 0xe0433781f88683 0x109c293476b89aa) (w 0x1d9a293c33b0672 0xfac19f471f8e3e 0x13fc202433f89fe 0x10161f0875e87d7)) (q (w 0x1d7e24d83e707f5 0x40415280150719 0xa7e14f83888203 0x1f6a24bc447092d) (w 0x13fc3a5476784da 0x1e063f888528ef7 0xa223c3c1510831 0x14443ae478d829a))))))))) (q (q (q (q (q (q (q (q (w 0x1fb40c386468f2f 0x1c1a3d0c50b0a6a 0xc8c1584707868a 0x15242bf40218042) (w 0x5f2191c2a308c2 0x2a20acc20f02b2 0xf841cd86bd070a 0x13643a1417d89fe)) (q (w 0xe1c28a454989ba 0x145627d8788870f 0x79a32ec3830cb9 0x16f20f3c4fb0216) (w 0xdfc10545bd81aa 0x5ac189862a8417 0x1c7414582870a3e 0x206c2d643138f36))) (q (q (w 0x7b22d6c4750abe 0x7a427d810d109a 0xf0c27b87a08e87 0x2c61ee80b08f13) (w 0x182a26bc4f709ad 0xe94128460b89ba 0x1bee1c186fa84a3 0x149a3a8c4530ea1)) (q (w 0x114c0bf452787ce 0x5160a2826082ff 0x10920c9c1930339 0x117c3ea419d8252) (w 0x8ac14e811f0536 0x1f0c12b80be84c3 0x1096156876884af 0x130c21f817b07e1)))) (q (q (q (w 0x1936288864c87e3 0x1caa3b4c3bb0f6d 0x5ec21f47ad8eee 0x5ee27e84e90cd6) (w 0x108a38bc7170259 0x7da157c449055e 0x188a103c207040a 0x188e28084070892)) (q (w 0x10e27f83e10085 0x43408382f107e1 0x139c2038501087a 0x43627d84470abe) (w 0x21b2178c0030bf5 0xc2fe43f18456 0x157e353865489cf 0x14aa2fdc4a10cd5))) (q (q (w 0x1b743ab45fd822e 0x4b40d288428d4f 0x8b40ba47af825e 0xe04162422d8c9e) (w 0xb161c7838b06fe 0x44408b86350c19 0xb4616882fe8f77 0x11ae23584d10cd9)) (q (w 0x122a1a0c6e90681 0x1c9a0b1c163064e 0x1d64372432786b2 0x136c298472788c2) (w 0x157e26f855e8f7f 0x16ac182846f0eb1 0x1f2e1c080928f87 0x146221dc43b0745))))) (q (q (q (q (w 0x11bc0b4816d10e2 0x18ac13787150512 0x163c2d487370f36 0xc4e18983f282db) (w 0x13440fc87550869 0x150221ac4d506f6 0x5c155446f84d6 0x160c3728749075a)) (q (w 0xfcc3ad86ab0ae6 0xaf615e85b707de 0x130a009c0131101 0xc2c3cb43ad88ee) (w 0x160e1d286a68987 0x170a353c1130e2d 0x11343d646838d06 0x9342e146ab86e2))) (q (q (w 0xb0e1ee82c2849b 0x145620384470a29 0x6ee12481bb052d 0x1c5627e85110a69) (w 0x130a0e8c1d10e61 0x604093471787ca 0x1c2e111870a8e63 0x104439bc3150ec5)) (q (w 0xe24242829b0a3e 0x147434b84cd0122 0x10443b144cd8392 0x5d433f838f0032) (w 0x7e40b783cc8d2f 0x1c5a0b7c1c90c26 0x13fc3ee43cd89fe 0x15cc1a083ee8e2f)))) (q (q (q (w 0x1d56192848a8683 0xc1c18583c904a1 0xec60de83b084a3 0x7821e4c0030bad) (w 0x17da0f0c2370cbe 0xe1c18642378006 0x197e04080bc870f 0xbfa3adc73d0c55)) (q (w 0xbf617e84430c36 0x7460fb81d103f5 0x836351820d0639 0xbf217bc36705ed) (w 0x175a17ec0390082 0x1ac218ec5e50462 0x1a04191862f0432 0xf9c32343238546))) (q (q (w 0x15f411d45d7893e 0x86e10d85628bcb 0xe1a0ecc1d90619 0x88c2b141d783ae) (w 0x158e13687e0870f 0x157a1b7c36f07f9 0x29e26d8655014e 0x14c4183833b0d51)) (q (w 0xb422afc4c30eba 0x1c82168c30d06ce 0x99c237461b822e 0x130e27f84c288df) (w 0x3a61cb80e90a49 0x1d72125c24b0b85 0x137c26d86fd07c2 0x131428186708c5f)))))) (q (q (q (q (q (w 0x31c30946558a62 0x19c61f683f30192 0x8c2e1468186a6 0x1a8e22687c88047) (w 0xc0623283010829 0x20f41b3859507ed 0x14ca16ac6fb05aa 0xb7a2cac49d0f82)) (q (w 0x170a16fc30b07ca 0x136c36d41d583aa 0x1dcc0a5823c8617 0x53e113814f0516) (w 0x170a11ec2550b85 0x7ac2e141038206 0x7be0f785c283d7 0x170a0f6c1ed0b85))) (q (q (w 0x7c42e142498492 0x7a60f485c283e3 0x170a04bc0970b85 0x13ec2e1425589f2) (w 0x7f60fe85c289f3 0x170a0e9c1d30b85 0x42c2e14107820e 0x7fe0ed81fe8217)) (q (w 0x170a12cc2590b85 0x9142e1415d82ba 0x13ee35c85c2848b 0x170a14cc2990b85) (w 0x2542e146a98ea6 0x18ce31985c2812b 0x170a066c0cd0b85 0x18b42e1416782ce)))) (q (q (q (w 0x10be21785c28c5b 0x170a0a2c1db0289 0x76c12e417f82fe 0x2fe0ed80be84bb) (w 0x170a12fc25f0b85 0x1d0c2e141e783ce 0x76e0ed82568d63 0x170a086c10d0b85)) (q (w 0x14542e141bb8376 0x83610685c284af 0x3ea191c3230b85 0x4ca28ac2a90c86) (w 0x101c15745c3834a 0x1ae600986d6855f 0x151c13882730ae1 0x2441d581e48daf))) (q (q (w 0x4441bc842083cb 0x117c25982ed09ba 0x674098829d01da 0x1ab42e186c106ae) (w 0xb8425381a5009a 0x1344219404d8252 0x132418c842085db 0x514122431988ee)) (q (w 0xacc20d833f0c4e 0x1c41e82d105f2 0xc1c32983e102fa 0xf5c202833d06ba) (w 0x61c27f83a50c5e 0x130a0a2c7f70c3a 0xffc3ce83670aa6 0x1acc29d42d187c2))))) (q (q (q (q (w 0x1e8c24f845107be 0xe6c27784eb073a 0x151a17cc2d30a02 0x66a024c66f0092) (w 0x66e2308469108e 0xc1e1ee83bb0c29 0x109a19ec2310a39 0x1af436282b50f6a)) (q (w 0x14c21abc3a507c2 0xd7627f851107ca 0xde633f86ef0d2d 0xe040fa871f0dad) (w 0x14447439b89aa 0x30a002c59904ca 0x2840fc43ab8cbe 0x114c20e43d7822a))) (q (q (w 0xa4a1eec2ad08ee 0xf3c2c741b38366 0xd361f983ef069a 0x193c052c46f0149) (w 0x13021efc0910fb6 0x1a1a0acc68f02b2 0xe6a130c22b04c2 0x5dc32c441b89a2)) (q (w 0xd5406f417382e6 0x1ae0c5806a81bf 0x18aa0bbc36707ed 0xd1c25743558e82) (w 0x114e3c682868867 0xf3c0b6c0d902d9 0x25401482c488d3 0xc4309446f8106)))) (q (q (q (w 0x12141ef40318cb2 0xf7e11586790392 0x47c34384110535 0x1654123411f8456) (w 0xa6e1b4847b0c76 0xf9432080af0b41 0x7c223bc3bd0706 0xdf41cb44b38106)) (q (w 0xdf61e1861d0fee 0x1e1a261c0910a29 0x15dc2d344dd82aa 0xb2c3bc44ef88e2) (w 0x1dbc00080110597 0xc142b785610b12 0x626887f506fe 0xcb6177832d0ef1))) (q (q (w 0x1e842048677056d 0x9540b384950b42 0xf8427f873b0c3a 0xade15b83f68a2b) (w 0xe941f080b102ed 0x5de1df86388163 0x5141df849f0619 0xada2b7c0b10c3a)) (q (w 0x194c2b783710ebe 0xade34c83a507c2 0x117c3cc886b0131 0x173c2e682a30e5a) (w 0xadc2e38393067e 0x2641c7456f8d32 0x14042eb45898546 0x170e04c859e8a03))))))) (q (q (q (q (q (q (w 0x11ec40583970432 0xbac2e745d7877e 0x51c16684d90a8a 0x117c2d78525097a) (w 0x21ac12987b7015e 0x1dd42e6858901ca 0xf6c3e2850d0172 0xadc2e3830d0772)) (q (w 0x2be2eb86990ade 0x94e10c82530b85 0x39440980830afd 0xa8c2c4841309a2) (w 0x117c24083db8b9a 0x171c05783bf072e 0xf6a1dfc2b704a6 0xe5c074845f0906))) (q (q (w 0xefc18683b90a1a 0x2bc2b785c704a6 0xa8c2e640af856e 0x2be05780a281d3) (w 0x15c2074c0e9071d 0xd43bc40498092 0x724104402d805a 0x148c37a8524806b)) (q (w 0x94e11586448413 0x171c1f083a507f1 0xcac1a385cb0666 0x16e42b9862b0dca) (w 0x12c425781a7032a 0xf8c32a41a78a9e 0x1c401b80650312 0x16e41bb805d0d2a)))) (q (q (q (w 0x36406a818b0b96 0x16fc1438285019e 0x1c1c1a640378fe6 0x3c017882a80cb) (w 0xf42007c2ef05d2 0xbe2e885b90d92 0x79432780a50b89 0x93e0a48219049e)) (q (w 0x170215bc2d30b45 0x2cc2b8413d827a 0xba60438547044a 0x1702034c0690b81) (w 0x13b40f64107820e 0x13a43d241ed89b6 0xbbe18683e70d22 0x7c21a6c31b097d))) (q (q (w 0x9fc13143b9812e 0x6f40b2427f8a66 0xecc192830c877f 0x17403d83aa8767) (w 0x30a03dc143047a 0x3442df423d812a 0xeae06c85ca81a3 0x16421e8c0d90b79)) (q (w 0x12342c243db8a16 0xf2c1e7853b0c56 0xfcc1a4834f07de 0x2064384862a87c7) (w 0x1702113c0d9044e 0x7741c6445988b2 0x19c20c882f050e 0x1d842c787110b52))))) (q (q (q (q (w 0xa04151874910ba 0x13fc16f438d8392 0xbe61f382f885bf 0x6ca168c3a505a1) (w 0x13dc2d641b384ee 0xfae28583ea8903 0x3ea053c4d9014d 0x13f421d40fb8122)) (q (w 0xb561d282d48877 0x17020dac1b50b81 0x6e42e041b7836e 0x40e08185c08373) (w 0x17020d6c1ad0b81 0x7042e041bf837e 0x115622a85c08383 0x1702225c44b0b81))) (q (q (w 0x113c2e0445788ae 0x114622885c0889f 0x17020fec1fd0b81 0x6bc2e041c38386) (w 0x4d609a85c0835f 0x170202bc0570b81 0x4842e0405580aa 0x48e09185c08243)) (q (w 0x1702082c1050b81 0x4e42e041098212 0x4de09b85c08273 0x49209dc13b0b81) (w 0x4a408741258252 0x8060948200821f 0x672094c12903fd 0x314065419d894e)))) (q (q (q (w 0x1b3c065c693018b 0x41c21141ff822e 0x60409244bd89f2 0x24c3c7800e8a1b) (w 0x1a1c07b80770462 0x188438987990cda 0x1b5a03bc71b0546 0x7743cc40938056)) (q (w 0x149615186210d0e 0xfcc19787410625 0x41409d431387de 0x49422745338372) (w 0x1254274843d088a 0x1b7c2a3443d8f4a 0x15160fe82928a77 0x15be0dc81af028d))) (q (q (w 0x14d2219c48f0865 0xe5a247c5370bf6 0x1ca4386457f8636 0x223c37c848d09a6) (w 0x48c22144d3822e 0x70c1e842d785ae 0x110e04e850487a3 0x51a219c4330b25)) (q (w 0x5c0ba41ad835a 0x5642bf40178032 0xf94186847b097e 0x142c27e87a5092a) (w 0xce418445058a02 0x4bc02381aa8613 0x8b4042866f0cb6 0x2ec35382330442)))))) (q (q (q (q (q (w 0x724045861f01ea 0x21627f81c4808f 0x1b5c079873902e9 0x72408b86cf03be) (w 0x165205dc09d0142 0xf6c29082450636 0x4be12a850b08f6 0x1bcc107850f0811)) (q (w 0x1e940b385a10cba 0x954097830d07ca 0x8dc27f875f0a16 0x1b3c300422d8c0a) (w 0xf9437987a504ca 0x17fa119c50b046e 0x18ec28482190c3e 0x8cc18682290bb2))) (q (q (w 0x1d7c28585e7045a 0x1412116c605046e 0x13fc23b4233889e 0x11c416685f28673) (w 0x16542bb85a706d2 0x18ec10c82470b3e 0xce4186830f08f6 0x17640e4871f0502)) (q (w 0x13fc3af850b094e 0x8cc30084030bce 0x8a43028237045a 0x91a119c5e70bfe) (w 0x11540ac85d9093a 0x8cc23a86b50452 0x8dc11684ff0bce 0x12741ae42338c0a)))) (q (q (q (w 0x13fc0978245061a 0x86427042478ebe 0x1d7c30b884b0baa 0x91e35a8247010a) (w 0xc3423d8159072d 0x13fc24a844f06ba 0x85c13c41598ebe 0x23c0ba4217893a)) (q (w 0xbcc231427981ea 0x113c1a642818e2e 0x175412e8279072e 0x16c40ac425d88f6) (w 0x72412e83c50c76 0x12543fd85e90c6e 0x181a0acc4ff025e 0x5cc181425d8d9e))) (q (q (w 0x1b7c11085430ada 0x5d407d80f90b3e 0x3e604784030392 0x103207dc10304e9) (w 0x118c3bd803908f2 0x1c318830d07ca 0x2e25c84b70016 0xe622c849505ad)) (q (w 0x166c26e83d709dd 0x14e407a88250832 0xc3c13184470c12 0xf9c399830d0bea) (w 0x7243c1872f09d2 0x139c24a835d0eee 0x182433085f485af 0x126c29384c685e7))))) (q (q (q (q (w 0x92408181ea8607 0x14c43bd80a709da 0x7f427f849b07ce 0x151407d81e8814f) (w 0x484175434d83fa 0x59c25942eb889e 0x10dc0838245058a 0xda627b827b0452)) (q (w 0x17321e2c1170cf9 0x26c1d182b50742 0x201c013440d8c26 0x13a42b7841d08e6) (w 0x11d431487750426 0x1302013c45509ee 0xbac0d784010efa 0x13220d7c44f0932))) (q (q (w 0x6e622a84790372 0x84e22a81070841 0xc343ab849b0925 0xf843cf83c10776) (w 0x106626c87be8783 0x1254395866702f5 0x6e00d805882f7 0x1a2a02cc0e70419)) (q (w 0xc342508147020a 0x1c5429b84db0a26 0x6ea106c4070a6a 0x39441b41bb81ce) (w 0xe8429985cc886f 0x12ec24682b50076 0x1da41ae846307ea 0xb3201dc3e1060e)))) (q (q (q (w 0x14d2166c5cd08be 0x13fc1f087a90232 0xc1e21388348233 0x7ec15a848d0136) (w 0xf8408b8005078a 0x906072824087eb 0x1cac13183630619 0x1254326844f0382)) (q (w 0x1114020883488e3 0x125421384fd087a 0x1061f087a509d2 0xdb421ec47f0989) (w 0x10416c830d08e7 0x16fc04c81e088eb 0x11de18c830c83c3 0x464093828f0271))) (q (q (w 0x1dec1d8815f0016 0xd7c3ca86ab07c2 0xdc40e084c7093a 0xa3c0ae400b88b2) (w 0x138c26f84f30a6a 0x13fc1f082d50086 0x592021c2d1074a 0x576082805d036e)) (q (w 0x13dc2418105083d 0x56c0af813c820b 0xa3e2528304836f 0x4fe1388273027d) (w 0xe3a08fc11f07bd 0xeac33242d5802e 0x172c2e285c70ba2 0xc4e11583128763)))))))) (q (q (q (q (q (q (q (w 0x84a10ec4550439 0x1732109c45f053a 0x145c253821d071a 0x8761d885c701b2) (w 0xb7c1c6c12f0619 0x17241efc4ff0ebe 0xc1d483b1043a 0xeac18985d2843b)) (q (w 0x11e608f85d28627 0x1732189c21d0625 0x1c4c3a487590426 0xed425385cf02da) (w 0x171c1f983ef065e 0x5600a879082db 0xc4c2e983ab02d9 0x1bc20b6c3b1043a))) (q (q (w 0xf3c1054213868a 0x5b60b685c48417 0x19c052873502dd 0x8ac0a7828704ce) (w 0x47401a40678472 0x172a01ac69b04da 0x142416140a582da 0xd20a7c50b0f12)) (q (w 0xff20b6c6790112 0x101430e83c30676 0x53c2e9416f87c2 0x103426f87a0843b) (w 0x18741e18265091a 0xf8410e85d30fee 0x173c11485bf09fe 0x87600185c9014a)))) (q (q (q (w 0x2242e888630069 0x8742e7822b0cf2 0x99e411877e806b 0xd62e380350b89) (w 0x16e410487eb0a45 0x9141b480cf0316 0xcec1438285054e 0x994246876d030e)) (q (w 0x1fdc30e82550656 0x174c3d8850b080a 0x8262e883e107d2 0x61c29183690599) (w 0x187412a832b091a 0x1ec428584050fee 0x8641f083e90ba6 0x29434c85cf0412))) (q (q (w 0x132c3bf4187806a 0xa1428e871d051e 0x174423385cf04da 0x1c7c17442098e82) (w 0x23426784cb0eca 0x69e3ac81a68587 0x25413380291065 0x13443bf42678106)) (q (w 0x15c43a483890b1e 0x71c0f18765053a 0x16fc0d3826703e2 0x8641178231043e) (w 0x41c27c84670412 0x17442e788630b9a 0xc2e48187006a 0xe5a01ac5c70b8a))))) (q (q (q (q (w 0x61e3af847d074e 0xc340a382150f89 0x1d7c0bb8187093a 0x174c0bbc7f70c3a) (w 0xfc40d441878432 0xa14018814b0aee 0x20dc08c82650297 0x16fc3b28067019e)) (q (w 0x167c32780890b9e 0xd425381e50392 0x14b405283e10456 0x8ac0a54067843a) (w 0x167c3b2826d0472 0xbc411584a70392 0x19e01a821d00ce 0x14543af83a7004d))) (q (q (w 0x19c01a80a50ba6 0x11fc0308164804f 0x14d40818511061a 0x13fc1f087a90da6) (w 0xd7410b83b680c3 0x13fc1f083830776 0xc341b187d68297 0x59622a81070632)) (q (w 0xddc245849b0989 0x20dc2dc8165061a 0x33c06a818b0296 0x184414382850b7e) (w 0x13fc1f086d304ca 0x504136803681ab 0xde28b80d509fe 0x62c0e180750511)))) (q (q (q (w 0xae400a80e880eb 0x1c6c38984030c42 0x59200ac5cd0546 0x9b403a80610296) (w 0x8c42df801500c3 0x173c01b8219045e 0x9c03380a5006a 0xd8c24d8654802b)) (q (w 0x542e34027861a 0x1e8200ac0030b92 0x542e24035874e 0x28408e852a802b) (w 0x1a9421940378582 0x1d042cf80890aee 0x46c20d40678392 0x1f0c1118571053e))) (q (q (w 0x2443f482910a8e 0x84c24282c50112 0x1d60e486030a4a 0x1742048c69f0bb9) (w 0x742e580a58d02 0x1d2074c0150b8e 0x171c2e580370d02 0x92c23781e880eb)) (q (w 0x41c1f980d30b7e 0x7f42e885cd06a6 0x172c0fe86330426 0x3a42e780750b8e) (w 0x91c2ed4075802a 0x202c2c440e98bbe 0x1d7c123830d0b9a 0x174a08ec27b0ba6)))))) (q (q (q (q (q (w 0x171c16f811d07be 0xc3418787c2823b 0x115416283030fd2 0x129c2e68213006e) (w 0x173c29281c9090a 0xea408e82df0382 0x11da0a5c01500ea 0x17340538455020e)) (q (w 0x7f431982df0382 0x1d41d4811d0296 0x1d62e585c7002a 0x7f4072824b00d1) (w 0x29e05785d280d3 0xa5c28981b50359 0x15dc16a411d8a6a 0x27408d856d0a86))) (q (q (w 0x47413286130cb2 0x19c10c82350446 0x174423385cf006e 0xde29685bf01ca) (w 0x14c405484391069 0x13cc0ea86cd004a 0x7ac27d81e909da 0x19e27c83e109fe)) (q (w 0x92428e82751019 0x41c033811b8432 0x17442e788630b9a 0x29c01b806903fa) (w 0x5403a84ff07c2 0x2140bb40378b8e 0x44401d802680cf 0x99430986590136)))) (q (q (q (w 0x14b42df84370482 0x70427f85cf0ba6 0x19c1f0877b0282 0x9e00a8075006e) (w 0x1b34398801b026d 0x40c02c8293069a 0x7040fe80690492 0xdc3bd8027002a)) (q (w 0x5600a807507c2 0x1a6200dc48d0e19 0xa6c1864015802a 0x13fc285875f0672) (w 0x7242428378804f 0x89c147828a806f 0x163c14a826f04d2 0xee37485b70dfe))) (q (q (w 0x11e203ac0d90ba2 0x1d411485bf004e 0x9e2e580150b8a 0xf0c108809910ad) (w 0x21627f84050162 0x174c129822b02d9 0x21604285cf0ba2 0x158a053c75f074d)) (q (w 0xf042ef40b1819e 0xffc05382290162 0xf8404283710f3e 0x171400a8027074a) (w 0xee06c803a804f 0x572013c0270d31 0x1afc38640858906 0x2140a38181030a))))) (q (q (q (q (w 0x115c083813b0652 0x1972042c0570a16 0xc341f280a782ce 0x1d7c0bf812f0812) (w 0x11a208ec4ff04aa 0xfcc1f7832f0e7a 0x52e37f819e826f 0xaa421884ab0825)) (q (w 0x173412d82c70806 0x81c042809d0142 0x18ac2df858b0406 0x8640cf83050b26) (w 0x62c0a681950b6e 0x183c37486ff0b72 0xc17087b901b2 0x174c01380150ffe))) (q (q (w 0xaf2042c5cf0b96 0x53617083ab0e3a 0x1c0c00c83110f01 0x147c2e7815d8806) (w 0x1c740a6870508c2 0x9c00a80850b96 0x174c08e85d0810b 0x173c1d58136829b)) (q (w 0x5404285cb029a 0x141c0ae4085804e 0x1c1423086a10a3e 0x21604285c4826f) (w 0x33423080830cfd 0xc04285c8819b 0x5360a28014810b 0x38c17f83bb0b05)))) (q (q (q (w 0xe941b9805707f2 0x38c37085b881c7 0xb0c37540e388ae 0x6a0aec33d0462) (w 0x15ec18082650a06 0x100c28d81a710ca 0x38c2e6871b08c2 0xf842e7815d0b7e)) (q (w 0x129c0a680150ba6 0x1d6c25a40e3810a 0x17120b3c759066e 0x4740a640e381c6) (w 0x16fa08ec027002a 0x35410c823100c2 0xcf2030c5d30372 0xccc04d85bf0daa))) (q (q (w 0x1734334840306ae 0x11642e984ff00c2 0x173c1f0879f06e2 0x54013811d0ba2) (w 0x9e04280e30b8a 0x1222030c31d0a3d 0x107c15682f5036e 0x13e40838457097a)) (q (w 0xc01385c8810b 0x100c38f80f8804f 0x38e19385b881ab 0x142418640f980ae) (w 0x476285833f079a 0x144433580630619 0x17c13a870d00c7 0x1bc038876d00ba))))))) (q (q (q (q (q (q (w 0x3841f983cb0686 0x174407183ef037e 0x17c35b870c82db 0x5de03780710eda) (w 0x1db40bb83e70e19 0x17c031827500de 0xd0c037807100ba 0x17607181bf0ce2)) (q (w 0x9c2e8816d019e 0x172c00a85d101f2 0xf341ed830c80c7 0x2112037c33f09ee) (w 0x5c26880ff0e3e 0x5441c7838b0dbe 0x102c0e4859f02ea 0x5e2e780630132))) (q (q (w 0x38c02b80e100b9 0x77433f405d8ba2 0x173432284610e0a 0x1742e540638ba6) (w 0x16fc06a85cc80bb 0x1742e780718392 0x1a6400a8027002e 0x17622b841c802f)) (q (w 0x39406ac1e10ba5 0xc2e4814505a2 0x5e0138015002e 0x76207cc24d00dd) (w 0x13cc15686310dfa 0x7ac25e842f010a 0x7f412584fb0c5a 0x3fe27c810708ae)))) (q (q (q (w 0x5160df80570279 0x5142e580db0079 0x115c08380f901fe 0x5c0fe80150ba2) (w 0x4dc2e6403d804e 0x5c2e8801d0b9e 0x182201ec03d004e 0x123408d860d0742)) (q (w 0x1fc0f6828d0a6e 0xc7c15a80a900ba 0xfdc2d186c5064a 0x13a427584e3061a) (w 0x157c317825106ce 0xe940a683cd05a2 0x13fc01e806907c2 0x9c00b81fd002a))) (q (q (w 0xf943a540178d32 0x99437b8280807b 0x14443bd85350372 0xd7c3a8830d07ca) (w 0x17627f84590382 0x212c18680b90079 0x105201ec4ff1016 0x19c40ee83430e7e)) (q (w 0xf42e984cd006e 0x1742e680710806 0x129c17085cb0b9e 0x5422c81c106be) (w 0xde34c8027002e 0x4f409c8055024d 0x1560e084590366 0xdc34c800b05a1))))) (q (q (q (q (w 0x2e0138017002a 0x7042a280fb00a9 0xdd4075403783fa 0x127433984c70d76) (w 0x92c12682990d06 0x7040fe80370492 0x9c00b800b08b2 0xd1c165400b802a)) (q (w 0x16342a68839009e 0x27412d853d0ace 0x9b4370802d0c26 0x62200ac4c30d36) (w 0xfc21f844105b6 0xec34085e2802f 0xc4229821a804f 0x9b43dc876702d2))) (q (q (w 0x17b4016c69b01b2 0x172c00580270852 0x93c0188290804f 0x8405f80c30292) (w 0x22407681db0842 0x19e411c822b0106 0x53c19985d30162 0x13f40e482290b7e)) (q (w 0x2c225840b004e 0x2c203844b0d22 0x171c00a85cc804f 0x9c2e880030852) (w 0x5634c85c50016 0x195c0068109055d 0x41418681470706 0x101c22884d709ee)))) (q (q (q (w 0x9e31181210246 0xde2e280750b95 0xbdc1c282fd0019 0x154c16982b70d7a) (w 0x11442e4803f874a 0xdc001800b002a 0xde2408616802b 0x18d402ac1110d35)) (q (w 0x9fa02ec00b002a 0xd74186826307a2 0x1812034c50b0ebe 0x13f42148069005a) (w 0xb6005844f092a 0x17cc2ff82a30d0d 0xb4034c22b023e 0x7d2016c01500ba))) (q (q (w 0x724349805d818a 0x2c00a86350222 0x1d61ae830c80e3 0x12542f7875f02b2) (w 0x1c42f4852500ff 0x5401685e30bce 0x154351402d8016 0x2c00a8495005a)) (q (w 0x182c16e402d8b8a 0x131c26083650766 0x6bc06f85bb0386 0xdc1e585f90546) (w 0x17dc2f887fb0c8e 0x125427e800309ce 0x98201bc00b089e 0x2c01b8069089e)))))) (q (q (q (q (q (w 0x1f6a01bc02d002a 0xc341de84e50432 0x44416783c90a92 0x99432c81f30452) (w 0x139c2fb87fb1092 0x2c22784950006 0x15411584cc80ab 0x54253803705c2)) (q (w 0xb60168575005a 0x13a40bd86910e49 0xde32683e10f4a 0x54227802d0d32) (w 0x14a42e640158016 0xf1a016c5c70ba2 0x17841ed83e51096 0x140412184f707d6))) (q (q (w 0x172c05285c680ab 0x5402a85d280d3 0x3842dc40718016 0xd640c58265052e) (w 0x44425784b103ea 0x117c3d38441091a 0x13f442587ab0b5e 0x14040e485d105a6)) (q (w 0x18ac1398030814b 0x88437f86e90b6a 0x22c1c585b702a2 0x5d42cf85cd01a6) (w 0x90c05280990b7e 0x1c42e981c90ba2 0x2c034801508a2 0x44402e81f880e3)))) (q (q (q (w 0x145c03181c90c46 0x2c03485d100e2 0xbba02ec6990b96 0xe62031c49506ba) (w 0x139c28c83ed0a06 0x10b41a1845f00c6 0x172c39584c104c6 0x1740e08495089e)) (q (w 0xfa02ec0150016 0x112c016406988a2 0x1a423880af0ba6 0x2c00a805d0d32) (w 0x20e41c3829080e3 0x184c0a48343013a 0x9d43db86590062 0x1a44106833304ca))) (q (q (w 0x171c0168529080e 0x174c0e485d101aa 0x13f423883e1015e 0x17434c80690852) (w 0x56038800b002a 0x13f420387a3004d 0xd0c035402788a2 0x1b6425784b1002e)) (q (w 0x123442587c708be 0x114427e87a70f46 0x9c02b825904aa 0x117c14e8394802f) (w 0x41c27c841f0846 0x4bc03a4031880e 0x74c0f7405d8ebe 0x13e41758025028e))))) (q (q (q (q (w 0x113c2038257020e 0x3f41e9804e80d7 0xaec19a8465054e 0xd1c0088689110e) (w 0x2027c2a3065a 0x1884027866d0542 0xe4421485c70546 0x174422585cd009f)) (q (w 0x2405440719126 0xac41f287cd0fbe 0x108c3488183061a 0x95427e8407020e) (w 0x173402785d080eb 0xea403880751126 0x13e2e9800b002a 0x2a408181230275))) (q (q (w 0xa04056848702b6 0x212c18687c707ca 0x142c228836106d6 0x1c602b825904aa) (w 0x105c15980ed0771 0x1c417d829d08ba 0x15c00b84f10802 0x9c12a82d308a2)) (q (w 0x5412c800b009e 0x9c3ff85cd0b72 0x1e4a00bc04f0016 0x9e14e85b900ae) (w 0x1d242df85b70295 0x114400b80dd004e 0x13c00587ff05a6 0x172c00a88930ba2)))) (q (q (q (w 0x112c01840178ba6 0x15040ca8336804f 0x1fc407e85590ad6 0x103c00c87590a3e) (w 0x1c6c382854b08c2 0x9c2e8871d0b9a 0x5c2e280150016 0xc602e85d2802f)) (q (w 0x15e27e804f892a 0x1ee41ea819307e5 0x3a038c7b30dd2 0xe040008231068a) (w 0x11ac33687990d0e 0x10a42e385cd0546 0x1c2000c0270722 0xb842e6871b0756))) (q (w 0x129c013871d0002 0x5c00a85c500ae 0x634c85cb0016 0x1e8c0a381d70019) (w 0x13e421282af05d6 0x13f42038257020e 0x7c039089e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033958440),(1,87),(2,122052703469609),(5,1884200),(7,8892371100949497151528),(9,37936372719621),(10,434216),(13,1126021967063269487),(14,12953026612),(16,13423386765),(17,9002857885867223064628),(18,73753035317191153793925269),(22,131956697792637),(23,1080943082788888617),(24,9076883582631608811572),(26,9335160520960886161614),(27,1085495069049102551),(29,62128917061685),(30,9335137987018555400349),(31,1044962122244219081),(32,8892371098751414616238),(33,564568667924492009579769552948),(34,132506655170695),(35,4132525571261233176605),(36,180756776931144553109288796164),(38,9076829470707073490961),(39,9076883578783318114356),(41,70126220870269782511984775),(42,9335092958720071229633),(44,1013416031379660852),(46,9335160519312491077684),(48,7896071240446439686230),(49,1085495069049020620),(50,222657614782496),(51,1139543211977138369),(52,1040455223410761768),(53,609139345632466072990137090088),(54,126451219996713),(55,76473413563734498691522748),(59,37782658542149351430848553),(60,10231749292887458835865528760150922406713966772228),(61,52291945363584463420923956),(62,102266997989525),(63,72846304054482387015270464),(64,121508518387858),(66,5111761500558420008017128279408680),(72,1035913683048079454),(73,2324487924316599558148),(74,86321663098932),(75,86321663090740),(79,45084875849733),(81,16980123700),(83,5132058769976014949087129548357684),(87,16980385985),(89,68727060406301),(91,8389492787),(92,1139543211641413805),(93,563006581827248151),(98,6510075927),(100,6510215231),(101,53330542239782),(102,828731058497036340),(104,10469515297),(113,9664602209),(116,72845713434362821185372188),(128,88255274550017976772689957),(131,125905154768936),(133,125905692565556),(134,72846562344937014544752692),(135,1026915284114505769),(140,1085491219684491454),(141,9076797989497932324916),(142,76473413563734498691522717),(146,95668719894569),(148,12415574057),(151,1139545961829867572),(154,101716705206312),(157,8560081975006121230376),(159,4575080795294830788636),(171,105015844151461),(174,563012082741026845),(177,138554371768461),(178,72846230253996941488062504),(179,37783101313538468883054636),(183,76473413563732299667996829),(184,4058562946884010631206),(185,7449518127),(186,3557064724),(188,3557105669),(189,1130536013192290512),(190,1013428677844189318),(195,1085491219683835965),(199,1841988191922470916),(203,1819489987478298665),(204,1248992833604426107617346064674998999178330116),(205,309519165997400627436425879556),(206,9003042494412235284497),(213,33852284393686771224117264),(216,106115355779217),(221,8301904132362596393012),(224,132504104607784),(226,1139545961829769405),(229,18135842856281024290144260),(230,2213848004916915970054),(232,279247368904425476),(236,972895730838110406),(239,562979093835259945),(243,8449626711987856973876),(244,846777896022474804),(245,9002857885867223318580),(248,9002857882567748780084),(254,106115287646248),(255,56631358824489),(256,12886417449),(261,68725987041306),(265,6510207049),(274,8389091357),(278,8892339555405973422121),(281,8892339555405973422133),(283,15034138720),(286,66497856775238580838645812),(287,131954818285649),(289,139103724642493),(290,139100905914420),(291,1139543212245573696),(293,106115556941876),(296,9298172441277165543580),(298,16980549684),(301,224851335888900),(302,8486529149601176789033),(303,8855504620655411175476),(305,1085498367650930864),(314,12953575596),(316,55528894308381),(319,619044377472999064940231270432),(351,40136872099845),(356,29140413980717),(360,123709488177312),(363,5111763977041743881836601866100777),(369,3689691127350883926025),(374,60480052420646),(377,9298185943824139198505),(380,1040450275608486089),(387,8781663611062125641878),(388,1085497266461532336),(389,1130533264211607716),(395,37783101318059662709833774),(401,6788964831207721869364),(409,123709890871453),(416,3579010655760257744928),(426,37781809897339221321302060),(429,101553901355192311743774736),(430,15973703895),(439,8302034753246612160657),(446,1139540463198068893),(454,9335160519311148826676),(457,139103724904655),(458,8389492804),(461,3800470677580335595524),(462,999917878962077846),(467,139103322218702),(469,15032918049),(470,72846562326921515114274992),(471,33853944789819433645621292),(474,68725986926624),(479,72846488364282292471103628),(482,60480052248617),(491,3355779079),(492,436889300593090577),(494,9003096601389707141321),(497,41543364811492490000959981159411204128),(506,1013428120571068457),(509,139104194642135),(524,16443621598),(531,15973728467),(538,9076798001586788524070),(541,619039843300095640392799936662),(542,8892402614602286104749),(545,19647295310230787215900676),(549,128108608659496),(551,132506789404712),(552,128108608430120),(557,1049465172316979241),(561,120410953269398),(568,1085494518890373160),(569,8892402623948134940845),(570,4888650043762520512663071759909037),(583,1108012516825874604),(587,1085494519158989007),(593,1918587497101152796676),(617,9224371954176464830505),(622,55529901105197),(627,16913186940),(636,16443547700),(640,139103724822735),(646,105014568730665),(660,68727060865097),(667,15973728446),(669,222652446851076),(671,1613906),(672,213858904293420),(673,218254266122244),(679,34156250045217882449068076),(680,3350793),(681,1040455223679312073),(682,1071983720276877513),(683,3350805),(685,6912614447),(686,56631627259945),(688,3350821),(690,30226023524754383364472836),(692,562985691710398512),(694,217707194990636),(695,132503634845736),(696,222105241501740),(697,224854020571180),(698,14362869824),(699,218256615055366),(700,19345063877848428137775132),(702,3350845),(715,3318097),(716,56629546958889),(718,1080990361922641959),(721,1013428127752855750),(727,139103456428220),(729,68726725320740),(730,373841655125557252),(731,62128917159968),(754,123615026513588734533140508),(766,56629546786838),(777,4161183766),(780,75566055071188231870718099),(781,508963387104108580),(782,139104194666711),(784,6778593316),(785,1040457422434017446),(786,56628405936150),(794,132506655170726),(797,1139543210634739869),(798,125352715100269),(799,139102985756733),(801,4563820564),(803,139104731644126),(804,109960826789897),(805,3320765255821304053764),(806,132506655138011),(807,4026966052),(808,30226466255621554296102916),(810,74357830308921993313255549),(812,4161183782),(816,55530236583977),(817,1026930679088717888),(819,1085498367650955437),(820,9298244508218461790415),(821,16845750444),(822,6778667081),(823,2140020493476518051844),(824,6510215221),(826,16845873277),(829,68727664689229),(831,8389492756),(832,62128917127221),(834,8389287996),(835,8389165116),(838,13429734148748914237484),(841,3557081110),(844,214),(845,4362510374),(846,56628070391816),(848,68727664943205),(849,8892402627247341117606),(851,27490945146916),(852,1139543209829457972),(855,508946894631018513),(856,8449455563653923258420),(858,139104396026044),(859,122609976590540),(860,2535581007851886648687804327264297),(863,14967038156),(864,508966136420106257),(865,60480052568102),(867,56631627399206),(868,131951059410985),(869,1108018015457779889),(871,56629010014249),(872,463926289976598566),(873,1108018014384013484),(878,68010268680581851062206621),(879,163859),(881,62126769381408),(882,1837530776884428881),(883,60480052568105),(884,6510305312),(885,8389099540),(886,508942496047636512),(889,139103120842942),(896,224307956162592),(898,68727060865060),(901,8389091381),(902,1126030763626258622),(903,4161060884),(908,8389009453),(909,8389435469),(910,8389140539),(913,1135039613288546406),(915,15053106176229601189969),(919,132506655113406),(923,33853944789817235360546820),(924,22542538678277),(925,1139545961830031567),(926,8389271629),(928,8389353532),(930,8892371097102147199126),(931,74357203047562044994289814),(932,745540),(934,56631627472937),(935,1085494517548261569),(938,1135037413527888044),(940,8389492827),(942,9224480054319941140686),(943,139104395911375),(949,3062420749206180511748),(952,74357129116421076875182118),(955,132506654875825),(957,1085489570416959660),(962,30225949719762040749342724),(965,62128917299273),(977,1044962122311262409),(978,137455128600798),(980,132506252337342),(983,279796211056053176074787405828),(984,68176163799068),(988,6510092336),(989,9298244506562213519399),(990,8254898198),(993,123315045791168742289932332),(997,10182976556045925785604),(1000,10133946418),(1009,114905475432480),(1019,139103322169534),(1021,139104396042430),(1022,15089760920264280948740),(1025,9261373532570748764310),(1026,74357719556396108056346774),(1028,14966071361),(1029,1139543210634780829),(1031,137454457438398),(1032,55528894308372),(1034,626470203840285489743847989396),(1039,4094124070),(1046,88255274414892394825711620),(1051,8892344075503711551645),(1052,62127776063527),(1057,2656412220204165152772),(1061,139103053660317),(1064,60480052076566),(1069,55531914207237),(1072,508942496182009897),(1073,563012082741321801),(1074,563012080190865453),(1083,292768064666509353),(1084,56629211340841),(1089,26391030702085),(1094,137455128600766),(1095,60480052314153),(1097,8322023476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076012,get4 s2076012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5e00a801d0001 0x94190825f03d1 0x41c27c841f0846 0x9e0fe84070896) (w 0x540008017005a 0xc840ec40398016 0x107c21180850f46 0x1144203810709f2)) (q (w 0x3342e6405785a6 0x174400b851700ae 0x5400081fd0072 0x98c03140178016) (w 0x5c0e08495089e 0x634c800b0002 0x13f412a83930069 0x42e9801787c2))) (q (q (w 0x10ea01ac00b002a 0x7d40fc82650136 0x71c27684f30222 0xac400f81f10276) (w 0xc84244815b02c2 0x13e420f8423004a 0x2c203844b020e 0x174419185cc803f)) (q (w 0x7c034802c804b 0xf840348017006a 0x1a6400080150016 0xb639d838c803f) (w 0x594007813500d5 0x3e32684fd0c6a 0x9fc06780c100c1 0x12fc22f80030aea)))) (q (q (q (w 0x58c10a820f06da 0x12fc2b78755111a 0xdb4131866702f6 0x139c0078669061a) (w 0x113c3268037005a 0x2c27e801f092a 0x171a007c001002a 0x742e885cd0646)) (q (w 0x1a642388069004e 0x54000800f03fa 0xec2ce40018016 0x1802005c0010d36) (w 0x2e000800b10f2 0x26c15a88030a69 0x1b3c312800504ca 0x7fc2e7400f89fe))) (q (q (w 0xad426940158002 0x13fc1cf839d09d6 0x9e04486de803f 0x9cc2ec82190399) (w 0x181408e806f07ae 0xb630086cf0392 0x17fc01680bb0c01 0x179c11b86250aba)) (q (w 0x400580150c02 0x117c1be80d08017 0x123413284b10512 0xf8427f86470fee) (w 0x2c1f0800e802b 0x2e34c85cf0002 0x32016c5770395 0xc3430c846305b6))))) (q (q (q (q (w 0x3cc1a98784801b 0xe3c01386710b6e 0x23c069827902ea 0x3201ac1c907ae) (w 0x1592006c30d0a22 0x96c1a4834f0e4e 0x7241eb86810ce2 0x5c201bc02702f2)) (q (w 0x44c0b9819104e6 0x1c2c2b640398392 0xf5c01c80270a86 0xe60e481df02f2) (w 0x384222848d005d 0x16bc40a811105a6 0x20c04487af0b8e 0x204407a86611096))) (q (q (w 0x90c02a85cd0a02 0x174c2df803b0b8a 0x13f41eb8035006e 0x40bc81c90016) (w 0x110c43b402f8b96 0x1a6c13681130c26 0x174201ac1c907ae 0x18fc258402f805e)) (q (w 0x171201bc1a310c2 0x12341328037015e 0xe4c30e87f7074e 0x174c000802f0016) (w 0x1a642e880010072 0x2144132801a8017 0xf8a00dc11703f6 0xa24132820504de)))) (q (q (q (w 0x40d184ff0dda 0x2c44983ab0a16 0xc5a017c5d30b96 0x140c28c86e904de) (w 0x9941e5832f0a6a 0x13fc14483ef07e6 0xe2a01bc71d0346 0x66c0b340398946)) (q (w 0x186c34e84910022 0x4643281a3078a 0xbc00080d9006d 0x1b44283854e8077) (w 0x15632886a10d86 0x1a7403980331085 0x12a42568851111e 0xe2439c80550eb2))) (q (q (w 0xd4c08b84350716 0x173c019c359069e 0x13fc1f783f3065e 0x32406381fa80af) (w 0xd24019406187da 0x13fc2e7811700c2 0xce017800100ae 0x19fc1c584a905d9)) (q (w 0x155c3e5838880af 0x2ac10586e500aa 0x15c0418739017a 0x45c2df824b00be) (w 0x33c18780e301a6 0x173c3c583ed0692 0xf2c35f83ef0b8a 0x4005803b0066)))))) (q (q (q (q (q (w 0xdc2e24033805e 0xe3c25686b8806f 0x20b201dc3530cfe 0x49439c802900a2) (w 0x155431184a10222 0x63c11d40558816 0x2dc078850707ae 0x1c1407b86a10a3e)) (q (w 0xec02a85cd08c2 0x1c042b085510afa 0xd641f7832f079e 0x9ec1f983530b8e) (w 0x2c0178033006e 0xdfc01d40378002 0x2da01dc3490716 0x20e40fb81cf062e))) (q (q (w 0x3241e783d5018e 0x14fa02ac3ed00c2 0x49401480530b6a 0x112408884a10e72) (w 0x1792014c6230aaa 0x1c9c28f80f10a0e 0x173423087050d42 0xd3c01d85c70052)) (q (w 0x1541a183530692 0xbc06c80d301c6 0x2c01980370002 0x218410f80108053) (w 0xa601485ca8023 0x127c28982150e19 0x8f405e83330102 0xbe02d800707c2)))) (q (q (q (w 0xce15a84eb0b45 0x6e1f085fd0036 0xde136886503a1 0xf8400f809b0035) (w 0x127c16c83068037 0x9d4247401f87c2 0x154c17c830c8077 0x52029c3a50dba)) (q (w 0x444985d30346 0x174c00885ce802b 0x6c42dc401184da 0xa5c27c819d0a26) (w 0x218c13285cd0a6a 0x173c2e985c707ea 0x15600083e109fe 0x2c00885c50496))) (q (q (w 0xb44014816f0002 0x5742e240118052 0x15e2e785bf002a 0x13fc00a811b00a9) (w 0x2c02b80af07c2 0xa416880110052 0x5604a86b08023 0x7c199836f0019)) (q (w 0x220c04f400d87c2 0x26c0fb803709aa 0x86400a8007001a 0x68c014826d10c2) (w 0x16e400580110002 0x171401284f9033a 0xfa400585c70f62 0x410080b50052))))) (q (q (q (q (w 0x1b04026863c800f 0x25c0174015834a 0xa9432140098012 0x1ec0e881f70106) (w 0x524004800d0136 0x542dc81bb04ca 0xfa427f85c70f62 0x1c01d824b016a)) (q (w 0x4400083e109fe 0xf84029800b0052 0x122003c0110052 0x1bac1358087011a) (w 0x8940d1823110c2 0xc2c27a40098166 0xe3c1bd845f053a 0x20c03e838b0cfe))) (q (q (w 0xad402582be801b 0x7d41d1809d0cde 0x7e0e384f303ee 0x13e4085800d03e1) (w 0x7a006c143080e 0x173400681c70fa2 0x1640dd82650a52 0x242e2803b0236)) (q (w 0x5411280b30b72 0x13fc2e385bf0ba6 0x4400b800107c2 0xb44003800b0052) (w 0x1b8c2e240078052 0x260008007019e 0x12d441c80190335 0x89409881330d5e)))) (q (q (q (w 0x16fc36485b9047e 0x39c32485c7003a 0xa4005800901ca 0x12006c0070002) (w 0x13fc2e7875d0066 0x1124021400587c2 0xb4c01f803b02fa 0x2c0518251000a)) (q (w 0xe941f0800109fe 0x1c00480e5001a 0xe9400d40058052 0x172400285d0800f) (w 0x1fec30040058006 0x19d414b40098c0a 0x1ada005c777111a 0x13fc379875f025e))) (q (q (w 0x1a1c346851e801b 0x1b4442d81988023 0x1b9c3a684030d8e 0xb42b64015822e) (w 0x724139827107ae 0x14ea00bc00102f2 0xf5c09f8571011e 0x8140e4817904e6)) (q (w 0x9b400bc001002e 0x18ec3dd86088033 0x6e002800101d2 0xa8c1f780d71085) (w 0x454186801b09ba 0xf94044808f0432 0x4b409983cb07ce 0x3bc36981750c9e))))))) (q (q (q (q (q (q (w 0x40bc80190292 0x1400185c909fe 0x174a00cc26504da 0x172400c801b801a) (w 0x6613280050006 0x77c01381790125 0x19bc34981310392 0x724385802703be)) (q (w 0x404353401f82f2 0x16ac39b85410ac2 0x220c26785070b4a 0x1a1c008851f0d0a) (w 0xaaa012c6eb0a3a 0x1604069838900ca 0x15c42bc876b0e7a 0x9cc06280c90a82))) (q (q (w 0xe3a012c025040a 0x142009c0131106 0x454064854d0696 0x4b4099854106aa) (w 0x141c15184110d4e 0x1474343851f099e 0xd02014c71b0026 0x814139857901a6)) (q (w 0x7c012871b0052 0xd2c3fe401f8026 0xb9c15586510b0e 0x4cc08a80258192) (w 0x147c18a8153025a 0xa600986870e82 0x454064873d0049 0x4b40998759072a)))) (q (q (q (w 0x4c014815102aa 0x3c423685b2804b 0x14253801f004a 0x6600c826d0002) (w 0x8cc2ff81c50d69 0x17dc006855d09fe 0x1400186050012 0x642e540098002)) (q (w 0x7e01083be8033 0x804007810b03d5 0x7a007c5eb0bd2 0x11fc22d81e70216) (w 0x1c1ee8606803f 0x13241498129003e 0x147410c800f037a 0x13b427484db0002))) (q (q (w 0xdb429b84950a06 0x14d4288830d08fe 0xf8427f86d30f52 0x3e00280030b92) (w 0x1254246806d0001 0xc2e483e10a6e 0x174c00fc00f000a 0xc13685c90fee)) (q (w 0x2200cc2650032 0x10d401c40218f72 0x4c34e81170056 0xad404d8804804b) (w 0xf142cc81fb091a 0x1c3a014c4ff022e 0x28404e84a30cde 0x8c410f801303a2))))) (q (q (q (q (w 0x6414280210456 0x1c8c29b40218002 0x242015c6f30052 0xb630685eb1016) (w 0xb43fd82d70bdd 0x1425380010d9e 0xf941f3830d0796 0x14004802b0036)) (q (w 0x9c337402f8002 0x173a019c6590e16 0x400280290e5e 0x5e401940298032) (w 0x10ac1728078806f 0x45c1e285990662 0x171201cc0030d3a 0x33c01c85cf0016))) (q (q (w 0x129c00983ef07da 0xf2c0008019000a 0xf941f3830d061e 0x8401780290b96) (w 0x114286400b8032 0xeac14440218c6a 0xf42ee40298032 0x1d7c123825d008e)) (q (w 0x14253860d0bd6 0x174a01cc0010d9e 0x13fc01c84950c8e 0x12341e24039800a) (w 0x742e985eb07f6 0x1401c804f0002 0x2e4179401d89fe 0x1b2c23f84c50636)))) (q (q (q (w 0x84351807f04ea 0x1b3c32c8111005a 0xc4002800109fe 0xf9c1f2852f061a) (w 0x13fc002801d0796 0xe2420882e2803b 0x21c26780b70cf6 0x7d409684350716)) (q (w 0x1a7408b8599004a 0x84c38d864a804b 0x17a404e80a10e92 0x1d1a016c6630bc6) (w 0x12543a284ff084e 0x13fc00280250b9e 0x26c0008019003a 0x1b2c1a1843c804b))) (q (q (w 0x17141f6830d04ea 0xf2c1f383e50a5e 0xdc00981d1004a 0x13fc00c8005003a) (w 0x2e01480010016 0x172a018c6cf0d51 0x2e00185c90016 0xc2e4801d005d)) (q (w 0xbe0e481de803b 0xde28e81550a31 0x173a01cc80f0b9d 0xb201dc005111a) (w 0x9d429780210d46 0x45c01d80250b9e 0x140c3de81f50222 0x4c0178037099e)))))) (q (q (q (q (q (w 0x2c0a48019003a 0xc00280290b92 0xa12005c5cb0002 0x2c0028019030e) (w 0x125441b85dc8027 0x961f085370232 0x57c02083090619 0x55c087814108e6)) (q (w 0x144c100802303d6 0x843d2841909da 0x173c1f084950c9a 0x4c2b48231004a) (w 0x33c13d800507ea 0x2c14282190512 0x4e34c80190002 0xaa011c0670b89))) (q (q (w 0xc2e483e1003e 0x171200fc0050002 0x9dc23a40258026 0x193401282750eee) (w 0xfd400f85cf092a 0xc00580130b92 0x2e00c80050002 0x4e05b867b075d)) (q (w 0xfcc1ad83450f85 0x16940088283076a 0x15c42a085730b2e 0x14bc05340118e3a) (w 0x954097805d061a 0x362e9875f001a 0xd200cc0d906b5 0x91200fc00102f2)))) (q (q (q (w 0x13fc35a805d093a 0x96002801f0ba6 0x94204801f0019 0x3613d800509fe) (w 0xb2400b401f8d32 0x99400d81c90016 0x1400f85c9003a 0x99401840178006)) (q (w 0x180411680090c0a 0x260008005002e 0x9c019866f0195 0x5e38c81790e16) (w 0x165c38d80770031 0x63438e81970022 0x5c008c7190342 0x400284a70016))) (q (q (w 0xd441a587c28033 0x9c406481ab0ae6 0x73c009401b8e32 0x7d2009c4cf09aa) (w 0x45c2ad80130036 0xe6c33640138e32 0x1c6c201801510b6 0x173c08b855b0026)) (q (w 0x1425387190032 0x242e580010016 0xa0c3f184c48013 0xf2c186887708f6) (w 0x1741fd835d04ca 0x13f40c5875f0ff6 0x2c00285d3092a 0x1e92009c0010012))))) (q (q (q (q (w 0x4c273850b1012 0x174a009c009000a 0x4c00e82650ff6 0x4e2e580050012) (w 0xfb418683430759 0x146200ac3cb07ca 0x5422f80390a06 0x111c24b8021021a)) (q (w 0x2424a84290316 0x2c00980170b92 0x5600180050002 0x207c0fa816b0355) (w 0x1a1c1ec812b09aa 0x6615186210cda 0x171c3a7844d00c5 0x542e680190b8a))) (q (q (w 0x5c38c80110b92 0x2c00284a70002 0x172c00980030012 0x125430e85d28013) (w 0x1a640028009001a 0x172401185d2801b 0x240018005001a 0x12543268474801b)) (q (w 0x9f43b840118282 0x173c08b83f504ca 0x400683e109fe 0x171a009c0090016) (w 0x1952003c5cf000e 0x111416c830d06da 0x14dc274866b0302 0x125432687a50022)))) (q (q (w 0x34002818b0026 0x241f084ff0016 0x19b400740138d32 0x45c1fa843504ca) (w 0xf8427f800d0b9e 0xc00985c90002 0x172400080070012 0x1dea000c0090006)) (q (w 0x62c2e283e10022 0x1400985c90016 0x80090006 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h15 h27 h28 h44 h46 h52 h58 h60 h64 h76 h81 h91 h106 h127 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u42 := (R (R (R Z3929 u12 12) u76 76) u106 106)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076012 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1445 u76 76) u91 91) u124 124),Z2488,Z4134⟩,⟨(R u65 Z443 65),Z1614,Z2796,(R u65 Z443 65)⟩,⟨(R Z908 u17 17),(R u37 Z1873 37),(R u121 Z3039 121),(R Z908 u17 17)⟩,⟨(R u85 Z1166 85),(R u57 (R u42 Z2074 42) 57),Z3632,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1506,Z2590,(R u65 Z68 65)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1724,(R u127 Z2850 127),(R u27 (R u15 Z529 15) 27)⟩,⟨Z969,(R u101 Z1937 101),(R Z3205 u128 128),Z969⟩,⟨Z1199,Z2221,Z3773,Z1199⟩⟩,⟨⟨(R u65 Z128 65),Z1529,Z2644,(R u65 Z128 65)⟩,⟨Z721,Z1775,(R Z2907 u128 128),Z721⟩,⟨(R u85 Z1060 85),(R u101 Z2000 101),Z3319,(R u85 Z1060 85)⟩,⟨Z1226,Z2370,(R (R Z3922 u12 12) u76 76),Z1226⟩⟩,⟨⟨Z293,Z1549,Z2764,Z293⟩,⟨Z817,Z1818,(R u121 Z2934 121),Z817⟩,⟨(R u85 Z1111 85),Z2044,Z3496,(R u85 Z1111 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u127 Z2414 127),Z4048,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1456 21),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4146⟩,⟨(R u42 Z469 42),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2803 u117 117),(R u42 Z469 42)⟩,⟨Z925,(R u101 Z1891 101),(R (R Z3129 u53 53) u63 63),Z925⟩,⟨(R u85 Z1171 85),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3644,(R u85 Z1171 85)⟩⟩,⟨⟨Z88,Z1512,Z2594,Z88⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u42 Z1732 42),Z2862,(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z989,Z1957,Z3209,Z989⟩,⟨Z1205,(R (R (R Z2275 u76 76) u106 106) u124 124),Z3816,Z1205⟩⟩,⟨⟨Z151,Z1537,Z2676,Z151⟩,⟨(R u15 Z734 15),(R Z1788 u33 33),(R Z2911 u128 128),(R u15 Z734 15)⟩,⟨Z1076,Z2019,Z3327,Z1076⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2380 u106 106),(R (R Z3930 u12 12) u76 76),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z377 u136 136),(R u15 Z1556 15),Z2768,(R Z377 u136 136)⟩,⟨(R (R Z824 u76 76) u79 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2939 121),(R (R Z824 u76 76) u79 79)⟩,⟨(R u21 Z1130 21),Z2049,Z3517,(R u21 Z1130 21)⟩,⟨Z1335,Z2435,Z4071,Z1335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),Z2560,(R u1 Z38 1)⟩,⟨(R u42 Z479 42),Z1649,Z2813,(R u42 Z479 42)⟩,⟨Z936,(R u37 Z1906 37),(R u127 (R u121 Z3143 121) 127),Z936⟩,⟨Z1189,Z2170,Z3663,Z1189⟩⟩,⟨⟨(R u1 Z102 1),Z1516,(R (R (R Z2615 u52 52) u59 59) u179 179),(R u1 Z102 1)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1760 u97 97) u106 106),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z665 u69 69) u79 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R u127 Z3258 127) u128 128),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R (R Z2299 u46 46) u173 173),Z3854,Z1216⟩⟩,⟨⟨(R Z163 u12 12),Z1541,Z2683,(R Z163 u12 12)⟩,⟨(R u15 Z780 15),Z1798,(R u57 Z2926 57),(R u15 Z780 15)⟩,⟨(R u21 Z1081 21),Z2026,Z3359,(R u21 Z1081 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2387,(R (R Z3936 u12 12) u76 76),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z405,(R u27 (R u15 Z1565 15) 27),(R Z2777 u53 53),Z405⟩,⟨Z896,Z1845,(R u121 Z2943 121),Z896⟩,⟨(R u21 Z1141 21),Z2054,Z3524,(R u21 Z1141 21)⟩,⟨Z1339,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4104,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1500,(R (R (R Z2567 u52 52) u58 58) u178 178),(R u1 Z45 1)⟩,⟨(R (R Z507 u76 76) u106 106),(R Z1657 u128 128),Z2839,(R (R Z507 u76 76) u106 106)⟩,⟨Z946,(R u101 Z1932 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z946⟩,⟨Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3689,Z1194⟩⟩,⟨⟨(R u65 Z116 65),Z1520,Z2626,(R u65 Z116 65)⟩,⟨Z700,Z1771,Z2888,Z700⟩,⟨Z1037,(R u101 Z1985 101),(R (R u127 Z3262 127) u128 128),Z1037⟩,⟨Z1221,Z2358,(R (R Z3895 u12 12) u76 76),Z1221⟩⟩,⟨⟨(R Z189 u76 76),Z1545,Z2692,(R Z189 u76 76)⟩,⟨(R u15 Z787 15),Z1808,(R u121 Z2930 121),(R u15 Z787 15)⟩,⟨(R u85 Z1104 85),Z2031,Z3488,(R u85 Z1104 85)⟩,⟨(R (R Z1282 u81 81) u91 91),(R u15 Z2400 15),Z3952,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1600 u79 79) u91 91),Z2792,(R u1 Z420 1)⟩,⟨Z901,Z1866,(R u121 Z2979 121),Z901⟩,⟨(R Z1154 u151 151),Z2060,Z3598,(R Z1154 u151 151)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2483,Z4125,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1447,(R u57 Z2490 57),Z4137⟩,⟨Z459,Z1620,Z2797,Z459⟩,⟨Z920,(R u37 Z1875 37),Z3105,Z920⟩,⟨(R u85 Z1167 85),(R u121 Z2102 121),Z3635,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1507,Z2591,(R u65 Z69 65)⟩,⟨(R u15 Z530 15),(R u42 Z1726 42),(R u127 Z2852 127),(R u15 Z530 15)⟩,⟨Z972,(R u101 Z1938 101),(R Z3206 u128 128),Z972⟩,⟨Z1200,Z2222,Z3774,Z1200⟩⟩,⟨⟨(R u65 Z129 65),Z1530,Z2645,(R u65 Z129 65)⟩,⟨Z723,Z1782,Z2908,Z723⟩,⟨(R u85 Z1062 85),Z2011,Z3321,(R u85 Z1062 85)⟩,⟨Z1227,Z2371,(R (R Z3923 u12 12) u76 76),Z1227⟩⟩,⟨⟨Z336,Z1552,Z2765,Z336⟩,⟨Z818,Z1822,(R u121 Z2935 121),Z818⟩,⟨(R u85 Z1112 85),Z2045,Z3500,(R u85 Z1112 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u127 Z2416 127),Z4067,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1461 21),Z2541,Z4150⟩,⟨Z476,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2804 u117 117),Z476⟩,⟨Z927,(R u101 Z1895 101),(R u127 (R u121 Z3132 121) 127),Z927⟩,⟨Z1182,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3645,Z1182⟩⟩,⟨⟨(R u1 Z90 1),Z1513,Z2606,(R u1 Z90 1)⟩,⟨Z618,(R Z1735 u33 33),Z2863,Z618⟩,⟨Z990,Z1958,(R Z3210 u128 128),Z990⟩,⟨Z1206,Z2276,Z3817,Z1206⟩⟩,⟨⟨Z157,Z1538,Z2677,Z157⟩,⟨(R u15 Z743 15),(R Z1791 u33 33),(R u57 Z2923 57),(R u15 Z743 15)⟩,⟨(R u21 Z1077 21),Z2020,Z3328,(R u21 Z1077 21)⟩,⟨(R u57 Z1242 57),Z2382,(R (R Z3931 u12 12) u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨Z402,(R u27 Z1558 27),Z2770,Z402⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2940 121),(R (R Z825 u76 76) u79 79)⟩,⟨(R u21 Z1131 21),Z2050,Z3519,(R u21 Z1131 21)⟩,⟨Z1336,Z2444,Z4072,Z1336⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1482 85),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u1 Z39 1)⟩,⟨(R Z480 u12 12),(R Z1654 u128 128),(R (R Z2830 u53 53) u63 63),(R Z480 u12 12)⟩,⟨(R u27 Z941 27),(R u37 Z1908 37),(R u127 (R u121 Z3144 121) 127),(R u27 Z941 27)⟩,⟨Z1190,Z2188,Z3665,Z1190⟩⟩,⟨⟨(R u1 Z103 1),Z1517,(R (R (R Z2616 u52 52) u59 59) u179 179),(R u1 Z103 1)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1763 u97 97) u106 106),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R (R u127 Z3259 127) u128 128),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1217,(R u101 Z2304 101),Z3866,Z1217⟩⟩,⟨⟨Z174,Z1542,Z2685,Z174⟩,⟨(R u15 Z781 15),Z1799,(R u57 Z2927 57),(R u15 Z781 15)⟩,⟨(R u21 Z1083 21),Z2028,Z3412,(R u21 Z1083 21)⟩,⟨(R u121 Z1268 121),(R u15 Z2389 15),(R (R Z3938 u12 12) u76 76),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),(R u27 (R u15 Z1570 15) 27),(R Z2778 u53 53),(R u1 Z408 1)⟩,⟨Z897,Z1849,(R u121 Z2944 121),Z897⟩,⟨(R u21 Z1142 21),Z2055,Z3525,(R u21 Z1142 21)⟩,⟨Z1340,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4105,Z1340⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1501,Z2579,(R u65 Z63 65)⟩,⟨Z512,(R Z1658 u128 128),(R u127 Z2840 127),Z512⟩,⟨(R u27 Z954 27),(R u101 Z1933 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u27 Z954 27)⟩,⟨Z1195,Z2217,Z3694,Z1195⟩⟩,⟨⟨(R u65 Z118 65),Z1521,Z2639,(R u65 Z118 65)⟩,⟨Z710,Z1772,Z2891,Z710⟩,⟨Z1038,(R u101 Z1987 101),(R u127 Z3263 127),Z1038⟩,⟨Z1222,Z2359,Z3908,Z1222⟩⟩,⟨⟨Z284,Z1546,(R Z2697 u124 124),Z284⟩,⟨Z792,Z1811,(R u121 Z2931 121),Z792⟩,⟨(R u85 Z1106 85),Z2034,Z3489,(R u85 Z1106 85)⟩,⟨Z1288,Z2409,Z3953,Z1288⟩⟩,⟨⟨(R u65 Z434 65),Z1606,Z2793,(R u65 Z434 65)⟩,⟨Z903,Z1867,(R u121 Z2981 121),Z903⟩,⟨(R u85 Z1156 85),Z2064,Z3602,(R u85 Z1156 85)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2484 u128 128),Z4126,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1449 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4139⟩,⟨Z465,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2798,Z465⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),Z922⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),Z3639,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1510,Z2592,(R u65 Z70 65)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u42 Z1727 42),(R Z2855 u117 117),(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1939 101),(R Z3207 u128 128),(R (R Z983 u81 81) u91 91)⟩,⟨Z1201,Z2254,Z3810,Z1201⟩⟩,⟨⟨(R u65 Z130 65),Z1533,Z2646,(R u65 Z130 65)⟩,⟨(R u15 Z730 15),Z1785,(R Z2909 u128 128),(R u15 Z730 15)⟩,⟨(R u85 Z1066 85),Z2016,Z3322,(R u85 Z1066 85)⟩,⟨Z1231,Z2375,(R (R Z3925 u12 12) u76 76),Z1231⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1553,Z2766,(R (R Z352 u69 69) u79 79)⟩,⟨Z819,Z1825,(R u121 Z2937 121),Z819⟩,⟨Z1128,Z2047,Z3501,Z1128⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u127 Z2420 127),Z4069,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1462 21),Z2547,Z4152⟩,⟨(R u42 Z477 42),Z1635,Z2806,(R u42 Z477 42)⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3137 121),Z929⟩,⟨Z1187,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3651,Z1187⟩⟩,⟨⟨(R u1 Z91 1),Z1514,Z2610,(R u1 Z91 1)⟩,⟨Z651,Z1750,Z2875,Z651⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u127 Z3255 127),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1213,(R u37 Z2287 37),Z3820,Z1213⟩⟩,⟨⟨Z160,Z1539,Z2679,Z160⟩,⟨(R u15 Z744 15),Z1796,(R u57 Z2924 57),(R u15 Z744 15)⟩,⟨(R u21 Z1078 21),Z2022,Z3351,(R u21 Z1078 21)⟩,⟨(R u57 Z1245 57),Z2383,(R (R Z3932 u12 12) u76 76),(R u57 Z1245 57)⟩⟩,⟨⟨Z403,(R u27 (R u15 Z1559 15) 27),Z2771,Z403⟩,⟨Z883,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2941 121),Z883⟩,⟨(R u21 Z1133 21),Z2051,Z3521,(R u21 Z1133 21)⟩,⟨Z1337,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4075,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1487 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u1 Z43 1)⟩,⟨Z491,(R Z1655 u128 128),(R u127 Z2837 127),Z491⟩,⟨(R u27 Z944 27),(R u37 Z1911 37),(R u121 Z3150 121),(R u27 Z944 27)⟩,⟨Z1191,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3668,Z1191⟩⟩,⟨⟨(R u1 Z104 1),Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),(R u1 Z104 1)⟩,⟨Z671,Z1765,(R (R (R Z2885 u52 52) u64 64) u184 184),Z671⟩,⟨Z1020,(R u37 Z1970 37),(R (R u127 Z3260 127) u128 128),Z1020⟩,⟨Z1219,(R u101 Z2311 101),Z3868,Z1219⟩⟩,⟨⟨Z177,Z1543,Z2686,Z177⟩,⟨(R u15 Z785 15),Z1800,(R u57 Z2928 57),(R u15 Z785 15)⟩,⟨(R u21 Z1085 21),Z2029,Z3415,(R u21 Z1085 21)⟩,⟨(R u121 Z1271 121),(R u15 Z2391 15),Z3946,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u127 Z1583 127),Z2790,(R u1 Z414 1)⟩,⟨Z898,Z1859,(R u121 Z2945 121),Z898⟩,⟨(R u21 Z1143 21),Z2056,Z3545,(R u21 Z1143 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2474,Z4112,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1503,Z2588,(R u65 Z64 65)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1712,(R u127 Z2841 127),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u27 Z956 27),(R u101 Z1934 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u27 Z956 27)⟩,⟨Z1196,Z2218,Z3756,Z1196⟩⟩,⟨⟨(R u65 Z125 65),Z1524,Z2641,(R u65 Z125 65)⟩,⟨Z718,Z1773,Z2897,Z718⟩,⟨Z1041,(R u101 Z1996 101),Z3317,Z1041⟩,⟨Z1223,Z2365,Z3909,Z1223⟩⟩,⟨⟨Z287,Z1547,(R Z2698 u124 124),Z287⟩,⟨Z793,(R Z1813 u97 97),(R u121 Z2932 121),Z793⟩,⟨(R u85 Z1107 85),Z2042,Z3491,(R u85 Z1107 85)⟩,⟨Z1305,(R u127 Z2411 127),Z3954,Z1305⟩⟩,⟨⟨(R u65 Z440 65),Z1608,Z2794,(R u65 Z440 65)⟩,⟨(R Z904 u17 17),Z1868,(R u127 (R u121 Z3036 121) 127),(R Z904 u17 17)⟩,⟨(R u85 Z1157 85),(R u57 (R u42 Z2067 42) 57),Z3604,(R u85 Z1157 85)⟩,⟨Z1431,(R Z2485 u128 128),Z4131,Z1431⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1452 21),(R u121 Z2516 121),Z4141⟩,⟨(R u42 Z466 42),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2802 u117 117),(R u42 Z466 42)⟩,⟨Z924,(R u101 Z1889 101),(R u57 Z3112 57),Z924⟩,⟨(R u85 Z1170 85),(R u121 Z2109 121),Z3641,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1511,Z2593,(R u65 Z71 65)⟩,⟨(R u27 Z532 27),(R u42 Z1729 42),Z2859,(R u27 Z532 27)⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1941 101),(R Z3208 u128 128),(R (R Z988 u81 81) u91 91)⟩,⟨Z1202,(R (R (R Z2273 u76 76) u106 106) u124 124),Z3813,Z1202⟩⟩,⟨⟨Z147,Z1536,Z2674,Z147⟩,⟨(R u15 Z731 15),(R Z1787 u33 33),(R Z2910 u128 128),(R u15 Z731 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2017,Z3325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1235,(R Z2377 u106 106),(R (R Z3928 u12 12) u76 76),Z1235⟩⟩,⟨⟨Z370,(R u27 Z1554 27),Z2767,Z370⟩,⟨Z823,Z1831,(R u121 Z2938 121),Z823⟩,⟨Z1129,Z2048,Z3505,Z1129⟩,⟨Z1317,(R u127 Z2425 127),Z4070,Z1317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1475 85),Z2551,(R u1 Z37 1)⟩,⟨(R u42 Z478 42),Z1638,Z2812,(R u42 Z478 42)⟩,⟨(R Z932 u81 81),Z1905,(R u121 Z3138 121),(R Z932 u81 81)⟩,⟨Z1188,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3661,Z1188⟩⟩,⟨⟨(R u1 Z92 1),Z1515,Z2613,(R u1 Z92 1)⟩,⟨Z654,Z1754,(R (R (R Z2880 u52 52) u64 64) u184 184),Z654⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u127 Z3257 127),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1215,(R u37 Z2290 37),Z3823,Z1215⟩⟩,⟨⟨(R Z162 u12 12),Z1540,Z2680,(R Z162 u12 12)⟩,⟨Z777,Z1797,(R u57 Z2925 57),Z777⟩,⟨(R u21 Z1080 21),Z2025,Z3352,(R u21 Z1080 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u15 Z2386 15),(R (R Z3933 u12 12) u76 76),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z404,(R u15 Z1561 15),(R Z2776 u53 53),Z404⟩,⟨Z894,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2942 121),Z894⟩,⟨(R u21 Z1140 21),Z2052,Z3522,(R u21 Z1140 21)⟩,⟨Z1338,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4077,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1493 85),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u1 Z44 1)⟩,⟨Z502,(R Z1656 u128 128),Z2838,Z502⟩,⟨(R u27 Z945 27),(R u37 Z1912 37),Z3158,(R u27 Z945 27)⟩,⟨Z1193,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3670,Z1193⟩⟩,⟨⟨(R u65 Z115 65),Z1519,(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z115 65)⟩,⟨(R (R Z695 u46 46) u142 142),Z1770,Z2886,(R (R Z695 u46 46) u142 142)⟩,⟨Z1036,(R u37 Z1972 37),(R (R u127 Z3261 127) u128 128),Z1036⟩,⟨Z1220,Z2325,Z3871,Z1220⟩⟩,⟨⟨Z186,Z1544,Z2689,Z186⟩,⟨(R u15 Z786 15),Z1801,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 Z786 15)⟩,⟨(R u85 Z1103 85),Z2030,Z3420,(R u85 Z1103 85)⟩,⟨(R u121 Z1280 121),(R u15 Z2395 15),Z3951,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z415 1),(R u127 Z1588 127),Z2791,(R u1 Z415 1)⟩,⟨Z899,Z1865,(R u121 Z2977 121),Z899⟩,⟨(R u21 Z1144 21),Z2057,Z3547,(R u21 Z1144 21)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2482 u128 128),Z4124,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1504,Z2589,(R u65 Z65 65)⟩,⟨(R u27 Z528 27),(R u42 Z1723 42),(R u127 Z2849 127),(R u27 Z528 27)⟩,⟨(R Z959 u17 17),(R u101 Z1936 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨Z1197,Z2219,Z3767,Z1197⟩⟩,⟨⟨(R u65 Z126 65),Z1527,Z2642,(R u65 Z126 65)⟩,⟨Z719,Z1774,(R Z2906 u128 128),Z719⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1998 101),Z3318,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1225,Z2369,(R (R Z3918 u12 12) u76 76),Z1225⟩⟩,⟨⟨Z288,Z1548,Z2753,Z288⟩,⟨Z797,(R Z1814 u97 97),(R u121 Z2933 121),Z797⟩,⟨(R u85 Z1109 85),Z2043,Z3495,(R u85 Z1109 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z3959,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z441 65),Z1609,Z2795,(R u65 Z441 65)⟩,⟨(R Z906 u17 17),Z1869,(R u127 (R u121 Z3037 121) 127),(R Z906 u17 17)⟩,⟨(R u85 Z1159 85),(R u57 (R u42 Z2070 42) 57),Z3613,(R u85 Z1159 85)⟩,⟨(R (R (R Z1444 u76 76) u91 91) u124 124),(R Z2486 u128 128),Z4133,(R (R (R Z1444 u76 76) u91 91) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
