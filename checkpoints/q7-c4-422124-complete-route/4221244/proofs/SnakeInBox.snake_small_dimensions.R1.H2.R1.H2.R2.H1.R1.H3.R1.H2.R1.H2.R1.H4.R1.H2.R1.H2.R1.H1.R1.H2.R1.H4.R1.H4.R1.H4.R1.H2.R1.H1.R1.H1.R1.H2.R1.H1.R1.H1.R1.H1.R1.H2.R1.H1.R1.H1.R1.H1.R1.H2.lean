import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1969571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 303139) (lf 12953575599) (lf 55531981545509)) (node (node (lf 110511187435657) (lf 92369446043676) (lf 110511187435657) (lf 110511187435657)) (lf 8560118005452542083208) (lf 127007486189767) (lf 15906676909)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622097) (lf 14832738501) (lf 8255135803)) (node (node (lf 2213753419977885646860) (lf 123159664394326) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 8254873627) (lf 123159866687640) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 106115691421857) (lf 495453140528414790)) (node (node (lf 9961593105864873598982) (lf 92369580261406) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1925307) (lf 468418346611163204) (lf 16040714415)) (node (node (lf 5838725139) (lf 15301640246) (lf 5838725139) (lf 5838725139)) (lf 11879653521) (lf 16040730831) (lf 139105067180253)) (node (node (lf 6375858207) (lf 15772467302) (lf 6375858207) (lf 6375858207)) (lf 35738221977645) (lf 53332555817045) (lf 3309863))) (node (node (node (lf 73735) (lf 9664118800) (lf 73735) (lf 73735)) (lf 30239321546759) (lf 811075) (lf 57731273269289)) (node (node (lf 7674638256168252850316) (lf 12080021539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992677) (lf 8560262142083443769480) (lf 130857723101360)) (node (node (lf 119309428007049) (lf 13422362691) (lf 119309428007049) (lf 119309428007049)) (lf 32988906012692) (lf 123709085556937) (lf 1024065)) (node (lf 18143888220177) (lf 139100906021045) (lf 139103322218653) (lf 3309885))) (node (node (node (lf 40133852209157) (lf 98966247473176) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 112713432342661) (lf 1925227)) (node (node (lf 46732801122323) (lf 105564391079976) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 1794255) (lf 2056419)) (node (node (lf 120407060603027) (lf 16913031292) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703145) (lf 5704810516) (lf 3178765)) (node (lf 88521357598865) (lf 1564735) (lf 123709890961569) (lf 3162443)))) (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (lf 1351717) (lf 864796144299262110) (lf 486445941139456036)) (node (node (lf 7379454313395251101828) (lf 10469531676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 483373) (lf 127007083520135) (lf 139104127590605)) (node (node (lf 810733704834072708) (lf 125356405981236) (lf 810733704834072708) (lf 810733704834072708)) (lf 11215908654132681342992) (lf 14832738445) (lf 16980598971)) (node (node (lf 6936696433977169445004) (lf 15772336214) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325107) (lf 6376104027) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3244411) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 106115557171361) (lf 131407277777095)) (node (node (lf 96217938911367) (lf 10603749406) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 468418346611146760) (lf 16040960233)) (node (node (lf 5838921759) (lf 16912449590) (lf 5838921759) (lf 5838921759)) (lf 3691421747) (lf 1712209) (lf 1139548161054703804)) (node (lf 855771900802187406) (lf 33538661785629) (lf 68725987057749) (lf 3244331))) (node (node (node (lf 4765048839) (lf 109960827043856) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 1859779) (lf 7047028777)) (node (node (lf 3422724115) (lf 1597475) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 745549) (lf 1007667)) (node (node (lf 972878684850651272) (lf 14362001475) (lf 972878684850651272) (lf 972878684850651272)) (lf 101716973625493) (lf 14027432081) (lf 3187075)) (node (lf 53328528777233) (lf 139101174472885) (lf 53332690034775) (lf 3244351))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 468396903785332744) (lf 1026932878448541828) (lf 1007723)) (node (node (lf 46730922074117) (lf 11274977320) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (lf 105565532881064) (lf 6308945990) (lf 3244303)) (node (lf 123705863954577) (lf 35738356211743) (lf 1013430876934635680) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 4362592305) (lf 9003074085041039229124)) (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 483363) (lf 127008023044231) (lf 1957999)) (node (node (lf 5838675987) (lf 138550545711156) (lf 5838675987) (lf 5838675987)) (lf 12953460911) (lf 6376005711) (lf 8389615709)) (node (node (lf 8117414155484147122316) (lf 15033262176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845856923) (lf 8255135771) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3211649) (lf 11074084997) (lf 11074084997)) (lf 810742502202318980) (lf 869299194305118384) (lf 9076870068535266164902)) (node (node (lf 927837191354310790) (lf 117658348077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234853) (lf 119310502125705) (lf 16040927409)) (node (node (lf 1253401) (lf 12885590080) (lf 1253401) (lf 1253401)) (lf 92484965266054652776169490) (lf 44535388905489) (lf 1139544861982818492)) (node (lf 1318945) (lf 95507501207548606221221916) (lf 51132995575837) (lf 3211569))) (node (node (node (lf 11208351879) (lf 125353990062096) (lf 11208351879) (lf 11208351879)) (lf 96218610196615) (lf 55531042054213) (lf 15638257865)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (lf 3288719399) (lf 876623) (lf 2056437)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 9002857885867424759956) (lf 15101206673) (lf 3260675)) (node (lf 87045020344130017658339344) (lf 103915996946589) (lf 52232641437727) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 123155503644696) (lf 92919001325703) (lf 92919001325703)) (lf 101716168335525) (lf 56630687899719) (lf 2056427)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 7315529805) (lf 16980549813)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 1108004270019068102) (lf 3277077)) (node (lf 106113677893777) (lf 11732417495893935570990) (lf 1013430876934635680) (lf 3293521)))) (node (node (node (node (lf 1597587) (lf 3244399) (lf 1597587) (lf 1597587)) (lf 88253503491431971867082756) (lf 4362477601) (lf 9003074083391570215076)) (node (node (lf 918820095555379332) (lf 10469859356) (lf 918820095555379332) (lf 918820095555379332)) (lf 1532077) (lf 8486466157489704943750) (lf 16040911055)) (node (node (lf 3691192327) (lf 13422362678) (lf 3691192327) (lf 3691192327)) (lf 106114751766673) (lf 5302181903) (lf 8389501021)) (node (node (lf 2080595983) (lf 15301697636) (lf 2080595983) (lf 2080595983)) (lf 35738222026781) (lf 14698569883) (lf 3326245))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 869298094524989600) (lf 57731273498697)) (node (node (lf 2951623176328392572936) (lf 10604077086) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686309) (lf 8560262142083443769540) (lf 15906513073)) (node (node (lf 88520954912905) (lf 126456722931776) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 123709085573321) (lf 16779165886)) (node (lf 53328528793629) (lf 106115557187765) (lf 123709890977949) (lf 3277107))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 95668787273862) (lf 55531042021381) (lf 15638241449)) (node (node (lf 29138736029715) (lf 1925155) (lf 29138736029715) (lf 29138736029715)) (lf 4228243495) (lf 1679555) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 876611) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228309043) (lf 14698569875) (lf 3350935)) (node (lf 87046201075363972785569808) (lf 7084401006900703232156) (lf 53332690051105) (lf 3162439))) (node (node (node (lf 92919001325701) (lf 15771828248) (lf 92919001325701) (lf 92919001325701)) (lf 128105521160329) (lf 56630687883271) (lf 13429720636300764741676)) (node (node (lf 86321931657363) (lf 12080037940) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715618958) (lf 7315628109) (lf 16577781975)) (node (node (lf 51129505521685) (lf 15435874388) (lf 51129505521685) (lf 51129505521685)) (lf 4228341811) (lf 123709622509721) (lf 3277079)) (node (lf 123705863905425) (lf 11732412989545260630046) (lf 15504023779) (lf 3244381))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (lf 319523) (lf 12953575583) (lf 57731139018789)) (node (node (lf 110512261177481) (lf 98966515908636) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 113812943986823) (lf 16980484301)) (node (node (lf 702645114753925252) (lf 12080283700) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605737) (lf 15906480325) (lf 13946297033705294348346)) (node (node (lf 3394471143134332141580) (lf 125358687682646) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 4501284810151336230938) (lf 119311374549144) (lf 3326235))) (node (node (node (lf 1409392645) (lf 3162491) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 106115691389105) (lf 495453140528414758)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 128655344124076) (lf 360328107062231048) (lf 16040911055)) (node (node (lf 5838921747) (lf 15435874358) (lf 5838921747) (lf 5838921747)) (lf 12953460881) (lf 16040714439) (lf 139104664527069)) (node (node (lf 3468267126628559306766) (lf 138553901154406) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 35738221977629) (lf 68725718605909) (lf 3326247))) (node (node (node (lf 4764803079) (lf 105562780467216) (lf 4764803079) (lf 4764803079)) (lf 56628540153895) (lf 1614019) (lf 7047258185)) (node (node (lf 7674638256168252850312) (lf 442403) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11611185293) (lf 8560262142083443753096) (lf 130857454665904)) (node (node (lf 828750302635262088) (lf 13423370312) (lf 828750302635262088) (lf 828750302635262088)) (lf 29140413874196) (lf 14027432137) (lf 794689)) (node (lf 35736342732825) (lf 139100906021021) (lf 139103053652125) (lf 3326269))) (node (node (node (lf 40134925950981) (lf 10200989720) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 125907571875973) (lf 893035)) (node (node (lf 29139004497941) (lf 11274838056) (lf 29139004497941) (lf 29139004497941)) (lf 7449468943) (lf 1925327) (lf 2056403)) (node (node (lf 120409073885339) (lf 13422461000) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 50583239688212) (lf 3244301)) (node (lf 106113677910169) (lf 35738356244535) (lf 123709890896033) (lf 3195211)))) (node (node (node (node (lf 286727) (lf 3309923) (lf 286727) (lf 286727)) (lf 29140078370853) (lf 1581121) (lf 468429893160960036)) (node (node (lf 7379454317793297612932) (lf 13087506460) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 876589) (lf 127008023109831) (lf 139104127590573)) (node (node (lf 810733705035423876) (lf 126455917625396) (lf 810733705035423876) (lf 810733705035423876)) (lf 106114751783081) (lf 15906480269) (lf 2056411)) (node (node (lf 8117288054694580748428) (lf 138552827412566) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819325083) (lf 8255152219) (lf 3293473))) (node (node (node (lf 4630814725) (lf 3277179) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 106115557105825) (lf 9076870068535266394310)) (node (node (lf 783713206245908614) (lf 13087522846) (lf 783713206245908614) (lf 783713206245908614)) (lf 7315267629) (lf 114912455614661) (lf 16040960209)) (node (node (lf 5838921735) (lf 12885450816) (lf 5838921735) (lf 5838921735)) (lf 3959857203) (lf 53331750412361) (lf 1139548161054572732)) (node (lf 87971601793166) (lf 68723570810925) (lf 53332555767837) (lf 3309867))) (node (node (node (lf 9597689991) (lf 9664364560) (lf 9597689991) (lf 9597689991)) (lf 88859811084653856798556166) (lf 1613893) (lf 15638257893)) (node (node (lf 221203) (lf 13422362659) (lf 221203) (lf 221203)) (lf 15906218125) (lf 876621) (lf 811059)) (node (node (lf 972878685320454280) (lf 14362894422) (lf 972878685320454280) (lf 972878685320454280)) (lf 103915996881045) (lf 15101206729) (lf 3195139)) (node (lf 35736342700049) (lf 106115557073053) (lf 53332690001999) (lf 3326271))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 468400752277372936) (lf 1630279) (lf 1941739)) (node (node (lf 46732801155093) (lf 117659019165736) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 1679437) (lf 1728691)) (node (node (lf 981871590655615122) (lf 126457259802696) (lf 981871590655615122) (lf 981871590655615122)) (lf 105565532881048) (lf 1108004270019068102) (lf 3326223)) (node (lf 123708011454623) (lf 35738356146207) (lf 123709823844512) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 35738221944865) (lf 9003074085041039229092)) (node (node (lf 9887797121271134789636) (lf 123155772080156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 876603) (lf 7896134315035445444742) (lf 1648378493627318350)) (node (node (lf 2080579591) (lf 12885426230) (lf 2080579591) (lf 2080579591)) (lf 11879702673) (lf 7449747535) (lf 8389615677)) (node (node (lf 8117414157133615890572) (lf 15772418144) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9224227824150620029082) (lf 549490837760466970) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3342721) (lf 13221568645) (lf 13221568645)) (lf 1026919682631073957) (lf 869299194305118368) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 123155906297886) (lf 1187857) (lf 1187857)) (lf 4094009357) (lf 119311039013061) (lf 16040730801)) (node (node (lf 2214797333) (lf 117660629778496) (lf 2214797333) (lf 2214797333)) (lf 12550840499) (lf 53331750363153) (lf 16779231470)) (node (lf 18144022470681) (lf 95509714830349899919622172) (lf 68725718556701) (lf 3244337))) (node (node (node (lf 13355835527) (lf 126453501706256) (lf 13355835527) (lf 13355835527)) (lf 127005338443943) (lf 46734143692805) (lf 15638257833)) (node (node (lf 14161240211) (lf 15301640227) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 876635) (lf 2007267)) (node (node (lf 50029859676187) (lf 15302418532) (lf 50029859676187) (lf 50029859676187)) (lf 9002839869819446395028) (lf 8265082710607389065360) (lf 3293443)) (node (lf 87046201075363972919820312) (lf 139100905971885) (lf 12913153249393756454942) (lf 3260741))) (node (node (node (lf 110511187370119) (lf 125354526933016) (lf 110511187370119) (lf 110511187370119)) (lf 101716168335497) (lf 47833655336967) (lf 1941613)) (node (node (lf 46732801122309) (lf 11275165736) (lf 46732801122309) (lf 46732801122309)) (lf 12819226767) (lf 6241755205) (lf 16443547829)) (node (node (lf 33537051025429) (lf 14362001492) (lf 33537051025429) (lf 33537051025429)) (lf 4228358203) (lf 135254427492550) (lf 3293461)) (node (lf 123705863938193) (lf 11732417495893935570974) (lf 1859683) (lf 3342673)))) (node (node (node (node (lf 106662426886276) (lf 3285391) (lf 106662426886276) (lf 106662426886276)) (lf 88255274378863047984037892) (lf 292768064666468384) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 15771861020) (lf 918828891648401540) (lf 918828891648401540)) (lf 1925293) (lf 1646665) (lf 16040911023)) (node (node (lf 5838675975) (lf 688182) (lf 5838675975) (lf 5838675975)) (lf 12953460909) (lf 7449862223) (lf 8389369917)) (node (node (lf 4228112411) (lf 15772450916) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 16846119067) (lf 3162407))) (node (node (node (lf 13221666949) (lf 9663963152) (lf 13221666949) (lf 13221666949)) (lf 30239724216359) (lf 1597507) (lf 57731273498665)) (node (node (lf 2951695233922430500872) (lf 15771877406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12685025453) (lf 7969930299079227113608) (lf 130857723298000)) (node (node (lf 101715631349909) (lf 12885778496) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 14027448521) (lf 16510730430)) (node (lf 18144022437905) (lf 106115557187741) (lf 139103053766813) (lf 3309875))) (node (node (node (lf 40134925950983) (lf 86871619387416) (lf 40134925950983) (lf 40134925950983)) (lf 126455515512999) (lf 97926090784102505085681668) (lf 128108474212521)) (node (node (lf 46730922074131) (lf 16912449571) (lf 46730922074131) (lf 46730922074131)) (lf 3154436111) (lf 1794253) (lf 2023651)) (node (node (lf 87421711769747) (lf 1925187) (lf 87421711769747) (lf 87421711769747)) (lf 3691405351) (lf 51132995510293) (lf 3178761)) (node (lf 88521357631641) (lf 9298023808194401697964) (lf 6510321697) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 138548666662936) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 98530627489893313900199942) (lf 13429788191944845393964)) (node (node (lf 99516071190675) (lf 105565196386356) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 14027432133) (lf 2056315)) (node (node (lf 33537050976269) (lf 876628) (lf 33537050976269) (lf 33537050976269)) (lf 4228341787) (lf 119311441666201) (lf 3293463)) (node (lf 123708011454617) (lf 106115691405471) (lf 1053968771944571074) (lf 3277149))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 417827) (lf 12819325087) (lf 59930162274341)) (node (node (lf 110512261243017) (lf 10469425180) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 127008023060679) (lf 16980484269)) (node (node (lf 810733705035423890) (lf 117659824472116) (lf 810733705035423890) (lf 810733705035423890)) (lf 26941055115281) (lf 13758931085) (lf 2072827)) (node (node (lf 88521223397525) (lf 126458199326806) (lf 88521223397525) (lf 88521223397525)) (lf 12819341499) (lf 123159866572952) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 99517145063557) (lf 106115691389089) (lf 468430992672604198)) (node (node (lf 96217938927759) (lf 10603642910) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 468414498119122952) (lf 16040911023)) (node (node (lf 3691241479) (lf 876598) (lf 3691241479) (lf 3691241479)) (lf 7084346957107568115856) (lf 16040714383) (lf 139104127525053)) (node (node (lf 88521357615247) (lf 16912449643) (lf 88521357615247) (lf 88521357615247)) (lf 68723839311925) (lf 51133398294557) (lf 3162411))) (node (node (node (lf 319495) (lf 9664225296) (lf 319495) (lf 319495)) (lf 56627600613383) (lf 1630403) (lf 7047258153)) (node (node (lf 7674638256168252833928) (lf 12885426211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218149) (lf 647245) (lf 129757943038128)) (node (node (lf 972865490711117960) (lf 688195) (lf 972865490711117960) (lf 972865490711117960)) (lf 32988905898004) (lf 15101206733) (lf 211114554818624)) (node (lf 53328528777241) (lf 106115557138605) (lf 1008927827197264028) (lf 3162431))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 26940786647049) (lf 125907840311429) (lf 909419)) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (lf 4058562945784431820814) (lf 1794243) (lf 2056371)) (node (node (lf 120407194820755) (lf 117661166649416) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 1761367) (lf 3260685)) (node (lf 123705863954585) (lf 35738356244511) (lf 123709622460577) (lf 3244363)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 35738356260897) (lf 486444291670442020)) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (lf 385059) (lf 118211393151111) (lf 139104127393965)) (node (node (lf 2080579603) (lf 12080472116) (lf 2080579603) (lf 2080579603)) (lf 11879702697) (lf 1695823) (lf 2056379)) (node (node (lf 8117414157133615939732) (lf 125359358771296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16845889723) (lf 6241869851) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3309947) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 106115288670369) (lf 9076870068535266394278)) (node (node (lf 927837190414786694) (lf 109961766567966) (lf 927837190414786694) (lf 927837190414786694)) (lf 4094009381) (lf 119311039013063) (lf 16040960177)) (node (node (lf 10256632915856673882118) (lf 13087801408) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 3557187603) (lf 44535523123217) (lf 1139548160517701820)) (node (lf 104464343359642) (lf 68723570810909) (lf 68725987057693) (lf 3326251))) (node (node (node (lf 11208302727) (lf 117657408552976) (lf 11208302727) (lf 11208302727)) (lf 88859811120682653817520134) (lf 46734412161093) (lf 128108608659657)) (node (node (lf 417811) (lf 688163) (lf 417811) (lf 417811)) (lf 8707709976289488437388) (lf 647235) (lf 8188084274)) (node (node (lf 7969822190145161560200) (lf 15033172035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 6936804533563976614036) (lf 123709085524113) (lf 3227907)) (node (lf 53328528744465) (lf 139101174472877) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 10201235480) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468400752277356552) (lf 47834058006599) (lf 1958123)) (node (node (lf 29139004465157) (lf 123156577386536) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 5436448837) (lf 9224480056518695862450)) (node (node (lf 981886983952629915) (lf 13422649416) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716906541208) (lf 118761685926086) (lf 3178773)) (node (lf 106113677893785) (lf 34638576148511) (lf 123709823778976) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 4362575921) (lf 8707908163813707907236)) (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380318609442) (lf 8486430125394151096454) (lf 1648378493627121710)) (node (node (lf 3691241497) (lf 548918) (lf 3691241497) (lf 3691241497)) (lf 106114751766697) (lf 6375989319) (lf 68727732019293)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 14832853203) (lf 3260709))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 869299194305052832) (lf 1908841)) (node (node (lf 44531361898505) (lf 125354929586206) (lf 44531361898505) (lf 44531361898505)) (lf 7315365933) (lf 114912455598217) (lf 15906709713)) (node (node (lf 1677893641) (lf 123158187999296) (lf 1677893641) (lf 1677893641)) (lf 12148170899) (lf 12396576851988690042896) (lf 137455464202430)) (node (lf 18144022470673) (lf 95509714816837451367415836) (lf 105181121531399715726917660) (lf 3260721))) (node (node (node (lf 13356032135) (lf 15771762704) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 55530236715013) (lf 128108608430249)) (node (node (lf 945853788618653843) (lf 15435874339) (lf 945853788618653843) (lf 945853788618653843)) (lf 3288719375) (lf 12175328519692063703106) (lf 2007251)) (node (node (lf 10404368998033204142098) (lf 15435874371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002857884217955877012) (lf 14698602707) (lf 3318163)) (node (lf 87046201075363972919820304) (lf 139100905971869) (lf 1843297) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 126454038577176) (lf 110512261111943) (lf 110512261111943)) (lf 101716168319113) (lf 56629748359175) (lf 68726792429645)) (node (node (lf 83417800140907063963435012) (lf 15771959336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 7315497029) (lf 2023655)) (node (node (lf 51129237069845) (lf 15033172052) (lf 51129237069845) (lf 51129237069845)) (lf 4094124083) (lf 135254360342726) (lf 3211543)) (node (lf 123708011454621) (lf 11732417495893935505438) (lf 6913040483) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 106115691421881) (lf 1892455)) (node (node (lf 25840603766799) (lf 138548935098396) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 44535120453701) (lf 1958095)) (node (node (lf 5838921753) (lf 14362001462) (lf 5838921753) (lf 5838921753)) (lf 11879686289) (lf 6375989263) (lf 68726792364093)) (node (node (lf 4228112399) (lf 138553766936676) (lf 4228112399) (lf 4228112399)) (lf 68723570860085) (lf 1126020867820241050) (lf 3211559))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (lf 25841275035655) (lf 565315) (lf 7047274569)) (node (node (lf 2951695242168969052172) (lf 138549069316126) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879686285) (lf 8560226109437932765320) (lf 130857723297968)) (node (node (lf 119307817394325) (lf 15772155968) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 15101206735) (lf 137455464202430)) (node (lf 35736342749201) (lf 139101174472891) (lf 139103322218701) (lf 3178813))) (node (node (node (lf 40133315338245) (lf 10200834072) (lf 40133315338245) (lf 40133315338245)) (lf 126455515504774) (lf 97926681079912863791333380) (lf 15638012073)) (node (node (lf 29139004465171) (lf 98967321215016) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 1925325) (lf 2023635)) (node (node (lf 102815008792731) (lf 1925315) (lf 102815008792731) (lf 102815008792731)) (lf 4228309031) (lf 6174711876) (lf 3211529)) (node (lf 106113677910173) (lf 9298023808194401632412) (lf 436900847076114464) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 86871887822876) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 98531217785703672605851654) (lf 16980484325)) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622121) (lf 14832771277) (lf 8389615707)) (node (node (lf 51129237020685) (lf 1925204) (lf 51129237020685) (lf 51129237020685)) (lf 8254906427) (lf 123709622395033) (lf 3162395)) (node (lf 123708011454609) (lf 12953575611) (lf 1876069) (lf 3293533))))) (node (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (lf 811043) (lf 12819226783) (lf 486445941139456068)) (node (node (lf 7379382255801213173892) (lf 105563585773596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 385069) (lf 118210990497927) (lf 15906480301)) (node (node (lf 810731505810817156) (lf 123157382692916) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737416572945) (lf 15906611405) (lf 16980599003)) (node (node (lf 103914654638235) (lf 14362173526) (lf 103914654638235) (lf 103914654638235)) (lf 12685107355) (lf 1794139) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 106115691323553) (lf 495453140528185382)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 3288703013) (lf 468418346611163144) (lf 16040714415)) (node (node (lf 5838725127) (lf 1925174) (lf 5838725127) (lf 5838725127)) (lf 1466419) (lf 1071971074416623758) (lf 1139548161054703836)) (node (node (lf 105014166282395) (lf 16913358972) (lf 105014166282395) (lf 105014166282395)) (lf 35738221912093) (lf 53332555767885) (lf 3195179))) (node (node (node (lf 581639) (lf 13087408144) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 1728707) (lf 57731139051561)) (node (node (lf 172051) (lf 548899) (lf 172051) (lf 172051)) (lf 12684992653) (lf 630851) (lf 1007715)) (node (node (lf 972878685320454292) (lf 1597524) (lf 972878685320454292) (lf 972878685320454292)) (lf 103916265447589) (lf 123709085556881) (lf 3162371)) (node (lf 35736342732817) (lf 106115557138589) (lf 1135028616763637916) (lf 3211583))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 468400752277372964) (lf 918844288368394372) (lf 876643)) (node (node (lf 29138736029701) (lf 109962437656616) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 1925339) (lf 1859795)) (node (node (lf 120409073901723) (lf 123158724870216) (lf 120409073901723) (lf 120409073901723)) (lf 106115288604825) (lf 6376054855) (lf 3211535)) (node (lf 106113677910161) (lf 35738356211759) (lf 123709823844560) (lf 3260747)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 4362592317) (lf 486445941139210276)) (node (node (lf 24740957921293) (lf 10469670940) (lf 24740957921293) (lf 24740957921293)) (lf 483375) (lf 127007486173319) (lf 9298226494919463764140)) (node (node (lf 3691192339) (lf 15772057652) (lf 3691192339) (lf 3691192339)) (lf 106114751783057) (lf 5436465223) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12550824091) (lf 8255168603) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3342715) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 7121298999747529801888) (lf 9076843046387410583718)) (node (node (lf 927837191354318991) (lf 10603888670) (lf 927837191354318991) (lf 927837191354318991)) (lf 3020201997) (lf 114912455614601) (lf 16040927441)) (node (node (lf 10256777031044749737990) (lf 109964048269376) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 3959873587) (lf 53331750395977) (lf 9335178535360133824700)) (node (lf 104464343359630) (lf 68723570745373) (lf 68725718556749) (lf 3178801))) (node (node (node (lf 13355786375) (lf 123154966773776) (lf 13355786375) (lf 13355786375)) (lf 88859811120685952352403462) (lf 55530505183301) (lf 128108608659625)) (node (node (lf 10403094675) (lf 14362001443) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 745551) (lf 2023669)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 9002857885867424759972) (lf 14027399313) (lf 3252619)) (node (lf 53330676293657) (lf 139101174472861) (lf 52232909938719) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 117657945423896) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824421) (lf 56630151028807) (lf 1925347)) (node (node (lf 46731190509573) (lf 125355600674856) (lf 46731190509573) (lf 46731190509573)) (lf 11745419407) (lf 6241787981) (lf 16980549861)) (node (node (lf 981886983818403986) (lf 15772221512) (lf 981886983818403986) (lf 981886983818403986)) (lf 105565532782744) (lf 135254427492562) (lf 3227925)) (node (lf 123705863938201) (lf 34638307647519) (lf 123709555343520) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 4362575905) (lf 9003056068993060733092)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 1433773) (lf 8486466154191170060422) (lf 1958119)) (node (node (lf 5838725145) (lf 1597494) (lf 5838725145) (lf 5838725145)) (lf 11879686313) (lf 7449731143) (lf 68727731888189)) (node (node (lf 6375612447) (lf 126459138850916) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 14832853147) (lf 3309861))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 1026919682362613892) (lf 869299194036617376) (lf 7047274597)) (node (node (lf 26940249612297) (lf 126454441230366) (lf 26940249612297) (lf 26940249612297)) (lf 3984766962290204639244) (lf 128106595131529) (lf 15906709681)) (node (node (lf 17593863929864) (lf 125357211287616) (lf 17593863929864) (lf 17593863929864)) (lf 1482805) (lf 12396644407632502292496) (lf 16779231422)) (node (lf 35736342749213) (lf 95509714830349899516968988) (lf 139103322218715) (lf 3162419))) (node (node (node (lf 891803995215036551) (lf 138548129792016) (lf 891803995215036551) (lf 891803995215036551)) (lf 127005338427527) (lf 55531042086981) (lf 15638241481)) (node (node (lf 1220629) (lf 876579) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 1695949) (lf 2007219)) (node (node (lf 10404369013426366930962) (lf 15436636262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9002857885867424645268) (lf 14430134419) (lf 3326211)) (node (lf 87046201075363972919787536) (lf 139100905906333) (lf 6510338141) (lf 3342661))) (node (node (node (lf 84122371432581) (lf 10201423896) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222793) (lf 56630687948871) (lf 68726792429613)) (node (node (lf 83418980732527781374738436) (lf 138549740404776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452239) (lf 5167947789) (lf 2023639)) (node (node (lf 33537319477269) (lf 15301640276) (lf 33537319477269) (lf 33537319477269)) (lf 8254890043) (lf 123709622509769) (lf 3227927)) (node (lf 106113677861009) (lf 11732417495893667069982) (lf 106993846205060452603936802) (lf 3195229)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 106115691421873) (lf 56631493189671)) (node (node (lf 9961593105863934074886) (lf 10603487262) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1925295) (lf 40136939708425) (lf 1958063)) (node (node (lf 3691241491) (lf 15033172022) (lf 3691241491) (lf 3691241491)) (lf 12953460905) (lf 14027448519) (lf 563017030879117372)) (node (node (lf 6375596047) (lf 15435915366) (lf 6375596047) (lf 6375596047)) (lf 68723570860061) (lf 1810525) (lf 3227943))) (node (node (node (lf 1105927) (lf 98965710602256) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 581699) (lf 7047274537)) (node (node (lf 2951695242168969035784) (lf 11274616867) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 15906250925) (lf 8560262138234951729288) (lf 1071986469257216176)) (node (node (lf 119307817394313) (lf 138551351017536) (lf 119307817394313) (lf 119307817394313)) (lf 32988906012708) (lf 123709085573265) (lf 1024097)) (node (lf 53328528793617) (lf 103916399665309) (lf 123709890863261) (lf 3244349))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 125907840344261) (lf 1049465172316979368)) (node (node (lf 46731190509587) (lf 11274731560) (lf 46731190509587) (lf 46731190509587)) (lf 4228243471) (lf 1695939) (lf 2023603)) (node (node (lf 120407194837147) (lf 16912449603) (lf 120407194837147) (lf 120407194837147)) (lf 34088551858214) (lf 6174711828) (lf 3326217)) (node (lf 123705863954589) (lf 9298010295745849426076) (lf 123709890961617) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 118211393167559) (lf 15906676941)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (lf 26941189333009) (lf 15906513101) (lf 8389615675)) (node (node (lf 51131384569877) (lf 16912449620) (lf 51131384569877) (lf 51131384569877)) (lf 3959840795) (lf 123159866687688) (lf 3244315)) (node (lf 7084274890716363292816) (lf 106115691307167) (lf 59930162520133) (lf 3342685))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2381c6690e05 0x172c2b449a988e2 0x1b5c1ab49ab88ee 0x1004151434d869a) (w 0x1b4439649ad87fa 0x3ac1a0472d8e62 0xd424d7c3290e63 0x15aa4d8c3c706c6)) (q (w 0x1b4c30d49b38dee 0xbdc05646158c2a 0x26d620487388c37 0x26de36e86e30e65) (w 0x6160c280cf02d1 0x15ba4dcc7050e4d 0x9d41a849bb8dee 0x1b742b949bd86aa))) (q (q (w 0x15ce23f856d8ada 0x24224dfc0e30681 0x25da4e0c9110cfa 0x1c9a4e1c97f0cfa) (w 0x7ac45e49c58db2 0x52a4e3c995127e 0xd8c47049c983ca 0xffc15149cb86ca)) (q (w 0x17d431043ff87f6 0x273e382872a939b 0x22ca4e8c8270fc5 0x179a4e9c1fb03c6) (w 0xf244e749d58a96 0x276637889ce93af 0xf4c39549db8792 0x101c15149dd8e0a)))) (q (q (q (w 0x25d42be896293bf 0x259c2bd898093c3 0x15e42be896493c7 0x121c02b49e393c6) (w 0x279e201873693cb 0x2384497865b126d 0x244c1b388de93d3 0x5624f6c86313d7)) (q (w 0x5622c8c5910702 0x12142b849ef851e 0x217c1b0886493e3 0x15f449a49f39396) (w 0x1c1439449f5925e 0x89c4cd82a293ef 0x121c2b649f9843e 0x27f631b898c93f7))) (q (q (w 0x4b24ffc1ed10f9 0x76c0d447758eea 0x280e36f83509403 0x2202502c3150545) (w 0x26b2503c88706ce 0xb6c1af4a0992fa 0xc7c21c42df85be 0x28360ed81aa9417)) (q (w 0x224a507c54b0be1 0xd0a508c88d0afa 0x19f43964a138652 0x1d563aa877a942b) (w 0x1b5e36b86e50e51 0x272c47d836711b9 0x285e37889028ef7 0x13543d588030fd1))))) (q (q (q (q (w 0x1a7c1514a19852a 0x287618f84309437 0x1af250fc4870035 0x288e33e8a218d3e) (w 0x1bc4512c3c90e55 0x78c2018436944f 0xa543ac87ac9453 0x28ae20181ae8f5b)) (q (w 0xf2410f89ad0861 0x28be365860a945b 0x28c61ea86f10e55 0x28ce47583651209) (w 0x1dda51ac1291141 0xd9446f47779042 0x13ec2604a3791f2 0xae415144fb897e))) (q (q (w 0x15c436a872a9473 0x170c341872c9477 0x28fe3828a30947b 0x290648381fb11f5) (w 0x24ca50fc445143d 0xa12521c98103f6 0x291e1138a45863e 0x29260f781ed1269)) (q (w 0x292e0f781db1165 0x1672526c6730e59 0x33c0d44a4f8e0e 0x6a60f18142819f) (w 0xa52528c5bd0bcd 0x7942f747ab8f56 0x29562cb85ea94a7 0x295e32a82550505)))) (q (q (q (w 0x1aea52cc5c11461 0x5842ce4a5b8a06 0x87c14241618ab2 0xc5c3624559862a) (w 0x7ac5154a5d8d0a 0x22ae455801a9457 0x297e32e831f0505 0x29860f683cf0871)) (q (w 0x205a531c0810289 0x1cca4e8c4d513a2 0x1a441a4a658e0a 0x29a6410874c94cf) (w 0xa8a535c00d0f52 0x1f92536c3c107a6 0x29a626a800d14d2 0x1f92537c329067d))) (q (q (w 0x16ec2ce4a719042 0xe541a84a7382be 0x29de194835e94eb 0xf5e1e183d70545) (w 0x1d5a53cc2270c25 0xb0415147578eb2 0x157422586108eb3 0x29f6108826694f7)) (q (w 0x157a53fc7070dd9 0x2a0e2d58a8181e2 0x2a1610886470c15 0x2a1e49b8451125d) (w 0x1af428f868709d1 0x1aea544c4450d86 0x1a3c545c6c3057e 0x1c341514a8d8d76)))))) (q (q (q (q (q (w 0x10dc1e583fe951f 0x1572548c1dd0872 0x3944414a9388a2 0x2a5e0ee8432952b) (w 0x1d363a7874d0019 0x1d3e17682e70861 0x2a6644a84511119 0x2a6e17682e70869)) (q (w 0x1af436184ff0d1d 0x2a7632384a48d1f 0x2a7254fc15d0359 0x11444844a9d80d6) (w 0x114448c4aa19202 0x35c2b14aa39242 0x2a9e12982a2954b 0xa52554c0eb1425))) (q (q (w 0x1ea414a4a6b94d6 0x2aae365835e8f53 0x1352556c3e10e79 0xee415147e58fca) (w 0xf441df82a2955f 0xf4649e8887077f 0x2ac6385815f0b39 0xd42559c0e51119)) (q (w 0x3ac1a14ab58582 0x2a560758a94956f 0x20f255cc32706a9 0x184a41ec06b00ce) (w 0x1d1c0064abb8d16 0x16ac2af47478e92 0x2a3a55ec89d0e93 0x81455b4a8f8ce2)))) (q (q (q (w 0x112c2ae4abf8402 0x2b0e38287349583 0x4da562c1171149 0x20943be4ac781ce) (w 0x2b26202873c8efb 0xeb4565c0f10681 0x2b3e06b855e959b 0x1bb2568ca870ab9)) (q (w 0x50a1c7c391071e 0x1c345644ad380b2 0x2b5e042814c95ab 0x2aba56cc3ad110d) (w 0x1b2c3044aaf878a 0x13fc35e4adb8686 0xc3c5574add8d86 0x221256fc4370866))) (q (q (w 0x1a2c4d64ae181ca 0x1c141e487290866 0x1b9415c834e95c7 0x157a15fc2bf0e52) (w 0x54c50c4ae58b66 0x1a941514ae782a2 0x2bae2aa856a95d3 0xd32576c4510ac1)) (q (w 0x2122577c4390572 0x2aba578c06b00ca 0xa8a579c3c9134e 0xd3a1ddc3bb0796) (w 0x2bd614c8333046a 0x10da57bc1f50871 0x15042f84af98622 0x19cc3944afb8b7a))))) (q (q (q (q (w 0x2bfe29e85ee95fb 0x2c060a5802f028d 0x2abc1ff82e7086d 0xc641ff4b03878a) (w 0xbe2582c4330872 0x2c0c1ff830f014a 0x2c0e58283c5155e 0x1cac583c6e506a1)) (q (w 0x15742b0859f01ae 0xbc018834c9613 0x192431f896a9617 0x2c3e33e8728961b) (w 0x28e2588c729134d 0xd5c1998a3985d2 0x129a1abc43906a2 0xf144d64b1388d6))) (q (q (w 0x2c5e0198616962b 0x18cc58cc6e10e69 0x1ba41a74b1b8dea 0x1ba41a94b1d8da6) (w 0xbac39a4b1f8da6 0x2c8e27f85f09643 0x2c9632b854b0d85 0x12a23abc7570019)) (q (w 0x2940d74b2780d2 0x1bcc11783529653 0x2cb62fa86229657 0x24e255acab506a5) (w 0x17d43124b2f88e2 0x1b02599c4711663 0x1cd259ac7270bbe 0x19442604b37951e)))) (q (q (q (w 0xffc21b4b398a96 0x40a59ec1eb1677 0x2a3a59fc015001e 0xef41514b4185d6) (w 0x3c45724b43879a 0xa5c14e83de968b 0x2d262fc862a968f 0x2a3a5a5c4891671)) (q (w 0x2d3639d87370d3e 0x1c2c319895709d1 0x2d3e39986710dc2 0x117426a8a710fa1) (w 0x2b544ef8b4c94e3 0x24a24efc6f50d2e 0x10e256ac8bd0252 0x18625a8c3c50636))) (q (q (w 0x2d563938b538dc2 0x2a3c15184050e6d 0x1b94335872896af 0xf24219835106ae) (w 0x1ce436c873a86af 0x22dc09489228e73 0x25c4228899c8e77 0xd4161823496b3)) (q (w 0xb0e292861a806b 0x125224cc4450931 0x11242fd4495888a 0x124e22284928bf7) (w 0x119a234c44308d1 0x15dc2b944678886 0x125e22284968ae7 0x19ea30dc0ff1361))))))) (q (q (q (q (q (q (w 0x198c33c467b8cc6 0x936101824c8cf3 0x92a127c203049d 0x814198424b8406) (w 0x117621e845c8663 0x11f223dc43f08f5 0x80410c447d887e 0x1a5633286948433)) (q (w 0x1a4a22dc43d08b5 0x199c2fb46938cca 0x86e100821a8bef 0x277210ec2010439) (w 0x1d452b49b18de2 0x15661b0855893bb 0x2cca52bc6ef1575 0x1bbc5aa4abb8c72))) (q (q (w 0xafe1e982be9667 0x244a544c29b1511 0x79c5824b55823a 0x2c0e0f38b02960b) (w 0x2c22571c6ef15c5 0x1d4c0064b098de2 0x1d2e3a5800c8ea7 0xa52006c7510019)) (q (w 0x1e9c14a47518f4a 0x1e963dc8330852b 0xcc23d3c7bb0661 0x1f8426a43318f6e) (w 0x1ee63f184d48f6f 0x13523ddc7e709a9 0x1fac26a47e18fd2 0x1f8e40485f689ab)))) (q (q (q (w 0x17da3f3c80d0bed 0x201c2fb47e99016 0x1fae41587028bef 0x1c0a403c82f0e05) (w 0x20a43814809905a 0x1c0e41187029017 0x1e6a3e2c8250f89 0x20943ec479b904a)) (q (w 0x1d4641287508fb3 0x1eda198c8250661 0x20942fb47b7904a 0x1c0e41287028bef) (w 0x1fda3c8c8270f21 0x209c3a547f7904e 0xa5641382948e97 0x1dba3dcc8270f71))) (q (q (w 0x20843c9476f9042 0x1e7e410879e8f27 0x1f723e8c8210fa1 0x20843f147dd9042) (w 0x1e5640d87948fc7 0x1d923e9c81b0fa5 0x206c3da47659036 0x3640d800c8f6b)) (q (w 0x1dca3ddc81b0f75 0x200c3c547739006 0x1f5640187d48f17 0x1ff23f8c8030fe1) (w 0x200c3a947fd9006 0x1f8640187e08ea7 0x1daa3e5c7cd0f95 0x1f343cc476b8f9a))))) (q (q (q (q (w 0x1e0e3e687828f33 0x1d7a3d1c7cd0f45 0x1f343e1475f8f9a 0x1e363e6878c8f87) (w 0x6a3e6c95d0035 0x111c00d44df89be 0x110e221801a888f 0x6a401c8c90035)) (q (w 0x111400d443b8876 0x1126224801a888b 0x6a26cc4d90035 0x239400d44e589ca) (w 0x206e4a9801a901b 0x6a410c9430035 0x24b400d4823928e 0x209e4b0801a904b))) (q (q (w 0x6a414c94b0035 0x255c00d482b922e 0x20be434801a905b 0x6a434c94f0035) (w 0x211c00d48c991fe 0x6e445801a908f 0x13a200cc01909d1 0x5c27440138026)) (q (w 0x13a610387e6802f 0x17da3f3c2070fd1 0x81c3f145f7840e 0xafe37882be8fc7) (w 0x2b6a3f4c3611459 0x844307488b8422 0x844517833e91cb 0x245e0398b4a91ff)))) (q (q (q (w 0x24b61d183a51139 0x250e324864512d1 0x251e196832b14d5 0xd4c55a80310469) (w 0x152c23184c29297 0xc5c1ec494f8cae 0x1cb439386c50e12 0x254e32c86ef0cfa)) (q (w 0x184c199868107b9 0x1bcc58f834d06a6 0x1aea4abc659044e 0xd024aec67f0a8a) (w 0xcd41a949618652 0x3c42b04a2d844e 0x152c32e84c0945f 0x2404238890a95b7))) (q (q (w 0x2d6e34b86bc9697 0xbd42044b5d8ca6 0x2d7e3828a650e6e 0x2d864bb864312c5) (w 0x24225b1c53d0bcd 0x25c25b2c9010c86 0x2a3a5b3c99d0c86 0x1cd4316868104a6)) (q (w 0x17e437a869716ba 0x1941364b698cb2 0x1ce415d8b4096d7 0x100c21b84330e6e) (w 0x84419f4b418dee 0x2dbe200843696db 0xccc5b8c039069d 0xba41518af595ea)))))) (q (q (q (q (q (w 0xd5c21c8433057e 0xd3401a819296e7 0x2dde072813696eb 0x2de611f824514d5) (w 0x2dca5bdc7050e6d 0x8d25b9c3c90de2 0xd3c1a88039058a 0xe6396872b0dca)) (q (w 0x2bd61998af506a1 0xc3e18c830f0545 0x55218cc10f0e99 0x90c59640cb8196) (w 0x2df6280846882ab 0x2dfe101820104cd 0x29ce383855514e5 0x2e0619a855701a9))) (q (q (w 0xc3a5c1c5a109a9 0x157a5c2c841124e 0x79c4284b8781ca 0x7c44424b89916a) (w 0x12143194b8b9082 0x2e3e06b8560971b 0x99a5c8c5a10ab9 0x1bdc5bd4b93849e)) (q (w 0x29362cf8a4c972b 0xfce1f9828f07ed 0x1b321fbc4031149 0x167c5674b978bfe) (w 0x2e6e384872a9733 0x18925cec4031729 0x644124b9f8486 0x12a25d0c013002e)))) (q (q (q (w 0x2e960358ba388a2 0x10d25d3c59f0abd 0x18244694ba98806 0xc625d5c201040e) (w 0x77441c43198232 0x1ef41d841f183e2 0x2eb619786cc8763 0x2e525d7c43d0ab9)) (q (w 0x2ec64fb8685135a 0x26b25d9c36f0699 0x7745d44bb58d0a 0x2ee65ce88ac976f) (w 0x2eee3db880f0cf5 0x13c633182ab09e2 0x1eba5ddc6631775 0x183a3d7c3090ea2))) (q (q (w 0x1edc3f64bbd8052 0x2efe155867a8fdb 0xa422d87570fad 0x1a5c532445b887a) (w 0x249c5d84bc18df2 0x10fc21e8a9c9787 0x1b341048ab8953b 0x2f1633386089573)) (q (w 0x2f1e33682f114d9 0x1a4434b81551271 0x18925e4c6f714ca 0x2ea44524bcb8d96) (w 0xd7a5e7c3c7179b 0x8041344bd185a6 0x115c2ae4bd38406 0x2f5e0f38ba897ab))))) (q (q (q (q (w 0x18925ecc6970d81 0xb445964bdb808e 0x1a5c4d14bdd85ae 0xf241aa4bdf8e72) (w 0x24fa5f1c6f117c3 0x3a409b4bc99792 0x17d43044be580be 0x2fa65ea84d497cf)) (q (w 0x2ec25f5caf30699 0x18825d8c6f10792 0xf1c44e4bed8a36 0x1145ed4bef8792) (w 0x2fc637b873697b7 0xd7a5f9c73f12fd 0x19ac5da4bf587c2 0x2e545fbc9f7176b))) (q (q (w 0x1a5c3614bf98de2 0x2ff62fa860697f7 0x9a25fcc3c917f1 0x84c5de4bff80d6) (w 0x1bc45368354977b 0x1bc41e489f69803 0x1bc41e48bc29807 0x183a5e1c9291226)) (q (w 0x1caa602c4f309f2 0x2052603c3550dca 0x30263318bbf0f5a 0x302e4d289db1275) (w 0x181a606c55b08b5 0x1bc46034c0f89f2 0x304634b8738980f 0x2f7c39c869102a9)))) (q (q (q (w 0x18aa5efc8bd0806 0x304e34b8651090a 0x129a60ac5f517b5 0x198c5e24c1780d6) (w 0x306601e8442978b 0x4da60dc71d0c1d 0x14cc2544c1d80d6 0x30863428234983f)) (q (w 0x9a2611c3d5139d 0x5c40d4c25804e 0x2672613c0130032 0x2ec64cd873f1762) (w 0x30a64438a3f127d 0x24c2615c1151179 0x2440c14c2d8e86 0x2e8649e8ba0985f))) (q (q (w 0x24fa618c4ed0ab9 0x22f2619c7430e7e 0xc8c4204c3593ce 0x198c3338606986f) (w 0x30ee34e8a649873 0x27da5e4cbc91225 0x1bc41e98c3d8d0a 0x30fe28389f687a7)) (q (w 0x2f263a1873f1791 0x2f0a620c2c513ed 0x2fe45ef4bc38816 0x2f2439f8bc3022a) (w 0x2f2600c84449787 0x2f7e5e18743126d 0x7745a6831b0869 0x204c33c4bf98806)))))))) (q (q (q (q (q (q (q (w 0x2ec45ef4c438fc2 0x5c12c4bb19786 0x18ac37385749787 0x2f7e24286f90d2e) (w 0x311631586e10e65 0x18fc4cb863517bd 0x2ec65d889430c8a 0x311e17e83030f55)) (q (w 0x2474624c1551309 0x191453286910d2e 0x2ec43a189329897 0x1bd43488c48989b) (w 0x31263228c4b0e72 0x6400980171051 0x312448e4c4b9312 0x262c4c483d3135a))) (q (q (w 0x2ec462689830e7e 0x31260b985929763 0x1c7a626c9ad1699 0xa9c15486090d8e) (w 0x26b459b4c4f8556 0x129259bc31b0622 0x90c1344c5188aa 0x2f7e3288bde98a7)) (q (w 0x189262ac9b70ad5 0x17d431d81550a2e 0x1a5c56e4c578486 0x1a5c59b8c598ca2) (w 0x194424284c098b7 0x317e384872898bb 0x2e5453282f516ad 0x1a6c3184c6187a6)))) (q (q (q (w 0x29b4342872898c7 0x5c60c4c658546 0x31a62038b4c98cf 0x2aba635c3d5180d) (w 0x2c145818adf05ea 0xc441514b0383ce 0x19c43994b058636 0xf4c4d64c6d8cda)) (q (w 0x31c6372835298df 0x1ce2639cb050861 0x2abc63ac9ad0d4a 0x11ac2ba4c77878a) (w 0x31ee191843898f3 0x2f2623f84871791 0x12fa63ec4610985 0x96227dc4fb08d2))) (q (q (w 0x31fe317862b05e2 0x12e22fdc66f0bf5 0x12e2640c4c10066 0x2dc41a84c8388d2) (w 0x2bf61ca8afc96e3 0xa8a642c557088d 0xc741898a8f1592 0x2b2634e8a8c863b)) (q (w 0x1cd2643c69f0e69 0x1b0a644c69f080e 0xcd41aa431d863a 0x323608a88b09917) (w 0xd3a639caf518e5 0x1b7c3948b711842 0x19c60f4c8f8db2 0x32460728ae4983f))))) (q (q (q (q (w 0x181a649c46f17d9 0x2512227c44f0cea 0x97413f4c95975e 0xf9c123835e992f) (w 0x144c28786209933 0x326e23584a08a27 0x10fc21e84a11281 0x16a42d6888e993b)) (q (w 0x304e37b8c128b5b 0x327e22c80e90ac5 0x18a631485230929 0x328600687790259) (w 0x2b2651c5390bdd 0x32960d681ab05e6 0x329e03d81010299 0x2bbe4d683c515dd))) (q (q (w 0x1c9a1abc6f106ad 0x540444ca98cfa 0x2c040a3814b0212 0x1bd434b8b369603) (w 0x32b622884a49957 0x15e42b74caf88e2 0x32ce33f86c49963 0x27da65ac6730c0d)) (q (w 0x1a7c5a184310d5a 0x1cc2234cb79586 0x2d444d684329973 0x239c31e88f09977) (w 0x32fe58f8616997b 0x33063a387cf08b9 0x184a661c59f0ab9 0x184a662c681045a)))) (q (q (q (w 0x31bc65b4cc78bf2 0x3326075855e996f 0x1354088811b0ead 0x1ce417583ba9997) (w 0x2a440ee84030866 0x33364ed88f69523 0x158a667c54b0d89 0x152c2f74cd188a2)) (q (w 0x157a66ac57719a7 0x8141af4cd78b12 0x19c4224cd98406 0x10fc29485510946) (w 0x3ac2b04cdb887a 0x254266fc43d19bb 0x824339867d0c1a 0x110421e8c070e5a))) (q (q (w 0x33861b08a0a980f 0x10e4219838b1471 0x17b466d894099c7 0x16a44a681f519aa) (w 0x22241e38c0712be 0x15842cf80d701ca 0x245408e8949192a 0x301e66f88fd087a)) (q (w 0x2eba5bbc1c516ed 0xcd460c4cdb8b52 0x22a260cc34d06a2 0x16ac2b14ce582be) (w 0x32244544ce781ca 0x16cc5d74ce98252 0x33b634f873899d7 0x33be39c82f7035d)))))) (q (q (q (q (q (w 0xf3c4448a831289 0x33c64af8597139e 0x166c6788a2511f9 0x1582512c95f0b2e) (w 0x8444714cf1887a 0x2c1421c860d06ce 0x110421e872d0ce6 0x58c1e7895b12a2)) (q (w 0x33c4078888903da 0x1bbc378894511fa 0x18362cb895f144a 0x1834512ccdb1289) (w 0x22240948ce48c1b 0x251421e856101e2 0x7ec2f585791292 0x24542cb860d129a))) (q (q (w 0x238c523895099cb 0x18d4324864300b2 0x10f421f84a10946 0x17ac294857d1282) (w 0xd8c0fd85970bda 0x18344a68ce511fa 0x291e60389448c1b 0x301e21e8cdd1289)) (q (w 0x1834523ca4710cd 0x152c2bb85e68c1b 0x33c608a88a899cb 0x33ce37b87370806) (w 0x181a603cc0710cd 0x19cc33e89510c86 0x181a67ac441087a 0x1bd44aa8cf78c6e)))) (q (q (q (w 0x110421e869f0e66 0x19cc33e82a312a2 0x1cac39383870592 0x257c2cb859b12b6) (w 0x33e62a885ec8b37 0x22a40948cb11291 0x245466f88670b32 0x33ee32189409963)) (q (w 0x32c40af8a2f1111 0x1bc44a288fd087a 0x1d0c4a6859b0d9e 0x166e306892b12be) (w 0x166a658ccfb1939 0x166e306892b0e82 0x18aa306ca251299 0x120637a86a30902))) (q (q (w 0xd3267dc6450c15 0x1cca67ec365044e 0x340637a8cff8d2e 0x2532681c7431255) (w 0x1c9a682c92b0e86 0x15e44dd4d0799ea 0x7bc0f2816a9a13 0x16429484a29a17)) (q (w 0x155c68581450bd2 0x15e421e843f1a12 0x251421e8b8f1282 0x17a42a080129a1b) (w 0x256c21d85790ae6 0x344606989ba9a1f 0x343668685791a1e 0x15e46868d111a15))))) (q (q (q (q (w 0x79409488a89a1b 0x2512686cd0d1292 0x4a687c0d70ac2 0x256c2f685450a7a) (w 0x166c48a8d051a1a 0x151429e80189a23 0x344421d895b0bda 0x24542cd8d051a1a)) (q (w 0x34362cf8c949a0b 0x15ba688c69d0e71 0x1bdc2f78d0b01a6 0x294c45481291292) (w 0x64009843a9a27 0x3c41d183409a2b 0x341268cc3291a2f 0x167c5d74d059a1a))) (q (q (w 0xe1c1e3816e9a37 0x7b40f1816a9a3b 0x10fc32484a49a3f 0x84467d4d21887a) (w 0x31fa691c441087a 0x254437c84850bf2 0x18fc322894112aa 0x349647186350c92)) (q (w 0x1cb2693c5ed0afd 0x222467a8d29879e 0x253466d85ab12be 0x21140fb8d270af2) (w 0x1284252852900d2 0x10f421f849b0c92 0x1caa67acc95128a 0x100c5bd83cf0d9e)))) (q (q (q (w 0x257c44488a90e0a 0x252466d85ab0252 0x25042be857b129a 0x33d64a28c9519ea) (w 0x4a44448a911151 0x15ec4a689490b56 0x17b2693c95b0afa 0x1642518d2b8a52)) (q (w 0x10fc2bf81fb0286 0x2982251c941087a 0x257c4448d2d863e 0x15e44a68cdb0b56) (w 0x158406b8d270946 0xd9c21e8945192a 0x28a2251ccf511c6 0x2140a44cf5863e))) (q (q (w 0x34be2d58c949a4f 0x7b44a68d319112 0x27c2699c94503f6 0x10fc5cf49f18df2) (w 0xf3c3954b9f8882 0x2a0c4af88890dde 0x1bec2f5894d19b6 0xca469186cd12a2)) (q (w 0xd8c1b388fd11c6 0x25142518441028e 0x341448a8d0d1a66 0x341621e8945171e) (w 0x2cf2671cce30699 0xf14557816d0616 0x256c6718387078e 0x33ae6758888967b))))))) (q (q (q (q (q (q (w 0x34d611383610699 0x255269bc06b1a41 0x118c5cf86170c9a 0x34dc4a489411a4a) (w 0x118e4718915023a 0x2534231811d1761 0x238c0b7843b14b2 0x1b943748333066a)) (q (w 0x219c1a6835506c2 0x1bc448a859b1a0a 0x33ec47144638792 0x10f421d82251a6f) (w 0x34da69cc2090882 0x34e4068835106c2 0x1bc4220843d12a2 0x27da69bc2090792))) (q (q (w 0xf242318d370cfa 0x31d415144638de2 0x25542fc86f9071e 0x24544ad8d25173e) (w 0x4744a4438f91c6 0x10ec069838f18eb 0x1bcc117822d044e 0x349648a8d0510ce)) (q (w 0x33ee220843d19f5 0x253459e81eb19e1 0x238c1b0894519b6 0x824692895119f6) (w 0x24542cd8d0510ce 0x320259ec46312be 0x25342bb84850a96 0x2ec44aa89410ca2)))) (q (q (q (w 0x4745cf8a9d1292 0xd341b088e30c8a 0x33ee4a8843b1a3a 0xc7c1b0865d04f9) (w 0x2e7c59888e30472 0x34964a8843f0c6e 0x25544f885770c19 0x25524f8c95f1a4a)) (q (w 0x9ec32982391662 0x16418f8361050a 0x190c54e84a511c6 0x2a764a8843d087e) (w 0x2a744a089f118e9 0xd52069ccfb01a6 0x27c637585571a3a 0x34741aa86e519e5))) (q (q (w 0x118c59e80d30de6 0x341443389150b36 0xd841e2838e953b 0x2a74068835306aa) (w 0x2cf406986f313e2 0x219c48a859b08c6 0x34144338c751a0a 0x34621e8d0f122a)) (q (w 0x34447e8d05180d 0x34e6408c8281a3 0x1bbc38283cd0e51 0x1d04495438f8d16) (w 0x3464af80d108c7 0x15822cdc70514b1 0x27c621e894501ca 0x219c21e8ce71289))))) (q (q (q (q (w 0x2cf62e089ce953b 0x3942cf8c231111 0x23f43788561192a 0x219c4a2843d19be) (w 0x3460688d05180f 0xf5464a859f13b1 0x10f4673888918eb 0x64c01681449907)) (q (w 0x1c14644402d81fa 0x33ee29f85ee99e7 0x6ba531c1e114c5 0x19045cf41af880e) (w 0x347634886209a0b 0xe461c8838b0e6d 0x17b2692c4851291 0x12342b64d3783ea))) (q (q (w 0x185a69cc5bd002e 0x28944af4d3b88ce 0x34f619486cc944b 0x28ea69fc3ff085d) (w 0x22240a283cf009e 0x167c2d580d70946 0x1c145d785611a66 0x1bdc21e8cdb12be)) (q (w 0x24540688d03128a 0x23f454188889477 0x1d0c49583c9079e 0x64c16582a29a07) (w 0x22240ed815d19d2 0x4a436785ab1152 0x35c382872b175e 0x256c681872d0ac2)))) (q (q (q (w 0x257a674cd0d087a 0x25144a48ce919b6 0x23f251dc9151476 0x2a744444ce999be) (w 0x34345184a9d9476 0x2a744a28cdf11fa 0x289451d88670e0a 0x28ee3778ca8944b)) (q (w 0x5a405481e5035d 0x544ad838714da 0x22244a280f111fa 0x3c447e86f1139e) (w 0x222408e88671a36 0x25142b0894d128a 0x289448a80d1087a 0x14a42be8cb0835f))) (q (q (w 0x1bbc4a885ed0bd6 0x25340d781ef0b82 0x1c146834a9d944a 0x25342f5857d1282) (w 0x6bc0f785c1153a 0x219a0d7ca25129a 0x6be48a81af023a 0x26ea4f8c9f11111)) (q (w 0x29646744a9d8b32 0x1b8c2b74ca98e0a 0x34e42f54cb18db2 0x15e400a895b1a16) (w 0x340e0fd85ea99d3 0x301c2bc8a9d19d1 0x253406881af1292 0x1d044af41af944a)))))) (q (q (q (q (q (w 0x348447141af835e 0x51254ec05900e2 0x128a603c43d1a1e 0x7ec60384a39a1a) (w 0x14e400b4a9d953a 0x29542f585bf1a26 0x25042be81fb12b6 0xd8c0844a55953a)) (q (w 0x2954084c14b028a 0x2a744a080730afa 0x291c007801503f6 0x28944a681af1256) (w 0x34d2068c0d1122a 0xf1c0c641af878e 0x28fc4af4a2583ea 0x251466f88fd0e82))) (q (q (w 0x1d04654895e948f 0x27c46868a4694ab 0x23f4512888893e3 0x337c2cf80d701ca) (w 0x251421e8c950ac2 0x27c449580d1144b 0x14a40f285ec93e3 0x25240948c9d1152)) (q (w 0x219c686857d0af2 0xd4a523c91513e2 0x62c4ab4a9d844e 0x19f42338101006e) (w 0x89c30b86130a06 0x277c4544c078de6 0x6340c58129058e 0x3444ad8acd1112)))) (q (q (q (w 0x291c31e89551a1a 0x25244a2857d1282 0xca44f888670af2 0x19f44dc4acd922a) (w 0x2e3c56649b98dde 0x343421e89b912be 0x2504523864312a2 0x27c443389450afa)) (q (w 0x23f41b28c06959b 0x128c68680d1159a 0x19244718635122a 0x254431e89550bf2) (w 0x15f44a08a470c86 0x254a566c9f110ce 0x257c377867d14f2 0x2b342f281ef0e82))) (q (q (w 0x254447189550bf2 0x18d432186490c7a 0x128c4958d0d148e 0x27c4433857d1282) (w 0x15456d44a3922a 0x4e421d84670502 0x19f44ab80fb0202 0x89c30986170a06)) (q (w 0x7ec0f786f306ca 0x118e0fd84628877 0x29b466782eb0d75 0x118c4af8a150cfa) (w 0x34822f2c95b0a96 0x21142f2894100d2 0x10ec2f2c8e303f2 0x19409b443b8946))))) (q (q (q (q (w 0x222442280e5148f 0x33c40d881df03d2 0x45448a4a79928a 0x22a40ef8cea959b) (w 0x19f44af8945159a 0x29e447182270c26 0x1bcc48a843b10ce 0x275221dc4a30bd6)) (q (w 0x14a464e4a798946 0x2e3c1a94acd8be2 0x2b342f28365044e 0x251453c89410c7a) (w 0x1ba437984a3087a 0x10ee21d85f912aa 0x24ac0728a551111 0x34421e8a250ac2))) (q (q (w 0x10ee4a2843b10ce 0x219c42281f90be1 0x327403580690a52 0x238a2f2c9411a42) (w 0x19644aa89411a0a 0x245421d864b0cae 0xba458c862c8877 0x2a2c361832505ce)) (q (w 0x7ec0fc86f50d2e 0x2e7c4aa85f1108b 0x3ec5c04a2591c6 0x219c0f288a894ab) (w 0x152c2f8811d0252 0x1d441b882a294f3 0x1afc3c78317061a 0xac434882dd0432)))) (q (q (q (w 0x181c31086250ce6 0x2e7c471865d0c16 0x252462e89550c6e 0x231c4ad843f14f2) (w 0x110421e800712b2 0x219a4acc54b066e 0x29e604289f193e2 0x128c21d895112b2)) (q (w 0x28944f84acd922a 0x12dc56688e30c8a 0x152c21d895112b2 0x349225bc9150946) (w 0x211425c8867023a 0x19145cf89550ca2 0x130a422c54b11c6 0x12dc422865d14f2))) (q (q (w 0x128c48a854b0be2 0x219a25bc43b12a2 0x14dc33d806708c6 0x1e5c3cc87f1102a) (w 0x118e2ea84c7099a 0x17c423185e50431 0x327425282b10a52 0x2504321860b0c0e)) (q (w 0x10fc21d8951096e 0x128c220843d000e 0x345221dcd0d066e 0x19f462f4463802e) (w 0x118e4ad8462896f 0x253a263c2e90d81 0x17e430b44cd80f6 0x21163778b0e8bcb))))))))) (q (q (q (q (q (q (q (q (w 0x22244a7c1ef0bd5 0x32542b0859f01e2 0x23f421e8cdf10ce 0x10ee251843b128a) (w 0x1ce2251c70b0b39 0x121431849598a42 0x15542b749f18df2 0xe961d2833e944b)) (q (w 0x29e638283d51089 0x253466d8c8312bd 0x2b3666f88fd0876 0x2512587c53b0d85) (w 0x10ec3064acd959a 0x2c6635086bc8c1b 0x15aa5c0c25f0cbd 0x3fc0c64b8f892a))) (q (q (w 0x18344af4b9f83da 0x301e2d4855c8c1b 0x101c1eb8d0f0319 0x10f44ad81db035a) (w 0x3434566886701a2 0x245409488a90c1a 0x253469789449153 0x22a645488890876)) (q (w 0x317e220843d19ed 0x14ec23185550b39 0x1a0c042857b18ba 0x238c4aa86431282) (w 0x348c62f86070df6 0x344220843d0d9a 0x18346868acd10ce 0x245419488a91292)))) (q (q (q (w 0x1bdc64340d18ce6 0x2d0c1e689ad0e0a 0x256c3a1872d1256 0x1834686843b129a) (w 0x344231c8a91292 0x23f463a860c81a3 0x25444a28d3101a2 0x118a068c43b129a)) (q (w 0x346068860d0cfa 0x130a21dc5571375 0xb7434a44638a96 0xcc01d814885bb) (w 0x89c07d83528c1b 0x2140a548678de6 0x320428184689153 0x14f456448e38972))) (q (q (w 0x64411491589ae 0x25064be80170026 0x15b42b784911909 0x31c53549518df2) (w 0x25561af8c9907c6 0x2b261138333069d 0xa0a502c30b1409 0x1262566c253061a)) (q (w 0x12e42618523009e 0x31d637a862a98bb 0x320627c858909a9 0x1a5c318c6f50c61) (w 0x321601e82309907 0xa0264ac3d5110d 0x29b41a5828505ce 0x32a60f58ba8993b))))) (q (q (q (q (w 0x336e07080f30ead 0x4c00b8019105d 0x15545274cdf90f2 0x1b7439b4ce98b6e) (w 0x150400b4ceb8dc6 0xe141514cf18a72 0x1cac39382c919ef 0x251e4a383409a0b)) (q (w 0xd5a683c6f715d5 0xac6504d0b81f6 0xd041a28329065a 0x4ac3a94ca18ab6) (w 0x143c23e4d0d8f56 0x344e19a88029a1f 0x200a68ac7e11011 0x346e0388079145a))) (q (q (w 0x81c10184710c49 0x182c22888cc9a43 0x232a691c2070402 0x80c5ff4d258af6) (w 0x11443054bff8402 0x3ec08088029a5f 0x34ce3a088da9a63 0x1afa69cc54f0985)) (q (w 0x7e40614d418a96 0x4c4014d438aa2 0x2bd41c688449a8b 0xba408482a300e2) (w 0x34c407f8101057e 0xd5c21c8d0b0866 0x23641b183c903f6 0x1a0c4fb41098de2)))) (q (q (q (w 0x148c1e08017071b 0x15b45af8a65144a 0x318437888d90dee 0x42608488d90dee) (w 0x26ec29185571a89 0x16f42db88d90ada 0x29945bd82f51a0a 0x1bc446c86f70e0a)) (q (w 0x19f466341098212 0x18f446988d5044e 0x342e31a86f10c86 0x33646a2c3e11729) (w 0x352669188d29a8f 0xd4a6a5cd2111a9 0x272444f4d4d8dd6 0x352c4654d4f8252))) (q (q (w 0x352e31a865d0ca6 0x353c6a8c05917a5 0x18d46a58d53917e 0x352e4618109119e) (w 0x230c0848d53119d 0x79469881469aa7 0x4a46a7889f00e2 0x4244678d531186)) (q (w 0x29b46988c188213 0x21456689170986 0x18dc46588d50a96 0x352c37888d90c86) (w 0x21464e4d4f8212 0x184c4658b1f163a 0x1bc446c867d1a16 0x352c6a788d3044e)))))) (q (q (q (q (q (w 0x29b460c4c9d8212 0x1aec69886110d36 0x152c2fc89170cfa 0x191446588d511a6) (w 0x327445f86490c7e 0x1bc446c8d4b0212 0x245e2a885ee8213 0xc1c41d8c1983f2)) (q (w 0x12dc1514c9d96fe 0x1aec1a3822d0d36 0x152c2fc867d0c26 0x191446588d511a6) (w 0x327431a86490c7e 0xd941b188bf118a 0x42637888d90212 0x23541a3c6f50e6d))) (q (q (w 0x336437d8d2107c2 0x22fc3248c9d8d9a 0x232c103820506ca 0x15e446788c30afa) (w 0x28c6a14d4b8212 0xbec0a1883b1a62 0x2f4c5bf805900d2 0x1924094889f03ca)) (q (w 0x81464e4d439186 0x350c45f8d0b040e 0x233c2be88cb1186 0x4266a581090af2) (w 0x21746a3811d119d 0x4264618109193b 0x230a685c22d14ad 0x1bd45614c9d993a)))) (q (q (q (w 0x1b26a3c6971a87 0x1a54183881f0ebe 0x189423b826916fe 0x235431f8d210c46) (w 0xf845ca88cf1a8e 0xd8c45f88c519b2 0x80c64e813106ca 0x81c100800b000a)) (q (w 0x2342002c8c3051a 0x31ca084c1090e86 0xf242188845063e 0x1600286f111b2) (w 0xf8400281091189 0x164618cd90e0a 0x1ce2084c3e119b1 0x140c2334c738d22))) (q (q (w 0x34860fd8436993b 0x352e10382050d99 0x34ca6a7c5a90abd 0x2b9443f4d33800a) (w 0x354e06b80ff119a 0x20ea6aac00511b6 0x164034814303ee 0x34cc462836317a6)) (q (w 0x31dc0fd8cba9aaf 0x236c46c873f11a2 0x34cc4628363000a 0x346e6988d1a98ef) (w 0x35665578ac90545 0x9f430982530d02 0x1bcc2fc8361044e 0x192446988bf063e))))) (q (q (q (q (w 0x231446c86350c86 0x94c6ac4d5b9a66 0x236418f868104fa 0x184c69988c506c2) (w 0x193c2fc86f3044e 0x21745ff88bf1ab3 0x344a6aecd5b18ee 0x94c557834f1616)) (q (w 0x236413e828504aa 0x344e69988c506c2 0x35266ad8d5d1a91 0x1a3a631c25318c5) (w 0x1a5c3158b1d043e 0xc7c6ac8c63155e 0x121437c800511b2 0x195469988c506c2))) (q (q (w 0x232a6aecd491196 0x2ce26afcd491826 0x191446885771aa2 0x357c2fc88d31762) (w 0x232c2428d5d117e 0x159463b885d1a92 0x2ce608e88c291a3 0x50c06b8ae51199)) (q (w 0x227c5e981e300b2 0x1446d88c30252 0x231459c885d06c6 0x234446788bf1a66) (w 0x2ce442e861b10fe 0x34cc46288bf0c8a 0x1ba436988d1119e 0x2cea63bc5f911a6)))) (q (q (q (w 0x2364094889f03c6 0x344c10f83611186 0x194c69988c5063e 0x2ce442e8c770da6) (w 0x1a3a59dc8d1119e 0x34c40a14c778d2e 0x227c42e81e3010a 0x230c4ee8129023a)) (q (w 0xc7c1b088d1119e 0x348a4eecd33118a 0x234c4ee88cb1ab6 0x354c6ab49dd9ab2) (w 0x236c6ad8b3910ba 0x344e46888cf000a 0x12c403986f518fd 0xd8c6aa81470286))) (q (q (w 0x47444f885d03c6 0x34cc46288c30252 0x194459d88d1119e 0x277445f8d131196) (w 0x23460f18d3e8963 0xd8437983b91591 0x2cee0e0813693bb 0xd8437980711a35)) (q (w 0x33a63fcd33118a 0xbc09b88030362 0x200a017c05901ae 0x1bcc5168b1f162e) (w 0x196413e8285009a 0xd8446c89dd140a 0x33e1138d33118a 0x230c08a802f113d))))))) (q (q (q (q (q (q (w 0x217417682ef019e 0x9f40268c7f04ba 0x27745028659050a 0x231446c8361044e) (w 0x20ea017c4b11a66 0xbec032842f03ce 0x45444f8b7f17a6 0x18fc4618d33118a)) (q (w 0x2ca2067c4b111aa 0x2f4c032883b03ce 0x33c08a8aaf113e 0x230c69988c511b2) (w 0x22fc25888d50c7e 0x6a444f40cf805e 0x231446181291aaa 0x355c69241a99a66))) (q (q (w 0x18fc5e980590292 0x27ea0f3c4b111aa 0x127c46582ef8af6 0x233443f85b30ac6) (w 0x79c06b8d3101fe 0x189402c81a9119e 0x236c103820317a6 0xbc45f863f000a)) (q (w 0x33a0d4c4b111aa 0x230c0d4885d0212 0x1f7c3e583f4819f 0x188c312851708f6) (w 0x2c101811519b2 0x2ce4148828d040e 0x2314067836310ba 0x22fc31f88c31a66)))) (q (q (q (w 0x2ffc25888d5005e 0x18fc067836310ba 0x34cc462802f117e 0x2be2005c4b111aa) (w 0x32ec5a88aaf135a 0x33e37e86cc805f 0x1bf40d4c9d10d29 0x19d446b88c7051a)) (q (w 0x145c00288db1756 0x18dc10386250c46 0x12c446a800b11a6 0x2c3a002cd4b0406) (w 0x1c4c19f400b8d3a 0x230410082051a96 0x2afc46041e7800a 0x167c560428d800a))) (q (q (w 0x17e439386110523 0x234c46a86ef0cfa 0x12c631a86450c7e 0x7b421a81091185) (w 0x105407888c510fe 0xcfc1a182fb072a 0x236c10084b116fe 0x81436686fb03ce)) (q (w 0x217400288c1040e 0x103c53b4109851a 0x80c1b388c51186 0x10ca0f3c0051182) (w 0xf8420788c503da 0x33644614203872a 0x3c443f81e70406 0x804102833f0686))))) (q (q (q (q (w 0x283a002c0051182 0x1445f41e78afa 0x16146885d0212 0x15fa084c57d15ad) (w 0x8060a38143010a 0x11a4377867d0e5d 0x167c0c980370a0a 0x17aa101c44b0aba)) (q (w 0x1a7c5a1420583ca 0xa360428144840f 0x2932002c0051199 0xf4233440f872a) (w 0x19d6342872c8963 0x200e34185450d89 0x28f241dc3cf1089 0x11043f3485d879e))) (q (q (w 0x1f8e22087e28fcf 0x17da274c44109d1 0x18dc59844418882 0x21fe31b8b2c8bef) (w 0x2f5a44fc6371829 0x1bbc25b48bf8646 0x13362be84cc896f 0x2e7a460c6531599)) (q (w 0x198c64048c3878e 0x231e3798ac8918b 0x318a433c36510cd 0x18dc5f348cb8ca6) (w 0x233e2718914919b 0x316a469c6471749 0x1b3c64748d58dea 0xe6378803891af)))) (q (q (q (w 0x42a46cc6f118c9 0x219a082c1050022 0x18ec0aa410b866a 0x219e26e88d482ab) (w 0x30c246ac5af17a9 0x1bdc63048db89de 0x27463788cb6922b 0x13ee25f803b09f5)) (q (w 0x27ee31f8645132d 0x16c66d8b830ab9 0x1284252852f0a56 0x169c26a452b800a) (w 0x844305452f8b42 0x646334a0f8bea 0x29365868cbc945b 0x299e5788a6710d5))) (q (q (w 0x239255fc637141d 0x190c47f8a93081e 0x31c5ed8a6a9593 0xd0c19f82d306e6) (w 0x90c1948a7704ce 0xaa419f4a6b800a 0x90c1948a6b04ce 0x29ac00f834294d7)) (q (w 0x1994535c0d10652 0x90c31d826902aa 0x13a43664acd8bea 0x2be610b834295af) (w 0x1c9a587c0051981 0x33cc5ab4b17974e 0x2cc62e088869653 0x14ba59cc5030e59)))))) (q (q (q (q (q (w 0x14549856119b6 0x17b42a5858296a3 0xdd41af4b7f8bd6 0x2aac311437386e6) (w 0x2e0e16b82d31557 0x23b25cfc4710c41 0x2e9648f898f02aa 0x309a5d5c5f5173d)) (q (w 0x1b2c1a14bd39336 0x44423b8a6897af 0x174a534c0050ad2 0x30563dc8bff9002) (w 0x309e37b85550ae9 0x1354618c5a30ab9 0x143ab8b0f18b7 0x1d1c3b680f498c3))) (q (q (w 0xd941004c63800a 0x15a428884a698cb 0xa9c10e4c6788da 0x3206182853698ff) (w 0x2c4239ec6a50e79 0x2ba2588c66b0e7e 0x2ba637a86330cda 0x5c0098019108d)) (q (w 0x4ac631484790aa 0x15d2647c11d0246 0x16fc2f64cb78dee 0x3ac4454cbb8a8a) (w 0xbcc1638cf6997b 0x6b4506818b031a 0x283602a856c8317 0x2baa660c04f0ad9)))) (q (q (q (w 0x6aa575c6f9090a 0x1f7c23e41ab83d2 0x33de5d385e899b3 0x4a398c32b0e61) (w 0x2b9a689c5470a7e 0x145bc4ae7800a 0x1d1e002874696f3 0x1d2a006c0050019)) (q (w 0x143ab474b800a 0x1d36002874c8eaf 0x1eaa3a9c0050ea5 0x143d647ab800a) (w 0x1ea600287a88f5b 0xa523a8c0050ea1 0x1450c4295800a 0x311e0028c469433))) (q (q (w 0x30323d7c0050f5d 0x1422d4c0d800a 0x30260028c0888b7 0x332a18cc0050631) (w 0x144aa4ccb800a 0x32860028ca092ab 0x336a4a3c005128d 0x146864cdb800a)) (q (w 0x248431b8922800b 0x346e04f81a29a1b 0x348e4b8853310ad 0x19ea692ccdb09a9) (w 0x17d4507860909ea 0x1d1c3ad4a0f8422 0x86c3a987969a63 0x157c2c58d149a67))))) (q (q (q (q (w 0x1fac3664d158d9a 0x4c00b88689a7f 0x13526a4c9930032 0xeec57b4d4b8eae) (w 0xf4c43c8c4c95ef 0x35c2af886c9aa3 0x1b7c466820906aa 0x31bc6a388751aa2)) (q (w 0x19cc4ed859f10f2 0x21cc1e486f113ee 0x35461e48705108a 0x21d26a9c6f714c9) (w 0x4a442d4d5582aa 0x35662018d5790c6 0x356e42c80f110d9 0x171259cc5011671))) (q (q (w 0x3576394872d0e0e 0x2b0a6afc2110685 0x38c4474207840e 0xb240c94d6181d6) (w 0x2a9c3184d638596 0x359e66081449acb 0x28365068cc113c9 0x25464a884950ad9)) (q (w 0xcfc1a080271a65 0x147c34b84949ad3 0x329e1b18ca69ad7 0x11c42398cdb09d1) (w 0x1dd63a587749adb 0x35be14b829d07b1 0x1f926b8c0c718c5 0x2c8a6b9c5cb0b92)))) (q (q (q (w 0x11346a54b238a0e 0x2b942ae80ef01be 0x5326bac47308da 0x35de23380330076) (w 0x19ac336854b0d75 0x184425886129af3 0x12c6337866b09ba 0x31b26bdc2390c65)) (q (w 0x100c45d4d7d8dea 0x1b3c6364d7f8252 0x360e034826c9b03 0x11f26c2c64b0c59) (w 0x226a6c3c7e50fba 0x1bc43944d8995ca 0x25f26c5c66b0ce2 0x35c4be85b30abe))) (q (q (w 0x1b7c30d83511136 0x3fc6c4897c9b1b 0x36346364d8981ae 0x107c6c589a70846) (w 0x90c135441f9b02 0xca4121835e8847 0x26841f0892718db 0x243c6be831f11ea)) (q (w 0x2e9c396441f883e 0x243c0758d818cd6 0x4544934d8d92fa 0x107c66f84031176) (w 0x107e26e84e309ce 0x1ce26c7c44b0ac5 0x107e20f8d918cda 0x362a6c6cd8b1b19)))))))) (q (q (q (q (q (q (q (w 0x362e14f89a715e6 0x33626c9c6f50e69 0x32143084cd98eae 0x4043e64d958c26) (w 0x1d0c4c94d9781f6 0x366e3a1893c9b33 0x11444be4d9d883e 0x16242888d4a9b3f)) (q (w 0x15a425080c709de 0x198422885610aba 0x1d044d34da192b6 0x266c4fc86129b47) (w 0x19bc33582a1053e 0x19c41f08d9293f3 0x1bcc4fc4da58cda 0x159c2fb49f99336))) (q (q (w 0xab415a86089b4f 0x19c437b87329b53 0x1b3c2584dab8cda 0x12842288a651336) (w 0x11c44be896f0cda 0x14a431e8dab1312 0x264c6bc86bb12de 0x19b43a08743134e)) (q (w 0x268420f893d0cd6 0x1d5c3ef44b19afa 0x83c1364dad88f6 0x34c6698806c9b5f) (w 0x1ce26d8c6590961 0xd7a6d9c66d07c2 0x249c5e5c2431796 0x11c46d98d7d1342)))) (q (q (q (w 0x35f44d08dab1312 0x36c447a865712de 0x249a6d8c4b10c6a 0x36d66d58989023a) (w 0x36d443c857d1831 0xa7c14d83250cbe 0x368214dc41f1afa 0x114402284a500ba)) (q (w 0x25bc42a84711576 0xa6c4be865d0642 0x36ac4c484b10c6a 0x35f44d08d9d1326) (w 0x99a02ecdb11336 0x15424a429b96f2 0x12c6104833e883f 0x1c9a6bec2090689))) (q (q (w 0x367633586710b82 0x2bb26d0c1151175 0x100c6d04db181d6 0x23d26d0c9271b22) (w 0xcac19f49f993f2 0x36de197835e9b6b 0x368643c8da11279 0x30c210cc7970431)) (q (w 0xc0c1364c3188a2 0x1fb429b4db9841a 0x84c22c860a8fdb 0x91423c85f69b77) (w 0x264c2a888549b7b 0x36820e7c1cf0396 0xe5420d4dbf8e82 0xc1c6d98d8d1b83))))) (q (q (q (q (w 0x36fc4d3855110aa 0x1b046d081cf11ea 0x21e402e866b0cda 0x12a20e7cda11b32) (w 0x154442a80671b3e 0x25bc4cd8d990a52 0x1b0431a865d0cb2 0x19b46d081cf0d7a)) (q (w 0x73e43c805d0cd6 0x2156088811b0ead 0x1cd243ccdab1311 0x19b43388d8d8dee) (w 0x36266c481ce9b33 0x34a26cfc3950699 0x19c459a4da18b82 0x2cd602e866b0cda))) (q (q (w 0x51c0a580711b2d 0x1bc459a4d97839e 0x26842388bca966b 0x19c46d987330dea) (w 0x23d46d5c9270cda 0x36fe0e7857d12de 0x114425485290d81 0x1e43e6810b1336)) (q (w 0x19ac336805900e2 0x26d23e6c1cf00ba 0xa7c336867103ca 0x50a4dac1cf0542) (w 0x26d46df83650f9a 0x25f459a89a71b12 0x1f360e7857d12de 0x36ac47a83651b2d)))) (q (q (q (w 0x794529854b12de 0xa8414f8d910812 0xa7e4c987cd039e 0x249c51481291175) (w 0xa7c0e7805d06c6 0x226c3678d9c853f 0x249c1948d1714ca 0x368c49e897d0cda)) (q (w 0x264c14f890f127a 0x249c6bf8d90853f 0xa7e43c829f0543 0x18d4324864313f1) (w 0x18d46bc89928f9b 0xa7c3e6896f053e 0x18f46a0896e8f9b 0x264c02e866b0cda))) (q (q (w 0x29da43cc29f0c6a 0x249c3e6890f1b4a 0x19bc37a862d0472 0x18d433688791342) (w 0x1b1c311429f853e 0x21e603484a68f9b 0x30a44dc0ff18c9 0x366c14f40818102)) (q (w 0xa7c39f8d8a9177 0xa8445d493d9176 0x264e2bf814a8543 0x26d616c82e10c45) (w 0x27e653b8261067d 0x266a59ac57b1a4d 0x84437c862d0c96 0x31b419f82391342)))))) (q (q (q (q (q (w 0x19bc336832914ee 0x36cc49382a11312 0x350649e890f11ea 0xcfc11c820904f5) (w 0x19742a9807f14ee 0x249c36086bd0652 0x24f44878d4106ce 0x137433688bb1b66)) (q (w 0x73c02e866b09c6 0x2e32271c29f0baa 0x8e412189a10df2 0x2a125c6c66f0cda) (w 0x2a16108845117ae 0x18cc228846b0a55 0x8e45c689a112de 0x360453b8c6d1336))) (q (q (w 0x269c1f086cf0dde 0x249c39f8d991622 0x19bc330866d0ce2 0xa844c4829f12b6) (w 0x24f448784e3072a 0x17d453582688543 0xa844be452b8422 0x171439642a191ea)) (q (w 0x1cfc21c89a703da 0x17433584e709ba 0x138c1ca829f0baa 0x22ec0e782a106ce) (w 0xf8411c8a76839f 0xa86079874c853f 0x174335866d0d79 0x284a02ec1cf0c6a)))) (q (q (q (w 0x12413541cf8412 0x35c2024c47d0086 0x3442b484dd808e 0x7c109826c89c7) (w 0x19863788b3c89cf 0x1572335cb0f0ab9 0x1f5c26a845d0b12 0x225c2cd89a28cdb)) (q (w 0xdfc2c9466f931e 0x181c3668c0d06ff 0x17d4534867b0e02 0x36c0748855102a) (w 0x115c607855c8ce3 0x9ac3388b789177 0x36c07481351b72 0x23d63a089288ce3))) (q (q (w 0xddc487c1330835 0x202e2c7880b06fa 0x1e9c1bc8375121d 0x126c338880b0d9a) (w 0x1d4c2fa88bb066e 0x19bc6de80e90e9a 0x202e06d80e50e82 0x19a414987a50d99)) (q (w 0xcdc006880b0527 0x36f42fa80db01d2 0x19be07287410cde 0x2cb42fb85170d29) (w 0x207c5df88cd04c2 0x1cb2405cbdd102a 0x257c2cf867307aa 0x22265d78c5f1112))))) (q (q (q (q (w 0x2224487c8551015 0x17d445d80e901ca 0x24f62e08c6a924f 0x256e3eb845d18b5) (w 0x6c45d2854b0bd9 0xdd4147841b0d2a 0x162c36687a706f2 0x1ffc40f85b5099e)) (q (w 0x167c19b88550ea6 0x13cc21e81110bea 0xde62b084590abe 0x2cb24b7c58b0d99) (w 0x25f63328bc504c6 0x2fb21bccdbd06f1 0xa4c26a8a6908ee 0x4444c4c855001a))) (q (q (w 0x1d041bc85a51337 0x10f419b85f51b7a 0x158422c855f09e6 0x26860f48cf886f3) (w 0x243a4d3c1df16fd 0x11642af84f3087a 0x168c4cd490f8ac2 0x10f42fa8dbd121e)) (q (w 0x158422c855f09e6 0x1eec3fd85b4921f 0xde61bc89228f77 0x214c4c789a1116d) (w 0xcdc1bc8307121e 0xde62af859f022e 0x215466b87ff0b69 0x1584279843d0ad2)))) (q (q (q (w 0x152c2c0490f8abe 0x2992535c4bf097a 0x215c588c6970dea 0x2e340f488a4971b) (w 0x2fb62b28b8d96fe 0x2fb42c08d39109d 0x243c0e1813700ca 0x4c42b28a6b08d6)) (q (w 0x112c2af859f022e 0x16d25f6c6510ac2 0x243c0248c0d899e 0x21540e187df0ffe) (w 0x10f45f68059026e 0x18742af856109e6 0x158422c84510e82 0x15945c6891e8093))) (q (q (w 0x157c2cf81170262 0xde40248741060e 0x70c51f888c8093 0xde62af859f026e) (w 0x2bc42a881e90be1 0x17f43a08b5906f2 0x15942c1855f0b3e 0x259c08b88ad0262)) (q (w 0x1d0c024856108a2 0x1d0447b404991be 0x259c49e8b5886f3 0x35c2fe866f110a) (w 0x8243a0804901ca 0x1e9c144867b119a 0x16242c7855d0d9a 0x20543a9861d0ce2))))))) (q (q (q (q (q (q (w 0x22244c484d310aa 0x36f406d80e50e82 0x17d445d804901d2 0x1ac657466f866e) (w 0x19bc3a089268ce3 0x106a337c6710092 0x93c14782d9076a 0x4cc09a8db904d6)) (q (w 0x1d343a587bf0f3a 0x1d0407480db01ca 0x1efe19b80d10236 0x247c494893d1109) (w 0x35c09a82690412 0x199c149488981ca 0x1e741278888924f 0xbf406d80e90e96))) (q (q (w 0x3443a087bf0236 0x19be3a180490cde 0x1f7c26a8c3108f9 0xde2444c7570f7f) (w 0x39444088ed0b36 0x1263a1866f0092 0x55409186651a95 0x12608e804886f3)) (q (w 0x24a4337ca3f1109 0x167c2d285a315e3 0xf2464a4b8d8abe 0x162c55c860a97db) (w 0x1e9a55cc0d70ab6 0x238a1bfc6c906fe 0x27dc29484350d6e 0x229448c85dd03ba)))) (q (q (q (w 0x160448983f7123e 0x2fb455c88850cc2 0x11ac2fe85650de2 0xdfc36646618ad2) (w 0x24a42d186b78dfa 0x2e3407281330cc2 0x36ec45d87531312 0xcdc09885f50ce2)) (q (w 0x45c08d81110092 0x19be2cf866e8cc3 0x19c637889d71225 0x275e2af859f0092) (w 0xb0a55cc54d0bd9 0x1ce40af854d19e2 0x7ac51581ad0bda 0x246448f82c380ba))) (q (q (w 0x244c44283f7114a 0x275c4948ae50b52 0x157c2b0859f08a2 0x93a4ebc1170092) (w 0x2e36134826d05a2 0x19bc5498d0f0bb9 0x1b944428a59123e 0x1243788bed06aa)) (q (w 0x4cc07280d70ad2 0x2e3410488550fbe 0x444074874b0f3a 0x46c33089d7026a) (w 0x16e42df8ba08cdf 0x229445f8840981f 0x221448983c718b7 0x24c28785190172))))) (q (q (q (q (w 0x19bc49488d51112 0x1d844938b8d041a 0x1d2c3a3800d0f3a 0x3940748133026a) (w 0x46c08b866113ae 0x12419b85690222 0x210455c891e8cc3 0x335c4cd466f9232)) (q (w 0x36ec6de8661066e 0x247a444c5f51176 0x2e124cdc8850b36 0x10d430282fb16d6) (w 0x247c1e381f50e3e 0x244c1fb88851252 0x1e9c1ba83711336 0x16242c7855d0d9a))) (q (q (w 0x26243a985c9022e 0x22ec44480e501b6 0xcdc2fa8dbd1b76 0x1eda444c6610092) (w 0x16d448787f50a2a 0x157c2b084f319ae 0x172c42a852e921f 0x167c33849898abe)) (q (w 0xb0c44249d78abe 0x229448c891f15ca 0x167c2e883f71252 0x24944c48ccb0abe) (w 0x114422c89d71226 0x157c2b08cd709e6 0x2ae62e4899a93af 0x1d2c3ce81351719)))) (q (q (q (w 0x2dae06d80e90236 0x1b341ba83310761 0x157430286010e3e 0x244a198c5890b1e) (w 0xfdc39b43758092 0x1b9452c891f0b9a 0x2fb444283550dbe 0x2e45c243b18de2)) (q (w 0x6b4049815d086a 0x22941e3876103ea 0x4d44428747123e 0x17441fb811b0266) (w 0x249466585110a3a 0x24a419888d501d2 0x83406b82090762 0x275c07280db16d6))) (q (q (w 0xec4494873f066e 0x3945b5820906ea 0x198444489d701ae 0x126068811d0092) (w 0x237a198c3c90071 0x17045bf40498092 0x100c6a3437583ea 0x12608e80488763)) (q (w 0x198610e82890f4d 0x1e5c2c58b8d0d9a 0x1ac2368ccb0f3a 0x2c3c3a5875309d2) (w 0x46c088811d10aa 0x1e9e2798569087e 0x22264908a791109 0x47400689270f4d)))))) (q (q (q (q (q (w 0x15a421f811b0222 0x2f9420c826c8f4f 0x2c3c4ebc0210056 0x29e6279843f08e2) (w 0x2d5453c89d70f4d 0x15a419b855f0ac2 0x93a4ebc11b0222 0x31fc10e826b050e)) (q (w 0xfe420d4a79971a 0x8741448287055a 0x222447a43f998fe 0x1244eb80e51226) (w 0x167c4ed49d7823a 0x2c3a5c2c55f16d7 0x46c08887a708e2 0x1e9e2798569087e))) (q (q (w 0x2b945e7cbcf1109 0x9b40d882fb1252 0x1e9c010802b17ca 0xcdc2af8561170a) (w 0x266a5c2c117023a 0x157458784ed0bba 0x1e5c53c847116d6 0x10fc3a5879d0ea6)) (q (w 0x316a5b5c569066e 0x316e19b8c7f017e 0x28405c81f10869 0x9a413682d105f6) (w 0x22141fb83c718b6 0x16bc2ae84ed09ee 0x11dc5b5892918c2 0x1e5c4938a7908e2)))) (q (q (q (w 0x1d4c00687670f3a 0x3a409981350e96 0x10fc4eb8b8501ca 0x474088811b022e) (w 0x7c602483370ad2 0x249c60b851109a9 0x10f442a800d161e 0x275e2b38111023a)) (q (w 0x244a5b5c0cb0705 0x9b45f2811d0832 0x13cc4eb80210056 0x7c466b811b0abe) (w 0x2e162b083370092 0x9b417d81b1179d 0x316c0e0866e98b7 0x2f940d885d9170a))) (q (q (w 0x275c22980210056 0x12419b811d022e 0x167c08d81f119ae 0x19be2af856109e6) (w 0x16d45c2c7411225 0x1fd43a680e51ae6 0x36c00689270e8e 0xcdc08e811b01d2)) (q (w 0x169c2e94c5b8b12 0x7c42c48c5b098a 0x36c3a58801022e 0x316e08d866f01d2) (w 0xfe413683070a6d 0x2c3c2678c171226 0x159c08b89d71ae6 0x249c3f787c70e9a))))) (q (q (q (w 0x1d2c3a98797001a 0x1f1e19b811d0236 0x1d2c40081170ba5 0x1d0c4894c5f8236) (w 0x1f1c26284c918be 0x7c40248c5b0aba 0x4cc08e80db01d2 0x22ca3e3c66f026a)) (q (w 0x30da62dc1dd03ea 0x64c17d808d017e 0x22141e38c5b179e 0x167c2c484d50a22) (w 0xac4156871e811b 0x2f3c17d826d043a 0x2ae4442892918b6 0x2342ae89d70b1e))) (q (q (w 0x46c08e83371ae6 0x13142e9408d822e 0x222449440bf8992 0x23405f873f13af) (w 0x20043cb89270f8e 0x1d4c00687570e9a 0x7c402483370e96 0x36c07480e501ae)) (w 0x4cc08b811b023a 0x126068866f026a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328814783444000325636),(5,127557242003632),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,66498889919009148548358277),(23,1053948428026290336),(26,125355601207437),(28,76472970796818191319736488),(36,54710091911992932271726617),(46,235),(64,62871559003799853940744334),(95,1576312652513779742),(101,1270064574955225115),(103,68726054150194),(104,67),(105,70126110225837986101665990),(130,98966516727957),(132,68009493773195773224362132),(133,1031423831812808851),(170,495452590638030889),(176,1126020867819806867),(194,837758051981418645),(197,579422435209311035507206201492),(212,33551602609416438540681262),(213,1013397337668722830),(215,8449478080004202143892),(231,90713400713236),(243,1013430875927609497),(256,67707741933638032379027604),(257,626473225010992263165352509525),(258,1013430876934234265),(259,9335160515461180276925),(268,14905203422929881440260),(269,10773348923201055662084),(270,10773348927599370608644),(293,10847144907794660253702),(294,10847144912192706764806),(295,10847144912193109417990),(326,7969898756287098986644),(328,14832672853),(329,14757877198007464001554),(330,1769972931565568044),(333,144297005627674727207321776929832091926532),(335,105014568083509),(336,119989023840511190087385094),(351,1139511872942645421),(353,68010194826044964005470365),(366,201218077605927),(367,30239925592079),(375,118210990121095),(391,1053948428160475281),(396,1787965339640995844),(398,74357719610448650104463505),(408,76472970796820940098805928),(419,16779108542),(422,846777897163456660),(427,9334921797192333394068),(441,33539064520742),(442,9335065928873888948376),(444,140213118500505720982149428001397092171780),(447,1000283964893958972723050209298),(454,139104597156028),(455,139103590424749),(456,16510312603),(466,562985691106394148),(472,139103724642463),(477,1053948428361777309),(479,1053946228801650845),(488,7084401004151520624668),(489,16980025517),(491,1139539361270186141),(505,1432179870104207390),(507,106115690315806),(508,52842735543662327129817483431800717316),(511,1053948428495978655),(519,139095536541757),(527,1035941177416278183),(529,3837386668332997222408),(541,14497276051),(544,213861857525859),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(551,4612154448320548937801),(557,25390246441303524251942918),(558,11953940561512800755716),(561,8560302678878136598664),(563,112163609419908),(564,125358017388676),(573,12027664488512367419398),(574,12027736546106405347334),(576,1044962122311262409),(585,963883583378350214),(586,1035941177416278150),(587,1035945575462789254),(588,1035945575865442438),(593,120960977617050),(600,90713736257586),(603,139103590383803),(611,1071986467646464175),(614,1031448023216103557),(618,15053020595190753755202),(620,112709740839044),(622,21460868502579972908687364),(623,113809252466820),(625,28412966728615186464415748),(626,120406322233476),(627,3837377657284981858309),(628,224307217989731),(632,37480722203630075017445425),(637,70126110225834137407889544),(649,468430992672694351),(661,262474724200294771623815618598),(663,123314344747336099095494722),(684,8560158544446727987336),(694,14497276102),(697,123709488226505),(712,1270082716897075218),(717,139103321890973),(726,85770296369245),(754,9003056070092773687460),(763,56631627399206),(765,15436906723),(774,972885833756647557),(778,1062977070777794724),(781,9002880402216092672153),(788,1076488417469587590),(792,1071984270166769830),(816,8194816467083355486296141260275716),(821,2028468767024873448570838644211716),(822,67792777968065419576748815993490915332),(824,1139531664151019574),(826,139102986404013),(828,1639370194458083372),(829,1639378441399271468),(839,76171108339870595208839340),(841,201218077802574),(842,201218077605934),(859,8194402994507247179168883598065682),(875,139104060145843),(897,1751968433023172666),(918,139104060407996),(920,382838957635182617),(924,1949886),(925,126454441230423),(926,1126035162276544687),(931,1751936540138848260),(932,53332018438164),(933,1769950938648330244),(934,1787965337157812228),(935,869298094524981415),(936,1751958533056086060),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,1053946229137195173),(943,3350793),(946,3285261),(949,3350799),(951,3252501),(953,3318037),(954,19949268407122526182883332),(955,3252503),(957,833250047998459944),(958,3186971),(961,3350811),(965,3318049),(966,3350817),(968,3219749),(969,3252517),(970,3285285),(972,3350821),(973,3186983),(975,3252519),(977,3350823),(978,14757656497436332810258),(979,17281992418925109635793664107924889604),(980,1783483730447679532),(981,1819512527466643500),(982,1842030525603495980),(983,32038895664264827462058000),(986,3285297),(987,14352044320389790793794),(988,14499618272979467206722),(989,2515281263158786803703400460992540),(991,555361594152593699966346006912925086269446),(993,3350845),(994,3187007),(997,3350847),(998,554003234286264358),(1000,3252549),(1001,3285317),(1002,3318085),(1004,3187015),(1006,3252551),(1008,14942340130748496445506),(1009,218259904036963),(1010,14610298737421724516418),(1011,222108194734179),(1012,76473192036146037067686053),(1013,1801508028924248122),(1014,262472305868950137102397882384),(1016,3318097),(1019,3219805),(1022,3318109),(1025,1139538264174731440),(1027,1837536825943212090),(1028,1819522427433730106),(1029,1010196552594665051445745033257),(1030,756685010740740136),(1037,1026900988382969956),(1040,900800198816596040),(1041,80273342496852),(1042,864771401797632064),(1043,1134987379439861884),(1044,963850593599782998),(1045,80273342496822),(1046,1035908187637710950),(1047,684627416702812184),(1053,1139548160047718557),(1054,756683907134595081),(1058,139105000005820),(1059,981897982155816976),(1066,1842020080779730948),(1070,139101979811997),(1075,127007351972033),(1076,1008886589873487968),(1084,3837283095438648746001),(1087,60480052568102),(1092,1139510218238378012),(1093,3984965149811403989012),(1101,67707741920127233496948889),(1103,6913040391),(1108,7969898764534040232089),(1109,711649014467035166),(1117,468429893161099341),(1119,106115489849489),(1120,1040432680737775752),(1121,8117436686676624883865),(1122,15053034108739421585474),(1123,8449455565305607004329),(1124,810728206269186100),(1125,1108012515215138985),(1126,59380540940324),(1127,1135034664748851407),(1128,579414275993158905325264560281),(1129,3726625152843020312601),(1130,68726255427661),(1131,76473671809121789301661864),(1132,9335178529859219923118),(1133,5704917069),(1137,71637415128356456089854150),(1138,3984965149812410720297),(1146,16911966262),(1151,3837377668281373466665),(1159,168797668211076184868447184044558125268996),(1162,1139539363015073951),(1163,123709554950289),(1171,1801498678444589074),(1174,1134992872366907445),(1182,9335065910730000933012),(1184,119860593524820),(1185,125357748199465),(1187,2150098844208105591415719610859524),(1189,604183654732200676539210301577),(1191,1013430876934217881),(1192,7969961827025531486340),(1193,626466878999079603339101806748),(1194,144296838723723621971026709771024144056324),(1195,623990997887383082222459519124),(1196,14027448510),(1197,67793163348704680587185952576523223044),(1198,1071984270032773325),(1200,32989040254996),(1207,53882311630898),(1214,3948071662766717739017),(1220,2150175607069896760870261315764228),(1225,67707742005703872754163848),(1229,1139510217969942556),(1232,123709823377553),(1235,8302025742745735504024),(1236,56631157776457),(1237,56631359103055),(1238,128655814025388),(1239,382838957366747161),(1240,139102986346669),(1241,118761685926086),(1242,468430992672546863),(1243,1949907),(1244,16980418780),(1245,14497276114),(1246,73751411787513494880026761),(1247,270245118056046617),(1248,1067452076055625780),(1249,130300450209876),(1250,1139546511787262172),(1251,9297884160865784561694),(1252,8302007711854551572616),(1253,833265447134036008),(1254,495453140528439366),(1255,139104597278908),(1256,9335160515461180227765),(1257,869283249036984350),(1258,123709823844553),(1259,815219708986310684),(1260,139102986404021),(1261,139102986444981),(1262,1031430430090764457),(1263,128658364006559),(1264,977365238222061640),(1265,977365238222078024),(1266,7933005266489204342919),(1267,137455463833759),(1268,8597047484457519939624),(1269,833250047998476328),(1270,833201119059836952),(1271,10404369007379187195922),(1272,8781695141207319584934),(1273,833265441161150488),(1274,8006751703237483102272),(1275,139104597409980),(1276,18740564061042717273497641),(1277,126459138875433),(1278,1026943867390058592),(1279,7121168378863580069916),(1280,7010478906672380321934),(1281,9113790554088039424148),(1282,1053948428160475305),(1283,6825997952931338715164),(1284,106115691282516),(1285,869298094524932256),(1286,972895730502058119),(1287,901257829137551587253078556713),(1288,8006589573650897764380),(1289,30240126828564),(1290,139103590645948),(1291,139104663273524),(1292,262470492037476332793191841836),(1293,131407344517292),(1294,869299194305118377),(1295,968384434159108228),(1296,129757942775983),(1297,1139538264442929327),(1298,135254628827351),(1299,1139548159443738805),(1300,869295894964723865),(1301,123708011438222),(1302,8634058124478226407589),(1303,46733808017437),(1304,1139548159443640477),(1305,7896039713597162946600),(1306,756691604655759400),(1307,833250047327371304),(1308,1053947328648847525),(1309,139105000005852),(1310,139101979771037),(1311,139102986346653),(1312,6641553030194527731764),(1313,7895931627206777421888),(1314,8560158546095726952584),(1315,184665178586120209),(1316,725165861937872960),(1317,725165861937872926),(1318,126457260343401),(1319,1139531666702352538),(1320,1139534415280079053),(1321,1013428677374107801),(1322,968373436022988947),(1323,9335097462319832473764),(1324,1139548159779184797),(1325,1071984268623323333),(1326,1139538263033618601),(1327,7416460413525734768776),(1328,9334921797191997825177),(1329,7969898750789071044753),(1330,16980558062),(1331,900803498021822473),(1332,17614360265099242864697709635766894596),(1333,70125593649444429728252040),(1334,1139539361270243502),(1335,32989040255012),(1336,2150183033198643116711202311913476),(1337,1139531116677685405),(1338,9002839869819446263869),(1339,34088551882790),(1340,400220582430492951235215441899464352120836),(1341,73753182904656193364131925),(1342,3837377660034230853670),(1343,76473634987712128990462130),(1344,50583239565341),(1345,53332018634781),(1346,3726625148993387438100),(1347,8412616123095850721344),(1348,8781695134059420057773),(1349,130857454665901),(1350,76171108339870595209101516),(1351,16845750444),(1352,1053948428026110109),(1353,55531511914569),(1354,810733700538114069),(1355,7121298999747529662621),(1356,8412616103304641421340),(1357,869298093920936096),(1358,73752924434039987816964244),(1359,855786744276312221),(1360,8412616116498780954676),(1361,1026930671908069430),(1362,81919790981188),(1363,8634116660276118233255),(1364,382836208453320729),(1365,4058752127206357917734),(1366,137455464202303),(1367,1053948428361834670),(1368,990912328638914717),(1369,7379400237759766667285),(1370,9002839869819446468756),(1371,382835108740366361),(1373,463926292795432998),(1374,9297861642867714990100),(1375,463926291520200745),(1376,13221199957),(1377,139104731644094),(1378,86867257507865),(1379,238708374114467845),(1380,76468284715774289694335017),(1381,382838957232504861),(1382,3800484172986658922532),(1383,9999974485),(1384,8412616123096320614464),(1385,828750302635261961),(1386,138549069316183),(1387,1837535725022380082),(1388,7084252354570109820981),(1389,8302007721203017785480),(1390,130857454641328),(1391,70729281746453355025399953),(1392,702608274738061333),(1393,76473192198282221259759776),(1394,68725181227028),(1395,2150128559605231334346751075393563),(1396,8523413684433733386406),(1397,1040451924943102153),(1398,55531042054164),(1399,70729281750956954652770452),(1400,990891432145764380),(1401,869298644079460476),(1402,73752887558569537844977832),(1403,70730462351584870983385245),(1404,454892702778163205),(1405,9335065929974206242976),(1406,1139548161053663293),(1407,123709555335328),(1408,4381495706021704250514752201236624),(1409,8633945522391370424465),(1410,128655813984433),(1411,9261364506677715837076),(1412,9334899279194195927108),(1413,846777897163235461),(1414,126457259827241),(1415,247610980104290664207699984388),(1416,2072807),(1417,896273505820680200),(1418,1053948428496117941),(1419,9335178535360132718612),(1420,1062977069301235887),(1421,1071983718196297894),(1422,1022420481855627428),(1423,1022418282630906004),(1424,1126035159524974767),(1425,1067476821242126496),(1426,1071982620496699568),(1427,3837283095438514528273),(1428,1139545961359835295),(1429,8449437547608159715461),(1430,495453140528439334),(1431,8486367012868504215616),(1432,9335065932722111774748),(1433,9335115476717939490980),(1434,7933005276386621071508),(1435,1108016365921902769),(1436,139101979844796),(1437,130618134431408136),(1438,1139544861244358813),(1439,85772108734599),(1440,968380035106078879),(1441,1139539361538744494),(1442,68725181423645),(1443,1135011022027219100),(1444,9076870068535266418886),(1445,8486403092793753395252),(1446,16510337196),(1447,74357719484332466704269414),(1448,17614319707706164307739722080800120838),(1449,9261364533069014925476),(1450,105558955261977),(1451,1108014162871943327),(1452,9298185943824139460677),(1453,129757943226544),(1454,129757875667113),(1455,1139545958541377694),(1456,125357748199508),(1457,123709823844559),(1458,1026930678283706420),(1459,1135032463845720169),(1460,1040457420756091049),(1461,5719941592802475300182913255194652),(1462,454896551270432809),(1463,869295894964854944),(1464,9002857885867424759941),(1465,626468390451434468412533047456),(1466,4624934140076169162931527503552660),(1467,436895895045480456),(1468,2150190453584585897409895756611588),(1469,16980558014),(1470,125359158239364),(1471,1013430876800024728),(1472,1049465172316979241),(1473,3837386668333064380454),(1474,12885925942),(1475,50583239368729),(1476,8412584580857035210768),(1477,869283242392649744),(1478,727940178934492589958258294790),(1479,609136020532996765652872659078),(1480,53332421550148),(1481,5963285945831363328468749115490310),(1482,16980304062),(1483,549499084701474866),(1484,14832279637),(1485,1139544860908814523),(1486,139102650900639),(1487,4058752127208774099017),(1488,981897982156210240),(1489,3837377677628564643848),(1490,8486511172589284270176),(1491,14831755284),(1492,869298093987987615),(1493,4058752127208975425609),(1494,67076786446391),(1495,6174711875),(1496,8412530502476195242009),(1497,58035376132517817715196052),(1498,139104127295679),(1499,869298093987979421),(1500,9335020885181033152542),(1501,37480722203628425615786028),(1502,3984965149810598518789),(1503,1639378441399271473),(1504,16980435159),(1505,70730204155725629187489959),(1506,58830852235300),(1507,1139542110049312935),(1508,70730204196258027646017668),(1509,3837386676580274069545),(1510,7121289985949593681950),(1512,247725470584791078),(1513,1026940575633997924),(1514,55531511914573),(1515,54429382639636),(1516,129757875929264),(1517,57181517660167),(1518,468430992873758767),(1519,15503909065),(1520,76473560971027511392895124),(1521,9334921795542864658580),(1522,382828510462550021),(1523,486445941273698340),(1524,1010191112317746775529590734914),(1525,58337460013472183867310204),(1526,1139514621720789020),(1527,869298644079050780),(1528,16778977470),(1529,16912228436),(1530,105007051849766),(1531,1139544859096899772),(1532,1107991623822991517),(1533,127558852673712),(1534,486445941273698372),(1535,14462679751585358790686),(1536,76473191982101192137539732),(1537,139104060186805),(1538,468429892825489444),(1539,68725986992196),(1540,37480722140567033904218156),(1541,990891432146198592),(1542,105181121531399714988720156),(1543,8302030241949530955840),(1544,1892542),(1545,127008761372873),(1546,262472306053458110236139733022),(1547,3837283095438648746009),(1548,123709554892945),(1549,37782769240639187515318308),(1550,328785314934104084),(1551,3837359656632179695633),(1552,9335119979764321132676),(1553,1139544860908757149),(1554,3837107435808439205893),(1555,14698602694),(1556,8117432183074782183452),(1557,1134993975837909017),(1558,12885696596),(1559,44531004028663239178086170507977293828),(1560,563005484866117705),(1561,16913006689),(1562,9298285048309339881502),(1564,58830852235332),(1565,16980558031),(1566,139104597016749),(1567,1139544860976062652),(1568,1139544858761207973),(1569,269902968788186869195566759980),(1570,1108016365787996358),(1571,14905446628855839596585),(1572,36875705900513244815269909),(1573,981902380337037398),(1574,135255635271852),(1575,4612154448320146055213),(1576,3837377671030823256069),(1577,3837386668332527419400),(1578,1108016364714123462),(1579,463926292258414633),(1580,127007351972016),(1581,869283249305419806),(1582,591805464962424588981524570308),(1585,163423802254450952530827460612),(1586,67707741920127233496916116),(1587,468422195304538120),(1588,135251675676831),(1590,463904850171043881),(1591,1139539361538760885),(1592,9261364504478491115668),(1593,1556591),(1594,1071984270166999238),(1595,76170960756910256521871532),(1596,135254360342599),(1597,869298094524858513),(1598,70125667467949770584162437),(1599,10773348927599706152964),(1600,831924723608170158329017245737),(1601,127558852591782),(1602,887308094182588581),(1603,137455463809199),(1604,137455463686303),(1605,9002857884217016221843),(1606,963857187447693337),(1607,26296571794562482897592324),(1608,68725181227033),(1609,3837386691975651647561),(1611,574473697957081921931403395206),(1612,463906499438460975),(1613,896273505820680260),(1614,130305551278212),(1615,454914145603756037),(1616,1886474563802689492889026859040774),(1617,1013428677307343008),(1618,7600779221730224898182),(1619,65289410719601851297374341),(1620,1013416031648350367),(1621,128658364178609),(1622,3837377677628094857224),(1624,16846094551),(1625,1044961021591658672),(1626,1067410293070250052),(1627,14430126278),(1628,7785431306752970793092),(1629,123708816752797),(1630,32644834507272614469509145),(1631,604184865318294815096062640276),(1632,118761685328007),(1633,14831755332),(1634,9003056068993060610221),(1635,9003074085041173471396),(1636,50583239565337),(1637,262470492369526738817313349636),(1638,8117436686677362835496),(1639,1062977070509400240),(1640,454914145604149268),(1641,123709555286176),(1642,123709488177312),(1643,52232909922324),(1644,252563344724350999821138575364),(1645,15089819494550180372486),(1646,46733808017433),(1647,981897982155882520),(1648,869298094323605664),(1649,579414275993158908073238290580),(1650,123709823836361),(1651,436895897662758937),(1652,1139534415481462938),(1653,1728702),(1654,1556655),(1655,104465350000799),(1656,8634089656273023344775),(1657,139104731127967),(1658,869295894494961817),(1659,8302007725048757657620),(1660,123709823385745),(1661,1013428677307007121),(1662,8449455562006065258644),(1663,16779231463),(1664,2048231),(1665,1013430876934512793),(1666,76473782561669116780339374),(1667,120411020517574),(1668,123709488251033),(1669,9335097462319832539309),(1670,126459138875446),(1671,12027736547755672788998),(1672,1695934),(1673,8634089656273022886021),(1674,20605184112746123358709677951319162900),(1675,382841706011574301),(1676,382841706145816605),(1677,44863351597381040143491275976083636230),(1678,1076417492459208774),(1679,8043649699386536173714),(1680,8301904132363334844569),(1681,9298059812248247607377),(1682,2150158272886700134584118252052486),(1683,7969898764534040174740),(1684,1139540462862344349),(1685,123709823385681),(1686,9334921797191528063129),(1687,3837377684775725768740),(1688,178283313818643190094904737796),(1689,247607956756593339174915981316),(1690,8449478083853298245780),(1691,1013430876397641885),(1693,604184865318429934081275101316),(1694,67076786413621),(1695,14757953759203545268274),(1697,139104194715838),(1698,16980303935),(1699,16980435134),(1700,1008926177124515936),(1701,262470492037476332790507159556),(1702,9002961468658854166676),(1703,68725986992148),(1704,1139516820744765464),(1705,16980492503),(1706,69518842933491073288577048),(1707,86871619854360),(1708,869299741644218392),(1709,702645108310474773),(1710,76473561164705936614850716),(1711,454892702778335252),(1712,85765463941141),(1713,8744747577974843482260),(1714,589330189420618157237992784041),(1715,7969961801733610045575),(1716,2028404386586195586886435954900998),(1717,1076475223330054278),(1718,2028486098790218399601680219283477),(1719,864795044384989340),(1720,19949194611139032291262468),(1721,119687567288493311217205314),(1722,20771337597365468860754538394114605085),(1723,65289521431600288649969817),(1725,9076870067985174806567),(1726,90713736257556),(1729,3837251556495415607313),(1730,9076870067985376362662),(1731,2150187984958800258232302042628102),(1734,137454927143102),(1735,108308070047764),(1737,137454927274174),(1738,604186074354943536044875022504),(1743,828761848245551165),(1744,1139540463197888669),(1747,463926293332418598),(1748,468429893160902701),(1750,212949263467218831024366600196),(1751,3837161484502867968005),(1752,454910296507981849),(1754,32989308690468),(1755,34088820334630),(1756,3837377666631099293704),(1757,3837377684775725506565),(1758,463926292795170823),(1760,851216067862069280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969571,get4 s1969571 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969571 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29e2046c8090d99 0x1d2c3a9879d0f2e 0x108c63f82688267 0x1d4c66c87970486) (w 0x7c632b8a6a826b 0x22544c683751339 0x1f1e4ed89288cdf 0x9aa55cc5e91321)) (q (w 0x237a5e7c26918fe 0x1260248c37823a 0x317e010849f161d 0x26242ec8021026d) (w 0x23da2ecc5610abe 0x36a41d949898e7e 0x23ec10883450656 0xd141d08a0e98c3))) (q (q (w 0x1b3463088f90422 0x133c2c58cd90bea 0x10fc3a987c10b6a 0x84438e834498c3) (w 0x1d0447d4c6b997a 0x11446308c6b192b 0x1584279811b023a 0x215440a87ff0abe)) (q (w 0x5c40888569087e 0x24a433e8b32995f 0x824225859f1242 0x1e745878471171a) (w 0x46c0888c5f0e96 0x4742798569087e 0x24ea69cc5610abe 0x34e42d18ccb0e82)))) (q (q (q (w 0x4446578b0f08da 0x13cc2b4843f0236 0x1352657c55f0ac2 0x25f621f8cd912fa) (w 0x34e610883a30689 0x474630891311f2 0x1ffc08d855f09e6 0x15a421f8855102a)) (q (w 0x31862b084510222 0x31845728c6b1105 0x332a630ccaf0abe 0x10fc2d281c31276) (w 0x4dc442856908da 0x32bc6308c5f161e 0x10fc08d8111023a 0x157c2b084f30ad2))) (q (q (w 0x32be67c883e98c3 0x72c2098345120e 0x2f9413681b11226 0x167c63080210056) (w 0x318608e855f0ac2 0x31846a0c0eb11f1 0x2322630c049023a 0x47447c4d798032)) (q (w 0xad615a867a9aff 0x32f41088d81868a 0x10fc42a88151afe 0x157c2b084f30ad2) (w 0x9ac16d80ba9b13 0x1b3419587ab05fe 0x24c0ea84d30b16 0x24946654d8b8b6a))))) (q (q (q (q (w 0x2e341058d8b0b4a 0x11c424e846d0fce 0x1e9c62f8b0f026e 0x102c08b811d1b12) (w 0x1e1c42a87ff0ea6 0x1d1c3b0874b0f3a 0x46c2b4843f0222 0x1e9e2af856109e6)) (q (w 0x2642635cc6b11f1 0x332c0d885830bd6 0x2c3c09b849b08da 0x1e9c2d18c6b18be) (w 0x157c2b0859f09e6 0x44408e81310aca 0x35042b4843f0236 0x134c2da47a7823a))) (q (q (w 0xfdc1b6842e9b13 0xbec47c8345072a 0x15840d8802b04da 0x1e9c074805f17ca) (w 0x12408e811718c2 0x2ae426a442f8262 0x4dc29485110362 0x126c0358c170b06)) (q (w 0x4442b38855161e 0x10f408d81310aca 0x1584279859f19ae 0x205433d47a78abe) (w 0xd146d488551573 0x35fc65e82110bfe 0x157c2b084f3087a 0x1e9c08e8c6b0f4e)))) (q (q (q (w 0x1e9e21780490abe 0x2d3242ac11d1a81 0x21525f2cbf90796 0x26a3d3c7a70092) (w 0x160c29c854d0026 0x17ac16586890e0e 0x1bbc39585ed0326 0x7d42e08da1079e)) (q (w 0x5c6bc42cb80ba 0x1246bf454d8026 0x1e743108b8c8d13 0xb4450c82950a36) (w 0x24945fcc26904da 0xd14365832b0552 0x159c1368689156e 0x335c08e84f30056))) (q (q (w 0x3a402f855f0ac2 0x10bc3d380070002 0x17e1e789ce800f 0x1d0c1d9442f8dde) (w 0xd143e0832b1b52 0x8443a985ff156e 0x46c0888459197a 0x15845418569087e)) (q (w 0x1a26075855f0b52 0x1a2462f85db026d 0x3ac2af85610b4e 0x44408d843f1afe) (w 0xdb421946898ad2 0x1e9e20181dd079e 0x1e9c60bc73f1221 0x176454a874311f6)))))) (q (q (q (q (q (w 0x173447e890d1146 0x1c02481310d12 0x176408e89248f4f 0x1a243d380d101d6) (w 0xd12003c049000e 0x29aa024c3a1042a 0x160c2f546898ca2 0x30de0038c368f4f)) (q (w 0x1cc01a8c8b1049 0x2fb401681450326 0x27d40f780ff0de2 0x24d44978887127e) (w 0xd60918912805b 0x21c442c859b10f5 0x3fc49e459b90c2 0x221249ec88d12e2))) (q (q (w 0x167c5784c239846 0x224c51f899495e3 0x31840f3893c98c3 0x8341da841b0362) (w 0xcbc62382670412 0x17d412186cd06b2 0x48c3a98cd90f82 0x167c068802d15e2)) (q (w 0x166c2fe8569008e 0xed62be894e805b 0xb44838aa11106 0x162c2d285a30b36) (w 0x17f42cf8c37099e 0x218a016c45108b2 0x101c6ab47c18246 0x21d437a86a51586)))) (q (q (q (w 0x1f043ab84d508ee 0x34437889cf14da 0x1f0602e8569008e 0x21943e0874110f5) (w 0x13cc2cf8c3710c2 0x157c2b0802d08b2 0x6c4130841a927b 0x19ec0f38b2d119a)) (q (w 0xdf448f89190d2a 0x3454144828f0732 0x16d42fa89130d9a 0x205c09180cd08fa) (w 0x1d5c3ee87f5101e 0x13543f287b70f72 0x157c279859f01a2 0x15842288459008e))) (q (q (w 0x19442a584b88fbb 0x248c4a7c57d102f 0x31862258af19546 0x31ae3828a591109) (w 0x17f42b4846b18c1 0x27d410288a698c3 0x12e432888b69917 0x15f40f3854b03ca)) (q (w 0x32f4588896a997b 0x355e228844b1a2b 0x2d6456a857d0409 0x167c63081291aae) (w 0x1f7423b85fd08d6 0x157c2b0802d127a 0x322453642058ad2 0x17437887050e56))))) (q (q (q (q (w 0x247c09488b318c3 0x8144ca898f0dea 0x167c2b487dd08ee 0x24f42af8561005a) (w 0x11dc40b890a840b 0x48c47c47dd88d6 0x15f43ee84d50eae 0x34410289071542)) (q (w 0x15a402384f30896 0x158401684590bfa 0x1b32102c93d0abe 0x1d5c06687dd8e22) (w 0x11c2fa847709aa 0x35e665e892e9aaf 0x1c2c2038bc3169d 0x1a5c39987391976))) (q (q (w 0x25ac45681ef0dea 0x11dc02e8cbd111a 0x48c3ab84d50a1a 0x167c0688b850252) (w 0x11c23584f30896 0xb422884590ad2 0x12e40a0894a969f 0x2ac46a48543097a)) (q (w 0x1b9c48f81291166 0x1a5c31586d30dd2 0x263c28686f50ca2 0x224c07f8d571b0e) (w 0x2b945a7890712ce 0x344016893d040a 0x157c279844b0b3e 0x17f42b4804708d6)))) (q (q (q (w 0xb62b0845108b2 0x8164308d5110f5 0x52c07d8073104d 0x2d642be8ca7028e) (w 0x24f61b181fb0662 0x24f44a5c9db1329 0x15f4681493d8bfa 0x24f44838aa1169f)) (q (w 0x24f62fe8c37040a 0x216c5e1c4030585 0x21c442c88630252 0xf1c5ba4ca790d6) (w 0x35461b18b7581fe 0x7ec6a88a110bd5 0x224c5248b749aaf 0x2dd620583631aae))) (q (q (w 0x241c5508a4103cd 0x24f45728ca716ea 0x167c61b802d0816 0x158422885fd0abe) (w 0xa4c1bc8cd8805b 0x199c36680cd001a 0xb433484d109a6 0x13cc068845908a2)) (q (w 0x15a4023855f0ac2 0x1e3c3cf8a78805b 0x1b12149c7b70fca 0x21ea49ec67d0cae) (w 0x362e439859f1372 0x1e8c3ab812314f1 0x362a6c8c4d50f32 0x1e9a6c5c55f0e82))))))) (q (q (q (q (q (q (w 0xb0e20181eb0586 0x4a4572885b10b2 0x21944ed886310f6 0x159443088711b16) (w 0x2c3a3d3c55f0b3e 0xd6c5e74035806a 0x13a43cb8d8b8d9a 0x244c09187570ea6)) (q (w 0x127c2388d910b16 0x11c279803508da 0x1e3c3d18a78806b 0x308a6c8c44109d2) (w 0x167c23b8a710b4a 0x2e4a611c6f109e6 0x71c38183f9051e 0x1b43668c6b060e))) (q (q (w 0x11f453c87e7099e 0x23e43ea80cd1846 0x2c3c09181211252 0x1e6c3e280d1008e) (w 0x1d7c3cc87cf0fb2 0x247c279845d0fae 0x13cc0688b0f0246 0x162c14943f9808e)) (q (w 0x4cc0668d910d9a 0x1e5c2c58d8a8527 0x1d4c26a870389d2 0x11c414981230eae) (w 0xd41fc846d093e 0xd602384f301a2 0x322c1fcc1291225 0x26e4484475f926a)))) (q (q (q (w 0x16944eb47c59222 0x2b9c1f281a293af 0x16d4096809f036e 0x28643fa87770ed6) (w 0x3443db87e509aa 0xf940a881a2813f 0x1d542da812d036e 0x1e743d087f7052a)) (q (w 0x27c28c8477171a 0x9a4168804713ae 0x27e1368303060e 0x1dae68a8cbd12e1) (w 0x263c3bbc64d1905 0x275e4c687f792ce 0x27c09482430ed6 0x9a411c875f0f8a))) (q (q (w 0xc22980210056 0x13cc225859f006a 0x9a201ac56908d6 0x11c41218b0f0056) (w 0x11ac6bc409f98be 0x11b46a5475f926a 0x15f4531476b88a6 0x1dac3a0875e94c7)) (q (w 0x2e140948123013e 0x167c06880350b46 0x157c2b084f30896 0xb43d38569008e) (w 0x1d4c3814035986e 0x317c229876b0eae 0x13cc0238123013e 0x1d7e3e388f88e07))))) (q (q (q (q (w 0x19c6494867111f1 0x10e23afc59f0ebd 0x28a445e4a798792 0x252c1b181fb14f2) (w 0x241c5a789009297 0xac13682fb1296 0x48c3818c5f161e 0x167c068875f0252)) (q (w 0x1d7e2b4804709e6 0x3fc46183c719c5 0x102c1b188851492 0x10da573c8f900ba) (w 0xd8c0fd8439162a 0x2dd43fb8b1580ba 0x24023fbc56908d6 0x241c44188a31786))) (q (q (w 0xbec11c87f78fee 0x2c3c015826d04d2 0x4a40918703013e 0x13cc2cf80d115ce) (w 0x2b9a5a7c569008e 0x2b945a78c5f0246 0x3443d380350ebe 0x1584279859f186e)) (q (w 0xb42b480470abe 0x26e43a089a4806b 0x28e23afc55f0b3e 0x29e41a784330e12) (w 0x2b944d283c9144e 0x7ec1b1861b1132 0x1bcc193875f1276 0x264448689990d9a)))) (q (q (q (w 0xd4334866710ee 0x157c2cf8c37005a 0x8fc50c402d80ba 0xddc366403588ee) (w 0x167c3a18c288ebf 0x23ea3d3c5ab0b52 0x1e9e3d38b4f8e86 0x11b424f87030525)) (q (w 0x11c27989a908a6 0x25c43bb89a28527 0x1dde0f68d508e07 0x2fbc1b18039113a) (w 0x2dd63568ac28073 0x4a44518403176e 0xf3c39586cf11f2 0x244444187051a52))) (q (q (w 0x30dc2fe82050072 0x1e9c2d585a90b3e 0x7b40fb88369727 0xbec2ed84390172) (w 0x94287851904da 0x317c5878d870056 0xd8c3e38123013e 0x13cc2cf80d117de)) (q (w 0x16a42d08569008e 0x10bc441409f8b56 0x81404f89111212 0x3443d38b930526) (w 0x16a42cf8569186e 0x317c134409f8b56 0xd541ad8209178a 0xf5419380cd124a)))))) (q (q (q (q (q (w 0x226436686f101fe 0x199c43b890d134a 0x16a42d5809f0cd2 0x15a42798047005a) (w 0x30dc068855f0ac2 0xe601c8204805b 0x3bc2d285b11a95 0xa4e00f8c24813f)) (q (w 0xf5600f802704d9 0x273c236809f17d9 0x24ec2cf86f11916 0x12a44fa47a7926a) (w 0x24d42f685eb0a52 0x16cc271801f1727 0x229c0f287a7127e 0x24d443289130252))) (q (q (w 0x31c2ad859f01a2 0x33e23d3c569008e 0x216441a81f383e6 0x1fb42544bc390e2) (w 0x79c48c87ed88da 0x249448f888503de 0x2f0c49485af0b46 0x7c1ea83071336)) (q (w 0x156c2cf80d109c6 0x2f40364c238ad2 0xf941278c4704d6 0x11b423b81a307d6) (w 0x249c04f850f0a32 0x1d4c006875d0f3a 0x5f40ba87750e96 0x34461180ef02f2)))) (q (q (q (w 0x5f62b48047018e 0x20dc3aec1e519f1 0x28fc41bc89310fa 0x215a611c70f0b36) (w 0x309645e89950eba 0x1b32635ccf91091 0x31aa65ec6690cce 0x34560f78c6b83ce)) (q (w 0x259c6a8c6511905 0x1fb468a898f1af3 0x30942d785a3197a 0x90c6118bc3106e) (w 0x9a4183823906b6 0x138c00f802707aa 0x11ac2ad859f01a2 0x1fb60be81290ad2))) (q (q (w 0x20e268ac8770f81 0x26626c3c1e503f2 0x31ac236809f1872 0x361c2ad859f1372) (w 0x362e02380c7060e 0x1ea4106847709d1 0x32f413386cd013e 0xf9c1ac835d1012)) (q (w 0x5fc0bc841b07c6 0x1d343ab85b30b4a 0x11c06380ef0ea6 0x318437a898e82ff) (w 0x2644459809f08ee 0x4a42cf8d151b16 0x31c07785b10b4a 0x3442b4817f008e))))) (q (q (q (q (w 0x3184612887a98c3 0x1fb42d9817f060e 0x3443d3817d0252 0x15a42cf802d186e) (w 0x5742fc8ae882fb 0x2ef40c68d63126e 0x229c49c867303b6 0x2fb409482430e5e)) (q (w 0x244c44387050de2 0x11ac06b8865127e 0x25c2397c2390ad2 0x7ec1ab4c618afa) (w 0x218c48f8d1586c6 0x362e17f87a89ac7 0x29e61b181fb14f1 0x8ac2bf807310d1))) (q (q (w 0x78c46881470286 0xcd41a68a791166 0x1bc41e4836306a2 0xe841a248d180ba) (w 0xaa41a24d918416 0x11440994d978416 0x195c5a54d998052 0x366e30c86150bf2)) (q (w 0x15f42a586570971 0x8446c0888a9b3b 0x5142be8aa29b03 0x103c47f4da383f6) (w 0x2e32207c55d11ca 0x34c26d2c49f08e2 0xacc1368dab817a 0xeca159c0d10552)))) (q (q (q (w 0x1e7c5c64db38b4a 0xd613487a9006a 0x36fe4d589a914e1 0x31d26e1c9b91545) (w 0x371632586970bf2 0x370c6e3c99d1346 0x126c238876b0b46 0x13cc2cf8211161e)) (q (w 0x36045874dc988d6 0x37241a28da50e36 0x1d5c3a588150f3a 0x157c2b084f301a2) (w 0x24826e4c569008e 0xe5438d8929142a 0xcb41a183410422 0x1ef46d94dcb8b3e))) (q (q (w 0xb4420a8751006a 0x9b4195871b1b2e 0x841a1834504d2 0x13cc0688dc9041e) (w 0x15842b48dcb008e 0x11723dec9250abe 0x1fec3db87d308da 0x1f4e27985b50fea)) (q (w 0x11b423887e10fcd 0x1f3c23b84408ff7 0x1b343fd845d14e2 0x1f4e27987d30e2e) (w 0x11b43fd87e10119 0x36ce3f386cc811b 0x106a3dec7bd0059 0x9ac1f58d31037a)))))))) (q (q (q (q (q (q (q (w 0x1d4c3a68c470f52 0x28ec4904dc981a2 0x35b436686fb1b8e 0x371e3a0846b08e2) (w 0x37260688b791b91 0x263443981e712d1 0x2634439889503de 0xed44b84dcb9372)) (q (w 0x372c4ca887b113a 0x3c4108833b1b8e 0x371e3a0859f01a2 0x320a6e6c9b91241) (w 0x37464d18dcf8c96 0x99c11c8dcd133a 0x374e3a0832b188e 0x1b341cb858b100d))) (q (q (w 0x11c46b68dd3067e 0x3cc3a98cdb08d6 0x374e3a0859f01c2 0x374c3a08dcb1251) (w 0x374e2cf80d101e2 0x183c15ac2b511fd 0x20546e38dd3180a 0x156c068804719b6)) (q (w 0x132c6c44dc78e82 0x1ffc07887411b8e 0x3626068804719b6 0x35b436687110e89) (w 0x1f9a6e3c33b1066 0x1c444ad86cd08ee 0xf3c4894dd38b5e 0x374c3a24dd5910a)))) (q (q (q (w 0x1d4c19d8dc71ba7 0x336c41980f301c2 0x168c3f24dc781a2 0x37663a28dd78b5e) (w 0x336c419874d08da 0x362a6edc0e101e6 0x373c4914d8b860a 0x24846c582670472)) (q (w 0x256c23b8b8d1a62 0x11ac19587450b5e 0x1e7466d88330e9a 0x376c07080f30e96) (w 0x376c6e980d11b8e 0x20cc07980e10ea6 0x1d124adc0d119b6 0x84430788ff0e3a))) (q (q (w 0x156c6c4892512b6 0x3440238cdb1066 0x26342e0889491ff 0x17e41eb889692b7) (w 0x1bbc33e88450c32 0x370c4ad8d8980ba 0x1ea416788f50896 0x1f9436686fb0e02)) (q (w 0x11b42388d6d089a 0x82c10480f10936 0x170444648f58676 0x195c30a4dc792ce) (w 0x256c6e38dcf8cfa 0x25c26e5c2091b96 0x265443d899d1b3a 0x11ac07888f51b96))))) (q (q (q (q (w 0x11c07980e10e9a 0x23fc2ae844b01a2 0xadc6e448f58e82 0x1d4c1958339188e) (w 0xe5c14d4dc981a2 0x372419f84150742 0x131427a84f719b2 0x1dd447a8da5161e)) (q (w 0x3cc023874b0f3a 0x23fc2ae80d101c2 0x23d62e089b88537 0x264444c8999134a) (w 0xa6e3a080f10536 0x106c4be819b0b25 0x34c412781bd08ee 0x19ec1368267050e))) (q (q (w 0xcac19c8609188e 0x1d4c3ba86c90d96 0x11c3a5879d102a 0x6f61088bc501a2) (w 0x34c468782db0179 0x99c50780930f52 0x105c1d0839704da 0x2f140de833f082a)) (q (w 0xa6c108845108ae 0x20543ef80f10e82 0x11c3a6876319b6 0x157406880f301c2) (w 0x1d120dec56911fe 0x11343f286cd0dfa 0xa6e19d846d1ada 0x26344398da3126d)))) (q (q (q (w 0x7c46ce891e882f 0x112c2b4846b0aca 0x105c48c80590aba 0x188c16b826b00b2) (w 0x1bfc36387a916f2 0x24943a687450e3e 0x2c3c2628cd909ea 0x15a406880470aba)) (q (w 0xb5e598893483e3 0x82c19e829b03e1 0x3cc070874d01ae 0x3440238cdb1066) (w 0x24942b488ff0aba 0xe745bc4417837a 0x131466c892503e2 0x344023855d161e))) (q (q (w 0xada4bec7450ad2 0x13d4133897d0756 0x1e746d28b0f09ee 0x3442b480470e96) (w 0x34c215bc7450aba 0x25f41ce82691b16 0x3694492874d03e2 0x1574068874b0f3a)) (q (w 0xadc3a28569008e 0xfc40ec8d1a83e3 0xa24143830502ae 0x1f243ba82b703e2) (w 0x1d343c4877f0ed2 0x369458784c9098a 0x15a4023874b0f3a 0x35c20b80d10aba)))))) (q (q (q (q (q (w 0x3cc0238cdb1066 0x15a447f80d101c2 0x244a0ecc0f1037a 0x164431891f1b46) (w 0x76410885fd04da 0x6f406b88ff0aba 0x7c63de8c370ad2 0x362c1688d3104d1)) (q (w 0xade068874d0f52 0xadc182c39d1b69 0x3cc3a281f1189e 0x11c66d883301c2) (w 0x8440de892501a2 0x23fc2ae81d908a2 0x6f661b87bd0ad2 0x1f120eccd311719))) (q (q (w 0x60a0f8c59f02fa 0xabc0cdc41b0336 0x6dc10e8c7f074e 0xe9c1cc8b78882f) (w 0x34c405e819d0836 0x6dc068826d04ce 0x311c0a88182833b 0x13dc66c819d082a)) (q (w 0x369458784c509da 0x1e743cb8927082e 0x1d2c3a9800d036e 0x15740148d710eea) (w 0x6f461b80d103e2 0x1ef406387410816 0x351a0cec569008e 0x11dc0d1890b07c2)))) (q (q (q (w 0x5d404f89110a32 0x11c06380d102fa 0xfac3d444178ad2 0x34c413543e587ca) (w 0x1ea40d1809d05b6 0x6dc20d839902e6 0x276068874d07ca 0x311c1838151185d)) (q (w 0x2a4c22b809d082a 0x1d8c49384170aba 0x1d343a9800d036e 0x9c1068d710eea) (w 0x102c0de8c3701a2 0x11c3de80c70e82 0x23e20a8c19d0ad2 0x5f620581bd02fa))) (q (q (w 0x34c41d3808f0335 0x31c068826d013a 0x202c0ec409d836e 0x1d2c3ce809d060e) (w 0x115c6b887750eae 0x5f42ae8a930052 0x11c0ce8151178a 0x3443a080c70ad2)) (q (w 0x2760de87bd186e 0x5d404f85190345 0x3674490415182f2 0x35d4431891f1232) (w 0x11ac3a2871f0dfa 0x112c06887571066 0x127c6cc41758aba 0x5440ba417988e2))))) (q (q (q (q (w 0xa1c15682b107e2 0x1e5c493821d0512 0x1d343a9800d0f92 0x3440138d710eea) (w 0x5462b48047018e 0x1e8c3cf88331bb1 0x5f62368471171a 0x329a0cdc7a711f5)) (q (w 0x249400f817d15ce 0x15a402380d109c6 0x5f60cd859f02a2 0x6764948d6311f1) (w 0x35c0cd817d0b66 0x6de419874482fb 0x157401484178eae 0x15a4068804702fa))) (q (q (w 0xe7c3d447a7818e 0x2f40cc8183075e 0x99c698823f036a 0x666068874d04da) (w 0xe7e37f839f0e3d 0x1d343d483af02e9 0xada0bac39f01a2 0x6641cf8175050e)) (q (w 0x13d427b8cd90f4e 0x2c3c49384c509da 0x5e46b88775001a 0x5440be855d0052) (w 0x15a402380c701a2 0x1d5c2d981b682a3 0x11c06380d11ae2 0x1c6433841758ad2)))) (q (q (q (w 0x5442cf8175177a 0x24e44fa881682eb 0x5f649a8865125e 0x241c550894f1215) (w 0x2bc448f41998896 0x13523d3c8630896 0x1e9c23b85f50d6e 0x3441989270e8a)) (q (w 0xa422b87570ea6 0x5442fe81750aba 0x31c2b4846b008e 0x6f43de8c3701a2) (w 0x1314606409d813a 0xb6416d81a282a3 0xb5416981a282eb 0x9aa0bac17504ce))) (q (q (w 0xadc13341bd9b56 0x6f216ac0d116f2 0x6d40d141bd81a2 0x2cb469882e105c6) (w 0x54c66c8b7904d6 0x3443a687a9099e 0x13543d1824e836b 0x25ba16cc46d08e2)) (q (w 0x844279876b0fce 0x32f4509855f0ac2 0x12a2171c4710652 0xf8c2778a7704c6) (w 0x1b342c588070b6a 0x1ffc19482111ada 0x8ec3d446b78ab6 0xe841cb87a384ce))))))) (q (q (q (q (q (q (w 0x1e9e194833f082a 0xf9c11d82df05c9 0x1dac3808005188e 0x35b42ae86cd089a) (w 0x11c434982e30d6e 0x207c3a98cbd08da 0x8441948d170eae 0x13cc58742df8416)) (q (w 0x2552349c55f0ac2 0x54433546b78486 0x1adc66c866b898a 0x84410582df0d26) (w 0x32f43a08d170f4e 0x1d5c3ff874d0652 0x1e9e1bb880685bf 0x3446ec47bd8b16))) (q (q (w 0x11b44198329197a 0xaa41bb87a8902f 0x9b419f86cd0476 0x127c14d87e704d2) (w 0xb8c40b855d1526 0x1d341948cbd08e2 0xb7c3ab88330ea6 0x844349429b81a2)) (q (w 0x322c43248179426 0x32f46e948ff926a 0x1d5c41987530652 0x844068829b05be) (w 0x1bbc3928618929f 0x25f6068841692ab 0x1bfc31182e10009 0x31b44be871f0d8e)))) (q (q (q (w 0x131427a8cd90486 0xcf44a7855d161e 0xca465e82110416 0x4ac14d881705be) (w 0x1f9a4a7c0d10246 0xe741d586cd05aa 0xca465e84170e26 0x1e8a20bc0d10ea6)) (q (w 0x1d141ce8713856e 0x336468785190566 0x253c19f8417159a 0xa6c40b80f103a6) (w 0x1f7c419878905be 0x30dc06887570e9a 0x32f409581290246 0x83c509429b8652))) (q (q (w 0x311c3d142b381e6 0xca419f83a1072e 0x1d5c3ff866a85bf 0xa6e159829a872f) (w 0x22f220bccf910a1 0x26e4612466b9372 0x105e20b85eb0b06 0x26543d1c9b91319)) (q (w 0x277c45a4417882e 0x22da40bc05d132e 0x1b6c2fc8a6d19e6 0x211433e8d9b12aa) (w 0x11ac6e8805d0dde 0x6c420b881710a3 0x1d14366841b0df6 0x9ac11c835d06b6))))) (q (q (q (q (w 0x112c24f849d0176 0xabc050809f0aba 0xa94143828b055a 0x1594104821d18fe) (w 0x1da43ab88330252 0x11b424d87970e9a 0x4ac09187530fce 0x32f404f428b88e2)) (q (w 0x99c24f835b0aba 0x1644366441784da 0x9a4048835b0306 0x7c42ae849f089a) (w 0x102c20a83070832 0x1d343bf87630252 0x105c23887530fce 0xb4271846d0516))) (q (q (w 0x48c09585690536 0x1d1461b80d1013a 0x48c09587571066 0x1d1220ac0d1013a) (w 0xa2c20b84150606 0x20cc14d802d09c6 0x30dc068812b0eae 0x2742b4846d0246)) (q (w 0x1b3437e8d748517 0x127c5e7835b197a 0x1f9c14585b30aba 0x1e5c14d802d09c6) (w 0x30dc06881230ea6 0x2742b484710256 0x2a4c61c809e8517 0x11b4145841588a2)))) (q (q (q (w 0x138c095812301a2 0x15a414d802d186e 0x5fc3a2428b813a 0x33642628b0f0aba) (w 0x20cc10e82670486 0x48c3a987970eae 0x71c0c144198256 0x132409a81591a62)) (q (w 0x5fc2ae8b0f098a 0x48c3a6877f0252 0xabc3a280d10256 0x4ac3ab8833055a) (w 0x138c20c82890246 0x1b323b4c0d10ad2 0x33643f384cf100e 0x1da4133824306b6))) (q (q (w 0x138c2b484190512 0x34409187530eae 0xc1c3a244198256 0x7c620581f08ed3) (w 0x253e04e85690536 0x242c4bec6f513cd 0x66c102894b1146 0x157437d859f129e)) (q (w 0x13143f38b0f0d9a 0x2f3c09a824306b6 0x106417d87691a62 0x15a414d802d0252) (w 0x1d4c3cb87571066 0x4ac61b80d10246 0x1f3220cc28b013a 0xab4143871f0d2a)))))) (q (q (q (q (q (w 0x34c46c58267043a 0x336409a839f0486 0x2c3c26284cb09ea 0x138c20c85b30aba) (w 0x1d342b4829b005a 0x1d4c3cb8757103e 0x4ac61b80d10246 0x106a20cc28b013a)) (q (w 0x1b241ac859302e6 0x13543a286b7038e 0x22ec698820d013e 0x17d421182670cca) (w 0x20cc66c824302aa 0x1ea20b9c0d10eae 0xcbc1ac835b05ca 0x21843e0887a86b3))) (q (q (w 0x134426784c518d6 0x29418982f88997 0x236445584070d3e 0x6442380170332) (w 0x16dc2de8cdf0026 0x298c42b40a580ba 0xc4e56a897110f6 0x143423580a50995)) (q (w 0x17f4189856908ee 0x1f366bc8ba48d6f 0x8e40d881c70d6e 0xddc1b8835f0836) (w 0x4a437d880706fa 0x344095875708d6 0x15a428b84cf0246 0x1ea41cc841a8d6f)))) (q (q (q (w 0x34c411d835d038e 0x1b34300826d04ce 0x1d3406b83590d6e 0x5cc28c851709a2) (w 0x48c095828b0832 0xb4271817f0aba 0x30dc06885690536 0x71c20d4173813a)) (q (w 0x36e41338d3106ba 0x3440b9820d074e 0x30dc271812b0246 0x2742b4829b005a) (w 0x20cc3a284190516 0x48c068812b0eae 0x1a540aa4173813a 0x5fe3ab881f19b2))) (q (q (w 0x132c6c387c110c1 0x29426884cf098a 0x17f423583130e0a 0x1f342b484770a1a) (w 0xd7c11c82610c1e 0x2efc6238371065e 0x5fc26284d10a2e 0x11ac094841105fa)) (q (w 0x15a414d802d01ae 0x106414588150ea6 0x1d5c41981730ed2 0x48c61b80d10256) (w 0xdf436640a5813a 0x984300817386be 0x23444ca41c7865e 0xbf64388935120e))))) (q (q (q (q (w 0x1d5c41980a50e89 0x27409180d10256 0x1814624871e814b 0x90c1bc82670dfa) (w 0x1ea2189c56919b2 0x834302823b073e 0x50a1ccc26d04d6 0xe9e4e9819906c6)) (q (w 0xe9c435868910e9 0x11dc0be839900b2 0x4a42b2831309a2 0x1d3406b856908d6) (w 0x17f4068812b0246 0x16cc2ae844b11aa 0x2f740bf431389c6 0x274c63543a799b2))) (q (q (w 0x132e654885a8823 0x274c0cc83630871 0x66426588708333 0xc244f781828333) (w 0x2e5a0ebc1d70122 0x362c197839f0dfe 0x5f40cc839503ae 0xe9c26784d108ee)) (q (w 0x112c18982fb189e 0x1d042d988d50aba 0xa2c20c85fd014a 0xb4271846b0252) (w 0x1dfc3b185690536 0x48c3a687b30f12 0x30dc068809d0256 0x5f6605890c814b)))) (q (q (q (w 0x15720ccc46d0829 0xb4052802903e2 0x75e04e85690536 0x66c17e89d30bd9) (w 0x30dc2b2859b03ae 0xbec07780d70252 0xa42ae859f07aa 0x15a414d802d014a)) (q (w 0x32043d641d7813a 0x1ee436687ef0dfe 0x375c2d187e309aa 0x12a429484ef03ae) (w 0x15741ea80d108da 0x32f4121823b0052 0x9c00f826906b6 0x15a414d802d014a))) (q (q (w 0x1d7445141d7813a 0x20fc5e189d703e3 0x15a423583070fda 0x1fdc653428b8b3e) (w 0x75c145819b8336 0xbec0778129186e 0x9a4121823907aa 0x15742cf8027003e)) (q (w 0xa6c01680a50052 0xeda0ebc09d0ad2 0x1fc41c18537060e 0x2054409858d0f86) (w 0xaac33d8c0909e2 0x28643c18b6a8517 0xa2c61887bf0e3a 0xaac2ae846d0952))))))))) (q (q (q (q (q (q (q (q (w 0x20fc0f889068517 0x2f0c2cf83070fda 0xa2c0cd859f060e 0x36ec5de8c050d8e) (w 0xd6c2cf8cbd03ae 0x8e411d835d0486 0x3bc134855d05f6 0x7c014802707aa)) (q (w 0x15a414d802d014a 0x34404e81290256 0xa3c046409d986e 0x11343b582d9065a) (w 0x1daa052c0d1124a 0x2941948123197a 0x296226804701a2 0x66e49f89b9126d))) (q (q (w 0x75e4908d891251 0x1c043d482cf0476 0xcec3a686cd0df6 0x16842af80c71ada) (w 0x82410580a509a6 0x114c24f826b04da 0x11c54180d10896 0x2692052c9a90ad2)) (q (w 0x226449d8999085e 0x167c66d852f03e3 0x1d0c052855d0ac2 0x11b40238a8301a2) (w 0x1d7c1a040a58ad2 0x1fec3b5832d011a 0x32f41948924811b 0x336c04685608517)))) (q (q (q (w 0x11b42d085a70a5e 0x1bec16781d6811b 0xcec0df86cd0612 0x2e343ba82090416) (w 0x31c3a587b10f3a 0x1c046c541d781a2 0xca409486cd03a2 0x1d342ee878703ae)) (q (w 0x1274226876b0e96 0x3cc6b6844b093e 0x2342af855d018e 0x34405287430516) (w 0x26a42b480471506 0x317c6d740a58e7e 0x36fc3f341d7961e 0xecc1bb8cbd0d9a))) (q (q (w 0x1f5c3ea820b0f86 0xcb422e83410686 0x249401a429b8006 0xd0c134832b05a2) (w 0x75c10782b31b2e 0x1d0c14d8b0f18be 0x11c54180d10ab6 0x169c2d080a50ad2)) (q (w 0x99c0ba824e83af 0x55e195833b02ae 0x201c1c0837d0345 0x34fa0abc1570d9a) (w 0x9b4127833b051e 0x55c0df8d3104d6 0x1d343bf800d0eea 0x344063874b0f3a))))) (q (q (q (q (w 0x25a46a8899682af 0x5d451d870282eb 0x201c1be8a770472 0x55c19486cd0df6) (w 0x11ac4d585190fce 0x11c06387530b3e 0x7620abc0d10ad2 0x1d34195833b1b16)) (q (w 0x5d6068874b0f3a 0xe041be85db0345 0x1dd40ba86cd100e 0x34406387530fce) (w 0x1ef41be89f882eb 0x5d419486cd100e 0x26ac28c81570fce 0x1d4c3a181f10a5e))) (q (q (w 0x158406380f319b6 0x3442cf85a103ae 0x2942b480471506 0x5d66e7892e82af) (w 0x373c42283cf1119 0x2b54490817503af 0x82419d86cd0df6 0x34c4135826d0c3e)) (q (w 0x3443ba8195037e 0x3cc06380471506 0x2a7c58241d98e86 0x22d449b83cf086a) (w 0x75a0f8c05d112a 0xa6e0f881750e0a 0x185425e86ab0e71 0xa6c4b8899d0cae)))) (q (q (q (w 0x16413383e10412 0x4a4211824318da 0x112c2358a8303b2 0x6c43a184c519b2) (w 0x3cc58784ed0bba 0x31c0528569008e 0x55c2ae80d10abe 0x21120eccc37013a)) (q (w 0xb6649087051baa 0x2a0c3ba819515aa 0xa8a17ec74301a2 0x185c36786d11912) (w 0x267421a86570796 0x30cc56a8971113a 0x9a42f982090536 0xfd405b862306e2))) (q (q (w 0x2e0c0e883e10d2a 0xbf4094824318da 0x1d0c0d881d905f6 0x13142768cd90bba) (w 0x2c3c40f87c90f12 0x3cc66d844b0e9a 0x55c2af855d018e 0x15a40238a8301a2)) (q (w 0x17461b809d014a 0x272052c09d0e7e 0x7b444e40b78e86 0x8141b184391612) (w 0x9a43e2872f17de 0x7c013826d05f6 0xb42ad8c3709c6 0x16a42cf80b7014a)))))) (q (q (q (q (q (w 0x177205bc09d0b56 0x1dd458781b909da 0xa406380d102f2 0x289c0cd4157808e) (w 0x214449b41798f8a 0xd8c428890883b3 0x7660ec8205028e 0x8c214dcbd91271)) (q (w 0x5140a3803106c6 0x105c17d829b040a 0x35c06881d90412 0x11b40948047018e) (w 0x5e42e2850709fa 0xd8c0a341d982e2 0x764619891110f6 0x1c042c387a9054a))) (q (q (w 0x32f4366876b0df6 0x8e411d835b0362 0x15fc2748bcf0bba 0x26a424f849d089a) (w 0x35c2ea85650936 0x1d343ab844b0e86 0x34406387530f2e 0xa42718157008e)) (q (w 0xb405b855d0ad2 0x76661b809d014a 0x4d42ee81c91a61 0x34458784c509da) (w 0x4d439f81d8826b 0xa402384e302ae 0x30dc063855d0ad2 0x2dc052802d013a)))) (q (q (q (w 0x2de41d8882814b 0x15742b4802909b9 0x20546c0413581a2 0x55e22c832d0eae) (w 0x15841a185a70b52 0x76610880d10abe 0x169c2ad82b511c9 0x7640688cdb102a)) (q (w 0x2e32118c569008e 0x1cd214dc26d1016 0x1b3c00989ad0d3a 0x62442e87290136) (w 0x218c4428dd503da 0x53c494805d0e0a 0xa1c1f889130346 0x161c33982a50512))) (q (q (w 0x2d426a88cd141e 0x6fc2ee850f1a1e 0x1dd414d8d310166 0x20543ef8211178a) (w 0x1d2c3ce874d0f92 0x96205ac0d1008e 0x194464180731912 0x24e438281430dea)) (q (w 0x24fc5438369114e 0x3c04d41a390ca 0x5745008189015a 0x217418d83110546) (w 0x22dc44b8403176e 0x22b20dfc05d1aa2 0x362a143c96b0762 0x21d214dc26706e6))))) (q (q (q (q (w 0x6fe14381bf1aa2 0x6fc5ac8d511345 0x2cc0d1829b0472 0x14342ee81b103a2) (w 0xcfc66c8d0f072a 0x2d41948129159a 0x11ac54183370bfa 0x1e2466d87df01ae)) (q (w 0x3843a180d10e9a 0x15a402381d901e6 0x115c5498211178a 0x30dc04e82310aba) (w 0x2ce04e873f014a 0x32c1c18743076d 0x1f0c127812906ba 0x203c40a877d0f36))) (q (q (w 0xb440238bbf1812 0x1b2c36385f50556 0x139c6dd8bbd04d2 0x16ac271801f004e) (w 0x27461b85a10b4e 0x15a4059802d014a 0x23c6d48182816b 0x54c3668701036a)) (q (w 0x14d42fa880b06fe 0x17742878d0f09aa 0x1d4c3ba89270372 0x1d5c3f987df001a) (w 0x24fa047c0d1008e 0x54e02e88fb1802 0x68e48583b11145 0x2bcc5d441b597c6)))) (q (q (q (w 0x54c0da891115aa 0xd643d482fb059e 0x6d60948327065e 0x6e65438d511271) (w 0xf240dfc3630699 0x35444b841d18346 0x8140e8c1d11346 0x71c13582390372)) (q (w 0x18040da86cd100e 0x4a42fe8209041a 0x26b41b18436836b 0x81402e81d10466) (w 0x8e418481b9054a 0x9b413482fb05a2 0x6c40e48d31036a 0x134428b85190bba))) (q (q (w 0x17f423e8d0f099e 0x1d5c3ef846b01ae 0x344023874d0f66 0x138c04781290e86) (w 0x2a4c2ae845908ae 0xb40638569016a 0x30dc04e80a50166 0x228c2018738836b)) (q (w 0x71e1b18bea8373 0xc9c0a982050372 0x99c167835f0412 0x90c0bf869105c2) (w 0x6d44d5880b02aa 0x2a4c06b808f0252 0x138c22b809d0e86 0x2d42ae84590eae))))))) (q (q (q (q (q (q (w 0x3442b48047014a 0x2cc01680c7186e 0x3732016c09d0e7e 0x14a443c408f8b3e) (w 0x79c2f6885712e2 0x3734494409d99f2 0x2cca052c55f0b3e 0x19f450a83951afa)) (q (w 0x26442e088988167 0x371c1048dce816b 0x1354195844d067e 0x106c3ab8753188e) (w 0x3cc0cb81a1024e 0x3c405a844b01c2 0x1daa05ac5cf0ba2 0x286a0a9c44d08e6))) (q (q (w 0x1b6c5a68a65070a 0x195c6e786110582 0x1c14422867d0dde 0x18846c441a180ba) (w 0x1b042f986910d3e 0xbec10485290c32 0x1041358269094e 0x3442b38775008a)) (q (w 0x6d633e86ef0e0a 0xe540d08dc7016a 0x38407980d1108a 0x26e4078844b0e0a) (w 0x6d448c40b59242 0x1734490844b0342 0x3c4047855d016a 0x336a05ac0e101e6)))) (q (q (q (w 0x11340dac4d5024e 0x7462be8cd28373 0x6e62e885cf0371 0xb405280b51251) (w 0x1ff40a840b5986e 0x2eec1d188130b96 0x36441a28c050cf6 0x8442af888b19ae)) (q (w 0x8c62e083b483b3 0x8c4119c1e510f9 0x93e48c891f03a2 0x6d62e885cf0369) (w 0x115c0da824f10c5 0x103c07880d108a2 0x248a127c211178a 0xa1e3a68dbd1622))) (q (q (w 0x2f1420784571ae6 0x3cc068824f0422 0x104134424f81c2 0x93e12789288537) (w 0x30dc068802d03b2 0xa6e022829a83b3 0xb6205ac1d90169 0x766052892901e2)) (q (w 0xad642c82cb10e5 0x15841a18c0502ad 0xa6c12782110abe 0xb405a81d90422) (w 0x21c205acc3701a2 0xcb43ab4157856a 0xd0c22c88c503b3 0x8442af85611116))))) (q (q (q (q (w 0xad62e88774849f 0xd0c1278459065a 0x93e10880d10ac2 0x1fd416cc1230e8d) (w 0x1f9a17ec4f30b6a 0x8ec366851b0c4e 0x143f582e309aa 0x343a986930eae)) (q (w 0x32f4159839b0246 0xca41a08cd70256 0x82c2af856109e6 0x48c3a642e39426) (w 0xb8c17e8d730627 0x157c2b08cd709e6 0xca40958cbd0566 0x189c170869485c7))) (q (q (w 0x1f9c17ec24318da 0x163c33686cd1ada 0xca465e84cf0992 0x361c0a14359903e) (w 0xdc64328369126a 0x13a4366837d100d 0xdce1948a770c4e 0x13a419f87a70d99)) (q (w 0x129c1b9824304c6 0x1454288851b072e 0xdce40283290ba6 0x31b431383e118e5) (w 0x1b346b687e70486 0x133c264858f0cda 0x1d4c66d80f106e6 0xca465e812901c2)))) (q (q (q (w 0xacc01682e301a2 0xdce06880b50256 0x7c20bac175126d 0x75c45a8b890806) (w 0x25f44d141d782ea 0x2ec0eb893f15aa 0x29dc104826304c2 0xddc1be80a1067e)) (q (w 0x1b3437d8807051e 0x159c17e832909d2 0x113427684f70e86 0x35cc297855d0896) (w 0xdcc2e685cb0b92 0x1d2c3a6881f0ece 0xb8c07880e119b6 0x32f4159802d01a2))) (q (q (w 0x28605a83290256 0x6de0688cdb036d 0x172c6b9852f17a9 0x1d4c3a682df036e) (w 0x84450980e119b6 0xacc65e812b0142 0xb406880b50652 0x2d615a84d48143)) (q (w 0x3441968757124a 0x200409085d2836f 0x48626a87b90eae 0x11743138263094d) (w 0xb920ebc7d709d2 0x189a0f8c26504c6 0x11743e78441047e 0x1eb41f981f1094e)))))) (q (q (q (q (q (w 0x146c2e881d70f96 0x1b3409085110a3a 0x82c1ce87170fa6 0x6dc65e83430682) (w 0x16bc3a085a9168a 0x3442b08cd70abe 0x9ac17f8536836f 0x16c3f7823d094e)) (q (w 0x29c43dc8a1908e6 0x2924635891e83e3 0x1f446c58bc3106e 0x114253826b08ba) (w 0x145428885d10082 0x344195892503e2 0x1f9a11ec29b0416 0x129c313845d0faa))) (q (q (w 0x144428d8041008a 0x1c5c3e981f10d9a 0x8f465e8341073a 0x2d140db829b0416) (w 0x16bc3a085a90b3e 0x3442b08cd70abe 0x249401a8bf8836f 0x1b2c19583ab05a2)) (q (w 0xd0c1a2826904da 0x6dc000820f0042 0x157c2b08cd70b5e 0x6d43ba403581a2) (w 0x1c7c33184f5036b 0xa6c19c86c90ab6 0x34407080f30676 0x3cc14d81b4836f)))) (q (q (q (w 0x7c62d780d101c2 0xcec0db855d124a 0x6e43ba41b7806a 0x32f407080f301a2) (w 0x8fe52481d0847b 0x21944438935125e 0x17e434b8d8484c3 0x2de449182b58dea)) (q (w 0x742168c0d10472 0x218c48f89191716 0x98416881bd1b16 0x1c7c37f8197033e) (w 0x3443a6820b067a 0x65c05e42d19242 0x2e34133806d05b6 0xeac3d582d5056e))) (q (q (w 0x174c168833f073a 0x1e743a3875b0ea6 0x13dc39f80d10e96 0x131426484ed09ea) (w 0x20143a0823d08ba 0x2d140688cdb0fae 0x6dc65e80e101e6 0x244a036c0350ab6)) (q (w 0x1b3c368873707ee 0x1c7c2f986730c32 0x8f62e7858f0d9a 0x29c43dc81b917fd) (w 0x1bd449142b781e6 0x1bec13083f70e6e 0x11743e784410d9a 0x10402284a70c4e))))) (q (q (q (q (w 0x1454288851b0ba2 0x32f407980d1056e 0x247c11f8918856f 0xadc2268863110a) (w 0x112c5a28921047a 0xa6c19e87410412 0xd40db855b00da 0x1cfc61b802d0142)) (q (w 0x336c05a406d8142 0x2d607080f301a2 0x8f6239805b0949 0x1ee440081270ba5) (w 0x16242d48cbd01a2 0x10444c7423f8b5e 0x74c34b80b910ea 0x1d8c3c487390126))) (q (q (w 0x1b3413087e307ee 0x114313859f0e22 0x147428d85d10082 0x1d0411f85150a22) (w 0x7c410580b5047a 0x15742d485890b5e 0x3cc0db8cbd00da 0x2d140168c37006a)) (q (w 0x3840da40358142 0x2f1414d824f01e6 0x34401a821111aa 0xd6050802d186e) (w 0x144428d875703ad 0x1f4c36681210246 0xd042d485af0e2e 0x157c2b08a1319ae)))) (q (q (q (w 0x4ac65e82b3168a 0x90c313406d8652 0x29dc16981bc8243 0x82c04980050476) (w 0x6d606887470ec2 0x1bfc0da8717067d 0x74c09084e90d9a 0x146c2e884a10e82)) (q (w 0x375c28a85110a3a 0x2d142d4855b0b5e 0x1e143a68cdb197a 0x4ac03680e10e8e) (w 0x6d615980d10652 0xacc070875306b1 0x6de095806d19b6 0x75e402873f0ba5))) (q (q (w 0x1cec42983bb117d 0x17439b86f5112e 0x1417282cf07c2 0xcfc105826504c6) (w 0x146c28e832901a2 0x29dc1698266800b 0xcf41d587ab0476 0x1b3437d86ff000a)) (q (w 0x16403484e906e2 0x146c22e84a70242 0x13142e585150a22 0x1d0409481b703ae) (w 0x1d4c3eb81b50aba 0x1b406b80e119b6 0xcdc0168c3701a2 0x32f415980a1168a)))))))) (q (w 0x1601a83290256 0x8ec53e82d314ed 0xe741d587530f56 0x844509833f01c2) (w 0xacc65e812b000a 0x34405080350652 0xb 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6198574430962116370473),(3,6198574430962116272153),(5,127557242003632),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,6198574434810541547561),(23,1053948428026290336),(28,4624934141587215698414380054183960),(36,454899300049461268),(46,235),(47,1139544860908855453),(64,62871559003799853940744334),(70,1382790498649790684009870206999104276272685062),(71,139094932561974),(78,5111724359634723093985523283836969),(79,2150165700526935801809428260470790),(82,558501335080026132),(89,9335083946571133788180),(90,144295509982560145972425375716587975385094),(91,76473782494092579695919132),(95,1576312652513779742),(101,1270064574955225115),(103,68726054150194),(104,67),(105,70126110225837986101665990),(130,98966516727957),(132,68009493773195773224362132),(133,1031423831812808851),(144,4058752127206894788649),(153,141574414324461043250913283661286479020036),(154,232760535889618931535023636501),(168,12839492374438441771036),(169,2150158273491421285300415744196626),(170,495452590638030889),(171,5131979526396966033208303658696728),(176,1126020867819806867),(185,441385202766725158),(186,76471790079083484564488256),(188,76473782453522244529815604),(190,990860094923604020),(191,137487037669527341066768320722123347771396),(194,837758051981418645),(197,579422435209311035507206201492),(204,141574247907337292753549031664864257523718),(205,990897479460094016),(206,58336131591150809683230744),(208,139103590490308),(209,9334921794988007653406),(212,33551602609416438540681262),(213,1013397337668722830),(215,8449478080004202143892),(220,17614197988489741427524116663320698901),(222,9500652770468108066127486679072313332726499426308),(223,7121289988698641997972),(227,58337349301477045922070652),(231,90713400713236),(232,123708548317337),(236,15089733919010300411908),(243,1013430875927609497),(249,123709823361169),(256,67707741933638032379027604),(257,626473225010992263165352509525),(258,869278299288141848),(259,9335160515461180276925),(268,14905203422929881440260),(269,10773348923201055662084),(270,10773348927599370608644),(280,1139534414273028249),(281,8301759998481479745564),(286,3837314620635906121735),(293,10847144907794660253702),(294,10847144912192706764806),(304,7083982109455409184792),(323,8052743040838178536731634812731396),(325,876597),(326,7969898756287098986644),(328,14832672853),(329,468396903785209861),(330,1769972931565568044),(333,57177356402695),(335,105014568083509),(336,119989023840511190087385094),(345,382836208453361669),(346,15504023718),(351,1139511872942645421),(353,68010194884591757080895640),(357,626466879183574066222173716628),(363,9335047902374241239068),(364,14351958738801187143684),(366,201218077605927),(375,118210990121095),(386,68723436593188),(391,1053948428160475281),(393,14647106643980539969540),(396,1787965339640995844),(398,74357719610448650104463505),(408,76472970796820940098805928),(419,16779108542),(422,846777897163456660),(427,9334921797192333394068),(442,9335065928873888948376),(444,140213118500505720982149428001397092171780),(454,139104597156028),(455,139103590424749),(456,16510312603),(460,4415717708106904416096414770383984068233764872),(463,563009333223710749),(466,562985691106394148),(477,1053948428361777309),(479,1053946228801650845),(488,7084401004151520624668),(489,16980025517),(490,468400752277233669),(491,1139539361270186141),(498,14610298723676822274079),(507,106115690315806),(508,105558955261983),(511,1053948428495978655),(520,557139515719632244285479567376),(527,1035941177416278183),(529,3837386668332997222408),(541,14497276051),(544,213861857525859),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(551,4612154448320548937801),(557,25390246441303524251942918),(558,11953940561512800755716),(561,8560302678878136598664),(563,112163609419908),(564,125358017388676),(573,12027664488512367419398),(574,12027736546106405347334),(576,1044962122311262409),(585,963883583378350214),(586,1035941177416278150),(587,1035945575462789254),(588,1035945575865442438),(593,120960977617050),(600,90713736257586),(603,139103590383803),(611,1071986467646464175),(613,68009198643308840133836824),(614,1031448023216103557),(618,15053020595190753755202),(620,112709740839044),(623,113809252466820),(626,120406322233476),(627,3837377657284981858309),(628,224307217989731),(637,70126110225834137407889544),(649,468430992672694351),(661,262474724200294771623815618598),(663,123314344747336099095494722),(678,8634058124478226268212),(684,8560158544446727987336),(694,14497276102),(697,123709488226505),(712,1270082716897075218),(717,5608368697541545656344),(726,85770296369245),(748,262472608284899506942170570772),(754,9003056070092773687460),(763,56631627399206),(765,15436906723),(774,972885833756647557),(778,1062977070777794724),(781,9002880402216092672153),(788,1076488417469587590),(792,1071984270166769830),(816,8194816467083355486296141260275716),(821,1031445271551115294),(822,67792777968065419576748815993490915332),(823,564565342566610615786527260700),(824,990860092037840948),(826,139102986404013),(828,1639370194458083372),(829,1639378441399271468),(836,69823362194540772434575496),(839,76171108339870595208839340),(841,247613700187371261035693522948),(842,201218077605934),(875,139104060145843),(905,36173347605004798216156109762231513391728762601476),(918,139104060407996),(920,382838957635182617),(924,1949886),(925,126454441230423),(926,1126035162276544687),(931,1751936540138848260),(932,53332018438164),(933,1769950938648330244),(934,1787965337157812228),(935,869298094524981415),(936,1751958533056086060),(937,1823994134176776196),(938,3318039),(939,1842008532686258180),(940,1053946229137195173),(946,3285261),(949,144294679154210597108698960016868626284550),(951,3252501),(953,3318037),(954,19949268407122526182883332),(955,68916889154720540321357977),(957,833250047998459944),(958,3186971),(965,3318049),(966,3350817),(968,3219749),(969,3252517),(970,3285285),(972,3350821),(973,3186983),(975,3252519),(977,1139533865791815776),(978,14757656497436332810258),(980,1783483730447679532),(981,1819512527466643500),(983,32038895664264827462058000),(986,3285297),(987,14352044320389790793794),(989,2515281263158786803703400460992540),(990,1837536825943236669),(993,3350845),(994,990890882390327348),(995,990898033041309750),(1001,9683563515261041362980145776082603870209303609348),(1002,3318085),(1004,3187015),(1006,68726054166578),(1008,14942340130748496445506),(1009,218259904036963),(1010,14610298737421724516418),(1012,76473192036146037067686053),(1025,1139538264174731440),(1027,1837536825943212090),(1028,1819522427433730106),(1030,756685010740740136),(1035,1026915279886385182),(1037,1026900988382969956),(1040,900800198816596040),(1041,80273342496852),(1042,864771401797632064),(1043,1134987379439861884),(1044,963850593599782998),(1045,80273342496822),(1046,1035908187637710950),(1047,684627416702812184),(1054,756683907134595081),(1058,139105000005820),(1059,981897982155816976),(1066,810695767386955797),(1070,139101979811997),(1075,127007351972033),(1076,1008886589873487968),(1087,60480052568102),(1092,1139510218238378012),(1101,67707741920127233496948889),(1103,6913040391),(1108,7969898764534040232089),(1109,711649014467035166),(1117,468429893161099341),(1120,1040432680737775752),(1121,8117436686676624883865),(1123,8449455565305607004329),(1124,810728206269186100),(1125,1108012515215138985),(1126,59380540940324),(1127,1135034664748851407),(1129,3726625152843020312601),(1130,68726255427661),(1131,76473671809121789301661864),(1132,9335178529859219923118),(1133,5704917069),(1137,71637415128356456089854150),(1146,139103590686877),(1151,66498004060914060018040856),(1159,168797668211076184868447184044558125268996),(1162,1139539363015073951),(1163,123709554950289),(1174,1134992872366907445),(1182,1139536613766406320),(1184,119860593524820),(1185,125357748199465),(1187,2150098844208105591415719610859524),(1192,7969961827025531486340),(1193,626466878999079603339101806748),(1194,76473007717346079250292900),(1195,623990997887383082222459519124),(1196,14027448510),(1197,9335079443514820132892),(1198,1071984270032773325),(1200,32989040254996),(1207,53882311630898),(1220,138549740183592),(1225,67707742005703872754163848),(1229,1139510217969942556),(1232,123709823377553),(1235,8302025742745735504024),(1236,56631157776457),(1237,56631359103055),(1238,128655814025388),(1239,382838957366747161),(1240,139102986346669),(1241,118761685926086),(1242,468430992672546863),(1243,1949907),(1244,16980418780),(1245,14497276114),(1246,73751411787513494880026761),(1247,270245118056046617),(1248,1067452076055625780),(1249,130300450209876),(1250,1139546511787262172),(1251,9297884160865784561694),(1252,8302007711854551572616),(1253,833265447134036008),(1254,495453140528439366),(1255,139104597278908),(1256,9335160515461180227765),(1257,869283249036984350),(1258,123709823844553),(1260,139102986404021),(1261,139102986444981),(1262,1031430430090764457),(1263,128658364006559),(1264,977365238222061640),(1265,977365238222078024),(1266,7933005266489204342919),(1267,137455463833759),(1268,8597047484457519939624),(1269,833250047998476328),(1270,833201119059836952),(1272,8781695141207319584934),(1273,833265441161150488),(1274,8006751703237483102272),(1275,139104597409980),(1277,126459138875433),(1278,1026943867390058592),(1279,7121168378863580069916),(1281,9113790554088039424148),(1282,1053948428160475305),(1283,6825997952931338715164),(1284,106115691282516),(1285,869298094524932256),(1286,972895730502058119),(1288,8006589573650897764380),(1289,30240126828564),(1290,139103590645948),(1291,139104663273524),(1292,262470492037476332793191841836),(1294,869299194305118377),(1295,968384434159108228),(1296,129757942775983),(1297,1139538264442929327),(1298,135254628827351),(1299,1139548159443738805),(1300,869295894964723865),(1301,123708011438222),(1302,8634058124478226407589),(1303,46733808017437),(1304,1139548159443640477),(1305,7896039713597162946600),(1306,756691604655759400),(1307,833250047327371304),(1308,1053947328648847525),(1309,139105000005852),(1310,139101979771037),(1311,139102986346653),(1312,6641553030194527731764),(1313,7895931627206777421888),(1314,8560158546095726952584),(1315,184665178586120209),(1316,725165861937872960),(1317,725165861937872926),(1318,126457260343401),(1319,1139531666702352538),(1320,1139534415280079053),(1321,1013428677374107801),(1322,968373436022988947),(1323,9335097462319832473764),(1324,1139548159779184797),(1325,1071984268623323333),(1326,1139538263033618601),(1327,7416460413525734768776),(1328,9334921797191997825177),(1330,16980558062),(1331,900803498021822473),(1332,17614360265099242864697709635766894596),(1333,70125593649444429728252040),(1334,1139539361270243502),(1335,32989040255012),(1336,2150183033198643116711202311913476),(1337,1139531116677685405),(1338,9002839869819446263869),(1339,34088551882790),(1340,9335065917328211706009),(1341,73753182904656193364131925),(1343,76473634987712128990462130),(1344,50583239565341),(1345,53332018634781),(1346,3726625148993387438100),(1347,8412616123095850721344),(1348,8781695134059420057773),(1349,130857454665901),(1350,76171108339870595209101516),(1351,16845750444),(1352,1053948428026110109),(1353,55531511914569),(1354,810733700538114069),(1355,7121298999747529662621),(1356,8412616103304641421340),(1357,869298093920936096),(1358,73752924434039987816964244),(1359,855786744276312221),(1360,8412616116498780954676),(1361,1026930671908069430),(1362,81919790981188),(1363,8634116660276118233255),(1364,382836208453320729),(1365,4058752127206357917734),(1366,137455464202303),(1367,1053948428361834670),(1368,990912328638914717),(1369,7379400237759766667285),(1370,9002839869819446468756),(1371,382835108740366361),(1372,1837536825003573292),(1373,463926292795432998),(1374,9297861642867714990100),(1375,463926291520200745),(1376,13221199957),(1377,139104731644094),(1378,86867257507865),(1379,238708374114467845),(1380,76468284715774289694335017),(1381,382838957232504861),(1382,3800484172986658922532),(1383,9999974485),(1384,8412616123096320614464),(1385,828750302635261961),(1386,138549069316183),(1387,1837535725022380082),(1388,7084252354570109820981),(1389,8302007721203017785480),(1390,130857454641328),(1391,70729281746453355025399953),(1392,702608274738061333),(1393,76473192198282221259759776),(1394,68725181227028),(1395,66498041211120579665887260),(1396,8523413684433733386406),(1397,1040451924943102153),(1398,55531042054164),(1399,70729281750956954652770452),(1401,869298644079460476),(1402,73752887558569537844977832),(1403,70730462351584870983385245),(1404,454892702778163205),(1405,9335065929974206242976),(1406,1139548161053663293),(1407,123709555335328),(1408,4381495706021704250514752201236624),(1409,8633945522391370424465),(1410,128655813984433),(1411,9261364506677715837076),(1413,846777897163235461),(1414,126457259827241),(1415,247610980104290664207699984388),(1416,2072807),(1417,896273505820680200),(1418,1013416031178588313),(1419,9335178535360132718612),(1420,1062977069301235887),(1421,1071983718196297894),(1422,1022420481855627428),(1423,1022418282630906004),(1424,1126035159524974767),(1425,1067476821242126496),(1426,1071982620496699568),(1427,3837283095438514528273),(1428,1139545961359835295),(1429,8449437547608159715461),(1431,8486367012868504215616),(1433,9335115476717939490980),(1434,7933005276386621071508),(1435,1108016365921902769),(1436,139101979844796),(1437,130618134431408136),(1438,1139544861244358813),(1439,85772108734599),(1440,968380035106078879),(1441,1139539361538744494),(1442,68725181423645),(1443,1135011022027219100),(1444,9076870068535266418886),(1445,8486403092793753395252),(1446,16510337196),(1447,105565196656692),(1448,17614319707706164307739722080800120838),(1449,9261364533069014925476),(1450,105558955261977),(1451,1108014162871943327),(1452,9298185943824139460677),(1453,129757943226544),(1454,129757875667113),(1455,1139545958541377694),(1456,125357748199508),(1457,123709823844559),(1458,1026930678283706420),(1459,1135032463845720169),(1460,1040457420756091049),(1462,454896551270432809),(1463,869295894964854944),(1464,9002857885867424759941),(1465,626468390451434468412533047456),(1466,1139545961561309361),(1467,436895895045480456),(1469,16980558014),(1470,125359158239364),(1471,1013430876800024728),(1472,1049465172316979241),(1473,3837386668333064380454),(1474,12885925942),(1475,50583239368729),(1478,727940178934492589958258294790),(1479,609136020532996765652872659078),(1480,53332421550148),(1481,4462605530141131035992821026258952),(1482,16980304062),(1484,14832279637),(1485,1139544860908814523),(1486,139102650900639),(1487,4058752127208774099017),(1488,981897982156210240),(1489,3837377677628564643848),(1491,14831755284),(1492,869298093987987615),(1493,4058752127208975425609),(1494,67076786446391),(1495,6174711875),(1496,8412530502476195242009),(1497,58035376132517817715196052),(1498,139104127295679),(1499,869298093987979421),(1500,9335020885181033152542),(1501,37480722203628425615786028),(1502,3984965149810598518789),(1504,16980435159),(1505,8117251992354000404496),(1506,58830852235300),(1507,1139542110049312935),(1508,70730204196258027646017668),(1509,3837386676580274069545),(1510,7121289985949593681950),(1511,722988418703555085364703068164),(1512,247725470584791078),(1513,1026940575633997924),(1515,54429382639636),(1517,57181517660167),(1518,468430992873758767),(1519,15503909065),(1520,76473560971027511392895124),(1522,1107991623957209245),(1523,486445941273698340),(1524,1010191112317746775529590734914),(1526,1139514621720789020),(1527,869298644079050780),(1528,16778977470),(1529,16912228436),(1530,105007051849766),(1531,1139544859096899772),(1533,127558852673712),(1534,486445941273698372),(1537,139104060186805),(1538,468429892825489444),(1539,68725986992196),(1543,8302030241949530955840),(1544,1892542),(1545,127008761372873),(1546,262472306053458110236139733022),(1547,138550545489972),(1548,123709554892945),(1549,37782769240639187515318308),(1550,328785314934104084),(1551,3837359656632179695633),(1552,9335119979764321132676),(1553,5131994378048593531207407756312592),(1554,76170443892232989360504848),(1555,14698602694),(1556,8117432183074782183452),(1557,1134993975837909017),(1558,12885696596),(1560,563005484866117705),(1561,16913006689),(1562,9298285048309339881502),(1563,756661917842055193),(1564,58830852235332),(1565,16980558031),(1566,139104597016749),(1567,1139544860976062652),(1568,1139544858761207973),(1569,269902968788186869195566759980),(1570,1108016365787996358),(1571,14905446628855839596585),(1573,981902380337037398),(1574,135255635271852),(1576,3837377671030823256069),(1577,3837386668332527419400),(1578,1108016364714123462),(1579,463926292258414633),(1580,127007351972016),(1581,869283249305419806),(1582,591805464962424588981524570308),(1584,9298172442373052661832),(1585,163423802254450952530827460612),(1586,67707741920127233496916116),(1587,468422195304538120),(1588,135251675676831),(1590,463904850171043881),(1591,1139539361538760885),(1592,9261364504478491115668),(1593,1556591),(1594,1071984270166999238),(1595,76170960756910256521871532),(1596,135254360342599),(1597,869298094524858513),(1598,70125667467949770584162437),(1601,127558852591782),(1602,887308094182588581),(1603,137455463809199),(1604,137455463686303),(1606,963857187447693337),(1607,26296571794562482897592324),(1608,68725181227033),(1609,3837386691975651647561),(1610,105565196886068),(1611,574473697957081921931403395206),(1612,463906499438460975),(1613,896273505820680260),(1614,130305551278212),(1615,454914145603756037),(1616,1886474563802689492889026859040774),(1617,1013428677307343008),(1618,7600779221730224898182),(1620,1013416031648350367),(1621,128658364178609),(1622,3837377677628094857224),(1623,8302025724054104080400),(1624,16846094551),(1625,1044961021591658672),(1626,1067410293070250052),(1627,14430126278),(1628,7785431306752970793092),(1629,123708816752797),(1630,876594),(1631,604184865318294815096062640276),(1632,118761685328007),(1633,14831755332),(1634,9003056068993060610221),(1635,9003074085041173471396),(1636,50583239565337),(1637,262470492369526738817313349636),(1638,8117436686677362835496),(1639,1062977070509400240),(1640,454914145604149268),(1642,123709488177312),(1643,52232909922324),(1644,252563344724350999821138575364),(1645,15089819494550180372486),(1646,46733808017433),(1647,981897982155882520),(1648,869298094323605664),(1649,579414275993158908073238290580),(1650,123709823836361),(1651,436895897662758937),(1652,1139534415481462938),(1653,1728702),(1654,1556655),(1655,104465350000799),(1656,8634089656273023344775),(1657,139104731127967),(1658,869295894494961817),(1659,8302007725048757657620),(1660,123709823385745),(1661,1013428677307007121),(1662,8449455562006065258644),(1663,16779231463),(1664,2048231),(1665,1013430876934512793),(1666,76473782561669116780339374),(1667,120411020517574),(1668,123709488251033),(1669,9335097462319832539309),(1670,126459138875446),(1672,1695934),(1673,8634089656273022886021),(1674,9335065917328211517588),(1675,382841706011574301),(1676,382841706145816605),(1678,1076417492459208774),(1679,8043649699386536173714),(1680,8301904132363334844569),(1681,9298059812248247607377),(1682,2150158272886700134584118252052486),(1683,7969898764534040174740),(1684,1139540462862344349),(1685,123709823385681),(1686,9334921797191528063129),(1687,3837377684775725768740),(1688,178283313818643190094904737796),(1689,247607956756593339174915981316),(1690,8449478083853298245780),(1691,1013430876397641885),(1692,3726535066004918345748),(1693,604184865318429934081275101316),(1694,67076786413621),(1696,810694665794953237),(1697,139104194715838),(1698,16980303935),(1699,16980435134),(1700,1008926177124515936),(1701,262470492037476332790507159556),(1702,9002961468658854166676),(1703,68725986992148),(1704,127007083511974),(1705,16980492503),(1706,69518842933491073288577048),(1707,37887561966782878638445659702161899548),(1708,869299741644218392),(1709,702645108310474773),(1710,76473561164705936614850716),(1711,454892702778335252),(1712,85765463941141),(1714,589330189420618157237992784041),(1715,7969961801733610045575),(1716,2028404386586195586886435954900998),(1717,1076475223330054278),(1718,2028486098790218399601680219283477),(1719,864795044384989340),(1720,19949194611139032291262468),(1721,119687567288493311217205314),(1723,65289521431600288649969817),(1725,9076870067985174806567),(1727,98961885397017),(1729,3837251556495415607313),(1733,14610298719827592028177),(1734,137454927143102),(1735,108308070047764),(1737,137454927274174),(1738,604186074354943536044875022504),(1743,828761848245551165),(1744,1139540463197888669),(1747,463926293332418598),(1750,212949263467218831024366600196),(1752,454910296507981849),(1753,1819521326512898098),(1755,34088820334630),(1757,3837377684775725506565),(1758,463926292795170823),(1760,851216067862069280),(1761,9335043403171922223158),(1762,15504023750),(1763,9335047906772287815708),(1766,139102985682998),(1770,1139514613868970012),(1771,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969571 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198201acb7f10e1 0x276c483406d8f2e 0x1d62050c995126a 0x1c9c5998d6f0e12) (w 0x24244e086ef0e5a 0x1f543cb41b580ba 0x1142538bcf08ba 0x428a85110082)) (q (w 0x16c0228bce836f 0x6dc3f08a710f2e 0x167c33841d78002 0x8fe2eb855e83e3) (w 0x1532127c59f0f89 0x1f142db85bd1876 0x352a131c05d120e 0x9962e785d103ae))) (q (q (w 0x246215bc029018e 0x1aea168c9210342 0x113416842d58a46 0x24a40688925056e) (w 0x24a4047855d0896 0xa4068877485a3 0x255436d8b2885b7 0x211416d829b0412)) (q (w 0x112c38288a507a6 0x373444480df1242 0xb4402e892911f2 0x23e494808f0aba) (w 0x75c168c0c705b5 0x34453880d1089a 0x7940e842df8052 0xbf643e888d05c7)))) (q (q (q (w 0x184217fc6e10c21 0x74448c43398db6 0x27e06f809e867b 0x140168c37011d) (w 0x93c2af408f814a 0xd663488120814b 0x1bd439c890b1696 0xdc638289e70806)) (q (w 0xdce37a86a514c9 0x28ec40b437d94da 0x1c1439587270592 0x192c308437f8de2) (w 0x146c090837e8703 0x26621d3c515072f 0xec61d38c151372 0x276c4e7837d1271))) (q (q (w 0x9a21bec05d0de2 0x48c3ab802b0042 0x335c1d880a4876b 0x157c2b084f30b3e) (w 0x272052c0d10252 0x7944d28c150a2a 0x21ec04ec995117a 0x13cc09480a50763)) (q (w 0x157c2b08cd70b3e 0xad448540a581a2 0x2bbc21943b79212 0xfc602e836303f6) (w 0xfce1208043179d 0x2f3c121835b1b65 0x1d1c3a980590f1e 0x3442c7812b0286))))) (q (q (q (q (w 0x220c06f802901ae 0x228c0f287c50b82 0x29448388610252 0x103e095874a87eb) (w 0x103c40083f50ba5 0x1f142e0888301be 0x29401489070252 0x14342a643f581a2)) (q (w 0x1f142de85b707ea 0x102c1b4805d120e 0x1461b802d011e 0xda4127855c86d3) (w 0x90c23e424f800a 0x1f3c1f983b50fb2 0x134c336845d0f32 0xf4c4ef43698992))) (q (q (w 0x1b2c5fa873887e7 0x90c09086250d22 0x2d7c6448b5687eb 0x1c9440b86190db6) (w 0x8741aa82a50782 0xd6c62382670412 0xdfc3668327065e 0x102c06b83f509d2)) (q (w 0x1d4c3ab844b0de2 0x34406387470f1e 0x1402e87050052 0x134c2c785670256) (w 0x48c207437f805a 0x3441bf85d31002 0x22aa1bfc029005a 0x4c00c882d07e6)))) (q (q (q (w 0x1742de85b7002e 0x213c0f0814487e7 0x78643888b30afe 0x319c02c806907e6) (w 0x4840638b0f0936 0x145428d81b7074e 0xa41bf850d098a 0x29406b80d10aca)) (q (w 0xb4002808f0252 0x308a1bfc24f186e 0x103c07783d5060e 0x16242cf85d31002) (w 0x344094855d018e 0x167c2b38397014a 0x23c094837f0aba 0x93c61b802d000a))) (q (q (w 0x8243258616849f 0xcbc1ad8c4704ce 0x268c27485f90d9a 0x24444ce86f3134a) (w 0x174c2c783f506ff 0x103c3ab87531002 0x3442b380c70256 0xa4225824f0252)) (q (w 0xb4002808f014a 0x1bec3994397986e 0x1d4c37a869706fe 0x48406389a30eae) (w 0x131428a851b036e 0x3442258029072e 0x14047824f014a 0x25c21bfcc37005a)))))) (q (q (q (q (q (w 0x13bc61281e7164e 0x15742cf8589013a 0x265445e81e506fe 0x4a4068824f10f6) (w 0x93e61b802d011e 0xdfe43a8d151271 0xdfa0d1c1a311f5 0x1a40f081a31622)) (q (w 0x126c1ad8bcf00b2 0x13242c78b0f0d9a 0x2004274878f0ba6 0x4ac20787570e8e) (w 0x15942b383f5018e 0xdfe06b802901a2 0xdc6451837111f5 0x16f45d08d1519bd))) (q (q (w 0x7841b8837d0b6e 0x126c633805900d2 0x6dc1fa80c7161e 0xdfc28684c50a2a) (w 0xa406b80d10aca 0xdfe2fc838086e3 0xa8a1c0c05d1359 0x1741ff42a380ba)) (q (w 0xe9e02e87e8872f 0xf5a1f9c05d0d1d 0x1741df43d780ba 0xffe02e8aae877f) (w 0x2b8a1ddc05d0775 0x174546441580ba 0x106602e89de882f 0x2d0a217c05d1471)))) (q (q (q (w 0x174536447380ba 0x127602e8b5688fb 0x4a252c05d15bd 0x1745b9401380ba) (w 0xc3e02e830e89a3 0x6200bc05d002d 0x17448a401980ba 0x137602e8b3689a7)) (q (w 0x3132271c05d11b1 0x17457744f180ba 0x145e02e89d08a1f 0x2c1228cc05d1605) (w 0x17418e453580ba 0xbe02e802e863b 0x32aa29bc05d18dd 0x1745e4454d80ba))) (q (q (w 0x176e02e8ce28b1b 0x34122eec05d1521 0x174502461f80ba 0x19b602e8cf08cc3) (w 0x62a338c05d1a25 0x174516418b80ba 0x1ade02e8c768d1f 0x359237ec05d15ed)) (q (w 0x174553470380ba 0x17602e82068e5f 0x1c142ae859f02f1 0x294127812906e2) (w 0xb4002870f011e 0x5d20bcc25f000e 0xd6c133820917c2 0x5ca0bac6f1064e))))) (q (q (q (q (w 0x5d43664173865e 0x34c40b988071b16 0x1d343ab870f179e 0x5d606887470f1e) (w 0x724698830904d9 0xa241bb821d0306 0xd6c36688070b22 0x1d5c38781750476)) (q (w 0x1d1c3c7800d0f02 0x135422684f701a2 0x1734631875709d2 0xb40bc85c90b96) (w 0x1ec42ad844b01ae 0x1c3c0478029081e 0x97c00380d1000a 0x97c387808f0256))) (q (q (w 0xd8c0f1841482eb 0x21dc4cc88b91276 0x5e42e6800702ea 0x68c091825f005a) (w 0x1734387808f000a 0x5d612f802d02f2 0x1a5436582e106bd 0x60e12181210c4a)) (q (w 0xb40bc85cb0ace 0x34409583b5103e 0x97c387808f0486 0x276c614417582ea) (w 0xa4c07a41c98e1e 0x7240d142078246 0x1db4103821d8486 0x16ac2d3817d0f6e)))) (q (q (q (w 0x140ba855d0b3e 0x1c3c047800701a2 0x5e42e485cb0b9a 0xed20bac25f005a) (w 0x5f40eb852f043a 0x15842cf85ab0b4e 0x34400281750abe 0x172c2e6870f011e)) (q (w 0x97c01681790b92 0x5f6588899e82eb 0x5d60bc874302e9 0x5e601481230ead) (w 0x22f41b181e3005d 0x1cfc488887b127e 0x17340ba8007000a 0x1e92103c25f005a))) (q (q (w 0x1b3407a8679073e 0xa9c2208773102a 0x1e3c3cb87990f2a 0x16c0228bcf04d6) (w 0x1b3202dc29b0012 0x1f3c3ea844100da 0x24014805b08ba 0x163c16f405b8536)) (q (w 0x1c0db805b0cd2 0x97c0478005005a 0x1c168405b8ab6 0x1dd202dc05b04be) (w 0x2f3a036c0d1018e 0x1b410ec0450082 0x13242e988010f22 0xb4003805b098a))))))) (q (q (q (q (q (q (w 0x16e014825f000a 0x2f2136c36310c5 0x1d341cf8d311b16 0x65c0cf8d710266) (w 0x13dc09380d1018e 0xadc276844d09ea 0x156c014892500b6 0x81c047802d01a2)) (q (w 0x16e12f8007000a 0x3d43b887950439 0x4b2004c0090002 0x9c5c687a10eaa) (w 0x240368003003e 0x21845208cae8007 0x318c06487dc817b 0x9c5c640c981a2))) (q (q (w 0x1e7c3f180c9003e 0xc2e889251bae 0x16c2ae85b30012 0x1c0688005011e) (w 0xc72001c25f005a 0x1bd434b864b0aa2 0x24dc45389391086 0xd8c4e981428013)) (q (w 0x160c0f5891680b7 0x16c064c85b106a 0x4b62b281e10012 0x228c48584031821) (w 0x784004812d0267 0xd6c5e7805900d2 0x126c00280070aca 0x1e3c2c786cd04be)))) (q (q (q (w 0x1d1c58784e909aa 0x344016812b0eae 0x16c099412d84be 0x1a40f080090192) (w 0x2624d8c6700b2 0x37c09681b7161e 0x1c06880050aca 0x81c06b825f005a)) (q (w 0x1464780290006 0xa4001825f01a2 0x1c7c1ca83f08193 0x21dc48689911276) (w 0x1c06486630cd2 0x81c06b825f000a 0x1a9457940c98ab6 0x4b620187390866))) (q (q (w 0x268c45e89c706c6 0x244443d8133927e 0x97c00380050192 0x5e2064c20702ea) (w 0x20044028791043a 0x131426480290ba6 0x344002802d0192 0x326001820704be)) (q (w 0x263a0bcc3471271 0xffa0cbc98d056a 0x7ec1f8843705d6 0x1bcc53a419f86c6) (w 0x24ec38f8363064e 0x21dc4868cbd1332 0x3220dbc6630cd2 0x2442064c0030252))))) (q (q (q (q (w 0x16c42d7859b0266 0x1c2c480d1182a 0x5d412f8005005a 0x4ce064855d040e) (w 0x17a40a284af0c5d 0x7942fc86f50c9a 0x229c49c892f13ea 0x7864328937126a)) (q (w 0x21d20cbcb15032d 0xedc0cb8873056a 0xa4c17d823903c2 0x142d98c8f07aa) (w 0x81c06b800701a2 0x324250855d0b3e 0xb409985150a22 0x13141d8800304be))) (q (q (w 0x5d400380d10266 0x15742c4859f040e 0x4ce12f802d0192 0x2eb20cbc2b51271) (w 0x4a409941e18dfe 0x186c44c40038006 0x4ce19386f30b66 0x32f44cc89a51276)) (q (w 0x15740018877121a 0x97c00280070192 0xbec133400382ea 0x1ac465f40c98412) (w 0xbec13387390412 0x9b449084370de6 0x274c1fb825f000e 0x87412282da843b)))) (q (q (q (w 0x37c06b825f000e 0x218c2d9855d0896 0x216a10ec25f000e 0x9164e9887103d6) (w 0x81c001821d1225 0x87612f800511f2 0x218c48f81fb0679 0xadc22682899226)) (q (w 0x1c0688005043a 0x1574103825f005a 0x7ec449421d8b66 0x67c39c42b783da) (w 0x218c15b82d18a1e 0x23e4489826d123e 0x97c0028007043a 0x174a10ec20701ae))) (q (q (w 0xfd428a847106d2 0xb42078801040e 0xa4c63185b30aba 0x97c002800701a2) (w 0xc12181230256 0x87610e8129043a 0x266449d8133036d 0x87443b890d197a)) (q (w 0x35c12f8005000e 0x1e3c5698bce8267 0x48c149812b0e8e 0x4a44e3824306c6) (w 0x23c488887b127e 0x35c00182070266 0x97c00380d1000a 0x129c4fa400382ea)))))) (q (q (q (q (q (w 0x4ce0a1814700b2 0x221c07f85650011 0x219400288fb15ca 0x305428a851b0242) (w 0x16a42d78cd71276 0x5d449f80030abe 0x97c016800701a2 0x150467b40099226)) (q (w 0x2e84004892f13ea 0x3054286818b02be 0x335c49d80d1114e 0x24d42d7859f005a) (w 0x292400288fb01fe 0x157c2d48ae5110e 0x21940ba893f0006 0x65a004c25f000e))) (q (q (w 0x13541da82390486 0x75c49b80090ba2 0x5d449f855f0b5e 0xc66b85611276) (w 0x34401680051226 0x2b9c431400984be 0x1c2af8ae50b3e 0x353c004825f000a)) (q (w 0xadc01741478006 0x2b9400483631a9e 0x7d401a41978006 0x65c4388859036f) (w 0x2412f80070aca 0x157c2cf8ae51a9e 0x4c46441978006 0x28c0af815b03af)))) (q (q (q (w 0x20fc51581ad0a8e 0x1434633840300d2 0xb40688c151146 0x97c002890d120e) (w 0x28c09182648147 0x17ac2be890108a6 0x243452088830bda 0x16bc0cb890710c2)) (q (w 0x158466b8ae50b3e 0x146a781470abe 0x97c016800701a2 0x292004c0090006) (w 0xb4004808f047e 0xc12f8007000a 0x261f387aa8007 0x93a047c7410005))) (q (q (w 0xc205808f1866 0x742001c25f02ea 0x23e4308aa11482 0xc39f8a930511) (w 0x224a051c25f000e 0x21c448389350eee 0x10405c8410814b 0x24c0e9824516fe)) (q (w 0x984288851d0ba2 0x8f43db87650f12 0x318c3b687710ede 0x183c10680c701ea) (w 0x15942ad8719177a 0x16bc016858901a2 0x167c2d485b3014a 0x1400185fd0146))))) (q (q (q (q (w 0x10ca07ac25f000e 0x355c4314147878e 0x1144052808f04c2 0x16a42d980f50ac2) (w 0x142fe80a30b3e 0x28e001825f000e 0xf1c1a682091789 0x249405140f581fe)) (q (w 0x5d619e88628147 0x323a051c7410145 0x142af855d08b2 0xc051825f01a2) (w 0x81e09180a2832f 0x87642d841910e9 0xd411ec77705f9 0x17440478261048a))) (q (q (w 0x159414d874d1bae 0x167c052802d01a2 0x1c00285fd0b52 0x11640cb820704be) (w 0x98211fc00308a2 0x362c5e1808f047a 0x174411d81d3037a 0x1ea404985110a3a)) (q (w 0x1d343b187891bae 0x29446a802d01a2 0x142fe85a90b3e 0x65c103825f000e) (w 0x784106845108b2 0x28c001823f0c02 0x3052049c0a30256 0x34401680a58252)))) (q (q (q (w 0xc05188d504be 0x2e60e980b8847b 0x74e3d587af0f16 0x1ed43c280b90611) (w 0xe0c06587810efa 0x14742e8835d03a6 0xa4c11d823d0a22 0x318c00f802309ce)) (q (w 0x1c5433b871d0d96 0x14307860b0536 0x16242d4800701a2 0x65c103825f005a) (w 0xc05180930ac2 0x8c0138c8e8047 0x34400280930ac2 0x1c4a011c0a304be))) (q (q (w 0x1d342ff867703c2 0x1d34389409381a2 0xebc38f40b981a2 0xe7c30480b90d8e) (w 0x132a049c29b0126 0x21c443288750a9a 0x241c02d89348173 0x1b4467f89388197)) (q (w 0x23c1aa805b0d9e 0x2ea20cbc0b90196 0x74e49a88b3048a 0xd8c0a08c191085) (w 0x74c0478207869a 0x16413582fb1b16 0x159c0c180b9032e 0x1c7c3668395064e)))))))) (q (q (q (q (q (q (q (w 0x143f285cf0b1e 0x181410480d70bfa 0xb446a8d731032 0x3443a687a90476) (w 0x24c106860103c2 0x157457280df01de 0x1c01185b31526 0x60e051800304be)) (q (w 0x2e2065c0cb10e1 0x5e211ec86507fe 0x32c047823d00b6 0xf84169839900b2) (w 0x1c7c36486fb06be 0x8ec16785b30bfa 0x23c103819680b7 0x74c05c835f064e))) (q (q (w 0x6f417d8d8b05a6 0x16c1ca817702f6 0x144428e85d118ae 0x35cc3d4823b0306) (w 0xb406880050e9a 0x82406b88d50bfa 0x181430081e1041a 0x2b9406f80ef0126)) (q (w 0x157412f80071526 0xc05180230b66 0x367a011c0a30256 0x16cc572871f01ae) (w 0xd8c10480f51132 0x21dc486893b178a 0x1c01186630cd2 0x1d04001825f000a)))) (q (q (q (w 0x23e45f688d68047 0x244c1fb892916f6 0x173410288f906c6 0x674489405b9226) (w 0x35c06f805b0127 0xb400380050abe 0xc01185fd04be 0x8241e4834c80b7)) (q (w 0x23e414d891304da 0x3446b989290e9a 0x116422b805b0126 0x97c0038005005a) (w 0x157c06b80230006 0x4ac3a6405b8aba 0x28e6b981230127 0x369a05cc1a31221))) (q (q (w 0x4b44d140cb8486 0x9141b184d1117a 0x2e8205cc0b9040a 0x16dc2de81e51946) (w 0x2a1c49a88a713ea 0x2e4432893f11fe 0x2e62fe825f0196 0x2e42e885cf0fc9)) (q (w 0x48c049845701a2 0x115c06884590146 0x16c0018a930aba 0x1c01680050046) (w 0x8c0f8805b84be 0x16a049c25f000a 0x28e12f802d0bae 0x27205cc09f0ac1))))) (q (q (q (q (w 0x16c419880f58252 0x17f4068803906c6 0xc049802d0b12 0x167c0518007040a) (w 0x97c002802300b6 0x2a8459380bc8073 0x17b42be85291202 0x8140fd80391a06)) (q (w 0x28400185fd000e 0x8c02d859f0146 0xde201cc25f000a 0x315c6de88bb1b76) (w 0x28600180d10bea 0xe447d837d127d 0x2842cf8023000a 0xb402d85890126))) (q (q (w 0x16e3a1803984be 0x20aa049c0231251 0x19b4051c0130032 0x22940f28a531946) (w 0x27542db85bd0afa 0x247c48c88630afa 0x266c06f8286817b 0x1f9422c855f00b6)) (q (w 0xc2ae84570ba2 0x97c068802d0b9e 0x2a4c02d8007017a 0x23e4049800304be) (w 0x128205ec25f000a 0x14440f2817508a2 0x34460a88a50a2a 0x2a8c2be89d4825b)))) (q (q (q (w 0x1bd449185f50c0e 0x19cc096819516be 0x273c2d887270782 0x102c2fe899b0e0a) (w 0x247c37885890b3e 0x218c01c80030126 0x1c016805b017a 0x97c00288f904be)) (q (w 0x2f600c88268127 0x2a4c4b882e315a9 0x97c003887b0006 0x4b602d8023132a) (w 0x115c1098c8f0ac1 0x34400287bb180a 0x24c02d80230006 0x5d612f802d0b12))) (q (q (w 0x27626285d10139 0x2740ba85b101e9 0x21ec096859f0b12 0x8c00380d1005a) (w 0x276049805b04be 0x24c0508b1110e9 0x3d612f8007013a 0x1ce437a86911aa9)) (q (w 0x31045d9412d96f6 0x101c202847d0546 0x3d42e7885b025a 0x1400388610de2) (w 0x24c2058003005a 0xe42af80d7013a 0xf4c20c40f584be 0x263c09481759166)))))) (q (q (q (q (q (w 0x241c04e80930142 0x5de02d825f000a 0x3446de812318c5 0x1bd43518a6482f3) (w 0x35240bc898f02f7 0x241c4498a3f0b86 0x36f40bf83f482f3 0x106423e898f059e)) (q (w 0x3441e989d902ff 0xf4c0bf89f68307 0x37c0c185c50a0e 0x173c459817902e2) (w 0x1bc40bb84cf0b0e 0x1c0688005120e 0x274049805b005a 0x157422c8a930abe))) (q (q (w 0x20b20bbc00304be 0x5e60098019002e 0x79458881d112d5 0x5fc58888b682ff) (w 0x274049802d0196 0x5dc07a80031526 0x32e049812904be 0x263a07ac1290125)) (q (w 0x12720bac90702ea 0x26c437a812d080e 0x4b6430887510b6 0x1aac39c840708f9) (w 0x1c9c4e781e50bda 0x2d7a0bbc7050de2 0xf040bb88b70dea 0x102c0bfc6f1139e)))) (q (q (q (w 0x3d402d8175025a 0x32c2cf85890142 0xc01c8093013a 0x97c0038005005a) (w 0x1c588890a800f 0x27406585890142 0x24c12f802d000a 0x5f40aa8924800b)) (q (w 0x144d286650006 0x30dc42f40038046 0x115c66540058006 0x1e64f855d175e) (w 0x8e43185c90b96 0x474016c73f10f5 0xffc21940238046 0xfdc62d81468073))) (q (q (w 0x16e442891306c2 0x14431855f01ca 0xee433040938046 0x91420184370866) (w 0x2764f9886510b6 0xc0118093023a 0x4a44314023800a 0xf1c0fa8ce08127)) (q (w 0x24e08b80928143 0x257c2ec40238046 0xb46a080cb9a9e 0x4ac69240f58046) (w 0x301c6a78457025b 0x51e068887b10c2 0x32c0bac0eb182d 0x3d42e485cb028e))))) (q (q (q (q (w 0x35042af40cb8046 0x16e466f40f590c6 0x21c401a8cbb0d3a 0x1ce45a28859006b) (w 0x216c43082450806 0x3d408e856510f6 0x2192065c0cb0046 0x157a07ac8fb1992)) (q (w 0x218c09588d51a4a 0x45c068887b10c2 0x3d406585d10b9e 0xc4c440238046) (w 0x1cfc67a88bc8197 0x8c06580031396 0x51e16888ec81eb 0x3d40988245005d))) (q (q (w 0x3d601180031396 0x10dc3a6812b07ed 0x21f422b81ed1ae6 0x3c407980e1180e) (w 0xc7c51488a3117a 0x3d401180cb01a2 0x23dc46a812c8197 0x32c1b3877b13da)) (q (w 0x8c09880d10006 0x32e2af85c90b96 0x237407885dd1101 0x2a4c456412d9142) (w 0xc7c51488b30212 0x4b406b8131048a 0x8c06580f50006 0x4b60e888e681eb)))) (q (q (q (w 0xc1b388ed1526 0x228a0bec131048a 0x3d42af418399ea 0x32e01180cb02fa) (w 0x3d628a85110941 0x4240beca93125d 0x79400188e11396 0x3c45498260832f)) (q (w 0x4c406b819711f6 0x30cc2af88a7126a 0x336a065c0230196 0x2b3c0a341978256) (w 0x67600188ed03f6 0xfcc35b869f04b9 0x197401f855914be 0x13544b38757010a))) (q (q (w 0x3442fe88d51526 0x194c62241a3863e 0x68a0dec6f50d2e 0x7ec15b80ef01be) (w 0xbc00189cb033a 0xb4206fc0031396 0x35c06f899503f6 0xe0206fc0031396)) (q (w 0x10dc21c81a3878a 0xffc1c0843283a7 0x74e0e9830b062a 0x237a06fc0df0abd) (w 0x157c26a8cdb0256 0xc47b88dd11aa 0x2d1415b41e181a2 0xe020f8c5cd1482))))))) (q (q (q (q (q (q (w 0xc7c21b84390796 0x157c0788893040f 0x23c2ae423d920e 0x3c4549888c811f) (w 0x17f437e808f047f 0xc7c21b8401063e 0x4c406b8109047a 0x17340f8855f047a)) (q (w 0x4245498970811f 0x7ec2af899501ae 0x37c0f0808f132a 0x32c2e685d10b9e) (w 0x37c0f083670046 0x173c2e885cd0046 0x1974231408f8196 0x27d422580df810a))) (q (q (w 0x24d4549855d125e 0x7c62be8d2683c3 0x23c00181e111c1 0x8e01180cb0b9a) (w 0x89c32c86f3197d 0x34d40728bee811f 0x35c39f899d10f6 0x32e011855f000a)) (q (w 0x316c44981eb10f9 0x26340d7889283c3 0x6be06b887101ca 0xd4c1e286df09e1) (w 0x8f611386f31a6a 0x2252127c36110e6 0x28412780e5047a 0x140d780d706c2)))) (q (q (q (w 0x2862af80cb0046 0x1ce45db869f0775 0xb2065c403063e 0x1a041c0402d82ea) (w 0x196439c86bd02eb 0x21c40fa8035063e 0x21cc43080f110b2 0x28401680050aca)) (q (w 0x5c0eb402d8046 0x215401640358032 0x672016c55f0142 0x28600189cb0e7e) (w 0x2ea435686b10c21 0x1b3c36d869f0776 0x6762018be50e72 0x17340dc812d11d9))) (q (q (w 0x112c068819d1142 0x2374078888103da 0x157c2ae80a1025b 0x8c00188f711de) (w 0x112c04740a1805a 0x173445e88b5180e 0x7ec11e898c833b 0x6720d7c367005e)) (q (w 0xd9c18f81af1452 0x1cfc45e419d81ae 0x6be1b38a290b9a 0x29040ebc0f1056d) (w 0x2d74038825c847b 0x1a04127c28504fa 0x242432c83810446 0x996200831f06ce))))) (q (q (q (q (w 0x88c3408659049d 0xd9c1dd8381112a 0x9940788401063e 0x6bc11e8439086e) (w 0x2840ce8367063e 0x1852016c023005a 0x28632c82230d02 0x2192016c02d0abd)) (q (w 0x6be016819d96aa 0x6b40c4838507b5 0x1c4412809b02b6 0x32ec0a1807900fe) (w 0x6e444388a703b6 0x7c447d892f01e2 0x24d406b892b011e 0x3052127c44b0142))) (q (q (w 0x9b6363858f1926 0xcfc6b482b10e3d 0x101436f8392850f 0xa8c547849d02ba) (w 0xe741d587a9059e 0x24e41368287072a 0x6e422688a70832 0x4ac44382610e9a)) (q (w 0x27b407880e10652 0xa4050824f0ef6 0x2384495855d0896 0x4c449b893f0006) (w 0xb401181af1866 0x1b9434f87328047 0x255c1a983bf0dbe 0xb611386f319fa)))) (q (q (q (w 0x1ce436d86ad0c25 0x2a3c46383850e6e 0xa1412883170546 0x40441280710502) (w 0x42c11386f3005a 0x8c2af41af8cb2 0x22946ea8a968047 0x8120dcc88507ee)) (q (w 0x2fa2003c70f000e 0x218c127c12b19b6 0x157c068800701d6 0x1e01185cb0b92) (w 0xd5c54a85dd1145 0x78607280d703c2 0x9b648383751529 0x9b41b0811703c1))) (q (q (w 0x143878565040a 0x21c41ba885883c3 0x15940f080eb01e2 0x1e01180070abe) (w 0x216c07880cb10b1 0x1734002870f040a 0x22d42ee88948197 0x7861b083c91a6a)) (q (w 0x3ac0f080b71211 0x1406b80cb01ca 0x1c2af85cd0e0a 0x3c410240b78046) (w 0x32e06b870f02ae 0x242448382cb1529 0x19ba0abc0eb01ae 0x3940ab83c91a6a)))))) (q (q (q (q (q (w 0x157c38780d70196 0x140118565016e 0x1dec1ab4007800e 0x11e426a8cdb11ba) (w 0x157447889cd08ae 0x2dec39c86f50d22 0xc45081e30806 0x17242e585cd01a2)) (q (w 0xccc33040b781ae 0xf241a68351074e 0xef433040cb8de2 0x55e0f18a291416) (w 0x6e20f0c3671146 0x32c0f080f1049e 0x34406b80b706ce 0x172c2e68023000e))) (q (q (w 0x14dc50e40b78b92 0x2dc2af41b98792 0x4c00c880c816f 0x14e4136c66d049f) (w 0x340c57d85ef0b6e 0x7ec54988e70afa 0x10da143c00311da 0xf341de83810cc2)) (q (w 0x32c11e82899416 0x6e211ec36701ae 0x2904144429b86ce 0x7ec14442cb86ce) (w 0x8f611e855e85a3 0x8c00380b7050e 0xa1e4e58356816f 0x157c2ae80d7025a)))) (q (q (q (w 0xc47788a103c6 0x2b3c065412d8b9a 0x78c4ff42d386ce 0xb7e1b3828905b7) (w 0x4b416981e11506 0x2dc01180070b9a 0x22041e78b3c825b 0x35c0cf88dd01e2)) (q (w 0xe3c1c087390abe 0xc47788ed0dde 0x8c05b812d047a 0xf246704007800e) (w 0x4b6003819c816f 0x33b20cfcc890939 0x8f623e81e1880e 0xf4c0cf86df06a2))) (q (q (w 0x50a169c6f10e0a 0x1354226892f010a 0x244c0958cdb0aba 0x23ec078888703b6) (w 0x238449580d705a6 0xb86453855f0006 0x113449b81a1125d 0x336c22584d508ae)) (q (w 0x27b4095855f0aba 0x172c2e482e10ef6 0x24ac01180030b9a 0xb860968131000e) (w 0xb8e36f833316bd 0x794175c129114d 0x1272184c913126a 0x1b7c171821f19e6))))) (q (q (q (q (w 0xc563788351069a 0xbac18ec40719dd 0x244c184831508fa 0xbae06b800311c2) (w 0x1cb436786ab14c9 0xc262f687050e56 0x1b3c5d084ff0e4d 0x33ac5bd89591562)) (q (w 0x229a18ac705080e 0xc241eb831507f2 0x221c16b8a490bda 0xbac47d831581e2) (w 0x8c096855f126a 0x157a175c00705c2 0x24d4175877b062a 0x8c003812d05c2))) (q (q (w 0x1b3c50140078006 0x4b607588628047 0x3ac45142e191f2 0x1d0c00342eb90b6) (w 0x1646338970862b 0x22f40f281430212 0xcc600188f70ba2 0x2f219ec64f0bc9)) (q (w 0x21ea05ec013002e 0x7c45ac4347823a 0xd1c2258365011e 0x26542af855d01ae) (w 0xc3a088f71252 0xa32047c315000e 0x10141ed428d8afa 0x16e40af818d035a)))) (q (q (q (w 0x102c052850d017a 0xd5e09488bd132a 0xd7620384050545 0x161c05e869d0e72) (w 0x7445ac80a106ae 0x7bc45e80bf1976 0x21ec44e88050252 0x265407580f1032e)) (q (w 0x1d0447b89291222 0x157c2ae80d70896 0x1c00180d1011e 0x3ac483408f862a) (w 0x21456d435790e2 0x1a7c23e43698afa 0x9de13b89bd0d86 0x146c2e889cd0439))) (q (q (w 0x1bc413b43718a2a 0x11ac1ad85f684ef 0x1b7c366827714d6 0x874169819f0bea) (w 0x2942e7858f10b6 0xf4c32e854b06e2 0x115c435874310e2 0x157454980d70896)) (q (w 0x159443187050abe 0x344002808f000e 0xdc608e899a86b7 0xd6c3a1855f01ca) (w 0x18521adc08f000e 0x112c1bac6590cfa 0x23c43982270aba 0x23a1adc35b000a))))))))) (q (q (q (q (q (q (q (q (w 0x157c072874306e2 0x323a1adc35b000e 0x328c136437181a2 0x9b62be81e514a6) (w 0xdde2e885cf0149 0x16dc2de826d1142 0x237c473857d13aa 0x344047800311da)) (q (w 0x2a8a1bcc31506b6 0xe0e1b2891f03e2 0x22ac1ccc1e50211 0x5c00980191042) (w 0xd940bf85b70b7a 0xe7616988b282ff 0x146c2e889cd02fe 0x1144205850d0a2a))) (q (q (w 0xe64446417f86ca 0xd94169439990fa 0xe7c0f888ac873f 0x5fc05285cf073a) (w 0x23c00380d70706 0xde41b2831501a2 0xd6c2fe845108ae 0x37e2be80de82ff)) (q (w 0x182a0bfc17f0abd 0x5fc2ae43798bea 0x1b7c67982e282ff 0x1bc467e835308fa) (w 0x2484567839f844e 0x102c00188df146e 0xd941cf43a7866e 0x1ce42038a34875f)))) (q (q (q (w 0x1c14422847d0d3e 0x4a445a43b191de 0xec41b283af05a6 0x5fc1d3855f01ae) (w 0x23c003840b0006 0x3c4430417f86b6 0x21ca1adca9510b2 0xebe48483a781d6)) (q (w 0xebc175845706ed 0x17045bf89b903be 0xb843a1835706b6 0x1574068808f0aca) (w 0x1e003817f0abe 0xbae37a84070e79 0xd5e2f5857d1b85 0x3c444281ef0b82))) (q (q (w 0x157c2ae88f9123e 0xc54047800702fe 0x241c1188aa0875f 0x23b411888e68763) (w 0xa34588898e876b 0x145428d89cd0773 0x1b342fa83b8877f 0x4a41df8c150b1e)) (q (w 0x146c4e6824a8773 0x305414781730a2a 0x1e84366858f1012 0x259c6e38308851f) (w 0x180419f83950772 0xc54983b5051e 0x5c406b808f0e1e 0x1d4c0cb8805017e))))) (q (q (q (q (w 0x3442ae80290256 0x4a4525855f01c2 0x1c18a83af0652 0xc2418e83d68053) (w 0x26344ad88b5017f 0xec40948a4b0052 0x1c0bf855d02e2 0xa61d78315011e)) (q (w 0xddc45181e50519 0x241c550890908ae 0x2a4c17e428f91ba 0x3c409488951126) (w 0x3440018029051e 0x5fc2af855d01ae 0x1e1d78315000e 0x270436d86590c21))) (q (q (w 0x1bbc2fe870f04c6 0x112c047800311ba 0x1c18a817f0aba 0x292c11988928053) (w 0x23b447a888082ff 0xce40cf42338006 0x1c1433e86590142 0x12c2147c8b30dde)) (q (w 0x8cc4228375072a 0x1c014832901e2 0x23c3828315075e 0x1e2af855d0896) (w 0xc22014c3d70e59 0xed4440408f87ae 0x8f611e89d88467 0x16a17ec5d7000d)))) (q (q (q (w 0x14001809d023a 0x45c431405b8e82 0x16e049805a8613 0x16c18ac3471251) (w 0x16c2d9831480b7 0x8f4452405b800e 0xce6003859f00b6 0xce408e823d10b5)) (q (w 0xbf402d80070b3e 0x2b4c253405b8126 0x305448c85150a22 0x24a407f85af0212) (w 0x1c2c4899b110a 0xc51b88df01a2 0x16c48f88a503ca 0x8f4494409385fa))) (q (q (w 0x167c45280930b66 0xd940844093800e 0xce647b899512e2 0x28fc1b283991125) (w 0x7c25483390466 0x13cc2b080d706e2 0xc60a85af09de 0x34400385890b3e)) (q (w 0x16c17e817f0126 0x24e0a388e0803f 0x3fc46183c70bb5 0x8ce63288ec828f) (w 0x32ec00b80131019 0x22840c5815b02be 0xdc6286859f0006 0x2084456815b1949)))))) (q (q (q (q (q (w 0x1e403f807118ce 0xd94084814300b2 0x159407f823306e2 0x1fe286817f0006) (w 0xe640a1805918cd 0xa1435c86148467 0xdc611386590bda 0x27245088451112a)) (q (w 0x158400d844b00e2 0x8cc06b80fb0202 0x2204449887d06ca 0x5fc2cf800300fe) (w 0x16c17e8007003e 0x265411e88b2803f 0x273433588b480ff 0xf045af86f5116e))) (q (q (w 0x79445e86f1139e 0x3334470423383f6 0x229c18e847c86ef 0x1c1437889db0e56) (w 0xebc0e9893e875f 0xdde001877b06ee 0xebe47b823d1141 0x319c23e831d1159)) (q (w 0x50c3788059139e 0xebc1b281090662 0xdc45ac43318006 0x209c03889c90afa) (w 0xc1d78365117a 0x1584225810101f6 0x128a1b8c33101ae 0x5a45af80170dba)))) (q (q (q (w 0xf0423e831d1156 0x1c9c39585ed09fe 0x4041b887050de2 0xddc205833101f6) (w 0x145428d807f0466 0x16cc2d88c150a1a 0x16242cf801f02e2 0x16c06882fd000e)) (q (w 0x1fe3a08934803f 0x7c17e8129123d 0xcc669584a88467 0x7bc3a0877b0125) (w 0x16cc001888101fe 0xdc63a088868127 0xdde2d981fb03de 0x2a1c37982270679))) (q (q (w 0x2b4c5c9433d8896 0x4cc2388939067a 0x4242f68529125e 0x167c1b2814701fe) (w 0xddc17e80930e82 0x426003805b0466 0xddc08481d306e1 0x1c2d9809306ca)) (q (w 0x24e119805b05fa 0x9ec00b82e912b1 0x426251825109fe 0xd2c0c2882b0bce) (w 0x3ec0808139027a 0xe0c10483788267 0x237c1cf83531242 0x1bd449182e30006))))) (q (q (q (q (w 0x1bc44e783c116be 0x4e60ca80070b3e 0x5a42f680710211 0x4041a581331056) (w 0x2d7c36e813901f6 0x5c439383c108fa 0x1c14378899b139e 0x237c51b89290f8e)) (q (w 0xbf4003859f0006 0x8cc00f819500b6 0x7e00f81290126 0x218202dc1151145) (w 0x3252049c01f023a 0x7bc00188dd040e 0x241c04985b31106 0x42600f80070b52))) (q (q (w 0xc08487410ef5 0x175c48341098126 0x228a099c01f000e 0x23ea09cc1e50252) (w 0xc7445141478596 0x114c2b041718252 0x16c42c480a4830b 0x112c22881b4814b)) (q (w 0x23f444180a501ea 0x23742ea81470816 0x17ac2be89010006 0x167c08489110272) (w 0x7c0998093000e 0x4cc09c8171011e 0x167c04981091222 0x7c47c801f000e)))) (q (q (q (w 0x21c408e891e803f 0x29600385a90127 0x21a2084c7411491 0x81a07ec0f901fa) (w 0x294084813386ce 0x16cc449800311da 0x16a403f80070b52 0xc5c15140a5800e)) (q (w 0x197413f8109861a 0x158401583128273 0x4ac19481970686 0x5c617e8092828f) (w 0x6d616d81db114d 0x8ce44e82df110d 0x1582165c2fd123d 0x174c279880519b6))) (q (q (w 0x1fe216dc589182a 0xb6c0a887ff028e 0xd9c14441478256 0x51e09481468627) (w 0x17443f2437181a2 0xa2409189d30e9a 0x158449a802b06ce 0x3c42d88d171426)) (q (w 0xb2c095832906e2 0x34417e88ed132a 0x162400180a502e2 0x244a052c01f000e) (w 0x5c645288850586 0xb0e0ef81f5114d 0x1c2cf856502e1 0x1e3c10d4171814a))))))) (q (q (q (q (q (q (w 0x5c63a081708597 0xcac05d82a90765 0xd143e1878d03aa 0x943ff81370686) (w 0x14740a880210056 0x416d85610a22 0x7c00380eb121e 0xb92012c0a50baa)) (q (w 0xe843cd8751049a 0xcac3108413081a 0x145428e851b0fea 0x4dc1a18bd7068a) (w 0xac00087bb0b6a 0x9448784f30042 0x218c07580d10ac2 0x1c2c4800302e2))) (q (q (w 0xc2405285d5003e 0x960f588a48003 0x248a05dcb7f1226 0x106c1f087390d2e) (w 0xabc4a380910602 0x1d8c3bf81590302 0x1b2c01586210e9a 0x345c0e18731068a)) (q (w 0x46c08880bb0746 0x158460a85150a36 0x167c2b2886301a2 0x3c405285d50b12) (w 0x1c00085b1003e 0x81c48940018612 0x221452488df110a 0x221a048c9eb0baa)))) (q (q (q (w 0x24ba0acc1fb03de 0x2420b8c9f51152 0x405281d58006 0x9360f78884840f) (w 0xb6a103c741040d 0x3d425484a10086 0x24a42cf8dc281eb 0x23c1b989228553)) (q (w 0x246415484a108e2 0x17ac2f6857d0a52 0x9342cf82071252 0x81e00380a50002) (w 0x15841a0845303b1 0x174426a8127016a 0x340444b40b581a2 0x7661038884824f))) (q (q (w 0x294103c1fb1225 0x79445242a98002 0x106c180884085b7 0x29c40248a1907d6) (w 0xac16d85d1016a 0x28bc68b83450656 0x6c40fc82a90746 0x4c406880a50b12)) (q (w 0x16c400f80f10002 0x24a205ac00703b2 0xb6e48982a98512 0x24a2172c00311bd) (w 0x16cc05a8a2f06ae 0x1c2cf800103b2 0x2192000c0a5003e 0x167c2b28859036e))))) (q (q (q (q (w 0x1c6c1a040b58baa 0x239c09480f50ab6 0x17ac2f6857d0a52 0xca42ea859f0006) (w 0x34408e80b502b2 0x294003801f0002 0x766099892e836f 0x284c3a383ab0595)) (q (w 0x156c22884531942 0x34460a851101ea 0x223207ac5af0b12 0x79c07a81d983b2) (w 0x17542cf80030246 0x47405a81590256 0x294003801f0002 0x40948741036e))) (q (q (w 0x2942ea8007028e 0x29600f800101a2 0x1e3c36686010435 0x48c3ab8747100e) (w 0x1584015839b0752 0x3c42d98a130682 0x4ac19480d1014a 0x1624001801f0002)) (q (w 0x32c4894001800e 0x2192003c929159e 0x1c002401f840a 0x244a003c8f90e7e) (w 0x14052c8f906c2 0x24a2003c743000e 0x16ac2d4859f0392 0x1e3a1800711f2)))) (q (q (q (w 0x221205accc910c5 0x45c48988a503ba 0x16a4002886305b6 0x3d600380b50b56) (w 0x10b44528bb71109 0x27b408b89130852 0xf3c18f8434828f 0xfdc4428929036f)) (q (w 0x116453489388597 0xbf649789e90caa 0x20c09b81cd1085 0x24bc17e84bf00b2) (w 0x54c23581470596 0x3442b085690896 0x3ac08b811b0222 0x16ac2d380f513da))) (q (q (w 0xc05a85a10b52 0x15942c080050002 0x232003c0070baa 0x1d0c003408388a2) (w 0x2d639f801e800f 0x1439f81b710f5 0x2a0c42c885b03ba 0x2d40948d5910ca)) (q (w 0x1c3a1811d10ca 0x24a406588f8800f 0xc4f680d71226 0x2d6098873f05ca) (w 0x32e48981ed1109 0xaa205ac0b50abd 0x16ac48980cb8196 0x27b417280b50b52)))))) (q (q (q (q (q (w 0x32a05ac1310006 0x2e82065ca830e7e 0x32c48940f58b76 0x4c400189ed05ca) (w 0x1aac34f80288197 0x2d606580b48053 0xf3c21a8a9f0a69 0xa1c46e8a831102)) (q (w 0x157c06b873f11ee 0x238445081e30806 0x273c3678b748197 0x22041e78d29086a) (w 0x167c2d485ab11ee 0x228420181e30196 0x2d400188e10252 0x33d456a40cb800e))) (q (q (w 0x60a08dc73f06ce 0x46c0dc82df1506 0x1b3208dc3670252 0x51e3ab86010f7a) (w 0x234236808316a1 0x2d408d80ca8107 0x1a444e6408d800e 0x229c56782d28237)) (q (w 0x23405a81291866 0x1a7c36041b7800e 0x13f41e0847d0212 0x1c1434187270e52) (w 0x6d410041dd8de2 0x157c54180d7110e 0x17542b281b711f6 0x2d4065808d0252)))) (q (q (q (w 0x57c0c541b7800e 0x14ec2a18ba10b76 0xa1e042865d097a 0x2a1c0a2827506e9) (w 0x11ac0da82870afe 0x15a406b844b110e 0x1dec2af855d1506 0x30cc09488a7036e)) (q (w 0x2d42ea80030aca 0x2340658001000e 0x20e2d48082836f 0xd0c1a08af9028d) (w 0x1a7c38141478ac2 0x29741e183d71272 0x14bc25982031356 0x35c0cb8145050e))) (q (q (w 0x2140cd865d028e 0x6d42358083125e 0x4a40918569114e 0x72447d812b0652) (w 0x16ac49f88870e0a 0x2340db859f0b52 0x34400080b50196 0x2a402b4007800e)) (q (w 0x5c00d408384a2 0x351a00dc0130032 0x1a046cd51053e 0x2b8443140078e86) (w 0x74c08b80248153 0x247c431891311f2 0x9600280a5000e 0x47443081290139))))) (q (q (q (q (w 0x1c0018005004a 0x2760fd81d2804b 0xb9448f891311f2 0xe2052c0030ef6) (w 0x4a44508403063a 0x23b447088dd03f6 0x74a01cc0030ef6 0xcf459740b593a6)) (q (w 0x5c424d855d0ad2 0x2d449a88a703ca 0x226c44940b58252 0x2744ca85b3056e) (w 0x2762cf856513b6 0x74038815b1049 0x221c64781430316 0x24fc2b085b301ae))) (q (q (w 0x11c449c837d067a 0x7942cf80d10ad2 0x7624d8129114e 0x1caa065c15b0315) (w 0x62e378815b88fa 0x229c0f2801d02e1 0x2d404e89350252 0x29401c80030ef6)) (q (w 0x760008007004a 0x7447d81290305 0x943bd80a50072 0x229200ec0070006) (w 0x218c4428117134e 0x29a449140258aca 0x4dc23e802106e6 0x3940e1872b0ac2)))) (q (q (q (w 0x266c37885b10b4a 0x167c43189290e0a 0x862b48047087e 0x24a40108b871335) (w 0x447c874110c6 0xb4a010c01d000e 0x1d0443d823d1732 0x74094885b10c2)) (q (w 0x12f201cc021023a 0x21ac29e865d04ee 0x16dc23886df19be 0xf4c11e821d033e) (w 0x1c14235885b03ba 0x157c2ae80d70896 0x1d0443d823d0b3e 0x4a442d85690072))) (q (q (w 0x8408e887110c2 0x740038001000a 0x208406588ac8043 0x1e402c81f10662) (w 0xe6201cc14300e2 0x50c02c80390662 0x157c06b839c8073 0x26541b2891f0252)) (q (w 0x185a04ec00311da 0x2d658f80a58c9e 0x1bc423882271246 0x112c56a89191546) (w 0x15a4023806d032a 0x1b609a80ef0aba 0x1c142388d011245 0x157a065c9291232)))))))) (q (q (q (q (q (w 0x28dc09881f100da 0xda4065406d8006 0x2b3c03640cb88d6 0x19f4477406d85ca) (w 0x27dc13688e71526 0xebc23e85b70b7a 0x228437881e5063a 0x2a4c45a40ef91ee)) (q (w 0x2944d14135915a 0x1bcc1138471163e 0x2962258b5912e2 0x11c411380b50e75) (w 0x1bc416988ad026a 0x3bc1b281f1014a 0x15742b480d70896 0x27403681290abe))) (q (q (w 0x7401087410006 0x15a2036c001000e 0x1a2c30c85f91696 0x112c55082230dde) (w 0x244400188dd0aba 0xa345a586f5093a 0x15a40f280d7063a 0x23e409488a30abe)) (q (w 0xc03688dd120e 0x1c00e80210e82 0xd941ce406d8002 0x56a04ec00311da) (w 0x40443480710106 0x15a4235809d01f6 0x1bc448f81291166 0xc47689950e0a)))) (q (q (q (w 0x197436140838b3e 0x32c2b4409d8a96 0x1d04036808305ca 0x840008007003a) (w 0x11b404f8038816b 0x7c405283390ac2 0x167c1d7836501a2 0xe656a81e50006)) (q (w 0x1c43b58c611391 0x227441384f30b4a 0x3fc07d81010ac2 0x34456a803901ae) (w 0xc2cf83af06ca 0x11440cc85608073 0xb4c43e88ad116a 0x7c43828a591476))) (q (q (w 0x27e1b2859f01a2 0x54a052c59f02ed 0x29443e88ad0b4a 0x1c1452c80d101be) (w 0x27c06b85610896 0x4ac2b483af0072 0x20c05a81290246 0x7401087410006)) (q (w 0x1b42cf8001000e 0x11b40a980b88073 0xe447c40838b4a 0x20c0478882813f) (w 0xc742b4857d1202 0x4ac45181e50bd6 0x244404f81290246 0x1b42cf8039120e))))) (q (q (q (w 0x7401080d10e82 0x1a4a00ec0070002 0x1c04940218056 0x1b3430087d28073) (w 0x15a401587170b46 0xd045a2855f0ac2 0x265406b806d9426 0x4a44e982890402)) (q (w 0x24d41b3891f0652 0xc476894d0aca 0xd0c0a380208127 0x247a010c5610abe) (w 0x126c4c9409f800e 0x35c07e802100e2 0x2964a685650402 0x135436687010f55))) (w 0x2d623b85f51932 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,477438741481971797),(1,57180443811881),(2,756688307261988949),(3,477438741616189525),(4,122105418783589787358388268),(5,127557242003632),(6,1805979735667294212),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155915292),(14,477438740945084468),(15,684615317376630808),(16,2515229262422585609215516199763974),(17,1112492474403037332),(18,8302025708656042360860),(20,1139542112129917085),(22,623990997887383082222459494548),(23,106115221594272),(26,981897982156111924),(28,8264825950446335746133),(36,454899300049461268),(45,810734798036697113),(46,1139545958608519357),(47,1139544860908855453),(54,170158797678757462842222111728580686135316),(63,123158188236896),(64,62871559003799853940744334),(65,17614157423670534124192275966462148614),(70,9335092943325162299445),(71,9335065932171148787869),(72,8301723919100282208284),(73,37221487353121727088890308606120427573),(78,1071980419862626473),(79,8264618783762824208438),(80,125907236135081),(81,981897982155735094),(82,167633508935666675346373537533005941874009210450231302),(84,702645110458204181),(89,9335083946571133788180),(90,37272796646764967033730987257555438633460447985708),(91,1139516820744904864),(93,68010194884569210716340254),(94,1135026966690889852),(95,9335065932170209255581),(100,797227850733527078),(103,68726054150194),(104,67),(105,70126110225837986101665990),(111,1013420430231675033),(122,76472712479359561232523328),(130,98966516727957),(132,12483698857),(133,1031423831812808851),(141,1076417492459233350),(144,4058752127206894788649),(147,137449423290396),(150,684593876228808725),(153,869287647553757337),(156,7416428880081804624008),(163,20605082688318704264678306106969309190),(168,12839492374438441771036),(169,2150158273491421285300415744196626),(170,495452590638030889),(171,9334921797191528079513),(172,1013398437112578076),(176,1126020867819806867),(185,53880029634598),(186,130307497402559),(188,1035947774888738918),(189,16980435151),(190,7379562376143787696192),(191,725163659088871452),(194,46734143291397),(197,1139548159443640494),(205,990897479460094016),(206,105563317526592),(208,139103590490308),(209,106115691421877),(212,33551602609416438540681262),(213,1013397337668722830),(215,623990997887383082222459494464),(220,1139516820946329769),(222,15503769769),(223,7121289988698641997972),(227,58337349301477045922070652),(231,90713400713236),(232,123708548317337),(233,869295895300350112),(234,557119262928336010503245971484),(235,58336611337101117405700117),(236,60452526700888430414921756),(238,139101979713705),(240,1433759),(243,1013430875927609497),(249,123709823361169),(256,67707741933638032379027604),(258,869278299288141848),(259,1013398437112578102),(268,14905203422929881440260),(269,10773348923201055662084),(280,1139534414273028249),(281,51082871951987997015261212),(286,139102986346655),(287,60452046819796601719398421),(290,869283245211238424),(293,10847144907794660253702),(294,1013398437112496156),(295,8043708269822064246824),(304,7083982109455409184792),(305,76473634699425669758844980),(306,58337718263382866656002100),(324,1139516820946231456),(325,876597),(326,8301940149613870915732),(327,76473007708325134287503390),(328,14832672853),(329,468396903785209861),(330,1769972931565568044),(333,1139516820744904857),(336,119989023840511190087385094),(337,12483674284),(345,382836208453361669),(346,15504023718),(347,869283249036984348),(351,1139511872942645421),(353,1013398437381013534),(360,9335065917328412975257),(362,1062977069368598727),(363,9335047902374241239068),(364,14351958738801187143684),(365,6789163015431392854070),(366,201218077605927),(368,810731501515096085),(369,1139516270989172894),(370,756661917842055222),(373,137454457053343),(375,118210990121095),(383,9261364533069216522436),(386,68723436593188),(391,106115355779217),(393,1139516819939524761),(394,138548666662999),(396,1787965339640995844),(398,11745362079),(419,1134990677303287863),(422,846777897163456660),(428,8818012098223959105577),(429,810733705034899477),(430,12819202207),(436,1013420430365892761),(441,16980435119),(442,1139536612960837796),(444,468430992873914404),(447,1099008066954502340),(448,12953575596),(454,139104597156028),(455,139103590424749),(456,16510312603),(459,106115691282591),(466,562985691106394148),(467,8412399899736201928725),(475,810739199237718068),(477,106115557081245),(488,7084401004151520624668),(489,16980025517),(491,139100905914525),(498,14610298723676822274079),(504,8301904131263621701780),(505,9298230997419579277484),(506,468430990793433129),(507,106115690315806),(511,106115557138606),(522,9335083931726922555552),(523,9298230997419579539660),(527,1035941177416278183),(529,3837386668332997222408),(535,105015844151461),(541,14497276051),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(551,4612154448320548937801),(557,25390246441303524251942918),(561,8560302678878136598664),(563,112163609419908),(564,125358017388676),(569,139101174472878),(573,12027664488512367419398),(574,139100905971886),(576,1044962122311262409),(585,963883583378350214),(586,1035941177416278150),(587,1035945575462789254),(588,1035945575865442438),(590,135251608567967),(593,120960977617050),(594,7121298997548305088657),(600,90713736257586),(603,139103590383803),(611,1071986467646464175),(614,1031448023216103557),(616,76472970675218802156044448),(617,139102650802335),(618,15053020595190753755202),(620,112709740839044),(622,135255903707313),(623,113809252466820),(625,1139548157161939118),(626,120406322233476),(632,16510361772),(637,70126110225834137407889544),(647,7121303501147932459156),(649,468430992672694351),(651,1139545958608470197),(652,869295895300268177),(661,262474724200294771623815618598),(663,123314344747336099095494722),(666,12953534641),(667,139101174489269),(678,15503728817),(694,14497276102),(697,123709488226505),(710,8043748802220925706372),(726,85770296369245),(763,56631627399206),(765,15436906723),(774,972885833756647557),(778,1062977070777794724),(783,9335178535359059845294),(788,1076488417469587590),(792,1071984270166769830),(816,106115355779241),(824,1013429776952729733),(826,139102986404013),(829,1639378441399271468),(836,69823362194540772434575496),(839,981897982156251301),(841,247613700187371261035693522948),(875,139104060145843),(894,8301904129064263073949),(918,139104060407996),(919,1040433780048076967),(924,1949886),(931,1751936540138848260),(932,53332018438164),(933,1769950938648330244),(934,1787965337157812228),(935,869298094524981415),(936,1751958533056086060),(937,1823994134176776196),(939,1842008532686258180),(957,833250047998459944),(969,3252517),(972,3350821),(977,1139533865791815776),(980,1783483730447679532),(981,1819512527466643500),(983,32038895664264827462058000),(987,14352044320389790793794),(994,990890882390327348),(1008,14942340130748496445506),(1010,14610298737421724516418),(1025,1139538264174731440),(1037,1026900988382969956),(1040,900800198816596040),(1041,80273342496852),(1042,864771401797632064),(1043,1134987379439861884),(1044,963850593599782998),(1045,80273342496822),(1046,1035908187637710950),(1047,684627416702812184),(1054,756683907134595081),(1058,139105000005820),(1059,981897982155816976),(1070,139101979811997),(1075,127007351972033),(1076,1008886589873487968),(1087,60480052568102),(1103,6913040391),(1109,711649014467035166),(1117,468429893161099341),(1120,1040432680737775752),(1123,8449455565305607004329),(1125,1108012515215138985),(1126,59380540940324),(1127,1135034664748851407),(1129,3726625152843020312601),(1131,76473671809121789301661864),(1133,5704917069),(1137,71637415128356456089854150),(1174,1134992872366907445),(1182,1139536613766406320),(1184,119860593524820),(1185,125357748199465),(1187,2150098844208105591415719610859524),(1192,7969961827025531486340),(1193,626466878999079603339101806748),(1196,14027448510),(1197,9335079443514820132892),(1198,1071984270032773325),(1200,32989040254996),(1207,53882311630898),(1220,138549740183592),(1232,123709823377553),(1236,56631157776457),(1239,382838957366747161),(1240,139102986346669),(1241,118761685926086),(1242,468430992672546863),(1243,1949907),(1244,16980418780),(1245,14497276114),(1247,270245118056046617),(1248,1067452076055625780),(1249,130300450209876),(1250,1139546511787262172),(1251,9297884160865784561694),(1254,495453140528439366),(1255,139104597278908),(1258,123709823844553),(1260,139102986404021),(1261,139102986444981),(1262,1031430430090764457),(1264,977365238222061640),(1265,977365238222078024),(1266,7933005266489204342919),(1267,137455463833759),(1269,833250047998476328),(1270,833201119059836952),(1272,8781695141207319584934),(1275,139104597409980),(1277,126459138875433),(1278,1026943867390058592),(1283,6825997952931338715164),(1284,106115691282516),(1285,869298094524932256),(1286,972895730502058119),(1288,8006589573650897764380),(1289,30240126828564),(1290,139103590645948),(1291,139104663273524),(1294,869299194305118377),(1295,968384434159108228),(1296,129757942775983),(1297,1139538264442929327),(1298,135254628827351),(1299,1139548159443738805),(1300,869295894964723865),(1301,123708011438222),(1303,46733808017437),(1304,1139548159443640477),(1305,7896039713597162946600),(1309,139105000005852),(1310,139101979771037),(1312,6641553030194527731764),(1313,7895931627206777421888),(1314,8560158546095726952584),(1315,184665178586120209),(1316,725165861937872960),(1318,126457260343401),(1319,1139531666702352538),(1320,1139534415280079053),(1321,1013428677374107801),(1322,968373436022988947),(1323,9335097462319832473764),(1324,1139548159779184797),(1325,1071984268623323333),(1327,7416460413525734768776),(1328,9334921797191997825177),(1330,16980558062),(1331,900803498021822473),(1332,17614360265099242864697709635766894596),(1335,32989040255012),(1337,1139531116677685405),(1339,34088551882790),(1340,9335065917328211706009),(1341,73753182904656193364131925),(1343,76473634987712128990462130),(1344,50583239565341),(1345,53332018634781),(1346,3726625148993387438100),(1347,8412616123095850721344),(1348,8781695134059420057773),(1349,130857454665901),(1351,16845750444),(1353,55531511914569),(1354,810733700538114069),(1356,8412616103304641421340),(1357,869298093920936096),(1358,73752924434039987816964244),(1360,8412616116498780954676),(1361,1026930671908069430),(1362,81919790981188),(1364,382836208453320729),(1365,4058752127206357917734),(1366,137455464202303),(1368,990912328638914717),(1369,7379400237759766667285),(1370,9002839869819446468756),(1371,382835108740366361),(1372,1837536825003573292),(1373,463926292795432998),(1374,9297861642867714990100),(1375,463926291520200745),(1376,13221199957),(1377,139104731644094),(1378,86867257507865),(1379,238708374114467845),(1380,76468284715774289694335017),(1381,382838957232504861),(1382,3800484172986658922532),(1383,9999974485),(1384,8412616123096320614464),(1387,1837535725022380082),(1388,7084252354570109820981),(1389,8302007721203017785480),(1390,130857454641328),(1394,68725181227028),(1396,8523413684433733386406),(1397,1040451924943102153),(1398,55531042054164),(1401,869298644079460476),(1402,73752887558569537844977832),(1404,454892702778163205),(1405,9335065929974206242976),(1406,1139548161053663293),(1407,123709555335328),(1408,4381495706021704250514752201236624),(1411,9261364506677715837076),(1413,846777897163235461),(1414,126457259827241),(1416,2072807),(1417,896273505820680200),(1419,9335178535360132718612),(1420,1062977069301235887),(1421,1071983718196297894),(1422,1022420481855627428),(1424,1126035159524974767),(1425,1067476821242126496),(1426,1071982620496699568),(1427,3837283095438514528273),(1429,8449437547608159715461),(1434,7933005276386621071508),(1436,139101979844796),(1437,130618134431408136),(1438,1139544861244358813),(1439,85772108734599),(1440,968380035106078879),(1442,68725181423645),(1443,1135011022027219100),(1444,9076870068535266418886),(1446,16510337196),(1447,105565196656692),(1449,9261364533069014925476),(1452,9298185943824139460677),(1453,129757943226544),(1454,129757875667113),(1455,1139545958541377694),(1456,125357748199508),(1457,123709823844559),(1458,1026930678283706420),(1459,1135032463845720169),(1460,1040457420756091049),(1462,454896551270432809),(1463,869295894964854944),(1464,9002857885867424759941),(1467,436895895045480456),(1469,16980558014),(1470,125359158239364),(1472,1049465172316979241),(1473,3837386668333064380454),(1474,12885925942),(1475,50583239368729),(1479,609136020532996765652872659078),(1480,53332421550148),(1482,16980304062),(1485,1139544860908814523),(1486,139102650900639),(1487,4058752127208774099017),(1488,981897982156210240),(1489,3837377677628564643848),(1491,14831755284),(1493,4058752127208975425609),(1496,8412530502476195242009),(1498,139104127295679),(1499,869298093987979421),(1500,9335020885181033152542),(1501,37480722203628425615786028),(1504,16980435159),(1507,1139542110049312935),(1509,3837386676580274069545),(1510,7121289985949593681950),(1511,722988418703555085364703068164),(1512,247725470584791078),(1513,1026940575633997924),(1517,57181517660167),(1518,468430992873758767),(1519,15503909065),(1522,1107991623957209245),(1523,486445941273698340),(1528,16778977470),(1529,16912228436),(1531,1139544859096899772),(1533,127558852673712),(1534,486445941273698372),(1537,139104060186805),(1543,8302030241949530955840),(1544,1892542),(1545,127008761372873),(1547,138550545489972),(1548,123709554892945),(1549,37782769240639187515318308),(1550,328785314934104084),(1551,3837359656632179695633),(1552,9335119979764321132676),(1555,14698602694),(1557,1134993975837909017),(1558,12885696596),(1560,563005484866117705),(1561,16913006689),(1562,9298285048309339881502),(1564,58830852235332),(1565,16980558031),(1566,139104597016749),(1567,1139544860976062652),(1569,269902968788186869195566759980),(1571,14905446628855839596585),(1573,981902380337037398),(1576,3837377671030823256069),(1577,3837386668332527419400),(1578,1108016364714123462),(1579,463926292258414633),(1580,127007351972016),(1582,591805464962424588981524570308),(1588,135251675676831),(1590,463904850171043881),(1592,9261364504478491115668),(1593,1556591),(1594,1071984270166999238),(1596,135254360342599),(1597,869298094524858513),(1598,70125667467949770584162437),(1601,127558852591782),(1602,887308094182588581),(1603,137455463809199),(1604,137455463686303),(1606,963857187447693337),(1608,68725181227033),(1610,105565196886068),(1611,574473697957081921931403395206),(1613,896273505820680260),(1614,130305551278212),(1616,1886474563802689492889026859040774),(1617,1013428677307343008),(1620,1013416031648350367),(1622,3837377677628094857224),(1624,16846094551),(1625,1044961021591658672),(1626,1067410293070250052),(1627,14430126278),(1628,7785431306752970793092),(1629,123708816752797),(1632,118761685328007),(1633,14831755332),(1634,9003056068993060610221),(1635,9003074085041173471396),(1636,50583239565337),(1639,1062977070509400240),(1640,454914145604149268),(1642,123709488177312),(1643,52232909922324),(1644,252563344724350999821138575364),(1645,15089819494550180372486),(1646,46733808017433),(1647,981897982155882520),(1650,123709823836361),(1651,436895897662758937),(1652,1139534415481462938),(1653,1728702),(1654,1556655),(1660,123709823385745),(1661,1013428677307007121),(1664,2048231),(1665,1013430876934512793),(1667,120411020517574),(1668,123709488251033),(1669,9335097462319832539309),(1670,126459138875446),(1672,1695934),(1675,382841706011574301),(1676,382841706145816605),(1678,1076417492459208774),(1679,8043649699386536173714),(1680,8301904132363334844569),(1681,9298059812248247607377),(1686,9334921797191528063129),(1687,3837377684775725768740),(1689,247607956756593339174915981316),(1690,8449478083853298245780),(1691,1013430876397641885),(1692,3726535066004918345748),(1693,604184865318429934081275101316),(1694,67076786413621),(1697,139104194715838),(1698,16980303935),(1699,16980435134),(1700,1008926177124515936),(1702,9002961468658854166676),(1703,68725986992148),(1705,16980492503),(1708,869299741644218392),(1709,702645108310474773),(1710,76473561164705936614850716),(1711,454892702778335252),(1712,85765463941141),(1715,7969961801733610045575),(1717,1076475223330054278),(1718,2028486098790218399601680219283477),(1723,65289521431600288649969817),(1725,9076870067985174806567),(1727,98961885397017),(1729,3837251556495415607313),(1734,137454927143102),(1735,108308070047764),(1737,137454927274174),(1738,604186074354943536044875022504),(1744,1139540463197888669),(1750,212949263467218831024366600196),(1752,454910296507981849),(1755,34088820334630),(1757,3837377684775725506565),(1760,851216067862069280),(1762,15504023750),(1770,1139514613868970012),(1771,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969571 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e61d08215067d 0x2e405a808d131d 0x336c194846b08ae 0x2364a680f30ea6) (w 0x112c046828f1319 0x2364ca800311da 0x2e42fa88bb0169 0x54466c87a30652)) (q (w 0x126c046855d0b3e 0x1d4c1948d17132a 0x253466d87ff01e6 0x9cc641898e811b) (w 0x259c0a2847104f2 0x159406b808d0afe 0x5fc235800311da 0x2b5a046c3291a2e))) (q (q (w 0xac238858b0eae 0x284c0a3802102a6 0x294046855f0ac2 0x48c68b889302fe) (w 0x1d0404f83290252 0xe40498569008e 0x4001894d11da 0x2ea01cc01d000e)) (q (w 0x167c2b28863022e 0x7401c812d0abe 0x5743308434811b 0x20c2af40938776) (w 0x21641ad8b450042 0x15a40d6831d0126 0x48c42d82451ab2 0x4ac06888650252)))) (q (q (q (w 0x4046811d0652 0x1400e8337000e 0x86096801c800b 0x16453486891245) (w 0xd1448c81370056 0xe8c2d280830386 0x11ac0688565004a 0x13cc2cf8569008e)) (q (w 0x4442b0844b0abe 0x1401c802110c6 0x12010c001003a 0x170405f40258e82) (w 0x77c012887b0107 0xe41948d1710b2 0x74002812910b6 0x752002c021023a))) (q (q (w 0xe4002801d01e2 0x64c2df80168043 0xa8c18782bd015a 0xeec0ae815f086a) (w 0xc740d687390a4a 0x228444084031456 0x5640ec402591c2 0x54c6b680ce811b)) (q (w 0x11b46eb855d1526 0x15a4012828d011a 0xca4095874d0252 0x34400080030042) (w 0x56407980e101ae 0xe4002801d01e2 0xb5c1b9808e8043 0x564099893f1272))))) (q (q (q (q (w 0xa3404684710466 0x24409480250ad2 0x35c07881590042 0x7400380010006) (w 0x752010c0050072 0x1401c801d168a 0x94194806c804b 0x34400e80070002)) (q (w 0x81c16d40258042 0x1b600189eb11be 0xac15681471a65 0x284c1a0855f0ac2) (w 0x1b4194812b0246 0x740018021004a 0x8600280d10072 0x273c317825307ad))) (q (q (w 0x1704377864f0bf2 0x1b4c30f40258dea 0x194c34b88cb18ea 0x11c449186f51a8e) (w 0x221448c87050b82 0xa34078846b1252 0x1d0400188df049a 0x2202036c0f101ae)) (q (w 0x23647b88a10106 0x25c423881bd1345 0x22b2047c28d08d6 0x351a048c5c1017e) (w 0xf5c151818d0716 0x1eac1f18a768127 0x19d4049409f8496 0x2e404f82cf07ae)))) (q (q (q (w 0x20c45b8025116a 0x24423885c10652 0x1e743a9846b011e 0x34402380f30e96) (w 0x1d04046828d01c2 0x4a40bf80d70006 0x8401c856900da 0x1c00e80f10002)) (q (w 0x11c40934083800a 0x20c44e888d0e0a 0x4a40bf808d051a 0xc06b80f100da) (w 0x8400085690e82 0x1c00e8039000a 0x2cc06f8a98800f 0x112c2af859f113a))) (q (q (w 0x2122036c1ef0ac2 0xf9420d830101be 0x1d3434980490f56 0x32840a9802b0ea6) (w 0x1694196832b068a 0x237c0368d170746 0x34400181b103f2 0x157c3a080470262)) (q (w 0x93a036c5610896 0x5c0514083802e 0x23e0f38918811b 0x248a048c55f0b3e) (w 0x24a44428aa3004a 0x11ac048849b08e2 0x54c04740258ac2 0x9468b85a5065a)))))) (q (q (q (q (q (w 0x1d04068806d05ca 0xe400280010ad2 0x1c2b0855f0b3e 0x34ca002c01d0042) (w 0x51c012c02b0742 0xca40918a130682 0x1c2af8561000a 0x842b480470e82)) (q (w 0x4001801d01a2 0xf245838a268003 0x198414240058de2 0x1e11389dd0cb6) (w 0x76128807104f5 0x1d5a010c6590d79 0x17b201cc0db01d2 0x1bbc17f406d8a7a))) (q (q (w 0x23e51d86590cfa 0x24bc4b88d2d1119 0x24e49280008123 0x15844cc80d71539) (w 0x1bcc4cc409f9872 0x21da04fcc39013e 0x74c0fd80a3823a 0x1d0439f893b1322)) (q (w 0x4486800311e6 0x37c05140a58126 0x2e7c04f896d0896 0x3404366899f064e) (w 0x199433487431322 0x24c00188f30cce 0x243405289a50e0a 0xa6c051409f8002)))) (q (q (q (w 0x2944d2809f1276 0x4486800311e6 0xd94051409f8126 0x243400188f3013e) (w 0x414580930002 0xe34d862c8003 0x1c9418686a10d81 0x1964309409388fa)) (q (w 0x1a2c151409f8cfa 0x29652b82a28147 0x2b606f81dd08d1 0x11f44638b1d0149) (w 0x296140828505ce 0x2ce11380850cb6 0x2d603c8071104d 0x1352052c2270149))) (q (q (w 0xec64e40bb8072 0x127201dc6170c26 0x14f404940bf98d2 0x1e403884488127) (w 0x42c32c80a5013e 0xc3459240a5844e 0x117c30a40cb8d3e 0x2c7401d40cf8cfe)) (q (w 0x1a7c1f940ef9a6a 0x20fa07ec3bb0796 0x120c00b410b80ce 0x16dc2de80348223) (w 0x1b3c36d8616822f 0x4ce173825c824f 0x1b1209ac6010ac1 0x1a0436241478a86))))) (q (q (q (q (w 0x54e1dd8a0a82a3 0x56e0f683bb0871 0x10da0a9c1ed02a5 0x7b40a984010616) (w 0x1a4c015856082a7 0xe8410d415d8686 0x2ada0b8c3410686 0x960758341004a)) (q (w 0x27a004c3e30011 0x5de3778a3b0dc2 0xf0c1eb81091631 0x14f42a2868e82ff) (w 0x5dc4a9808f0e0e 0x170c07a408f9476 0x60e2998b2681eb 0x6362fa82110c11))) (q (q (w 0x13720cac38f0701 0x16dc04141978d62 0x67e0f588a08333 0x2ce20dacbf71a8d) (w 0xf46428467079a 0x19f432586110c26 0x18c201ec5f90dde 0x2ed435e41b785ce)) (q (w 0x6f62a686971a8e 0x8bc0e4cb3908cd 0x76634886bc83ab 0x79e1c7838116f5) (w 0x431a81bd10e9 0x1a3c29d86c483e3 0x1844383853508be 0x19144c642038c26)))) (q (q (q (w 0x1984141420791da 0x12dc37082028437 0x80e33e86ef108a 0x350a10ec6350379) (w 0x14d451042338d4a 0x19f442283bd08e6 0x916382863513f6 0x225c0fd8a83131d)) (q (w 0x23c41b381530512 0x40f8821d048a 0x242432288dc83e3 0x87412288f08497) (w 0xd9c0dc890a848b 0x7c400f8245043a 0x75200fc0010e1e 0xf430986110792))) (q (q (w 0x23bc37785f90cfa 0x184201ec635149a 0x27c33e82290392 0x5720e4c6ef0bf2) (w 0x48e19480f10246 0x576435820310e5 0x756473820311dd 0x28546ae84fd0d89)) (q (w 0x73a0f8c6ef0cfa 0x994490828501e2 0x25a444a8537010a 0x10e421881fb03e2) (w 0x7541b3831f14c2 0x18dc000863502ba 0x57600f80010c7e 0x1af20eaca0710b1))))))) (q (q (q (q (q (q (w 0x19f40f8c21b05e2 0x2254330808508e6 0xef438788810122 0x19f44c64091879e) (w 0x86c178809d0d7a 0xca4565421b810a 0xe544f681d5049b 0x431f815d079e)) (q (w 0x198451141d5803e 0xef442f887308e6 0x94651188ee849f 0x2a0c10d82d112cd) (w 0x18fc31a853504a2 0xef423980010c6e 0x5740ea824f0122 0x431b863f0c6a))) (q (q (w 0x19840f84091803e 0x1dec4e0808508e6 0x244480886111ba 0x5741e483bd0e1e) (w 0x431b863f0c6a 0x1b8453d4091803e 0x19f450a88450b3e 0x18f4000415d8dde)) (q (w 0x6f200fc01f0122 0xe0411940918ca2 0x80a0eac473079a 0x152c49e41f18cae) (w 0x24640f889208407 0x18fc12f82448437 0x6c421a42338002 0x4c00b8820848b)))) (q (q (q (w 0x6f4485424f8032 0x2464048892284a3 0x431b811d04cb 0x9b408e821a84db) (w 0x6e61b081b88437 0x9b650986030ac1 0x7a10dc21b003d 0x26bc4844273823a)) (q (w 0x18dc31a825084eb 0x9444d7826484a3 0x241a128c0010c6e 0x240444187490196) (w 0x94413a89af11ba 0xf241e78a9508e6 0x288c4904265872a 0x94413288df0cc2))) (q (q (w 0x8cc000863508e6 0x86c1e483bd072a 0x1a6c239401f803e 0x248c33e81c90d7a) (w 0x14d20e4c31f1242 0x89c077421b896e 0x18d40e440ef86c2 0x190c01e863d04e6)) (q (w 0x400f849b0c92 0x1c1c34c8ba0803f 0xae459c88450d7a 0x184c6ca86110582) (w 0x24e4377867d0bf2 0x97c322863f126e 0x9b4000403d8c6a 0x5fe0bf80f48393))))) (q (q (q (q (w 0x5fc119ca81110d 0x66c33e88450b3e 0x2c4449c8637126e 0x238447d86350e1e) (w 0x7c0008705007a 0x18dc6808938807b 0x5fe00f80010e0a 0x1bd4151872f0005)) (q (w 0x1a6c29d86ba8337 0x12dc38382a31742 0x6da128c67d108a 0x1a6c35d86bd0956) (w 0x184422f825108fa 0x24bc49c85f91a16 0x1bc431a86490c7e 0x12d409c41b78cfa))) (q (q (w 0x24bc35e86c5178e 0x11f41e0863d061a 0x1b842fc88451272 0x238411383750c26) (w 0x5fc49b867d036e 0x1bc400f80010c6a 0x1a14151401f807a 0x1b440b1859c807b)) (q (w 0xb9c35e41398daa 0x6de31d8be682ff 0xf5a0bfc2f102fd 0x1bbc38289f71912) (w 0xae430942518cfa 0xf0c5af42659b2a 0x331a136c88504a2 0x1c2405142738c96)))) (q (q (q (w 0x28e1eb872b0e5a 0x28a13ac38507b1 0x82c19f40a38b82 0x9e62bb8aea84ef) (w 0x2832067c657019d 0x1bbc04f42878af6 0xa2631f8422813f 0x74a003c361000d)) (q (w 0xd9405941d386c2 0x54e1b381528167 0x2920abc36702ad 0x1bbc05140a586ca) (w 0x98e13189108147 0x2e0a077c6f301dd 0x100c5f2428b848e 0x63631d818c851b))) (q (q (w 0x6ba147c2111599 0xd9401641af86ca 0xa6e31c8baa805b 0x3f2052c6ef0149) (w 0x2940d740fd879e 0xa7e2288ac8835f 0xf2016c0a50059 0xf5c395872d0e12)) (q (w 0x14ec35086c2814b 0xab603381368553 0xf8463641cb8396 0x1aec34d847c857b) (w 0x8bc23385451672 0x192c2fc82730c22 0x37a139c67d0de2 0x6b2056c0ad0c1a)))))) (q (q (q (q (q (w 0xb5424c41ad82be 0x196c56d854b0cfa 0xd9405980ac8583 0x2ce17682b4815b) (w 0x195c35e82e90e71 0x211423e869f0cfa 0x2acc43542cb8e0a 0xb560ef85ec85a7)) (q (w 0x240216bc0f11109 0x225a16dc88d01e2 0xb9648582df81e2 0x1342178c0f11129) (w 0x225a17ec1fb06c6 0x239a17fc87501ca 0x18dc47843019286 0x263a184c9fb11de))) (q (q (w 0x23ba18ec8ed0c7e 0xc064a183010c86 0xc9e0008b110611 0x431a826516b5) (w 0xc9c2fc867d0dde 0x28ec36c80028657 0x157423e859f02fe 0x17e4308844b02ba)) (q (w 0x18d4195867d0dde 0xc720aec3270002 0x7c000815d0e86 0x5e431f808282bb) (w 0x1aec2db85bd0d3a 0x18d4526854b1372 0xb2c139417f8cfa 0xc9c000817f0656)))) (q (q (q (w 0x2a240cd415d82ba 0x1b84680417f8212 0x242431b890a8337 0xc764fe898e84e7) (w 0x2c4400f80010e86 0x3ac1188874864f 0x248c4b581c905ca 0x72600086430c6e)) (q (w 0x152c4ad82d51129 0x18f409589690246 0x17540e489971242 0x2c4413980d1064e) (w 0x4a449041238002 0x9cc09181c9116a 0x48e19380011622 0x7262ae859f1371))) (q (q (w 0x29bc13642318246 0x82436d89f7072a 0x8c422583750c22 0x102c00086351506) (w 0x48c33e86ef02ba 0x12c404f4231803e 0x94468b889284db 0xca41ca826d0db6)) (q (w 0x1bbc118891f13ee 0x7c0ae81230cfa 0x2d7c1c28b7a84a3 0xca41ca826d0db6) (w 0x944118891f13ee 0x1bbc0ae801f0816 0x241a118c1230cfa 0x7c11882518e86))))) (q (q (q (q (w 0x1bbc3828b168463 0x1b6c61d42e58cfa 0x16f41ca826d02f2 0x26e44fb83290b6e) (w 0x9b633e86ef1246 0xda404281110581 0x3c41ad82db1422 0x16dc2de85c105ca)) (q (w 0x1594136863d1372 0x2c44091815d0002 0x45a088c2310baa 0xc34051808f0d3a) (w 0x24042a582030d76 0x8c4088890b0c7a 0x18d4091867d1622 0x57400f840b0002))) (q (q (w 0x21cc31b8874803f 0xdd422581c8811f 0x574193801f044e 0x11f45cd82a28147) (w 0x18dc4b541118de2 0x18f44cb41238c86 0x22aa091c12312d2 0x47468641c98032)) (q (w 0x4588808f811e 0x2b62be80ac8463 0x8c40568b110245 0x28c00f815d0002) (w 0x640098448815b 0x1b844228093002e 0x5dc04f85b70b7a 0x7c05180ad044e)))) (q (q (q (w 0x1b4c395401f82ba 0x85c4a340938dc2 0x1c9a024c049068a 0x16f44a0409f8e0e) (w 0x19441c40a38b6e 0x2b617482a280cb 0x5761cd83a90f55 0x620bbc2c3110d)) (q (w 0x474562416182c2 0x18cc2928056842f 0x3b43a94231891e 0x2db206ec15d01ba) (w 0x7540da40ed8652 0x6d6676847282bb 0x7561b3808514bd 0x9b618f83670861))) (q (q (w 0x10c2160c2091199 0xd3a161c31f06c2 0x17216dc361043e 0x1b02193c3cd0702) (w 0x187a195c6850576 0x2db2196c705080e 0xcc6194818d15fa 0x2aea19cc7071475)) (q (w 0x1154305433d8486 0x34421a1c6470426 0x100439c43578806 0xdce071896086e3) (w 0xdc21bac5450bcd 0x1b941a743718d4e 0xf241b08a27044e 0xdf619e891a86ef)))))))) (q (q (q (q (q (q (q (w 0x246c1c1c129115d 0xdf44bc8d470806 0x26a21bec01f11d2 0x25e40ab88af0b9a) (w 0x21b20aec01f02ba 0xdf40ae8399823a 0x246c00f87431262 0x1a44532415d803e)) (q (w 0x194c0de439b8536 0x574367839b12f2 0x7c3a1893106fa 0x7c4bb896312ea) (w 0xdf6680897882bb 0x1c1400f88e9067a 0x7c4bb89631236 0x14f434286c0867b))) (q (q (w 0x101405181090546 0x299439c86cf065a 0xa6c348838303c2 0x7c382837d003e) (w 0x258c19e801f1236 0x5760ae801f12ee 0x21120f0c9b10221 0x24c43828195036a)) (q (w 0x25d400f815d0e86 0xdc423941b5803e 0x1bbc4dc89f70146 0x7c0ae81b50cfa) (w 0xba427182748537 0x1ce4360832b070a 0x1704051853d0d3a 0x270c38289b913ee)))) (q (q (q (w 0x17f400f870f0536 0x5760da815d0dde 0x14aa0dac36705a1 0x14dc39c42758486) (w 0x55434882751206 0x23a44bb864512f6 0x7c0ae809112f2 0x172048c01f1236)) (q (w 0xb2c0f88d950db6 0x270c1c781950cae 0x24437785fd0e1e 0x25d4616801f02ba) (w 0x55c1c14091803e 0xe6400f80911236 0x25d4616801f1236 0x294c1c14091803e))) (q (q (w 0x152c2ea849b13c2 0xe64048815d003e 0x24600f891b003e 0x7420abc6cf16f5) (w 0x18dc49b415d83f6 0x18f4480429b9272 0x67c47042cb9216 0xb461968cea833f)) (q (w 0xcae29d85430025 0x1882196c5770ad5 0x1a645a4433d8c7e 0xe6e36a856a86fb) (w 0x14d21cec5850ad9 0xc621cfc4310726 0x15412c40e781ce 0x15b218cc62d0c56))))) (q (q (q (q (w 0x25cc0338b611626 0x258c51d886d1096 0x7a404885290e0e 0x16dc2f385eb03ca) (w 0xe862db85e70a96 0xab21d4c5b713a9 0x2244437896501ca 0x107c17c82a2875f)) (q (w 0x1384512856d0df2 0xec41d7884c8763 0x6941d486b90d56 0x7940488167034e) (w 0x7a41d081b103be 0x1cac16485e70bd6 0x69638385b70e4e 0x1c1c0d282d10b39))) (q (q (w 0x152c1d741a58b6e 0x1b3c36a856f109a 0x7a404883a1034a 0x6c42f381df03ca) (w 0x12520d2c5b70bd6 0xe1c0b4856d002a 0x1cac367856e834f 0x7a668081a7834e)) (q (w 0x6941c3c55519d2 0x1c1c27085eb03de 0x26121d0c3a90b6e 0x28ec4c18d0117fa) (w 0x241437887270ce6 0x260c3218451145e 0x28ec1d089651122 0x16dc2f5870703de)))) (q (q (q (w 0x28921d0c3a9003e 0x33a40c3872b0d9e 0x61e2db87070bd6 0x3ac4b282ad1099) (w 0x61c00f886f120a 0x17ac0d881ff1462 0x1c1c1d083a9034a 0xebe2db85e70aa2)) (q (w 0x69c37c8c9b0ad5 0x1554674864308a2 0x1384435886f10e6 0x7c0d285e70a52) (w 0x7d43838a3b0752 0xe842db85eb075e 0x1c1c2708386834f 0x16dc2f581f5034a))) (q (q (w 0x19c3218ba2870f 0xe1c426898312ca 0x28ec2a883af034e 0x16dc2f385290e0e) (w 0x7fa0d3c3a9003e 0x179c2f58551070e 0x61e0c381a50b6e 0x33a40c381ef03d1)) (q (w 0x17ac38384e10aaa 0x25ca0c3c1a50b6e 0x61c0d381a58122 0x61e2db85e70a96) (w 0x19c0d3cc79094d 0x434089875683d3 0x14b42988ac709aa 0x160c4b18067034e)))))) (q (q (q (q (q (w 0x21b40dd894512f6 0x25cc08e891a821b 0x161c436810d0aee 0x16dc5188903030e) (w 0x4362cc884b0e0e 0x4360868ce90349 0x7cc08686f70349 0xb42086c5b7115e)) (q (w 0x4340af859d0daa 0x25da086c7070b6e 0x2d82089c6371476 0x25cc2bb815f9476) (w 0x16dc0c3810d0122 0x2f74024410d8e0e 0x38c09b80410836 0x25e417a861f142e))) (q (q (w 0x2e54680897714ca 0x25ec6a28a3b0dee 0x1caa0afc15f128a 0x57c1ca83a3142e) (w 0x246c08a88ae82bf 0xb4639586cf13ce 0x251c1a282af0301 0x38c09b804100c2)) (q (w 0xb441ca8473059e 0x57c4988a271206 0x1064a2897b12c6 0x22bc49886f713cd) (w 0x223c02081b30386 0x15dc674814f10da 0x16dc383810d034a 0x15e40d24041830e)))) (q (q (q (w 0x1cb2020c1870082 0x2412030c685079a 0x15aa086c903003e 0x11445fe414f88fe) (w 0x60629186c082bf 0x239a0a7c577029d 0xabe09b883d14ce 0x2502167c5771945)) (q (w 0x15aa168cc4b003e 0x14846a943878dce 0x15e40fd8b008743 0x5c24a43a38b82) (w 0x1b5461e43a98a3e 0x2e542b58381083a 0x7ec2f783a90dee 0xe8c2db85bd0af2))) (q (q (w 0x1114223856a8747 0xebe00b80190026 0x1be42db85bd0af2 0x17ac1d1817b0746) (w 0x340a1d1c57903f6 0x111c4d943b18af2 0x5c00c83b3888a 0x16f42bc853f0ce2)) (q (w 0x7ec2f743b58b6e 0xed41d143b98af2 0x10521d1c3b90762 0x7ec1d182fd06c6) (w 0xe8e36789c485fb 0xe6a0dac1b505f9 0x1bdc19642fd8d9e 0x6400b84470b1a))))) (q (q (q (q (w 0x6d457d82cf0026 0x6d60fd8579030e 0xb3e351848b18e9 0x9fa196c3ad06e5) (w 0xdce11486170066 0xe6e6e280550569 0x15aa13bc3ab04ed 0x25d21d5c6df0dd6)) (q (w 0xc7c13d43b1803e 0x5cc14a43b586c2 0x99a0b9c47b0fb6 0x83610681b70556) (w 0x5ce0008bdb02e5 0xd7c02180cd1b59 0x90c14589b50512 0x3362bc85ee8087))) (q (q (w 0xa56289846f0941 0xa82155c7051089 0x11d431342a181c2 0x12542ba42498492) (w 0x1ce4371869d077b 0x17ba1dfc6f70e6e 0x3a43a943c183d6 0x5fc63a40db81b6)) (q (w 0x194c370870b0e1a 0xf720bfcd010d2e 0xf0e1c282970802 0x17544f1845112e5) (w 0x26d45ee841a879b 0x122c1be43d58bea 0xf66291856c86fb 0x15aa1f1c06b18a5)))) (q (q (q (w 0x2cd21f2c6f90916 0xc7c13e43e786ca 0x1a1c0a343eb86c2 0x19fc32c86c4828f) (w 0x21840e2813687e7 0x163423f8012838b 0x10160358b7687f3 0xd2203c2f50545)) (q (w 0x2732206c53d0a8a 0x100c02d440f88d6 0x1b0c16484068823 0xa22203c3850d8a) (w 0xd6c523441380d2 0x7f40fa8861107e 0x2c220ac1b103f6 0x304062869d0096))) (q (q (w 0x100416482c70d82 0x28a421c84370702 0x56a025c32303ee 0x482060c1ed16de) (w 0x19cc0ec415b88d6 0x1004385873483b3 0x316434b8259006a 0x1bd42a6839b0902)) (q (w 0x240448585f9076e 0x191412586490c7e 0x92e12f80010c6a 0x242423585f50679) (w 0x1b14348867f11c6 0x24145ef890b15ba 0x332163c5430496 0x33620589071482))))))) (q (q (q (q (q (q (w 0x189462b804302e5 0x24242fa820d1b76 0x243447e82c70cae 0x23e4121857b0936) (w 0x24145ef890b0c7e 0x11ac62a40438496 0x1bdc0aa85f70d22 0x56c68341738486)) (q (w 0x2c35e80350d22 0x5cc48486570d02 0x2f7c485863f11f2 0x92c48286f709e2) (w 0x5ce18d84f082b7 0x92c48286f702b6 0x21fc067890882b7 0x137413386910412))) (q (q (w 0x18fc0ad804305f6 0x15ec5ef890b0486 0x23e412589050dee 0x242c209883e8087) (w 0x56e17d854d0646 0x1524062809509e1 0x164034883f03ee 0x25612589050dee)) (q (w 0xf844dd86e30e6d 0x83637b832f06be 0x60c2288453179d 0x8343d487af0f26) (w 0xa24134828b054e 0x1924205890d0486 0x15742d48910841b 0x12a429486c10d06)))) (q (q (q (w 0x1a5c56e864b1542 0x92c482820d1216 0x2404324815b012a 0x241c2a280cc812b) (w 0x114439f87c4841b 0x13f42a4883f0306 0x31c66b42c78c92 0x1d1c297837b0b26)) (q (w 0xa2c15387510f6e 0xa24134878f0f32 0x23f4229849f179e 0x11bc1218649121a) (w 0xa4c063874c8517 0xa2c5c885610fca 0x1b2c363846f06be 0x90c31186270492))) (q (q (w 0x1b0434886971216 0x243447e89090cfe 0x197a063c4eb0c92 0x142c36086c50d2e) (w 0x7dc0258141018a 0x17f42288183107e 0x83404a82c7018e 0x56c125890504be)) (q (w 0x23e402189010c92 0x5540ec815e8097 0x240412f890b0cbe 0x299460b40958bfa) (w 0x240432480950d2e 0x1a5c32586bc818b 0x1c2c1d48574818f 0x1bdc39989b70d82))))) (q (q (q (q (w 0xd42358c268283 0x504348869d0c4e 0x1a04063890b0486 0x1032063c9010c92) (w 0x340448380cd0e16 0x31c4848095018a 0x19240ad804b09e2 0x1bdc47c80431202)) (q (w 0x241a021c24b120a 0x17420a804b982e 0xdb42088431086e 0x92c48286f711f2) (w 0x5cc12f804310c2 0x10e12589050dee 0x86a02ec5431965 0xdf204ac31108e6))) (q (q (w 0x19fc1bf40c58df2 0x3362a582ca818f 0x50648280011205 0x354c488415b8af2) (w 0xe8408641738e7e 0xa1c12e81d483b3 0x10e40fb8553015e 0x2e7402188dd0ef6)) (q (w 0x1a7c37b8697064e 0x1d0c0b988fb0d66 0x241c48184fd021a 0x16a0b9c1d9022e) (w 0x1d0c47c88fb173a 0x5cc106c861021a 0x5ce0ec8117120e 0x7666e2839b0925)))) (q (q (q (w 0x2442025c1730095 0x9260b9821b8e82 0x2404324817f11b9 0xe1405083de8497) (w 0x1dec21c8d77086e 0xa1e47d88dd063e 0x16e41438d7f10c1 0x24045b28649081a)) (q (w 0x178c2ef817309fa 0x152c12489050096 0x9e401a42498096 0x334124824b0a72) (w 0x15ba025c4fd0096 0x177c20686f70b2a 0x5cc488873f120e 0x5ce4db89b2819b))) (q (q (w 0x12e02580cd0281 0x336290851f02e5 0x9ca0a0c47303e1 0xce401a41739622) (w 0x1b14154804b0493 0x18d404a814100ba 0x922125c1730cfa 0x174362804b0a76)) (q (w 0x9260b9867d0c6a 0x99431f85f91215 0x61a13cc63511ba 0xa1e08689070aee) (w 0xa2e2de85730069 0x1c2448382871476 0x1bbc33e82790212 0x1d0c124810d02e6)))))) (q (q (q (q (q (w 0x45a0b9c24b11f6 0x4343a18907029e 0x1bbc13286e70db6 0x25447d867d0cae) (w 0x1bbc13286e11476 0xa2a0a7c6570cfa 0x1d0c0868907050e 0x53c08487091476)) (q (w 0x9420a7c09511f6 0x27a101c14f0406 0x1b1415480350096 0x80c47d814100ba) (w 0x1bbc33e8657029e 0x50637b81e6813f 0x32e20a7c46b0c41 0x45c2f341e780f6))) (q (q (w 0x434483854b0aee 0x5cc08d8d528407 0x242c235809f1212 0x80a04fc10d090a) (w 0x46e08686f71876 0x1640f3835b0389 0xd42ab85010976 0x46c04f8d070ad6)) (q (w 0x12c441810d0dee 0x15ec10641739206 0x46e086811b02e6 0x46c30f86d50ae9) (w 0x2e5417a86f7013e 0x27e382810d1aa6 0x29439681390079 0xf5c51e80350b76)))) (q (q (q (w 0x354c17a809f007b 0x354a04fc10d172a 0x27c08680a58d3a 0x31632580c4813f) (w 0x45c0c3840d0bcd 0xc9c5a7411b82b6 0xa8c342815b8e5a 0x1b5437b8a4f0722)) (q (w 0x354c34f8b950c3e 0x56a0b9c705021a 0x1bdc0b980350d06 0x103c2ba415b821a) (w 0xc9c2788c3d0daa 0x240437b864311f6 0x4346a98691013e 0x1d0c3828d011216))) (q (q (w 0x2404321811b120e 0x220a0b9c909013e 0x354c34f803d19ce 0x240c5508861021a) (w 0x27c0b98117120e 0x43460b415b82b6 0x17bc02585ea838b 0x7162b281c483cf)) (q (w 0x30f2101c6f709e1 0x83637b8203064e 0x2992124c6590d7d 0x1c1439b861f05ea) (w 0x9461c580ac8497 0xf54071889f0091 0xe541eb886d111e 0x17b439685790362))))) (q (q (q (q (w 0x285c2a286830bce 0x44c125894112ee 0x28c17a80411372 0x2e540528d530dee) (w 0x25d4048870512e6 0x25ec3a0874312fe 0x78c1004049928a 0x141423340a386ce)) (q (w 0x3fc4354037806e 0x422089c901111a 0x42636187330e1a 0x2b61c282bb0159) (w 0x241443780e31121 0x9ac17d86c28403 0x1a5c24982390a3e 0x192c6e2839b056a))) (q (q (w 0x9e63798cc484cb 0x1862143c55514fd 0xa2e379822f08ca 0x70e03581c3026d) (w 0x21ba153c70d15d1 0x23aa154c86d003e 0x24fa15dc8e9003e 0xb1e19f892d15b2)) (q (w 0x2cea164c1fd19f5 0x5fc47040e381c6 0x17dc16e89cc865f 0x34041748a8e85bb) (w 0xf1416d433d97f6 0xdee2e081f285b7 0xf3202ec65700b9 0x155c2b8437d8af2)))) (q (q (q (w 0xdde378837686ff 0x101a1dbc6431959 0x1b8415343cd815a 0xf5632083e2854f) (w 0x61213ac63b04e9 0x10f4012418581e6 0xabe09882ae804b 0xf7e4b8863d1345)) (q (w 0xf8e45b86371169 0x101e4d186371339 0x248a208c54b17f5 0x24a2209c9190c7a) (w 0x7c18a4415823a 0x21ec0758910862b 0x277439783ea8833 0x9e62fc8279044e))) (q (q (w 0x3712063c45f018d 0x5c00983eb888a 0x18d4240841b8032 0xc6220ec5f90002) (w 0x1a5c35f862d05ce 0x107433f80c70d9e 0x17e42a580010c6a 0x1c2c680441d82fe)) (q (w 0xb562dc82d4883f 0x34da20ec41f0839 0x1c6c2af44238b72 0x10e664888868853) (w 0x23840d78b4511f5 0x219449c82610c7e 0xa8c4ee8860835f 0xc7c3628681168a))))))))) (q (q (q (q (q (q (q (q (w 0x216431f885f0196 0x18d40ae842310ea 0x1d040d742618a96 0x42ea811d04c2) (w 0x179a21ec41d0936 0x152c2be80df0522 0x18fc47b83470523 0x400f843d1346)) (q (w 0x32444424347883a 0x24a42a5821705aa 0x2e1216ac01f068e 0xd1c49482d504c2) (w 0x98620e801f0002 0x18fc47b82910629 0x1074000801f1346 0xb560058cde8523))) (q (q (w 0xc564d780eb0851 0x2e8415189dd006a 0x984065800b011a 0x18d4362868100ba) (w 0xa443a0854b0002 0x431a805d05aa 0x1d040ce403584c2 0xd601a8291063e)) (q (w 0xd446f811d10bd 0x21d408e8922806b 0x107400080350c7e 0x1a0418b8cce806b) (w 0x17540ae81ae833b 0x43a081310936 0xd601a8291083a 0xd4000815d011d)))) (q (q (q (w 0x23c3a0829a811f 0x400f8035080e 0x267432288f6811f 0x2384322893682bb) (w 0x5743a08bfb0a9a 0x296c20b41af8c6a 0x18d40d780df0d2e 0x15345fd40df8a96)) (q (w 0x21ec3a08865035f 0x431a801f01be 0xd604780350a96 0x1b8454782e70c59) (w 0x2fec68080df8dea 0x152c00086350d2e 0x1a5c5454261811e 0x18d42a5808f04c2))) (q (q (w 0x190c5e9408f8002 0x14f42a2824f0836 0x18d434b841f1516 0x3c0198c9684c3) (w 0x88c362854508ce 0x48c18b86810142 0x18d414b8261149a 0xc040598a8e8143)) (q (w 0x1a5c0bf8d010e72 0x98629e85268167 0x1b0c33f826f1a75 0xd6c509426f8d76) (w 0x89c13881e70296 0x177c2f185b90412 0x5c23384a30c2e 0x1b6c130826f0a8a))))) (q (q (q (q (w 0x1441c587330d9e 0x2a3c007804d00aa 0x26dc176825d0546 0x16e4163426f8e72) (w 0x2192138c329003e 0xa460f7887b074a 0x284c06b80eb0326 0x128c1c583db02d2)) (q (w 0x89c165832904e2 0x1c2c39981270412 0x154400b84670136 0x18d400f853d0a8a) (w 0x2cc2098123149a 0x1ce41ae8381136e 0x54000808f0142 0x9c42514169801e))) (q (q (w 0x3ac14881888327 0xca42e38a1301ae 0x160c0f782c68313 0x5c0c48b630bda) (w 0x89c16583290326 0x119c04d86170412 0xc8412886cf0db6 0x1b0c08483cd0cfe)) (q (w 0x159400781690d76 0x48c5268635003e 0xe044db80b30826 0x404780a10e72) (w 0x5e431e824e8213 0xbcc19080aa82d3 0x2ae29e85270d86 0x626194801f058d)))) (q (q (q (w 0x13940c4827102c1 0x82411382290596 0x5a42098123149a 0x128a0b0c001011e) (w 0x119c1b982511986 0x1b6c0b086170896 0x5a438587330d9e 0x42424b895d0156)) (q (w 0x26dc1c0835d04de 0x293431a85650e72 0x28405984130246 0x225a055c001011e) (w 0x22f2084c88d0c7a 0x7c5a281898252 0x6420c9c0010212 0x1b9c01d8617006e))) (q (q (w 0xe2c2dc81390946 0x2e9c2514251870a 0xd5406b803b0dce 0x9440c982cb0de6) (w 0x5a420981230c6a 0xe2c1ae80b30d3a 0x1a7c1518389070a 0x404780a10156)) (q (w 0x6440f781068077 0x9c40f9809b031e 0x58416580150326 0xec10482270452) (w 0xe041ae838b070a 0xa8c2098123149a 0x1a740b4869f151e 0x23c05080b30156)))))) (q (q (q (q (q (w 0x58c0c9403b8002 0x42204dc08f02ce 0x128c2dc8a1301e2 0x82411382cb0136) (w 0xa8c2098123149a 0x2ac34e81690d3e 0xec5a686dd0166 0x26e000808f0142)) (q (w 0xcc356800f192d 0x26c093861308ce 0xec5a686cf0db6 0x2cc0918a4d0c6a) (w 0x1a7c04780010142 0x64c16540338156 0x4f401681ef03ca 0x15942f685e70b06))) (q (q (w 0x15141f9831f0826 0x2cc52680330246 0xb604780010142 0x89c16580f11425) (w 0x140408486150412 0xcc33f802d0b7e 0x2cc52681230826 0x23c00086350142)) (q (w 0x25c432488f6805b 0x4400a808a8067 0x24c401689328023 0x22e5e882668077) (w 0x6fa047c3ad137d 0x2d4c422409b8202 0x25e2055c6ef0cfa 0xdd2059c985003e)))) (q (q (q (w 0x3342f341078b82 0x17040c3810702f2 0xe840bc41078166 0x2cc53980b30a8a) (w 0x22dc08a89228213 0x21d42e085ed0212 0x42608380b30af2 0x3ac3828a591215)) (q (w 0x25ac03381b1026e 0x15dc4bc857910ea 0xdec42981070166 0x31c05e40b38212) (w 0x6b2063c6d10e16 0x3342f7410783b6 0x49e2a280bc8213 0x34e25c850101a5))) (q (q (w 0x10da0b0c1cd10ad 0xa120b3c31f06ce 0x3fc05a8911039e 0x265455e80d701f2) (w 0x21ec0008635005a 0x3e649480d7082a 0x26540b4c31f1865 0x209a07cc0f9005a)) (q (w 0x1e3a0c7c10101f6 0x180c015817105b2 0x284c2b083290256 0x24a41b2893f1222) (w 0x257c06b80f906ce 0x97c20a887b0002 0xb461989948057 0x2d740ba8b6881f3))))) (q (q (q (q (w 0x28c0c4412b863e 0x159401580f91252 0xae20a887b005a 0x22f406382eb0631) (w 0x120423585690b9a 0x1bd434b85f91b8a 0x574019863f1346 0x431a802b11ee)) (q (w 0x2af2015c02d132a 0x1cda051c0d701fe 0x37450940c78e16 0x1bc41340dd94de) (w 0x304c4c5406f80ee 0x17e4019897f0056 0x57447b863f1346 0x262c015897e8067))) (q (q (w 0x3e6174832480ef 0x214113865d09f5 0x15ec07d8827090e 0x4044bf802b1316) (w 0xac1f3898a82bb 0x5a4142417192fe 0xd9456d865d132a 0x3ec4138487010a)) (q (w 0xac4c581010af6 0x5760b8815d12fe 0x262a0b4c6d118e1 0x5c64bf802b1b1a) (w 0x262a0bac6d51a99 0x5d44bf802b1376 0xbc619418986ca 0x5c20c9c3650323)))) (q (q (q (w 0x30cc57984210d3e 0x6242bc89950326 0xac4c5834d02d2 0x30ca0b8c97f06ca) (w 0x262c0b8821f0406 0x26520c4c97f0056 0x209c2ab81891a12 0xac4c58171044a)) (q (w 0x2a4c4ce417192fe 0x71a0c9c2270313 0x22742d58193003a 0x265461981ed063e) (w 0x1c40a481430af2 0x25fc015898b02e2 0x5c60ae897106ca 0xa1432c8b590ac5))) (q (q (w 0x16ac619831f0326 0x3fc44e80d706ca 0x25c40b880fb016a 0x5c20aec97f02ba) (w 0x2f20c9c97f159e 0x15b4512848d06ea 0x26540c9859f0dee 0xac4c5813d02ba)) (q (w 0x40407d882712fe 0x6444ca415d82e2 0xd940ae814b0af2 0x262c0b880fb016a) (w 0x265205ac97f0056 0x3fc2bc889d0b56 0xac4c581430296 0xc441340ff92fe))))))) (q (q (q (q (q (q (w 0x6441b18c328287 0x15e421d415d932a 0x6460e8815c82e3 0x1cca017c363005d) (w 0x15e44dd86e307b2 0xac4c5815d0dee 0xa2c4ce419392fe 0x1640378089076e)) (q (w 0x5c405a81451ace 0x26ec373819112e2 0x2f4591856d08d6 0x15e437b8a250326) (w 0x5744bf802b1316 0x3fc1a4861880b3 0x157c027899d0896 0x35c0c78aed0ac2))) (q (q (w 0x15b40c8897100b2 0x2c8c4dd86e70daa 0x1bdc5128193017a 0x25fc015898b0af2) (w 0x50c0ba405982ba 0x1be2b78cc10aae 0x34044db83591345 0x26ec2b686e308d6)) (q (w 0x262c05a88f70066 0x262c2bc897f0056 0x25fc61989950056 0x1bc0a440899252) (w 0xac4c586f706c6 0x2652037c97f0112 0x16404481fb0146 0x2ad2037c06f12fe)))) (q (q (q (w 0x1bcc2ba82030dd6 0x60c2538b5908d6 0x4f44b88d2300d2 0x262c37b806f0af6) (w 0x2d401988f70056 0x25fc0fb885706c6 0x16404481fb132a 0x11d422780ba8067)) (q (w 0xb7462140598bea 0x240a037c7e1103a 0xcf2044c905005a 0x107c39c840d1516) (w 0x5c41d940a38d2e 0xb41b48905090e 0x1334481857d11ba 0x242c16582730c7e))) (q (q (w 0x9a2051c6350146 0xd0c10985f31af6 0x36c2af40b58c8e 0x3fe36887328177) (w 0x31420a1c6d50add 0x11ac05a414580c6 0x2bb2031c14500c6 0x220c48180b581ca)) (q (w 0x5263718aac828b 0x241a0aec6810491 0x2940ad418f838a 0x241c39f89110282) (w 0x241c5a7818f120a 0xc7c3298bfa82b7 0x24142bc81e6831f 0x6460ad8903005a))))) (q (q (q (q (w 0x244408680a50235 0x23ec0ad80a30e82 0x4366a9810c8147 0x240208dc46b196d) (w 0x98c04f803d028a 0x28c43085d51222 0x1bdc0ad869d0d3e 0xa14026825c807b)) (q (w 0xc5c32c822304fa 0x22464a803c809b 0x43410d403d82b6 0x12a201ec8fb007a) (w 0x1b0429485510216 0x2424550815f0ce6 0x2bb2044c90102b6 0x30c414a806f00b2))) (q (q (w 0x23f44868aa102be 0x24242fa8901089e 0xa9448182cb1216 0x7a202cc03d0406) (w 0x103441f806f8aaa 0x1bdc0ad85290aa2 0xc6c0a88058813f 0x220a02cc03d0406)) (q (w 0x15742cf85b31a6e 0x28e0ad89031542 0x1a44484840f01a5 0x15dc04e865d033a) (w 0x56c481802d120a 0x42e025803d063e 0x244402c86590145 0x42c025869d022e)))) (q (q (q (w 0x2414101817f1216 0x240c02188dd005a 0x22202cc15b007a 0x80c085805902ba) (w 0x24140bf890b063e 0x240c02188dd005a 0x12e025815b007a 0x18d4050819d04e5)) (q (w 0x24140bf803d0406 0x1660ad8903005a 0x27c2f681eb00b5 0x1640258ce51202) (w 0xb4021890511ba 0x23e40ad803d1206 0x218452081908087 0x175401e840b0086))) (q (q (w 0x2bd429a403d82b6 0xc7c1e486f1012a 0x10c29b84308087 0x22a025c3630792) (w 0x328c16840598476 0x100c646405b830e 0x22e5c388908113 0x27e44883950499)) (q (w 0x312a02fc05f139e 0x16dc2de86bb0d3a 0x259451d867d0a96 0x18d431b863d1306) (w 0x2e1c43740a38e0a 0x16f4448805b0afa 0x17b44b9859f0b82 0x25bc2ae405b8a96)))))) (q (q (q (q (q (w 0xa5410a833b1776 0x57c69781730ac2 0x25cc2c186f108a2 0x151434185f10e4e) (w 0x1c3c4a48c4b09d6 0x260c2fa89650e0a 0xa451788908217 0xe8c3788a65007a)) (q (w 0x11440af86730e4e 0x1b408580410bda 0x260c02d89650e0a 0x2b439440298146) (w 0x19cc39c86c10d9e 0x57c34e853d1876 0x16dc2de89731896 0x28c38289830052))) (q (q (w 0x1b02014c05b12ca 0x14f439c805b815a 0x16dc2de8c4b0d3a 0x1c1451d867d108a) (w 0x1a0c02d872c8217 0x5ec62585450b7a 0x26146a3841f0d2e 0xf2014c10b0052)) (q (w 0x15142f6405b805e 0x10d435780fc821b 0xcb404488910e72 0x25cc38c8a9281fb) (w 0x3f4437837d17fa 0x17ac0e9831f007a 0x262c3a08933123a 0x107c4c286370052)))) (q (q (q (w 0x17b42a589651306 0x3f6086806d1896 0x55462b8bdd0351 0x90c034826b089e) (w 0x18dc4b280fd11d6 0x2474426854b0bea 0x107c67c85ed130a 0x4340368c4b0b0e)) (q (w 0xa44c58949130e 0x2c9c475406d9306 0x74c517803c81fb 0x25cc448845101fa) (w 0x312c42686430b72 0x14f427e855112ca 0x160a07ec5290a96 0x1a740a985ef013a))) (q (q (w 0x43618f8c4b0b8e 0x45e07883ad12c1 0x22442df85b90219 0xf448e8973022e) (w 0x4364c580fd03a6 0xdb40a2ca9313c5 0x1ce41fe85350dfa 0x312c34e83710bde)) (q (w 0x167c2ea85bf0b72 0x544540889082a3 0x25cc19b80fd0b3e 0x24cc4c1806d021a) (w 0x3f6014898b0e82 0x25cc045c59f0115 0x312c1ab8c8c821b 0x21bc08685bf0b72))))) (q (q (q (q (w 0x3f401e802f123a 0x262c3a0893300da 0xff429a406d8052 0x3f634e800b0e72) (w 0x32606780c900b9 0x312c211808b0bd9 0x3f42a582430192 0x6bc4c2863f0cae)) (q (w 0x2242045c54b0cae 0xe0421a8b450776 0xc7c065819d007a 0x195c04588eb03a6) (w 0xe5404484348117 0xf407583290682 0xffa065c1d3063e 0x10dc21a836d19da))) (q (q (w 0x261414482fb0112 0x23ac324806b04ca 0x4c404589650196 0x41c65d8c4a8117) (w 0xacc3a640cb86ae 0xfbc08f81250f52 0x224406588b107da 0x261c636811704ee)) (q (w 0xbc01e83291292 0x32c60889848197 0xc62065c08b10de 0x1bd434b85f90c96) (w 0x33c6368984819f 0x97c06583e10802 0x22c437802f007a 0x10040268380805f)))) (q (q (q (w 0x23ac095816706ce 0x2474045886f005e 0x1d04499806d12e6 0xf2014c0291316) (w 0x454437402f87fe 0x100c4588313009b 0x19444b2406d923a 0x31b44c28a93037a)) (q (w 0x167c4b9806d11d6 0xf44c186850e5a 0x6541c08473123a 0x1b61f084010a6e) (w 0xf2443788451761 0x3c44b9404b8096 0xe541e789611122 0xf41478983108a))) (q (q (w 0x351c4c287050096 0x1b4475891d0097 0xf3c10083408117 0x247421a8329072a) (w 0xc4c0dc831f007a 0x24cc4c5806d0116 0xa44c087430e7e 0x1b62db83388053)) (q (w 0x21bc045c1eb1919 0x32e48e802903f6 0x17e4ed805f0079 0x9b432e858118b9) (w 0x57c5fe89650896 0x261c30e827511d6 0x351c4c240cf92e6 0xe0439a86ab019e)))))))) (q (q (q (q (q (q (w 0xc9c39686730d0a 0xf4382805f0d9e 0x25cc4ed89b91306 0x18dc0de898480bf) (w 0x260c48e805f0c6a 0x334202fc0cb1372 0x22444b280cf81e2 0x21bc11c815303aa)) (q (w 0x2261f0808914ee 0x27e1368153013d 0x26bc1ca815713ed 0x23ac044809f10de) (w 0x167c601803d051e 0x17c588898512e6 0xf4664886e8113 0x12c47581b904da))) (q (q (w 0x22434287250702 0x25cc4c0805f0b3e 0x1a7c010405f8196 0x2114025847311d6) (w 0x260c33e8095032a 0x32c4c0870500be 0x19440d74021923a 0x22c4c0404b8a96)) (q (w 0x102c39f8a4310de 0x2474010898b0052 0xe8c056873680bf 0x1c142de86830e5a) (w 0x1d0c4c087411316 0xe8a044c05f1266 0x16dc39c8b7b0d5a 0x2992045cd111896)))) (q (q (q (w 0x187c39686cf0d5a 0x2b417487050b6e 0x28cc160834e812b 0x26140858983007a) (w 0x27dc33986df1622 0xd7419081ff04be 0x30ec3678b3d187a 0x22c05680951896)) (q (w 0x26043a0898b0112 0xa402f89330e86 0x3e460c836e813f 0x346401e809f11ae) (w 0x30f448e85e11122 0x30ec36789cf167a 0x2b44b980951896 0x42c01480890116))) (q (q (w 0x1d044c587431302 0xdba044c05f1266 0x82446b83550276 0xb8c62581b71876) (w 0x27dc2db85bd0ce6 0x2614085898313b2 0x370447586f11622 0x312a045c9330362)) (q (w 0x8f468885b70b7a 0xa204ac3d306ba 0x25445883e90116 0x1d044c587431302) (w 0x1caa045c05f1266 0x27e37887051b82 0x1a7404e8a9312c9 0x32e2cf85b71896))))) (q (q (q (q (w 0x22c0ee8973013e 0xa408589830362 0x25445883e90112 0x1d044c587431302) (w 0x260a045c05f1266 0x1d044c5810b0196 0x17c49987431302 0x57c4b2409f8112)) (q (w 0x1c9c34f8673013a 0x260c382809f03c2 0x2c444c280a30216 0x1bc404487431302) (w 0x24cc3a0898b03ba 0x22601e897300be 0xc1c42681f90099 0xa4045808911d6))) (q (q (w 0x260401e80951162 0x24cc3a0898b0e86 0x24ca026c91d00be 0x134194805f1a2e) (w 0x77c646886e809b 0x2604026889103de 0xa402f89330e86 0xf2014c91d12e6)) (q (w 0x2445f9404d8792 0x22e2d5897e8113 0x97204ac0eb1a9d 0x1bdc512409d85da) (w 0xe045478392813f 0x21400340a38546 0x32e18d8146800f 0xd6436803510dd)))) (q (q (q (w 0x3e6625802d1281 0x3f64c2802d12f1 0x7c083c73f0055 0x436019887a8217) (w 0x25d204dc22b0135 0x4ee4c0812b8002 0x820a8c3f90ae9 0xec44c040218122)) (q (w 0x55e2cf8cc882a7 0x15820adc4f508b5 0xf20aec2e11546 0x3c41a241679762) (w 0x12e20b9c211075a 0x353c015417b9582 0x2ac4453417f803e 0x56460785ea8323))) (q (q (w 0x68c2524159910e 0x1144474419398f6 0x474646419591ce 0x68e07281c2833b) (w 0x179c2f781ef0b8d 0xf20d4c4e109ae 0xc2420741ad878e 0x340434882fd11e2)) (q (w 0x21144778a65041a 0x23dc37b83270e0a 0x23a408588eb0e7e 0x23ac15d81068217) (w 0x41c5ce8988820f 0x23bc067803c835f 0x1cfc47b838f07a6 0x33e08382030b56)))))) (q (q (q (q (q (w 0x239c2bd811510bd 0x6bc4508107019e 0x80a067c10b11d2 0x20c2dd872d0d0a) (w 0xf3c15d80a5147a 0x33e06788811312 0x237a083cb710079 0x3ac09b40cf819e)) (q (w 0x6be08a88de8217 0x2d0465483c506d9 0x4c40d788a1033e 0x23ac101831b0816) (w 0x33c47688e9005a 0x15145128082833f 0x15e40fd83b915fe 0x23ac37b819f10be))) (q (q (w 0x33c47688e9005a 0x67e32889f0819f 0x3ac3658135156d 0x6be3288410826b) (w 0x294041854514a1 0x20e3a088f7030e 0x20c067c0cf11c1 0xf40ca8cdc8107)) (q (w 0x23a44dc818b11de 0x16f40cc418b8e0a 0x2e5417a80a50316 0x15e442f85771aa6) (w 0x1d0406740838106 0x24404188ea8317 0x33a041c18b11ee 0x20e04188ed0e86)))) (q (q (q (w 0x33e34f84c70e69 0xf20c5c3350079 0x193c077419586c6 0x66606683b881df) (w 0x6de13f83490505 0xf20dec22b0079 0xd3c01e41c3843e 0x71e1a9803c838b)) (q (w 0xf20e6c3510079 0xd5401e41cf878a 0x76e1a6803c83a7 0xf207dc0fb0079) (w 0x1bc401e41018202 0x796379803c83bb 0xf20f3c3610079 0xccc01e41e9844a))) (q (q (w 0x7fe113803c83f3 0xf2100c22d0079 0xcdc1b6420d845e 0x86e19b836a8427) (w 0xf210fc337046d 0xf4401e42258696 0x8a6585803c844f 0xf2115c2bf0079)) (q (w 0x2cac01e422d88fa 0x8de19b8b46845f 0xf211dc3d30079 0x276401e423d89a6) (w 0x9464ed803c8493 0xf2131c50f0079 0x146401e42658a2e 0x9be46b803c84db))))) (q (q (q (w 0xf2138c5370079 0x295401e4273944e 0x41619b81048517 0xf2147ca790079) (w 0xb8c01e429187e2 0xace19b835a852b 0xf205bc0b70079 0x8c01e4005800a)) (q (w 0x6e60dc803c8047 0xf215dc3770079 0xb0c01e41118222 0xb0616d803c857f) (w 0xf20f0c1e10079 0x6fc01e42c3876a 0xb1e19b8418837f 0xf213cc2790079))) (w 0x5a401e40338066 0x5d60ba803c82d3 0x86c10d0079 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,9076843046387410395302),(2,9335043399330275950644),(3,8449514115399096279193),(4,14905446628856175190060),(5,127557242003632),(6,1805979735667294212),(8,900812294652584073),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,981897982155915292),(14,55617081744409742328144007),(15,16979255381),(16,16980295873),(17,1112492474402766900),(18,16617074122983131224814913216523157510),(20,1753174),(21,138546787311701),(22,15100207189),(23,106115557081140),(25,138548733771828),(26,1013427577392660504),(27,13423386765),(28,15089819494548301324294),(29,123709420994624),(30,1474612),(32,139103322202196),(33,1139516820946329777),(36,6912901185),(37,127008694149313),(38,139101174472756),(44,3837170492802037260324),(45,106113610752052),(46,125907840344240),(47,14362878038),(48,139102986444973),(49,609138438937538357631559999493),(50,5829819668180561502217),(54,139103590686939),(55,609132695949599366239402270737),(59,16913186940),(63,123158188236896),(64,62871559003799853940744334),(65,1376296),(68,6510272596),(69,1134975282328608797),(70,119860593524790),(71,562979093835128857),(72,2072663),(73,139103456428220),(74,563003285439946777),(77,7121289988699245977733),(78,126456656355462),(79,14698610903),(80,123708481314921),(81,7121289987050045800602),(82,16980304079),(84,702645110458204181),(85,1139536612960993444),(86,12819341489),(89,1139537164662710374),(90,454910296507785241),(91,1139516819939524660),(92,454899300049502253),(93,14942277077604128464902),(94,1135026966690889852),(95,16510189727),(96,869295894964707481),(98,127008962699471),(99,16510574782),(100,8449532134190483841062),(101,1044947826982265005),(102,118761685917903),(103,1126035162612236463),(104,67),(105,70126110248360382553465030),(109,14942245541958624911366),(110,262463237633904823839481896966),(111,9261337509272361509036),(113,238706724847099912),(115,14647012062340917174293),(118,454896551404675113),(119,69823915592356634778050729),(122,9335047910077265846336),(124,1013429777288773836),(125,84122639949876),(126,126458938441830),(127,16510787822),(128,84122639835188),(130,85772108734517),(131,9002857885867223064628),(132,1013428677844263072),(133,382835107532316680),(134,138546787024920),(136,1139531663682142260),(137,7379368705414207340568),(139,562996686356914205),(141,14430126151),(144,4058752127206894788649),(145,126459139653737),(147,9298172442926567243900),(149,123152282419287),(150,684593876228808725),(153,126455716831366),(154,454917993894682649),(156,1103502869683200157),(157,123159664459872),(160,139103590604993),(161,135256373657815),(162,65589870872696532947877973),(163,1044947826982125741),(164,135255903854655),(167,896276805966422114),(168,9076779987195460681929),(169,139103255052384),(170,495452590638030889),(171,121501739556889),(172,68010047274609820226289692),(173,32946327961800135946682374),(174,8412616116503277379638),(175,3984965150914137202761),(176,9297807599672186118169),(179,8412152194057900466201),(180,1130504672546816052),(184,123709487784083),(185,4612140928722553610269),(186,950360687451996212),(187,8301899612812734611484),(188,1035947774888738918),(189,70125667467947571359219797),(190,7379562376143787696192),(191,53332153114644),(192,1062963875161890992),(193,3837359656632179826705),(194,46734143561733),(195,139103322202328),(196,9298185902040550121545),(197,12013690932),(198,486445391383273513),(199,127007553233065),(200,66499000698570374793134110),(201,869295895300276369),(202,106115288473652),(203,135255568162993),(204,8302007728900203356313),(205,1892579),(206,117658347823129),(207,1071983719337238694),(208,139103590490308),(209,3136275291040301424665),(210,16980295764),(211,74356870952064491073380360),(212,9298172441826988515481),(213,1013397337668722830),(214,106115556941876),(215,127008694149296),(218,1139534415212847257),(219,70124376051729629281689736),(220,139101174308916),(222,95118829854772),(223,7121289979352054923316),(225,95119098552372),(226,9002857885867223318580),(227,9002839868169239298100),(228,65894058146376852752597022),(229,328798508603834385),(230,9002857885867223187508),(231,106115557072948),(232,123708548317337),(233,9002857882567748780084),(234,905329639316308121),(235,58336611337101117405700117),(236,1040457422366949576),(237,846777896022474804),(238,16980549684),(240,139102986289204),(242,16443547700),(243,106115288604724),(244,92919806599220),(248,1139536613296578748),(249,123709823361169),(252,12550823988),(255,125905424130100),(256,125905692565556),(257,14429986988),(258,869278299288141848),(259,1026943871617933408),(262,125905155432500),(265,101716101103669),(267,10603913241),(268,14905203422929881440260),(269,105565532651573),(270,139103724642409),(271,1026913085091250229),(274,103914923008052),(275,7084401000295847854108),(276,846777894210412596),(277,1139511872674177076),(278,139100905914420),(279,8449437545956878884916),(280,74357461319989074437668999),(281,7084252336429577273397),(283,1135011021691519029),(285,16979959860),(286,139102650622004),(287,60452046819796601719398421),(290,869299194305052705),(292,139102986403892),(293,139104731693276),(294,382838957366747165),(295,981897982156275784),(296,139102986444852),(304,1071980420265459854),(305,7121303501146523074612),(306,1139545958608470068),(310,869295893823758388),(311,76473671809121789301555252),(312,139101174489140),(313,1139548159443738676),(314,3911173669917072728105),(315,562979093835259945),(316,8560329707622189310004),(323,76473634987712128990503090),(324,463901001410486280),(325,968358592548855860),(326,135252883529885),(327,9335065917327875973172),(328,8301904131261742612532),(329,468396903785209861),(330,1139516270854783028),(333,1035953271506542656),(335,9334507411593541099561),(336,14647097636781151133702),(337,12483674284),(339,1130530513351966886),(340,139102583455768),(341,16980418748),(342,328780366661976081),(343,7379454313388203778068),(345,702645110458195989),(346,15504023718),(347,869283249036984348),(349,9335083946570933411892),(350,860244157368016937),(351,869299194304995380),(352,9002880400566489784372),(353,7121204412059384610868),(355,9297843628468399939605),(356,1013428677307277457),(359,1044962122311327951),(360,1139530566855147724),(361,7379400274594278998037),(363,702608274738290709),(367,8486204891529061244949),(370,139103589539860),(375,118210990121095),(376,8412417914134711410709),(383,8486204919017993052181),(386,68723436593188),(391,106115355779217),(394,562996686356914201),(398,1035953273654026336),(403,139104731275453),(405,119860794826885),(406,562980193548083225),(407,127006478434344),(408,626473226744603367683284967465),(427,13893116063),(444,468430992873914404),(447,1108004270018969747),(448,12953575596),(449,86867257753655),(451,1108010317400170694),(454,139104597156028),(456,16510312603),(459,106115691282591),(460,83568722870327),(461,15504023687),(462,1008924527454371992),(463,75564985024914070948954266),(467,8412399899736201928725),(468,8486484173537817460935),(469,118761685827763),(471,9076779987745552056524),(473,972895726811005060),(476,1013428127618572441),(477,106115557081245),(478,74357424376962983069810822),(479,1035946125218529414),(480,1013428677374386335),(481,1135012122142826652),(486,127557309030589),(490,3800358072196287201305),(491,139100905914525),(492,131406136795343),(495,1135033563357347945),(497,1035953269224841246),(498,1040450275608510671),(501,1040457417802956932),(506,468430990793433129),(507,106115690315806),(514,3579051196402905620505),(515,1135033565236396137),(527,1892571),(529,1013430326641827997),(535,105015844151461),(540,7084252354571519131673),(541,14497276051),(545,108311694327940),(546,109411205955716),(547,116008275722372),(548,124804368744580),(557,25390246441303524251942918),(561,8560302678878136598664),(576,1044962122311262409),(586,1035941177416278150),(593,120960977617050),(603,139103590383803),(614,1031448023216103557),(620,112709740839044),(622,135255903707313),(623,113809252466820),(626,120406322233476),(666,12953534641),(678,15503728817),(694,14497276102),(726,85770296369245),(765,15436906723),(778,1062977070777794724),(788,1076488417469587590),(816,106115355779241),(829,1639378441399271468),(875,139104060145843),(894,8301904129064263073949),(918,139104060407996),(924,1949886),(933,1769950938648330244),(935,869298094524981415),(936,1751958533056086060),(937,1823994134176776196),(939,1842008532686258180),(980,1783483730447679532),(981,1819512527466643500),(1025,1139538264174731440),(1037,1026900988382969956),(1040,900800198816596040),(1041,80273342496852),(1042,864771401797632064),(1043,1134987379439861884),(1044,963850593599782998),(1045,80273342496822),(1046,1035908187637710950),(1047,684627416702812184),(1058,139105000005820),(1059,981897982155816976),(1070,139101979811997),(1075,127007351972033),(1076,1008886589873487968),(1087,60480052568102),(1103,6913040391),(1109,711649014467035166),(1120,1040432680737775752),(1127,1135034664748851407),(1129,3726625152843020312601),(1133,5704917069),(1184,119860593524820),(1192,7969961827025531486340),(1196,14027448510),(1198,1071984270032773325),(1200,32989040254996),(1232,123709823377553),(1239,382838957366747161),(1243,1949907),(1244,16980418780),(1245,14497276114),(1251,9297884160865784561694),(1254,495453140528439366),(1265,977365238222078024),(1266,7933005266489204342919),(1275,139104597409980),(1284,106115691282516),(1289,30240126828564),(1290,139103590645948),(1294,869299194305118377),(1295,968384434159108228),(1298,135254628827351),(1309,139105000005852),(1310,139101979771037),(1314,8560158546095726952584),(1315,184665178586120209),(1316,725165861937872960),(1318,126457260343401),(1320,1139534415280079053),(1335,32989040255012),(1337,1139531116677685405),(1339,34088551882790),(1344,50583239565341),(1345,53332018634781),(1346,3726625148993387438100),(1347,8412616123095850721344),(1348,8781695134059420057773),(1349,130857454665901),(1351,16845750444),(1353,55531511914569),(1357,869298093920936096),(1362,81919790981188),(1364,382836208453320729),(1365,4058752127206357917734),(1371,382835108740366361),(1372,1837536825003573292),(1375,463926291520200745),(1377,139104731644094),(1384,8412616123096320614464),(1390,130857454641328),(1394,68725181227028),(1398,55531042054164),(1404,454892702778163205),(1407,123709555335328),(1414,126457259827241),(1416,2072807),(1421,1071983718196297894),(1424,1126035159524974767),(1437,130618134431408136),(1439,85772108734599),(1442,68725181423645),(1452,9298185943824139460677),(1454,129757875667113),(1455,1139545958541377694),(1457,123709823844559),(1459,1135032463845720169),(1470,125359158239364),(1472,1049465172316979241),(1475,50583239368729),(1479,609136020532996765652872659078),(1482,16980304062),(1486,139102650900639),(1488,981897982156210240),(1491,14831755284),(1499,869298093987979421),(1500,9335020885181033152542),(1504,16980435159),(1509,3837386676580274069545),(1510,7121289985949593681950),(1517,57181517660167),(1528,16778977470),(1529,16912228436),(1533,127558852673712),(1534,486445941273698372),(1543,8302030241949530955840),(1544,1892542),(1545,127008761372873),(1549,37782769240639187515318308),(1550,328785314934104084),(1551,3837359656632179695633),(1552,9335119979764321132676),(1555,14698602694),(1557,1134993975837909017),(1561,16913006689),(1562,9298285048309339881502),(1567,1139544860976062652),(1571,14905446628855839596585),(1577,3837386668332527419400),(1590,463904850171043881),(1593,1556591),(1596,135254360342599),(1598,70125667467949770584162437),(1603,137455463809199),(1624,16846094551),(1626,1067410293070250052),(1627,14430126278),(1629,123708816752797),(1632,118761685328007),(1639,1062977070509400240),(1640,454914145604149268),(1642,123709488177312),(1646,46733808017433),(1647,981897982155882520),(1650,123709823836361),(1652,1139534415481462938),(1654,1556655),(1664,2048231),(1665,1013430876934512793),(1672,1695934),(1676,382841706145816605),(1678,1076417492459208774),(1679,8043649699386536173714),(1680,8301904132363334844569),(1687,3837377684775725768740),(1691,1013430876397641885),(1692,3726535066004918345748),(1694,67076786413621),(1699,16980435134),(1700,1008926177124515936),(1705,16980492503),(1709,702645108310474773),(1711,454892702778335252),(1712,85765463941141),(1717,1076475223330054278),(1729,3837251556495415607313),(1735,108308070047764),(1737,137454927274174),(1744,1139540463197888669),(1752,454910296507981849),(1755,34088820334630),(1762,15504023750),(1770,1139514613868970012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969571 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf204dc09b0079 0x1c01e40438086 0x57619b815c800f 0xf20c9c1930079) (w 0x6dc01e40ef81de 0x6de2bc8a24807b 0x4bc1f683ef0f55 0x3600687530ef2)) (q (w 0x3072071c06701c5 0x4c0e4412f8366 0x10ac17c41c9802e 0xa7614e83dd0786) (w 0xb2e2bb854b0781 0x26da0efc1df1975 0x15b44dd846b1a3a 0x31cc0aa42d58aee))) (q (q (w 0x25dc1388d4712f2 0x6e4474804d03e2 0x1bdc38587328373 0xae00f802a83e3) (w 0x71e36786df038d 0xd7c37b81491375 0x189409086cb0d22 0x121449c824308d6)) (q (w 0x5242bb856c8293 0x340a0a4c63f0aee 0x2a4a16cc3b909fa 0x184216dc4511836) (w 0xb7622f867f0cae 0x1af2170c3110861 0x56a171cac3015a 0x1824509837901b2)))) (q (q (q (w 0xca42fa8637156e 0x85c0ce891c81b3 0x2e840c8888682b7 0x6761c08a1c8323) (w 0x24d20b0c16110f5 0x1a743a0800b09ba 0x1c2c16e8d48842f 0x80430a42dd8dc2)) (q (w 0xd5c00b42e78d02 0x50e367814285d3 0x29da172c0f105c9 0x2a940e94045808a) (w 0x3a406d821885d7 0x246206dc1cb113e 0x6cc09b811500d6 0x8665d389a081d3))) (q (q (w 0xabe15781c11091 0x1bdc0528a51075d 0xbe62bb81870a96 0x8217ec01f00bd) (w 0xd9c04142f985f2 0x860da80208603 0xaa601080a50551 0x17a159c2b315d9)) (q (w 0x22bc1548b9d023a 0xbf202fc2a9022a 0x22d2184c05f0282 0x2e74189c0eb15da) (w 0x17c17e82a90612 0x2ee202fc2a9022a 0x17c4b182fd022a 0xe0202fc2a905f2))))) (q (q (q (q (w 0x7c4b28b950142 0xaa617c896305f2 0x874091806d02f1 0x17c17c831f1006) (w 0x1924041863d0c6a 0xe045ca406d8552 0x25846b08d5a843b 0x1a0c42e872d072a)) (q (w 0x1044a042a98b7a 0x114409a86068083 0x19cc08a88ad116a 0xe5417c872d142a) (w 0x72209ac06d135e 0x17c09a85b7022a 0x1144055881a826b 0x4c00c80170896))) (q (q (w 0x167c2db8563049e 0x1ae41cb84348157 0x2ac030872d0bda 0xe54104813503d6) (w 0xbe44d780eb1552 0xc43a40ab80be 0xa8c0af86cf1536 0x19cc049872b0d6a)) (q (w 0x36841e78d3702c6 0x28ec43982b303ea 0x16dc674870700c2 0xbe4055886b19be) (w 0x10417e806d00be 0x86010805f0552 0xa3c219822b1411 0x6d40fd82fd032a)))) (q (q (q (w 0x22ba020c021009a 0x21b40d28115173a 0xab441c405f8082 0x942036c115115a) (w 0x4c4a840938042 0x211432f40ab802e 0x15bc1ec86d90d86 0x21146108728826b)) (q (w 0x1c840c0856a82c7 0x79c21681630db2 0x77402681cd03a6 0x9ba0c0c18b0aae) (w 0x1b644228135085a 0x21d209ac04d0ade 0x1b4435887302be 0x4d418f86c30c6a))) (q (q (w 0x1b6442287290ce6 0x60406b856f07b2 0x774026855707ca 0xb2429e805f0042) (w 0x16f40558aff0362 0xbe402081870126 0x74c0f38162826b 0x32c424683ab039a)) (q (w 0x13409a810309be 0x2ac2e0802103ba 0x1040c380930b7a 0x10b4021410385f2) (w 0x8a404e82c28087 0x197c0f382bf03d2 0x10c36186c10cfa 0x3c2b683d90916)))))) (q (q (q (q (q (w 0x2ac29e8aff0206 0x61c010804d05f2 0x10e5ce80930b7a 0x21ac43984510c1d) (w 0x1d3c141863500da 0x198408880870412 0x19cc1608107038a 0x35c59f86e50e12)) (q (w 0x14139872d0576 0x7d40fe81eb0bc2 0x13405b81e70362 0x10402f802103ba) (w 0x6aa002c04305f2 0xc3c061801102de 0x2252008c3fb014e 0x1b65498873170e))) (q (q (w 0x21ac16982af1119 0x16dc2cf801100da 0x170402185df0bc2 0xbe402f80050082) (w 0x22b4074888c8023 0x44036886b05a6 0x1042e0859f0106 0x2e5417c805f000a)) (q (w 0x86442340118282 0x4dc07481c10392 0x93c00d806b01ca 0x16f42db801119be) (w 0x20c17c80410b82 0x84128805f000a 0x202002c05f05fa 0x18e40af401183ee)))) (q (q (q (w 0x861b38a448037 0x1062d6808b1139 0x247c48d802d1239 0x17e0de82028087) (w 0x76c0b4842117e1 0x4040ca814d00be 0x1b6142808280bf 0x1cd435386a5171d)) (q (w 0x71c0e7802f0702 0x8a403d817502d2 0x4040ca805f0062 0x1ee549898c80bf) (w 0x1a7c39a86e5045e 0xbc37b8101032a 0x224c2d981cf0702 0x10ca040c033035a))) (q (q (w 0x22e04d8381032a 0x22c15b85b31525 0x2040df820d131a 0x1bdc13281010066) (w 0x25d402f89e3032a 0x98c39b405f8052 0x5340188169038e 0x40402f81fb0af2)) (q (w 0x206a018c029032a 0x190c416808304f2 0x17e31a863d0c92 0x732040c1fb00b5) (w 0x80a045c1dd009a 0x67411a4093839e 0x27a04dc1bf032a 0x26c14c816d028a))))) (q (q (q (q (w 0x24c0e681e5131a 0x29240f182b70b66 0xa2c4ba840b00b6 0x3ec0c5808b0066) (w 0xc4014808110d2 0x30fc1284031832a 0x360c0414093809a 0xbec15c80a30616)) (q (w 0x1b4437281c50412 0x7e429a409b832a 0x654218809b073e 0xa7204dc98f0c7a) (w 0x1340e7802f0d3e 0x24a053c40b1492 0x18f45e5409383ba 0x20c0e1827a8157))) (q (q (w 0xf841c084270156 0x259c4c780a70136 0x1244027805500a6 0x347c2b6846b090e) (w 0x540ca809f123e 0x7dc42780290062 0x76c0e1838080a7 0x314a04dc1950842)) (q (w 0x26c053c08300d2 0x76c10481f7109e 0x8c204dc1950842 0xbcc2ba80af0dce) (w 0x9a2055c49100ae 0x8e412a808300d2 0x26c4c780ab016f 0x8c0fb884f03c6)))) (q (q (q (w 0x65421081db0412 0x20c077898c8137 0x18f43248643131e 0x2ac04d891e8157) (w 0xa42bd80310842 0x14c09f813d13c6 0x18f422883788137 0x30e0ca81db0412)) (q (w 0x30c4c681ff014d 0x18f40ca81db0412 0x8240b48734814f 0x1a412182690d3e) (w 0x7fc03d40c38c7a 0x1bdc0618083003a 0xbc21580330b66 0x6544c780a7009a))) (q (q (w 0x247c0fb884f056e 0x15c17b8b1a803b 0x732026c02f04ae 0x2ba03dc6d30dd2) (w 0x15c118863305ee 0x76c104807b016e 0x213c0f18195009a 0x2304017404d83ee)) (q (w 0x13432480ab0106 0x26c00e86f90922 0x15ec4f1813d027e 0xc44ba819500a6) (w 0x7fc041401d8052 0x7600e805a809b 0x7ec2bc8cc10295 0xa40ca8031003a))))))) (q (q (q (q (q (q (w 0x1bdc132401d8e7e 0xa40ca801d0066 0xc639f8032803b 0x206c41186450001) (w 0x1b4437281cc80a7 0x81c0e1819c80af 0x65401889750002 0x6fc148805b803a)) (q (w 0x6540e681e50116 0xa8c590843080f7 0x80402d408b8702 0x15c01182650116) (w 0x7e40df8291032a 0x33b4017402380f6 0x8e01181cf0702 0x20c00e863f0001))) (q (q (w 0x246c0dc803080f7 0xc6040807b12ea 0x20400e808912e9 0x1ec00f805a80f7) (w 0x7432e8021044a 0x1c04280810046 0x7fc01040078062 0x18d40918a4d00e2)) (q (w 0x40400e88210002 0x1c30e802301f6 0x1ec000863d00f6 0x9544cb4007803a) (w 0xc7c010803d03fe 0x20c03880070046 0x404321864900be 0x7e31a802301f6)))) (q (q (q (w 0xac003873f131d 0x752003c01d005a 0x3714103402184aa 0x35c244802102fe) (w 0x1c00e802d0046 0x860388082800f 0x4c40038ae50225 0x7c015802301ae)) (q (w 0x5fc4344007803a 0x40406b802d000e 0x400e802301f6 0x1b02003c07b003a) (w 0xa04041401f8d02 0x153428f86c28047 0x192c6e2869703b2 0x192c56e8d488063))) (q (q (w 0x47c459403d818a 0x1db40738bb701ee 0xeb43a887a91126 0x25344c8830505b6) (w 0xe541948d5f0422 0x13f4360405b81da 0xe046a4868d00c2 0x153437b8ac3014a)) (q (w 0x16a02fc69703e2 0xca4031805904ee 0xb3a02cc2110c92 0x194c27f8d490336) (w 0x7c42a68b5d031e 0x26dc2ba405b8d2e 0x1bd434b848b00c7 0x7408a887080e3))))) (q (q (q (q (w 0x100c48f88b300b2 0x20c2b286f51822 0xf44c6805f132a 0x352443389670a9a) (w 0x1a5c0f8805b00e2 0x100c09488b2803b 0xf648f801d1302 0x192c018848105b9)) (q (w 0x1cd437086d1003a 0xc634b86f5007a 0x2b745fd89591a91 0xf439a870b0a9a) (w 0x4aa01ec6970dea 0x744c08031040e 0x1aea018c03d0ca6 0x12141c3403d89fa))) (q (q (w 0xb3202cc6f51826 0x15e40cc405b8636 0x1c64db8cb680bf 0x46427a80eb08b5) (w 0x63455f8a13021e 0x20a03dc1670422 0x111465b40818cba 0x13941688089888e)) (q (w 0x22e41384df09b2 0x1a04dc0070409 0x25401540a783ae 0x2ae2bc82d8812b) (w 0x321a05bc40105c1 0x1bdc0db40c38802 0x2fe37b80be81cf 0x32074c0f315f1)))) (q (q (q (w 0xc5c041400d81a2 0x3de110808281df 0x20a07dc1c30105 0x19640414101863e) (w 0x41e32980828207 0x20a088c1e70105 0x2140414113861a 0x1e603c8082810b)) (q (w 0x20a03ac0750105 0x88c041411984a6 0x1f603e80828253 0x20a09ac27d0105) (w 0xa0c041413d84f6 0x20e13f8082827f 0x9620a0c25f04b5 0x97c10f414584be))) (q (q (w 0x53612f836e8297 0x22a0afc25f0425 0x13430b41638e7e 0xc04060416d83ca) (w 0x5b20bac10102df 0x1d04045416d8206 0x3e42bc83b28117 0x139426f816310d2)) (q (w 0x111431540f989b2 0x1bd408384490d2e 0xb404a886882c7 0x22441480f9105e) (w 0x30441df40959046 0x2094165817f8806 0x20bc08a88ab0116 0x20b2045c82b01f2)))))) (q (q (q (q (q (w 0x110c0b6863f07d6 0x20a400080950892 0x58c41640f98112 0x3e440d80530c6e) (w 0x208c04488290002 0x14e43f899c8003 0x22607781290105 0x41a07cc0e51675)) (q (w 0x1b843158633028a 0x10c20b1cd010d2e 0x44c151416d8222 0x204260418181de) (w 0x40c3624187810a 0x62e2a2867f0202 0x6363a080311269 0x8a0c7c6b303e1))) (q (q (w 0x224a011c06d0266 0x6344ca4133968a 0x4aa0cac56502a6 0x4ae0ca898f0c7e) (w 0x6564ba81171125 0x4044ba80c10265 0x1c2b28153132a 0x36da060c12b0602)) (q (w 0x261818c470012 0x54c4ca80c100fd 0x744c7407f8aca 0x2c444ca401d926a) (w 0x12cc2b540c1831a 0x6841e6812b8956 0x2946a48555172a 0x682099c2ab0dee)))) (q (q (q (w 0x1b12099c13308be 0x4a434086150256 0x1746a485550406 0x1d0410b89350202) (w 0x18d437b8133132a 0x18f44b3863f063a 0x21c202ec0c1131e 0x1fe48f807f023a)) (q (w 0x17603f805d0051 0x2e7403fc1151165 0x1d2a060c91f02a6 0xca40748bdb023e) (w 0x26344ba85f5123e 0x2e7415588311166 0x1744a6801d0e8a 0x1c0a9870f0816))) (q (q (w 0xc9a00ec0c110e2 0x54c00e80c18dee 0x31b4092800c803b 0x10dc459830104ee) (w 0xf2c1888401017e 0x29c07088930776 0xcfc013897501e2 0x263c4c8832912c2)) (q (w 0x4c41ca85650062 0x1fa013c91f000e 0x21c448f81cf017e 0x33b2053c995004e) (w 0x4ae1dd80e98802 0x247c053832d1126 0x9e4ca802710e2 0x224c08a828d1165))))) (q (q (q (q (w 0x23e19486f7011e 0x284a053c6f70519 0x9dc006820f0526 0x494194824318da) (w 0x29c4598175023e 0x1594018898f1322 0x23e047819510e2 0x4040b6840300fd)) (q (w 0x31e203fc00710e2 0x49639b83f50dc6 0x1fc08a88b30806 0x263c047800710e2) (w 0x9c48f86f70062 0x7402e813b132a 0x8b427e80ce803b 0x1c14341838d0e4e))) (q (q (w 0x12dc2fd402783ba 0xa1c5ca8031870a 0x3524680829516be 0x1c1411e81dd004e) (w 0x26540a986f7014a 0x263c636891e80ff 0x54c5ca8d0107c2 0x1fe4ca807f0e0a)) (q (w 0x29cc5af81390495 0x259a047c6f70b76 0x20442a1867b0036 0xf5c4b080cf0542) (w 0x1a0c51e8975072a 0x2e40478d4909d6 0x224c48f832917b6 0x1bdc0528705129a)))) (q (q (q (w 0x2c444c785f5126a 0x25d205cc99502a6 0x263405c891f1a32 0x1a7c1eb40b9926a) (w 0xb9408182e31126 0x1bdc05c867d0556 0x26540a9897500fe 0x2d7c01886ec80ff)) (q (w 0x35242aa8b95052a 0x1fc11e81dd004e 0x1c1405286f71622 0x24d43a0899502a6) (w 0x7c200ec05d003a 0x9c1168ba10d3e 0xc606080a50dee 0x221c2cf8a811261))) (q (q (w 0x30405289b901ea 0x309a02ec2ab0062 0x53c613407f892a 0x130a05cc1f10d22) (w 0x4ce1bf8495010a 0x15ec09cca870ac5 0x45448941338266 0x229c09988650277)) (q (w 0x1bdc36280ef017e 0x24c444380f10c3a 0x204668892e8267 0x13f449880f10266) (w 0x2e45d08683004e 0x24dc37b86370bea 0x3d4443859f00ba 0x1a0c01e414f814a)))))))) (q (q (q (q (q (q (q (w 0x1a5c08381f11742 0x2945be814f1272 0x1cb201ec00100ba 0x7c45d0868305c6) (w 0x29437b8697020e 0x46c78132829f 0x24c444385ab01e2 0x4cc2a181388267)) (q (w 0xf5c44380f10b56 0x24e405282e30d3e 0x24c437b80270d06 0x4cc04083bc8267) (w 0x29437b86830e5a 0x4ce0a780010aae 0x1a7c1c881650811 0x2e840f88b950b3a))) (q (q (w 0x1bdc382803d0266 0x1740008557014a 0x24e42fa80b8807b 0x24dc32287051a02) (w 0x3b46ea40b980ba 0x2a0c4438a3d072a 0x2e45d080271262 0x29437b8937007a)) (q (w 0x18a465b403d80ba 0x40436086c50102 0x52c02d82028173 0x1cb427e85090172) (w 0x155c02e86830126 0x24e01e80c10002 0x35205cca831109 0x2642a78011020a)))) (q (q (q (w 0x4618d814b00b6 0x26604f84ad184d 0x1fc00880810d8a 0x1a142dd85970dae) (w 0x80c13880610636 0x24c00c8b951a02 0x2e7406180c10162 0x1c140008557007a)) (q (w 0x4602e80a50dee 0x80c08080f70105 0x8a01ec07d0102 0x219410d80d90412) (w 0x11401e89371272 0x8e24d808100fa 0x357a01ec4950739 0x25e443a899701d6))) (q (q (w 0xf40118a770486 0x2945ca83e1013a 0x24e2011c32900ba 0xe3406089370662) (w 0x28942b780130daa 0xf605286f70e0a 0x25e44b5829f132d 0xf42bd8a770486)) (q (w 0x24c201ecb9507c2 0x3042cf893702fa 0x4c36a838d0496 0x1bdc24a8c270aea) (w 0xcac63e407f814a 0x15ec0408a250026 0x1bdc01e807900fe 0x47c006403d814a))))) (q (q (q (q (w 0x48413380470416 0x1aec362869105f6 0x8a006cc6d0486 0xa4008805d007a) (w 0x8e00e87430122 0x217401ec0b91235 0x1842dd803c808f 0x244c02380130406)) (q (w 0xa400880a50046 0x8e00e87430122 0x4c14382030529 0x8f40ee823b004e) (w 0x29437b85fb0046 0x244014801100ba 0xa45e0801d0e86 0x8fc50940118122))) (q (q (w 0xb5c66889188047 0xbc450940238046 0x25da011c0231242 0x11ac0118979139a) (w 0x1a4431a8081196e 0x8240a586c10d8a 0x1424051805b0636 0x5ac36a859f09fa)) (q (w 0x21741c6872d0dae 0x17426d8683004e 0x1bdc38280c3173a 0x82409e40278182) (w 0x8418080dd007b 0x45411c824710da 0x25ec457888f14ee 0x11e01f891b12f2)))) (q (q (q (w 0x27344b582df19a1 0x16e613846b143e 0x18dc2bd811510e9 0x16e02d812307c6) (w 0x16e02d82d70abd 0x2e745e0800f002a 0x2e5413881f10d22 0x16ec2cf86f7144a)) (q (w 0xf203cc20300c2 0x15ec613802300aa 0x45443980210602 0x11c03c88b51242) (w 0xc6c1f08b9d1782 0x2e5413886f7144a 0x80c03085bb0b3e 0x265c63689208043))) (q (q (w 0x246c0aa89788047 0x16ec010802300b6 0x34413880610b3e 0x80c512869107c2) (w 0x9c00b81f1172a 0x5405286f7173a 0x1740088bc1001e 0x743a180910052)) (q (w 0x19ec5438bfc8043 0x5c06784eb0a86 0x221c408808f07ae 0x258412682150542) (w 0x1cb41ca891314de 0x24ac01f86f70e0a 0x24dc5e089390536 0xe2c2ce4023814a)))))) (q (q (q (q (q (w 0x5c2aa8b9516be 0x8c3428683017e 0x8e05286f70e0a 0xa1c5ca838916bd) (w 0x1a0c39180bf002e 0x9e05286f70d0a 0x8c2cf80f50465 0x27da011c0a500ba)) (q (w 0x7740188249004e 0x17ec01089310046 0xa402e80111782 0x7439f87430122) (w 0x8607d83808023 0x434011c1151251 0xc601188bc804f 0xf60a0807313c9))) (q (q (w 0xfe45e802310f5 0x10d2023c077014e 0x7b40b78929057a 0x1cfc4d18c33008e) (w 0x1a5c013c02700ab 0x1dc05388bd0d82 0x22f202dc73f1866 0x30cc03b80a7004e)) (q (w 0x60c08340278e7e 0xe6c35e8b6716b2 0x25c442b80270d2e 0x1cfc02d85430a92) (w 0x5c28f806280bb 0x1ce37b81f10d82 0x30cc2c28055000d 0x5c37b8a250d2e)))) (q (q (q (w 0x1dc02e80730d3a 0x26400e873f0022 0x1cc34e805b002e 0x1cfc008807700ba) (w 0x309c00b4055803a 0x16e00a800f143e 0x12f44ce807b00e9 0x1aac02d85030cfe)) (q (w 0x287c24d802b0d52 0x17600a8077001e 0x2b744ce807b0101 0x1740f880170cfe) (w 0x17624d80770056 0x1a5c43381f1002d 0xe045478d9280e7 0x1a5c0f880170d0e))) (q (q (w 0x1cfc03b8c33004e 0x1a74246806280f3 0x124415340638dee 0x9c14b80c304ae) (w 0x1bdc02a806300f2 0x1cfc0088c3300ee 0x90c4944027803a 0x268c31f806904d6)) (q (w 0x25c401e804680ab 0x1a7442b80af00aa 0xc442a684dd0646 0x1bdc01382fb0202) (w 0x1cfc6198077014e 0x30cc0958011003a 0x30d2013c01d0022 0x44459f8057022a))))) (q (q (q (q (w 0x2a040868033005e 0x227402086f701d2 0x43201ec0771252 0x11e0158a8302ce) (w 0xf42028a810135 0xf644e804112e2 0x309c45e80c905d1 0x43449481150486)) (q (w 0xe6c4d1863f1502 0x1dc0078a1f008e 0x1a44029400f802a 0x4fc35e804d0472) (w 0x434088805d00da 0x1cc4d1892900ea 0x1dc04081010016 0x227401e800f1502))) (q (q (w 0x30cc39f80270082 0x445f9801d0022 0x5fc45e400f803a 0x740088bf2802b) (w 0x183c27c8ab8804f 0x3841208a930eae 0x8445428a7701e6 0x26745ac8b6712e2)) (q (w 0xa940a282b5033e 0x30441f083810802 0x24a404d895f0d2e 0x614006403d80ee) (w 0x10d44b881970d66 0xeec064867f117a 0x227405e80a703da 0x189c2358a83184e)))) (q (q (q (w 0x1ce4348869f0d3a 0x9d453b899d07c2 0xf44d1863f0486 0x269404d887b1252) (w 0x3603b86f70056 0x1b8c0a886570195 0x30d400a80bf018e 0x90c0298115117a)) (q (w 0x1bdc34886971346 0x30aa00ac0770e72 0x3449480150806 0x44619873f004e) (w 0x332006c00f003a 0x2b7405e800b0b0a 0x1a5c0838bfb03e2 0x1b0a00ac0770202))) (q (q (w 0x2672013c69d019a 0x25c4339867f0036 0xe0407d81348057 0x444017816d04ba) (w 0x19c085803d8202 0x1b142a4885702c2 0x2f456e869f0056 0x25c42c2809f004e)) (q (w 0x544d180770202 0x51c10140158262 0x8c61a40278202 0x8e03b86f70e16) (w 0x1dc01180270179 0x5600a81010016 0x307c42b826d0061 0x2d6466e89710222))))))) (q (q (q (q (q (q (w 0x5431a81030102 0x5b401081da802b 0x544bf40218222 0x30cc006800f0e7e) (w 0x2da007c01d0022 0x2a0444e4015846e 0x104080816f0047 0x26c43d816f12fe)) (q (w 0x30cc0068101001e 0x3600e873f0022 0xe08381190005 0x22a007c2431555) (w 0x16dc00980170032 0x43c01240118b7a 0x27341d388730ac2 0xca4022857508d6))) (q (q (w 0x36c443a401d82ba 0x244014801d132e 0x1244bc401d8246 0x2e541f0801c804b) (w 0x78436a89b90d22 0x50c2bc8d530d3e 0x1c1468086f70496 0x34052801119ca)) (q (w 0x273200ec0910052 0x1a444b4896b0236 0x572013c1231aa6 0x68c44b402b801e) (w 0x3401580b310ea 0x94013801d0246 0x78436a81430af2 0x4467289b90496)))) (q (q (q (w 0xf8468086910d3e 0x1c1437b8d53014a 0x244014800d172a 0x1a41838288803b) (w 0x17cc65a86bc804f 0x41c34d80030226 0x24c4002891a8007 0x21945438cdc800b)) (q (w 0x18410e402b9372 0x7840a185790056 0x2940088ce50496 0x2e5437b8d5305ea) (w 0x7400280910052 0x15145d04005801a 0x179c5b181268023 0x24a200ec57901ce))) (q (q (w 0x215c0f9889d1a32 0x21ec00682c70396 0x1b12015c741000a 0x106081868101de) (w 0xc602080bf0061 0x215a022c0050e82 0x15142a880bd00de 0x9c49440478a52)) (q (w 0x39444e81f310ae 0x6c43a08045183a 0x9e00680050bda 0x36c44e81f310ad) (w 0x1d044af800d016a 0x34bc00d82b1000a 0x236c55c40498bea 0x12460e88d30072))))) (q (q (q (q (w 0x6c697889f0562 0x6c4013899d0bea 0x25c44af800d0bda 0x11a013c0050e82) (w 0xac01380398a7a 0x25c41ef801d10f6 0x343a080251346 0x4200ec0050dee)) (q (w 0x15e407385e716c6 0x244c08a88a68023 0x3074013c041017e 0xae00685ed0362) (w 0x14f45d085550321 0x19c07181370376 0xac2a285511086 0x340758db1126e))) (q (q (w 0x39409d8176808f 0xae00685ed0056 0x24dc5fe87190ab9 0x1449f802b150e) (w 0xae49788650c7a 0xdc16680f9044d 0x19c498820105ce 0x2a1c2544037925e)) (q (w 0x1aac1c882a3006e 0x19c251869f0d5e 0x210c2aa81f1031e 0x14f42a285511742) (w 0x2194023802b0a52 0x24bc49c863d0022 0x1bdc006801d1262 0x16fc08480bc8023)))) (q (q (q (w 0xcc073802303de 0x1d042cf800d0af2 0x2ec004401d800a 0x90c1fa828908ea) (w 0x257c022892900d6 0x260028741134a 0x22011c18912e1 0x7443d80230072)) (q (w 0x944d1897107be 0x1437b800d0e82 0x562004c0110b3e 0x7600685791502) (w 0x1852011c53d0351 0x244a015c103009a 0xf84543802b001e 0x26dc39b855d0d22))) (q (q (w 0x140428389bb0dc6 0x39c0118ba1003a 0x167c37b800d0af2 0x18f449880050022) (w 0x76004892f1272 0x5341ea820902d1 0x1ccc06b88651226 0x1bdc607869d0abe)) (q (w 0x3443281570b3e 0x1449f80270872 0x303c2e3402b90ca 0x177c29e8545013e) (w 0x24e400e8ad10056 0x167c0048931125e 0x26002800d0022 0x4626682ef0001)))))) (q (q (q (q (q (w 0x118c2308a250b8d 0x2040c38085143e 0x5c42a585770dee 0x34e44ce401d83de) (w 0x94019889d01e2 0x5c400881ef0e82 0x2466a8ce5003a 0xb5200ec00d000a)) (q (w 0x4449b802b8bea 0x7414d893902e2 0x3400481710022 0x342a580308023) (w 0x5ea00ec00510f6 0x7449483f508d6 0x167c2a585770cae 0x76006800519ca))) (q (q (w 0x3400e802b1339 0xc4203401d800a 0x268c43d801d0c7e 0x242a58741004a) (w 0x76008800d000a 0x9c012c1491225 0x9e432800d0a96 0x403e8d8f08c5)) (q (w 0x121c44380e50876 0x20446780d3181e 0x33942cf854b0aee 0x944988005001a) (w 0x24e4432800d004e 0x260048011003a 0x2403b87410075 0x3fa004c005001a)))) (q (q (q (w 0x257405e40118d9e 0x2a3a00ec64b018a 0xc0c0862b1512 0x1b8437a8697020e) (w 0x7bc65d40038e1a 0x15e4011889d017a 0x1dc4bf82c701e2 0x22f2011c97f150a)) (q (w 0x68c44e811503be 0x24a400680050e82 0x2d9c0018023021a 0x744ce8d0116b2) (w 0x25c44bf80770d2e 0x343a08009083e 0x122c2ba4003800a 0x1dc4db8003017a))) (q (q (w 0x2437a8697083e 0x1cca001c741000a 0x19440d78a8b01be 0x34001801d8a96) (w 0xe00486f50d2e 0x5da011c64b12b9 0x6c460e80e5022a 0x17b42bc88651226)) (q (w 0xcbc498892f0bce 0x242a280030076 0x10bc1754025801a 0x221c3608173015a) (w 0x942cf8c0f0a0e 0x15140118a87126e 0x24c449f841f1742 0xcbc34b80110e72))))) (q (q (q (q (w 0xc680870d0dca 0x460028009001a 0x984176805102c5 0x1b84008848b0c66) (w 0x3401d8d010e72 0xc00486f50d2e 0x2434b86f5003a 0x4544e34003801a)) (q (w 0xca41a08395086a 0x25fc43d8929058e 0x102c002800d0baa 0x7f40c940098006) (w 0x761808d208023 0x26001800d0012 0x2ac07383a90ad9 0x100c01f85790772))) (q (q (w 0x1400680770012 0x252004c0030202 0x8e0098019002e 0x218c43985f51a79) (w 0x36c4490402590ea 0x36c444a40279236 0x7d465d402b911e 0x9c196802b0063)) (q (w 0x15e4011818b004a 0x1b8c37d870b1376 0x2400186f70e6e 0xe62015c00d1a22) (w 0xce0148043005a 0x40400e85d50056 0x2232015c00d0006 0xe541d682cd012e)))) (q (q (q (w 0x284c1a086870412 0x1cdc101870b0046 0x3ac19480290dee 0x258c48c886b005a) (w 0x34688801d0056 0x7600480030202 0xae02f80e70045 0x13c4e6808910e5)) (q (w 0x35ac357869108d6 0xde21181f1184e 0x1b0443986730035 0x8c29e869d0082) (w 0x8e408b8859006e 0x21b443a886314ee 0x2841f080090202 0xc015801d0702))) (q (q (w 0x112c2b0401b801a 0x40c09486810c2a 0x9e48d812d004e 0x9c08a8315115d) (w 0x100c004802b0036 0x34001801d0702 0x21cc3888a928037 0x22ba012c86d004a)) (q (w 0x9401381150626 0x2400d80ab0316 0xc00e83810806 0xb41c14009801a) (w 0x342ea80290086 0x9608a886a8037 0x22b401280ab0055 0x100c00d80091232))))))))) (q (q (q (q (q (w 0x26001800d003a 0xc6c37e8b451109 0x24a448d8203052e 0x57c0068003000a) (w 0x1cdc3858022803b 0x22da011c6f71a22 0x9e43a8025822a 0x8c1f0840318da)) (q (w 0x34001802b003a 0x1bf442c402b8012 0x21ec4368535022e 0xde0018005001a) (w 0x225a01cc6f70249 0xee4d18875065a 0x31b401fc3e10071 0x2ac00e80310076))) (q (q (w 0xc002800d0056 0xfd2015c009161a 0x10c016896308e2 0x2c34015802901fa) (w 0x2600685d50012 0xae676802f02d9 0x97409e8229010d 0x4437e81db167e)) (q (w 0xe0420080fb039e 0x4440808007001a 0x40401580090006 0x232008c0030012) (w 0x1cdc38581790072 0x69a015c6f71a22 0x1bdc21185550a52 0x1b0c00f8b808077)))) (q (q (q (w 0x221200fc53d0d3a 0x23401d80a9025e 0x218c48c83f700d6 0xe0418d801f1236) (w 0x240038b0d0056 0x7e00680110006 0x3c235869100e1 0x100c013800f87ea)) (q (w 0x1c015801f07c2 0x4458680030012 0x6c40d98bcc803f 0x80c60e831b039e) (w 0x218c48c80a9110a 0x4400480071236 0x34001801f0062 0xbc1228c1c804f))) (q (q (w 0x25e443a82ff0a6a 0x1cdc01c870d12d6 0xc00386f719da 0x4bc44b402b961a) (w 0x25ac4bc887505fe 0xf84201800f116e 0x7c01880270056 0x1c0068011161a)) (q (w 0x1c01980030012 0xc00685d50012 0x5c00980008013 0x2b7429e80018032) (w 0x107c083810117f6 0x304400440118d2e 0x5e34b80708027 0x42a286870d81))))) (q (q (q (q (w 0xc6c00d80170916 0xc00983810806 0x2434b800d083e 0xb40e8886c8003) (w 0x340008cd50052 0x4e08e80428013 0x175466a80290012 0x4d2004c001001a)) (q (w 0x16c011825d084a 0x12c10180cb058a 0x1b0c34f800b199e 0x2e040854b0202) (w 0x4005815b0069 0xc00481fb03d6 0x7ec00e400b801a 0xc006800b0012))) (q (q (w 0x7ec0af8036802f 0x66004800d0006 0x358409b811500c9 0x80c14c80170032) (w 0x540fe81eb0362 0x7d400581fb02be 0x14001800d0012 0xa40098034800b)) (q (w 0x42ea80050017 0x34001800903f6 0x8459f803c800b 0x1b0c34f802f0dfa) (w 0x152c04081010022 0x1c000800d0222 0x2102004c003000a 0x218c48d80a9148e)))) (q (q (w 0x18fc01f800e8023 0x7f40088875001f 0x16466a81b103ea 0x2400680010aee) (w 0x4e0018005000e 0x44165800f0049 0x33540d881f503fa 0x34000857700b2)) (w 0xc00280070012 0x342ea800b0026 0xc00280070002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h11 h28 h41 h44 h58 h59 h60 h64 h81 h91 h106 h111 h120 h127 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z836 1) 21),(R u127 Z1588 127),Z2551⟩,⟨⟨Z185,Z3943,Z185,Z185⟩,Z1039,Z1797,(R u120 Z2792 120)⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1190,(R u101 Z1936 101),(R u57 Z3124 57)⟩,⟨⟨(R Z692 u142 142),Z4124,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u21 Z1467 21),(R (R Z2272 u106 106) u124 124),Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,Z921,Z1635,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z326 u5 5),Z3963,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1073 85),(R (R Z1839 u44 44) u164 164),(R u120 Z2842 120)⟩,⟨⟨(R u11 Z525 11),(R Z4057 u91 91),(R u11 Z525 11),(R u11 Z525 11)⟩,(R u120 Z1227 120),(R u101 Z1987 101),Z3192⟩,⟨⟨(R u11 Z743 11),Z4149,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1511,Z2330,Z3505⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R Z3902 u91 91),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z944,(R u37 (R u1 Z1678 1) 37),Z2657⟩,⟨⟨Z403,Z3983,Z403,Z403⟩,(R u85 Z1107 85),Z1869,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z611,Z4079,Z611,Z611⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2048,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z788,Z1533,Z2371,Z3603⟩⟩,⟨⟨⟨Z156,Z3923,Z156,Z156⟩,Z990,Z1751,Z2700⟩,⟨⟨Z469,Z4019,Z469,Z469⟩,(R u21 Z1144 21),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z651,Z4100,Z651,Z651⟩,Z1431,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3372⟩,⟨Z808,Z1553,Z2474,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,Z883,(R Z1600 u91 91),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z190,Z3947,Z190,Z190⟩,(R u21 Z1046 21),Z1801,Z2796⟩,⟨⟨(R Z510 u106 106),Z4042,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1206 u56 56),(R u101 Z1940 101),(R u121 Z3138 121)⟩,⟨⟨Z718,Z4128,Z718,Z718⟩,(R u85 Z1484 85),(R u37 Z2278 37),Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3869,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,Z1644,Z2626⟩,⟨⟨Z343,Z3967,Z343,Z343⟩,(R u21 Z1078 21),(R (R Z1844 u44 44) u164 164),(R u120 Z2886 120)⟩,⟨⟨(R u11 Z531 11),(R Z4063 u91 91),(R u11 Z531 11),(R u11 Z531 11)⟩,(R u57 Z1239 57),Z2011,(R Z3206 u128 128)⟩,⟨(R Z771 u75 75),Z1517,Z2341,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3906,(R u1 Z104 1),(R u1 Z104 1)⟩,Z956,(R u101 (R u65 Z1704 65) 101),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z414 1),Z3990,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1111 85),(R u37 Z1875 37),(R u57 Z2925 57)⟩,⟨⟨(R Z615 u75 75),Z4083,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1328,(R u120 Z2053 120),Z3318⟩,⟨Z792,Z1539,Z2383,Z3609⟩⟩,⟨⟨⟨Z160,Z3927,Z160,Z160⟩,(R (R Z1013 u28 28) u148 148),(R Z1763 u106 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z474,(R Z4023 u106 106),Z474,Z474⟩,(R u85 Z1157 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R Z665 u69 69),Z4106,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1442 u91 91) u124 124),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3385⟩,⟨Z812,Z1559,(R Z2483 u111 111),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,(R u64 Z1615 64),Z2588⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1053 21),Z1811,Z2806⟩,⟨⟨(R u11 Z516 11),Z4048,(R u11 Z516 11),(R u11 Z516 11)⟩,(R u120 Z1217 120),(R u37 Z1960 37),(R u64 Z3161 64)⟩,⟨⟨Z722,Z4135,Z722,Z722⟩,(R u85 Z1493 85),(R u37 Z2296 37),Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3888,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z930 u81 81),(R Z1654 u128 128),Z2645⟩,⟨⟨(R Z352 u69 69),Z3971,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1083 21),Z1853,(R u120 Z2892 120)⟩,⟨⟨Z565,(R Z4068 u106 106),Z565,Z565⟩,Z1256,Z2024,(R Z3210 u128 128)⟩,⟨Z777,Z1521,Z2347,Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3910,(R u65 Z126 65),(R u65 Z126 65)⟩,Z968,Z1726,(R u120 Z2679 120)⟩,⟨⟨(R u65 Z449 65),Z3999,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1130 21),(R u37 Z1880 37),(R u121 Z2931 121)⟩,⟨⟨Z621,Z4087,Z621,Z621⟩,Z1337,(R u120 Z2057 120),Z3323⟩,⟨Z798,Z1543,Z2400,Z3635⟩⟩,⟨⟨⟨Z175,Z3931,Z175,Z175⟩,Z1017,Z1773,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R u85 Z1168 85),(R u37 Z1908 37),(R u121 Z2979 121)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1447,(R Z2220 u75 75),Z3417⟩,⟨Z817,(R Z1575 u63 63),(R Z2487 u128 128),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3821,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,(R u64 Z1626 64),Z2592⟩,⟨⟨(R Z295 u69 69),Z3955,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1062 85),Z1817,(R u120 Z2838 120)⟩,⟨⟨(R u11 Z520 11),(R Z4053 u91 91),(R u11 Z520 11),(R u11 Z520 11)⟩,Z1222,(R u37 Z1971 37),(R u64 Z3172 64)⟩,⟨⟨(R u11 Z735 11),Z4142,(R u11 Z735 11),(R u11 Z735 11)⟩,Z1503,(R u101 Z2320 101),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z936,(R Z1658 u128 128),Z2650⟩,⟨⟨(R Z375 u136 136),Z3975,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1103 85),Z1865,(R u120 Z2901 120)⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,Z1294,Z2042,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z781,Z1527,Z2359,Z3559⟩⟩,⟨⟨⟨Z141,Z3918,Z141,Z141⟩,(R (R Z983 u81 81) u91 91),Z1732,(R u120 Z2686 120)⟩,⟨⟨Z462,Z4006,Z462,Z462⟩,(R u21 Z1140 21),(R u101 Z1890 101),(R u121 Z2935 121)⟩,⟨⟨(R Z644 u5 5),Z4091,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u11 Z1353 11),(R u121 Z2109 121),Z3328⟩,⟨Z803,Z1547,Z2439,Z3642⟩⟩,⟨⟨⟨Z181,Z3935,Z181,Z181⟩,Z1035,Z1785,(R Z2776 u56 56)⟩,⟨⟨Z486,(R Z4034 u91 91),Z486,Z486⟩,Z1180,(R u37 Z1913 37),(R u121 Z3039 121)⟩,⟨⟨Z684,(R Z4117 u106 106),Z684,Z684⟩,(R u21 Z1458 21),Z2256,Z3427⟩,⟨Z821,(R Z1579 u63 63),(R u121 Z2516 121),Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R u1 Z842 1) 21),(R u127 Z1589 127),Z2557⟩,⟨⟨Z186,Z3944,Z186,Z186⟩,Z1040,Z1798,(R u120 Z2793 120)⟩,⟨⟨(R Z507 u106 106),(R Z4039 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1193,(R u101 Z1937 101),(R Z3129 u63 63)⟩,⟨⟨(R Z695 u142 142),Z4125,(R Z695 u142 142),(R Z695 u142 142)⟩,(R Z1470 u157 157),(R (R Z2273 u106 106) u124 124),Z3449⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3865,(R u1 Z40 1),(R u1 Z40 1)⟩,Z922,Z1637,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z1840 u44 44) u164 164),(R u127 Z2849 127)⟩,⟨⟨(R u11 Z528 11),(R Z4058 u91 91),(R u11 Z528 11),(R u11 Z528 11)⟩,(R u120 Z1228 120),(R u101 Z1996 101),Z3201⟩,⟨⟨(R Z748 u143 143),Z4152,(R Z748 u143 143),(R Z748 u143 143)⟩,Z1512,Z2335,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3903,(R u1 Z92 1),(R u1 Z92 1)⟩,Z945,(R u101 (R u65 Z1692 65) 101),(R u60 Z2661 60)⟩,⟨⟨Z404,(R Z3985 u91 91),Z404,Z404⟩,(R u85 Z1108 85),Z1870,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z612 u75 75),Z4080,(R Z612 u75 75),(R Z612 u75 75)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 Z2049 120),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z789,Z1536,Z2375,Z3604⟩⟩,⟨⟨⟨Z157,(R Z3924 u91 91),Z157,Z157⟩,Z992,Z1754,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z471,Z4020,Z471,Z471⟩,(R u21 Z1145 21),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z654,(R Z4103 u106 106),Z654,Z654⟩,Z1432,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3375⟩,⟨Z809,Z1554,Z2476,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3773,(R u1 Z10 1),(R u1 Z10 1)⟩,Z894,Z1606,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z191,Z3948,Z191,Z191⟩,(R u21 Z1048 21),Z1808,Z2797⟩,⟨⟨(R Z511 u106 106),Z4043,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1213,(R u101 Z1941 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z719,Z4131,Z719,Z719⟩,(R u85 Z1487 85),(R u37 Z2284 37),Z3473⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3870,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1646,Z2641⟩,⟨⟨(R Z347 u69 69),Z3968,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1080 21),Z1845,(R u120 Z2888 120)⟩,⟨⟨(R u11 Z532 11),Z4065,(R u11 Z532 11),(R u11 Z532 11)⟩,(R u57 Z1242 57),Z2016,(R Z3207 u128 128)⟩,⟨(R (R Z772 u75 75) u111 111),Z1518,Z2342,Z3524⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3907 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,Z959,Z1712,(R u120 Z2674 120)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3993,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u85 Z1112 85),(R u37 Z1876 37),(R u57 Z2927 57)⟩,⟨⟨(R Z616 u75 75),Z4084,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1331,(R u120 Z2054 120),Z3319⟩,⟨Z794,Z1540,Z2387,Z3612⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,(R (R Z1014 u28 28) u148 148),Z1765,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z475,Z4024,Z475,Z475⟩,(R u85 Z1159 85),Z1905,(R u121 Z2944 121)⟩,⟨⟨(R Z666 u69 69),Z4107,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1443 u91 91) u124 124),(R Z2217 u111 111),Z3390⟩,⟨Z813,Z1561,(R (R Z2484 u111 111) u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,Z1620,Z2589⟩,⟨⟨(R Z272 u5 5),Z3952,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1057 21),Z1813,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R u11 Z517 11),(R Z4050 u91 91),(R u11 Z517 11),(R u11 Z517 11)⟩,(R u120 Z1218 120),(R u37 Z1961 37),(R u64 Z3162 64)⟩,⟨⟨Z723,Z4136,Z723,Z723⟩,Z1496,(R (R Z2299 u41 41) u173 173),Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3892,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z931 u81 81),(R Z1655 u128 128),Z2646⟩,⟨⟨Z353,Z3972,Z353,Z353⟩,(R u21 Z1084 21),Z1855,(R u120 Z2895 120)⟩,⟨⟨(R u11 Z566 11),Z4069,(R u11 Z566 11),(R u11 Z566 11)⟩,(R u121 Z1268 121),Z2029,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z778,Z1524,Z2348,Z3547⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3911,(R u65 Z127 65),(R u65 Z127 65)⟩,Z969,Z1727,(R u120 Z2680 120)⟩,⟨⟨(R u65 Z450 65),Z4001,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1131 21),(R u37 Z1885 37),(R u121 Z2932 121)⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,Z1338,Z2059,Z3325⟩,⟨Z800,Z1544,(R Z2406 u63 63),Z3637⟩⟩,⟨⟨⟨Z176,Z3932,Z176,Z176⟩,Z1023,Z1774,Z2753⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,(R u85 Z1169 85),(R u37 Z1910 37),(R u121 Z2981 121)⟩,⟨⟨Z677,(R Z4114 u106 106),Z677,Z677⟩,(R u21 Z1449 21),(R (R Z2221 u75 75) u111 111),Z3418⟩,⟨Z818,(R Z1576 u63 63),Z2488,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3823,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z906,(R (R Z1627 u28 28) u160 160),Z2593⟩,⟨⟨(R Z296 u69 69),Z3956,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1064 85),Z1818,(R u120 Z2839 120)⟩,⟨⟨(R u11 Z521 11),(R (R Z4054 u91 91) u106 106),(R u11 Z521 11),(R u11 Z521 11)⟩,(R u120 Z1223 120),(R u37 Z1972 37),(R u64 Z3174 64)⟩,⟨⟨(R u11 Z736 11),Z4143,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1506,(R u101 Z2322 101),Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3898,(R u65 Z70 65),(R u65 Z70 65)⟩,Z941,Z1659,Z2651⟩,⟨⟨(R Z376 u136 136),Z3976,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1104 85),Z1866,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z603,Z4073,Z603,Z603⟩,Z1296,(R u120 Z2043 120),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z782,Z1529,Z2365,Z3560⟩⟩,⟨⟨⟨Z151,Z3919,Z151,Z151⟩,(R (R Z984 u81 81) u91 91),Z1734,Z2689⟩,⟨⟨Z463,Z4013,Z463,Z463⟩,(R u21 Z1141 21),(R u101 Z1891 101),(R u121 Z2936 121)⟩,⟨⟨Z645,Z4092,Z645,Z645⟩,(R u11 Z1355 11),Z2135,Z3351⟩,⟨Z804,Z1548,(R u64 Z2451 64),Z3644⟩⟩,⟨⟨⟨Z182,Z3938,Z182,Z182⟩,Z1036,Z1787,(R Z2777 u56 56)⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,Z1182,(R u101 Z1932 101),Z3105⟩,⟨⟨Z688,(R Z4118 u106 106),Z688,Z688⟩,(R u21 Z1461 21),Z2258,Z3428⟩,⟨Z822,Z1582,(R Z2537 u81 81),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R u1 Z847 1) 21),(R u127 Z1595 127),Z2560⟩,⟨⟨Z187,(R Z3945 u91 91),Z187,Z187⟩,Z1041,Z1799,(R u120 Z2794 120)⟩,⟨⟨(R Z508 u106 106),Z4040,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1194,(R u101 Z1938 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z698,Z4126,Z698,Z698⟩,(R u85 Z1475 85),(R (R Z2275 u106 106) u124 124),Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,Z923,Z1638,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z334,(R Z3965 u91 91),Z334,Z334⟩,Z1076,(R (R Z1842 u44 44) u164 164),(R u127 Z2850 127)⟩,⟨⟨(R u11 Z529 11),(R Z4059 u91 91),(R u11 Z529 11),(R u11 Z529 11)⟩,Z1229,(R u101 Z2000 101),Z3204⟩,⟨⟨Z752,Z4158,Z752,Z752⟩,Z1513,Z2336,Z3517⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3904,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z946,(R u101 (R u65 Z1698 65) 101),(R u60 Z2662 60)⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z613 u75 75),(R Z4081 u106 106),(R Z613 u75 75),(R Z613 u75 75)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2051 120),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨Z790,Z1537,(R Z2377 u106 106),Z3606⟩⟩,⟨⟨⟨Z158,Z3925,Z158,Z158⟩,Z1001,Z1757,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z472,Z4021,Z472,Z472⟩,(R Z1154 u151 151),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z657,Z4104,Z657,Z657⟩,Z1434,Z2170,Z3376⟩,⟨Z810,Z1556,Z2479,Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3774,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1609,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z247,Z3949,Z247,Z247⟩,(R u21 Z1049 21),Z1809,Z2799⟩,⟨⟨(R u11 Z513 11),Z4044,(R u11 Z513 11),(R u11 Z513 11)⟩,(R u120 Z1215 120),Z1958,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z720,Z4133,Z720,Z720⟩,(R u85 Z1488 85),(R u37 Z2285 37),Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3871,(R u65 Z62 65),(R u65 Z62 65)⟩,Z927,Z1649,Z2642⟩,⟨⟨(R Z349 u69 69),Z3969,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1081 21),Z1849,(R u120 Z2889 120)⟩,⟨⟨(R u11 Z533 11),Z4066,(R u11 Z533 11),(R u11 Z533 11)⟩,(R u57 Z1245 57),Z2018,(R Z3208 u128 128)⟩,⟨(R (R Z773 u75 75) u111 111),Z1519,Z2345,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3908,(R u65 Z117 65),(R u65 Z117 65)⟩,Z960,Z1723,Z2676⟩,⟨⟨(R u11 (R u1 Z420 1) 11),(R Z3995 u106 106),(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,Z1128,(R u37 Z1878 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z617,Z4085,Z617,Z617⟩,Z1335,Z2055,Z3321⟩,⟨Z795,Z1541,Z2389,Z3613⟩⟩,⟨⟨⟨Z163,(R Z3929 u106 106),Z163,Z163⟩,(R (R Z1015 u28 28) u148 148),Z1770,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R u85 Z1166 85),(R u37 Z1906 37),(R u121 Z2945 121)⟩,⟨⟨(R Z668 u69 69),Z4108,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1444 u91 91) u124 124),(R (R Z2218 u75 75) u111 111),Z3412⟩,⟨Z815,Z1565,(R (R Z2485 u111 111) u128 128),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u64 Z1621 64),Z2590⟩,⟨⟨Z289,Z3953,Z289,Z289⟩,(R u21 (R Z1059 u5 5) 21),Z1814,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u11 Z518 11),(R Z4051 u91 91),(R u11 Z518 11),(R u11 Z518 11)⟩,Z1219,(R u37 Z1969 37),Z3166⟩,⟨⟨Z724,Z4139,Z724,Z724⟩,Z1500,(R u101 Z2307 101),Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z932 u81 81),(R Z1656 u128 128),Z2647⟩,⟨⟨Z360,Z3973,Z360,Z360⟩,(R u21 Z1085 21),Z1857,(R u120 Z2897 120)⟩,⟨⟨(R u11 Z567 11),Z4070,(R u11 Z567 11),(R u11 Z567 11)⟩,(R u121 Z1271 121),(R Z2034 u56 56),(R (R u127 Z3259 127) u128 128)⟩,⟨Z779,Z1525,Z2353,Z3548⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,Z1728,Z2683⟩,⟨⟨(R Z455 u75 75),Z4003,(R Z455 u75 75),(R Z455 u75 75)⟩,(R u21 Z1132 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121)⟩,⟨⟨(R Z640 u5 5),Z4089,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1339,(R u121 Z2102 121),Z3326⟩,⟨Z801,Z1545,Z2435,Z3639⟩⟩,⟨⟨⟨Z177,Z3933,Z177,Z177⟩,Z1029,Z1775,Z2770⟩,⟨⟨Z480,Z4029,Z480,Z480⟩,(R u85 Z1170 85),(R u37 Z1911 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z678,(R Z4115 u106 106),Z678,Z678⟩,(R u21 Z1452 21),(R (R Z2222 u75 75) u111 111),Z3424⟩,⟨Z819,(R Z1577 u63 63),(R u57 Z2490 57),Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,Z908,Z1633,Z2594⟩,⟨⟨Z308,Z3959,Z308,Z308⟩,(R u85 Z1066 85),Z1819,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R u11 Z522 11),(R Z4055 u91 91),(R u11 Z522 11),(R u11 Z522 11)⟩,(R u120 Z1224 120),(R u37 Z1973 37),Z3178⟩,⟨⟨(R u11 Z741 11),Z4146,(R u11 Z741 11),(R u11 Z741 11)⟩,Z1507,(R Z2325 u111 111),Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3900,(R u65 Z71 65),(R u65 Z71 65)⟩,Z942,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60)⟩,⟨⟨(R Z377 u136 136),Z3979,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1105 85),Z1867,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z604,Z4074,Z604,Z604⟩,Z1305,(R u120 Z2045 120),(R u127 (R Z3263 u111 111) 127)⟩,⟨Z785,Z1530,Z2369,Z3598⟩⟩,⟨⟨⟨Z154,Z3920,Z154,Z154⟩,(R (R Z988 u81 81) u91 91),Z1735,(R u120 Z2692 120)⟩,⟨⟨Z465,Z4017,Z465,Z465⟩,(R u21 Z1142 21),(R u101 Z1892 101),(R u121 Z2937 121)⟩,⟨⟨Z647,Z4094,Z647,Z647⟩,(R u11 Z1358 11),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3352⟩,⟨Z806,Z1550,(R (R Z2457 u44 44) u176 176),Z3645⟩⟩,⟨⟨⟨Z183,Z3940,Z183,Z183⟩,Z1037,Z1788,(R u120 Z2790 120)⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,Z1187,(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨⟨Z689,(R Z4119 u106 106),Z689,Z689⟩,(R u21 Z1462 21),Z2267,Z3441⟩,⟨Z823,(R u127 Z1583 127),Z2541,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R u1 Z849 1) 21),(R u127 Z1599 127),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z189,Z3946,Z189,Z189⟩,(R u21 Z1044 21),Z1800,(R u120 Z2795 120)⟩,⟨⟨(R Z509 u106 106),Z4041,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1199,(R u101 Z1939 101),(R u121 Z3137 121)⟩,⟨⟨Z700,Z4127,Z700,Z700⟩,(R u85 Z1481 85),Z2276,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,Z1640,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,(R u21 Z1077 21),(R (R Z1843 u44 44) u164 164),(R u127 Z2852 127)⟩,⟨⟨(R u11 Z530 11),(R Z4060 u91 91),(R u11 Z530 11),(R u11 Z530 11)⟩,Z1235,(R Z2009 u111 111),(R Z3205 u128 128)⟩,⟨⟨Z753,Z4159,Z753,Z753⟩,Z1514,Z2340,Z3519⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3905,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z954,(R u101 (R u65 Z1703 65) 101),Z2663⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3989,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u85 Z1110 85),(R u37 Z1874 37),(R u57 Z2923 57)⟩,⟨⟨(R Z614 u75 75),(R Z4082 u106 106),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1325,Z2052,Z3317⟩,⟨Z791,Z1538,(R Z2380 u106 106),Z3608⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,(R (R Z1011 u28 28) u148 148),(R Z1760 u106 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z473,Z4022,Z473,Z473⟩,(R u85 Z1156 85),(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨Z660,Z4105,Z660,Z660⟩,Z1437,(R u11 Z2188 11),Z3384⟩,⟨Z811,Z1558,(R (R Z2482 u111 111) u128 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,(R u64 Z1610 64),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z261,(R Z3950 u106 106),Z261,Z261⟩,(R u21 Z1050 21),Z1810,Z2804⟩,⟨⟨(R u11 Z515 11),Z4045,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1216,(R u37 Z1959 37),Z3158⟩,⟨⟨Z721,Z4134,Z721,Z721⟩,(R u85 Z1490 85),(R u37 Z2290 37),Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3872,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,Z1653,Z2644⟩,⟨⟨(R Z350 u69 69),(R Z3970 u106 106),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1082 21),Z1851,(R u120 Z2891 120)⟩,⟨⟨(R u11 Z534 11),Z4067,(R u11 Z534 11),(R u11 Z534 11)⟩,(R u57 Z1248 57),Z2022,Z3209⟩,⟨(R (R Z775 u75 75) u111 111),Z1520,Z2346,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3909,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1724,Z2677⟩,⟨⟨(R u65 Z437 65),Z3997,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1129,(R u37 Z1879 37),(R u121 Z2930 121)⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1336,(R u120 Z2056 120),Z3322⟩,⟨Z796,Z1542,Z2395,Z3632⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z1016,Z1771,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,(R u85 Z1167 85),(R u37 Z1907 37),(R u121 Z2977 121)⟩,⟨⟨(R Z669 u69 69),Z4109,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1445 u91 91) u124 124),(R (R Z2219 u75 75) u111 111),Z3415⟩,⟨Z816,Z1570,(R (R Z2486 u111 111) u128 128),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,(R u64 Z1622 64),Z2591⟩,⟨⟨Z293,Z3954,Z293,Z293⟩,(R u85 Z1060 85),Z1815,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u11 Z519 11),(R Z4052 u91 91),(R u11 Z519 11),(R u11 Z519 11)⟩,(R u120 Z1221 120),(R u37 Z1970 37),Z3168⟩,⟨⟨(R u11 Z731 11),Z4141,(R u11 Z731 11),(R u11 Z731 11)⟩,Z1501,(R u101 Z2311 101),Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z933 u81 81),(R Z1657 u128 128),(R u60 Z2649 60)⟩,⟨⟨Z370,Z3974,Z370,Z370⟩,(R Z1102 u150 150),Z1860,(R u120 Z2898 120)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4071,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1288,(R Z2035 u56 56),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z780,Z1526,Z2358,Z3553⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3916,(R Z139 u75 75),(R Z139 u75 75)⟩,Z981,Z1729,(R u120 Z2685 120)⟩,⟨⟨Z459,Z4005,Z459,Z459⟩,(R u21 Z1133 21),(R u101 Z1889 101),(R u121 Z2934 121)⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1340,(R u121 Z2106 121),Z3327⟩,⟨Z802,Z1546,(R u64 Z2438 64),Z3641⟩⟩,⟨⟨⟨Z178,Z3934,Z178,Z178⟩,Z1032,Z1782,Z2771⟩,⟨⟨Z481,Z4032,Z481,Z481⟩,(R u85 Z1171 85),(R u37 Z1912 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z683,(R Z4116 u106 106),Z683,Z683⟩,(R u21 Z1456 21),Z2254,Z3425⟩,⟨Z820,(R Z1578 u63 63),Z2511,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1634,Z2610⟩,⟨⟨(R Z323 u5 5),Z3961,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1068 85),Z1822,(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R u11 Z524 11),(R Z4056 u91 91),(R u11 Z524 11),(R u11 Z524 11)⟩,(R u120 Z1226 120),(R u101 Z1985 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R u11 Z742 11),Z4148,(R u11 Z742 11),(R u11 Z742 11)⟩,Z1510,Z2329,Z3501⟩⟩,⟨⟨⟨Z88,Z3901,Z88,Z88⟩,Z943,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60)⟩,⟨⟨(R Z379 u136 136),Z3981,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u85 Z1106 85),Z1868,(R u120 Z2908 120)⟩,⟨⟨Z609,Z4077,Z609,Z609⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2046,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z786,Z1532,Z2370,Z3601⟩⟩,⟨⟨⟨Z155,Z3922,Z155,Z155⟩,Z989,Z1750,(R Z2697 u124 124)⟩,⟨⟨Z466,(R Z4018 u91 91),Z466,Z466⟩,(R u21 Z1143 21),(R u101 Z1894 101),(R u121 Z2938 121)⟩,⟨⟨Z648,Z4099,Z648,Z648⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3359⟩,⟨Z807,Z1551,Z2472,Z3651⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z1038,Z1796,(R u120 Z2791 120)⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,Z1188,(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨Z690,(R Z4122 u106 106),Z690,Z690⟩,(R u21 Z1464 21),(R (R Z2270 u106 106) u124 124),Z3445⟩,⟨Z824,Z1587,Z2547,Z3749⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
