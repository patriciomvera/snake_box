import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2060365 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 7315267629) (lf 745557) (lf 3162411)) (node (lf 110512261111941) (lf 6936804533563976614036) (lf 15101321431) (lf 13087473688)) (node (lf 17593863929864) (lf 1153027620096835744) (lf 57731273498665) (lf 125357211287616)) (node (lf 1351717) (lf 1794255) (lf 2056419) (lf 1351717))) (node (node (lf 10000375941) (lf 4228259887) (lf 14899929286) (lf 3227973)) (node (lf 9731956871) (lf 12416524441) (lf 123710025179345) (lf 1278036)) (node (lf 981886983818403986) (lf 125907840344261) (lf 128108608659625) (lf 138551887888456)) (node (lf 125906229502117) (lf 15906480325) (lf 8389361724) (lf 125906229502117))) (node (node (lf 11208351879) (lf 35737416605737) (lf 1126021967399051418) (lf 3211615)) (node (lf 10403094675) (lf 106115557187765) (lf 1876069) (lf 15435874339)) (node (lf 14899478682) (lf 127007486189767) (lf 68727060930605) (lf 125359358771296)) (node (lf 15503581351) (lf 16040730831) (lf 16779165918) (lf 15503581351))) (node (node (lf 22541666230281) (lf 864788446912544936) (lf 139103322218653) (lf 92368640737296)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 60480119693350) (lf 105565196386356)) (node (lf 15100813465) (lf 114912455614661) (lf 16040911023) (lf 15100813465)) (node (lf 8560118005452542083208) (lf 53331750363153) (lf 3293449) (lf 8560118005452542083208)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 1522266157846528018) (lf 3309867)) (node (lf 110512261243017) (lf 9002857884217955877012) (lf 14967070935) (lf 123155503644696)) (node (lf 119307817394313) (lf 1630403) (lf 7047274537) (lf 12885819456)) (node (lf 55528894308389) (lf 5436448837) (lf 16980549861) (lf 55528894308389))) (node (node (lf 13221666949) (lf 4228243471) (lf 123709622395033) (lf 3162443)) (node (lf 13892968591) (lf 4228358203) (lf 123709890961617) (lf 15436316774)) (node (lf 103914386186389) (lf 918844288368394372) (lf 128108541313192) (lf 15435874388)) (node (lf 1026915284316102788) (lf 15906480269) (lf 9445872513900345131228) (lf 1026915284316102788))) (node (node (lf 1122313) (lf 62126769446953) (lf 68725718605909) (lf 3309933)) (node (lf 46730922074131) (lf 139100906021045) (lf 57181383196708) (lf 98967321215016)) (node (lf 1318945) (lf 127008023109831) (lf 110016824868412175078228012) (lf 15033303136)) (node (lf 26940786663461) (lf 16040845519) (lf 141304157438144) (lf 26940786663461))) (node (node (lf 79790579942186610048679940) (lf 1482931) (lf 1135030266232520860) (lf 9664364560)) (node (lf 810731505810817156) (lf 35738221944865) (lf 131407277777063) (lf 117659824472116)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 62129856946225) (lf 88521223381137)) (node (lf 483373) (lf 101553901283135817486237712) (lf 3178773) (lf 483373)))) (node (node (node (lf 2483101701) (lf 12684992677) (lf 5839052823) (lf 3178813)) (node (lf 86321394720901) (lf 12349489318) (lf 14967038159) (lf 15771828248)) (node (lf 972865490711117960) (lf 55531042054213) (lf 7047258185) (lf 15033983072)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 16980599003) (lf 88255274378863047984037892))) (node (node (lf 1543577607) (lf 16040468655) (lf 123159866572952) (lf 3293515)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 141302345441441) (lf 12080021539)) (node (lf 6936696433977169445004) (lf 56630151028807) (lf 1941739) (lf 16912449620)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 9335178535360133824700) (lf 10846892702916925472774))) (node (node (lf 22541666164743) (lf 91882494582086001678942224) (lf 68725718556749) (lf 3285391)) (node (lf 46732801155093) (lf 139101174472885) (lf 9003074085041039229092) (lf 11274977320)) (node (lf 53330676293649) (lf 8486466154191170060422) (lf 139104127393965) (lf 15301738596)) (node (lf 468396903785332744) (lf 53331750412361) (lf 3227907) (lf 468396903785332744))) (node (node (lf 110510650499207) (lf 1466515) (lf 53332690001999) (lf 9664552976)) (node (lf 1252047976952643590) (lf 35738154827808) (lf 1071984270166999206) (lf 12080472116)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 508967238281003056) (lf 123705863938193)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 3178789) (lf 10994736881380318609442)))) (node (node (node (lf 4630814725) (lf 15906218125) (lf 122060287959238) (lf 3211583)) (node (lf 95118293049477) (lf 12416622761) (lf 53332622934096) (lf 11275567144)) (node (lf 7969822190145161560200) (lf 55531042021381) (lf 7584161833) (lf 123158724870216)) (node (lf 125905692598437) (lf 14832771277) (lf 2072701) (lf 125905692598437))) (node (node (lf 4764917767) (lf 1071953480082833550) (lf 14967087323) (lf 3244369)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 9445746397716005126304) (lf 688163)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 68727060930661) (lf 14362173526)) (node (lf 127005338443943) (lf 7449862223) (lf 140754267521246) (lf 127005338443943))) (node (node (lf 22541129293829) (lf 106114751766697) (lf 123709890977949) (lf 3219847)) (node (lf 86321931657363) (lf 103915996946589) (lf 9003074085041038983332) (lf 126455112319016)) (node (lf 12953329821) (lf 468418346611163204) (lf 62129856897103) (lf 138553901154406)) (node (lf 97318121824393) (lf 62127843434513) (lf 3326211) (lf 97318121824393))) (node (node (lf 92918464454789) (lf 4026966052) (lf 15101321435) (lf 10200834072)) (node (lf 18143619751945) (lf 141300197695649) (lf 1908841) (lf 109964048269376)) (node (lf 123708011454617) (lf 1695949) (lf 508966138500743216) (lf 123708011454617)) (node (lf 128655344124076) (lf 123709085524113) (lf 3326245) (lf 128655344124076))))) (node (node (node (node (lf 1106053) (lf 4094009381) (lf 696339) (lf 3195179)) (node (lf 92919001391241) (lf 9002857885867424759972) (lf 15101321423) (lf 109961363914776)) (node (lf 88520954912905) (lf 1153027619828400288) (lf 7584161895) (lf 126456722931776)) (node (lf 29140078370853) (lf 1794243) (lf 2056371) (lf 29140078370853))) (node (node (lf 11074117765) (lf 7449485359) (lf 123709622509769) (lf 3293509)) (node (lf 11745239183) (lf 106115288703145) (lf 141302345490649) (lf 14362574934)) (node (lf 88521223397525) (lf 112713432342661) (lf 128108608430249) (lf 14362001492)) (node (lf 125905692565637) (lf 13758931085) (lf 68726725247036) (lf 125905692565637))) (node (node (lf 13355835527) (lf 62125695672361) (lf 1810525) (lf 3318163)) (node (lf 97866870849683) (lf 106115557187741) (lf 59930162274341) (lf 1925155)) (node (lf 122056529363086) (lf 127008023060679) (lf 68726792429645) (lf 126458870415456)) (node (lf 15503515783) (lf 14966972615) (lf 17249050849) (lf 15503515783))) (node (node (lf 40133852274697) (lf 797232803100295312) (lf 139103053652125) (lf 98965710602256)) (node (lf 99516071190661) (lf 9298023808194401697964) (lf 57181517430822) (lf 13087703092)) (node (lf 12953329809) (lf 128107668906183) (lf 16040714415) (lf 12953329809)) (node (lf 8560118009301034123400) (lf 62127843385361) (lf 3326217) (lf 8560118009301034123400)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 51132995510293) (lf 3326251)) (node (lf 7379454317793297612932) (lf 9002857885867424645268) (lf 14967070935) (lf 125354526933016)) (node (lf 119309428072601) (lf 1613893) (lf 7584161893) (lf 138551351017536)) (node (lf 55528088969221) (lf 6241787981) (lf 16980549813) (lf 55528088969221))) (node (node (lf 13221798021) (lf 7449600047) (lf 123159866687688) (lf 3195211)) (node (lf 927837190414786694) (lf 12685107355) (lf 141302345474265) (lf 1278064)) (node (lf 121506572230805) (lf 1026932878448541828) (lf 128108407095464) (lf 876628)) (node (lf 1368103) (lf 8707854109071898083468) (lf 9445872513900345131196) (lf 1368103))) (node (node (lf 13745036271623) (lf 62125695639569) (lf 53332555767885) (lf 3342701)) (node (lf 46732801122323) (lf 139100906021021) (lf 486445941139210276) (lf 105564391079976)) (node (lf 35736342700049) (lf 127008023044231) (lf 139104127590605) (lf 138553498501216)) (node (lf 26940786663433) (lf 16040714383) (lf 3162371) (lf 26940786663433))) (node (node (lf 79791760605864921497911300) (lf 12550840499) (lf 1135030266232406172) (lf 117657408552976)) (node (lf 810733704834072708) (lf 35738289143856) (lf 128108608413863) (lf 123157382692916)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 62129856716849) (lf 106113677893785)) (node (lf 876589) (lf 101553901350691461298487312) (lf 3211543) (lf 876589)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 52232641372183) (lf 3195197)) (node (lf 95117487743109) (lf 1507494) (lf 1827031) (lf 10201464856)) (node (lf 972878685320454292) (lf 46734143692805) (lf 7047258153) (lf 1597552)) (node (lf 88255274414894044026257412) (lf 7315628109) (lf 16980598971) (lf 88255274414894044026257412))) (node (node (lf 2617319431) (lf 11745419407) (lf 1794139) (lf 3342667)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 9445746397716005191888) (lf 12885426211)) (node (lf 8117288054694580748428) (lf 56630687899719) (lf 1958123) (lf 123159664394326)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 9445872510601273245884) (lf 10847144907794593103878))) (node (node (lf 40133852209159) (lf 106114751783081) (lf 12839492374438441861196) (lf 3342703)) (node (lf 46732801122309) (lf 106115557073053) (lf 8707908163813707907236) (lf 117659019165736)) (node (lf 1297089471455625232) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 138553766936676)) (node (lf 468400752277372936) (lf 62127843434569) (lf 3252619) (lf 468400752277372936))) (node (node (lf 92919001325703) (lf 12550824083) (lf 12913153249393756520526) (lf 9664593936)) (node (lf 1253401) (lf 141300197728441) (lf 1044962122311188646) (lf 12080513076)) (node (lf 123708011454621) (lf 876623) (lf 4169459615997977296944) (lf 123708011454621)) (node (lf 1433773) (lf 123709085556937) (lf 3195173) (lf 1433773)))) (node (node (node (lf 10000343173) (lf 8707709976289488437388) (lf 14899937495) (lf 3277119)) (node (lf 112710479093893) (lf 12416622745) (lf 53332622934048) (lf 12080873524)) (node (lf 10537361555) (lf 11953868503918762827780) (lf 62129453998121) (lf 126457259802696)) (node (lf 125906229469349) (lf 15906513101) (lf 68726792364093) (lf 125906229469349))) (node (node (lf 4765048839) (lf 1450033) (lf 16846135515) (lf 3195219)) (node (lf 7674638256168252833928) (lf 68723839311917) (lf 9445746397715736690848) (lf 14362001443)) (node (lf 14966595727) (lf 56630687883271) (lf 62129722662989) (lf 15772336214)) (node (lf 11342766215) (lf 6375989263) (lf 17181917422) (lf 11342766215))) (node (node (lf 22541666164741) (lf 97318390276241) (lf 139103053766813) (lf 83572547584016)) (node (lf 99516071190675) (lf 139100905971885) (lf 1892455) (lf 11275165736)) (node (lf 15100813469) (lf 468414498119122952) (lf 62129856897071) (lf 917611)) (node (lf 101716168335497) (lf 53331750395977) (lf 3350935) (lf 101716168335497))) (node (node (lf 110510650499205) (lf 4026966036) (lf 15101321435) (lf 92369177608216)) (node (lf 17593863946260) (lf 869298094524989600) (lf 62129454243941) (lf 12885590080)) (node (lf 123708011454609) (lf 1679555) (lf 2056437) (lf 123708011454609)) (node (lf 1417261) (lf 1008921229322191048) (lf 3211559) (lf 1417261))))) (node (node (node (node (lf 1597573) (lf 7315234853) (lf 745559) (lf 3244331)) (node (lf 110511187435657) (lf 9002857885867424759956) (lf 15101321423) (lf 10201235480)) (node (lf 101715631349909) (lf 9445602263833815416992) (lf 62129454243913) (lf 12885778496)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 1859763) (lf 55528357437477))) (node (node (lf 13221601413) (lf 4228243495) (lf 123709622509721) (lf 3211591)) (node (lf 13892722831) (lf 106115288604825) (lf 141302345490641) (lf 15033663584)) (node (lf 103914654638235) (lf 125907571875973) (lf 128108474212521) (lf 15033172052)) (node (lf 125906229436549) (lf 15906611405) (lf 141304224719037) (lf 125906229436549))) (node (node (lf 13356032135) (lf 62126769446957) (lf 53332555817045) (lf 3178861)) (node (lf 1220629) (lf 139101174472891) (lf 59380608049220) (lf 917539)) (node (lf 14899478670) (lf 118210990497927) (lf 110016382146554406048989228) (lf 15033262176)) (node (lf 1035923583082487942) (lf 16040714439) (lf 17249050817) (lf 1035923583082487942))) (node (node (lf 40134926016521) (lf 864788446912512144) (lf 1135030266232520908) (lf 105562780467216)) (node (lf 99516339626117) (lf 174826577149998) (lf 495453140528185382) (lf 109963242962996)) (node (lf 15100813457) (lf 128107668906181) (lf 1076488969238724782) (lf 15100813457)) (node (lf 8560118009301034107016) (lf 62128917192721) (lf 3178765) (lf 8560118009301034107016)))) (node (node (node (lf 106662426886276) (lf 12685025453) (lf 50583239688212) (lf 3211569)) (node (lf 1155085) (lf 12349489318) (lf 1827035) (lf 126454038577176)) (node (lf 119309428007049) (lf 46734412161093) (lf 62129454227529) (lf 1597524)) (node (lf 55528894341157) (lf 7315529805) (lf 16443547829) (lf 55528894341157))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 123159866687640) (lf 3244363)) (node (lf 2951695242168969052168) (lf 1126003273486450842) (lf 141302345441489) (lf 16912711804)) (node (lf 121506572230797) (lf 1630279) (lf 893035) (lf 1925204)) (node (lf 56628003282983) (lf 1695823) (lf 9445872513900345000124) (lf 56628003282983))) (node (node (lf 22541129293831) (lf 62126769446929) (lf 68725987057749) (lf 3162479)) (node (lf 29138736029701) (lf 106115557138605) (lf 130307497681061) (lf 13087604776)) (node (lf 53328528744465) (lf 7896134315035445444742) (lf 139104127590573) (lf 126459138850916)) (node (lf 26940786647049) (lf 8781650092566125265038) (lf 3187075) (lf 26940786647049))) (node (node (lf 84122371432583) (lf 12148170899) (lf 1826911) (lf 123154966773776)) (node (lf 47830433718291) (lf 35738289143840) (lf 131407143297191) (lf 125356405981236)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 62129722499121) (lf 123705863938201)) (node (lf 876591) (lf 123709085573321) (lf 3277079) (lf 876591)))) (node (node (node (lf 1409392645) (lf 15906218149) (lf 51682885550102) (lf 3326269)) (node (lf 95118293082253) (lf 1458342) (lf 1827023) (lf 138548666662936)) (node (lf 972878684850651272) (lf 55530236715013) (lf 57731139051561) (lf 13422461000)) (node (lf 99517413531813) (lf 7315496973) (lf 2056411) (lf 99517413531813))) (node (node (lf 4764803079) (lf 16040452263) (lf 6376104027) (lf 3178833)) (node (lf 7674638247921714299016) (lf 68723570860085) (lf 8302034753247350751392) (lf 1597475)) (node (lf 8117414157133615939732) (lf 47833655336967) (lf 2056427) (lf 125358687682646)) (node (lf 11745435815) (lf 6375989319) (lf 17248936159) (lf 11745435815))) (node (node (lf 40134925950983) (lf 97318524493969) (lf 12839492372788973043788) (lf 3252619)) (node (lf 10182836929063844724740) (lf 139101174472877) (lf 9003056068993060733092) (lf 123156577386536)) (node (lf 10805813401) (lf 1646665) (lf 1135037413930401964) (lf 15435915366)) (node (lf 468400752277356552) (lf 62128917192783) (lf 3260675) (lf 468400752277356552))) (node (node (lf 110511187370119) (lf 1482805) (lf 1576312102422495310) (lf 138548129792016)) (node (lf 13745439023113) (lf 141300197728433) (lf 1071984270166769830) (lf 138550545711156)) (node (lf 106113677861009) (lf 876635) (lf 508967238280806448) (lf 106113677861009)) (node (lf 1532077) (lf 114912724066449) (lf 3227941) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 1433647) (lf 14497276102) (lf 3350935)) (node (lf 112711552966797) (lf 12953526441) (lf 53332622835744) (lf 12886179904)) (node (lf 12550643867) (lf 11953940561512800755716) (lf 7047028777) (lf 13422649416)) (node (lf 125905424130181) (lf 14027432077) (lf 8389492828) (lf 125905424130181))) (node (node (lf 11208302727) (lf 62125695688745) (lf 14832853147) (lf 3244381)) (node (lf 1204243) (lf 68723570810925) (lf 9445746396616225063072) (lf 15033172003)) (node (lf 14966546575) (lf 12027664488512367419398) (lf 62129722662957) (lf 14362214486)) (node (lf 15503532199) (lf 14027448519) (lf 17181917406) (lf 15503532199))) (node (node (lf 40133852209157) (lf 106114751766673) (lf 139103322218701) (lf 10470162448)) (node (lf 99516339626131) (lf 139100905971869) (lf 61029808136231) (lf 11275206696)) (node (lf 10805780625) (lf 468418346611163144) (lf 13503516619794991923246) (lf 16912449643)) (node (lf 8560118009301034123428) (lf 62128917192781) (lf 3178761) (lf 8560118009301034123428))) (node (node (lf 92919001325701) (lf 3557064724) (lf 123710025162959) (lf 98966247473176)) (node (lf 13745371906056) (lf 1153027620096901296) (lf 7047274597) (lf 117660629778496)) (node (lf 303139) (lf 1794253) (lf 2007267) (lf 303139)) (node (lf 3288703013) (lf 941365585509941392) (lf 3227943) (lf 3288703013))))) (node (node (node (node (lf 1204359) (lf 4094009357) (lf 712723) (lf 3260715)) (node (lf 110512261177481) (lf 9002839869819446395028) (lf 1843423) (lf 117657945423896)) (node (lf 119309428007061) (lf 1614019) (lf 7047274569) (lf 15772155968)) (node (lf 29139809902597) (lf 1679437) (lf 137455329886386) (lf 29139809902597))) (node (node (lf 11074183301) (lf 7449468967) (lf 119311441666201) (lf 3342663)) (node (lf 11745222791) (lf 864792845361676440) (lf 141302345490593) (lf 15302099044)) (node (lf 121506840682651) (lf 125907840311429) (lf 128108541542568) (lf 15301640276)) (node (lf 810742502202318980) (lf 14832738445) (lf 141304224653501) (lf 810742502202318980))) (node (node (lf 891803995215036551) (lf 35737416572945) (lf 68725987057755) (lf 3244397)) (node (lf 29138736029715) (lf 103916399665309) (lf 59380608049188) (lf 16912449571)) (node (lf 14899429518) (lf 127007083520135) (lf 110016824881924623630434348) (lf 15772418144)) (node (lf 1384489) (lf 13893165199) (lf 17248821441) (lf 1384489))) (node (node (lf 40134926082057) (lf 864788446778294416) (lf 1008927827197264028) (lf 109960827043856)) (node (lf 702645114753925252) (lf 1581121) (lf 131407277777095) (lf 12080283700)) (node (lf 15101075617) (lf 119310502109321) (lf 62129856946257) (lf 15101075617)) (node (lf 385069) (lf 101553310987325458780586000) (lf 3211535) (lf 385069)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 1761367) (lf 3244337)) (node (lf 1207006484530044932) (lf 1507506) (lf 14967038159) (lf 10201423896)) (node (lf 828750302635262088) (lf 55530505183301) (lf 62129454227497) (lf 14362894422)) (node (lf 55528894275589) (lf 6241755205) (lf 2072827) (lf 55528894275589))) (node (node (lf 1105927) (lf 11879702671) (lf 119311374549144) (lf 3260747)) (node (lf 2951695242168969035784) (lf 1548349) (lf 123709622460577) (lf 11274616867)) (node (lf 121506840682645) (lf 47834058006599) (lf 909419) (lf 917588)) (node (lf 56627600613383) (lf 5436465223) (lf 9445872513899808129212) (lf 56627600613383))) (node (node (lf 40133315338247) (lf 91880723694654925561987088) (lf 68725987057741) (lf 3211631)) (node (lf 46730922074117) (lf 106115557138589) (lf 9003074085041039229124) (lf 109962437656616)) (node (lf 53330676293657) (lf 8486430125394151096454) (lf 130307497500845) (lf 15301697636)) (node (lf 468400752277372964) (lf 1712209) (lf 3195139) (lf 468400752277372964))) (node (node (lf 92918464454791) (lf 1532083) (lf 53332690034775) (lf 126453501706256)) (node (lf 47830433718279) (lf 35738289045536) (lf 1071984270166999238) (lf 126455917625396)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 508967238281003088) (lf 106113677893777)) (node (lf 876603) (lf 114912858284177) (lf 3211553) (lf 876603)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 122610110881991) (lf 3162431)) (node (lf 112710479126669) (lf 12953526453) (lf 1843297) (lf 1277987)) (node (lf 972878685320454280) (lf 55531042086981) (lf 7584161865) (lf 117661166649416)) (node (lf 95119098552453) (lf 14027432133) (lf 2056379) (lf 95119098552453))) (node (node (lf 2617434119) (lf 16040452239) (lf 778331) (lf 3211601)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 9445746397716005191840) (lf 13422362659)) (node (lf 8117414157133615939724) (lf 56629748359175) (lf 1941613) (lf 126458199326806)) (node (lf 96218610196615) (lf 7449731143) (lf 16846282975) (lf 96218610196615))) (node (node (lf 13745036271621) (lf 106114751783057) (lf 139103322218715) (lf 3187075)) (node (lf 10182981044251920580612) (lf 139101174472861) (lf 9003074083391570215076) (lf 125355600674856)) (node (lf 10805813393) (lf 44535120453701) (lf 1957999) (lf 15435956326)) (node (lf 101716705222823) (lf 53331750412305) (lf 3293443) (lf 101716705222823))) (node (node (lf 84122371432581) (lf 33538661720085) (lf 123710025195735) (lf 10470227992)) (node (lf 18143619768329) (lf 141300197695665) (lf 1071983720075411622) (lf 13087801408)) (node (lf 123705863905425) (lf 1486246157188972620) (lf 508967238012370992) (lf 123705863905425)) (node (lf 1532079) (lf 123709085556881) (lf 3309861) (lf 1532079)))) (node (node (node (lf 13221568645) (lf 3288719399) (lf 122060287959238) (lf 3178821)) (node (lf 1216014783430647814) (lf 12953526425) (lf 53332488618016) (lf 13423050824)) (node (lf 14698127515) (lf 11953940565911115702276) (lf 128108608659657) (lf 13422690376)) (node (lf 99517413499013) (lf 14832738501) (lf 8389492796) (lf 99517413499013))) (node (node (lf 13355786375) (lf 62126769446959) (lf 14967070875) (lf 3277149)) (node (lf 1543675923) (lf 11658900734477227950124) (lf 15504023779) (lf 15301640227)) (node (lf 10738679950) (lf 118211393167559) (lf 68727060930637) (lf 138552827412566)) (node (lf 127004935774343) (lf 14966989007) (lf 17181819102) (lf 127004935774343))) (node (node (lf 40134925950981) (lf 106114751733905) (lf 123709890863261) (lf 9663963152)) (node (lf 86321931657349) (lf 139100905906333) (lf 60480119693382) (lf 138549740404776)) (node (lf 12953329817) (lf 468418346611146760) (lf 16040911055) (lf 16912449648)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 3211529) (lf 8560081976655523119240))) (node (node (lf 110511187370117) (lf 32988905898004) (lf 15101321431) (lf 105563317338136)) (node (lf 17593863946248) (lf 1153027620096901280) (lf 57731273498697) (lf 123158187999296)) (node (lf 319523) (lf 1695939) (lf 2007219) (lf 319523)) (node (lf 4094042157) (lf 712789) (lf 3326247) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa06140857f0515 0xdb2145c269051d 0x171c25e47618a46 0x16cc2bd85ae8ec7) (w 0x16ce068827a8b5f 0x3ea3b2c48f0831 0x15f426c476781a2 0x76417d44d389a6)) (q (w 0x161427841d983b6 0x121423d838483b7 0x46c06e813089b3 0x11f419f841e8ed3) (w 0x9c413781208ed7 0x1dbe0af81168edb 0x1dc62c785c50b59 0x16b23b9c6590c55))) (q (q (w 0x162c3b847758b1e 0x171c25b477785a2 0x1dee0b384870ef3 0x1cca3bec5030aed) (w 0x1c5a3bfc719084e 0x1dfe3bf84250852 0x1e0614f82a10d95 0x1e0433d829d0cfd)) (q (w 0x1e160de84f28f07 0xd0c20e47878686 0x1e2e240841a8f13 0x107a3c6c58f0b55) (w 0x1e4623f878f868a 0x1dd23c9c1bf008d 0x55409f47758b86 0x110c29b85b08f2b)))) (q (q (q (w 0x8a41dd809e8f2f 0x8a62c586e6813f 0xddc30486430c61 0x9b414243bb83e2) (w 0x1e6e1a2800c8f33 0x182e0f885db0c15 0xa3a3cec1bb0525 0x162c2d6479f84e2)) (q (w 0x124c20d47a185ba 0x1e960aa81108f47 0x1e9e14d82a10d91 0xa4a3d0c58f0f41) (w 0x5e437047a9836a 0xc243cd47ab8dd6 0x5b40b586fe8f37 0x1ebe29b85ae8f5b))) (q (q (w 0x7c23d8c481083d 0x93417846098c12 0x46606f81188f67 0x196a2dcc58f0b71) (w 0x19542e847b580ca 0x1ee600086050f6f 0x133c26a82150aa9 0xb2416d81f88f77)) (q (w 0x43db862c8593 0x195431647b786ee 0x47c22d84408f7b 0x1f062a584ce8f7f) (w 0x9ce13985930b0d 0xb2e16582df03f1 0x161a2ecc5db0bb1 0x3743cc45db84de))))) (q (q (q (q (w 0x143c0c481ce8f33 0x1f1613781f88f87 0x13223e3c5910b0d 0x1be23e4c1890a2a) (w 0x127a3e5c7010622 0x165c0fc47cd87be 0x1f4615c82f08f9f 0x12723e9c5410b3d)) (q (w 0x174400047d587ca 0x14541ad45d18ba6 0x1f5e08e81408ba7 0x1bb22e9c0670ba5) (w 0x16823ecc6e50622 0xe442ce47db8572 0x7043e2828e8fbb 0x1f8613482828fbf))) (q (q (w 0xd723f1c1b903f1 0x1f9603383df0a36 0x7c23f3c11d026d 0x1f6c36447b98f72) (w 0x18140f847e98d96 0x18b631683768c0b 0x7e2160c2c103f1 0xd623f5c2d9058e)) (q (w 0x11023f6c3110a1a 0x165424687ef823e 0x1fce2a784d08fe3 0x22a3e1c2490f85) (w 0x34413e401d803a 0x1fde068869a8feb 0x1fe61ef83e50ccd 0x1fee03380630cc1)))) (q (q (q (w 0x1a723fec54d09a1 0x172c00047ff829e 0x46c0a045cb8b9a 0x1f3e29a87ce8b9b) (w 0x1702400c17d0fe9 0x20162ca8803891a 0x1c02403c16305f5 0x20260c0818909aa)) (q (w 0xab2405c11f0709 0x163c2dd480d84de 0x3060608120901f 0x742408c0cd0201) (w 0x106a409c1890a2a 0x205e24d881588da 0x204a40cc095016d 0x6f4365481380ce))) (q (q (w 0x2e404b83fa9037 0x127240ec1690162 0x14e42ce481f8292 0x150415e859e9043) (w 0xddc3b986409047 0xaac171447588ea 0xb8e2cb85c08557 0xbc23b9c2330155)) (q (w 0xb341604825848e 0x5041e3880a8583 0xb3618484d9028a 0x1366033851b03a5) (w 0xb02405c06703a5 0x209e18182ff04ae 0x13ca414c2d105fd 0x25409c482b897e)))))) (q (q (q (q (q (w 0x20be2b081f8905b 0xbfc118820d04c5 0xb0c0fc48318606 0x20ce18182ff041a) (w 0x16f241ac4770831 0x184333483788fe 0xb4c0fc466780ce 0x121c2de42c38586)) (q (w 0x20ee0c082809073 0x46241ec4bf09e1 0x14e42cf411980fe 0x210619684f6907f) (w 0x210e08b801b0225 0x194422c3e306bd 0x21261168302908f 0xab2425c0a30471))) (q (q (w 0x13b42e0484d823a 0x20de2e38836909f 0x1c6a428c5c705fd 0x14a2429c51d0a12) (w 0x7c26a485589ee 0x15f42c2828290af 0x17662ec800090b3 0x15e242dc06506bd)) (q (w 0x2124146485d87c6 0x217e2bd85ba9093 0x144e28c85130ea1 0x512430c1c30521) (w 0x28405c48638146 0x16340d2828690cb 0x219e11a828c850f 0x170241dc2af1075)))) (q (q (q (w 0x91c33948698aae 0x8cc0a2486b8492 0x8b4149486d8526 0x21c619984e290df) (w 0xf32439c20b04c1 0x92c3974875814a 0x8c43e748778cd2 0xb5416281f890f3)) (q (w 0xb14118880e858b 0x21be437830290f7 0x1c2243ec20f09a1 0x188243fc6650496) (w 0x14fc18e83770f7a 0x146438f46218a72 0x160426b47bd8a3a 0x220e3e785bc9103))) (q (q (w 0x221639083110ea5 0x221e01182130351 0xd4a3b9c0410ee5 0x14cc2b243538612) (w 0xd3e184834e8acb 0xcaa1a6c3090699 0xc1c194432b860e 0x1dae211876a8653)) (q (w 0x154a1a8c30906a1 0x14c42aa45538a62 0x155614b828a8a63 0x1522444c29b0515) (w 0x14b42a345498a5a 0x151629685448a8f 0x6ca0d8c17f0361 0x14bc2ae41b382fe))))) (q (q (q (q (w 0x6460be81908abb 0x1e420c9c17d0325 0x16243fe47918846 0x222e27f88708ffb) (w 0x21ea166c15b0599 0x14b431042f585ea 0x175e2eb80008c43 0x22e7c5cf0001)) (q (w 0x18040f840018baa 0x180630181f08bab 0xdda0f8c60703e1 0x18ac1bb46038c52) (w 0x18a631783768c0f 0xdda315c63106ed 0x18ec20443778c66 0x185e32b86168813))) (q (q (w 0x1752317c6570c99 0x195c30145d58cae 0x17ce32c85f28c07 0x173a309c6590c25) (w 0x196430045cf8cb2 0x181e32c86068c03 0x17d2204c6590811 0x19542fe45f58caa)) (q (w 0x632880008bfb 0x18a20f8c65103e1 0x190c2f046298ca2 0x188e32186228bc3) (w 0x18aa2ebc6430bad 0x18742fc462b8c86 0x17fe30e85fe8bf3 0x18522f1c61d0bc5)))) (q (q (q (w 0xdfc00646158c3a 0xc1e183800c86ff 0x3230ec6b50019 0xdec00643098612) (w 0xe0e1c1800c86f7 0x32318c6cd0019 0x1bdc00646338e1a 0x190e389800c8c77)) (q (w 0x32326c70f0019 0x1c4400646518d02 0x36371800c8cab 0xe12005c00b0709) (w 0x241c24005800a 0xe1614e879c8013 0x211a32bc7df0525 0x62413e46598a36))) (q (q (w 0x1ad615c86ac8d03 0x14b410083910775 0x1742366c4c70992 0x1b8e20a8407066a) (w 0x1bb237bc24d05dd 0x1cba386c6f30a16 0x1d5a387c7270a16 0x1a6a388c4fd0a16)) (q (w 0x145c42e47138572 0x1f7e03081d48f3b 0x16f42df820d10f1 0x211e249830305fe) (w 0xc0a3efc24b0fbd 0x1f3217ac2ff05ea 0x187c18d485d829e 0xa04443813890f3))))))) (q (q (q (q (q (q (w 0x100c20087b690f7 0x22361ef835e8f6f 0x1322447c3dd093d 0x103406282810302) (w 0xe9410a85529123 0x6b40d787b89127 0x1ee62c785bc835b 0x203c29b85570ae1)) (q (w 0xbc415788958f1a 0x1c3c2c5814f0492 0xf940b18668912f 0x6a244cc149093e) (w 0xa0c1428027042a 0x110c2d785ad0b06 0x1bec16888291132 0x9e2c581c7112e))) (q (q (w 0x6a60c081ab039d 0x9a4141c7e1051a 0x175430882be9053 0xbc41578828912f) (w 0x20a62c5814f0492 0x226612e825703f1 0x75444dc0490175 0x221e0e38181110e)) (q (w 0x20a444ec5c50df5 0xdda013c70f004e 0x18ca414c3d507ba 0x17b4078489f81ba) (w 0x18cc05e80018002 0x2e414a80210082 0x12402d80510176 0xa24062810101f6)))) (q (q (q (w 0xf3c1f28669110e 0x9a4124814f0d72 0x127c3cb85788043 0x180430c82e48bdb) (w 0x4ac06047978552 0x124c2d88141087a 0x21cc0fa820f0512 0xb9c2c5821d04c2)) (q (w 0xa52060c58f04d2 0x1e5c0fd8261045a 0x163c2f680210182 0x92417782f104d2) (w 0x71c44e82e7029e 0x1c3c39586b90b16 0xd0c21040218e46 0x1ca4439c4930183))) (q (q (w 0x221e112822b09c2 0x73c44ec1ab0529 0x221c3cb48a1830a 0xbc41ef87151142) (w 0x163c12482ef0bda 0x52417c86fb04d2 0x1ae4393858b0042 0x1c8c013870f0e56)) (q (w 0x9e135884c8043 0x9ae387858b1129 0x21dc0b1823b0601 0x92444a426b84d6) (w 0x162c010826b0df6 0x92417840218e1e 0xb7437d87ff04d7 0x8601082af05a2))))) (q (q (q (q (w 0x1441ea83dd0f6d 0x14bc2b8479780b6 0x5f40e748878a5a 0x122c3df489582fe) (w 0x9b406147bf8b22 0x2061c0dd0236 0x74c06780c9006e 0x9b644a810101fe)) (q (w 0x18ae31586490a91 0x1f82450c4930f71 0xe942a98215052e 0x162c2c7878d0b5a) (w 0x1e5c2bb48a38b8a 0x17040d5855703a6 0x1bf42498269052a 0x17023cbc58f029e))) (q (q (w 0x229e2ab88a58926 0x314454c1810511 0x1443db48ab84d2 0xf74456c26d00b6) (w 0x163c3cb85ed07aa 0x221c44a88a30b16 0x512010c5190042 0x112c44747978142)) (q (w 0x228e2e288a0911f 0xa0e13482970505 0x22be33281570d39 0x1d92458c3a50b59) (w 0x2c31d48b3867e 0x15e231dc0050012 0xbc434e48b58986 0xb4416e87ff055e)))) (q (q (q (w 0xc441af40218042 0x1ec05d48b780ce 0x171418048b98122 0x22f62e287b89177) (w 0x22fe0a488bb0ffd 0x15ba432c07110c9 0xa5c17d48c18a6e 0x23162aa87fe9187)) (q (w 0x22ea463c4430ee1 0x13b421048c98476 0x17040508233038a 0x232e2498295028a) (w 0x2324332858f04d2 0x2336124824b038e 0x1554124824b115d 0x14bc2b748cd919a))) (q (q (w 0x131c35f48cf8a5a 0x233401048d182fa 0x92446486fc919b 0x233437e866b02c6) (w 0x232601082490496 0x233616882dd0d39 0x8601082491192 0x127a464c5390989)) (q (w 0x167c3ae48d3889a 0x11342ce48d58a5a 0x131a46cc53911af 0xb3c35648db8a72) (w 0x1c0446c86fa91bb 0x8412485550e16 0x15dc1dc849c91bf 0x2386443882906ee)))))) (q (q (q (q (q (w 0x127c456c3d51159 0x61426348e3912a 0x238430a82bf0a7a 0x223c13a88e3088a) (w 0xbc417782a9110e 0x238e3a9870b029e 0x23960a788d90e01 0x127c1ee88951159)) (q (w 0x221c471844d11ca 0x167422388e0915b 0xaec1ee822b0c16 0xbbc2bc85710566) (w 0x1bec29c814f05e2 0x155445687310e4e 0x8446f8895110e 0x17143c640218a32))) (q (q (w 0xb742c58537115b 0x22fa46fc14f0e12 0x237c45fc7ff05a2 0x100430148df8476) (w 0xec42a3864511c3 0x14b424f849b071a 0x151c46f875e8a8f 0xb7445d46458402)) (q (w 0x22fc0a787090292 0xb740ac88ba917f 0x31408048bb8476 0x9a40c081cd0512) (w 0x181c0f781ed0d9a 0x9a445446cd8c6e 0xddc2ec803703a2 0x3fc38280c50192)))) (q (q (q (w 0xfa403082470202 0x9a414446cd8d9a 0x22ec20086cc9153 0xc5c468835505ba) (w 0x162c32284c50632 0x22fc24f849b0762 0x22f2322c0210476 0x191435546cd88da)) (q (w 0x1916010875f0042 0x174c45dc32d0839 0x10c445186f90f96 0x174e0a7849701e6) (w 0x53c2e985550e15 0x151e10085468ba7 0x151c26283110e3d 0x151e01086450ba6))) (q (q (w 0x151c2e9c0210e5d 0x18d630186348a8f 0x230a322c58f0b81 0x5244628709059e) (w 0x16723e5c23b029e 0x5f40e848bf8a5a 0x7fc2d148c382fe 0x23462008474918b)) (q (w 0x237e24f83b1117e 0x238e2a183170989 0xacc2d048df91be 0x239e2a1859c91cb) (w 0x843e588df0e5d 0x1f2c24d45478a8e 0x138a2a3c0210a8e 0x87c27047cb8072))))) (q (q (q (q (w 0x402474c22311bf 0x1eda475c05b019e 0x137a18bc40d062e 0x2372476c3b50772) (w 0xdc3e548dd85a2 0x2286450870a8f97 0xa5218dc3890635 0x171438448ef84d2)) (q (w 0x155445048f18ebe 0xe4c26248a191e2 0x23d601088a091e7 0x1aaa47bc34309dd) (w 0x163c33988cb02ae 0x91c0e3875f04d2 0xd72465c8f50042 0x14b426348f580ce))) (q (q (w 0x23ee1e8835c91f3 0x40247ec44d0ba5 0x23f446548ff80ce 0x55c05d45478a8e) (w 0x231610088c49197 0x151e01085470ea1 0x131a47ec5c90b79 0x186430081850412)) (q (w 0x186615482e5112a 0x24060c5805b03a9 0xafc308861705c9 0xaa413a861903d6) (w 0x3943214617889a 0x22a43ab86ab0386 0x2f414a875f0b16 0x1440c085cb04d2)))) (q (q (q (w 0x9b40e784e10c22 0x79c1158225057e 0xabc44a82750c2e 0x240417882ef0552) (w 0x842a3872f089a 0x9b62aa86fa83cf 0x9b2308c58b0e61 0x23c43d0426d83ce)) (q (w 0x22ac0ea46178e16 0x185c34e46198202 0x185e22684430042 0x23743af858b0505) (w 0x79c2a380210c2e 0x1c220f3c26d089a 0x1dc43af426d829e 0x9b43af858b11ba))) (q (q (w 0x110c0f385d3089a 0x11b420f41e78042 0xa0e383863a84db 0x18e230bc1810995) (w 0xc5c1f480c90ba2 0x168231cc05100c2 0x22fc31c8619055e 0x18ee1d888eb11c6)) (q (w 0x190e1c4838d0989 0x18dc1788613057d 0xfa40f781eb0e0a 0x1c2a0f5c0610c72) (w 0xabc178869d05ba 0x23ac13a81eb0c32 0x126c1d8863b0c86 0x7ae0108895093e)))))))) (q (q (q (q (q (q (q (w 0xd6c24d832d04d9 0xd5403383110862 0x151c24b80f303d6 0x1eda0f5c5d303ce) (w 0x3fc0e981ef806e 0xec447588bf0c72 0x8940c2889684db 0xbbc0ea81d30552)) (q (w 0x1d74385863905e2 0x126c32183b104da 0xfa644a88eb093e 0xfa41aa8431102d) (w 0x125c07981eb0b16 0x79c2a3802104ea 0x14b40f741eb8ba6 0xf4426280ff03a6))) (q (q (w 0x404067835f0c86 0x19c18881d502fa 0xfa60d588ee83df 0xfa40e7461383a6) (w 0x3e4206859d0986 0x14b426243e98c26 0x9b417388a08c27 0x225424f849b0c86)) (q (w 0x79c2a3802103de 0x1cba0f5c1eb0ba6 0x7ac0f3802107d2 0x53c01088a10a8e) (w 0x2c18441e783d6 0x840f3875083d7 0x7be226849a83cf 0x19320f3c51303cd)))) (q (q (q (w 0x1cec00580050012 0x1cf21f4c49504db 0xb92010c02103ce 0x16042e041e78c36) (w 0x151e196841e85cb 0x15e22e9c3b10935 0xef41fd46198a72 0x39e09780e68c37)) (q (w 0x7aa31bc32d0841 0xdc20f5c33f068a 0x107a31cc3f50646 0x1ec31c463b8686) (w 0xdbc00f83688c73 0xcae19583688c87 0x1ec19183f506d5 0xd641da849c86d7))) (q (q (w 0x1134368470787a2 0x205e47482ee8f43 0x150e18785430989 0xcf2450c8ed0939) (w 0x188c32448ab8076 0x127a324c545063a 0xebc26f45d38ba6 0x1a82450c8a10766)) (q (w 0x122420c48dd889a 0xc64067840c91d3 0x23b615c859e8633 0x23c627383c5069d) (w 0xdf6235837d08d1 0x712234c3c306a5 0x21bc419403d807a 0xd6a419c5c708d7))))) (q (q (q (q (w 0x10943c5486f8622 0x1b5c28586dc9207 0xbd62e282f4920b 0x11411a84ed0389) (w 0x24262e2880e920f 0x15e2485c3df0939 0xf9424f490d87ca 0x156419884de921f)) (q (w 0x172c30f831c9223 0x244e16b8698863b 0x224248ac1490935 0x21ee43d83110886) (w 0x1b7a448c5170db9 0x37431847a18f42 0x24660b78660922f 0x176248dc1ab0525))) (q (q (w 0xddc37180ed01de 0x17d431646e38c5a 0x58c44c82fa923b 0x5140ac8120923f) (w 0x8b40e24921828e 0x249612685769247 0x131a493c3110819 0x39448b492989f6)) (q (w 0x24ae22787cc922f 0x231615d88c505e1 0x512496c2b9107d 0x13ba497c5bf046e) (w 0x16fa498c55f0682 0x14741ad49338906 0x24de24385be926b 0x16aa195c6430655)))) (q (q (q (w 0x15342c4858f05aa 0x190e230877485ab 0xf0c20e493985ba 0x91c177493b8836) (w 0x24fe0b284ba927b 0x12da4a0c16d096d 0x31413d494382b6 0x1f560a687d4928b)) (q (w 0x251e08882f90229 0x12d248ac4431229 0x184080494987e6 0x253610c85309297) (w 0x16fa4a7c4bf09a9 0x16c24a8c3bf0782 0xaec3e949538b1e 0x25560ad84b48fa7))) (q (q (w 0x121c49f495788be 0x256610b8530927f 0x9e24adc2490aed 0x604269495d8572) (w 0x2586244841a92bf 0xa424b1c1510ded 0x1d408b496584e2 0x25a62ab864492cf)) (q (w 0x11fc4b5c5c30f71 0x25be0de829092db 0x69a4b8c1bd0525 0xae417649738426) (w 0x14005863292eb 0x1e4a4bbc72d0012 0x18ca3c9c34b0142 0xdda4bcc0d901be)))))) (q (q (q (q (q (w 0x69a4bdc393086a 0x89c0d8402b8056 0x1e124bec4df09c6 0xfbc43a497f897e) (w 0xd7407b849c90eb 0x244628289109303 0x211e2e38167108d 0x19424c1c44d0b41)) (q (w 0x1a4400280090016 0x141c28b87568d23 0x261e14f8292930b 0x43c08980850855) (w 0x65c12d81de9313 0x109420f498b80f2 0x263e2a784d6931b 0x14844bf4991864e))) (q (q (w 0x264e10285a292ff 0x265611b83cb0ac9 0x264e15e899304f1 0x20ca424c5831091) (w 0x5f44ae4833853e 0x23e1ca808e932f 0x1b121cac17f10e1 0x2252438c8950492)) (q (w 0x11fc4c648958492 0x266618884c8931b 0x155c407499b82fa 0x267e14c828a933b) (w 0x1b1241ec1c11079 0x21c643889a18a32 0x268e359899f0d5e 0x268a438c8710d65)))) (q (q (q (w 0x1f3c2c349a38aaa 0x225628c8894934b 0x14004800b0c39 0x14dc15785b0934f) (w 0x127c2bc82f10886 0x26a612683e502a2 0x23da3c9c06f0f25 0xe8419448f7897e)) (q (w 0x26b61f0849e9357 0x26be27883c50699 0x18724d8c073021d 0x43c148807d04e2) (w 0xd4430ec1bd1362 0xd464d88355081e 0x7421cac5070729 0x187402486af0a3a))) (q (q (w 0x18760be817f021e 0x265e4d189970d61 0x19e24d8c26f0519 0x200435849b39002) (w 0x14444cd48019346 0xea410c85529337 0x1b044bf86be936b 0xd461ca899b06a2)) (q (w 0xd4435b8089021d 0xe564d081d086a3 0x43c0be817f0092 0x21c21a8c3510d5e) (w 0x200433c8351053e 0x19e41a882a10d5e 0x5f413e43519002 0x314360c9a30d62))))) (q (q (q (q (w 0x1a5c0aa835110e3 0x12f21a8c8010cf2 0x9bc4264801877e 0xd461a886b8909b) (w 0xbc24dbc20f0aa5 0x1b0c4d349b9829e 0x1e1e25f8786934f 0x12415083950d5d)) (q (w 0x3140bf81110226 0x1a5c0aa817d0d82 0x14dc4ce856e872b 0x266c35f85890f1a) (w 0xabc21286bd07be 0x109c35b851704f2 0x1aec1ca86b902fa 0x1b144d186b106a2))) (q (q (w 0x1b0406886b8872b 0x26ee4d186b10d83 0x109c3c449bd8cf2 0x26ec1ca8678937f) (w 0x1b063608678872b 0xe564cb83950d8d 0xa7c0b586c308d5 0x26cc1ca86b30d2e)) (q (w 0xe5635c89a30d62 0xa84087446b8b8a 0x26a432f81690106 0x1acc44a858f0d5e) (w 0x31435f858908d6 0x145c34b827d1336 0x268c358817d0d8a 0x109435c86bd0cf2)))) (q (q (q (w 0xd4435d89bb0cf2 0x8b40ec803c88d7 0xbec30e810f0526 0x31413c82af053e) (w 0x5f44d186b104fa 0x19e436389970d66 0xf7c362403d8292 0x1af4226803d093e)) (q (w 0x109435c846b0d8e 0xd4435d89bb0cf2 0x1adc21386c0807b 0x1ac41a886bb007a) (w 0x21c408a403d9346 0x9c40dd837b00fa 0x123c1478293134e 0x19e4150841b0912))) (q (q (w 0xf41a886bb1376 0x7644d086ae83b3 0x1a5c0b4865e845b 0x251c08886b3048e) (w 0x1240bf81cf007a 0xe5413e80c51186 0x268c35881d90d5e 0xf611689bd02fa)) (q (w 0xb520bec3a91299 0x13f4271417f8b8a 0x8b627e84e083b3 0x25ea123c4fd0f95) (w 0x14843c342d58a5a 0xe5627e84c686a3 0x22da235c45111cd 0x14b4315461d8a2a))))))) (q (q (q (q (q (q (w 0x197e0b588328c57 0x99a33cc50b1191 0x239a132c26503e6 0x1c07342678716) (w 0x112c1bb40e78006 0x1ed43414697888a 0x63c13e46678cce 0xc7601e831c8d5f)) (q (w 0x16ba2dcc5c30b71 0x163c2c346b18742 0x1cc0dd81e08d67 0xc3c29d84c48d6f) (w 0x51c0aa81208d73 0x17a406a46bb828a 0x170206ac03d0b96 0x14cc41746bd8ac2))) (q (q (w 0x1c7a360c4f70d7f 0x12da361c3e507c2 0x11842d846c59002 0x1e1e23f84208d8f) (w 0x15da3dac29d0525 0x25ba400c21f044e 0xd0c41a482f853a 0x6b601e81ac9067)) (q (w 0x173a2e5c03d0b95 0xf43db45cf807a 0x176601e85d88f6f 0x175a2e8c03d0ba1) (w 0xf430445d7807a 0x182e01e860a8c13 0x1752302c03d0c09 0xf430045d5807a)))) (q (q (q (w 0x7c601e81f08c03 0x218bc03d062d 0xf41dd4001807a 0x20d601e88968777) (w 0x18fa01ec03d0dc5 0x147c47b46e38c52 0x6f429084f090e3 0x172c2ee4895897e)) (q (w 0x175c2fb45dd80d6 0x17f40d848978322 0xf7c2bb48b78c0a 0x1400486549187) (w 0xdda3a3c7470016 0x116c34848e78bb2 0xf2434848f788c6 0x171448487b90872))) (q (q (w 0x162c4568777074a 0xe7c358469185a2 0x86410b81388d63 0x251e14f828e8433) (w 0x9e413d8017112d 0x7cc0fb82e0912f 0x79e0f881e685c3 0x13ca0f8c2990fc1)) (q (w 0x18b24a6c1bf0696 0x1f124bdc47108de 0x1f16149828f036a 0xa1e071829b050d) (w 0x2102473c30d11cd 0x6ac27b48418356 0x266e0c481d4932f 0xf9a4d0c0d101f9))))) (q (q (q (q (w 0xa419449a38c6a 0x14cc29a88a4934f 0x14d619983588a67 0x1342452c06103a5) (w 0x26ce2bf87f50302 0xae268802b099d 0x43a396c3ff0e59 0x10435d49bb81be)) (q (w 0x105c2e049bd800e 0x37c06c8308882f 0x1cea4e0c1690222 0x182a299c5330e5a) (w 0xdba396c2b1056e 0xbba1b7c427010a 0x11242ce473b829e 0x75218dc31b1387))) (q (q (w 0x182c32949c580ce 0x271e022834e8ca7 0x9ea4e4c1c704c1 0x11343ed49cb8572) (w 0x273e2ad83ba939b 0x10524e8c57f051d 0xf7c19985051302 0x14f429d83ba9303)) (q (w 0x2756021834e93a7 0x9040ea49d7828a 0x18d41f54185830a 0xc3c479849e8483) (w 0x19c1af43eb87b6 0x27661fc84b491e7 0x126c24e84471051 0x3b407785d893b7)))) (q (q (q (w 0x277e15a859e93bb 0xbaa4f0c3110cf1 0x53c4ba49e3848a 0x18a431f845292eb) (w 0x12dc1fc842e88a7 0x121c2dc46298972 0x279623783ba8c7f 0x279e112822b09c1)) (q (w 0x1f224f4c49311f9 0x54449e47c98622 0x27ae221849e927b 0x3f24f6c0d30ba1) (w 0x15da4f7c05101de 0x1bda4f8c3b90762 0x70c14a46f78296 0x27d6243896a93e7))) (q (q (w 0x7124fbc01903a9 0xa540a280410466 0x27ee243815b13f3 0x16822f1c5e300d5) (w 0x87c0d949fd8892 0x15ba4ffc1d103aa 0x15bc3ad4a018aba 0x28164fa86de9407)) (q (w 0x15e2503c11d027d 0x23b43824a09849a 0x27d43754a0b8a5a 0x160c14a4a0d8dea) (w 0x1dc2508c839141f 0x14bc5014a1385ae 0x63413f4a038a5a 0x26542e0418d856e)))))) (q (q (q (q (q (w 0x1a4434a4a15828a 0x64c0e746918cfa 0x2866159859e942f 0x13ca50dc249110d) (w 0x5c0ea4a1d8386 0x1b40234a1f801e 0x22243494a218142 0x60c15b827e9447)) (q (w 0x289605080468307 0x15ca2fec5fd13fd 0x8f611e81d3044e 0x9e22b9c29f0225) (w 0x17fc0d94a27856a 0x6ce197833306ee 0x1702514c0410389 0x1ee21e5c1450796))) (q (q (w 0xe442bc4a2b88da 0x135c0118972945b 0x6a60d482948047 0x25ce4148a2d06ed) (w 0x251a0d6c1ad09c1 0x16e2516c8390b06 0x1dd438182c90ac2 0x28be299858b0eee)) (q (w 0x15e2518c54d034d 0x14cc0fc4a338492 0x195e299865683f3 0x1faa165c5330595) (w 0x14cc3dd47eb8a66 0xb0629982c08f77 0xb32161c5330585 0x14cc16242cd8a66)))) (q (q (q (w 0xb2629982c8858b 0x12413c533104d 0x14cc44c40058a66 0x2629980089133) (w 0xbd2005c5330015 0x14cc0f542f58a66 0x247e299891e83d7 0x1f8a32fc5330cbd)) (q (w 0x14cc3e247e38a66 0x1f1645f875c8a67 0x1bca102c2050325 0x59c3444a239446) (w 0x140064a3582be 0x20ee41d85a2946f 0x16c41d482190aa5 0xb742c7858b0272))) (q (q (w 0x28e60ac86aa8aa7 0x56432e4a3b8e12 0xda2457c8af02c6 0x171c3a44a3d8a46) (w 0x290606886f2947f 0xc0c17f82530585 0x5cc14e8a438b8e 0xed41d88358948b)) (q (w 0x5640b386a4948f 0x2c0048a369493 0x292e027835c946f 0x16f2526c2d30a65) (w 0x18c2527c28f0b06 0x25f2528c0050016 0x2440164a538f96 0x253e290894e94ab))))) (q (q (q (q (w 0x295e15882b70c11 0x296634480d10dd5 0x1a4a52dc14b0cb9 0x1fdc33b4a419482) (w 0x29760ad84b88fef 0x1a92497c92f1105 0x197252fc15502c2 0x3fa530c15502ba)) (q (w 0x37c32a4a638096 0x4740fc4a6581b2 0x4e409a809514cf 0x56c5214a698596) (w 0x29ae4fa86ac9487 0x7c62c6819b03e1 0x14ca348c6910cfd 0x1992536c2fd04b2))) (q (q (w 0x5240b4849d07ca 0x6dc053804694df 0x4e412a82ca808f 0x6de1fa80970176) (w 0x131a538c2110b5d 0x3943284a738302 0x3253ac67701ba 0xf8c4924a7784e2)) (q (w 0x294253cc557124b 0x28c0594a518012 0x25be134896e94f7 0x259a53ec5850f09) (w 0xc4c4734a7f8852 0x32406785d891cf 0x1f5e3eb81f89503 0xd62541c5850529)))) (q (q (q (w 0x23e43a74a858716 0x13ca47cc1810336 0x5f401649af935e 0x11b44344a8789a6) (w 0x2a2e4ca81429513 0x9a546c1990ff9 0x26b2013c1f90f9e 0x15340fc49ad82a2)) (q (w 0x2a460b782fa951f 0x135426880291355 0x2a4e10e81f89357 0x2a5622c845f0015) (w 0x2a5e34d82d70dc1 0x15e42b883b31345 0x2a662b185c09347 0x134a54dc55f0b71))) (q (q (w 0x2a76292819d064a 0x21f60cc887d03bd 0x2a7e22884490775 0x1eca550c14d121d) (w 0x121c4a147b38296 0x2a8e16182fe9287 0x15da552c58509ed 0x1afc0ed4aa787ca)) (q (w 0x64235fc28d04de 0x2aa613d827d056e 0x2432555c34d09ed 0x118c0db4aad849a) (w 0x15e02b89dc836f 0x1ee2536c29d14d9 0xf262c785bb0792 0x252a557c8990601))))))))) (q (q (q (q (q (q (q (q (w 0x8d41494ab1829a 0xb5c0b582fe9567 0x2ade10881a6956b 0x135255cc07f1375) (w 0x28c62c484cf1462 0x2aee19281a509a9 0x1b3a482c5131209 0x15844844abd8f7a)) (q (w 0x158427842c5858a 0x2b0628c8756957f 0x2b0e37985190d91 0x253a560cac10db1) (w 0x1592562c325033a 0x164c4064ac78462 0xa743d4480d823a 0x1d44281874c8f53))) (q (q (w 0x115c22e82828e9b 0x7e43f18abe8507 0x1f0619087c0957f 0x131a426c84d03f1) (w 0x84426845018a02 0x82c2684ac98056 0xfbc0594acb8056 0x203c2b082ca959b)) (q (w 0x203e2b2880e959f 0x2ec059822f04c1 0xf5e1eb849c84c3 0x2a3a568c5d714ad) (w 0x15344264a8f8b26 0x8ac2ba484d8b62 0x152c23185a88aeb 0x2b5602880fe95a7)))) (q (q (q (w 0xb2c2d68a8f0b5d 0x203e1e4880e951f 0x1ff256bc1c10529 0x295a3fec54d14e2) (w 0x158441e4a71847e 0x273e2ac89ce907b 0x118c1fa80970755 0x74a56cc54b0642)) (q (w 0x8dc5554adb80aa 0x20ca053c0a9014e 0x122421040a98846 0xa1e1348286846f) (w 0x1ada419c29912dd 0x143435c46b78542 0x25be2e388388d73 0x2aea50dc5191435))) (q (q (w 0x16245694aab8b1a 0x2b4e15085329577 0x2a3a013c7eb004d 0x14b44e94a8f8b12) (w 0x273e29789ce93a7 0x6da053c233014d 0x171453641b7810e 0x6ce19a81b294db)) (q (w 0x21323d6ca6f0f59 0xa7c17a484d8b12 0x1eb60b587ac85eb 0x25ca426c2cb1099) (w 0x18c0804973910e 0x26dc1824a6f8296 0x218c3eb43058b56 0x1e36458878c90c7))))) (q (q (q (q (w 0x21d624a855f10e9 0x502329c6530ab9 0x53c33b48b1823e 0x2b7656b81f8936f) (w 0x44254cc4951531 0x2945664adf80ee 0x140c28486dc959b 0x1ef44488abc95c3)) (q (w 0xd841cb83288f7b 0x1b6c28c875a86c3 0x115c23d84b69123 0x2b8e2c2828e957b) (w 0x2afa388c7110e99 0x1bba3a6c58504de 0x225a572c6f30a06 0x1c6a0f4c1e90562))) (q (q (w 0x1bb2573c71f0a06 0x2892574c6c90a2a 0x70c1a38aeb80e2 0x2bbe162877095db) (w 0x9fa578c3ff0e5d 0x2792579c2f1039a 0x110c2b8849b0456 0x16b41ee83d50a6e)) (q (w 0x160c2bf85ed0b56 0xaa432b828f03f6 0xbc4157873b1436 0x1b4457885190492) (w 0x16b61ff82e7054e 0x1ff24f2ca2b0935 0x1c0432b84bf0a3e 0x1b8415386f90d02)))) (q (q (q (w 0x221c41447fd91fe 0x101413e85d9039a 0x14643668a2b893a 0x1b341148aee8d9b) (w 0x1764414422987fe 0x16c07682288d9b 0x2bc44f7810101f6 0x16b44f284430ffa)) (q (w 0x1bea114c3ff0da2 0x1ff60a785ad87fe 0xb5c180880d1131 0xffc406c6690d42) (w 0x8a40a681490ffa 0x1cbc23786cc8453 0x126c24f805b01da 0x1cac4f7810101f6))) (q (q (w 0xb542b846cd87fe 0xbbc515822b08e2 0x295c578823f0a32 0x1b342ec85d715e6) (w 0x27bc39586e70df6 0x3ec076810100b6 0xffc36846cd87fe 0x8a42e286cd13cb)) (q (w 0x8a42e287fc8d9b 0xffc34242298d9a 0x1ff60e081f88d9b 0x1c92114c2290d99) (w 0xbba366c3ff13ea 0x1b324f7c2ed14e2 0x2940a242298452 0x266a242c4851457)))))) (q (q (q (q (q (w 0x152c11d8727120a 0x266e36885af0602 0x1c3c12d89a90cd1 0x2afc0c08a8d03be) (w 0xa542c2826f04fa 0x1242c781bd0e5e 0xffc392814f0202 0x16b411483ff0dce)) (q (w 0x2bbe2bf829494e3 0x29c611481bd14e2 0x29c2579c4610d41 0xc3c4bd4a7193ea) (w 0x104c02e85d106b2 0x3ec08080ed01de 0x1c540a783df1216 0x1cac39287270e5e))) (q (q (w 0x148429189f507fe 0x16b453884f90452 0xc3e1628a6c81db 0x1322076c22901da) (w 0x9bc14a42298026 0xffc07686848827 0x9fc0fe82f081db 0x299c0a145ad856e)) (q (w 0x29b61ef8a3294cf 0x18ca538c15b0d39 0x4d409c80910236 0x2b560778ad4826b) (w 0x27fe0c4851513fd 0x2b4257ac3f712ed 0x7540e78051044a 0x9544254ad184ee)))) (q (q (q (w 0x55c53485610372 0x2b404f849c8373 0x27e12683e512c6 0x6e42e08a790cd1) (w 0x2174485844308da 0x163c18786fb029e 0x8f450040ad8a2e 0x193c4ff831f0722)) (q (w 0x172c2e7861f0bf6 0x1f94479832f066a 0x145c05686d100ce 0x2b61ff84db07be) (w 0x295c23882d50ae9 0xbc424e85d70bb2 0xf9455089630096 0xf32025c14f049a))) (q (q (w 0x157c052834107de 0x116c20a897708da 0x55c0dc8035036e 0x3fc02586690bba) (w 0x71c1ff87150e56 0x262c334404b829e 0x2afc04f83470612 0x9bc13885e70f0a)) (q (w 0x3d414a85cf0b0a 0x1bec0a7804b01de 0x31418781bd0a46 0x1c5435080c7019a) (w 0x2b44178404b87fe 0x3340a7824905de 0x266a04fc519018e 0x20344bb806108c6))))) (q (q (q (q (w 0x17140ac848d092a 0x27c37d82c5117a 0x314056804b0da2 0x1a8439580c7019a) (w 0x3b41ff872f07fe 0x12e1ff86e70d9a 0x27e0a983e31495 0x2b62e585e901ad)) (q (w 0x2b206bc15714d1 0x12c34240ad880e 0x934330404b87fe 0xa7c08b40ed8492) (w 0x3d605080b281df 0x12ca0dbc98515cd 0x148455f41b987da 0xe461578944861f))) (q (q (w 0x8b21e6c4831535 0x2a5a0e4c5010392 0xa7c181422d919a 0x8ac0f3441582ea) (w 0x22e443286308967 0x1b8c22a450182ae 0x17c18a888c8aeb 0x179e02d89dc862b)) (q (w 0x1c122f4ca1b0eb5 0x12fc294464f8b8a 0x14dc0c084d709a6 0x216c2bc81d50616) (w 0x1b361aa824b00ca 0x1b8e1fa83ef14a1 0x15d2046c08d0271 0x31c2ec4405880a)))) (q (q (q (w 0x63c1144785819a 0x22f4382418f9022 0x4400984ca8453 0xe6c1cb84ce8997) (w 0x1aa428186aa8737 0x1c242818702901b 0x212e0b889d89023 0x201a19dc33b09bd)) (q (w 0x1141a6480784be 0x2b221a6c4ef09e2 0x130c0ea45a78b4e 0xf7c124888d1466) (w 0x21961e2856490b7 0x283c210823509da 0x1192466c5bd0b7e 0x108c20c4985887a))) (q (q (w 0xd443a7499b88fe 0x224428b850b0e3a 0x29f441748918eb6 0x108c0108744905f) (w 0xc2c0c483690de2 0x14b42608613098e 0x113439549d98e72 0x27fe3ae87c58f8a)) (q (w 0x11b418089150ee1 0x193c11482c50b12 0x1d3c4cd874513fe 0x19c41b7868f13b2) (w 0xd0c41786db0496 0xf3c443823b05ce 0x1ce43ad88911406 0xc0415788d4858b))))))) (q (q (q (q (q (q (w 0x11fc2e3817b117a 0xf7c1f187450ce2 0x6242aa86f086df 0x147c36d874f098e) (w 0xdbc38e82c50a46 0x1d6c4438a030476 0x1ce43aa88910a5a 0x23e414c81dc858b)) (q (w 0x23b44b5875c83bb 0x14b429081dd0de2 0x1c120eec1bd08fe 0x13ca1b7c2c50bd2) (w 0x280a263c3430a46 0x23fa327c75b07be 0x7743a24771829e 0x233c44383df0476))) (q (q (w 0x1d6c162871d0e0a 0x22441b786db06a2 0x77639c87550e9e 0x1c741a184231479) (w 0x280c1e7872b0622 0xb16309830b0eaa 0x19c41a180870ec1 0xf3c1ef83e50e3a)) (q (w 0xb143a2875b1406 0xdbc36d86130616 0xb163aa81dd0e72 0xb140ee850b0eb5) (w 0xb1628484de83bb 0x13821a8c5030eb5 0x77429783511236 0x774283864e86a3)))) (q (q (q (w 0x2a0405f840886df 0x6c40e5810101fe 0xcf431286270bfe 0x221c26f84e10076) (w 0xdcc1b7875b0a06 0x774297837503da 0x124c11441b18d1e 0x1a3c4ff81b1029e)) (q (w 0xcb43c341b18e72 0x14240f6c4df0397 0x8a6297829d0db6 0x108c38e850703d9) (w 0x1b6a0f6c7450a5e 0xb162978299058a 0x1d7416288ed0de1 0x7b43d8832d12da))) (q (q (w 0x1d1411487050a5a 0x77439c83510362 0xcb4213841c8363 0x140c32784df0e3a) (w 0x1d120f6c52f0eb6 0x1d120f6c1ed12da 0x7b43ae89030f8a 0x6c639c81dd0362)) (q (w 0x12720eec51b1185 0x143c2b841ed82a2 0xffc35042298a72 0xb1420d86a2858b) (w 0xd4622b84b702b6 0x1fba1b7c63706b9 0xdce350859108ae 0xdd63ec84c50dd9))))) (q (q (q (q (w 0x102637383ff0dd1 0x6e22c8c4790b79 0xc4426241b988fa 0x1344109802a8c27) (w 0xcb42ab88548057 0x12fc3fe84f68427 0x1fec33386ce8ce3 0xffc4bb468f8202)) (q (w 0x241a7474584da 0x163c232474f877a 0x141429a47558b2a 0x157c1a484ee8a0b) (w 0x3fc00780fa8693 0x2314472860489df 0xa540eb828e8a6b 0x404018831683af))) (q (q (w 0x1eda18bc31901f6 0x40420680310026 0xd4271431981f6 0x181612380ff0066) (w 0x1d8637d83ff0df9 0xdca366c3e30d99 0x192c2a4437388f6 0xb0c35047c58c16)) (q (w 0x1ff60b98aa28fdf 0x23ca417c3ff0e49 0x1f6437286c915d2 0x122451b47d98dce) (w 0xae41754855891e 0x221e1fb895685d7 0x18ca448c38f1509 0x11fc2dc463387fe)))) (q (q (q (w 0x23561248228919f 0x252247cc54b09ad 0xf1c210491588be 0x32c4f64949828a) (w 0x1246248894892af 0x16724a4c3bd069d 0x22ac26f49d98a7e 0x111c2ce48ab89c2)) (q (w 0x252e0a5894a93db 0x13124ffc36109ad 0x124c2104a018f5e 0x168250dc3091407) (w 0x11444ec4a3d8886 0x292e03389a093b3 0x9b2534c44d0931 0xdfc319ca1b0c66))) (q (q (w 0x1de21bfc38306f6 0x170c1a8438382f2 0xdb61fa836c86a3 0x1b603b806d0c99) (w 0x205a03bc0c70b9d 0x1c407a477993ce 0x20960a88824902f 0xb0a53cc44f093d)) (q (w 0x9241754a7d84ae 0xa3c13781f8950b 0x2d409d80ba952f 0x82410082f08277) (w 0x2a6e0aa85cc8403 0x4ce09982ab0271 0xaae2d982af1401 0x9fa23bc4770835)))))) (q (q (q (q (q (w 0x7ba0fec1ff03fa 0xcfc00241ff88da 0x9cc3f141eb83d6 0x253454684c7001a) (w 0x2b942c484bf158a 0x9ce27c870d1586 0x10e41df8399146d 0xfdc1f88a3684ff)) (q (w 0x1f8e06f8110898f 0x29ba418c8310b75 0xf7c4ad4a019502 0x2a8e22686e6951b) (w 0xbf62dd8ac705f9 0x15e2561c3d508e9 0xbfa121c51b0486 0x106a53ec30314fa))) (q (q (w 0x14c2e84ac590aa 0x145c3794ac780ba 0x10942044ac98dca 0xf0413f864495a3) (w 0x191645186e08783 0x28dc572c45b0d35 0x5021e0c3c10732 0x109c20d4ae782b2)) (q (w 0x2bde22c869a95d3 0x28da57cc3ed146e 0x30257dc3ed0152 0x1b9c1ff86e904fe) (w 0x11961c0846495fb 0xf041cc83fb87f6 0x12a420d4afd95fa 0x2bf6204827f15fa)))) (q (q (q (w 0x2bfe1cc84271589 0x10f4545ca8b0b81 0x198c1f78a370876 0xf3c24f8aa10292) (w 0x19f41cc827f0886 0x9fe57e86f315fe 0xe6413f8af90dd5 0x10ee3a7876484ff)) (q (w 0x9fc1cc8af7146e 0x9fc1cc83fb15fa 0x12a41fd443d8782 0xf041cc827f087a) (w 0xef43b2427f8812 0x9ce13984088733 0xef637088a30811 0xf221e0c41f0811))) (q (q (w 0x8dc51b43c98b8a 0x147c2af87c107f7 0x16241a18871097e 0xcb4501443d8812) (w 0x1bbc139840909be 0x21542e044a9887a 0x1a6c3318ad90e9f 0x12a42ab858f1352)) (q (w 0x9cc20484230dd6 0x12a637983bd0b12 0x28dc438cad90d35 0x16244d4866315ca) (w 0x9cc37983bd0b1e 0x2b9625484091166 0x198c20488710e9d 0xef42c785891352))))) (q (q (q (q (w 0x7aa3a7c2730de6 0x102434d8ae50fe2 0x102425488550782 0x159417085b08783) (w 0xf041bc854b15b2 0x26a4331874f15ca 0xef42c782e70b12 0xb86139843d0de6)) (q (w 0x1024170896d0dd5 0x170c1fc893e85c3 0x52c33186eb0846 0x15c21dec409029e) (w 0x20d21e0c53d114e 0x21cc204443d8de2 0x1bbc3bc843c8953 0xbc415483c10952))) (q (q (w 0x163c20486ed05de 0xf062cc827305c2 0x6ac2b48a7303bd 0xd0c37784e309be) (w 0x2b142108363065a 0xb84376827310aa 0x1b24043823b0812 0x9ce12686630492)) (q (w 0x21c34d80971195 0x198c364827307ea 0xf0411d824d0492 0xb8621387a284e7) (w 0x102413983bd0cfa 0x9ce37984090c8a 0x25321dec15710c5 0x12da1e0c4bf0a42)))) (q (q (q (w 0x1eda13fc4bb04fe 0x124c3cb443d819e 0x12a60a4814d0cc6 0x1b9422687cd0de5) (w 0x228c37a878f0dce 0x14f60ac869a89c7 0x198a322c041028a 0x234c37983e515d6)) (q (w 0x1bd424b8431068a 0x12a407986451146 0x12a625484e30dce 0x11fc13fc5c704fd) (w 0xe041e3892089c7 0x6f41378271069e 0xe063da8385051e 0x95c44c82c30fcd))) (q (q (w 0xe162ca85bc84af 0x18b2322c1710969 0x1434492474f958e 0x941d183288f6b) (w 0xca618888c8804b 0xa3203bc0cd00ed 0x205a3f3c5c10b06 0x281c44c486387ea)) (q (w 0x12fc295487182ae 0x74c0d584f509ee 0x23cc1ad856b065a 0x19c28d81c706aa) (w 0x1c940a7890a89eb 0xc022b5c46d090e 0x230c0a4823b0fde 0x25bc39247ef9216)))))))) (q (q (q (q (q (q (q (w 0x15842da85b70fde 0x1bec28d846d0aae 0x642fe456b8ad6 0x1cc4223803d0c5a) (w 0xcd4394856b1212 0x124c3918981065e 0x1f944468499071e 0x1cac243872507be)) (q (w 0x1cbc033851b08da 0x74c2ab8996807b 0xeaa28dc24912b6 0x1b3434940238046) (w 0x28722dbc67b0a3a 0x9a44d245fd868e 0x7dc3f7c58d097e 0x1654005487383ea))) (q (q (w 0xa244d585871262 0x135426883a1042e 0x12fc0e081f90342 0x23bc439858d04d2) (w 0x134410b82888383 0xc1a10bc58d0342 0x135401489ab0bfa 0x9a425f81a1042e)) (q (w 0x2b5c3f781c10b1a 0x19c49a402984d2 0x85e1a58a1c8383 0xc1e01484eb11dd) (w 0x694002832711f1 0x16dc32d41a58b1a 0x259450d45b78d06 0x21ce14b828c8fdf)))) (q (q (q (w 0x16340d082db0511 0x23261348adc914f 0x232e2c681a1131d 0x39447cc9f306fd) (w 0x222423f84309243 0x1cf449ac41d0842 0xa428f872f07fe 0x1e1c218493f860e)) (q (w 0x13624b2c41d129b 0x2594343898f913a 0x222412483ff04d2 0x24fc18380290a3e) (w 0x2186430837e92cb 0xa1e13482870536 0xa427c82690351 0xb1c16c88c88353))) (q (q (w 0x6a44cbc289058f 0x92434f858d04d2 0x24fc4b280290a3e 0xa428f89348353) (w 0x11fc2e44935860e 0xa5427482e30b76 0xa413488c90b2e 0xb1c34c42e38aaa)) (q (w 0xb8a163c0290a42 0x9a416382890342 0xffc29086d30b1a 0x265a0d4c1a90052) (w 0x1a144e286a10302 0x1c54124828b0536 0x163413481a90da2 0x148449f851f09f2))))) (q (q (q (q (w 0x9a44c741a98052 0x27cc53a42c78492 0x2482163c269058e 0x9a4163869f01ba) (w 0xa1e06d8286858f 0xb1c34c89f3122d 0x148449f851f04d2 0x6a60d482870052)) (q (w 0x1bec1ff89350df9 0xdfa0d4c1a90aaa 0x1a1a06ec0dd01ca 0xb1e342828787fe) (w 0x1b44171c3ff0da5 0x2486124898e89d3 0x1c5a49ac7150e5e 0x24d41ff873d1242))) (q (q (w 0x13a43b08269058e 0xb6c35888ca9243 0x128c23e88c90016 0x161c21084310b26) (w 0x222449087c7083a 0x147c29083070aaa 0x9a42c681a90052 0x12ac2d84587897e)) (q (w 0x21ac43f45938b56 0x21fe33381d30d63 0x1f1c24781a511f1 0x14842aa88891242) (w 0x16340d480290a3e 0x6962c384bf04d2 0x69420f896d0861 0x15540d488891242)))) (q (q (q (w 0xa428f8521060e 0x6962c9842a8053 0x1344273863f0855 0x6a62a58589097e) (w 0xc3a183c58f0349 0x6a41838ab70422 0xa425f834b068e 0x10820d4c54b0b12)) (q (w 0x163c2d581a50b6a 0x16a42da8140834b 0xb7c26b8121073e 0xa9c08581a5156e) (w 0x1b0428f817f0526 0x6a4279897f09ee 0xa425f89f304de 0x152c2c785890386))) (q (q (w 0x1ad434e417f8012 0x1c4c13541a584f2 0x1bd437086f30d92 0xa7c17d41a9834a) (w 0x9e64a6842e8423 0xa4a183c293053e 0x2894335430f8386 0x1dfc39e86fd124a)) (q (w 0x161e1ff8497131a 0x1f6c2268a250cd9 0x260c3bf4593924a 0x260c3a445a987fe) (w 0x164e15c85a90b26 0x1b7c3908a8d0e95 0x2a3437545a98ebe 0x164c37986e50d92)))))) (q (q (q (q (q (w 0x11b421045938b52 0x11341ef84990b53 0x1c2437c870b0dfe 0x4342c3842b0b26) (w 0x13dc2ab84f9061e 0x13cc28f830704f2 0xdfc0e1897f097e 0x2884334410d8052)) (q (w 0x1c5439786fb124a 0x5fc1838279021a 0x155c279851f09f2 0xdfc0e184bf09ee) (w 0x9e620981f8821b 0x14844a7883d0332 0xd2c1a3842e860f 0x2b422c3c37f021a))) (q (q (w 0x60455b8139034a 0x133c268802b073e 0x15fc13781f90a9e 0x41c14a8029097e) (w 0x20f4187829f0216 0x10ac0bf80090386 0x4341a385870696 0x128c2dd402b86fe)) (q (w 0xac2738a0f0b82 0xd1c1a581c30856 0x1ada015c37f021a 0x41e2908ad30332) (w 0xae1bf85870056 0x6a2085c4870d75 0x43609f87950292 0x1db43d280c504f9)))) (q (q (q (w 0x10c01f8295021a 0x6041a584090386 0xdfc01581070052 0x28c41cf85b0821b) (w 0x2adc08685890b1e 0x261c0838029097e 0xdfc004854f0386 0x43457784d0821b)) (q (w 0xdfc0e180090a9e 0x70c41e8279097e 0x25c075410d86fe 0x129c25281110166) (w 0x941b080b282ff 0x17242a5815d09ae 0x7e411c826502fe 0x17042dd857f04de))) (q (q (w 0x12fc0d38a0f052a 0xd1c01580090052 0x261c0838043007e 0x434273837f0386) (w 0x1d8443582f082ff 0x3ac05a81110292 0x254c42682af041a 0xe5c1cf83a309d2)) (q (w 0x297a05ac54f03e6 0x3ac08881490936 0x2adc2d8844308c6 0xa425f80b509ae) (w 0x10c01f834b0056 0x5fc2a78987020e 0x11b414a857f0012 0xdfc0e18a0f0b82))))) (q (q (q (q (w 0x1722015c10d09ce 0x283c2dd802b0216 0x139c0e189870086 0xdfc0bf81f5021a) (w 0xa4c01482a68057 0x2d6015837f0386 0x58c058839d0171 0xe7401140eb9132)) (q (w 0x8e1d383a90746 0x15842dd82f70471 0x2b2c27385ba820f 0x28d2085c4bf05ee) (w 0x1a7c1ff856b1216 0x56435586a30d32 0x134455b83010292 0x16f42dd846d09ce))) (q (q (w 0x42c1a58347097e 0x15fc0148a0f0526 0x42e1bf81c3052a 0xbcc09c8121027d) (w 0x8c074810b05f2 0x153c25f80290afe 0x283c149810703f2 0x70c14a826f0086)) (q (w 0xf438a402386fe 0x9f42db80d10da2 0x139c0c085c10812 0x12fc1cf84cf09ae) (w 0x41c0fc854f0046 0xa4c2bf826f01d6 0xa405a8a0f052a 0xd1c1a580090386)))) (q (q (q (w 0xac1bf8043007e 0x13440cc8abe8047 0xc1c14a83a104de 0x8c5778521097e) (w 0x8e1bf80090386 0x168c110838d0775 0x231447282f105da 0x1bbc25f851a8057)) (q (w 0x256c3ec832d09ba 0x19c0e3835506ba 0x1bba01ec2491016 0x10e2ab84f509ba) (w 0x1bc410288e10be1 0x17c4317855c816b 0xef434d40e98326 0x89c07481fb0902))) (q (q (w 0x202c20480b50ae2 0xc344378249138a 0x1bac1e9835b0626 0xd741f186630fca) (w 0x1f9a05ac0670a2e 0x14dc2b8855708fe 0x2d426d852909a6 0x1f94376830b0dd6)) (q (w 0x10241aa886f06b6 0x202c0d58067038e 0x92428b89c50302 0x15e41ab8042816b) (w 0x159c01e40438ae2 0x230c3c386ea807b 0x2d41968043007a 0xb9c12482a71016))))))) (q (q (q (q (q (q (w 0x19f40e385170812 0x10e21e840c807b 0x2b0205ac11d0285 0x11e41a840e995c2) (w 0x41e2c487c081d7 0x1642085c1650909 0x108c0dc410d8b2a 0x3be0af80ee823b)) (q (w 0x2bd20a1c51110dd 0x14b43e2417f87e2 0x6a61f98afa834b 0x169a0dcc5150629) (w 0x5bc12b41f58b4a 0x4d60ab8134840b 0x14d211cc51510b5 0x3cc3474257917e))) (q (q (w 0x9e627e860484cb 0x1b32015c8bf0055 0x140c3ac42f3838e 0x1a5406886f485ef) (w 0xc1e06889ca85f3 0x4ce0be82190265 0xa520bec2f70ebd 0x141bf421984e2)) (q (w 0xc3e08f811b05ef 0x1c9a189c4350b41 0x218a18ac73507fe 0x33c07e4351812e) (w 0xffc394405b80b6 0x6960d2856e819f 0xd5e1ff896d0e6d 0xd6e1f8847d0969)))) (q (q (q (w 0x1cda1abc3570e51 0x34453740cf819e 0xe360aa88b086c3 0x1fc3f14397891a) (w 0xda41cf832a873b 0xe862c1828e8657 0xe8e08f84590881 0xdb21d3c4270c75)) (q (w 0x47c545436d8642 0x2124131411f8b2a 0xc0c17f820d1062 0x1cfc1ff873084c7) (w 0x100420188e685ff 0x109c4b343a9881a 0x110627e84c4887b 0xc4420683930f6d))) (q (q (w 0x129628a8328890b 0x129e22484510481 0x13761aa80f3085d 0xa5c16784c110f5) (w 0x71c010873302e6 0x1ba406285150982 0x13d637e86a301a2 0x252c07f80391501)) (q (w 0xebc1bb82410296 0x70447184010c3a 0x129403383110a2a 0x1f2437480210e72) (w 0x24e435142418982 0x1ccc120873f0b16 0x13043e486e90042 0x1d8a27ac4f50483))))) (q (q (q (q (w 0x1a8c0b9861d079e 0x1ccc188840d0886 0x1f2437484c10042 0x13d412086fd09ba) (w 0x137648384168483 0x13d607d85e70201 0x11bc1bb882914f1 0x15da238c9db08e2)) (q (w 0x9fa27ec4991512 0x9fe37586e10f56 0x23cc33e817505e9 0x1bac1ef86e70622) (w 0x9cc372850f13ea 0xedc3db45158dea 0x15429d86e70fda 0x8e40dc8a3312b6))) (q (q (w 0x1b9428786f107be 0x12120dcc6f504e6 0x17c02a8111018a 0x263420440558092) (w 0xf4c02a837480bf 0x17c19683590286 0xf41888ad102ee 0x1b9428784c10de2)) (q (w 0x6e437586f504e6 0x15637385150dc2 0x198c37383110cb1 0x1bd413986e500aa) (w 0x17e18581c080ab 0x106a0dcc60310f1 0x8e6375847f15a2 0x25521bac4a500a9)))) (q (q (q (w 0x1bac23f81a90846 0x6a62048443089a 0x11fc252c4230c75 0x1b940d488208a2b) (w 0x1bbc373869b06ea 0x53c46941a980aa 0xe0c23c84c686eb 0x5d656881750ec6)) (q (w 0x110c0ba8aa30dd5 0x724114417580aa 0x5d441041c98a72 0xfc234417580aa) (w 0xda41b887ab09c6 0xf8c56886e504fe 0x24342bc86eb079e 0xc2c0ba86630496))) (q (q (w 0x130417385270882 0x15429c850f038e 0x1b9a0bac1a909b6 0x99c13fc9cf1386) (w 0xacc15d8a330392 0x6a429c850f107e 0x5d602a81750dc2 0x18241dd86230635)) (q (w 0x11fc20442678712 0x167218dc5c70b7e 0x23640dc4371889e 0x1544f086e68707) (w 0x14e44f6838288d3 0xdc629c86f106e2 0x11a41b8831b0dd5 0x7240c585570ab2)))))) (q (q (q (q (q (w 0x6a429c84411252 0x99c519418b80aa 0x110441f82b30576 0x156c2ac85390a1e) (w 0x19f412489010de2 0x1b8428781a902ea 0x15411480550316 0x7260c586e10492)) (q (w 0x6a40e4854304fd 0x6a628780550a72 0x8a2133c83f00a9 0x61413382b30352) (w 0x1b8412481c900ce 0x1540ba867d0316 0xcbc47d40558a1e 0x6160a781ee82eb))) (q (q (w 0x107c1a280851381 0x6a61bc84648317 0x192c1bb85451385 0x99e28e88f48393) (w 0x3213fc1db0529 0x6f410c431b8386 0x148c54185fc8433 0x155c13f432f837a)) (q (w 0x1bb438685390ae2 0x8ec10786f3153a 0x340cb808103be 0x148c0de8219065e) (w 0xa52006c2730dea 0x148c00680818e9a 0x6f4040400d837a 0x8ac15481e68103)))) (q (q (q (w 0x52c3da87b305de 0x7ec4c58663049a 0x19f40de86f10102 0xa7437081c70f4e) (w 0x20600686e512e2 0x8ac154820703cd 0x1ed43d980af05de 0xf8c031824d0296)) (q (w 0x124c50785c0840f 0x86427384208433 0x1bcc04081bd0926 0x29dc14a40818dda) (w 0x198c040879304ff 0x6f437886f3040e 0x1b840e387a70cfa 0x343728971053a))) (q (q (w 0x1d340eb40818dda 0x6744c5807903be 0x198c1e0852104fe 0x25c414e86e1124a) (w 0x20437988950aae 0x102400686e5037a 0x176a006c00d1592 0xfea040c1f90f9e)) (q (w 0x2a84331807b06da 0x1bac25f89310cfa 0x154376851f1336 0x1b941a1800d0d92) (w 0x266c375844d137e 0x9cc1a186f50de6 0x23320ebc6e70dca 0x1bac103c47f0b8e))))) (q (q (q (q (w 0x1b8433e832d0fca 0x1b9c0eb86f3007a 0x9fe00686c90812 0x1bcc01e82070dc1) (w 0x1b2420486e703ae 0x124c20f432f801a 0xd5413f832f0862 0x108213fc40903ae)) (q (w 0x264442a432f909e 0x160c2bf81a3065e 0xa7c4a389870cae 0x1bcc02a86ed097e) (w 0x102413f800d0d92 0xdb62c785c880ab 0x155c24988cd0b82 0x147424b83df12b6))) (q (q (w 0x1b8420486f303ae 0x8e400686c900aa 0x77202ac40904fe 0x163c37285c10aae) (w 0x92424b85c904e6 0x1b920ebc6f30dc2 0x1bac5688423007a 0x102420d88cd03ae)) (q (w 0x1bcc370800d0d92 0xc6a006c4090926 0x1544a3898704e2 0x171c0608430807b) (w 0xf4249841b119a 0x363738409001a 0x198a01ec4270315 0x17040ae8557124a)))) (q (q (q (w 0x9cc2c786e5142a 0x240c24988cd0b92 0x3437785030812 0x37c56f405585ce) (w 0x15602a86f28317 0x53c21888151215 0x1bcc02a867d092e 0x283413986e50812)) (q (w 0xde44eb40558dea 0x1724166815b0846 0x124c20d88cd0842 0x102402a85990d36) (w 0x127a02ac2e7001a 0x2b1c4bd402b8056 0x88c27241d786ba 0x160c26e421f843e))) (q (q (w 0x251c4c384210836 0x15429e86e08447 0x1041c081c48473 0xa7c149886d0842) (w 0xf1c1a7427f828a 0x19f421884a9083e 0x125c006814504fe 0x8e424980550dc2)) (q (w 0x71213fc40906aa 0xa3c0208233053a 0x3450a8583141e 0x8e409e80550dc2) (w 0x1b9c0ff8140827b 0x1b9413986f50472 0x2da09ec13d04fe 0x198c51b8097040a)))))))))) (q (q (q (q (q (w 0xf9434d848d092a 0x126c24e8443079e 0x8e402a86e108da 0x8e409e81450de6) (w 0xa745268806827b 0x10220ffc0550dc2 0x28405181c50432 0x198c0ff800d132a)) (q (w 0x7fe09e869b029a 0x28dc1fa8097016d 0x4fc438843f092a 0x1a6c33181ff028a) (w 0x154370813d029a 0x2de13f86e50472 0x160c50a84930811 0x1b840068239128e))) (q (q (w 0x3605b867d00aa 0x171c5218a7d04c5 0x1bac1038408816f 0x3602a86e1001a) (w 0x90a02ac01313ed 0x18dc3f6413d8a82 0x8161e389d483ff 0x1cd210cc2c10019)) (q (w 0xb4400642398a16 0x98e1c787dc8487 0x9ce23c848304d9 0x1ecc05782af0119) (w 0x52c0318101018a 0x60410d408d849a 0x82400a808e84ff 0x23e2448384802b)))) (q (q (q (w 0xc5a160c47b0745 0x122c0a242cd8ba6 0x21c405c83ef0012 0x1c603880a106a2) (w 0xab218bc8a30ebd 0xa02156c1f90f9e 0xb4445687771126 0xb462aa800c8503)) (q (w 0x9ea18dcab10ce5 0x1e7c1bf434f855e 0x109c21e884306e3 0xe04578873c8703) (w 0x124c197438382be 0x16cc15782fb1246 0x1cf414785830526 0x1c418d43a387fe))) (q (q (w 0x108409f848b0242 0xffc02280410e7a 0x9a40068a410746 0x1a4c147827104de) (w 0xe0c36e82930e92 0x1161738a3b0e5e 0x96417d82c30d55 0x11451c87a90a66)) (q (w 0xddc4bd83d6808b 0x61c131864880e3 0x167413e840d0d02 0x290418b844d1326) (w 0x1cf414e800d0dba 0x1d240228297053e 0x116578872f0e3e 0x1d8a090c2970019))))) (w 0xfcc211817308be 0x2978d56 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,387322213545590788),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,1474612),(10,1207024627612819469),(14,7379454324941129851014),(16,8412530502476195242009),(17,69823915673428575634210948),(18,13423386765),(19,99517480665245),(20,15504023733),(21,309514329667076999896604573728),(30,8191322753158381510801),(33,262471096758649569837196713990),(34,123158255239240),(35,891808944829300871),(37,1139537711398584407),(42,468412297619251205),(43,15089828479207433445385),(45,382828509992763397),(47,887249263464357913),(54,7895895594564756512854),(56,8276203598841108847657971733495825),(59,1769943792292634630),(64,134155586617516),(70,4462526301070446559319323194892305),(71,17181663447),(79,5841613771736172991682704268525575),(83,8523413693230765957263),(84,1040455223679312073),(86,3210111784389709971460),(90,999901932352151694),(91,1013416031379783837),(96,127008492937417),(97,12147990675),(103,15436791910),(106,1918569481602930360324),(107,9335043388883103547537),(110,99516339626118),(115,995384038536683655),(116,15436415081),(117,139103322202328),(118,756683909819277361),(119,118760209064072),(122,7674566190327542120583),(131,9335097462319832735945),(133,15101190289),(134,17181712603),(140,65289410679057909577621637),(142,9445746396616157946057),(143,1035949974784049309),(144,12953526324),(153,623993416772076007855203000468),(154,66497856761722834489753684),(157,8228184702363708260488),(158,4612194969170645196841),(161,454910296508121096),(186,3837359664329499680776),(190,138553901154409),(191,1013429776952729684),(193,292763115857453076),(194,4612122919273994133529),(197,7969714102104837202053),(198,454899300049461268),(199,3837377660033156980741),(200,10773348923201055662084),(201,10773348927599370608644),(210,20605326119329653072569700807524859948),(212,138553499295951),(214,2231327531125883847744989360701444),(216,876630),(217,262470492369517729969126883367),(219,15436677225),(220,262470492258846274375459053572),(224,328801260268757017),(228,8275532637153536987399143838810156),(229,15101255751),(235,144297005506052078873583234401654204997650),(236,56631627399206),(237,1071984270166614182),(238,4169459609948582707241),(243,477416199010238508),(244,30225543832836829366861830),(245,981902929958609095),(246,436900846270685201),(247,563003286044188704),(248,125906699329705),(250,636377653311096785366848798888),(252,12483674284),(254,29140346839060),(255,67103315597525903238365257),(256,59927746158624),(258,126457260597391),(259,15101255873),(264,869298093987987609),(265,70428267821685761735778375),(267,1044962122311327879),(268,106115557081140),(271,468430990793383983),(273,999917327729623193),(276,4612194985665198686249),(278,139100905013300),(283,14698602694),(284,1026938370368806998),(286,34156139369251540314693640),(288,64681257979041852273532953),(289,139101174472756),(291,56631627014151),(299,14610384306913283522592),(304,515041091128496350622567727240),(305,8389238853),(306,7379454313388203778068),(307,360328107062009881),(309,508942496047636512),(310,981902380337037398),(313,1013432526067826774),(316,463926289104052231),(319,8707709976289488240677),(320,76473561128660095823421588),(321,9335065932723052347456),(323,117657945415704),(325,1507509),(331,8302003219802615193712),(341,5192923322689463487431827654090777),(342,846774598158876826),(352,137454054760605),(353,106115557081245),(354,1278039),(355,14362542104),(356,139100905971886),(357,139100905914525),(358,262473817284528615862038634516),(360,1581108),(362,1837528577726980174),(368,14430052505),(369,117659019157544),(370,15973769438),(373,562985691710398512),(377,73752924114242076028510225),(378,139101174235289),(379,981897982155833478),(380,9297969744653746610197),(382,77380476863314298903429304),(383,16913186940),(386,42540427933790804335859852463794749600),(387,562996687028002841),(388,109411205955716),(391,927853683961716870),(393,68725852823612),(394,15302574180),(396,262471096758649569834780794900),(398,30225949719762040749342724),(404,4612194982366664106057),(405,70126110248360382553465030),(407,1126026915335561383),(413,495453140528324615),(420,1044962122311327951),(422,71939646596776410226475208),(423,12684009492),(424,7564070381717485133959),(425,1035945575865442438),(427,139103657795686),(429,68010194893611054184792209),(432,3136275291041106698257),(437,7969916788280344584325),(438,141304090329280),(439,8191322699826899525640),(440,12349128836),(441,139103322202196),(442,4612122914325856264217),(443,1837526928123871308),(445,112709740839044),(446,138553499295900),(447,9798992004),(448,968384433152589977),(450,17181688027),(454,122060488810649),(456,12684795957),(458,59380540940324),(459,14698127513),(460,118761685917903),(461,9003056068993060839629),(462,7969898751339095335045),(464,2056376),(467,1040453574143320217),(468,32039928803546089866297350),(477,32039854985043497118449708),(478,122057334694033),(484,16980238529),(485,137453853335712),(486,139103724904655),(500,1004422578034016342),(501,3837377684225433083936),(514,37480611536679730579882060),(521,1532070),(522,1153027619291340945),(523,1126030763290714311),(541,569518312498405752418887893192),(553,37480611550193828399530060),(565,68726255427661),(568,123315045795675641727344672),(570,3911137635074820390988),(571,123709756735703),(578,2211045120614873819911350741155844),(584,14430101664),(594,1040455223880638665),(595,2535578531065335141706309204295696),(601,499957836982730796),(613,486445941138726917),(617,1062977070777794724),(620,4169292949822187552793),(628,14362673192),(631,17593863946245),(634,15089828488004130512916),(638,75562033158502675512950832),(640,515043811359164434478686937128),(642,4169428079254102941764),(649,15301681193),(650,127008694264009),(664,138554371571884),(674,13429734148748914294828),(675,122060287959111),(676,13429788191944442740780),(681,76472970796814341418229908),(682,1581237),(690,131407076245678),(697,972883633122779284),(698,37480611536681379847323724),(724,14430027871),(726,292763115857379348),(727,1153060608667254972),(729,46733271146521),(732,139104194666718),(741,213856219611140),(742,122056529387667),(743,216055242866692),(744,218254266122244),(746,1751958533056086060),(747,222652312633348),(748,224851335888900),(750,21762140573662811898560516),(752,3318025),(753,123615321566895229081010180),(756,7181180969),(758,42041906573270440252408935167459459104),(761,3219749),(762,3252517),(764,3350821),(766,1044962122311213191),(767,3350823),(768,1769972931565568044),(771,1769972933713313868),(773,1842030525603495980),(776,134702322122836),(777,486445941139349577),(778,3350845),(779,743153319124181060),(780,4612194982366664065072),(781,1008921229187940551),(782,3726625152843020312601),(784,309519165997544756919897989124),(788,633893310382813301942974087313),(789,37480722248671019093557292),(790,1783483732595425356),(792,756685010740740136),(793,8043708269820587851908),(794,1517771354580566092),(796,8560262140434175893637),(797,1040453574210543817),(801,1139544861244358813),(802,68010268698602297355378833),(806,963850593599782998),(807,58830852202569),(808,684627416702812184),(809,33551602663459632861003820),(810,1008886589873487968),(812,508946894631018513),(815,123708011421849),(819,900803498021822473),(824,8781690636507039613100),(828,68727060865092),(832,55528894308372),(840,684615317376630808),(843,15053020599040051159118),(855,55528894136325),(856,105562780344361),(857,139104597328050),(860,62129185595465),(862,137454457438383),(863,1044962119492403366),(865,109957673000977),(866,9445746396616225054880),(867,76473782561670216627486877),(881,8043721778971679006760),(891,508942496181723153),(899,3837359659931050475552),(903,15301681236),(904,15436906601),(918,15089914069593136472110),(925,436884902143983641),(930,119861130412236),(931,1008926177124515936),(934,1044962119156859049),(935,262470492037476336639267717129),(938,138003743482060),(944,14362869824),(945,8302025743848535761056),(946,118761685901510),(947,382835107532316694),(948,6936791011218812985484),(949,123709488226505),(951,972883634733392008),(952,3578997148809330630676),(953,113260906021007),(954,1139544861244620988),(955,139102986444981),(956,468430990457823264),(957,123709823844545),(958,508967237945262128),(959,977365238222078024),(960,101715093749800),(961,101709120864280),(962,1842001386330562566),(963,15101255878),(964,127008090284233),(965,15101264087),(966,9445872513900344877244),(967,999917878962102407),(968,123709488177287),(971,122056529289351),(972,9002857885867424587923),(973,968384434159108228),(974,508966136420106257),(976,1134999471584419880),(977,1769687),(979,101715093651496),(982,5940558740996196384832),(983,1153060607593250925),(984,123709555400902),(985,508942496047505425),(988,17181941982),(989,76171329691790631067287748),(990,13423149161),(991,139102919516317),(993,4169419059958408093734),(996,454910296507981865),(997,57181517045767),(998,508960090381426720),(999,16845750444),(1000,562985691106377760),(1001,68727060570157),(1002,508960090515251217),(1003,999894786331902109),(1007,4169432557562009690129),(1008,1098981675520925860),(1010,4169401049959085973529),(1012,7084360464604760604712),(1013,103915996954781),(1014,4169419070955336572998),(1015,968375086095581316),(1016,14765744285),(1017,73753035317191154129543332),(1018,46732801245209),(1019,810733705034899477),(1020,900799097895395409),(1021,756683907134595081),(1022,9445746381770670325917),(1023,864776896871931929),(1024,508963937866604583),(1025,16779165915),(1026,1949915),(1028,4949482415780776796520441406890021),(1029,3837251556495415623705),(1030,15436316777),(1031,140754468782254),(1032,126456722956352),(1033,3726571094801937383449),(1034,14497275999),(1035,7674750846158937096327),(1036,62870636653085369849487502),(1037,1040437078246555688),(1038,4543769842966944693432111093366920),(1039,88517196365904),(1040,68727060865116),(1041,68727060471853),(1042,436884902009708561),(1043,9445602261634590703761),(1044,15053052129185513554001),(1045,1044962122512515238),(1046,66497856833787026402869393),(1047,15033172055),(1049,15503630505),(1050,37480611392548597437677612),(1051,137454054727873),(1052,17181917409),(1053,55617266090229096470249509),(1054,127558852845743),(1055,68727060865084),(1056,1071983720074371111),(1058,4169432575156343152648),(1059,123709488111800),(1061,68010268698602296885616785),(1062,9335178527112722497693),(1064,1013416031648415904),(1065,126457259827241),(1067,73753035317191151377784965),(1068,1022420481855627428),(1070,4169401060404647960601),(1071,17181876462),(1072,1040432680938913924),(1074,131407076188334),(1075,131403989008559),(1076,16779034735),(1081,106115020243110),(1082,1040445326866563217),(1083,79170474745897),(1086,604184865318429917036764512392),(1087,60453375215082078380302374),(1088,9261364533069014925476),(1089,140752387948716),(1090,9298185943824139460677),(1091,8302034751047588880529),(1092,1482905),(1093,463926292795432998),(1094,4169432588350818648072),(1095,508960089911697440),(1096,468425493705203782),(1099,30225359338369546704797702),(1100,106115355779217),(1101,7674638256168252833801),(1102,1458215),(1103,6678428501746964791380),(1104,468430992605569056),(1105,16980304065),(1106,3837138962656239230993),(1107,9335083925129450070164),(1108,1098981675319459988),(1109,98531513050719485707272264),(1110,1139544861982597308),(1111,10805051408),(1112,122060488835229),(1113,118761685901513),(1114,34155991781788153232621605),(1115,32038674249289998237229062),(1116,62871559003799854209179781),(1117,14497275975),(1118,16980361409),(1120,1067415241476603984),(1122,563000535318634528),(1123,1139544859096875101),(1126,17181688023),(1127,139104194666711),(1128,3911137632875730026572),(1129,563003285440167968),(1130,4612194985665198825513),(1131,68726725288021),(1132,563012082607071317),(1133,563012082808430628),(1134,85770296369245),(1135,495453140528013359),(1138,68725651284027),(1140,120411020517574),(1141,382828510462550021),(1142,68726725025845),(1143,1482918),(1144,1076488417469587590),(1145,3837283095438514528281),(1147,9335047910074916995096),(1148,127005539582084),(1150,1135044560085041344),(1151,328785314934104084),(1153,15101255833),(1154,15302197353),(1156,16980492481),(1157,508960090515644448),(1158,4169450606599229276177),(1159,508960090381090833),(1160,62129319829577),(1161,1139516821281767464),(1162,68010268680581851062206621),(1163,6678478045741919027240),(1164,7121199905710507622416),(1165,1507367),(1166,1319612970976264268),(1167,869298094659272849),(1170,4169459613796873543697),(1171,454914145604149268),(1172,508966138433806372),(1173,4612194978516762697760),(1174,563012082606809141),(1175,140752387932320),(1176,1044962122311262409),(1177,140753462108367),(1179,17181819105),(1181,14497276111),(1182,436884902143926289),(1184,77379554490089514531528857),(1185,1153045214430691485),(1186,9999712309),(1187,12953469081),(1188,1035942826683719814),(1192,17181581519),(1193,1139544861982818492),(1194,8302034753247350751389),(1195,1787975784867209222),(1196,138554371571901),(1197,4169459613797343305769),(1198,68723839246372),(1199,1062977070777794597),(1200,14698610903),(1201,508960088569397265),(1204,16980361327),(1205,16980386014),(1206,16980386007),(1207,16779059393),(1209,1010193228048634083570570797104),(1210,4612122903329531928601),(1211,119860593524820),(1212,707149264137011284),(1213,14610298741271156154444),(1214,10847153946332009660422),(1216,34155954870293305093595161),(1217,68725986992188),(1218,1135030266232406171),(1219,12953370777),(1220,67707741933633084106899601),(1226,16040902799),(1228,468429892288585764),(1229,123709488177350),(1230,17181941871),(1231,1482921),(1232,382835107062530056),(1233,18777536203173855027162887571726794768),(1235,112163609419925),(1236,626473226744648405331644784657),(1238,436899746289295377),(1239,70126220951341722898841734),(1240,12550865062),(1241,584377824689863835931275337753),(1242,15906668685),(1243,702645111263600673),(1244,436884902009765913),(1245,6789122481387425824901),(1246,8191336255711597502599),(1251,1035941177416278183),(1252,864788446912544809),(1253,68723839246356),(1254,563003285440045109),(1255,34156250045217882449068076),(1256,2007224),(1257,34156176249234388490338350),(1260,68727060734029),(1262,1842020078028251140),(1263,68726724976693),(1264,563012082606973001),(1265,508942496182009901),(1266,11275001896),(1267,57181517373487),(1268,1135044560084984000),(1269,121502545084448),(1270,68726725288027),(1271,122105677222655503794348064),(1272,508963938873499696),(1273,15503605895),(1274,2072801),(1276,1035949972032651424),(1277,1035951621300093085),(1278,68725584339004),(1279,604186074244249551459161768068),(1280,123615801330886872341291014),(1281,1761478),(1282,123706333429800),(1284,4169450606598088564753),(1285,105561505751093),(1287,2056358),(1288,17181712550),(1289,1139544860908855453),(1290,137454390329504),(1291,5922721126019523290836145675747332),(1292,68726725025851),(1293,118207298977924),(1295,468400752277233669),(1297,7516618776),(1298,891803995416363143),(1299,68723436593188),(1300,1035923583082487951),(1301,122059683528849),(1302,140752589430937),(1303,76472860125378540301238336),(1305,4169450606598088564777),(1310,14832083004),(1311,141300197097568),(1312,810731503327289365),(1314,123708011520157),(1315,468426593351049284),(1316,12953329760),(1317,3136275284443231625238),(1319,17181687992),(1320,981897982156013608),(1321,10847153946332009660439),(1322,59243416400319521383055493),(1323,14905446628856040955950),(1324,8264952076524132671509),(1325,702640711069343769),(1326,9445746397716005126301),(1327,10805780576),(1328,10805780496),(1329,144128933447737351),(1330,8264848494286016135264),(1331,8191138089630942077070),(1332,563003286044188752),(1333,15100772476),(1334,34156139369260887908556841),(1336,123707944345664),(1338,815235105438089240),(1341,7674633752568625463432),(1343,8301940157860208124039),(1344,1842018978516606982),(1345,1859750),(1346,4612194960923569856553),(1347,623991905946860888497117528197),(1351,9445872502353861918877),(1352,7121289990348714778769),(1353,12483657775),(1354,1013431426018943123),(1355,12349456556),(1356,16778911919),(1357,122056328028307),(1359,309517049787042102961060036652),(1360,508960090381033489),(1362,1071983718196207782),(1363,4169459613798484017169),(1364,88255274473445787185610756),(1365,8560320698774204096645),(1366,4169450606599229415441),(1367,9445602263833949503633),(1368,436871705521192977),(1369,16040525999),(1370,9445872482560236560537),(1372,7416419867934143488133),(1373,9445872513899338244253),(1374,9445872500154771898528),(1377,279806488991811971548380274764),(1379,1787969185918369801),(1381,604186074354943536044875063464),(1382,7637857358011517993096),(1383,1153060608331456669),(1385,11544109209),(1386,391835709717291015),(1387,15503605935),(1388,9335083938325132976273),(1389,3837251556495415623687),(1393,1859768),(1395,122058743980186),(1396,122060220735641),(1398,127007083077767),(1400,917591),(1401,139103322218580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2060365,get4 s2060365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2060365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5e23b81eb1335 0x2bc439e8423052e 0x1a8a022c71f008a 0xc2c4af4297858a) (w 0xc5e2118316858b 0x108218dc82f0e65 0xac42d9438383d6 0x9ec06388968747)) (q (w 0x1d7c4e6872e8783 0xf5e24688b0878f 0x121fdc3b508e9 0xfdc25e4409864e) (w 0x38c06d8860883f 0xaec30540db84d2 0x10f60b980b681c7 0x1c0437d87c90df1))) (q (q (w 0x11062ec8470887f 0x32232c4f508e1 0x24b439f40218042 0x116400244698dfa) (w 0x118c4bb447b88be 0x12c38b448388b6 0x39444f44a98e42 0x261409844bd8d42)) (q (w 0x13762238498898f 0x18ca271c55f1265 0x1600280090016 0xd0443a400b88ba) (w 0x14e441d88da8683 0xc44368445d889a 0x2a5418444e58d9e 0x2417b450b88f6)))) (q (q (q (w 0x2622f8a9508b2 0x191217bc171083d 0x1b0c33943f787ee 0x10e621c8004883f) (w 0x143e22d84630009 0x1228dc8e90009 0x11e4002453387e6 0x11e617b84b70d8a)) (q (w 0x15c42bc838b139d 0xb3e167800c8717 0x12de22189130b5d 0xc0229ac8a309d1) (w 0x15bc11d83e51232 0x124c2e6453d8ae2 0x2a84330454182b2 0xb5c482853c8a87))) (q (q (w 0x12dc34c85370a96 0x1b742e2848914a2 0x22f4484855709d2 0x280a244c7a10792) (w 0x150431844b7868a 0x37c089453d896e 0x19ec3c1816b084e 0xfd42a1411385ce)) (q (w 0xc3c191809b0756 0x124c57384910dba 0x44c2ce853702b2 0x26e244853d0006) (w 0x2a84016807b0cc1 0x18c419187f50302 0x4b436e800d061e 0x6a433d84b70256))))) (q (q (q (q (w 0x2b9c2aa85410da2 0x166424b82e10926 0x106a016c4890136 0xb424982230862) (w 0x14d436f402d892e 0x123c528402d805a 0xb8c01686988137 0x44e24a83ca805b)) (q (w 0x1b42095c4951455 0xb4c1de402d805a 0x121c0b988990602 0x1b542e388390b2e) (w 0x1084369412d805a 0x1b4400483ff078a 0x108421741a98972 0x1ef43fd835d065a))) (q (q (w 0x29444a183f30d9e 0x6a41e789510012 0x197c24385bf025a 0xb9c3c185c7021a) (w 0xb436a8173016e 0x1dec4a88008805b 0x121c0b985c70976 0xb60168698816f)) (q (w 0xd1c4f981c31549 0x2c401f8948825b 0x6a610280951032 0x70e3df8ad914a1) (w 0x178a111c0d10631 0x1b2a169c82907ca 0x3840064323805a 0x51c091814481c3)))) (q (q (q (w 0x29440f587648247 0x111c24d434792c2 0x221c050830e8797 0xfce0858141028a) (w 0x48e05084870245 0x23b2223c57b1101 0x1ffc07d44898402 0xb6616c800c896f)) (q (w 0x320cfc19f0019 0xa2c0064195832a 0xa16142800c8517 0x32144c2890019) (w 0x39400645358ed2 0x14f62c5800c81cb 0x322a0c58d0019 0xa6400642a38546))) (q (q (w 0xa6e14d800c8533 0x32134c2690019 0x684006419b8336 0xa9e13a82a68343) (w 0x320d3c275034d 0xb6c00642dd85ba 0x150e3f0800c85b7 0x322aac2750fd1)) (q (w 0x2224006455d8fd6 0xb26164800c8ad7 0x322c3c8590019 0x184400640c38186) (w 0x1636454800c8b17 0x322c8c7770019 0x267c0064593922e 0x169e517800c8b4b)))))) (q (q (q (q (q (w 0x29622d5c8ef0019 0x9d43fb45af84ea 0x173653a800c8b6f 0x322e9c8330019) (w 0x9d45204027804e 0x7c60f8800c8bb7 0x322a9c5530019 0x9d456545e38f32)) (q (w 0x17c6555800c8bcf 0x12a0fac27503e9 0x9d417c404b84ea 0x180e453800c85f3) (w 0x3206ec0dd0019 0x9d409940298052 0x1816439800c8267 0x3206dc0db0019))) (q (q (w 0x9d425444bd897a 0xa06140800c84eb 0x32254c8270019 0x443fa400d88ba) (w 0x117621289608023 0x182628c824b03a9 0x29fc32680d90ae5 0x188208cc1790232)) (q (w 0xb3c14b405580aa 0x15ce069827a82f3 0x184614b865f0d0d 0x88c1f384490c69) (w 0x284207bc0f700c2 0x125c07b81d30356 0x110c1d440f78e72 0x136421780370ec6)))) (q (q (q (w 0x14fc1e780f706aa 0x24dc2ab85710aee 0x1c8c06880f30e72 0xc841d540f78b8e) (w 0xf4c3358717012e 0x15dc29b83cf07b2 0x147c2f343d98ae2 0x99c2c085370e2e)) (q (w 0x217c2dd85790e6e 0x155c1d98559076e 0xeb4136800907b2 0x4340b3823b01ee) (w 0x1a0439a85190b8e 0xa5c52286d301a2 0x3de4fa82ff0e46 0x59c07b834f0601))) (q (q (w 0x1cf439185c701a2 0x10bc05b829681ef 0x2de30880f306aa 0x15f40d5821309a5) (w 0x60429b857706ba 0xf8c17981d30616 0x19442286090f3a 0x71c28b83550496)) (q (w 0x74c420835c80cb 0x4663bf81188427 0x268a133c5b30e45 0x9b622484510b36) (w 0x103420182630639 0x9b40e687f4863b 0x16c0288061063a 0x1a0413380f71342))))) (q (q (q (q (w 0xbfc39c84970a32 0x1c8c06880b713ea 0x16c52286d280b7 0xa7c08c405b852e) (w 0x125c14b805b0d0e 0x214202dc0b70e2e 0x59c02d812102f2 0x2de399805b8e7a)) (q (w 0x3de2e0836d0b7d 0x123c1a4855f05c9 0x1a2c41f86928233 0x7361f6853282f3) (w 0x99e2ae882d004d 0x6b2136c8670ac9 0x38a0d6c9cf030e 0x11438440e38566))) (q (q (w 0xdb60148020863b 0x169a1d9c5150df1 0xca438542838506 0x10fc29581190506) (w 0x11fc37d84db0e02 0x1c241d9851706aa 0x17c4044283838e 0xecc147857f0fea)) (q (w 0x3cc01482a70df6 0x72c14184bf038e 0x1e1c275829280bf 0x3cc1418029054e) (w 0x21f202fc05f038e 0x1d34184819910ae 0x72e25f857f04e2 0xa52141c3d30e9d)))) (q (q (q (w 0x1ae414141cb8396 0x7fc0a184030802 0xcb41a581cb0e02 0x1bec23f87050842) (w 0x108427388ce8397 0x148438083290e16 0x17c365881b0396 0x11fc37d83b30a2e)) (q (w 0x1904239405f8e12 0x128c21041cb8c0e 0x3641bd41ff883a 0x1854325428381be) (w 0x1474179873c8653 0x23b41c9854486f7 0x2da1d9c2b90b42 0x25642c640b7889a))) (q (q (w 0x26540a343d3899a 0x13d456a878487b3 0x156419c84de87cf 0xfb627784408673) (w 0x157414481a1004d 0x11060d08288887f 0x26a0f6c3e103d9 0xec45b43e18916)) (q (w 0x1b7c2c78a148077 0x1b3c1ef8499089a 0x5443308493007a 0xb436586990292) (w 0x136c1ff86d30dba 0x109c1a344518da2 0xf44b0809a868f 0x1b7c3308ad9084e))))))) (q (q (q (q (q (q (w 0x1274367844d07ca 0x1a64228890b0936 0x1b441ff86d30dba 0xa9c2c9858c8137) (w 0x9c4359828f099a 0x982228c589005a 0x11ce048807b02ae 0xe0a228c4510c61)) (q (w 0xd1411b8a51091e 0x16cc16e43458d9e 0x15342394383855e 0xd141c1895308a2) (w 0xf3c36f858915b2 0x12740f786610d9e 0x19ec0a787d51216 0x1b741ff86d30136))) (q (q (w 0xb436586d10d32 0xd164b684e88137 0x19843fd83e306dd 0xe6c25c869902e2) (w 0x108c33d86cf0a52 0x16f42c0841b084a 0x136c23f86dd01d2 0x12bc046866086df)) (q (w 0x1b3c1e7839907e2 0x47623f8a5d023a 0x47433d84251281 0x23c528869908fe) (w 0x476365836f0dba 0x5dc4b0835b14a1 0x234367436f884a 0x198425a8915079e)))) (q (q (q (w 0x54057439987ee 0x9943fd83e30f3a 0xe6200ac6610d9e 0x2be33d86cb02b6) (w 0x18c2046c3e30119 0x30c1d583270f2e 0x1b442cf85b30a6e 0x48c06e4265812e)) (q (w 0x99415782b90272 0x234330809708fe 0x1b7436f86990d96 0xb404d86d5068a) (w 0x108c25884ad0d9e 0x11fc481867b015e 0x1b5408e86dd0d32 0x1342046c02d0136))) (q (q (w 0x2654105820f05ca 0x2be05980bb04c2 0x1354269813307a5 0x22c00e801f0036) (w 0x6c01f81fe8037 0x137c2ab84168037 0x1eec2c081ff065a 0x6c057801d804a)) (q (w 0x11fc25a84230a52 0x1ecc330817101e6 0x1b7407486990d96 0x7e26d8345023a) (w 0x12b41f8896114a1 0x1ecc330801f007f 0x7e08e86dd0d96 0x108c29480e90039))))) (q (q (q (q (w 0x269c269401d89b6 0x98409c820b041e 0x14a400d801d0176 0x5c401f84b50846) (w 0x136c08e869908fe 0xd1400f82af01e6 0x17942ad85d48037 0x1b6c3678015124a)) (q (w 0x56330814b01da 0x6c00a84230835 0x1b2c00f82bb0566 0x1b7407486df08fe) (w 0xff200ac4db068a 0x12d41a3845d0876 0x19ec212816d06de 0x136c34c808d002a))) (q (q (w 0x26c36a847f005a 0x6e212841a802b 0x1b4436783610cf6 0x108c3c5401d88fe) (w 0xdba00ec01d003f 0xc1c33d842507ee 0x150400e86610d32 0x1b2c368847f002a)) (q (w 0x1b541a286df005a 0x5636882e30136 0xa200ec5950581 0xb436f86cb060e) (w 0xfe368867b068a 0x4e2045c0150db2 0xc8a046c09101ca 0x22c36a890b029e)))) (q (q (q (w 0x22e33d86cf0dba 0x29a204dc1850da1 0x240c27440af87be 0x1b3c36e80af0daa) (w 0xfda045c08b0da2 0x11dc34c8a5108fe 0x4760bb842506b6 0xef2091c08b1409)) (q (w 0x4ce4a982df0926 0x15342a583e10779 0x7b433086990266 0x1b3c36581230daa) (w 0x13a404586df0b12 0xc8418b408b805a 0x2a421181cd06d2 0x2942091c3430a3e))) (q (q (w 0x26c36f81070692 0x12fc3c484270cf6 0x13a409186d50d96 0x1b64045851f005a) (w 0x13a41a18237002a 0x5600a86d90116 0x22e00a83430b51 0x1b4436f89cd0051)) (q (w 0xb2204dc02d0d96 0x15bc29b895303ea 0x1ee436e87bd07be 0x5423685570ac2) (w 0x162404586cf097e 0xb407b409b8136 0x125c04d801508da 0x11b400d803e8137)))))) (q (q (q (q (q (w 0x26c36a803f802a 0x48e24b80f68137 0x4ce2cc85c9149d 0x163c0bbc6bd1099) (w 0x11b409981858dbe 0xfe016803f002a 0x1a6401f811d054d 0x61201fc029005a)) (q (w 0x47634c801508da 0x1664099c5c91199 0x54236803f023a 0x6c36a403f805a) (w 0x249433d85570246 0xa401f866106c2 0x54236802d0d96 0x1b3c04d84f90dba))) (q (q (w 0xd6201fc6d10116 0x1a62045c30d07b6 0x54433d8661007a 0x205400a409b829e) (w 0x6161d681c2823b 0x70e36886db11a1 0xf7436e41f5881e 0x47421186d503ea)) (q (w 0x112c23a41f5802a 0x7d424f81ff888a 0x53c20780150db6 0xb436584230daa) (w 0x47436884270cf6 0x3a407689f083eb 0xdd436f81850dba 0xfc36886990762)))) (q (q (q (w 0x1b5433d802d0d96 0x5408e84270846 0x4764e686de81d3 0x1b42074c0e903e9) (w 0x3c06a411d823a 0x10342018375066e 0xc341ed808b06be 0x141c08e81c3089a)) (q (w 0x1b6420780150dbe 0x1b3c01686cb007e 0x2852007c6d101d2 0xf7c2c7849f0292) (w 0x3a400786cf0dba 0x7fc00a846d007e 0x1b4420780150db6 0x1b6448886dc801f))) (q (q (w 0x3a4367800f007e 0x1b6428384de801f 0xee407486cf007e 0x72a01fc015076a) (w 0xfc36e89d90802 0x3c36a83450dbe 0x5436886db081e 0xea2007c6d105c6)) (q (w 0x1b6c0628593005e 0x11f446640158da2 0x116452883ff0da6 0x3c25586d108be) (w 0x1b4c23e841b0d32 0x117c22c8a5107fe 0xbe368800f0d32 0x644200830d1239))))) (q (q (q (q (w 0x3443fa840d0032 0xb44e686ca807f 0x22e01786d50da2 0xbc36a89830da1) (w 0x135c0d0892e81d3 0x11b417485790a6e 0x17241ef80af093e 0xb9c2a086dd0f7a)) (q (w 0x1b3c4d6866102d2 0xdf436a84430da2 0x19ec017800f0b32 0x476074808b097e) (w 0xdf4012839f098d 0x38407482af023a 0x22c4d6866102d2 0xdf436a84430d9e))) (q (q (w 0x19ec017800f0b32 0x1b4405786dc804b 0xe941cf84ce81c3 0x14a42de85810eaa) (w 0x94070846d0b92 0x22c2a0800f05ce 0xbc36a85990d9e 0x9a421f40258646)) (q (w 0x23940e4860b043a 0xf441ed88c5002a 0x53c42e8541093e 0x9401686cb0aaa) (w 0x130436d859906fa 0xbc36a800f0886 0x28aa00ac6d10d9e 0x26b424f86610292)))) (q (q (q (w 0x123c01686cb0886 0x118c52886dd07be 0x1b54007869908b6 0x1b4c36f86cf005e) (w 0x56368801507fe 0x9620683890631 0x118c21381eb0831 0x5400784e908b6)) (q (w 0x198401e867a805f 0x1b7444783e50446 0x127c24d83b10db6 0x5404d800f0886) (w 0xf636886990926 0x198406286030779 0x1b7433d83e5004a 0x127c1d886db005e))) (q (q (w 0x1b4400784430936 0x26c01e813304d2 0xb9c24b80150926 0x9619184e90d32) (w 0x3c22f845914a1 0x1a643b580250daa 0x9436a89e50da6 0x149c195400f802a)) (q (w 0x117c22c81eb0c76 0x255423f8423001e 0x186200ac47f0846 0x3ac36c86df09f6) (w 0xfe40e680ed0152 0x1b5c2118015079e 0xb436586dd001e 0x8ac15489d2802b)))))))) (q (q (q (q (q (q (q (w 0xbc42bc857713e2 0x960a7849d0e76 0x9407687bf0dc5 0x127c22684450dbe) (w 0x1b7400786d7120a 0x1b5401686cb029e 0xb8433d86d1002a 0x159c494402f879e)) (q (w 0x163431381811156 0x88c0628a810a7a 0x223c36d849f0632 0x3c36b86d104f2) (w 0xf633d86cb029e 0x189407d833d14a5 0x1a5c30385ff1502 0x1b6c13c803d088a))) (q (q (w 0xd54207800f0dae 0x1b2c0a786d1111e 0x48a01ec3ad0cf6 0x241401e86d90abe) (w 0x5436a86dd001e 0x1b441c182e1005a 0x177201ec2e10cf6 0x3b41268501017a)) (q (w 0x111416980250476 0x63c08082cd0062 0x1b5c36d80d10ece 0x53c3688355001e) (w 0x15bc1dc8606804b 0x1ac16985df093a 0xb3401884cb088a 0x22e44780fb0202)))) (q (q (q (w 0x22c06281570aa5 0x26a42d886610a6e 0xf428783830a7a 0xd5436b86db0b1e) (w 0x241401286d1029e 0x5436a802f001e 0x19ec36e802d0d96 0x27b4561403d85c2)) (q (w 0x223c29c837503de 0x185c2c6409b829e 0x14dc04580c50816 0x26a424d850f0b62) (w 0xf429e846d091e 0x26c36f858f0706 0x53c0178905004a 0xb436580150daa))) (q (q (w 0x1b4400786d70db6 0xb8433d8355081e 0x100c06a40158dba 0x21741ac8035002e) (w 0xf7c44689271332 0x1b1c2d886d50886 0x139436882dd0a7a 0x3c36b86cf0a1a)) (q (w 0x291c0f68068804b 0x255c2e7862d0bbe 0xba42bb402f8196 0x121413d83b70e0e) (w 0xf628683df06b2 0x100401e80d1005d 0xd6401a853b0a1a 0x1aba017c50d07be))))) (q (q (q (q (w 0x2234017803d81a6 0x163c012896d0daa 0x1b6c29b85390dbe 0x1b3c28686d109ca) (w 0x1b2c00786d7002a 0x143427284c5005a 0x3c36b80150d9e 0xebc0a1400f8dba)) (q (w 0x166c206401586be 0x1a6400784e8804b 0x2e22b800a801f 0x3a016c51d15b5) (w 0x22d4393402f854a 0xbcc32c83e30fbe 0x22e397866910ee 0x4da04dc54b0009))) (q (q (w 0x7c400740a9936a 0x2394205827a817b 0x13fc30940d38566 0x3863e784fc81ab) (w 0x1c22074c8dd0d59 0xffc33540ed878e 0xbdc002411d8cd2 0x19ac14b86c5157a)) (q (w 0x53c0a5842f0636 0x11e2091c14901e6 0xc3c05441338292 0xb2c54780d70506) (w 0x2a640e80a30142 0x2a3c54d804706fd 0x2444da83bf0c36 0xde405280b10172)))) (q (q (q (w 0x3c11d80830152 0x1ccc1ef8a6d0af2 0x145c29b81490266 0x11e1aa8123058e) (w 0x15c2048c3e31411 0x2a629b8517133a 0x12e405d809704e5 0x16e2041c00f0106)) (q (w 0xf3c250856f0aae 0x9240a485370106 0x11c21580a90476 0x19ac1aa8123058e) (w 0x1a8c29b85170122 0x184c39a40478e7a 0xb1c569800e8107 0x170c399814f14da))) (q (q (w 0x1cf428b80830a9a 0xc52023c537008e 0x20e50986810b12 0x1a8c04183c90a1d) (w 0x1a8c0b582f48107 0x1c8c04180d1058e 0x200c1f485c08107 0x2a616886fc8123)) (q (w 0x3a058c53d0501 0xe94456412383ca 0x4ce29e82430b22 0x107a0c2c19b001d) (w 0x1cc007419b8ff2 0x6860f0800e80e7 0x7120e1c3ff0e2d 0xef40a281f30142)))))) (q (q (q (q (q (w 0xa5416381c98926 0x26dc145829904d2 0x5240a8856b0cb6 0x121c2d289f88397) (w 0x72c344814904d2 0x28c51441cb8ad6 0xa5424381450b4a 0x72c0a4826914b6)) (q (w 0x78413489fa83c3 0x78414c828e83c3 0x72418d41e184d2 0x1a9433682950b4a) (w 0x52c0a4826903c2 0x1c5a0e4c1cb029e 0x26dc35241cb8482 0x1454405869e83c3))) (q (q (w 0x1aac2898249052e 0xa540d581e10cee 0x174c007802904d2 0x15ec08941e58392) (w 0x67c09c828908f6 0x37408d837f0132 0x121c0a087d70aba 0x26613489f315ae)) (q (w 0x7be0f281c90292 0xa24343857b13d1 0x1944342819f07fe 0x254133853511ee) (w 0x17340a8865b0256 0x9c0a482e70d12 0x124c0e541f18aba 0x15ec03d83ff11fa)))) (q (q (q (w 0xe7c1448a550e4a 0x394046819f08c6 0x2543a385350caa 0x53c33687410256) (w 0x9c2ae81f10296 0x7bc4f98ad707ae 0x524173826903ca 0x7242e9800f0052)) (q (w 0x2214398408d8ad6 0xb7429e864281cb 0x67e2c7878c8297 0xea456387cb01f9) (w 0x2444201830d0c5a 0x3f628b840d086e 0xee411f83110349 0x11d415889f10e0e))) (q (q (w 0x53c24e85ad04f6 0x145c06883ff07be 0x129c5008376834b 0xf2a021c0430802) (w 0x121406a41c98626 0x79623f82728397 0xd420c5c1690315 0x9a430241ef82ae)) (q (w 0x36e14d80da83e3 0x11e20fac52f0ca5 0x123408f41ff82e2 0x562888014823f) (w 0x3a111c52d0909 0x96c007423784b2 0x65e0cb800e8483 0x3a0cac195001d))))) (q (q (q (q (w 0x97c007425384a6 0x96e290800e84b3 0x3a12fc525001d 0xa7400742618a46) (w 0x99e151800e84cb 0x3a12ac255001d 0x2240074087810e 0x1f603e800e8113)) (q (w 0x3a03cc079001d 0xa84007406f80de 0xa0614c800e84e7 0x3a0dac1b5001d) (w 0x6f400741bf837e 0x6660cc800e837b 0x3a0cec19d001d 0x78c00741bb8376))) (q (q (w 0x3e0ef800e83c7 0x69a0e2c1c70389 0x71c29541a7838e 0x71e0e382a683bf) (w 0xa262a0818509a9 0x48a14cc1bd09e5 0x16ca081c103020a 0x34418880d5004a)) (q (w 0x4160da82c2804b 0xa76132829305f6 0x95c128844f00e1 0x1dc2e885d90c1a) (w 0x72413d80cd018e 0x25d4110814f0572 0x9a4140828e80e3 0xec4189802a8393)))) (q (q (q (w 0x1fba015c49b093e 0x682128c27300fa 0xa320d0c2730112 0xcc4d0425784ca) (w 0xac413d4033848e 0x137c1138033116e 0x1ab2019c18d03b2 0x6361b0867502e2)) (q (w 0xea41c3840108a5 0x1d7407982f9066e 0x96414e41d98662 0x17cc554416f82de) (w 0x89c2fd897c844f 0x19d40b7870b0066 0x40402e806300a6 0xce07982f90eba))) (q (q (w 0xef412081a90f0d 0x5240a7874b0902 0x136c17f86ad0066 0xce1b0867506aa) (w 0x17611b8253152d 0xabc385826505f6 0x1e405d416f8292 0xdfa03cc0930482)) (q (w 0x160c19740938376 0x2aa0d4c987128e 0xd2c184814500f2 0x12c41e281c7095a) (w 0x20400d841b0842 0x1af447e88390b82 0x283c2bf858504e2 0x2ae14982950b56))))))) (q (q (q (q (q (q (w 0x7040e3802901c9 0xd0c2c18721051e 0x6f4210832f065a 0x3da072c6950156) (w 0x39400d842109da 0x158407b40ab8156 0x70620185d681cb 0x89e0a282050841)) (q (w 0x2a1a123c1550926 0x95a0cec19d064a 0x2840e24257837a 0x103c02580ce853b) (w 0x5e00b81908543 0x180415a8a2704f6 0x6ec14942a38be6 0xa9e15b89e2854b))) (q (q (w 0xdc2164c0c704f9 0x1d608a807f00ea 0x107203fc1bb130d 0xf0c4e341158f36) (w 0xa4c0da81f8859b 0x251a169c28f04de 0xad413d42dd84e2 0x4f40fa856e85c7)) (q (w 0x1d0c2818748827b 0xb962038ac683eb 0x7c2174c8a30635 0xa920f8c219036a) (w 0xb3420d421984ca 0x1cc0848251083a 0x9460bd84a88213 0x15840fc81990fe5)))) (q (q (q (w 0x16fc2bd8597000a 0xb3625f85bd070a 0x111a086c10d0009 0x68e2a781a3064e) (w 0xa72086c4e30219 0x160c136429d8146 0x99441b85bf0686 0x2852136c47f1336)) (q (w 0x90410d42f38926 0x2b8a10dc199012a 0x66426842f784e6 0x1aca184c5890a9a) (w 0x1f41bf430d84e2 0x854091407380e6 0x163c179407d841e 0x108210ac5c9041f))) (q (q (w 0x124c2e082a511e2 0xa9613985c90b1e 0x65e14981970125 0x9042d8819b13d5) (w 0xc340cb8123041a 0x2744169807d0b1e 0x66e13985c905ee 0xbc402782770445)) (q (w 0x48c336823b108a 0x2444352818102d2 0xc4406a803d0992 0x1c6437f87490e82) (w 0xa94184819b0e4a 0xb4c2e481b705ee 0x13e084814904e6 0x85402781550d51))))) (q (q (q (q (w 0x45c1388072809f 0xa5a06ac273051e 0x13c21580d502aa 0x3560ca8542809f) (w 0x13e02787a70515 0x1e8a084c4370349 0x65602781698862 0x1c8c485888f0211)) (q (w 0x4260a7873d0e2e 0xccc23788910ae9 0xce438a890b10ba 0x166408483ff15e2) (w 0x193c38e4109829e 0xb1c06781090337 0x65418d87610213 0x13e02785c9036e))) (q (q (w 0x14f414082db01a9 0x1724027828105a6 0xb4c0f9880e809f 0x293a06ac04f04e6) (w 0x65602782730926 0x207a0d2c9110775 0x124527811708da 0x1c8c19983df06ba)) (q (w 0x273438a87290e5e 0x1d8417f8273036e 0x3540ca842b0636 0x233206ac56b009e) (w 0x13e02781958926 0x1c8a084c1b70211 0x24ac0eb4215939a 0x260420383df029e)))) (q (q (q (w 0x1c5434287290666 0x3b417f821507fe 0x6dc3b0819b0212 0x72406a804f0636) (w 0x356123869c809f 0x5742ab89250cd9 0x124c3a48a150b82 0xaa076c82f0e66)) (q (w 0x191a015c2b9089a 0x12084c1910bea 0x7920c8c49107ae 0x163c2e1896b1576) (w 0x75e4fa82fe8337 0x45a0f2c3570eb1 0xd4034411784e6 0x34c2b6835f06b2))) (q (q (w 0xa8c0d285df1432 0x1f44244823f049a 0xae441f89fd0ae6 0xe8450a403593b2) (w 0x5b4139848700d3 0x13c069c903052e 0x6340ec8190842b 0x125c0cd86950066)) (q (w 0xf40e5418d87fe 0xbe43a983370662 0x6344b686950066 0xffc0d881b7042a) (w 0x7940278a6b009e 0x11840ff4033809e 0xd8408e82970b86 0xcc217868705fe)))))) (q (q (q (q (q (w 0xce10a804f07fe 0x7a42f78337013d 0x208c4f381a50546 0xae44fe89cb0196) (w 0x17bc0a9403d93b2 0xa9c126823f0546 0x1a4c01a803d05d6 0x940bc4035860e)) (q (w 0x9615c80350982 0x9201ac3070d19 0xcc5058035092e 0x960db8215009e) (w 0x2a7c4e788df0715 0x244401f84490b36 0x2764171827b057a 0x3444b6870b13c2))) (q (q (w 0x1d8438187090cfe 0x13c10a80250e0a 0x25b43904025836e 0x1c5a019c3ff0e2e) (w 0x1a0a01ac3ff1206 0xcc15c80350b66 0x9602780250df2 0x722019c96d0ebd)) (q (w 0x8143c34025804a 0x1a840ad847f028a 0x1a1201ac025009e 0x47c0bf403d81a6) (w 0x168422186a1096a 0x27d4398848702ca 0x3cc3d9842f0cd2 0x1cc201ec72f007a)))) (q (q (q (w 0x72401e82b913ea 0x9401a804f0df6 0xd608483b2804b 0xf62e2802f1569) (w 0x94249815f044d 0x286c03989ba807f 0x5ac017821905ba 0x8dc12980e0809f)) (q (w 0xbf204fc2fb0476 0x17142c783c905ae 0x124c0ac80688197 0xfe01f816880d3) (w 0xbec11b8253004d 0x2ba084c15901c3 0xb3c07040fd81fa 0x3861338a490d4a))) (q (q (w 0xfe0128207007d 0x1ce16e807301dd 0x3be39c80b701f9 0x3bc17f80cb052d) (w 0x994039868701a2 0x1c5c39e8737004a 0xffc399803f07fe 0x1dba039c03f0856)) (q (w 0xf7c1ae8049005e 0xbe28383330e4a 0x1f3412780f903f9 0x25ec4b9838f043e) (w 0x14c23785d90c1e 0x2604203806305ca 0xd74009802f0d0a 0xb9c1ef83390a0a))))) (q (q (q (q (w 0x141c19987250e56 0x1c5439487230e5e 0xfc012842b00e6 0xbe02e83028027) (w 0xba029c2530ff9 0x4c2e3826502ce 0xb3c0844013804a 0x99c01f83ff0d46)) (q (w 0x1c9a017c0250026 0xa3405e81ab1116 0x1c8c133826903e2 0xfc01787150e52) (w 0x1e3a009c0250026 0x37c3d6837f08da 0x1c2434e842701b2 0x36406f8114804b))) (q (q (w 0xbe213827300ea 0x9cc4e889a914c1 0xac01786ad0b1e 0x109c04481170292) (w 0xae009802f0d56 0x9401581550d49 0x22408b827300ea 0x1072012c013084e)) (q (w 0x664269832103d6 0x258403e8711084e 0x9427c827305a6 0x9600984270112) (w 0x79a015c24d154d 0xe8c2d6802f8ef2 0x55c015865b01a2 0x17042ab82f30292)))) (q (q (q (w 0xfe249840f0362 0x17632d815705e5 0x1784008803100d5 0x3443b389ef0202) (w 0x6c44b1805d029e 0x55c3374063881e 0x17042ab802b05e6 0xfe2498063007e)) (q (w 0x4401884030001 0x18e3b380118202 0xfc34985db029e 0xfe20783550b1e) (w 0x42039c5c90329 0x16dc33b84b703c2 0x462078073007e 0x163c179814900c5))) (q (q (w 0x19fc06881950b92 0x9420780130022 0x19b401786f68023 0x5242d686a502ae) (w 0x6542e4858f05e6 0x1a242d787490746 0x6c400887430dfe 0x26a008c025081e)) (q (w 0x49442689530ac6 0x17042c487bf024e 0x2034012c58f0926 0xbcc2e08995028e) (w 0x27340be858f0926 0x440fa88110e22 0xaa008c013003e 0x55c2e086690aae))))))))) (q (q (q (q (q (q (q (q (w 0xfe2c7820f0926 0x1ca4350872f0a06 0x4437d872500e6 0x79c01a8a268023) (w 0xbb411089cb019a 0xae40a784891372 0x4c00f8010806b 0x2ae406c80928023)) (q (w 0x224139810f0526 0x24e1ff86a302aa 0x1a1c0a780d100c5 0x4c1ff87330126) (w 0x24e1ff873c80c7 0x26e0498503019d 0x45a031c01100c5 0x10a414b816d0112))) (q (q (w 0x1a1c18381d6817b 0x4c1ff80bd019f 0x443b0801100c6 0xe5c095800480c7) (w 0x153410d40bd82ba 0xa4c0dd897881b3 0x2241398155021e 0x127a077c6a101bf)) (q (w 0xf94556849d05aa 0x3bc00940fd82a2 0x125443440ef80c6 0x47c1e080050676) (w 0x1ca44dc824502ae 0x299a087c6690e5e 0x36424a80a51532 0x43c08f82af000a)))) (q (q (q (w 0x26a43348ad902ae 0x4c39385890e5e 0x10444be40d98b1e 0x1dc2ee85fb01fe) (w 0x9e43d9827b018e 0x40203bc14f031e 0x175c07e806b018e 0x1dc52b872d0bc2)) (q (w 0x22840c782790ef2 0xd5406c872f029e 0x1cac39486a10026 0x15a419d406b8e46) (w 0x286415c80350782 0x1f44110848903ce 0x1c201ac975029e 0x286401a853904f2))) (q (q (w 0x1f44110848903ce 0x1ac3988975029e 0x1cac39280ef0d0a 0x18c37d87230e52) (w 0x1ae06980358022 0x56c038c1cd0971 0x1a84579848706e6 0x2943a240778b86)) (q (w 0x59405d80b9012e 0x17044ca80b4814b 0x90412a87cf03f2 0x594350811f014a) (w 0x1ecc33483f9010e 0x1dc39884870572 0x1ac342872f0026 0xd400880630df6))))) (q (q (q (q (w 0x44281872e8023 0x460e480630e52 0x156410484450c55 0xac5568aa10f66) (w 0xee44608952806b 0x18e221844508ea 0xc841b3807d0a61 0x61412f828909a2)) (q (w 0x3a424d406b8a82 0x94c11a81e280ef 0x17142c7880f0b76 0x23c0cf8004816b) (w 0x2e62e283c90b12 0x1a9c07488210d59 0x3661ff873281a7 0xb4c0cb82370205))) (q (q (w 0xb74213838100ea 0x26c4549407584ca 0x134c0d5803b0332 0x273c29b84e109be) (w 0xc2c20082630b3a 0x260c20682b5057a 0x964548403b889a 0x3f6132806881df)) (q (w 0xa3c571807d1365 0x1f6080804905a6 0x21c077810503c5 0x5ba077c26504b2) (w 0x134c03e853711ae 0x60413d840d0616 0x19dc35280e904fa 0xb9c07e85b71146)))) (q (q (q (w 0x4412f807504ca 0x1dc35240758026 0x52423685651212 0xe04574893b036a) (w 0x4c0278427130e 0xbf2027c01104ca 0x17142c783c9069e 0x1f62db80d300ef)) (q (w 0x1d402780fd0d4a 0x9940098355008a 0xcfc136404f8022 0x4c02785c71336) (w 0x31401d404f8022 0x2d41bf82ff033a 0x99404482dd00fe 0xd54008804501b2))) (q (q (w 0x13c1ff87370e72 0xbfa03ac01304be 0x1a1c068803b00ee 0x364132825f00ea) (w 0x4c1aa8011008a 0x13c1ff87370e72 0xf601e82968077 0x1d61ff80b71041)) (q (w 0xbfc065803d00f9 0xffc01d873500ea 0x11402780d904ca 0xee00983550022) (w 0xec28183ff0e6d 0x4c1aa8011008a 0xffc02d403b809e 0x44027803b007b)))))) (q (q (q (q (q (w 0x13e12180b88077 0xc843cd88b30a35 0x178c14485f100d6 0x97c13382cf0b0e) (w 0x48a02dc541030a 0x1972035c259010e 0x1a9407486771542 0x614027805b00d6)) (q (w 0x4c1aa804504be 0x4401d82670ad6 0xc14097846680b7 0x90c29e80b1011e) (w 0x17142c781330b22 0xb3c133810880eb 0x1ab446c86a680ef 0x4c1aa804500ee))) (q (q (w 0x38403ec0110076 0xec133805b00ea 0xec13388470022 0x231c17f405b8022) (w 0x1a8c469849f059e 0x1a1c335814d07ca 0x1ac2a0856b07fe 0xec133818504be)) (q (w 0x44022805b01b2 0x16c01e801306aa 0x39c06e406b8022 0x14f405886a3060a) (w 0x163c09985910486 0x364133807d0b8a 0x16c03583ff007a 0xee008803b0ad6)))) (q (q (q (w 0x40202dc0fd0021 0xfb202bc0fb00ae 0x33406389dd14c6 0x1a140a6847100ae) (w 0x19a402d872301be 0x1cac06580ef0e62 0x1c940098355008a 0x1a8400882650076)) (q (w 0x15e009825f0076 0x14e0b980530605 0x16e132843d0d41 0x15e008803b00ae) (w 0xf742d182af013d 0x640dc8159089e 0x19e419c892913da 0x1a439887230a72))) (q (q (w 0x1c9413286a10196 0x4402285030e56 0x15c393801306aa 0xec02d803b0e52) (w 0x1dc35040138022 0x46008803b0026 0x223c24e8063093d 0x6613982928027)) (q (w 0x143c426403b837a 0x273433b86950b1e 0x96c41e83490076 0x22ec3f64045897e) (w 0x10c4349868b07be 0x6f402280190d06 0x6434440458022 0x11600881bd008a))))) (q (q (q (q (w 0x11433f87810525 0x202022c011037a 0x20f425f85890612 0x3cc0b4405784b6) (w 0x643434045808a 0x1cd200cc1bd07fe 0x1a8c0bb8a470622 0x1114225846d08ea)) (q (w 0x217448585170886 0x9d439c873d0b1e 0x53c4e683ff05fe 0x6406c805b81e6) (w 0x6600880450ec2 0x106c1bf84ad00f1 0xa542bf82710102 0x85c41e847f037a))) (q (q (w 0x196c0b884bf04b6 0x145c33b82cd124a 0xec23f86830d26 0x96c27885570232) (w 0x2aa022c4bf037a 0x4402b8045060e 0x1a52022c01908fe 0x1a2a031c90312da)) (q (w 0x18c15c883f1206 0x18e23f801b0d26 0x3444fa89cb0155 0x4423f804500c6) (w 0x17c33f40458032 0x11fc00d804500c7 0xbfa00dc0110032 0x10bc34380eb060e)))) (q (q (q (w 0xc011829304e6 0x13c44d7855f000e 0x6f425f825b1056 0xa42001c3ff0022) (w 0x1dd4343857f04e6 0xf3400582ab159e 0xc4417f85c3052e 0x145c0018735125a)) (q (w 0x6c3b087170e7a 0x4400c83ff037a 0x6f454182988007 0xc003c34304c2) (w 0x1fc400240198022 0xbfc35181070a1e 0x12fc4e6893107fe 0xc18d801104c2))) (q (q (w 0x82c35f401b8032 0x22413981a103c6 0xa1a011c1bd04c2 0x4400180230032) (w 0x19ac1208080808b 0x6044d48561001e 0xb242bf858503b6 0x1240188001052a)) (q (w 0x63c08080fb0b1e 0x1cd4183814f05fe 0x6f41ff87330e7a 0x1cf2007c0d10022) (w 0x6c00783ff0472 0x440018261008a 0x3e00c87610032 0x6600880230005))))))) (q (q (q (q (q (q (w 0x121c0ad82c100e1 0x163c1e6800b052e 0x1a1c18382ff0b86 0x4400185150032) (w 0x14543b0800f07fe 0xe0088003001e 0x4413281bd0525 0x20da001c0030017)) (q (w 0x722007c2570b06 0x90405d40038006 0x289200cc157012a 0x6e1a581bf00de) (w 0xc39880570021 0xc601d80108047 0x15bc56384c30591 0xed41dc863d06ba))) (q (q (w 0xfac2ba8455148e 0x53c42e890b086a 0x1c9c39580310d0a 0x1cbc38a83df0e1e) (w 0x1bec01180030e4a 0x1e00880070006 0x1c011c59900e5 0x136c01882a0800f)) (q (w 0xc00387230022 0xb8c29c80168077 0x17e43058a19144e 0x26e42388489047e) (w 0x1a1200bc2b9029e 0xec17f80170062 0x1cac37d80070e46 0x2c001872f0e4a)))) (q (q (q (w 0x1e2005c9f5000f 0x74138837f02fe 0x5c414a801b077a 0xae43d986690d42) (w 0x1c23f800f00be 0x1a1400881bd0e5e 0xc00587310062 0x5c421783f2801f)) (q (w 0x1a8415c87b30cd2 0x1cc40078007090e 0x1cbc01886850016 0x641de40118006) (w 0x121c00883f9010e 0xae43d986a10cd2 0x2c398872f000e 0x2e00180310d0a))) (q (q (w 0x171c1328053052d 0xc007800b0df6 0x1702001c1c9000e 0x219421040079566) (w 0x6bc016400b8b82 0x9244b481dc801f 0x18b44ab81828023 0x124c00840178c56)) (q (w 0x6e0aa82f28033 0x6c34f401d8d56 0x662c7801d0032 0x163c00c80ed0e31) (w 0x660b4800310a6 0xbbc15b82b1005d 0x9241ff81b104d6 0xb8400c401b8a32))))) (q (q (q (q (w 0x1e003800a8033 0xc00c81c70926 0x1a005c58f05ce 0x112c00b4019838e) (w 0x15e427e8559088a 0xf7c3e481dd001e 0x8bc06b40178492 0x25c141813b0166)) (q (w 0x19ac04281ef07ea 0x14287801b02a2 0x5541cb8a150226 0x26c00b81c30d46) (w 0x16642c781b10e6e 0x5e1ff873d0006 0x5c163814f0035 0x2c39b87330e7a))) (q (q (w 0x1ca005c00307fe 0x273417f401785ce 0x36200bc00b002e 0x2c2e48017032a) (w 0xb14206400b85ce 0x354218401784fa 0x6c21380188037 0x2c45184930836)) (q (w 0x1bf200cc0030b1e 0xffc00c801b8106 0x1bf200cc0030016 0xffc00c800b00e6) (w 0x251c2c18006803b 0x742498169053e 0x14fc20081ac805f 0xee05181c48063)))) (q (q (q (w 0x6440a281ef141e 0x22bc33a86ad05e6 0x11634a82f91562 0x514507829d0ee5) (w 0x22ba029c2f30922 0x11340298149121e 0x124c00182e1008a 0xbe00c800b005e)) (q (w 0x251444c82af0421 0xa7c4a3898904de 0xf9427e404582d6 0x1142c1866b0496) (w 0x1160018519128e 0xb8c20182bd0061 0x3442d988d70fea 0x113435180450d0e))) (q (q (w 0x146400c802f05fe 0x7400183ff0362 0x1c23680ae805f 0x251c1c085830e36) (w 0x14a018c29f02d6 0x2a8445780578926 0x113435480310d1a 0x7401787370eb2)) (q (w 0xc1ff80190016 0x61c3e580008033 0x91c34987f51496 0xffc39e86ab06aa) (w 0xc3ab85090806 0x6600c800b063a 0x15a00ec2e90dfd 0x2c37f86a502b2)))))) (q (q (q (q (q (w 0x2e00c80d90006 0x1ab400cc15b00a5 0x2c001847f12da 0x9ac0a48052805f) (w 0x14a018c47f0572 0x11fc017803114e2 0x2a017c00b0006 0xca017c02f040e)) (q (w 0x2332018c5db1396 0x125c0188709147e 0x2c017890308fe 0xc611981c4805f) (w 0x165c5078145137a 0x9ac0a48a1507ae 0xf437e873d0006 0xae414b848707fe))) (q (q (w 0xf437e89f505fe 0x33c017800b07fe 0x2c1ff803d0dfa 0xcbc14a400b805e) (w 0x15c429b89530afe 0x22f42c780f70aae 0x143c53280d6805f 0x19b40a280a10d4a)) (q (w 0x157c2b081dd124a 0x9ac0a480f70aae 0x4400140338492 0x15e287802e8023) (w 0x4452f86a50922 0x14640058033055e 0x460018249117a 0x39424882cb00ad)))) (q (q (q (w 0x924008869f02aa 0x22f400185190016 0x2f414180d68023 0x28434e80338a1e) (w 0x15dc358815d028a 0x170407285570abe 0x4437f86f907be 0x163c00185190016)) (q (w 0x157c2874011917a 0xbe45e80f7005e 0x4600583a70021 0x16d42b882cb0f5d) (w 0x4202bc5570ac2 0xb9c05540118926 0x17c0d4870a80bf 0x4600580110926))) (q (q (w 0x166402fc1a900e5 0x4600580110926 0x71c034c32f0525 0x1ae249858f1146) (w 0x2c24980c102d1 0x2b6400240118022 0x5dc3e4875080df 0x157c38f86ab0a1e)) (q (w 0xc24985c1074e 0x443af858f0016 0x2c001875f00d6 0x124c02f406b8022) (w 0x17e03585990016 0xf1c18e835502d1 0x1d24035859900be 0x17e48180118022))))) (q (q (q (q (w 0x1a6147858300d1 0xc23f82e7038e 0x1ac103806280d7 0x4602f80110016) (w 0x16c43e1857f1139 0x1f5c16587350aa2 0x44c28780e502ee 0x4a4088405f8b1e)) (q (w 0x16c40518049027e 0x12fc2c4884d0426 0x11c08e87c90e6a 0x10ac1ef890b03da) (w 0xa5c0aa82490e2e 0x11e1ff87330a32 0x1ae25f851f020d 0x13c427b83630221))) (q (q (w 0x7540d580491506 0x1ac39a81890f86 0x15c023812d0506 0x143c002805f08da) (w 0x163c00583970226 0xa5c0aa82490106 0xc1ff85190036 0x113402240478022)) (q (w 0x1ccc4e686fd0d46 0x4402382ff07fe 0x143c4268734808b 0x87411283410f86) (w 0x1cec14b81e700b6 0x6c12483a30306 0x19ac39c800b0b1e 0x1a1c06887331562)))) (q (q (q (w 0xc1ff8011008a 0x2bc1fd87e48037 0x100400b851f0e2e 0x1a0429b853f0e6a) (w 0x6c17f844d11ae 0x1ccc022868701a2 0xc1ff87390016 0x1b405240178022)) (q (w 0x256c49283cf023a 0x68c47c401b8a32 0x6c2ab85c10b06 0x272c0628139041a) (w 0x1bf40048745013a 0x1c5c0a0811b071a 0x1cd425f80a70fae 0xa5c0a2803d08d2))) (q (q (w 0x58400589f505fe 0xc1ff8017090e 0x15ec1bd40098022 0x240858113023a) (w 0x27d423487350e2e 0xffc00b8161007a 0x1d12004c0030022 0x10a428f89151262)) (q (w 0x12fc14b838d0012 0xf44fa84690e6a 0x5c0b084870016 0x1bf4067801107fe) (w 0x441ff8017007a 0x15ac004c0110126 0x152419482be8017 0x17042ab85710412)))))))) (q (q (q (q (q (q (w 0x9ac44782ef0552 0x17433b40118492 0x23400884c10042 0x14644d4800b081e) (w 0x163c004853d0006 0x5e3bc88348023 0x17042ab85710412 0x146413582ef0552)) (q (w 0xc2f4808d0492 0x443a180090b1e 0x100431540118926 0x1df42b883d50412) (w 0x155c24985be8037 0x26e4260888f0036 0x1d642e48021029e 0x924008874b0d2a))) (q (q (w 0x1464207800905ce 0xdfa008c00b0006 0x254566881700f6 0x1454c8045804e) (w 0x1be433288af15b2 0x1efc1e783df07ca 0x163c28c80130186 0xc20780210a7a)) (q (w 0x1a74004822d0e0a 0x11e00581688027 0x1454c83ef0089 0x1efc023858f15b2) (w 0x5240a686650186 0x84027869d0026 0xc0058691081e 0x4400e80110012)))) (q (q (q (w 0x4c168870a8027 0x19da008c0090022 0x1434f806b0042 0x143c24d84750866) (w 0x15c429b85b10886 0xf7c1ea85570abe 0x223c15785ed01ee 0x44005840f04d6)) (q (w 0x14642f4824905ce 0x163c004853d0006 0x1a42009c009011a 0x24001801306da) (w 0x124c008800b081e 0x16c428786a48027 0x155c2af85710a6e 0xabc173858f01ee))) (q (q (w 0x23428c824904d6 0x14f400880030926 0x4c00e80130012 0x1d2c1b686948027) (w 0x2400580110026 0x8a008c003081e 0x46004801105a2 0x235c206856d00a9)) (q (w 0x100428c83df089a 0xb64220401387aa 0x11fc029401d8a82 0xa022c0030022) (w 0x264022404780a6 0x202a027c0090022 0x9a4124869f113a 0x154168806280ab))))) (q (q (q (q (w 0x2c00185190cee 0x13c0048011008a 0x11600880450a2a 0x3c2027c15b0ced) (w 0xdc2e785eb081e 0x199c07f8101017e 0x13c475817110fe 0x3a01bc5190292)) (q (w 0x324000869d0492 0x19c47f80ff0d52 0x103c01b869f11d6 0x2c022804f0292) (w 0x18a000c0030022 0x40ad851900aa 0x2c0228009009e 0x440b380030022))) (q (q (w 0x6008801f008a 0x163c2e0802507b1 0x1a4c0108493008e 0x40048749081e) (w 0x2c03986ab0006 0xdb4511400b8002 0x1d2420780090016 0x2416880030002)) (q (w 0x3e23f80188017 0xe402140118d56 0x187407f8143002a 0x1c7a00ac0670622) (w 0x1d442358015094a 0x444b680290ebe 0xc24b875b011a 0x2c2b5869308fe)))) (q (q (q (w 0x1c22005c0010012 0x4004800b05a2 0x1dc420588f28003 0x242005c3df10ba) (w 0x163c335855715b2 0x92417f80350036 0x1cdc00581c30982 0xc28c83ff0e66)) (q (w 0x87400e80268017 0xaec00981e7018a 0x223c134800b06ea 0x1a1c010826b0552) (w 0x1ccc12482ef0ad6 0xc1ff8739011a 0x2a2005c3ff0d46 0x14f417f401187fe))) (q (q (w 0xa6c06d800d050a 0xa415786870e6a 0x23400582f106da 0x2413480110492) (w 0xffc00087330a32 0x7042fb400b8006 0x74c0e780510326 0x79c115822511aa)) (q (w 0x3615482490576 0x3417f814b0d45 0xbbc2b5868711d6 0x92439c851904d6) (w 0xffc01e86fd011a 0x400580090006 0xba000c0010126 0x124c1de8a1505be)))))) (q (q (q (w 0x9ac33481490d42 0x163c1248725104a 0xc000872f0a32 0x146401f87308013) (w 0x435080030e5e 0x2c249802e8017 0x1c9400482af0d42 0x1cbc28c87310492)) (q (w 0xb9c01180030002 0xa7c0d480068013 0x1e24989470b06 0x1c5421885470fc9) (w 0x14a005c6850e4a 0x124c0ac800b0182 0x400386a10e5e 0x400486fb0006))) (q (q (w 0x71c034800e800f 0x240c35082e708fe 0x260008003000e 0x19a43d8850b1095) (w 0x18421187910ed6 0x6ac40581d30e2a 0x24134847f052a 0x240c34282490d42)) (w 0xc39780070a32 0x81c37d40098002 0x1e00380010012 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,85),(1,40),(2,14631420108),(3,215),(11,20605184127606843516639602772086718496),(14,8449410521610939695156),(19,95669055627316),(21,4169459613798484156433),(22,328789163828887559),(24,1035919733113798697),(25,76472158932896320729522310),(29,8486254454768355295273),(37,1139537709519003701),(50,1031386441974095889),(55,76473007681309036229402769),(69,73749788127206153642123289),(70,4362502177),(83,8523413693230765957263),(86,3210111784389709971460),(94,112160723378321),(113,15089999660526313381934),(122,7674566190327542120583),(133,15101190289),(134,140752992346316),(143,126458535346333),(144,12953526324),(149,13892845713),(153,139101979811892),(154,66497856761722834489753684),(158,170159960996667453221504065419837207593001),(186,3837359664329499680776),(191,1013429776952729684),(197,972863841443651717),(209,1130529414310109317),(211,774709854475821097),(217,262470492369517729969126883367),(227,864792843481686057),(238,4169459609948582707241),(239,128108407095337),(243,477416199010238508),(246,436900845800923153),(247,923348435066822791),(256,59927746158624),(265,4827785482275393497908434744713224),(276,4612194985665198686249),(286,34156139369251540314693640),(296,9445746381770670088244),(308,1466420),(309,508942496047636512),(319,8707709976289488240677),(336,1139494275454263349),(342,846774598158876826),(353,106115557081245),(360,1581108),(369,68723436593172),(378,139101174235289),(412,508963939410436175),(416,127007486189713),(422,71939646596776410226475208),(425,1035945575865442438),(437,7969916788280344584325),(447,9798992004),(456,12684795957),(458,59380540940324),(459,14698127513),(462,7969898751339095335045),(484,16980238529),(491,14698152093),(499,15089828494601804316697),(505,8302034751044568981649),(514,37480611536679730579882060),(516,1031444175261311109),(521,1532070),(522,1153027619291340945),(540,122610379243724),(547,1130533264211607716),(562,2535581006945450578909216112844820),(568,123315045795675641727344672),(577,1139532215585316948),(601,499957836982730796),(606,81922609545268),(622,563003286044237904),(638,75562033158502675512950832),(690,131407076245678),(693,1253428),(709,134698496589876),(712,139102986444852),(741,213856219611140),(758,42041906573270440252408935167459459104),(764,3350821),(766,1044962122311213191),(788,633893310382813301942974087313),(796,8560262140434175893637),(824,8781690636507039613100),(925,436884902143983641),(956,468430990457823264),(993,4169419059958408093734),(1000,562985691106377760),(1001,68727060570157),(1002,508960090515251217),(1003,999894786331902109),(1007,4169432557562009690129),(1010,4169401049959085973529),(1024,508963937866604583),(1026,1949915),(1033,3726571094801937383449),(1042,436884902009708561),(1062,9335178527112722497693),(1083,79170474745897),(1089,140752387948716),(1100,106115355779217),(1101,7674638256168252833801),(1106,3837138962656239230993),(1116,62871559003799854209179781),(1118,16980361409),(1130,4612194985665198825513),(1145,3837283095438514528281),(1156,16980492481),(1157,508960090515644448),(1158,4169450606599229276177),(1165,1507367),(1167,869298094659272849),(1174,563012082606809141),(1179,17181819105),(1182,436884902143926289),(1187,12953469081),(1197,4169459613797343305769),(1198,68723839246372),(1207,16779059393),(1212,707149264137011284),(1219,12953370777),(1220,67707741933633084106899601),(1236,626473226744648405331644784657),(1244,436884902009765913),(1252,864788446912544809),(1253,68723839246356),(1263,68726724976693),(1274,2072801),(1279,604186074244249551459161768068),(1287,2056358),(1290,137454390329504),(1291,5922721126019523290836145675747332),(1295,468400752277233669),(1302,140752589430937),(1305,4169450606598088564777),(1310,14832083004),(1322,59243416400319521383055493),(1341,7674633752568625463432),(1345,1859750),(1346,4612194960923569856553),(1356,16778911919),(1366,4169450606599229415441),(1367,9445602263833949503633),(1387,15503605935),(1398,127007083077767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2060365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2ca004c3390809 0x1240d3867113fe 0x84c0f981f7014e 0x2e2c484bf109a) (w 0x1f0c1a681ab1505 0x1ca4005872703be 0x1a840c580970012 0x242c00286690292)) (q (w 0x2014236849503da 0x14dc1c984430b82 0x77451984fd0aae 0x1cac38a842b07be) (w 0x1c39187250a32 0x1cbc12487310b1e 0x12ca004c0030002 0x209449e82010562))) (q (q (w 0x14640a88aad0056 0xfd453d80328017 0x21405e81ef012e 0x19a4350815d0256) (w 0x1cbc39580090016 0x439887250006 0x1bec0af82f48013 0x2600087310012)) (q (w 0xb8c0d5802d0159 0x25740f38a0f030e 0x7742ab822b0b76 0x3654287d30492) (w 0x4c452a811b06fd 0x8bc4e4820d0416 0xfd44bc80bb0166 0x1c540f78321010a)))) (q (q (q (w 0x4ac0028097001a 0x1c9c0aa83970cd2 0x24b4350800b0b92 0x1c94397872b05ce) (w 0x3cc00387230006 0x2e00485990002 0x13402c80ad04f5 0x24340e984fd0b36)) (q (w 0x1464334887707ca 0x1c8c00187250e5e 0x261c0d580f3000e 0x3600089470b06) (w 0x344c48391123d 0xa7c0af894704de 0x1c004800b0df6 0x1de415040098002))) (q (q (w 0xadc158873103ce 0x1cec0a789b90fa2 0x1a1428c872b0492 0xc0416b86a08017) (w 0x1f54118866902c6 0xf242e2846d0aca 0x1a1402588bd1212 0x1c94004800b0df6)) (q (w 0xc39780070e46 0xf9c238400d8002 0x6cc23784dc801f 0x172a008c3df1002) (w 0x61c18f861f080e 0x19c008881303a2 0x8f409e4011866a 0xccc008853f13be))))) (q (q (q (q (w 0x19c3f288f302ea 0xec09f401187be 0xdfc138811b052a 0x140f7835306d6) (w 0x226a009c11f0256 0xb0c15681d304ba 0x46c14a8ad70356 0x4397851904e2)) (q (w 0x226200ac1590006 0xdac45c84eb0826 0x661fa81590c72 0x1241d2827f03a1) (w 0xb0c05d8137055a 0xa5456b823b0356 0xdfc138811b002a 0x1404b83f50032))) (q (q (w 0x4397851907ae 0x564009834115da 0x4438a8003000e 0x1a84007814d0cd2) (w 0x2c37d800d0e62 0x1cac0048685085a 0xc392872f0a32 0x1600380010e46)) (q (w 0xaa400b40098ad6 0x2a6403787268017 0x8241018027072a 0x55c08f800b03f6) (w 0x26a4334873b09b6 0xf7c38a872b0d42 0x162c4dc82af0bda 0x1464398858f000a)))) (q (q (q (w 0x9240048685029e 0x4392872f0006 0x12f424181348017 0x2c3948aed0682) (w 0x1a842f683df0e2a 0x26e44d482af0cd2 0x1a143928249029e 0xc39785190012)) (q (w 0x1cc42c780050b16 0x10e42c8400b8002 0x1bec45e83c90266 0x439880050016) (w 0x89446a8a168017 0x17e40718a1f0456 0x26e423884650576 0x1464124873b029e))) (q (q (w 0x3416886fa801b 0x1400486850016 0x1cbc00387230e4a 0x1600080030e56) (w 0x26000873113ea 0x285450780410061 0x10241d5400b828a 0x284255854f06fe)) (q (w 0xfcc08580bd02fe 0x1943eb8669012a 0x1c3978715014e 0x46c0a283970002) (w 0x121c00584bf0282 0xdfa006c003000a 0x10a41ce851f0bfa 0x2841bf400f897e)))))) (q (q (q (q (w 0x16f408686690346 0x29c00680651106 0x2c25f800f0e2a 0x121c0a081450236) (w 0x1f440a486850d42 0x1c002892d0e4e 0xc00480010e5e 0x1bec2e38a2c8017)) (q (w 0x434280050016 0x3e448d81d28017 0xb9c0e385191396 0x1cbc00487d101e6) (w 0x36000800b0006 0x240038a3d0c51 0x2aba003c0050b8e 0x16f40038597055e))) (q (q (w 0x1342003c0050b8e 0x60425d844706ca 0x1c5439383cf0a6e 0x8a42bb85710fbe) (w 0x1c2ab86690116 0x59c49b857b0b02 0x1bec2e3848712de 0x140048519001a)) (q (w 0x3cc00180010e5e 0x8ec20a400b8016 0x92437d85c710ee 0x4001872f0016) (w 0x121c003400d800a 0x92437d887702f6 0x14001872f0016 0x15ac003c001001a)))) (q (q (w 0x12f2005c0010d0a 0x19a400e809501ea 0x1240308727079e 0x9c0e988d512b6) (w 0x56c10e82250456 0xbbc15d82b303ce 0x92404686a104d6 0x1400485190e56)) (q (w 0x9a400580030e5e 0x2292004c0070002 0x9440d5866910ee 0x1bec2e38121051a) (w 0x1cbc28c82690012 0x1c00180050002 0x16 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h60 h64 h75 h79 h81 h91 h106 h120 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2060365 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1080 21),(R u57 (R u41 Z2070 41) 57),Z3517⟩,⟨Z183,Z1335,(R u79 Z2415 79),Z3927⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1656 u95 95),Z2651,Z4071⟩,⟨Z883,(R u101 Z1895 101),(R u121 Z2939 121),Z883⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1131 21),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3635⟩,⟨(R u79 Z331 79),(R u91 Z1428 91),Z2466,(R (R Z3950 u14 14) u106 106)⟩,⟨(R Z669 u69 69),Z1750,Z2677,Z4112⟩,⟨Z927,(R u101 Z1937 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z927⟩⟩,⟨⟨(R u65 Z126 65),Z1193,(R Z2325 u105 105),Z3752⟩,⟨(R u65 Z437 65),Z1527,Z2541,Z4003⟩,⟨(R (R u79 (R Z773 u75 75) 79) u95 95),Z1797,Z2768,Z4133⟩,⟨(R u91 Z980 91),(R u101 Z1987 101),(R u127 (R (R Z3263 u95 95) u123 123) 127),(R u91 Z980 91)⟩⟩,⟨⟨Z158,(R Z1230 u120 120),Z2371,Z3900⟩,⟨Z497,Z1547,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4035⟩,⟨(R u79 Z810 79),Z1845,(R u127 Z2850 127),(R u79 Z810 79)⟩,⟨Z1039,Z2029,Z3357,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R u41 (R Z2086 u33 33) 41),Z3524⟩,⟨Z187,Z1339,(R u127 Z2420 127),Z3931⟩,⟨Z609,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60),(R Z4075 u120 120)⟩,⟨Z898,(R u37 Z1906 37),(R u121 Z2977 121),Z898⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1143 21),Z2267,Z3661⟩,⟨(R u79 Z346 79),(R u21 Z1449 21),Z2472,(R Z3954 u14 14)⟩,⟨Z703,(R Z1760 u106 106),(R (R Z2698 u120 120) u124 124),(R Z4117 u106 106)⟩,⟨(R Z932 u81 81),(R u101 Z1941 101),Z3205,(R Z932 u81 81)⟩⟩,⟨⟨Z141,Z1200,Z2335,Z3816⟩,⟨Z463,Z1533,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4017⟩,⟨Z777,Z1808,Z2778,(R Z4137 u120 120)⟩,⟨Z990,(R u101 Z1998 101),(R (R Z3316 u120 120) u124 124),Z990⟩⟩,⟨⟨Z162,(R u121 (R u91 Z1265 91) 121),(R Z2378 u106 106),(R Z3907 u106 106)⟩,⟨(R Z509 u106 106),Z1620,Z2627,Z4040⟩,⟨Z814,Z1865,Z2863,Z814⟩,⟨(R u21 Z1046 21),Z2034,Z3412,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1107 85),(R u41 Z2185 41),Z3598⟩,⟨Z284,(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u79 Z2426 79),Z3935⟩,⟨(R Z613 u75 75),Z1726,(R u60 Z2661 60),Z4086⟩,⟨Z906,(R u37 Z1911 37),(R u121 Z3137 121),Z906⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),(R (R Z2275 u106 106) u124 124),Z3668⟩,⟨Z400,Z1501,Z2480,Z3983⟩,⟨Z718,Z1771,(R u101 (R u85 Z2736 85) 101),(R Z4122 u106 106)⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),Z3209,(R Z957 u27 27)⟩⟩,⟨⟨Z149,Z1205,Z2346,Z3823⟩,⟨Z475,Z1539,Z2589,(R Z4023 u106 106)⟩,⟨Z797,Z1815,Z2799,(R Z4144 u120 120)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2016,Z3321,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z174,(R u121 (R u91 Z1277 91) 121),Z2387,Z3912⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2642 u123 123),Z4044⟩,⟨Z818,Z1870,(R (R Z2881 u64 64) u184 184),Z818⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,Z3488,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1112 85),(R (R Z2217 u105 105) u123 123),Z3608⟩,⟨Z290,(R u91 Z1422 91),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3943 u14 14)⟩,⟨Z617,Z1732,(R u60 Z2665 60),Z4105⟩,⟨Z922,(R u101 Z1933 101),Z3158,Z922⟩⟩,⟨⟨(R u1 Z103 1),(R Z1180 u95 95),(R u101 Z2304 101),Z3691⟩,⟨Z404,Z1513,Z2485,(R Z3995 u106 106)⟩,⟨Z723,Z1782,Z2764,Z4127⟩,⟨Z969,(R u37 Z1972 37),(R u127 (R Z3258 u123 123) 127),Z969⟩⟩,⟨⟨Z153,Z1219,Z2359,Z3868⟩,⟨Z486,Z1543,Z2593,Z4027⟩,⟨(R u79 Z806 79),(R (R Z1839 u44 44) u164 164),Z2812,Z4152⟩,⟨Z1021,Z2021,Z3327,Z1021⟩⟩,⟨⟨Z179,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u127 Z2411 127),Z3920⟩,⟨Z576,Z1651,Z2647,Z4067⟩,⟨Z822,(R u101 Z1889 101),(R (R Z2885 u64 64) u184 184),Z822⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2055,Z3496,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u57 (R u41 Z2074 41) 57),Z3519⟩,⟨Z184,Z1336,(R u127 Z2416 127),Z3928⟩,⟨Z602,(R Z1657 u95 95),(R u60 Z2652 60),Z4072⟩,⟨Z894,(R u101 Z1898 101),(R u121 Z2941 121),Z894⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),Z2254,Z3639⟩,⟨(R u79 Z334 79),Z1431,Z2467,(R Z3951 u14 14)⟩,⟨Z698,Z1751,Z2683,(R Z4114 u106 106)⟩,⟨Z928,(R u101 Z1938 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u65 Z127 65),Z1195,Z2329,Z3756⟩,⟨(R (R Z455 u75 75) u105 105),Z1529,Z2560,Z4006⟩,⟨(R (R u79 Z774 79) u95 95),Z1799,Z2770,Z4134⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),(R u127 Z3293 127),(R u91 Z982 91)⟩⟩,⟨⟨Z159,(R Z1231 u120 120),Z2375,Z3901⟩,⟨Z499,Z1548,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4037⟩,⟨(R u79 Z811 79),Z1852,(R u127 Z2852 127),(R u79 Z811 79)⟩,⟨Z1040,Z2030,Z3359,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),Z2135,Z3525⟩,⟨Z191,Z1340,(R u79 Z2421 79),Z3932⟩,⟨Z610,Z1712,(R u60 Z2658 60),Z4077⟩,⟨Z899,(R u37 Z1907 37),(R u121 Z2979 121),Z899⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),(R (R Z2270 u106 106) u124 124),Z3663⟩,⟨(R Z349 u69 69),(R u85 Z1481 85),Z2473,(R (R Z3957 u14 14) u120 120)⟩,⟨Z704,(R Z1763 u106 106),(R (R Z2699 u120 120) u124 124),(R Z4118 u106 106)⟩,⟨Z936,Z1957,Z3206,Z936⟩⟩,⟨⟨Z146,Z1201,Z2340,Z3817⟩,⟨Z469,Z1536,(R (R Z2567 u58 58) u178 178),Z4019⟩,⟨Z794,Z1811,Z2796,Z4139⟩,⟨Z995,(R u101 Z2000 101),Z3317,Z995⟩⟩,⟨⟨Z164,(R u121 Z1268 121),(R Z2381 u106 106),Z3908⟩,⟨(R Z510 u106 106),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2630,Z4041⟩,⟨Z815,Z1866,Z2869,Z815⟩,⟨(R u21 Z1048 21),Z2035,Z3424,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),Z2188,Z3599⟩,⟨Z285,(R (R (R u91 (R Z1392 u75 75) 91) u95 95) u123 123),(R u127 (R u79 Z2427 79) 127),(R Z3936 u120 120)⟩,⟨(R Z614 u75 75),Z1727,(R u60 Z2662 60),(R Z4096 u120 120)⟩,⟨Z908,(R u37 Z1913 37),(R u121 Z3138 121),Z908⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),Z2276,Z3670⟩,⟨Z401,Z1504,Z2482,Z3987⟩,⟨Z719,Z1773,(R u101 (R u85 Z2742 85) 101),Z4124⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),Z3210,(R Z962 u27 27)⟩⟩,⟨⟨Z150,Z1213,(R Z2353 u14 14),Z3825⟩,⟨Z479,Z1540,Z2590,Z4024⟩,⟨(R (R Z799 u14 14) u15 15),Z1817,(R Z2802 u120 120),Z4146⟩,⟨(R (R Z1014 u28 28) u148 148),Z2017,Z3322,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z175,(R u121 Z1280 121),(R Z2403 u63 63),(R Z3914 u120 120)⟩,⟨Z565,Z1645,(R Z2644 u123 123),(R Z4046 u120 120)⟩,⟨Z819,(R u37 Z1880 37),(R Z2882 u184 184),Z819⟩,⟨(R u85 Z1060 85),Z2048,Z3489,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1128,(R (R (R Z2219 u75 75) u105 105) u123 123),Z3610⟩,⟨Z291,(R u91 Z1423 91),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3944 u14 14)⟩,⟨(R u79 Z645 79),(R Z1734 u33 33),Z2666,Z4107⟩,⟨Z924,(R u101 Z1934 101),Z3178,Z924⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u101 Z2310 101),Z3699⟩,⟨Z405,Z1515,Z2486,Z3997⟩,⟨(R u79 Z759 79),Z1785,Z2765,Z4128⟩,⟨(R u91 Z970 91),(R u37 Z1973 37),(R u127 (R (R Z3259 u95 95) u123 123) 127),(R u91 Z970 91)⟩⟩,⟨⟨Z155,Z1220,Z2365,Z3895⟩,⟨Z488,Z1544,Z2594,Z4028⟩,⟨(R u79 Z807 79),(R (R Z1842 u44 44) u164 164),Z2813,(R Z4154 u120 120)⟩,⟨Z1023,Z2022,Z3328,Z1023⟩⟩,⟨⟨Z180,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3922⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1653 u95 95),Z2648,(R Z4068 u106 106)⟩,⟨Z823,(R u101 Z1890 101),(R u121 Z2931 121),Z823⟩,⟨Z1076,(R Z2058 u120 120),Z3500,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u57 (R u41 Z2076 41) 57),Z3521⟩,⟨Z185,Z1337,(R u79 Z2417 79),(R Z3929 u106 106)⟩,⟨Z603,Z1658,Z2653,Z4073⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z896⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1140 21),Z2256,Z3644⟩,⟨(R u79 Z335 79),Z1437,Z2469,(R Z3952 u14 14)⟩,⟨Z700,Z1754,Z2689,(R Z4115 u106 106)⟩,⟨Z929,(R u101 Z1939 101),Z3197,Z929⟩⟩,⟨⟨(R u65 Z130 65),Z1197,Z2330,Z3810⟩,⟨Z459,Z1530,(R (R (R Z2562 u49 49) u58 58) u178 178),(R Z4009 u120 120)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u95 95),Z1800,Z2776,Z4135⟩,⟨(R Z985 u81 81),(R u101 Z1996 101),(R u127 Z3294 127),(R Z985 u81 81)⟩⟩,⟨⟨Z160,(R Z1233 u120 120),(R Z2376 u106 106),Z3903⟩,⟨Z502,(R (R (R Z1579 u15 15) u27 27) u63 63),(R (R Z2619 u59 59) u179 179),Z4038⟩,⟨(R u79 Z812 79),Z1858,(R Z2855 u120 120),(R u79 Z812 79)⟩,⟨Z1041,Z2031,Z3372,Z1041⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3546⟩,⟨Z247,(R (R (R u91 Z1389 91) u95 95) u123 123),(R u127 (R u79 Z2424 79) 127),Z3933⟩,⟨Z611,Z1723,Z2659,(R Z4082 u106 106)⟩,⟨Z901,(R u37 Z1908 37),(R u121 Z2981 121),Z901⟩⟩,⟨⟨Z87,(R u85 Z1156 85),(R (R Z2272 u106 106) u124 124),Z3665⟩,⟨(R Z378 u136 136),(R Z1496 u95 95),Z2478,(R Z3959 u14 14)⟩,⟨Z706,Z1765,(R u37 (R u21 Z2710 21) 37),(R Z4119 u106 106)⟩,⟨Z943,Z1958,Z3207,Z943⟩⟩,⟨⟨Z147,Z1202,Z2341,Z3818⟩,⟨Z473,Z1537,Z2574,Z4021⟩,⟨Z795,Z1813,Z2797,Z4141⟩,⟨Z1001,Z2009,Z3318,Z1001⟩⟩,⟨⟨Z172,(R u121 Z1271 121),Z2382,Z3909⟩,⟨Z516,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2639,Z4042⟩,⟨Z816,Z1867,Z2875,Z816⟩,⟨(R u21 Z1052 21),Z2042,Z3427,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1109 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3604⟩,⟨Z287,(R (R (R u91 (R Z1393 u75 75) 91) u95 95) u123 123),(R u127 (R u79 Z2428 79) 127),Z3938⟩,⟨(R Z615 u75 75),Z1728,Z2663,(R Z4103 u106 106)⟩,⟨Z920,(R u37 Z1915 37),(R u127 (R u121 Z3143 121) 127),Z920⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),(R u37 Z2278 37),Z3689⟩,⟨Z402,Z1507,Z2483,Z3990⟩,⟨Z720,Z1774,(R u101 (R u85 Z2746 85) 101),Z4125⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R u127 Z3245 127),(R u91 Z967 91)⟩⟩,⟨⟨Z151,Z1214,(R Z2354 u14 14),Z3854⟩,⟨(R Z480 u14 14),Z1541,Z2591,Z4025⟩,⟨(R u79 Z804 79),Z1818,(R Z2803 u120 120),Z4148⟩,⟨(R (R Z1015 u28 28) u148 148),Z2019,Z3323,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z176,Z1288,(R (R Z2408 u15 15) u63 63),Z3916⟩,⟨Z567,Z1647,(R Z2645 u123 123),Z4048⟩,⟨Z820,(R u37 Z1885 37),(R (R Z2883 u64 64) u184 184),Z820⟩,⟨(R u85 Z1062 85),Z2050,Z3491,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1129,(R (R (R Z2220 u75 75) u105 105) u123 123),Z3613⟩,⟨Z293,(R u91 Z1425 91),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3946 u14 14)⟩,⟨(R u79 Z647 79),(R Z1735 u33 33),(R u60 Z2667 60),Z4108⟩,⟨Z925,(R u101 Z1935 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z925⟩⟩,⟨⟨(R u65 Z117 65),Z1189,(R u101 Z2311 101),Z3745⟩,⟨Z406,Z1518,Z2487,Z3999⟩,⟨(R u79 Z765 79),(R Z1787 u33 33),Z2766,(R Z4129 u120 120)⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),(R u127 (R (R Z3260 u95 95) u123 123) 127),(R u91 Z971 91)⟩⟩,⟨⟨Z156,Z1222,Z2369,(R Z3896 u14 14)⟩,⟨Z491,Z1545,Z2613,(R Z4030 u120 120)⟩,⟨(R u79 Z808 79),(R (R Z1843 u44 44) u164 164),(R Z2832 u63 63),Z4158⟩,⟨Z1037,Z2025,Z3351,Z1037⟩⟩,⟨⟨Z181,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2413,Z3923⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1654 u95 95),(R u60 Z2649 60),Z4069⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u121 Z2932 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1077 21),(R Z2060 u120 120),Z3501,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u21 Z1084 21),(R u57 (R u41 Z2080 41) 57),Z3522⟩,⟨Z186,Z1338,(R u127 (R u79 Z2418 79) 127),Z3930⟩,⟨Z607,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z4074⟩,⟨Z897,Z1905,(R (R u121 (R Z2945 u105 105) 121) u123 123),Z897⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),Z2258,Z3651⟩,⟨(R u79 Z343 79),(R Z1446 u124 124),Z2471,(R Z3953 u14 14)⟩,⟨Z701,Z1757,(R (R Z2695 u120 120) u124 124),(R Z4116 u106 106)⟩,⟨(R Z930 u81 81),(R u101 Z1940 101),Z3199,(R Z930 u81 81)⟩⟩,⟨⟨(R Z139 u75 75),Z1199,Z2332,Z3813⟩,⟨Z462,Z1532,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4013⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),Z1801,Z2777,Z4136⟩,⟨Z989,(R u101 Z1997 101),(R u127 Z3300 127),Z989⟩⟩,⟨⟨Z161,(R Z1234 u120 120),(R Z2377 u106 106),Z3906⟩,⟨(R Z507 u106 106),Z1606,Z2626,(R Z4039 u106 106)⟩,⟨(R u79 Z813 79),Z1859,Z2862,(R u79 Z813 79)⟩,⟨(R u21 Z1044 21),Z2033,Z3384,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),Z2170,Z3547⟩,⟨(R (R Z272 u5 5) u14 14),(R (R (R u91 (R Z1390 u75 75) 91) u95 95) u123 123),(R u127 Z2425 127),Z3934⟩,⟨(R Z612 u75 75),Z1724,Z2660,Z4084⟩,⟨Z903,(R u37 Z1910 37),(R u127 (R u121 Z3132 121) 127),Z903⟩⟩,⟨⟨Z88,(R u85 Z1158 85),(R (R Z2273 u106 106) u124 124),Z3666⟩,⟨(R Z379 u136 136),Z1500,Z2479,Z3981⟩,⟨Z710,Z1770,(R u37 (R u21 Z2716 21) 37),(R (R Z4120 u106 106) u120 120)⟩,⟨Z946,(R u37 Z1959 37),Z3208,Z946⟩⟩,⟨⟨Z148,Z1203,Z2343,Z3820⟩,⟨Z474,Z1538,Z2588,Z4022⟩,⟨Z796,Z1814,Z2798,Z4142⟩,⟨(R (R Z1011 u28 28) u148 148),Z2011,Z3319,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z173,(R u121 (R u91 Z1274 91) 121),Z2383,Z3911⟩,⟨Z521,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2641 u123 123),Z4043⟩,⟨Z817,Z1869,(R (R Z2880 u64 64) u184 184),Z817⟩,⟨(R u21 Z1057 21),Z2044,Z3470,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2201,Z3606⟩,⟨Z288,(R u91 Z1421 91),Z2435,(R Z3941 u14 14)⟩,⟨(R Z616 u75 75),Z1729,(R u60 Z2664 60),Z4104⟩,⟨Z921,(R u101 Z1932 101),(R u127 (R u121 Z3144 121) 127),Z921⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1171 85),(R u41 (R u37 Z2287 37) 41),Z3690⟩,⟨Z403,Z1511,Z2484,Z3993⟩,⟨Z721,Z1775,Z2753,Z4126⟩,⟨Z968,(R u37 Z1970 37),(R u127 Z3251 127),Z968⟩⟩,⟨⟨Z152,Z1216,Z2358,Z3866⟩,⟨(R Z481 u14 14),Z1542,Z2592,Z4026⟩,⟨(R u79 Z805 79),Z1819,Z2806,(R Z4150 u120 120)⟩,⟨Z1020,Z2020,Z3325,Z1020⟩⟩,⟨⟨Z178,Z1305,Z2409,(R Z3918 u14 14)⟩,⟨Z570,Z1650,(R Z2646 u123 123),Z4066⟩,⟨Z821,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z2884 u64 64) u184 184),Z821⟩,⟨(R u85 Z1066 85),Z2052,Z3495,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R (R Z2221 u75 75) u123 123),Z3632⟩,⟨(R (R Z326 u5 5) u15 15),(R u91 Z1426 91),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3949 u14 14)⟩,⟨(R u79 Z648 79),(R Z1737 u33 33),Z2676,(R Z4110 u120 120)⟩,⟨Z926,(R u101 Z1936 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z926⟩⟩,⟨⟨(R u65 Z118 65),Z1191,(R u101 Z2317 101),Z3746⟩,⟨(R u1 Z408 1),(R Z1525 u14 14),(R u121 Z2516 121),Z4001⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),Z1796,Z2767,Z4131⟩,⟨Z972,(R u101 Z1986 101),(R u127 (R (R Z3262 u95 95) u123 123) 127),Z972⟩⟩,⟨⟨Z157,Z1225,Z2370,Z3898⟩,⟨Z496,Z1546,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4032⟩,⟨(R u79 Z809 79),(R (R Z1844 u44 44) u164 164),(R u127 Z2849 127),(R Z4163 u120 120)⟩,⟨Z1038,Z2028,Z3352,Z1038⟩⟩,⟨⟨Z182,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u127 Z2414 127),Z3925⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1655 u95 95),Z2650,Z4070⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R u121 Z2934 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1078 21),(R u57 (R u41 Z2067 41) 57),Z3506,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
