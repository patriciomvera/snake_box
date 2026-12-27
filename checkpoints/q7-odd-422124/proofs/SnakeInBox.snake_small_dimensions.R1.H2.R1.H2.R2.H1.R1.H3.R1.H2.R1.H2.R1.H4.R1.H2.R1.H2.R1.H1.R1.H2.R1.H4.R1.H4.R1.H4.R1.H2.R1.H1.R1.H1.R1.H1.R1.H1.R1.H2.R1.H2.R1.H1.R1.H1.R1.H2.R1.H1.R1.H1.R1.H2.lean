import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2080858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201423896) (lf 57349) (lf 57349)) (lf 1026919682631049348) (lf 15503843527) (lf 7584161893)) (node (node (lf 92919001325703) (lf 1597524) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 5302181903) (lf 132507192107217)) (node (lf 46731190509587) (lf 3959840787) (lf 118211661586583) (lf 141303419248833)) (node (lf 119859250946194) (lf 106115557187741) (lf 6510329948) (lf 3227973))) (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 15638143185) (lf 893035)) (node (node (lf 112709673787525) (lf 15033172052) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 62128917192781) (lf 1007667)) (node (lf 86321931657349) (lf 270245118056103956) (lf 4501428942933745877018) (lf 3293453)) (node (lf 4228046863) (lf 1581247) (lf 1859683) (lf 3178845))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 1925325) (lf 110016382146554406048989228)) (node (node (lf 26939175854089) (lf 131956428636256) (lf 26939175854089) (lf 26939175854089)) (lf 26941055115281) (lf 123709085556881) (lf 16443547829)) (node (lf 10268893331) (lf 4228358203) (lf 6510321693) (lf 3227941)) (node (lf 123708011454617) (lf 869299194305052832) (lf 128108474179749) (lf 3309935))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 1532079) (lf 14832771277) (lf 16175194319)) (node (lf 3422724115) (lf 97318390276241) (lf 51132995625029) (lf 8188166204)) (node (lf 119307280507029) (lf 35738222026805) (lf 6510338135) (lf 3211569)) (node (lf 55528894275589) (lf 55531042086981) (lf 4353927054535982366758) (lf 125353990062096)))) (node (node (node (node (lf 286727) (lf 92369446043676) (lf 286727) (lf 286727)) (lf 56627600613383) (lf 127008023109831) (lf 132506789404901)) (node (node (lf 92918464454789) (lf 15033983072) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 16040730831) (lf 141303419117745)) (node (lf 46731190542357) (lf 12148170899) (lf 972895731106496662) (lf 3195139)) (node (lf 51129237020685) (lf 106115557073053) (lf 123710025179297) (lf 3227975))) (node (node (node (lf 4630683653) (lf 548899) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 1044953874094915720) (lf 1941739)) (node (node (lf 112710479093893) (lf 1925204) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 12396716473473078771788) (lf 549504032302579762)) (node (lf 702645114753925252) (lf 1098981675319574676) (lf 14967070875) (lf 3260687)) (node (lf 51678791516174) (lf 1581121) (lf 1876069) (lf 3195235))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 1794243) (lf 130307497500845)) (node (node (lf 360314359609671692) (lf 131956697071716) (lf 360314359609671692) (lf 360314359609671692)) (lf 35737416572945) (lf 16174948497) (lf 2056315)) (node (lf 14429659287) (lf 4228341811) (lf 6241755165) (lf 3211559)) (node (lf 1008911880453062800) (lf 1153027620231053472) (lf 8707908163813707907236) (lf 3219847))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 13758931085) (lf 16040714415)) (node (lf 3025491222364862709779) (lf 132503030833297) (lf 50583239802900) (lf 17248936159)) (node (lf 720660063086346376) (lf 4094124061) (lf 12913153249393756520526) (lf 3227955)) (node (lf 99517413531813) (lf 15369609413) (lf 1071984270166999238) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 13087506460) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 15637995717) (lf 132506789404841)) (node (node (lf 11342520453) (lf 15436636262) (lf 11342520453) (lf 11342520453)) (lf 3288719375) (lf 13893165199) (lf 9445818464107209818288)) (node (lf 46731190509573) (lf 1482805) (lf 123709622509721) (lf 3285391)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 141302345474257) (lf 3195211))) (node (node (node (lf 10000343173) (lf 15033172003) (lf 10000343173) (lf 10000343173)) (lf 468400752277372936) (lf 745549) (lf 1941613)) (node (node (lf 3154255887) (lf 126458199326806) (lf 3154255887) (lf 3154255887)) (lf 16040452239) (lf 16174948559) (lf 2007219)) (node (lf 1237015) (lf 12819259543) (lf 6241869909) (lf 3277077)) (node (lf 88521223381137) (lf 4362584124) (lf 59930430971973) (lf 3178861))) (node (node (node (lf 4764917767) (lf 15771959336) (lf 4764917767) (lf 4764917767)) (lf 385059) (lf 5436448837) (lf 62129856897103)) (node (node (lf 7674566190327676371080) (lf 16107044971) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91882494582086001678942224) (lf 5839167571) (lf 2056411)) (node (lf 1253401) (lf 4501284810151336230938) (lf 123160135155916) (lf 3326247)) (node (lf 811043) (lf 581699) (lf 1892455) (lf 92368640737296))) (node (node (node (lf 13745036271621) (lf 117660629778496) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 8707854109071898083468) (lf 62129856946225)) (node (lf 10403111059) (lf 132504104607889) (lf 52232641372183) (lf 140754267521246)) (node (lf 972865490711134344) (lf 35738221912093) (lf 15101321431) (lf 3195197)) (node (lf 125906229469349) (lf 1026932878448541828) (lf 1071983720075411622) (lf 105563317338136)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 11745419399) (lf 15637995657) (lf 15638241449)) (node (node (lf 11342651529) (lf 1925315) (lf 11342651529) (lf 11342651529)) (lf 7449468967) (lf 1712209) (lf 974931)) (node (lf 83418980840616371454885892) (lf 33538661720085) (lf 1794139) (lf 3178761)) (node (lf 8117414157133615890572) (lf 1432179870104240174) (lf 9445746397716005191840) (lf 3178833))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 12175328519692063703106) (lf 7584194637)) (node (node (lf 113811198713999) (lf 125359358771296) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688745) (lf 15101206733) (lf 1859795)) (node (lf 5838675991) (lf 12752142486) (lf 6510321749) (lf 3293467)) (node (lf 123705863938193) (lf 141300197744829) (lf 486445941139456036) (lf 3342701))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 7315497029) (lf 13503516619794991923246)) (node (lf 7674638256168252833928) (lf 106114751783057) (lf 5839151123) (lf 8255283261)) (node (lf 13745371906056) (lf 16845873339) (lf 1826911) (lf 3260715)) (node (lf 29139809902597) (lf 1630403) (lf 4353927054535982596166) (lf 13087408144))) (node (node (node (lf 9740061023700435124228) (lf 12885778496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686309) (lf 7449747535) (lf 508967238281003088)) (node (lf 1220629) (lf 8855301943827497320592) (lf 531472590289027094) (lf 137454927200446)) (node (lf 3959644179) (lf 4094074909) (lf 1008928926708973774) (lf 3277119)) (node (lf 125906229436549) (lf 56630687883271) (lf 57731273498665) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 15771828248) (lf 155653) (lf 155653)) (lf 1368103) (lf 15503909063) (lf 62129454227497)) (node (node (lf 10268778631) (lf 14362001475) (lf 10268778631) (lf 10268778631)) (lf 15906218149) (lf 7449862223) (lf 132507192074417)) (node (lf 46732801122323) (lf 11289668610479358230546) (lf 122609976533143) (lf 141303352131776)) (node (lf 1286173) (lf 103916399665309) (lf 6510329936) (lf 3293509))) (node (node (node (lf 4630585349) (lf 11274616867) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 1044953874766020804) (lf 909419)) (node (node (lf 95118293082253) (lf 15301640276) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 53331750395921) (lf 811091)) (node (lf 99516339658901) (lf 32988905898004) (lf 14967087323) (lf 3326221)) (node (lf 6375530511) (lf 12953575599) (lf 6913040483) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 13087604776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 1695939) (lf 132507057823949)) (node (node (lf 44533509398541) (lf 126459138850916) (lf 44533509398541) (lf 44533509398541)) (lf 62125695672361) (lf 132505178579089) (lf 974951)) (node (lf 118207768879251) (lf 4094124083) (lf 6241820749) (lf 3260709)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 130307497435301) (lf 3342703))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 1925295) (lf 15906513101) (lf 16175194287)) (node (lf 5570207763) (lf 132503030833321) (lf 46734814781461) (lf 8188035132)) (node (lf 88520954929289) (lf 35738222026781) (lf 6510338127) (lf 3244337)) (node (lf 88253503491431971867082756) (lf 55531042021381) (lf 4353927053985891008550) (lf 126453501706256)))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (lf 10846892702916925472774) (lf 127008023044231) (lf 15638257893)) (node (node (lf 9731907717) (lf 15301640259) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 14027448463) (lf 9445818464107210014928)) (node (lf 29138736029701) (lf 1532083) (lf 999917878962077846) (lf 3227907)) (node (lf 414364153013288980) (lf 103915996946589) (lf 141302345490641) (lf 3260743))) (node (node (node (lf 4630814725) (lf 1597475) (lf 4630814725) (lf 4630814725)) (lf 57727649128485) (lf 1044953874766020744) (lf 1958123)) (node (node (lf 112711552966797) (lf 16107044948) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 12396644407632502292496) (lf 2056437)) (node (lf 810733705035423890) (lf 1098977826827436180) (lf 1810525) (lf 3293455)) (node (lf 51681207468054) (lf 35738356260913) (lf 59930162520133) (lf 3228003))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1925339) (lf 1080994218401956012)) (node (node (lf 360314359609671688) (lf 15435915366) (lf 360314359609671688) (lf 360314359609671688)) (lf 62126769446953) (lf 132506252353681) (lf 1007707)) (node (lf 14429642899) (lf 8254906427) (lf 105180088500219139439820828) (lf 3227943)) (node (lf 303139) (lf 1153027620096835744) (lf 9003056068993060733092) (lf 83572547584016))) (node (node (node (lf 13745036271623) (lf 12885450816) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 15906611405) (lf 8855513644349823500462)) (node (lf 10134659219) (lf 106114751733905) (lf 46734747664404) (lf 17248936127)) (node (lf 7969714099905612644488) (lf 35738221977645) (lf 123710025195735) (lf 3277107)) (node (lf 95119098552453) (lf 13758931077) (lf 1071984270166999206) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 10469670940) (lf 1597573) (lf 1597573)) (lf 11342766215) (lf 13356277897) (lf 15638257833)) (node (node (lf 92919001391241) (lf 876611) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 16040845519) (lf 9445818464106941382832)) (node (lf 46732801187861) (lf 33538661834789) (lf 14564384921) (lf 3293443)) (node (lf 8117288054694580748428) (lf 1564735) (lf 123709890896033) (lf 3244363))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 468400752277356552) (lf 876621) (lf 7584194661)) (node (node (lf 5301739535) (lf 14362173526) (lf 5301739535) (lf 5301739535)) (lf 1450033) (lf 14027448465) (lf 2056419)) (node (lf 1677910035) (lf 12013854871) (lf 51133398294557) (lf 3293461)) (node (lf 106113677893785) (lf 35738289143856) (lf 57731139018789) (lf 3195245))) (node (node (node (lf 4765048839) (lf 131952670539816) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 6241787981) (lf 62129856897071)) (node (node (lf 7674638247921714299016) (lf 16108052592) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 91882494649641645491191824) (lf 6107603027) (lf 2056379)) (node (lf 13745439023113) (lf 12819341499) (lf 123160135155868) (lf 3162411)) (node (lf 1351717) (lf 680003) (lf 61029808365639) (lf 98965710602256))) (node (node (node (lf 22541666164741) (lf 123158187999296) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 1695823) (lf 62129856716849)) (node (lf 12013723795) (lf 7084346957107568115856) (lf 531476438915366982) (lf 140754267521214)) (node (lf 972865490711117960) (lf 4362575917) (lf 15101321423) (lf 3277117)) (node (lf 125905424130181) (lf 1630279) (lf 1908841) (lf 10201096216)))) (node (node (node (node (lf 106662426886276) (lf 126454307012636) (lf 106662426886276) (lf 106662426886276)) (lf 15503581351) (lf 14027366537) (lf 16175145129)) (node (node (lf 9887797121271134789636) (lf 16107044931) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449600047) (lf 62128917192783) (lf 974899)) (node (lf 86321931657363) (lf 32988906012708) (lf 6376104027) (lf 3211529)) (node (lf 1812127759) (lf 12953575611) (lf 9445746397716005126304) (lf 3211601))) (node (node (node (lf 13221601413) (lf 16107044899) (lf 13221601413) (lf 13221601413)) (lf 128104984289447) (lf 1695949) (lf 7584194605)) (node (node (lf 113261375783055) (lf 126458870415456) (lf 113261375783055) (lf 113261375783055)) (lf 35737416622097) (lf 16174948557) (lf 1859763)) (node (lf 47830433718279) (lf 11946737814) (lf 53332555767837) (lf 3326235)) (node (lf 123708011454621) (lf 106115557105825) (lf 468429893160960036) (lf 3162479))) (node (node (node (lf 13355786375) (lf 12080283700) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 5167947789) (lf 16175194343)) (node (lf 1204243) (lf 132504104607919) (lf 14698602707) (lf 8255152189)) (node (lf 1677901832) (lf 12819325083) (lf 53332690034775) (lf 3309867)) (node (lf 55528894308389) (lf 1728707) (lf 4353927054535982596134) (lf 9664364560))) (node (node (node (lf 9740061028098481635332) (lf 15772155968) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12685025453) (lf 5436465167) (lf 508967238281003056)) (node (lf 15944596496403) (lf 1466419) (lf 531476438915268630) (lf 17248952545)) (node (lf 10404369013426366930962) (lf 4094009373) (lf 1843297) (lf 3350935)) (node (lf 810742502202318980) (lf 12027664488512300269574) (lf 7584161895) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 131951596797976) (lf 286725) (lf 286725)) (lf 25841275035655) (lf 14430036103) (lf 7047258153)) (node (node (lf 11342520455) (lf 14362894422) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 14027448519) (lf 141303419347153)) (node (lf 15944596496389) (lf 1482931) (lf 999917878962176198) (lf 3162371)) (node (lf 33537051025429) (lf 106115557138605) (lf 6510313552) (lf 3342661))) (node (node (node (lf 1409392645) (lf 12080021539) (lf 1409392645) (lf 1409392645)) (lf 22542605918217) (lf 972891882010476680) (lf 876643)) (node (node (lf 112710479126669) (lf 15435874388) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 62127843418129) (lf 811059)) (node (lf 99516071190661) (lf 846776247694688404) (lf 16846135515) (lf 3162383)) (node (lf 6375858199) (lf 1564859) (lf 106993846205060452603936802) (lf 3342687))) (node (node (node (lf 1105927) (lf 11274977320) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 1794255) (lf 132507057823917)) (node (node (lf 216182128902242312) (lf 15301697636) (lf 216182128902242312) (lf 216182128902242312)) (lf 35737416605713) (lf 16175079633) (lf 974935)) (node (lf 10268893319) (lf 4094124059) (lf 51132995575837) (lf 3309861)) (node (lf 864779649611399312) (lf 1153027620231151776) (lf 9003074085041039229124) (lf 3252619))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 14832738501) (lf 16040911055)) (node (lf 3422740499) (lf 106114751766673) (lf 51132995510293) (lf 67077457805372)) (node (lf 119307817394327) (lf 4362575931) (lf 6376087639) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 11953868503918561476612) (lf 131407277777063) (lf 15771762704)))) (node (node (node (node (lf 9518817198302440767492) (lf 105563585773596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 8486466157489704943750) (lf 128108608659625)) (node (node (lf 92919001325701) (lf 15302418532) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 14966972615) (lf 9445818464107210014896)) (node (lf 46730922074117) (lf 1466515) (lf 999917328870719638) (lf 3252619)) (node (lf 414364153013288972) (lf 864795044787683500) (lf 141302345490593) (lf 3342663))) (node (node (node (lf 2508919334607006007301) (lf 688163) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 468400752277372964) (lf 1044953874766004360) (lf 1925347)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 12396716465226540220432) (lf 2007267)) (node (lf 810733704834072708) (lf 9002857884217955877012) (lf 53332555817045) (lf 3178773)) (node (lf 51681207468046) (lf 35738289143856) (lf 59930162520101) (lf 3309923))) (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 483373) (lf 1053962173398220994) (lf 1067481769849749676)) (node (node (lf 360314359609655304) (lf 15772467302) (lf 360314359609655304) (lf 360314359609655304)) (lf 62125695639569) (lf 8855446076609906966672) (lf 1007675)) (node (lf 14429642887) (lf 3959840795) (lf 123709890977949) (lf 3260711)) (node (lf 319523) (lf 1597507) (lf 9003074083391570215076) (lf 85771570872336))) (node (node (node (lf 22541129293831) (lf 13087801408) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 14832738445) (lf 1974385)) (node (lf 12013707411) (lf 132504104607913) (lf 50583239688212) (lf 17248805055)) (node (lf 972865490711134356) (lf 35738221977629) (lf 15101321435) (lf 3309875)) (node (lf 125905692598437) (lf 15369543813) (lf 1044962122311188646) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 14564335815) (lf 16175145189)) (node (node (lf 10268844169) (lf 1925187) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 14966972559) (lf 9445818463007429755056)) (node (lf 46732801122309) (lf 33538661834773) (lf 15101272217) (lf 3326211)) (node (lf 8117414157133615939732) (lf 4362592315) (lf 9445746397716005191888) (lf 3293515))) (node (node (node (lf 13221568645) (lf 15435874339) (lf 13221568645) (lf 13221568645)) (lf 97318121824421) (lf 745551) (lf 62129722662989)) (node (node (lf 3154239495) (lf 15772336214) (lf 3154239495) (lf 3154239495)) (lf 35737416622121) (lf 132506252353743) (lf 2056403)) (node (lf 47830433718291) (lf 12819161239) (lf 6241869853) (lf 3244315)) (node (lf 123705863938201) (lf 4362584112) (lf 59930162274341) (lf 3244397))) (node (node (node (lf 9597689991) (lf 105565196386356) (lf 9597689991) (lf 9597689991)) (lf 876591) (lf 7315529805) (lf 61029808201775)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 5704933395) (lf 16846119099)) (node (lf 13745371906056) (lf 12685107379) (lf 121510666272924) (lf 3195179)) (node (lf 29140078370853) (lf 811075) (lf 56631493189671) (lf 105562780467216))) (node (node (node (lf 22541666230281) (lf 125357211287616) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 5436465223) (lf 62129722695729)) (node (lf 14161207443) (lf 8855301943827497320616) (lf 423386199232135190) (lf 140754267390142)) (node (lf 3959660571) (lf 4362575901) (lf 14967070935) (lf 3326269)) (node (lf 99517413499013) (lf 56630687948871) (lf 62129454243941) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 15503515783) (lf 15638143173) (lf 1080992019110461608)) (node (node (lf 86321394720901) (lf 16107724912) (lf 86321394720901) (lf 86321394720901)) (lf 7449468943) (lf 53331750412305) (lf 1007715)) (node (lf 99516071190675) (lf 32988906012692) (lf 6376087635) (lf 3227913)) (node (lf 4228079639) (lf 12953575611) (lf 9445746397715736690848) (lf 3244369))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 128104984289445) (lf 1679555) (lf 7315693645)) (node (node (lf 113261375774854) (lf 15033262176) (lf 113261375774854) (lf 113261375774854)) (lf 62126769446959) (lf 14027432081) (lf 1728691)) (node (lf 5838659603) (lf 12752044182) (lf 6510321741) (lf 3178789)) (node (lf 106113677861009) (lf 141300197728433) (lf 486445941139210276) (lf 3211631))) (node (node (node (lf 10134610055) (lf 117659824472116) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 7315628109) (lf 132507192058063)) (node (lf 1543675923) (lf 132503030849681) (lf 14430134419) (lf 7315628093)) (node (lf 1677885448) (lf 9224227824150620029082) (lf 6510338139) (lf 3326251)) (node (lf 55528088969221) (lf 1859779) (lf 4058752127208773959718) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 131954281152576) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 6375989319) (lf 508967238012370992)) (node (lf 29138736029715) (lf 3959857203) (lf 122610110881991) (lf 17248952513)) (node (lf 102814874558611) (lf 95507501207548606221221916) (lf 53332690051153) (lf 3178821)) (node (lf 1026915284316102788) (lf 12027736546106338197510) (lf 62129454243881) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 15503777927) (lf 7584161833)) (node (node (lf 84122371432581) (lf 15033172035) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14966989007) (lf 141303419314353)) (node (lf 29139004497941) (lf 12550840499) (lf 999917878962176150) (lf 3187075)) (node (lf 51129237069845) (lf 106115557138589) (lf 123710025212121) (lf 3211591))) (node (node (node (lf 2483200005) (lf 12885426211) (lf 2483200005) (lf 2483200005)) (lf 57727112241161) (lf 1044949476048404616) (lf 1007723)) (node (node (lf 95118293049477) (lf 876628) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 62128917192721) (lf 679987)) (node (lf 99516339626117) (lf 1098981675319574692) (lf 14832853147) (lf 3244303)) (node (lf 34086605471758) (lf 1564847) (lf 15504023779) (lf 3162467))) (node (node (node (lf 1543577607) (lf 117659019165736) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957384) (lf 1925327) (lf 132507057627309)) (node (node (lf 360297316978098184) (lf 15772450916) (lf 360297316978098184) (lf 360297316978098184)) (lf 62126769446957) (lf 15101206673) (lf 7986798679)) (node (lf 118207768879239) (lf 8254890043) (lf 6241820701) (lf 3326245)) (node (lf 1008894837687255184) (lf 9445602264933595480224) (lf 9003074085041039229092) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128655344124076) (lf 15906480325) (lf 16040911023)) (node (lf 5570224147) (lf 132504104607917) (lf 50583239802948) (lf 7248511036)) (node (lf 88520954912905) (lf 4094124085) (lf 6376054863) (lf 3162419)) (node (lf 88255274414894044026257412) (lf 11953940561512599404548) (lf 131407143297191) (lf 131951059927056)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (lf 11745435815) (lf 14564253893) (lf 16175145191)) (node (node (lf 10268778629) (lf 15435874371) (lf 10268778629) (lf 10268778629)) (lf 4228259887) (lf 16040714439) (lf 8892402629997261095088)) (node (lf 46732801155093) (lf 12550824083) (lf 15101272279) (lf 3260675)) (node (lf 103914654638221) (lf 864795044787617948) (lf 123709890961617) (lf 3162443))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 647245) (lf 2056427)) (node (node (lf 1140973575) (lf 125358687682646) (lf 1140973575) (lf 1140973575)) (lf 16040583343) (lf 15101206735) (lf 2007251)) (node (lf 810733705035423876) (lf 1098981675319459988) (lf 6510321755) (lf 3227925)) (node (lf 51681207435278) (lf 35738289143856) (lf 55531981545509) (lf 3342691))) (node (node (node (lf 2617434119) (lf 11275165736) (lf 2617434119) (lf 2617434119)) (lf 876589) (lf 1679437) (lf 1957999)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446929) (lf 1728595) (lf 8255135803)) (node (lf 963853893275631750) (lf 8254873627) (lf 123709890863261) (lf 3309863)) (node (lf 417827) (lf 565315) (lf 9003074085041038983332) (lf 9663963152))) (node (node (node (lf 22541666164743) (lf 12885590080) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 15906480269) (lf 62129856946257)) (node (lf 14161191059) (lf 132503030800529) (lf 1761367) (lf 16846282943)) (node (lf 972861642219094152) (lf 4362575925) (lf 123710025162959) (lf 3178813)) (node (lf 99517145063557) (lf 125907840311429) (lf 1071984270166769830) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 14564253833) (lf 132506789388457)) (node (node (lf 11342585993) (lf 1597547) (lf 11342585993) (lf 11342585993)) (lf 3154436111) (lf 16040714383) (lf 1007735)) (node (lf 83417800140907063963435012) (lf 29140480991253) (lf 123159866687640) (lf 3350935)) (node (lf 8117414155484147122316) (lf 4362592303) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 10000375941) (lf 876579) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 876623) (lf 62129722662957)) (node (node (lf 9961593105863934074886) (lf 131955757547606) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 26941189333009) (lf 123709085573265) (lf 2056371)) (node (lf 1677910023) (lf 12752142502) (lf 53332555767885) (lf 3277083)) (node (lf 106113677893777) (lf 4362567728) (lf 486445941139456068) (lf 3309933))) (node (node (node (lf 10134560903) (lf 12080144436) (lf 10134560903) (lf 10134560903)) (lf 876603) (lf 6241755205) (lf 13503521126143666798638)) (node (lf 7674638256168252850312) (lf 132503030849705) (lf 6107619411) (lf 8255283293)) (node (lf 1677901844) (lf 12685107355) (lf 123160135041180) (lf 3244331)) (node (lf 55528357437477) (lf 1614019) (lf 61029808136231) (lf 9664225296))) (node (node (node (lf 9739988966106397196292) (lf 126456722931776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3984766962290204639244) (lf 6376005711) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 8855234388183685070992) (lf 531476438915366934) (lf 140753462083774)) (node (lf 6107144219) (lf 4094074925) (lf 14967038159) (lf 3244351)) (node (lf 125906229502117) (lf 56630151012359) (lf 7047274597) (lf 10201235480)))) (node (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 1035923583082487942) (lf 14564237449) (lf 1925227)) (node (node (lf 95117487743109) (lf 14362001492) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 62127843434513) (lf 1007699)) (node (lf 99516339626131) (lf 29140413874196) (lf 8255168603) (lf 3244301)) (node (lf 6375563279) (lf 12953575599) (lf 9445746396616225063072) (lf 3293521))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 1794253) (lf 7315693613)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 35737416605737) (lf 132506252353741) (lf 1126034062429536434)) (node (lf 5838659591) (lf 104465551376534) (lf 53332555702301) (lf 3195173)) (node (lf 123705863905425) (lf 141300197630113) (lf 130307497681061) (lf 3285391))) (node (node (node (lf 11208351879) (lf 123157382692916) (lf 11208351879) (lf 11208351879)) (lf 1925293) (lf 14027432133) (lf 132507192058031)) (node (lf 1812111379) (lf 106114751766697) (lf 981902380672499858) (lf 8188166236)) (node (lf 88520954929301) (lf 1548349) (lf 53332690001999) (lf 3178801)) (node (lf 55528894341157) (lf 1613893) (lf 4353900032388126785574) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 688195) (lf 9731907719) (lf 9731907719)) (lf 12684992677) (lf 7449731143) (lf 508966138500743216)) (node (lf 46730922074131) (lf 3557187603) (lf 122610110881943) (lf 17248821441)) (node (lf 120409073885339) (lf 106115557187765) (lf 53332622934096) (lf 3195205)) (node (lf 1026919682362613892) (lf 14430101703) (lf 7047274537) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23561fa855f09e5 0xc9619286b1065d 0x7d609381f50716 0xc92197c3050671) (w 0x13da46bc12703de 0xa040c848d989a2 0x1a7c27348db84fe 0xe8c13348dd8dbe)) (q (w 0x1bfc2cf439d873a 0x13ec34c84f491bf 0x13ee36083f089eb 0xc72470c56109e9) (w 0xe1c19448e3821e 0x239e2bb850491cb 0x173a474c10f02ad 0x17aa2e4c5c90d5a))) (q (q (w 0x1ad437845cf8d76 0x6641ab818091d7 0x1a9c27b48ed8326 0x134427448ef8d36) (w 0x15bc1ff850a91e3 0x23d6083831c91e7 0x1d32470c13911c1 0x168c2ec474d8f7e)) (q (w 0x23e637f859891ef 0x19f247dc5151141 0x144c45648fd8bf6 0x196c37948ff8a2a) (w 0x20fc30c88749203 0x241610a85ec9207 0x20fc43b89078806 0x100c2f6490990e2)))) (q (q (q (w 0x242430988769217 0x100c2844909907e 0x243e28a8872921b 0x7a40f888c704cd) (w 0x244e202850a9223 0x244a388c7110e51 0x17dc45c47298ae2 0x245e16f8266922b)) (q (w 0x167a48cc2ed0795 0x145440b491b898a 0x1d6c3d18794923b 0x99a48fc2590872) (w 0xcea490c62b0cc6 0xbb41e149238426 0x249e202801a924b 0x1d72494c1e90649))) (q (q (w 0xcf23aec2590e2e 0x1a942dd492b8426 0x24be1c983b4925b 0x24c6409812310b5) (w 0x24ce214845f0855 0x13aa49ac27904cd 0x18043fe493789a2 0xc3400d4939900a)) (q (w 0x24f610a85ee9277 0x99a49fc20f0679 0x70442a4941874a 0xf64493494390be) (w 0x22840e0886e924f 0x6d40d98872928b 0x244e2b58912928f 0x13aa4a4c6bd0675))))) (q (q (q (q (w 0x1d6c12c494b8d4e 0x184c10b82468eb7 0x253e233868a929b 0x854203893b0675) (w 0xb7c0f482489277 0x254e17683c892a3 0x255630d82ed048d 0x1b9a4abc1db0645)) (q (w 0x256e2a089598c66 0x33a4aec09502d5 0x2540b8495f813a 0x258e35a86f892c3) (w 0x5ca4b2c2cf076d 0xb243ed49678242 0x25ae36a86be92d3 0x8b24b6c6a70639))) (q (q (w 0x1f14385496f83a6 0x25ce006875712e3 0x17142e582830c95 0x9f4141824892eb) (w 0x25c43c949778c96 0x1e4a4b8c439001a 0x1a742dc49798f8a 0x25f6044824892f7)) (q (w 0x1c524bfc35f0651 0x1a8c2db47158e2e 0xc2c35f471789ce 0x260e0ed822c9303) (w 0xc2c13349858c06 0x14ec08984e8930f 0x262e0e9831e9313 0x11324c6c39b0789)))) (q (q (q (w 0x1a4c34684850c8e 0x9f4345498f87b2 0xb2c1da49918d26 0x1a2c4c8864c9327) (w 0x265e3698266932b 0x1b824ccc36f076d 0x129c2c1499b8c76 0x267e084880a933b)) (q (w 0x1b7a4d0c4990b09 0x1c2c00649a38c62 0xa7c1e1470b8e1a 0x1a9c274470d854e) (w 0x1d40ad49a5863e 0x25ae26d896a934f 0x55a4d4c36f0dc5 0x116436f49ab8262))) (q (q (w 0x86c4c38338935b 0x26c607c84ec935f 0x219a4d9c305064d 0x84413349b5860a) (w 0x26de31988528423 0x26ca4b9c97304b1 0x1a8418e49b983ee 0x26a41b7810f1377)) (q (w 0x26fe41f883d137b 0x26ee4d4836f1375 0x1be23abc75704b1 0x1a7c36f49c18726) (w 0x1a742db49c389d2 0x1e4e3c98438938b 0x99a4e3c37f04cd 0x20341c1c38b0706)))))) (q (q (q (q (q (w 0x1a7c37149c990f6 0x1be24e6c4e71397 0x252c18f49cf8ab2 0x274e13f832893a3) (w 0x267a4eac10f063d 0x28c144499f821e 0x276604e819893af 0x1c1638387050019)) (q (w 0x1602383c53b09d1 0xe8437949db8a76 0x265e317899693bb 0x277e0e581cf13a9) (w 0xd724f0c5590b01 0x3e40ab49e38616 0x279e085815c93cb 0x1b8a4f4c0a301a9))) (q (q (w 0x27b618e89eb8d42 0x3424f7c2fb0671 0x44c18e49f1810e 0x3e427449f386f2) (w 0x27de31986de93eb 0x27e631d83770dc1 0x1be21c6c3570719 0x5ca4fdc6d3074a)) (q (w 0x4c427c49fd8132 0x280616483b693ff 0x13ca501c3791019 0xe144e34a058d3e) (w 0x281e13f838e938f 0xeda504c0f509bd 0x1a942dc4a0b86ea 0x118c3464a0d863e)))) (q (q (q (w 0xaa405e4a0f8d26 0x226450486be9423 0x2826317844b0c5a 0x271a509c6a30bb1) (w 0x28561e483c505b2 0xf141e582e50739 0x28662a384e8942f 0x53a50dc5a70bd9)) (q (w 0x66250ec011001e 0x199c1334a1f8146 0xa9413d82f69443 0x99a511c3c9078a) (w 0xf241e2827b0702 0x136c2b58504944b 0x52c26e8508944f 0xf2c13c83249453))) (q (q (w 0x1a442f286949457 0xe842b886f4945b 0xe041c48266945f 0x1dfe3e4877e9463) (w 0x19419d4a338f36 0x74c1924a3580c6 0x28e62d385ea946f 0xce451dc2a7043d)) (q (w 0x5c251ec6bd1292 0x28d451d4a3f80b2 0x524284833b0672 0x5cc019832a9477) (w 0xe7c5184a41824a 0x2632521c3c90796 0xb9c16d82671462 0x51410f4a459486))))) (q (q (q (q (w 0x291e19b8339053e 0x1b824b3c08f12cd 0x179419b4a498c66 0x5b22f2c3a10de6) (w 0x281a525c1710062 0x281e195832906a6 0xf22526c1230649 0x4c419c4a4f853e)) (q (w 0x271c17283ca94a3 0x70c50a83a3073a 0xe7c173826694a7 0x29561e283cb0736) (w 0x109252bc21b066d 0xe8419b4a5987be 0x29762b8850494b7 0x28ba52fc5e70df1))) (q (q (w 0x1bfc1e24a2f8dfe 0x298e2a388f094c3 0x24d2532c30514b5 0x1bfc1e549358542) (w 0x29a602d85ec94cf 0xcaa535c6c511b1 0x1bca536c6ad0d76 0xe741e48a6f854a)) (q (w 0x1854262869294e3 0x1c5638a800c94e7 0x271a53ac5710a15 0x293c19b4a7785b6) (w 0x1aac4ee4a4f873e 0x181c30288c893bb 0x29ee10e833a94f3 0xf2c1e4839f138d)))) (q (q (q (w 0x25061d3894094fb 0x29fe36081f90655 0xcda540c64f0de5 0xa9c19d4a838556) (w 0x176a542c305065e 0x101c2154a878b46 0x274e4e9832a9513 0x28da545c5710a0d)) (q (w 0x193c37c4a3786be 0x1f9a547c393151b 0xcf2548c2cb0592 0x25041974a93853e) (w 0x2a5e2d185de952b 0x1bca54cc3a1065d 0xb344554a9b932e 0x44c50c4a9d8fb6))) (q (q (w 0x96c1308390953f 0x2a8635b86f28723 0xf22551c5a70bd1 0x21f2549c39f1526) (w 0x2802552c7d5059a 0x198c4cb4aa786ea 0x206a554c6f70dea 0xe4c37a4aab86ea)) (q (w 0x10e44bc8780955b 0x18e4557c3e712f3 0x29dc52a4ab18c66 0x28644104a5594fa) (w 0xe414081fc94ef 0x284602f8a1094fb 0x19aa206c3d90819 0xf6c26f466b8c56))))))) (q (q (q (q (q (q (w 0xfc61eb83f089bf 0x23ca27dc3d709f5 0x18a432548f38a1e 0x1936314864c8c97) (w 0x1902472c12311c9 0x73410546418c42 0x8360e6820c8417 0xf9a181c1cf0605)) (q (w 0xf441fd43e7879e 0xff61e883fc87f7 0x195a0f1c1cb03c5 0xf3c1f246578c46) (w 0x1966311865887cb 0x7922d2c6250b49 0x72c0f341e58396 0x1ca6287872883cf))) (q (q (w 0x23524a6c0851299 0x97c4c748d58d8e 0x25de3148976931f 0x24ea529c6ff14a5) (w 0x15042c0493b87b2 0x2ac63108ab09567 0x32389c7130019 0x1c3c00647098e12)) (q (w 0x1c3e3a98258801b 0x9623a9c75504b1 0x1da418142598eb2 0x1d663b583028eab) (w 0xc0a3b4c76d0605 0x1e3c21c43038ece 0x1dae3c884388ecf 0x10e23b6c7950871)))) (q (q (q (w 0x1eac2d244398f2e 0x1e463d785a48f1f 0x16923cac7a90b49 0x1e9c2d247978f5a) (w 0x1c963e387248b4b 0x1c3a3d3c7c70f75 0x1f1c181470f8f8e 0x1d9e3e387668607)) (q (w 0x1cfa2d2c7c70b49 0x1f243b8473f8f92 0x1ea63e487b28ee3 0x1d4a384c7c90e11) (w 0x1f243b547538f92 0x1e563e487948ed7 0x1cba38ec7c50e39 0x1f143a0472f8f8a))) (q (q (w 0x1d2e3e2874a8e83 0x1e223c0c7c50f01 0x1f143aa47898f8a 0x1e3e3e2878e8eab) (w 0x1e2a3a1c7bf0e85 0x1efc006478b8f7e 0x9663df8258801b 0x1caa390c7a30e41)) (q (w 0x1e8c399472b8f46 0x1ce63d187388e67 0x1e7a3c1c7a30f05 0x1e8c389479f8f46) (w 0x1db63d1876c8e27 0x1cea3a3c77b0e8d 0x1dec3a8473b8ef6 0x1dd63bd87748ea3))))) (q (q (q (q (w 0x6a391c77b0e45 0x110c00d477b9132 0xf6e1ed801a8887 0x6a1ebc3d70035) (w 0x225c00d47a39056 0xf361e6801a8f57 0x6a1ecc3d90035 0x10f400d43dd87ba)) (q (w 0x1126224801a887b 0x6a3d6c8430035 0x220400d47af911a 0x1eee436801a8f67) (w 0x6a3dfc89d0035 0x224400d47c5910a 0x1f263fa801a8f8f 0x6a3fac8890035))) (q (q (w 0x1f6400d482b90b2 0x6e408801a8fb3 0x113200cc0190899 0x5c22640138026) (w 0x11360e88790802f 0x16923c8c1d10f2d 0x7443ca45a583a2 0x1e3e0e8878e8f2b)) (q (w 0x2ac23cbc9af0679 0x76c5064811879e 0x5140a087ba9087 0x1b9c31885cc90b3) (w 0x22060ed85bc90db 0x22160ed892d0635 0x222617f82fd12e5 0x2236191831d03b2)))) (q (q (q (w 0x185426283ed0859 0x5140a083d69123 0x190c25f868a912f 0x15b42b980169133) (w 0x91413c8200913b 0x24b610b8613129a 0x1b4c4e9838f0651 0xc2419549af8d6e)) (q (w 0x250419c4a0d83e2 0x2ad61b683b69563 0x2ade262861b0855 0x18841378459123d) (w 0x1db255cc5b90b76 0xed255dc5670aca 0xf642144abd859e 0x225e0a08145112e))) (q (q (w 0x2afe434860110c1 0x22aa4d7c6ab135d 0x233a560c8a30c02 0x202a561c5f70c02) (w 0xf6a562c36f06ea 0x1652563c9490426 0x24d2564c573096a 0x91c1228337074a)) (q (w 0x85432d86110b9e 0x5140a087ac9597 0x5140a0882a959b 0x2b4610a85ea959f) (w 0x1d41194ad38cb6 0x76c18d4ad5859a 0x2b661d183c895af 0x2b6e52486a115ad)))))) (q (q (q (q (q (w 0xf9256ec03d064d 0x29f40cc4adf8efa 0x1a7436f4ae1864a 0x134c4b84ae38b72) (w 0x12842c24ae589aa 0xc940e985ba95cf 0x13b427380f90d46 0x252e4a5831c95d3)) (q (w 0x25ce103820912e5 0x2bae0e982030459 0x2bb617282d904cd 0x2bbe24d84a10871) (w 0x572578c11f0f65 0x15742c04af3820a 0xfc23283f095eb 0x2be616583b695ef))) (q (q (w 0x2bee31086230cf5 0x2bf60e681cb0459 0x1c5257fc10909d1 0x56c08680ff026e) (w 0x8341164b0182ba 0x3fc09981569607 0x1cc0378715160b 0x14b457a4b019602)) (q (w 0x2c1c5808aee960f 0x2c2629b8ae69603 0xf92585c00d0e61 0x2c362db85b903ba) (w 0x239a587c371076d 0x3ec3894b1187fe 0x5c00c87ba9627 0x22c06c4b158026)))) (q (q (q (w 0xf8c0164b17813a 0xb60ee8073021a 0x2c66037813702b5 0x1aa258dc1311531) (w 0x16e44194b1d89c2 0x2bba58fc1cb03a2 0x18cc2db4b21960e 0xf3c1ea888b1647)) (q (w 0x2c9e29c8584964b 0x2ca631086270dc1 0x1c3c595c76f06f9 0x1d745774b2d868e) (w 0x1b7c2c286cb068e 0xe841e04b2f8dce 0x18cc29c8ae29663 0x161433b86de9667))) (q (q (w 0x1c2c3ab85390d9a 0x55c039806f01fe 0x2c6c16182b902b6 0x2ccc4194b35964a) (w 0x181c59a8b378396 0x189c29c86de966b 0x2b8a59acb350c42 0x56c40982290a82)) (q (w 0x2a645988131036e 0x2cd44518a9d0c66 0x2cd615986070cda 0x14e42c286770dcd) (w 0x256c4094b3986be 0xd7c1c38b391146 0x2c842c2495b966a 0x2cd62b185829643))))) (q (q (q (q (w 0x18cc5974b3995de 0x209c43c886f0a72 0xae4161895b10ea 0x256e3038b250596) (w 0x1b2c1a387671655 0x1b9c36f849b0942 0x2ccc31981d70cfe 0x1be259dc53915f6)) (q (w 0x2cfe2ac8b3d8742 0x10e433e84830b05 0x2c025a0cafb15de 0x2c9429c858515fa) (w 0x181c4ad8b0195f6 0x1b2c4bc8b0c9687 0x94c32c49798d3a 0x80c11681d706fa))) (q (q (w 0x168c45284030be2 0x1df43de8b0d0b42 0x2bbc3b3876b0eea 0x292436f852f0a82) (w 0x126c250864f12f2 0x228c319867f0cf6 0x2c9418883a91686 0x2d0e303895b15f6)) (q (w 0x19ec1da829b165d 0x2ccc3198b3b03ae 0x2d0259dc53915f6 0xa6c3ae8b2f0a5e) (w 0x19ec1b283730942 0x18cc1db83b50cfe 0x2d0c58088a310de 0x2c944ad8afd15f6)))) (q (q (q (w 0x189c596495b8c0e 0x1b7a580c6e70dbe 0x2cbe5978b2d8c4e 0x19de59786770b09) (w 0x8cc2de807307c9 0xa6c1da837c965f 0x2cbc0eb865904a6 0x1df43de8b0d0b46)) (q (w 0x2d043b3876b0eea 0x292436f852f0a82 0x19ec24d84a112f2 0x25e657d86330cfe) (w 0xda45a0c6cd0dc5 0x2d1629c889e9687 0x20bc15c82c30cee 0x13a40848b3a8cef))) (q (q (w 0x25e429c86df0d3e 0x20bc45786330cee 0x181c1888b2512b6 0xf4c1e784e68cef) (w 0x25e6327869092b7 0x2cee583813712e1 0x8ba5a3c3050659 0x2d26037815b009e)) (q (w 0x2d2e3cd8b070ed5 0x12b25a6cb1b02b5 0x1c3c3af4b4b9696 0xa42de4b4f85a6) (w 0x2d4e3b3879896a3 0x234444d8b55895a 0x1dac1ea8b0c96af 0x2c36256879b0efe)))))))) (q (q (q (q (q (q (q (w 0xa41f287150f09 0xc141944b59879e 0x2d76014815c96b7 0x16e25afc2c910dd) (w 0x1d543ab4b618c4a 0xe1455447558692 0x2d8e37e83a10786 0x2cb25b2c6a50bbd)) (q (w 0x168c3544b2d8c42 0x7340e5822e96cf 0x2dae13686e696d3 0xf8438b4b6d8c7e) (w 0x2cb45a54b6f8c7a 0x2dbc4ad858508ee 0x2dce3cf84ac96e3 0x2cea5bac3651681))) (q (q (w 0x56c5b4802d01fe 0x2dc403a80c302ba 0x11dc596895b16de 0x18f4256402d8b0a) (w 0x1d94366879f0dbe 0x2db459682d3169e 0x1a42061c58508ee 0x1bf444786310cb6)) (q (w 0x226c43585dd0b6e 0x17761e883cf07aa 0x11dc596855d16a9 0x2cee2c284990bba) (w 0x18f422889c50dbd 0xa4c1468b3a96e3 0x16145b882b30186 0xf943c187648187)))) (q (q (q (w 0x74412885bb05a6 0x2db406180050396 0x1d6a061c58516e2 0x2dc423b8b2d16e6) (w 0x12b23b2cb750b0a 0x16ec1f28a339466 0x1d9400281cb03a2 0x11dc5b680c3056a)) (q (w 0x462061c58516e2 0x2a645af4b0b9616 0x30c03a815b0262 0x30e2c08677005a) (w 0x2a1a59dc0510bbd 0x5725afc293051a 0x16e25b6c073021a 0xf845724b738b46))) (q (q (w 0x2dde4ad84e909da 0x11f45bcc4830bb1 0x2d760398b5c96f7 0x2cea5bec3a10785) (w 0x11441f24b3b809e 0x2e0632d869296ff 0x6b25c1c5a30b6d 0x7745a84b8582f6)) (q (w 0x6bc23d80b696a3 0x1d8c169824d0732 0xe620d7c7770e4e 0x1d7c3bc82d3049a) (w 0x11ec05b87250e22 0x1c2c06f81ab0352 0x56c0ab8073035e 0x80c11741af9632))))) (q (q (q (q (w 0x1c9609b8b0a8e23 0x1bda5c3c45d0b6d 0x13243474b898cb6 0x17a25c6c60f1717) (w 0x196c3078b8f8806 0x1b0c2d18b3a9723 0xec41a281ac9727 0x2c643858757072a)) (q (w 0x2a5e3618a96972b 0x16f25cbc1331729 0x1df416983e50c7e 0x18845b043e58ebe) (w 0x18fc13686e096c3 0x1b5c2d686a89733 0x2e764e286e09737 0x56c0ae80dd0e49))) (q (q (w 0x20b4188822903ba 0x1c9629c854110fe 0x160a5cfc0dd1615 0x158c5ca8ba188f6) (w 0xf5a5cac7150872 0x4cc5ca4ba38082 0x20b443f852f0a7a 0x2e565a48b610a72)) (q (w 0xec43a483950ea5 0x16f42d186dd041a 0x1cc5ae822f0b76 0x14e44168b9516c2) (w 0xe541d84b959692 0x11ec0d44ba586ca 0x2e9448f85630b06 0x1cc58580df0353)))) (q (q (q (w 0xc445ca815b02ae 0x20b443f852f0a7a 0x2d245b085390a82 0x30c39282b5057e) (w 0x2e161488b84972b 0xf942b18253051e 0x1c5438287370872 0x2d844168133001a)) (q (w 0xb4c3a587628e6f 0xa342d1826f041a 0x2d7411785bb0b7a 0x31a39bc73700e6) (w 0x1d243b5849d0166 0x2d742dd85a3041a 0x57406e8b0b004a 0x1cdc03a82b7045e))) (q (q (w 0x965b0882d0622 0x1d9c2b181af0b05 0x1d40398b6107ca 0xa440d340b382b6) (w 0x2c2c06f80b3051e 0x940ad815700e6 0x9641683111692 0x2e62059c3871025)) (q (w 0x920d7c63f12f6 0x150443f8725172a 0x30c29c853d0a5e 0x14e445140258cee) (w 0x9c11740c3804a 0x3fc07384e887cb 0x1d040f38b4881cf 0x2dd43ad87570e26)))))) (q (q (q (q (q (w 0x231418880e70e4b 0x1cde5b6888b1066 0x1cdc0ab80ff0e49 0x222c41988c50622) (w 0x228c5b682bf056a 0x6400b87ae8e4b 0x2d8c43a47378026 0x9bc5b54b498ab2)) (q (w 0xacc5a4858096bb 0x9406187251192 0x7745cb40258cee 0x6942c1847b165e) (w 0x2bf448f870f0efa 0x30e1db83b50682 0x1bd437c865b0e05 0xed41cb80c2834b))) (q (q (w 0x37c1cb81a88187 0x55c039806f1616 0x2bf418880c302b6 0x229c1db8373076a) (w 0x14f429785410dba 0x1cc11940c3876e 0x21fc06141a983ba 0x11ee3618a868187)) (q (w 0x30a392c3970769 0x2e7a061c0250a72 0x8c40ad815d009e 0x2cc1924b2f95fa) (w 0x55c11680f903a6 0xcbc19b81310406 0x150443783a1060a 0x17ba059c0c3004a)))) (q (q (q (w 0x1bf41e340c38cb6 0x2ce29c80b29693 0x2bf41cb83730ec9 0x1d42c083b5076e) (w 0x21bc0d4887f165e 0x2cc01286770622 0x2cbe505886e8ecb 0x1d9258ac87b1629)) (q (w 0x1e723b2c025165e 0x2ddc25680ff0e16 0x2cbe4ad806f00ea 0x2dae22884550e2d) (w 0x139c28f85b50dbd 0x13c3858ae50f26 0x56c119823101ce 0x256c5b68b2d165e))) (q (q (w 0x16045b580e788ee 0x28ca597cafd0b0a 0x1772519cb7f08a2 0xbc437e822512f2) (w 0x1dac1ea87d70b76 0x2c345ab879b0c62 0x126403a8a33095a 0x2dc42ae8b4d0752)) (q (w 0x160423b81a9165a 0x9433b87650b0a 0x19dc59741a98166 0x960d480b3004a) (w 0xf62059c203067d 0x115446e41a98032 0x2c144b845dd88a2 0x17745b68b071632))))) (q (q (q (q (w 0x14e42c2858108ee 0x228c4458833118a 0x1db43db86408ecb 0x96012876492f3) (w 0x1d9637c83350a19 0x1564519c5390b01 0x1acc35c8765161b 0x228c061865b0bd2)) (q (w 0x230c2018a790be6 0x9601286050bfe 0x17aa3b2c6cb0dc5 0x1d6a597c60f0cb6) (w 0x17aa5a6c2b5057e 0x227a5cac65f0436 0x2d143028581005a 0xb9c554402d915e))) (q (q (w 0x2e5e37e83a116c6 0x2dc401680e7113d 0x181441785810b0a 0x1f12016c8af168a) (w 0x22d400c8013002e 0x9433b802c81cf 0xb605e80d2804b 0x196c28686b90bd1)) (q (w 0x1be233bc60f0806 0x17a419a8b458d66 0x100c32d80c30cee 0x10140a685089733) (w 0x2e9e0c28520973f 0x2aa25d4c4d309cd 0x2a6a5d5c6fd073a 0x1bf417382db073a)))) (q (q (q (w 0x2e663078b98975b 0x2eb4307865b141d 0xfea5d7c6fd0cb6 0x53410f4bb18f1a) (w 0x2c145b6870a9767 0x88c2dd4b199632 0x2ede319867e976b 0x99a251c4a30b09)) (q (w 0x1bc216dc2e705b6 0xcaa5dcc62b0c5e 0x18cc38b4bbb8d6e 0x10140d44bbd8a72) (w 0x5c3df41a987fe 0x16125dfc8d30032 0xfac2164bc195de 0x2f1636586de9787))) (q (q (w 0x142a5e3c373076d 0xfc42144bc98806 0xd42114bcb9266 0xfc421140358856) (w 0x2f3e2808a3c979b 0x19aa56ecadd0651 0x12f42124bd1855e 0x142a5e9c08b07d6)) (q (w 0xf6a5eac405029a 0xfc42124bd789ba 0x2f6e330899497b3 0x1bca5eec0a50331) (w 0x27845d54bdf8cc6 0x78a5f0c3c3070a 0x14e44224be38e8e 0x1c9615d872497cb))))))) (q (q (q (q (q (q (w 0xed25f3c1091431 0x18f42db4be996be 0x2fb64ad887e97d7 0x160a5f7c0df02f5) (w 0x14c1fd4b7b96f6 0xf9c3c187b697e3 0x9d40148bf38c82 0x11445f54bf589d2)) (q (w 0x18f41f088dc97d7 0x11e423a85d88c7b 0x91a5bdcb7b11bb 0xe9c19b4bf78566) (w 0x3525fdc20f17f3 0x1a3a017c0d7005e 0xb141db4bfd8cb6 0x3006107833697ff))) (q (q (w 0x1b9a601c3751025 0x15044094c058c62 0x8540614c078a72 0x1412604c61b0806) (w 0x9cc0f14c0b8aea 0x196c30785e8981b 0x2b4e3088ad2981f 0x30461f1810d09d9)) (q (w 0x1a7437c864f0bb5 0x304e36186e30d92 0x60260ac36f0dc1 0x10fc2a94c1781e2) (w 0x17405e45538aae 0x4940b94557892a 0xe145154c19811e 0x13ca515c6ff073a)))) (q (q (q (w 0x18cc5ce4c1b8ab2 0xe845498a24983b 0x196c5d64a258dfe 0x29a602c8a68983f) (w 0x3072610c6430d29 0x5242834c2386de 0x1b142b084f6984b 0x212c3008852984f)) (q (w 0xaac2f3821e9853 0x25242844c2b80ca 0x29c45184c2d8292 0x15842c04a718712) (w 0x30c62538584985f 0x30ce18289d31529 0x2bba61ac55913b5 0x78c2c28b070e8e))) (q (q (w 0x15845354c3787c6 0x1042e081fc9873 0x5b402b817283fb 0x30ee53685ca8b83) (w 0x109a61ec6c509ed 0x1df41f34c3f8932 0x4c45354c418e0a 0x31161d083389887)) (q (w 0x160a623c5610afd 0xabc5414c498ac2 0x312e08f87ac9507 0x19aa626c6c711b1) (w 0x2a8452d4c4f8926 0x87a628c21b0cce 0x43c2744c5380c2 0x315e2d18b2298ab))))) (q (q (q (q (w 0x1bdc37a8a83132d 0x74c5714c599282 0x317614f821e98b7 0x26e262fc4c50d29) (w 0x49c53f4c618716 0x168c2fa85b898c7 0x312e0938c4a98cb 0x319e297855b0b01)) (q (w 0x31a61b98b5d076d 0x143c635c4c50b39 0x146c28e84e898db 0xf4c08784ea8a3b) (w 0xd6c49a4c6f879e 0x2b6a638c3cb078a 0x4240ab4c7386de 0x31de29c895a98eb))) (q (q (w 0x13b263cc10702ad 0x1bda63dc1090a76 0x143c2ca4c7d8cc6 0x17dc2db4c7f898a) (w 0x320e265859a9903 0x1994642c4010bd1 0x322632d86f0990f 0x13e2645c0a911d9)) (q (w 0x17aa646c3d307a2 0x15cc37b4c8f846a 0xdb418e4c918cc2 0x256a64ac1131927) (w 0x283264bc87f0a56 0x2640b74a0d8d82 0x31c663883249933 0x21fa64dc1f10649)))) (q (q (q (w 0x2f3264ec0f909d6 0x1d040f24bcd806a 0x32860e083c4993f 0x1762651c2c90769) (w 0x18c2834ca58c9e 0x1842844ca78a0a 0x1bc45e886f49953 0x32ae25c859697a3)) (q (w 0x32b625c83e90849 0x24da657c3871935 0x1d40ae4cb181f2 0x5a65ac1091967) (w 0x1652489c8f31226 0x23c4484cb78ae2 0x101465689129973 0x5aa489c083028e))) (q (q (w 0xa1c3254cad81f2 0x32f62d385ca9977 0x32fe24384890ded 0x266a660c4030bdd) (w 0xb2c33e499b86e6 0x33161b7831a9987 0x5b2663c4dd1219 0x12c43494cc98246)) (q (w 0xf3c1e98c9c9997 0x33360e985c8993b 0x3202667c53909cd 0x141a640c3d5079e) (w 0xcfa668c4db0aea 0x80c1184cd38726 0x335e26d850699ab 0x10b266cc30d0675)))))) (q (q (q (q (q (w 0x15842794cdb898a 0x1b141e983d119bb 0x33861b783b099bf 0x8541224ce38726) (w 0x339e041817099cb 0x1b1427c4ce9828a 0xf4409881491106 0x1b146464ceb87a6)) (q (w 0x33b663b887e991b 0x195a677c2cb1331 0xe8419e4cf18532 0x33d604c842c99e7) (w 0x2a2a67bc2150675 0x16c6164cf989ba 0x31dc4434cfb80b2 0xc14360832a99fb))) (q (q (w 0x7c408e832a99ff 0x2640b84d018d82 0x203c553886a9a07 0x6d40e088410fae) (w 0x5bc0b68099012a 0x33b44438515193a 0xd7c1db4c9d99d6 0x33b614081fa99d7)) (q (w 0x220c682c13909f1 0x32743f983d307a2 0x34260f88cfe9a0f 0x341c67ec50f19f9) (w 0x5f41ae4d0790fe 0x33f667e887e82fb 0x912685c387101d 0x220a686c6130122)))) (q (q (q (w 0x33f668386c519fa 0xfc2683cce30df1 0x343e211803508ce 0x1bec21d84b517b5) (w 0x4c00c87b297b7 0x1eca688c8a9002e 0x2f5a689c11d024a 0x2f5e28585070816)) (q (w 0x34562a780a50325 0x345e0f88307064d 0x13e248bc2d5122d 0x16c2064d1989a2) (w 0x346e211842d091e 0x347622e851b0871 0x82a020c04103f5 0x347e2ec85df0532))) (q (q (w 0x1c52690c5a71209 0x2732691c103022a 0x643e44d258a72 0x349e4018013002e) (w 0x2efa694c10f1155 0xc725dfc8d30026 0x136c60548899112 0x34ae09289d29817)) (q (w 0x1344362813909ed 0x34be04a81689a5b 0x34c60a485110a15 0x3482324c6490b99) (w 0x9cc3734d218c1a 0xac424b866a9a67 0xddc699831a9a6b 0x34e635b8a4e9a6f))))) (q (q (q (q (w 0x1bfc1e28a3114e2 0x11d41fe4a718742 0x72c0e78cc49a77 0xca407587a29a7b) (w 0x35060928a7e9a7f 0xc140a281410f46 0x351613d823e9a87 0x14226a3c39f1801)) (q (w 0x5344914d498292 0x35361ba83b09a97 0x925f0c6fd17c1 0x1bec418851709de) (w 0x193c1f984250d22 0x1b0c2ed85df07be 0x2c7c41a85bb0c62 0x185430784c91066))) (q (q (w 0xb24034883b0f9e 0x2bf411782b30596 0x7440e581cd02a2 0x1e9c38c4d4f8be6) (w 0xb2423f80770cae 0x8bc2ed85df0f4f 0x183c41a86c315fa 0x2400281cd0cda)) (q (w 0x17cc12881d10396 0x20ec1658afc9aa3 0x353e2f98d4f1aa2 0x2c7a6a8c5711a61) (w 0x186c419883b0c66 0x17cc6a788230c32 0x354e10987a29a9f 0x3424680833b024a)))) (q (q (q (w 0xc9a6aac3051a86 0x20e41078237138e 0xc146a7882714b6 0x35661af8b309aaf) (w 0x1f3c5298b271061 0x2bf42ed82cd0ce6 0x182c41d88350d86 0x1b046ab88230c2a)) (q (w 0x17cc0e88839039a 0x19ce6a78827105a 0x20c269fcadd1a7d 0x31d43f581c10b02) (w 0x2d8c37e8a550ab2 0x86c14f85470c3a 0x20e41c389c7100e 0x4c41828a5b105a))) (q (q (w 0x19cc6a788271532 0x20c437f8ca096c7 0xe840a4882f1872 0x87a650ca990262) (w 0x355e52d870d0bca 0x1bf44188b371075 0x1aac6ab8d5b8dfe 0x20b42f98b631a7e)) (q (w 0x2a641828a5b00c2 0x2d8e3398d4f104e 0x8ec4e38d5b0785 0x296c3398b63041e) (w 0x20b46a788270742 0x19ce2f983051072 0x1e8a5b1c92f0671 0x304a6a7c1450282))))))))) (q (q (q (q (q (q (q (q (w 0x201c2a38a6b0ab2 0xcd410785f70706 0x3394122835f106a 0x7bc046882d064a) (w 0x5246a7882f024a 0x19cc41c81cd0262 0x9226a7cd551066 0xd4c1c7827b0132)) (q (w 0x20e419289c70706 0x353c1978a850ce6 0x35540f48a949aab 0x1e8a6aacd4f1072) (w 0x35546abc11d024a 0xc146a7833b0426 0x355654c88269a9f 0x356e40383931a9a))) (q (q (w 0x356a6aec32f023e 0x84c6ae87a3024e 0x26ac182833b065e 0x356e07c8d4f0fd6) (w 0x20b26aec10914c5 0xe0c40381570212 0x353c3f581391072 0x3586078814e9abf)) (q (w 0x358e19b835d0426 0x7a454a894104ce 0x357c19483250d56 0x13bc6ad83051072) (w 0x2fee1828bfb1a9e 0xa843d181ef0481 0x83c54283370296 0x357e1828d4b0ce6)))) (q (q (q (w 0xe0c0ab8109100d 0x1e8c0f7882d064a 0x1fac41c81310296 0x357c1828d4b1a9e) (w 0x353e6ad8bfb105e 0xc946a68383100d 0x356c41c81ef1acb 0x353c19783931abe)) (q (w 0x35926b3cbfb105e 0x3dc1ad826703d2 0xe4c6b387a309ba 0x352c6af8d4f065e) (w 0xc1441c8bfb105e 0x3c46a940f79ab6 0xe6c1ae832f066e 0x1aac0f781e904ce))) (q (q (w 0x20e44e38329064a 0x3dc4138d5b060a 0xc1407b88271a8e 0x20bc535882c81ef) (w 0xd6e54281310292 0x158437b86ff1061 0xe9c541835b0ab2 0x2a140a4882f060a)) (q (w 0x177c16587a686b7 0x209c57e822f0bb6 0x2400281cd06b6 0x1b1412881d10396) (w 0xe9c19b821b106a 0x20bc6a188330c0a 0x208c54287eb0292 0x13da002c30501ee))))) (q (q (q (q (w 0x1b1437c80098ab2 0x20ec264842c84a3 0x1d416583df0f9e 0x56c57e85bb00d2) (w 0xd6e30281d10396 0x20ec3d3c4c50d1d 0x20d45b986310c66 0xe7c19b821b053e)) (q (w 0x72c287835b104e 0x18140988a830ce6 0x29fc01288311066 0x20bc0a6814b0f46) (w 0x3dc4118305150a 0x86c51c435b800a 0x35c0c7838e9473 0xb2c41d84c901a6))) (q (q (w 0xacc130825b104e 0x1d43e7806915fa 0x140e581cd045e 0xc1419480f71046) (w 0x2f84338883a831f 0x294c41885410dce 0xe1c40382b31072 0xc14194835f031e)) (q (w 0x8bc03a87cf15fa 0x208c0e885db0396 0x1b140e6800501ee 0x1615482a706b6) (w 0x1aac41684d104a1 0xc1454182a7000a 0x20d41ad8a850262 0x161828bf90436)))) (q (q (q (w 0x181441a8a391065 0xc1454180050bfe 0x1607b88230ce6 0x1faa0c7c21b17f1) (w 0x8643d1812502ae 0xc1407c83a7066e 0x1454280eb0262 0x10ac37d8516800b)) (q (w 0x20ec3e784c90d26 0xb2403483f30c9e 0x177c2ed82b30596 0x72c0e68afd045e) (w 0xa9e36284ef03a2 0xd6e3628b91105d 0x20cc338c5a71721 0x20ec2ff88350c0a))) (q (q (w 0x13444164be18c0e 0x7440e786c90d52 0x169c303883b06b6 0x17fc41a86051066) (w 0x20c25fcc0f71046 0x156447586fb0ac2 0x2fe435f84cf09e6 0xd6c32d85e907e6)) (q (w 0x20ec2ff88350b4e 0x1b045f0882f0c0e 0x3dc41186051066 0x35a1adc3050ce6) (w 0x2d525f0c4cb037e 0x13b42c284d308a2 0x2f84418853b09d2 0xb2c164883b0f9e)))))) (q (q (q (q (q (w 0x176c23f8a99104e 0x201c41a86c30bbe 0x48c10e805f105a 0x20a40e880f91aae) (w 0x1a457e82b3106e 0xd6c0e581cd045e 0xc1419d80f71046 0x209c6a6880680bf)) (q (w 0x3552414c1bd0362 0x5a441487cf0592 0x2bf4197839300be 0x72c0e6822f00d2) (w 0x17e07b882306b6 0x7342ed864f1715 0x3124418482983a2 0x1a3434786fb0932))) (q (q (w 0x1f3c41488350cb6 0xacc16582c91076 0x328441648298d8a 0x18c44148827138e) (w 0x524419882f0b72 0x72c41c805f1a86 0x2bf4002867303a2 0x17e07b882306b6)) (q (w 0x1b0441d8b371059 0xf0c4188d3f0dfa 0x296c1d08a5300c2 0x1f3c57e82b3060a) (w 0x8bc02f87eb00ea 0x208c1ad81cb039a 0x1441c89c701ee 0x20d42648bfc9053)))) (q (q (q (w 0x209c16582a71076 0xacc3398829106f 0x1fac03a87cf15fa 0x72c0e6822f00be) (w 0x294e07b882306b6 0x2bf41598673106d 0x17c3f580750f9e 0xd6c0e581cd045e)) (q (w 0x294c54c80f71046 0x20a64148a98906f 0x133c529c9970d7d 0x13cc2ac89fa966f) (w 0x196c2f483f3166e 0x1b0432285a704ce 0xa9c41d8835163e 0x18c441488270596))) (q (q (w 0xc1441c86c5106e 0x17c57e80050ce6 0xa9e07b882306b6 0xcbc414cbb3066d) (w 0x20e432289410ce2 0x20bc07b8005060a 0xd6c3188b1f054e 0xcbc0a687a2906f)) (q (w 0x99c35f839b09ba 0x26cc56e82830b7e 0x20ec1658827138e 0x1b2458f86c1106e) (w 0x2bf400283051072 0x20bc07b882306b6 0x34fa2dfc631054e 0x99c1cd832f029a))))) (q (q (q (q (w 0xc144d98283106f 0x27ee0028839138e 0x6a259bc6c1163d 0x224421585970ad6) (w 0x14e4418850f0372 0x14ac1ba8807105a 0x2c7c32186df0dc2 0x209c165883b0992)) (q (w 0x18c42df8b3713f6 0x1a457e86731072 0x17c3f580750f9e 0xd6c0e581cd045e) (w 0xa9c41780f71046 0x20d436185da8b7f 0x1324347864f0ce2 0x73441382cb1076))) (q (q (w 0x20da4fdc2b303a2 0x27ec4e389b303ee 0x19cc18288390d82 0xd6c00280f71046) (w 0x131c287842c800b 0x942dd883107be 0x20bc2df80051066 0x1fac03a87cf054e)) (q (w 0x2bf4117806900be 0x19cc0e881cb039a 0x161ad80f71046 0x1e8a02fccfb02e1) (w 0x3de00980170032 0x2e3a153c4990b05 0x7a4120435b8b4e 0x19ce15285ce8b7f)))) (q (q (q (w 0x20de37c86b50a19 0x7440e784d10d51 0x27ee0348c3e83a3 0x1b8258fc53911e1) (w 0x124c00b4b378c82 0x2ece098850c9717 0x2f86360837f1a2d 0x5a24a9c3a112a5)) (q (w 0x20925fcc1450102 0x332a5fdc0051a7a 0x101c2f64bfd8cc2 0x7ac1244ca1842e) (w 0x33ee18583369997 0x20d448b8d17842a 0x20e430385fb1046 0x129c17587ce9a7b))) (q (q (w 0x34f457e867f1046 0x1bf415988311076 0xe841e283c114e2 0x201c0d981d10db2) (w 0xc6c413811306be 0x20e40e78bfb063e 0x20b400288250396 0xde4089832083a3)) (q (w 0x1441281cb039e 0x1f3e1f98d208643 0x744418c9df0fd5 0x7460028825105a) (w 0x277e00289df1049 0x246a4c6c98d122d 0x14544fe491b8a2a 0x2bf604c816893fb))))))) (q (q (q (q (q (q (w 0xc7a69ec78707f9 0x1441281cb039e 0x5aa6a1c0f91a7f 0x121c2cf4d4f8132) (w 0x74636281d09aa7 0x10a26aac53913d9 0x5240b64d5787be 0x3de41c80f69ab7)) (q (w 0x10a2483c5a7120d 0x331a6afc3ed011e 0x136c5c54cc78286 0x29a4486850b1266) (w 0x357c66387a3028e 0x20e42d384030bd2 0x20ba3d1c1d1105e 0x20ca499c1d10292))) (q (q (w 0x20b23d1c6050f46 0x2094419cd3f021e 0x34fe3f58b8b800a 0x24326afc107063d) (w 0x132c2ce490d8a26 0x20cc3f54d65837e 0xce418582da9067 0x20e41d081490792)) (q (w 0x7444178bfb104e 0x201c190882c9acf 0x2fec4138d670366 0xc8600288251066) (w 0x2a4c5218a311319 0xd7c1e548399072 0x181c116831b0566 0x20940e581cf039a)))) (q (q (q (w 0x736190883b000a 0x6cc0e688391045 0x20944f988071266 0x2fec41381cf000a) (w 0x20b400288251062 0x20bc2898832839b 0xc86002882503a2 0x201e0468d4302dd)) (q (w 0x13741908149158e 0x1faa413c1d1105e 0x209e416882713be 0xc3410988070879) (w 0x15dc19c833d01ee 0x52428386ed0aea 0x20bc4138b8b0fd6 0x3de19081cd03a2))) (q (q (w 0x7360dc84c7162d 0x17cc2ff87a31069 0x74607b88230642 0x1a4190893302dd) (w 0x208c18f80f916d2 0x1441281cf01ee 0x34fa002cd3f0396 0x1fca002c00503a2)) (q (w 0xf543c840f7993a 0x73e1ea878e8397 0x16920e8c3d50899 0xf543ca432187aa) (w 0x16962378cba889b 0x331a3c7cc6f01ed 0x1bec56447918a26 0x1e8e2fb8a968f2b))))) (q (q (q (q (w 0x2e4a23dc5f708f5 0x1b0463047eb8bee 0x201e28a8cb88fe7 0x3472411c1b91a29) (w 0x183448348258c42 0x20b62fb8b72904f 0x244a31ec5430c79 0x111c5ed482f8a26)) (q (w 0x20ce007892c9063 0x29c241ac6fd14a9 0x180459148398366 0x241e3628d189077) (w 0x2f1a0d7c26b035d 0x6ec5124913858e 0x4ac008812e925b 0x4be1848d008257))) (q (q (w 0x2eba419c0851065 0x150c5b749338882 0x277e2298b6a931b 0x2dc24f9c3a718a1) (w 0x150c2ee4a2588a6 0x10a401f8bca8bbb 0x17fc30288c294e3 0x14b429b84389527)) (q (w 0x168c0ed85ba8a6f 0x140828b12952f 0x2a5e2fb8a969593 0x2c4e104806f045d) (w 0x320a591c0051881 0x4d427c4b698df6 0x13142cd4b6b89b2 0x1cde463873696df)))) (q (q (q (w 0x2dc62b885111ac9 0x2d625c5c0490415 0x140ae815b01ba 0x2ebe09a84f69727) (w 0x13cc09a83f512e1 0x16da4b8c005189a 0x136c28646358c6a 0x10e429884e69797)) (q (w 0x1438a8b2317b7 0x150c4d684e697f7 0x1c1439681169883 0x9ac0f34c4d800a) (w 0x50c08e816c98a3 0x31be33385ee98c3 0x2922641c1410fe9 0x2acc40a4c9d92f6))) (q (q (w 0x28863158a209973 0x5c00980190fb1 0x354c2cc47d98fca 0x12fc2a7859a9977) (w 0x12bc2b9859a998f 0x345610a8a5a9a03 0x16e02b805b0a15 0x2f62513c403144d)) (q (w 0x13da5ecc00f00fe 0xff268cc1390aca 0xbf44714d1d8f1a 0x130425b801291c7) (w 0x350e09c815a9a7f 0x354e2c184530b01 0x25ca446c0051119 0x1455c4973800a)))))) (q (q (q (q (q (w 0x1c1600287049573 0x1c22006c0050019 0x145724709800a 0x1c56002871495cb) (w 0x1c4a385c0050e15 0x143ad4713800a 0x1d76002875c8eb7 0x1c3a3abc0050ead)) (q (w 0x143a9470f800a 0x96600282588ea7 0x2c025bbc00516ed 0x1448f4b01800a) (w 0x1d560028754923f 0x2d3a5a6c0051699 0x1458c4b4f800a 0x2c2e0028b0a9633))) (q (q (w 0x22225acc00516b1 0x146914889800a 0xd6e305835a800b 0x6aa691c7130eb5) (w 0x247a0d5c0dd01be 0x35a65aa8d67858a 0xcea6b5c0b70359 0x76c4234d6d8b9e)) (q (w 0x6040cb4d6f915e 0x65e008803d0072 0x1e46b8c7050e31 0x1d6c39a8b849ae7) (w 0x82a5c2c7130e16 0x1fd26bac7570e96 0x22fc00c8013002e 0x35e638a84389aef)))) (q (q (q (w 0xc644e54d7b88ea 0xf1a6bec53909da 0x52c2834d7f836e 0x17343fe4d8189ba) (w 0x1aec35886310c66 0x91c01982409b07 0x361e08388129b0b 0xa140cc4d89821e)) (q (w 0x52419c4d8b850e 0x1e842a54d8d8d7a 0x27c067454b8ece 0x55a3d0c08715da) (w 0x4dc3854d8f8272 0x364e289895c9b23 0x1e4a6cac0dd1899 0x261a6cbc55f0ab6))) (q (q (w 0x261e19e8ab1041e 0x36662a3811313d9 0x21426cdc9410df1 0x180430288d305da) (w 0x3c405681909b3b 0x5cc0b6877b012a 0x200c40f89670b82 0x97c07c810f0226)) (q (w 0x13143454d9f8882 0x13a26d0c6290c56 0x103c2e44da38a72 0x18ac2f585e9046a) (w 0x1df2207c62d0c52 0x13945bf82990e1e 0x16f433f867b0046 0x2b8c4c282331086))))) (q (q (q (q (w 0x18cc56d837706ce 0x18242f545bd83b6 0x18ac11e8c8e95b7 0x1942f44c8f8c5a) (w 0x3696316862b0bd6 0x1dea6d3c5711771 0x2b7419486bf01de 0xff26d4c62d0c5e)) (q (w 0x207a6d5c7930f12 0x52419d4dad94c6 0x48c6d688a89b5f 0x3ac0b94dad81f2) (w 0x5143bd4db182e2 0x28a43bd4db38282 0x36de08781589b6b 0x1bca6dcc203066d))) (q (q (w 0x1bf46ddc62b0c5e 0x35f42734dbd8742 0xc643714d7d8a72 0x2abc26986cb09d2) (w 0x15fc250849b1afa 0x35dc29c86f90ab2 0x18ac31786ff1afb 0x187c22584470882)) (q (w 0x8b40ec88d3112a 0x1b046dc88671152 0x17f41d082b30d62 0x231c6de885111a6) (w 0x5c40a3877a9b7f 0x19445d84dc19b62 0x13542ed85df0e2a 0x349c03784eb0d46)))) (q (q (q (w 0x110449b80e71b82 0x1a444a844b088e 0x219a6e0c6c30bfa 0x370407c8d9f064a) (w 0x214420e83ed1152 0x171c2e683df11a6 0x8b411881d30042 0x234c2fe862d0c52)) (q (w 0x5346da4dc190a2 0x22a46cf893701ce 0x219c208841d07da 0x110412f81fd1366) (w 0x7f61ef844b088e 0x171c02083051b71 0x18b4314825f03fa 0x7ea0fec203067a))) (q (q (w 0x1046101825f14ca 0x342532cb530955 0x98c0b98421017a 0x357c40f4db5888e) (w 0x305c6dc819105f6 0xe44338db51a4e 0x1044007803d03f2 0x112c223844104ca)) (q (w 0x17142e68203067a 0x18a4034822503fa 0x349a0fec8510c5a 0x22a46d98d9f02b2) (w 0x26cc433841d07da 0x8cc0e985c70b9a 0x80c19e813103fa 0x11041598dbf1b82)))))))) (q (q (q (q (q (q (q (w 0x18b4314844b088e 0x98c12f82f70742 0x231c6de88d30bfa 0x7f61df83bd10a2) (w 0x7f41dfc3a11b75 0x104631d891e83fb 0x1bfc37c84ef0af1 0x18ac1d0844b088e)) (q (w 0x20a220ec3bf0c5e 0x10740738a99060a 0x98c63281db10ce 0x1bf446986330ba2) (w 0xefc2258441088e 0x7f642881fd0742 0xce220ec3f3187d 0xcda2fec33718a6))) (q (q (w 0x20a6182832f18a6 0x30fe2c285391151 0x36ec37f8d77094e 0x112c22382eb0fb2) (w 0x7f417688d30882 0x26d419b41fd8742 0x8c4119820303b6 0x26d603a82308fb3)) (q (w 0x314e309860f05ed 0x34726afc02510cd 0x241c4544d1d8e2a 0xfcc0988403116a) (w 0x18b431585f1067a 0x367e0fe88cd0742 0x11e440f854716ed 0x1dec33f867b024e)))) (q (q (q (w 0x3e407588a90c66 0x26144338325065e 0x840e9860b0e6e 0x2144118822d00de) (w 0x367c101823b043a 0x234c1de861f0566 0xe840fe88cd0d0e 0x112c69385f3077e)) (q (w 0x29926dac441088e 0x225430f85310a72 0x19fc33d84791386 0x36e645486330c7a) (w 0x18ac3168db50bd5 0x171a6ddc1fd119a 0xbec35889d503a6 0xcbc19c88671b7f))) (q (q (w 0x18a445489070262 0x17a41f98b8f116a 0x36e26e0c62d0c56 0xbc419288d301f2) (w 0x74c0ed87e510ce 0x36743ec822d00ea 0x36ec1018dc10e6e 0xefc1de82b310a2)) (q (w 0x7f44668db50742 0x1104223844b1a4e 0x18ac3168ad0877b 0x23346da83bd0e6f) (w 0x323c2e443bd83fa 0x14e46bb47d98c52 0x139c07c81730382 0x103c3ec83df09d6))))) (q (q (q (q (w 0x23341de88a90132 0x1104223844b03fa 0x171c02085c4881f 0x18b4314825f0083) (w 0x18ac31685ea8fb3 0xce2568c1fd119a 0xfb46d2877b0282 0x231c2e385c90d62)) (q (w 0x80c11681d303b6 0xe8431482b315a2 0x23341de82ed10a2 0x241a568c62d03fa) (w 0x1ac42f483f314a2 0x367446388a90fb2 0xbb45c788b515a2 0x7f446683110742))) (q (q (w 0x22d23ecc62b0c5a 0x22a45c7840f09a2 0x367430388c710a2 0x18ac31681fd119a) (w 0x2b4626888a8881f 0x2e3e0fe87371199 0x4c40a489071169 0x17a445483f30672)) (q (w 0x74c46385c70d62 0x18a4101822d130a 0x17ac315862d10a2 0x1f64469840f171e) (w 0xe84316862b0566 0x103e1de81fd119a 0x13d22dec5f30b79 0x35f445447d9939e)))) (q (q (q (w 0x234c2de822d03b2 0x18bc37986fd0dfe 0x112c22384410c56 0x21442f988950c3e) (w 0x261609081688b7b 0x367c15982030b79 0x103c30983a1081e 0x22a2207c1fd119a)) (q (w 0x5cc28a8d771872 0x97c6298095037a 0x112c223844104c6 0x4940a488b50262) (w 0x7f4466832f1b66 0x103c43383bd0742 0x17a41f987d88b7b 0x4c40a488b50b7a))) (q (q (w 0x18b4315862f065e 0xef40fe88cd0742 0x1dea0fec40f10ce 0x28fa1dec11d024a) (w 0x184c17a440f80c2 0x7f4131825f0c1e 0x1f660a481708b7b 0x132c4e7c6fb0d15)) (q (w 0xbd451fc6290c56 0x98c12f8b8f85e6 0x24bc37c4c3983fa 0x323e56884f298a7) (w 0x35f6316862b0bd1 0xfcc3628561191d 0x48408d83d8991f 0x22d26cec1b102d6)))))) (q (q (q (q (q (w 0x22fc6be8c8f0806 0x24bc3794c399872 0xacc315862f191f 0x97c17a8c390d0e) (w 0x30e60fe887b04c6 0x171a629c62f18a5 0x99413188c71222 0x27026bec62d0c52)) (q (w 0x141a6cfc62b0c5e 0x18ac62949499292 0x30e42de873698a7 0x21ec15989988b7b) (w 0xacc1db4c3983fa 0x1a2433f88d29b4b 0x1a2a344c2b30932 0x36d6314862b1342))) (q (q (w 0x1be2669c13119a5 0x36e6315862f0ae2 0x21ec6ddc2b30769 0x15e437c4dc183fa) (w 0x7bc3bd4dc38726 0x10e409e87149b8b 0x372618283369b8f 0x35f646386c11af9)) (q (w 0xacc358892f066d 0xcea6e5c1fd10f6 0x219c6e583051412 0x9d42dc4a099872) (w 0x37141224dcd84e2 0xcec0a583051a96 0x282461c8867060a 0x5240ad88029b8b)))) (q (q (q (w 0x1a4182833b0262 0x30e44338a091b8a 0x368637d8da09413 0x37161b0836b0eb9) (w 0x10aa6e7c6b1066d 0xbfc4b94dd1812a 0x13ec4334dd385fa 0xfc449b85c7021e)) (q (w 0x18b431484411152 0xdcc48f43f187be 0x37462898dd089f7 0x21ec497c2b3125d) (w 0x5242bc4dd583fa 0x1da6ebc44b088e 0x9c41db4d719ae2 0x376e51988a89bb3))) (q (q (w 0x18bc6ea86f90ab2 0xbd451f88bf0c56 0x97c0fe8a0905e6 0x375c37c4a0984c6) (w 0x15ec315862f067a 0x22a251fcdc10726 0x4c44338157021e 0xe4c19b833d060a)) (q (w 0x28fe51f88031b82 0x37060f187410ead 0x375636585310dbd 0x1e6c3bf876b16fe) (w 0xac22888dd0956 0x187c2dc85b70cfe 0x23342d182b3112a 0x231c3bfc6330b7a))))) (q (q (q (q (w 0x233436185f30c32 0xbe417a80bf0b7a 0x98c12f868711a6 0x1a1e51f8a0903fa) (w 0x207a3cdc3930de5 0xdbc1ba8867149a 0x21ec15983af06be 0x18bc3cd4b7f83fa)) (q (w 0x185417a479b8c56 0x37762ac8d2c9baf 0x18ac31788a90de2 0x32b26efcda7116a) (w 0x134453584e90262 0x359429585591152 0x6fc28a80951236 0x369c45a8ddf1006))) (q (q (w 0x98c12f82f305ea 0x372c4d94cad83fa 0xebc1af836f10ce 0x7f443d879b0566) (w 0x1a1c5048cad047a 0xcf211eca3f117e 0x8e410f46878292 0x194654423980b2)) (q (w 0x28fe37d8cac9413 0x195c654c75d0f85 0xbcc5ec821e995b 0x16a43d183f3156e) (w 0x23340fe844104be 0x16f411e82390406 0x1722179c4c504c6 0x2dfa220c23b046a)))) (q (q (q (w 0xbd40e986fb0f36 0x97c11085ff045a 0x80c0fe82b304c6 0x2dfe2de88cd047a) (w 0x219a5ecc3931b71 0x214411d8d7d1872 0x10aa5bfc23d16fe 0xbe417a84c70476)) (q (w 0x8e40fe825f05e6 0x23343d183f304c6 0xbce11e82030b7a 0xfc25bfcb7f0a2a) (w 0x18a411a844107da 0x98c12f8b8f047a 0x22d45bf880303fa 0x8ec6eb43f18a1e))) (q (q (w 0x8f40fe826304be 0xbd21f8c3f1171f 0x98c12f823b147e 0x1dfa51fc1fd047a) (w 0x368446982f9017e 0xfc446385f7147e 0x2334361826304be 0xbe60fe88bf0b7a)) (q (w 0xbce17c82f3117d 0xf7c087836f1295 0xbd46be844110ce 0x18a4131825f1b42) (w 0x22a411e81fd10f6 0x231c45f8b7f1006 0xbcc4638b8f05e6 0x177c1fb8aae85e7))))))) (q (q (q (q (q (q (w 0x116434e86cb1646 0x1b8c37380290206 0x187c1b789ed1a4a 0x1b0c11e8203112a) (w 0x21ec2d485bd119a 0xbcc454853903fa 0x21444b785c685f3 0x18b43148d7d0d82)) (q (w 0x16a411e82030566 0xfc417c886687e3 0xdbc69242f9971e 0x35f4220886707be) (w 0x2e3c17c85ff10a2 0x233411e86290b52 0x21ec17988a90b7a 0x14e46da42f983fa))) (q (q (w 0xacc33f868911a6 0xbe446385f71152 0x126417985bd119a 0x1106329891e87e3) (w 0xf7c2138499164d 0x22a413182390b76 0x17dc3d183f30b46 0x233417c88c705e6)) (q (w 0x8f411d82030b7a 0x16d41f884268d13 0xfcc131823907be 0x233417c88c70f46) (w 0x8f411d82030b7a 0x8ec29c8ae88477 0x231c17985f71152 0x1a242de88cd05f2)))) (q (q (q (w 0xacc6758c3910ce 0x32b211dc1fd10f6 0xedc1da829b0682 0xbd4116866d03ae) (w 0x98c12f823b10a2 0x2a1c23f82b30c3e 0x21ec2fb87a30d86 0x233417c88c703fa)) (q (w 0x7f611e82030b7a 0x319211dc5391379 0x319211ec63303b6 0x43c4a542f38c66) (w 0x16ec60685b685f3 0x16f629c8c5487e3 0x21ea344c2fd0635 0x923bfc8d31b7a))) (q (q (w 0x78a4b7c8671a86 0x14c45d44a3f8e8a 0x2e3e38787b096ff 0x22fa606c6fb117d) (w 0x30e624c84c5187e 0x18a4315861b0d1e 0x2e4c54b4cad83fa 0x56c3f5823b1727)) (q (w 0x357a4b7c8c712de 0x1604371855b06de 0x1d45aa86cb0a5e 0x168c5128b7b12de) (w 0x12643478615118e 0x18ac36185ff187e 0x7f444a86290c3e 0x1264624496f91a6))))) (q (q (q (q (w 0x183c5c8868f116a 0x18a4315896f119a 0x32b442881fd0c5a 0xf8c2dd496f91a6) (w 0xfe43d14c3f83ba 0x25bc6064cad8412 0x1dfe3bf880311a6 0x18a43158c390d21)) (q (w 0x1dfe3bf88d303fa 0x165a4b7c2990eb9 0x4e446c4c0d898e 0xe4c1da887a9873) (w 0x369c6dc86ff1abf 0x35f64018c39116a 0x22d45178d5f1b71 0x357e3178d7d0d8a))) (q (q (w 0x21ec1dfc6ff077d 0x357c6d0c2cb1afb 0x314a6afc77f10a2 0x36846af8d7d0ab2) (w 0x22fc454877f10a2 0x357e2ac8d9e98a7 0x367e365851b0dbd 0x16042c1852f15dd)) (q (w 0x314e6ed8c529b43 0x36d609a813b0e29 0x21ea6decd5f18a5 0x15646de83b5167a) (w 0x36f6315862f18a6 0x372e36683670dc1 0xb2c43d8b3f18a5 0x18ac31788511b7a)))) (q (q (q (w 0x16d418d4b3f8efe 0x136400f8b0a98a7 0x55c1b783750096 0x4e41db84f509ee) (w 0x1b1461c88951a86 0x7c3854c399006 0x13dc0ab804b09b2 0x2e9409c875709ea)) (q (w 0x1b1444a861f1a86 0x1dfc15e82c71006 0xefc45f4c399872 0x22fa61ccc3910f6) (w 0x2f6661c88b517b2 0x352c3bd850f1b01 0x219c40f830511ae 0xec41af836f06ea))) (q (q (w 0x18bc2b88a2f10f6 0x30e445a88bf167e 0x184c39b4bd997b2 0x244436085cc9873) (w 0xb1c1d74911918e 0xf7c49b4dbd86e6 0x111c2bc8bb89baf 0x376c5ec4bb98896)) (q (w 0x377e15e891e97b3 0x24422cdc4c70b35 0x367c5d4863307be 0x18a413282630a36) (w 0x1dfc5ec8b3f0c5a 0xed46de8dde9223 0x1be41c98567174a 0x225430f862b0c5e)))))) (q (q (q (q (q (w 0x26344888bd90ab2 0x2cfc07c8d09118e 0x299a6efc77f10ce 0x377c43d83870376) (w 0x42440f886703fa 0x22d445f8d8f1006 0x341a401c8a91006 0x2f642ac862b0c5e)) (q (w 0x200e45f8d7d1006 0x120c533c6330cf1 0x1b042b488c708ee 0xaf43ae8da90f4a) (w 0x36f45d2891106be 0x352c45483b1076a 0x2f6459f861f060a 0x36e41c984ef0efe))) (q (q (w 0x200c6d386ff10f6 0x338443d4569917e 0x369c6dc86ff0726 0x22fc401856910ce) (w 0x1be41d087028ad3 0x19b4315862f0de2 0x15a42bd8bd90ab2 0x18bc59e45698efe)) (q (w 0x30e446647a58c56 0x1dfc59f85690bf6 0x1dfe2688c408ad3 0x1dea401cdad0ad1) (w 0x15a40b88a4b00b6 0x207c6cc88a880b7 0x103c3bd85690236 0x15a419e8a4b02da)))) (q (q (q (w 0x106420985c89223 0x106628a85688827 0x1f9437d84cb1459 0x87c16582c911a6) (w 0x98c03480590462 0x214410181fd0c52 0x1662b4816f0676 0x168c41d808f1aad)) (q (w 0x1bec46688d30c3a 0xfcc19a86f10be2 0x29ac48382510ab2 0x2b44316862b0c5e) (w 0x36cc6a088c70262 0xc1443d880300b2 0x6d41c740598ad2 0x16602c88a884a3))) (q (q (w 0xc921c7cc990ad1 0x2340f7817304a2 0x97c02c838f1b66 0x1064401856904ca) (w 0x16645f83bf117e 0x1f92128c419117d 0xb3c6d98557005e 0x16342c588d31222)) (q (w 0xe4c3cd86f90df6 0x18bc1b783b1076e 0x15a40fe82630c56 0x164128886710f6) (w 0x16645f83bf117e 0x16c0df8abd0fc9 0x14442b881491b02 0x21ec37d88d30ad2))))) (q (q (q (q (w 0x369c6dc83930dfe 0x16645f8059116a 0x181c02dc7a711a5 0x22fc0fe86290c56) (w 0x16a128c0590be6 0x7f4314862b0bf6 0x16e02c85f3117e 0x2334128873710a1)) (q (w 0x16602c85f300b6 0x176a02dc68f054e 0x186c02d42518d3a 0x16e0fe86290c56) (w 0x111c315862f1b85 0x1642bd84ef0896 0x2e94297891e84bf 0x16046a982bf056a))) (q (q (w 0x13cc6248475076a 0x1b1444a861f15a2 0x21ec42880590ac2 0x16c381425f84be) (w 0x15ec2778bb90ac2 0x1e9202dc25f00b2 0x112c223805b0af2 0x16e02c84ef0af6)) (q (w 0x7f4314862b1719 0x98e29e84a284bf 0x176a132cb09123d 0x162153c2950536) (w 0x144c64c438f9bb6 0x8fc17d898a877f 0x2040fe82131a96 0x48408d877b0ad2)))) (w 0xfec56901f2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,1004367593928802326),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(18,8412530502476195242009),(22,515045322516465967765447049350),(23,7674638256168252850309),(26,1044953874766020741),(32,604186074354943536044875022504),(44,1925216),(45,1925207),(47,7969961801733610061959),(89,104465551245351),(97,1085495069048881318),(115,981902380337037398),(123,548888),(149,98966516727957),(151,1031423831812808851),(190,75564874335441879278264467),(199,15503605935),(203,66498963705999737574629509),(210,9224412491528900444350),(212,8634058129426028748932),(213,51681207427091),(215,57181383041069),(229,222108194734179),(230,1013406683718885509),(231,218259904036963),(232,224307217989731),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(250,99517413433477),(254,8670938081482643775541),(261,1324083581899038726),(262,1324114368627269638),(264,8634116660276118233255),(284,1035925232752582793),(285,436895897461628953),(286,508963389520125993),(296,4538430527368699109414),(300,1806001728584532012),(303,132506923622545),(305,6510190609),(306,18777495616067495370434125211292254252),(339,4353900032388126728239),(365,1085496166010273969),(377,62129320009764),(380,382843355748802585),(385,1751932144374407186),(400,213861857525859),(402,103366241058964),(407,12752167062),(429,130857387729111),(449,1053946228801650845),(454,864795044384964763),(455,1925214),(456,103915929854108),(462,128655814025388),(478,1058445428503257222),(479,968366838886088852),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,3837107435808439205893),(499,1459221259950268420),(504,722988418740655753939327975428),(509,1468220762757849094),(510,1468229558850871302),(518,1035945575865442438),(519,972869339471618183),(520,2292182188181057955849465059819566),(521,1062975419496824969),(526,1044942874816946247),(540,15053020595190753755202),(542,112709740839044),(544,18777597050402363529304283675741339692),(545,113809252466820),(548,120406322233476),(550,216060880781411),(573,60480052568102),(623,119861130453138),(634,51682885550102),(637,2150158270771006118245676865765422),(654,52232909922324),(667,123314344747336099095494722),(677,2150173130585465956269840052797468),(681,15034196124),(692,1925272),(717,9445746397716004733073),(722,16108069005),(734,436895898602479641),(735,8560104498502420471974),(736,972865490711117959),(740,1062977070777794724),(743,1071984270166614182),(750,5704917069),(754,9445858993754741416114),(766,1035932379846656168),(794,4169432590551519699012),(798,6778691661),(800,13429734148748914294828),(804,73752924623204367514050724),(805,131957301805228),(806,130307430383788),(811,1648379043718479918),(812,1648378493358686254),(821,1080995317645164718),(824,132506655170775),(825,8560329680133324923046),(827,1085494518689226902),(835,118210252030105),(836,32989308690468),(898,1751936540138848260),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(902,1153027620096827559),(903,1751958533056086060),(904,752158315127275528),(905,1823994134176776196),(906,1842008532686258180),(907,3984965149814021595204),(910,3252489),(912,3318029),(913,3350797),(914,4362461201),(916,123709487759495),(917,3318031),(919,3252501),(921,3318037),(924,3318043),(925,3350811),(927,3219749),(928,3252517),(929,3285285),(931,3350821),(933,3252519),(934,3285287),(936,3350823),(937,1769972931565568044),(938,32038858743756181790359570),(939,1783483730447679532),(940,1801471740275482642),(941,1819512527466643500),(942,1842030525603495980),(946,6174761020),(947,14352044320389790793794),(948,1819486138784964626),(949,14499618272979467206722),(950,14942340130748496445506),(952,3219773),(954,3350845),(959,67076048461901),(960,3252549),(961,3318085),(964,3252551),(965,3285319),(967,5704802357),(968,127008022667411),(969,14610298737421724516418),(970,1085491220020134095),(971,1053969319149797526),(975,3318097),(976,4746561748331088942179590742327429),(977,56631627399206),(978,15772401857),(980,3219821),(981,80273342496875),(982,756685010740740136),(983,1026900988382969956),(985,80273342496852),(989,864771401797632064),(991,1080944183911415920),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(999,127008962322503),(1004,972895727750684808),(1013,56631627014151),(1017,125906229502109),(1018,1008886589873487968),(1027,1085493419378417797),(1032,4169455102501000355844),(1041,8301958157414907936913),(1042,15053034108739421585474),(1043,127008962699433),(1044,1035932380047982760),(1045,810728206269186100),(1046,59380540940324),(1047,8634107674520225783943),(1048,1085495068847775951),(1049,1040456870329131143),(1050,1085496166010232992),(1051,8781650096413811916950),(1052,1053966020816117913),(1053,62129185767492),(1057,3984965149811403989012),(1068,864775251229179968),(1078,73752924623199417563578428),(1088,3984965149812410720297),(1090,3837377668281373466665),(1092,2150098844208105591415719610859524),(1094,2150098844208105591415721020260358),(1096,8892362091552226476165),(1099,8560262111843518054532),(1100,77380144857964065217847501),(1102,1053966022829768839),(1130,463924093772251215),(1131,846776247090651269),(1132,531476438915391510),(1133,6383316631413488566420),(1134,4353900032388126875727),(1135,8302025743848535761056),(1136,53332152991769),(1137,382838957635182617),(1138,9002880402216092672153),(1139,972895731106570438),(1140,46732801155094),(1141,140753462083795),(1142,66498963579883003948712076),(1143,51682885394454),(1144,50583374045204),(1145,123709488226454),(1146,270245118056046617),(1147,4353927054535982620742),(1148,8302034753247350628512),(1149,119307280056404),(1150,508967237945262128),(1151,119307280056406),(1152,1153058959735447742),(1153,1049444273005002792),(1154,1044962122311188649),(1155,47834460635158),(1156,8338793068526037368872),(1157,1044962122311327910),(1158,1040449725516685462),(1159,977386682524106816),(1161,7583834157),(1162,1026943867390058592),(1163,1053948428160475305),(1164,9445818439364976648352),(1165,9445818456959310102681),(1166,977366891314806812),(1167,262470492037476332793191841836),(1168,132507191689388),(1169,97867877499015),(1170,9445818439365111021737),(1171,118210855846020),(1172,846776247359185044),(1173,104464947265671),(1174,1053966020816117910),(1175,12819243073),(1176,689132662241525788),(1177,132506654974145),(1178,1053947328648847525),(1179,47834460618772),(1180,1080989265095893016),(1181,1040440926672175236),(1182,1071984270166769833),(1183,104465350074518),(1184,15705039020),(1185,6641553030194527731764),(1186,725163659089313856),(1187,725165861937872960),(1188,999917878961815702),(1189,382843355748802580),(1190,127005405552775),(1191,77380144857964063808397509),(1192,8560158544446727987336),(1193,1153054008711389344),(1194,1085473624411127944),(1195,454896551270359060),(1196,62129185718332),(1197,6174711875),(1198,7969714099905612644497),(1199,53198639728292136364343429),(1200,972865490711134353),(1201,130856783601854),(1202,62126769537041),(1203,972865490979594373),(1204,648564530192195625),(1205,9003029041897000100018),(1206,45633759518740),(1207,15089936610131060293671),(1208,10779756655022886570788088330953265099869750607876),(1209,2150190453584585897409895756611588),(1210,604187283354563639420124758212),(1211,8855504636049311998088),(1212,2271899778577775274351287710793772),(1213,554002134774620196),(1214,8560081976655388745861),(1215,1098977826827305021),(1216,1126034062429536443),(1217,3837377660034230853670),(1218,5903665252851260653701),(1219,1053946777953443990),(1220,436895898602479645),(1222,57181383336013),(1223,633898146676441616215547707565),(1224,9445818464106941382829),(1225,62126769553449),(1226,633898146676450631113330262220),(1227,16845750444),(1228,4362510384),(1229,67077793128493),(1230,62128917299217),(1231,810733700538114069),(1232,14026547292),(1233,15905800284),(1234,414377898519330836),(1235,22541666271249),(1236,67076383842357),(1237,10133643284),(1238,67076383940677),(1239,1130509071734243476),(1240,81919790981188),(1241,134153036538020),(1242,3837138962656239230993),(1243,1080956276861345832),(1244,1099004215777730733),(1245,50581897388052),(1246,414377899324776473),(1247,58035080926024056462180377),(1248,137454927200319),(1249,59379802611732),(1250,554002134774620228),(1251,1053948428361834670),(1252,7084401004151520624668),(1253,6174695484),(1254,50583239688252),(1255,8892402629997261234384),(1256,382843355278901268),(1257,1098977826827509908),(1258,382835108740366361),(1259,71333560125763489279221905),(1260,66497856775238581375606917),(1261,53332622876701),(1262,140753931976897),(1263,468429892288651341),(1264,14966071388),(1265,1126004373065261210),(1266,9999425558),(1267,29138735923205),(1268,62870636653085369849487502),(1269,6174507059),(1270,50581561843732),(1271,12751913011),(1272,62870046267194771252543621),(1273,140752992084143),(1274,81919790981202),(1275,67077793423452),(1276,67077793030189),(1277,1044943978355105801),(1278,1013402835629580436),(1279,680108420758126662),(1280,35738154770449),(1281,864776894657568821),(1282,554007631661555782),(1283,73751559406503730701631636),(1284,972895731106242695),(1285,4362469405),(1286,1031423831812767891),(1287,9445818464106941358256),(1288,13825794191),(1289,4353927054535982473286),(1290,77379886400861957086511249),(1291,9445786914167584981137),(1292,46734747344916),(1293,1044962122512515238),(1294,117657945956485),(1295,66497856833787026402869393),(1296,131407143190700),(1297,633897844481704544924962390160),(1298,57181383303245),(1299,1040455223679320279),(1300,118761685827731),(1301,70730462351588719609512084),(1303,137454054727873),(1304,1053948428361777309),(1305,6510329941),(1306,13356122247),(1307,99515734925349),(1308,1071984270167023791),(1309,69521204589670400624230553),(1310,1035943924047462534),(1311,14905203422929881440260),(1312,73752444805181622010978437),(1313,9445786914166779674781),(1314,9445818461905300488349),(1315,8486358055704008655001),(1316,67077793423420),(1317,972865490711134341),(1318,846776246755106969),(1319,1153027619425738912),(1320,12752142359),(1321,9003029036946714640556),(1322,9445818461905300660384),(1323,127006345150639),(1324,972891882009985093),(1325,12953469094),(1326,1013428677844287686),(1327,9224412490427845296295),(1328,1013416031782666400),(1329,47834460299284),(1330,262472305868950137102397882384),(1331,508967238012543056),(1332,1044962122310688903),(1333,51682885672982),(1334,124806717800596),(1335,1153058956312453295),(1336,8560316189676816998536),(1337,9445818464106740195504),(1338,1013428677844189334),(1339,8855139778500810653716),(1340,131956697014313),(1341,127005539614855),(1342,125355601207437),(1343,1031423832416747653),(1344,140754267127919),(1345,16040476847),(1346,12148138134),(1347,4353927054535982620710),(1348,8560329700476370092167),(1349,1013428677844287638),(1350,137453853196399),(1351,137453852549183),(1352,1080943079768596521),(1353,126459138875433),(1354,128655008563350),(1355,463926291520200745),(1356,12953493654),(1357,1153052359242662060),(1358,1080943081043664937),(1359,46734747541533),(1360,140753461821619),(1361,1071984270167023814),(1362,8855301925678172479529),(1363,35736879603729),(1364,1153054010657718444),(1365,1035913683047817277),(1366,140754267390015),(1367,262473514794756239832709087236),(1368,128654807236758),(1369,6510329885),(1370,35737685065757),(1371,8892344072204706979976),(1372,17282012711237326575327518455906025508),(1373,14942340133497879494722),(1374,62126769553425),(1375,1080989266974941236),(1376,131956697014356),(1377,131956831232101),(1378,98966516015165),(1379,950352440175247492),(1380,14942159953224739758086),(1381,1085496168560271496),(1382,756688860172288040),(1383,810732055700734004),(1385,132506655146153),(1386,4169432557562009690129),(1387,454896551270432809),(1388,1153027619291521184),(1389,8892402627248280846502),(1390,1098981675319574661),(1391,1747442840008957956),(1392,564567155771003225575670390932),(1393,486445941139406884),(1394,262468981064678267941168398340),(1395,62128917282893),(1396,56826191711672146827321412),(1397,752191854459879465),(1398,1053948428160475281),(1399,123314603042287727034376258),(1400,6678428501746964791380),(1401,15944596389893),(1402,6510313563),(1403,125359158239381),(1404,62126769537065),(1405,62129588469808),(1406,761196308224721044),(1407,414377900465430553),(1408,32644391618763516815966236),(1409,727940178934465571109608914950),(1410,5704458259),(1411,6510305365),(1412,62128917225549),(1413,207993875794555023565875363844),(1414,14966071381),(1415,35737349496861),(1416,118761685926095),(1417,3837386660635610390535),(1418,981897982156210240),(1419,7674638256169058181253),(1420,1787975785739788313),(1421,12953493527),(1422,36876591371251481760538674),(1423,53332153114644),(1424,123314603042287727168626754),(1425,30225949706249592599789572),(1426,125351909720131),(1427,6510256208),(1428,876604),(1429,117268165960611931365933084),(1430,876636),(1431,132506655146150),(1432,106115489988768),(1433,4169432590551452655652),(1434,6510215247),(1435,110016751094943378976505900),(1436,123314603042287727034359874),(1437,4353900032388126400519),(1440,6174507067),(1441,6174498845),(1442,130857119236286),(1443,1098981675319459988),(1444,8892199942722308931744),(1445,2271892348216903025082114740076560),(1446,14905446628855839596585),(1447,277330607695589446404865884176),(1448,3984965149810598518789),(1449,12433582936723997425730),(1450,277330608654923736974124138512),(1451,72539681652918763341316112),(1452,3099395315889445421062),(1453,134153036538004),(1454,6174416941),(1455,4353900032388327940143),(1456,58830852235300),(1457,97866601734192),(1458,4353900032386247581734),(1459,4501537035372787810354),(1460,8892344075504718184593),(1461,531472589483352083),(1462,46731995848709),(1463,9445818456959444811936),(1464,9445818456958974501009),(1465,486445941273698340),(1466,6174548027),(1467,262473817100029646078455365636),(1468,35667149065323536305479750),(1469,4353900032388127006799),(1470,140750441906352),(1471,6107603012),(1472,9445818460808339390640),(1473,486445941273698372),(1474,1182067456647239044499895981469226663439024132),(1475,3837377684776262672452),(1476,1153054011261960382),(1477,1324083581899038729),(1479,1643872141999194156),(1480,132506655146199),(1481,2089338278454304056201834943021062),(1482,1085495069049110703),(1483,132506050896053),(1484,132506655113431),(1485,35667333523754324494532645),(1486,486445941139210300),(1487,118761685926023),(1488,53332622827535),(1489,108312969494662),(1490,532539),(1491,302085782737004513073710735381),(1492,50583642480708),(1493,1085496167956488364),(1494,1085498367785050289),(1495,4353854987594685947923),(1496,1837515932202229766),(1497,999917328870719511),(1498,31435797993673398038110247),(1499,508963939276161072),(1501,1130537659036631188),(1502,4169432590551452655684),(1503,1080983771162443888),(1504,123314603042287727168667714),(1505,8560262142083711697029),(1506,7248511067),(1507,4362469421),(1508,1040453574210543766),(1509,999919528229519510),(1510,8560316189677488537798),(1511,8486470663838111170694),(1512,9445858997602965242062),(1513,972890232742617221),(1514,122060287959175),(1515,8523395679932774531204),(1517,1010191111727405922576937549890),(1518,66498484090639526938181777),(1519,1153058959735111855),(1520,1031430430090764457),(1521,15089670863666976956420),(1522,92365487054888),(1523,46734747344921),(1524,35667149065325183559516207),(1525,468429893161066573),(1526,753731),(1527,10404369013426366930965),(1528,1468220762757849127),(1529,33853944789819434383802372),(1530,2271899776764091374508365482336317),(1531,1044928033423687729),(1532,761196308224704647),(1533,17614299395585093018868970260237697028),(1534,1153054011328946352),(1535,35738154803217),(1536,104465551450281),(1537,85767544643645),(1538,15905554492),(1539,10469777501),(1540,132506655056041),(1541,120411020517574),(1542,8302034753247350358161),(1543,132506655146182),(1544,454914145603756037),(1545,67102393219790921095675942),(1546,67077457584181),(1547,119859250946199),(1548,972877036053012613),(1549,1004367593928802374),(1550,508963939276062780),(1551,1085496168560468145),(1552,77380144830940816776732848),(1553,4169432590549506334773),(1554,999917878962176153),(1555,53332153090070),(1556,1080989266169634856),(1557,131404995559591),(1558,972895730300928153),(1559,6510313559),(1560,62128917282833),(1561,1099006964086784148),(1562,122602056753181),(1563,1260136400224025753728053108804600303205023781),(1565,73753035317174659844440212),(1566,51682885648406),(1567,3837377684775725506565),(1568,67075914219597),(1569,83019436843093),(1570,12953469078),(1571,53332488675408),(1572,6510272592),(1573,6678478045741919027240),(1574,163423802254450952530827460612),(1575,1080995317645303982),(1576,10773348927599706152964),(1577,4021845109568224796722),(1578,414377900465627161),(1579,508963939410550852),(1580,1153050162366922924),(1581,743153319124181084),(1582,1035925232349929606),(1583,9445818463007429894320),(1584,7969961813278951940243),(1585,1031423832416821381),(1586,508966138433806372),(1587,6510305367),(1588,6174548013),(1589,9445818456959444779168),(1590,9445818456959444770976),(1591,1044962120431952038),(1592,633896029395852145253445492884),(1593,508962287592579113),(1594,46731190542358),(1595,6510256195),(1596,29139004497942),(1597,436895897662758937),(1598,1153054010657718447),(1599,9445818456959444811991),(1600,59380540940355),(1601,8264830478786988376160),(1602,1071984270166999247),(1603,127558852821199),(1604,1153058959735447774),(1605,544759511306622050728527675525),(1606,5839020054),(1607,1153058959532761136),(1608,1153054010859184318),(1609,292763116192899092),(1610,382841706011574301),(1611,1810499),(1613,1031427680908943508),(1614,4169450606599497809956),(1615,14647165178680061501444),(1616,1044962122310951047),(1617,35738288988177),(1618,8818075149170713051206),(1619,999917878962176135),(1620,1652879341253935148),(1621,8302034753247350726816),(1622,463926292795170823),(1623,8449478080004202143892),(1624,81919455436868),(1625,22541666254865),(1626,382828510261223441),(1627,9445746396616225120464),(1628,963856088674582614),(1629,9445746396616225054880),(1630,9003056070092773687460),(1631,140751515803838),(1632,1071984270166909094),(1633,4169459613797343305769),(1634,35737685082148),(1635,77380144799411770892746909),(1636,7969808679346547925142),(1637,8560081978854747472005),(1638,1062977070777794597),(1639,53332018872388),(1640,120411020517526),(1641,97867675459607),(1642,752158315597078536),(1643,999919528296767638),(1644,11141300371),(1645,8892375602351109079176),(1646,531478088182808646),(1647,6510272579),(1648,4362584117),(1649,12818325557),(1650,1044962118485704840),(1651,972865490711134343),(1652,118757994471559),(1653,12684107824),(1654,810740302977540228),(1655,62126769479721),(1656,1648379043718479911),(1657,12953370774),(1658,8560262142083107987609),(1659,127005539770518),(1660,1013428677843796115),(1661,12752216230),(1662,1777731),(1663,125906229428372),(1664,1153045214430617760),(1665,972870438983245974),(1666,531472590289027097),(1668,125906229469332),(1669,869298644078583836),(1670,1040424433796546693),(1671,8744801651410700206278),(1672,119860593524820),(1673,815235655193903188),(1674,127006546477225),(1675,127006345224361),(1676,531474789647925273),(1677,72241878047170970334658756),(1678,30830486412040401280090116),(1679,727944410248868925175312482310),(1680,127008962560169),(1681,262463237744553761983627837444),(1682,53332018757692),(1683,981897982155882520),(1684,1080925486777049109),(1685,9002826357370961207429),(1686,51682885672985),(1687,720660063086346385),(1688,1013431976379072665),(1689,50581561778213),(1690,131957436235919),(1691,50581092057133),(1692,1153059506269577376),(1693,1468229559052197894),(1694,1765467134257324038),(1695,8634089656273022886021),(1696,1031423832416788613),(1697,5838675976),(1698,6973648475517619568776),(1699,106114818891945),(1700,972895731106496665),(1701,118209446748295),(1702,4362584093),(1703,7969754636150751019156),(1704,123709488152729),(1705,6510329933),(1706,436895897126084628),(1708,106114684551229),(1709,972895727750684820),(1710,47834460299289),(1711,15771361343),(1712,963855542610223238),(1713,5071132296680644998482068432421015),(1714,77380144799411771630887057),(1715,17614096554156082120668583234478915601),(1716,152464114477142015958780054190553332850734),(1717,668516033848837616197232099334),(1718,1071984270166507670),(1719,8412679160296561352741),(1720,19948161548430509430849540),(1721,19948751844240868136501252),(1722,32038674249289998237229062),(1723,1008926177124515936),(1724,262470492037476332790507159556),(1725,2150158271677700505475193753354244),(1727,77378373754336014173970577),(1728,122060287959187),(1729,59243969834169126936748056),(1730,1044931881915957381),(1731,702607724915138581),(1732,85765463941141),(1733,8744747577974843482260),(1734,118211661512857),(1735,5838675988),(1736,14647012045846229434372),(1737,7932820611758193541265),(1738,163423802254450953630540414980),(1739,119687567288493311217205314),(1740,46733271146525),(1741,1126030764431622316),(1742,534850246823776878918754173062),(1743,7248535643),(1744,15053052129185513586754),(1745,53332018872340),(1746,11878801468),(1749,262474119257666047147430658054),(1751,118209446723737),(1752,972865490711109768),(1754,15089828501747556081668),(1755,382835107062530056),(1757,11878801470),(1759,584377824689863835931275337753),(1760,262460819671553603842240454660),(1762,15089914069593136472110),(1763,2150158273491163044391430826016772),(1764,12752167078),(1765,7248240693),(1766,468429893160902701),(1767,16443228326),(1768,8560257638483614703761),(1769,2150190453584401461496005454520324),(1770,7248502869),(1771,108307734503444),(1772,35737349496869),(1774,122601385664537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080858,get4 s2080858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1066392849d123d 0x19fa223c6c116b5 0x144c681444b84ea 0x2f5451e85068947) (w 0x15642b4851304be 0x1f9402d88b5071e 0xed416582c911a6 0x219c428832f0726)) (q (w 0x357c1c7425f90f6 0x97e43d825f19c2 0x155e64a86a71311 0x97c2c5c5590f49) (w 0x48c1df425f871e 0x97c02d88b50ad2 0x15a40fe83be8c3f 0x219c12f805b116a))) (q (q (w 0x101421241fd8c3e 0x13b404083df0a26 0x22d42b480f9077a 0x161424c83bf00b6) (w 0x97c02d88b50ad2 0x1640fe881f0a76 0x97c2ab886684bf 0x16443d81fd103e)) (q (w 0x1642c5838e80b3 0x22d42b481491152 0x454385405980b6 0x7f623f867c80b7) (w 0x97e3b681d70eb5 0x12c1c7c0530461 0x11d40fe43bd87fa 0x120c23b867c83fb)))) (q (q (q (w 0x155e0288d94877f 0x13443628a6b09e6 0x12c6a1456981ee 0x1e1c09e87088b17) (w 0x13cc0fe8051077a 0x13ac1f183cf14d6 0x19620fec6c509a2 0x19ec33f84ab0e4a)) (q (w 0x1db43cc87c10c66 0x7f428e83bf0ece 0x115c1e782cb15f6 0x7f626884eb09d2) (w 0x1d6a30fc02b0465 0x1c4c14a834104e2 0xed41db82310466 0x79a314c1530276))) (q (q (w 0x13e2315c22d1bb2 0x18b66da871507f2 0x18be2ee86390cfd 0xfe41188047120d) (w 0xd0c1d742098412 0x16da39bc7690692 0x1e4c1f084e7104a 0x236427c847d0a3e)) (q (w 0x43426886c50c52 0x1cdc354862701fe 0x1b1431687130e16 0x82407f810d09a2) (w 0x1b741db42098b46 0x826104895b1902 0x139a1a6c34d0a41 0x1aa239bc3e1170e))))) (q (q (q (q (w 0x1d6631382570eb2 0x25c41118483150d 0x139429885bb0f26 0xafc268875b16ea) (w 0x1c2c38985a3056a 0x343ac80ff021a 0x168c07f810d09a2 0xf3c5da87a28ef7)) (q (w 0x32b439b877b07a2 0xc4426886c50b46 0x1aa41a483b08f37 0x1c4c3ad86cd06ca) (w 0xd2607f810d09a2 0x1e963c283e717b5 0x1e4c4b883f516f1 0x1344006870b0eb2))) (q (q (w 0x109c26285168f4f 0x1bec5b745178852 0xc441048d8e8fcb 0xe3a3cdcd8f0f36) (w 0x36d438a84f900de 0x13e423e83fc871f 0x13e423e83bc9007 0x18a240fc4d111b2)) (q (w 0x1c243a4820d04aa 0x207c0a9813b0462 0x1344362838f0f1a 0x323240fc0ff021a) (w 0x14c421c48518272 0x2146428881e90cf 0x200a43dc6250eb1 0x1c543c68d2d0272)))) (q (q (q (w 0x3fc08684d10d8a 0x22560378d429007 0xd9437048039006 0x1d5c117869d0b5a) (w 0x1d2443d820d0692 0x4ec3858709001a 0x3fc08684d102a6 0x2dd21a4c2b5057e)) (q (w 0x16b63c987570a62 0x165a3b2c5310ec9 0x13140dc855919fa 0x203c3eb84f30a56) (w 0x200c1e8895b110e 0x134436288510592 0x21ec31448038212 0x1b1409d8349001a))) (q (q (w 0xd2607f810d09a2 0x23442d688950e15 0x207c16582bf056a 0x26341a484f908fa) (w 0x3fc08684d10d8a 0x363c3cd88031a5a 0x20ec44d43498622 0x200c1a483cf07aa)) (q (w 0x1dea1a4cd8f0f36 0x168c65682090e6e 0x82626886c519be 0x160423a852d0f25) (w 0x1b142c184f31aa6 0x277c2c2452d89a2 0x14b42af8d970a6e 0x36d4385800d10f6)))))) (q (q (q (q (q (w 0x14b626886c50276 0x56c2af806f1a39 0x1b1429688d909f2 0xd241048c7709a2) (w 0x363c07f810d0622 0xfd468c84388413 0x18b439b813909f2 0x210426886c50b46)) (q (w 0x162c68e4349909e 0x4e446c84f908fa 0x43426886c50692 0x8246c7884101fe) (w 0x43423e8d1c8413 0xd343b4434981fe 0x2a64406434d8d42 0x8cc146820c8a5b))) (q (q (w 0x153c58a45ad845e 0x18452d46298a9a 0x1e9c09a81568ef7 0xc44362851d0f37) (w 0x1cdc61f8cad1a5a 0x1e9a401c4d10b46 0x1cdc40180ff1a32 0x1b142d18cad187e)) (q (w 0x14da3d3c31109a2 0x13a42af81571b6a 0x1bc0ac453789a2 0xff2401cdb50e2a) (w 0x200c3c384f9000e 0x159c21c876b1b6a 0x147436288791007 0x134427484eb08ae)))) (q (q (q (w 0x1eac10e8a5a903f 0xe1c1928127023e 0x74c1828a63103a 0x207c4018b611196) (w 0x13ac28e845707c6 0x200e26886c509d2 0x13e440fc053045d 0x16b2428c13b00de)) (q (w 0x1c2427c874902a6 0x43426888510692 0xc0c595415381fe 0x16bc37286a90686) (w 0x146c28f84e70b6a 0xe3c114815a8607 0x21e408684391b6a 0x54c0eb8303131a))) (q (q (w 0xc44401810901fe 0x8242b386c509a2 0x3162454cd2d0f4e 0xe1c1c288170dfe) (w 0x156402c8305064a 0x4240a980f903a6 0xdf245ac6c51006 0x1dd437386df0d9a)) (q (w 0x139c59684390b6a 0xc0c45a85390abe 0x54c0eb88a9131a 0x1e9c401810901fe) (w 0xc4426886c51a5a 0x342c19241538412 0x16ec07c810903a6 0xf3c1ea886b09d6))))) (q (q (q (q (w 0x54e10484d102a6 0x2b8462580450f35 0xc4436283870376 0x1474104883f0b52) (w 0x212427484570a56 0x134427583e30a6e 0x54c4208d2d109e 0x34f427c43038b46)) (q (w 0x312c09c876b008a 0x6ec1818ae10ace 0x21245318809070e 0x14ac22b83e30a6e) (w 0x1b1427484eb0a3a 0x213c42085a909a2 0x34b41048153107e 0x1c044db8ae28607))) (q (q (w 0x2b840c8852b18e2 0xc9453e81d30376 0x14de02c85a9070e 0x21245998b9710a5) (w 0xe1c19281d30a6e 0xc0c07c81091012 0x82441f8d2d0ab2 0x1584424415382a6)) (q (w 0xc0e3668b368413 0x14c43b3891f0f62 0x16ee36686e08a6f 0x79c118824b0419) (w 0x16b23cdc5ad18a2 0xd9418147a78ea2 0x200e22885848607 0xe3c38a8c5110a1)))) (q (q (q (w 0x79c428438f8e8e 0x93c43d8743001a 0x22d61a186a89153 0xe541d88345034d) (w 0x22fe15a8b4d016e 0x22a4463c5430871 0x43407f8c8d071e 0x146c36284d10622)) (q (w 0x4e469684f908fa 0x1b1426881531b1e 0x1d243a2879a919b 0x8ca3cdc7090e26) (w 0x1b341be827104da 0xef2469cc410dce 0x1d0c1fc885118a2 0x1e343b787730e0a))) (q (q (w 0x11644694773871e 0x19fa428c4d109ce 0x1b341be887d04da 0x109c62086e70c2a) (w 0x1a403a87d5098e 0x114422c877310a2 0x21d443c88730872 0x32341c784f907e6)) (q (w 0x346427383df0622 0x145a3b9c4d10d8a 0x31a44b945178c2a 0xedc1da862b0682) (w 0x2c643938075117e 0x1e1427383e70866 0x34743898745071e 0x134436284f900de))))))) (q (q (q (q (q (q (w 0xc4464680ff021a 0x23342b087731a86 0x3fc086810902a6 0x4e427c847d1b1e) (w 0x1dce69684d10d8a 0xe3c46383111151 0x1b1468c8311191a 0x214607f810d09a2)) (q (w 0xe1c0dd83a114c1 0x8c2454c8191172 0x2c02463c22f18a2 0x233633f82b916ba) (w 0x2d6a469cb971041 0x23344698911870e 0xea418888a90d82 0x1e141f3845108b2))) (q (q (w 0x1b141888c8d071e 0x156442884d109ce 0x13e423e810901f2 0x1b14268810d01fe) (w 0x363c09c87730ac2 0x2c8a3b9c1531a5a 0x8c55748518046 0x147427c815908fa)) (q (w 0x13a4275845711b2 0x2104362813909a2 0x23363b98153109e 0x1e442982cf0cfd) (w 0x1c6c22884590a2e 0x1a4025870910a2 0x54427783df1a86 0x4340a9884b1082)))) (q (q (q (w 0x13e41f988cd01fe 0x20fc26886c50272 0x162c38a45178ee6 0x11f442788410872) (w 0x150c28d86c509f2 0x3fc086851709ce 0x1b1409c88d9119a 0x202228bc77309a2)) (q (w 0x233407c81091222 0x145c0a9884b0d82 0x1b7419141538ee6 0x10e444a87148a2f) (w 0x1b1468c886510ae 0xd24037815a8ee7 0x11f43b987370b46 0x1344362813909f2))) (q (q (w 0xd26087885701fe 0x18aa39bc7130ed1 0x22fc634874512e6 0x150c393871307fa) (w 0x10e458c806f00ea 0x34646a18ba509f2 0xe3c3c681390ace 0x1b1426880ff021e)) (q (w 0x34b41a4886510aa 0x363c0a9810f10ae 0x346462084388c57 0xe8437a86c90ace) (w 0xd241c785590dfe 0x219436284d101fe 0x217c3158d2d10ae 0xd260a98d8f021e))))) (q (q (q (q (w 0x120c3a485d90b59 0x8cc146891f0ea6 0x2db41a4438f845e 0xd242b08d2c8693) (w 0xdac0ef83228693 0x1da60878d8e8c57 0x54e0a98349107a 0x1dce02880f71b8d)) (q (w 0x264435989410de5 0x1314307865b0bd2 0x1fec0fe88050df6 0x1dcc1fa80590ffe) (w 0x115c53581530fe2 0xf8c36284f307e6 0x134427484eb0a62 0x1dce02c8a9483fb))) (q (q (w 0x22fe30784c50845 0x4743fa48cd8a2a 0xcec69589d3043a 0x234e45d83050ee6) (w 0x218c45f8cc310d1 0xfcc23a847f07ea 0x25c642a85151b8e 0x262e02883f51b8d)) (q (w 0x20344dbc1b51991 0x6d440d4a2d921e 0x28f628a891b117e 0x28f2530c38b15c1) (w 0x26dc4104a3d8df6 0x11fc6618515147a 0x262c5168dab08ea 0x14ac098815301ee)))) (q (q (q (w 0x1441f9845707be 0x134436284f307c6 0x54c07b897114d6 0x13cc028845707be) (w 0xf8c53584d10d8a 0x1ab446949718a62 0x2304307865b0bd2 0x22ec23a847f14ce)) (q (w 0x25c442f898b1b56 0x3dc29881fd14c6 0x13a422b813102a6 0x1b14279805107e6) (w 0x134427583e314d6 0x25c654c87ee83fb 0x262e091838715c1 0x26de1d481c10a5a))) (q (q (w 0x26dc40b89471315 0x20e440549b78752 0x298c4b889b710be 0x29ac098815303fa) (w 0x13442d484e90a56 0x343ac41fd80b2 0x189c31286a901ca 0x54c07b83e303fa)) (q (w 0x1b14279805109d6 0x2c8a072ca6b09a2 0x14407b81fd827a 0x190c2b68d268eb3) (w 0x185434a8d0116d2 0x201426381b90df6 0xacc16482cb0f96 0x1d64011802b0466)))))) (q (q (q (q (q (w 0x13cc5358a630fd2 0x13ac22b852b0d8a 0x1ff43fd84d109d2 0x1d6454c87f08eb3) (w 0x1d6653581310fde 0x8bc2ea87a703a1 0x1b040918c3283a3 0x16442a88750a5a)) (q (w 0x14422b81fc8f4f 0x247c1b2853683fb 0xd942dd4a2d8a62 0x1ea41818752947b) (w 0x28b41fa85ad0e92 0x8bc14682bf0596 0x115c011802b0466 0x14409887a703fa))) (q (q (w 0x13a427580f714c6 0x29ac26886c509e6 0x7f60a980e50eb2 0x1c12181c2cd0955) (w 0xac628873d027a 0x14407b8231045e 0x1d6409e88508eb3 0x4c407b8cf30406)) (q (w 0x1b14279805108ae 0x111a3acca6b09a2 0x22a409187a9870e 0x202a296c3a90a5a) (w 0x164296885f125a 0x54c3ac81fc8a5b 0x39426884e909d6 0x1d661658afa83fb)))) (q (q (q (w 0x1b84454c12312fd 0x1b043108a63103a 0x1b1431286a905f6 0x2194462862709a2) (w 0x54c07281fd1002 0xfd4103891e81cb 0x24b60d9898a83fb 0x1344274853901c9)) (q (w 0x262e58d8a6a81cb 0x6a533c21d0bd9 0xe7419c4a7d828a 0x15146bc4a9580b2) (w 0xf92299c1110a66 0x9c11943e5803e 0x9c3884545803e 0xc142b4833b003e))) (q (q (w 0x29ac09885470e23 0x2c06182833a95a3 0x1c4653581310e21 0x2d3411880c900ed) (w 0x6b41cb8395041a 0x14cc23a848107ea 0x3438d874910f6 0x6240c387090e26)) (q (w 0x37407b87110222 0x134436284f300a2 0x1894354418794d6 0x183c06141898c4e) (w 0x11d423f86788903 0x1c4615b87568a67 0x1c6e0ea836b0645 0x2c6e0ea826d0645))))) (q (q (q (q (w 0x145426286150845 0x2cf60e08168966f 0x16b259fc0c91ae1 0x8bc3ab81fd0e96) (w 0x182432d8aa296f3 0x2e361cb83ae970f 0x8ca5dac757169a 0x1d5c5a687251ae2)) (q (w 0x3dc5dcc70b0e26 0x76c5914bd980a2 0x2f6e22b80f703b2 0x115c59186dd1085) (w 0x13cc02884e909d6 0xc8c53584d10d8a 0xa342988b789867 0x8c11782331636))) (q (q (w 0x2f6c18f82fd1866 0x13a4275845701ee 0x134436284f300a2 0x12a40644b1b94d6) (w 0x29ac09e8b1a8953 0x21e41b78b289637 0x2c6c0c482fb188a 0x1b140728a6b0262)) (q (w 0x2ed258dc15309a2 0x2ed607b87130e16 0x1d5a4a0c0591281 0x1e4a161c2c30572) (w 0xcfa5edc5430a62 0xb043884c339282 0x207441c88788583 0x1c4602c8801117a)))) (q (q (q (w 0xc545a682771769 0x2ed607b871305fa 0x1ff440c883910e9 0xcea61cc0591172) (w 0x29ac098831b05f6 0x8ba638c22d0406 0x1d5c160828d1ae2 0x1a22640c0f70e16)) (q (w 0x2d9c106468986ce 0x1d5a5b3c253068e 0x8c2646c395072e 0x6b405882971ae2) (w 0xeb41b181850eae 0xeb607b870b191a 0x2152568cad110a9 0xda43724c999602))) (q (q (w 0x243c45f43698d9a 0x21cc3f8887d10ee 0x21a446688629993 0x25c454c83df10be) (w 0x832466c3df1992 0x2d3411683af072e 0xec266fc2fd062a 0x75418c8cfd991a)) (q (w 0xc541db4d018e16 0x341e11685d50d52 0x19041d785bb1699 0xc6a685cb29191a) (w 0x330c68581d519be 0x10e423a847f07ea 0xdbc3b285431652 0x143dc87130e16)))))))) (q (q (q (q (q (q (q (w 0x14408a87090e92 0x2212685c0f701ba 0x342e2728d0b06de 0x340607b80dd1a01) (w 0x2f661b5836117b1 0x116c6808bb50636 0x454591843308b2 0x10ce02880f701ba)) (q (w 0xbf466f8b4d1a0d 0x2d845ec831b0d42 0x342c273843303b6 0x1d2438986c509a2) (w 0x37402881150e12 0xa5c0d6443381ee 0xa3c0d64bb5852a 0x2ed411682918522))) (q (q (w 0x2f641cc8d6a97b3 0x35c405880c897b3 0xa44058c0f70462 0x1cd44b9875702f6) (w 0xa4607b80510e16 0x17540cd8b3f0461 0x14407b86a906a2 0x6b406680b6967f)) (q (w 0x1a741a785db044a 0x34743858727167e 0x33612980f700a2 0x1aa46b885d50461) (w 0x3340d0834b0192 0x14468e867f0cae 0x35aa066c25301ee 0xd3c1a58657059a)))) (q (q (q (w 0xd3e12986a90bb6 0x31c0d0819b06a1 0x1a742e9867905a6 0x3341118229069e) (w 0x8b2063c29104a6 0x33607b89731902 0x33413b82c117b1 0x1ddc17e831502f6)) (q (w 0x3dc38587350e4e 0x3040d6419b8e22 0x17546b8822d0343 0xd041a286a903a2) (w 0x2ed40584277868e 0x2c41478b848163 0x1aa4366817b0eae 0x1c7c0ea83170136))) (q (q (w 0x3dc06e870b0e6a 0x8b45da820c8163 0x1c2c39a817b0582 0x1d242d68d710e22) (w 0x1b1427980510e12 0x1a2407b8a6b09a2 0x11d41fa81cb0162 0x1c2c2a1853117b6)) (q (w 0x3dc06e81150e26 0x13cc219871100a2 0x44c53584d10d8a 0xc5c18c80c68163) (w 0x1d8c39387c303aa 0x3dc0288d1d0e16 0xddc06640c781ba 0x31c0cd831b04ee))))) (q (q (q (q (w 0x114422c845b1a3a 0x139c591842f0862 0x14408a80050162 0x10cc38880f701ba) (w 0x29ac26886c509e6 0x1b7444240b18226 0x31c2063c4e51102 0x20b4066827504de)) (q (w 0x454219871103b6 0x13cc02880b10226 0x54c58d8a6b01ba 0x1aa20cdc4d10d8a) (w 0x16ac63883150db2 0x16b46b88ae30582 0x31c27381db0336 0x1c243a484330e22))) (q (q (w 0x2c408981150e16 0x29ac06e84f300a2 0x1b140a980f71636 0x6846b840c789a2) (w 0xd041a28983045e 0x31c17e831b16ce 0x1c243a480b103b6 0x3740a980f7022a)) (q (w 0x1b1427980511636 0xec2058ca6b09a2 0xeb46468b4d06c6 0x31e07b87130e16) (w 0x21ec06382bf161d 0x37407b8569001a 0x134436284f300a2 0x6fc4ae40c794d6)))) (q (q (q (w 0x217c3f787d30a2a 0x151427382c9030e 0x3e40a980c70052 0x29ac2688b1b0262) (w 0x151c2b440c78162 0x79c1388d32830f 0x14407b87130e8a 0xa6c14e81ac8337)) (q (w 0x5dc68e8973150e 0x3dc3858757086a 0xfd433f88cc82ef 0x1aa20d0c3f308ea) (w 0xd340bb82778d9e 0xf842da81a10872 0x4c40cd81d70b5e 0x3443d87130e2a))) (q (q (w 0x5de26880f700a2 0x2a6442f8b3d0fdd 0x8b403482031932 0x5de09881770466) (w 0x2d7c1a682770ead 0x1c2c38a8d1d0872 0x66e006887b0e26 0x11fc1fa86791199)) (q (w 0xf842da819b08ea 0x13441358c510b5e 0x3dc389874507e6 0x21ec5ae8c808343) (w 0x19e213bc0f7001a 0x35c416988c70bae 0x1c4c3a2870b0ec6 0x3040e8429181ee)))))) (q (q (q (q (q (w 0xd0c1a381ad0d52 0x5d4148818d0682 0x347413b824d04a6 0x10bc228845908b6) (w 0x3202060c0f71646 0xb346b84175835e 0x1c243a488cd0b5a 0x168c0cd418d81ee)) (q (w 0x5d4126818d07ea 0x5dc0d080c107c2 0x3443d818709ce 0x4c407c80f70ad2) (w 0x13cc02883f301ba 0x3653584d10d8a 0x250c43486ff1235 0x2d444db863310be))) (q (q (w 0x2b444b8852d0b52 0x44401484e70a56 0x4c458d8153001a 0x31c0588a6b09a2) (w 0x13ac22b8b22801b 0x116437340b189d2 0x1d943658ba68183 0x15fa063c54709a2)) (q (w 0x1e920bacb2308a2 0x454002847508a2 0x13a42738b2d0afe 0x29ac27980510a72) (w 0x54c07b84d10d8a 0x14e40064177801a 0x37407b8174830f 0x139c27980510052)))) (q (q (q (w 0x54c26886c514d6 0x61c0bb80e5001a 0x13cc014855682eb 0x13443628a6b09ce) (w 0xd9c3b2417781ee 0x11d469d80cd0872 0x18f4571857f0c7e 0x14081878d0a72)) (q (w 0x13cc0288da3022a 0x1b140ed8a6b16c2 0x340a980f709a2 0x31c6bd418782ea) (w 0x139c0bb857f07c6 0x14429c863d165a 0x1b1453580dd09e6 0x340a980f709a2))) (q (q (w 0x360c380e502ea 0x207a063c51518d5 0x39609f84f90096 0x159c2b28439000a) (w 0x20e4410417589a2 0x16440288c110fa 0x114422c867e830f 0x159408a83bf155e)) (q (w 0x66e01c8cec831b 0x8c20d0c9730bb5 0xbfc38a41af80d2 0x210c18f83e3104a) (w 0x159c0ed84e909d6 0x19020e8c0f709a2 0xad43d88439077e 0x1c6c44687050e2a))))) (q (q (q (q (w 0xc7417f832303b2 0x1ec415a870e84a7 0x11c02786410462 0x11dc24184f91986) (w 0x1b841298aaf08fa 0x2ca40ec86a105fa 0xdbc38d8323063a 0x159c21c42538d8a)) (q (w 0xa462b38aae84ef 0x14e454f80f70e22 0x1474274854304a6 0xb4e26880f709d6) (w 0xa343888b79071d 0x8cc35282fd06ee 0x8c18f8323045e 0x94c169800103b2))) (q (q (w 0x13ac28e85390a86 0x2a7c07b86c509d2 0x11640ba425389a2 0x1a8427286e50c42) (w 0xb4e07b8317062a 0xc7e2a180f702e9 0xc5416984e71652 0x94c26886c5062e)) (q (w 0x169c32d8ada85a7 0xd161d086f48687 0x3221a6c3190dcd 0x16b41168077052e) (w 0xddc3ad80cd1902 0x1c4c1a6831b06ce 0x1c243a487050e32 0x114422c845b01ee)))) (q (q (q (w 0x3dc002878507ce 0xb4c0c48103022a 0x94c27286c509a2 0xa5e08a8aae819b) (w 0x1b3416186410dcd 0x1e0419087b70d52 0x17841f3877d0f06 0x13e4023804f0462)) (q (w 0x3dc14b847d0906 0x7542728189022a 0x30426880e50632 0x33407283190eca) (w 0x1b1426882d309ca 0x3360a9800d04a6 0x9de07b800504ed 0x150c15a82cb0a6d))) (q (q (w 0x73c3da4321876e 0x69a1a7c6a90c82 0x1b3448f817b051e 0x13411881cf0d52) (w 0x13e4025805307f2 0x3dc21c873b027e 0x62407b8bdb0312 0x150c28d86c509a2)) (q (w 0xc7c0ea82770ace 0x334273851b0a86 0x94c08182d30312 0x2a7c00681530d8a) (w 0x5d40e840cd89a2 0x76c4c68b6101ca 0x3dc26886c5019a 0x2f6a066c00d02a6))))))) (q (q (q (q (q (q (w 0x2cdc43441758ace 0x1fec5b7880482f7 0x7460a287f4839f 0x1d12129c001155d) (w 0x2aba169c3e70f06 0xc7e2b285670052 0x1cdc67f81d301c9 0x95c0c488c501c2)) (q (w 0x23421a8c0f901ee 0xe3e46288cb0686 0xf121d6c0291a39 0xefe02c81c11456) (w 0xe72219c2cb0cfd 0x164133439d80b2 0x10d602c879684cf 0x25d21c1c0590705))) (q (q (w 0x1644e3447f80b2 0x155e02c8a308a6f 0x290a2b4c0591329 0x16452a45af80b2) (w 0x1c7e02c89348d9f 0x2ac2393c0591429 0x164565473580b2 0x4e02c80128e77)) (q (w 0x2bb23b1c059142d 0x16400b477780b2 0x6602c8018802f 0x2eb23bec0591139) (w 0x1645d5478380b2 0x1e9602c8a2a8f2f 0x20d216dc05905b5 0x16460f47b580b2)))) (q (q (q (w 0x20d602c8a44903f 0x31620d4c0590351 0x164417488180b2 0x20e602c8838905f) (w 0x34fa44ec059122d 0x1646cd48cd80b2 0x1e8602c87a0922f 0x261a108c0590421)) (q (w 0x31c434405980b2 0x2d741388b02926b 0x1dc43a8837d0496 0x13e41fe87870f1a) (w 0x79a125c0f71b2a 0x323a8c7310e86 0x7423b8c2210ac2 0xd4443241d18282))) (q (q (w 0x13c02388c686a3 0x6140d3478d89f2 0x1c3c14786e7030b 0x9ac399811706d2) (w 0x231c118873d0e8a 0x13e4025804d00a6 0x13600380e5027e 0xda46b882c10191)) (q (w 0x68c6ca879b0e16 0x1b9a064c0f701ba 0x113435486cd0496 0xff408080e10f0e) (w 0x13406484f9075a 0xc7c228845908b6 0x139401483510ace 0x3407b86c509a2))))) (q (q (q (q (w 0x1361108349019a 0x1d9c3a1847d0f19 0x45c1a8872d0e62 0x32607b80070002) (w 0xc143d38c6310b1 0x19fa0d1c7f1101a 0x92e33c86590572 0x1c446ca8dab09f1)) (q (w 0x9c2d642c181ee 0x2f6c3a582c1003e 0x150c06485670e22 0x13427385470a36) (w 0x3dc06686c509a2 0x1dc4110800d0692 0xf241528536809b 0xb0637f81c1077e))) (q (q (w 0xeb617d86c112fd 0x21940c488c50dca 0x2072226c6210c4e 0xbec360854711ca) (w 0xa407b8aae88b7 0x68e0d188748dcb 0x2012388c2b30459 0x216419c4731972e)) (q (w 0xc143608d41140e 0x23023c6c7f110ea 0x293c2fe479b972e 0x1bfc3d3c3050742) (w 0x3923cdc79b0382 0xb0c3a0870b03ce 0x1b14268862f16ba 0x8841a480f7019a)))) (q (q (q (w 0x1e343cd8730918f 0x1e3637d80c68e63 0x21a442f87ef1286 0x11641b488c70e62) (w 0xd2407b80cd063e 0x3e4110800d0ab2 0x60c3b8804d0ba2 0x151c27381110202)) (q (w 0x70440b436989a2 0x244440b47318366 0xb0616086f68f37 0x1bfc39888c78f4a) (w 0x25c448887e892e3 0x30e40d186c10f36 0xf2435b8a469223 0x250c37f83a1068a))) (q (q (w 0x244442f87ef10aa 0x1564066834906d2 0x174407c8221001a 0x1132026c771009a) (w 0x624462887908b6 0x1344026880110ca 0x88406683490d8a 0x28640d1404d81f2)) (q (w 0x2154026834909a2 0x205a0d1c221019a 0x1b041828a6311ca 0xd243fd88b910be) (w 0x2c7c0d18221019a 0x47453e4369809a 0x11362968123024a 0x1bfc18287f31101)))))) (q (q (q (q (q (w 0x30e4488844d0fd2 0x1fbc41c880a889b 0xd241b48a63089a 0x8840068559019a) (w 0x1360268b1f0346 0xc7a0d1c0131055 0xd4427386e708b2 0x1344088854706ea)) (q (w 0x3dc066800d0d8a 0xd4602682210692 0xca418f835f0181 0x3dc40c83050d82) (w 0x4fc6ca40c181f2 0x111c45c436981ee 0x3943a88116889b 0x17043d7445b800e))) (q (q (w 0x6d4223851512ce 0x7dc4a04447889a 0x1b0437d832d0dea 0x1fec3fe8805060a) (w 0x3e42ac80c1088e 0x1fbc0bd88608183 0x36c21980c110be 0x13e41f9845b189a)) (q (w 0x1b241af837306d2 0x114422c877f0dce 0x33400686c5063e 0xd443b8834901ee) (w 0x134273802907be 0xeda060c4d10442 0x72a0bdc321057e 0x79c354822d0baa)))) (q (q (q (w 0xd941b986db169a 0x2f6c3b6874102f6 0x365407084f908fa 0x33436284d1189a) (w 0x146c026834901ee 0x5ee2a18221001a 0xafc16585671459 0x5ec2a281cb856a)) (q (w 0x30428d85430192 0x33400686c509a2 0x134110834901ee 0xeb459440c186a2) (w 0x3044328189118a 0x88406686c509a2 0x3dc14840c181f2 0x3428e84eb0692))) (q (q (w 0x134406084e90a86 0x72c11940c98442 0x150c275802b0046 0x3402680c109d2) (w 0x1344110834901ee 0x1b04454404d8192 0x2314594881d05f6 0x13440088650312)) (q (w 0x3341a486c509a2 0x13611080c114c6 0x306118804709f1 0x2b8c064ca370dcd) (w 0xa3c1de417b8c66 0x32b409f818509f2 0x247c3c4870b016a 0x1aa205ac6c50f26))))) (q (q (q (q (w 0x16d42d580e50e6e 0x1b9a0c2c51f1b3e 0x3940eb85b5016a 0x1b145a187930e16) (w 0x3dc06681850ace 0x404110800d0692 0x139c026898d0222 0x2d63628b4309a2)) (q (w 0x6163f789431269 0x8b20e5cdcd06f9 0x7f448f829196be 0xa460fe8290863f) (w 0x13e423e831f1b55 0x16d431f80e51b2a 0x1d9437186e70d9a 0xd2407b80cd001a))) (q (q (w 0x139c1f1898d0442 0xc7e02684d10d8a 0x168c35486cd0395 0x45c00380e11b56) (w 0xda4397877509f2 0x72e07b87930872 0x39435480e11899 0x147c6cf85b50b56)) (q (w 0x159c0e5432181ee 0x3341a4831f0642 0x263405a8221001a 0x134436284e707c6) (w 0x2d626884e9009a 0x217c439892d102d 0x168c6d541cb8ff6 0x45c00380e10d52)))) (q (q (q (w 0x1e4c1b4872f09f2 0x159c36b851b01ee 0x16b455d874e86a3 0x7c0138c3f0b46) (w 0x13445ce83510002 0x150c00680f70d8a 0xd24066804d0a8e 0xd4605a84e50442)) (q (w 0x13e41d6c47d1b55 0x1b14268800701ba 0x150c006851b01ee 0x139436e85b70b46) (w 0x1341108349016a 0x1cb42b38766888f 0x1b745a88447022e 0x3428d80f706a2))) (q (q (w 0x33402685470a86 0xd4605a82210692 0x9c61f85a30b59 0x111e08b8001003e) (w 0x1aa418082910eb5 0x168c2dc86d70c7e 0x194c14e84a88523 0x81c1188a8700ee)) (q (w 0x16ea14ec00716be 0xa7448f86cd116a 0xa440eb85b50136 0x1e6427c8dab0b46) (w 0x1d9c09e871d0e46 0x3dc3c984390eda 0x2caa14ec0070a36 0x1c040c243018e1e))))))))) (q (q (q (q (q (q (q (q (w 0x159c14e418590aa 0xf8c2a1800d0d8a 0x151c268835109d6 0x8841a480b50a72) (w 0x2e5c0c2429d809a 0x16a40e581871992 0xc0c125418587be 0x13e41f983bd030a)) (q (w 0x32b4072813f0b6a 0x1e2438587c10f32 0x13443c9876d0ece 0x342ac80f70d8a) (w 0xf8c1108349019a 0x146c14e8567009a 0xd442758543001a 0x14ac29c854709a2))) (q (q (w 0x2d8205ac221016a 0x48c1c3832503a6 0x20742a38b2c830b 0x20044328879030a) (w 0x8840668349016a 0x1dc11840b5809a 0x247c38e8b4d0e4a 0x36ac0fe87930eda)) (q (w 0x37427c847d00ef 0x3020c2c0f7000e 0x1c3c5a6847d040a 0x313439687330ece) (w 0xc840c280f7022e 0x2dd418f83e306e6 0x1b1426888f109ce 0x2634066800d0692)))) (q (q (q (w 0x245a060c221009a 0xe2c1c181179506 0x48c19583250d56 0x1fec42f8817060a) (w 0x28f407b8076830b 0x36ac14881d70b6a 0x3dc3b6813d09f2 0x73a03bc0070a36)) (q (w 0x1da09ec8050df6 0xd2436284d10ace 0x304110898d001a 0x1de02683e3016a) (w 0x16d41de8a3d1699 0x4fc65680e509f2 0x1e4c3b687890e16 0xf8c03b85670d8a))) (q (q (w 0x26341a480f709a2 0x2d4060851b009a 0x16da03bc221001a 0x61e2d182911736) (w 0x1db40c3851b0759 0x37407084f908fa 0x61e28d86c5000e 0x5d4397874b088d)) (q (w 0x134403b84eb030e 0x26341a480f7019a 0x3405a80c1009a 0x3945dc400d8442) (w 0x40408885b50c7e 0x2d0c53184e70dce 0x1344006854706ea 0x1341a480f70d8a))))) (q (q (q (q (w 0x2072006c221016a 0x74c2a3835f149a 0x21945b08b2d1652 0x3341a4800d1002) (w 0x1b9a006c04d0442 0x5c3e3404d8a8e 0x1fb203bc0130032 0x10e205ac00d02a6)) (q (w 0x256c07f83e10c5a 0x134460884e909ce 0xc1468a40c18d8a 0x1bfc37e88c0819b) (w 0xe1435589b282a7 0xc14440834503d2 0x4041fc870a82eb 0x13a43c984f90222))) (q (q (w 0x40636284d1131a 0x2d40c3c6ff02e9 0x24620e5c7f10ff6 0x22ea0e7c3870376) (w 0x72c0c380cd0182 0x272419240c1816a 0x30a066c0f90212 0x33427441fd8c22)) (q (w 0x1bec440825b03d2 0x33618284d110fa 0x1b9c55d8271147d 0x23c4086898d15c6) (w 0x21ac43980cd0c66 0x156400681cb0182 0x159c2b08311016a 0x153469340c18aca)))) (q (q (q (w 0x201409e8cc70cc2 0x31543f840cd8ff6 0x80c54341cb90aa 0x193c68a8a5b0ffe) (w 0xe841a286f70d6e 0x72c05a87fb0dfe 0x155a102c4d10d8a 0x1bfc1e483c505aa)) (q (w 0xa460dd824b8742 0xa76087899f10be 0x72c2b0820509d2 0x156426880b50182) (w 0x1e9437f82c08183 0x21240e089f51092 0x5d4102c00d09a2 0x5d607c817b02a6))) (q (q (w 0xb0637f81c1118d 0xf2c181c3850739 0xe741e2431f8792 0xb5416f85370643) (w 0x5d4478431f863e 0x2a7c41c880882eb 0x342688849107a 0x250c54f87308693)) (q (w 0x16ba1a8c56109a2 0xeb60a988c105da 0xeb4319834d15c5 0x217c2748113102e) (w 0x3e44fe434d89a2 0xd44274834d077b 0x5d41a4856109a2 0x5d606085610ab2)))))) (q (q (q (q (q (w 0xd2604c861b19b5 0x21cc273890f07be 0x5bc1f989fe869b 0xd4628a8099156e) (w 0x13440bd834d10f9 0x13444fa800d107e 0x20344a389fc869b 0x3441f80f90226)) (q (w 0xd3442a84e910e6 0x1344060856102ea 0x4241c388208183 0x3e446488051936) (w 0xcac6c186e682eb 0x326c0f886c106be 0x32bc40b432b8ffa 0x3e43fd81091172))) (q (q (w 0xa4c3668300869b 0x1dfc373867916ba 0x2abc40884510c5e 0xf7c014832b0212) (w 0x2d426884e712b6 0x1e5a195c0f90622 0x1ff4223cc9b070a 0x424223881888b7)) (q (w 0xcac0ba81cf08b6 0x15642b385650dfe 0x30405a834d01f2 0x83c29b41758ac2) (w 0x13440ba84e8839f 0x1b3422c841082eb 0x155c37186e70516 0x19141ce432b86be)))) (q (q (q (w 0xbb430b86f70d1a 0x6ec37f8805019a 0xe841e340cd8ff6 0x15940c6832b0566) (w 0x6ec06684e70ace 0x1fbc37f81130fd2 0x156407b87fd0ff6 0x5d42688561016a)) (q (w 0x5c0d140cd8182 0xb7c1ce41a38032 0x332195c3c50796 0x5d405a8561053a) (w 0x7b432285c6819b 0x33427441758c2e 0x158410240cd89a2 0x20e442442058ab2))) (q (q (w 0x20f408988090ac2 0x3426884e9040a 0xf7c4364205819a 0x326c536835f09ce) (w 0x158445c81f10d82 0x156407c82c109a2 0x15844fe88c0853b 0x21a408988210366)) (q (w 0x44c39842c181f2 0xf22223c943069b 0xbb42b084470742 0x81414e82c10dfa) (w 0xd12160c0c1019a 0xcac1af86e30d92 0x116e2ac885f0dfe 0x20441598d590dcd))))) (q (q (q (q (w 0x45426884e7031a 0x54407b85650ace 0xb042b0844708b6 0x33410280c1053a) (w 0x7b432285c8819b 0xd7c436418d8c2e 0x334478420594da 0x1b041028324819b)) (q (w 0xa7607c8d08840b 0x13440e5800d107e 0x13a406080cd10ea 0x7c410241cb89a2) (w 0xb064a08aa8840b 0x20344a389fd10e5 0xf7c10288550226 0x21d407c84d109ce))) (q (q (w 0x3342b0800d107e 0x134427481cb0182 0x4c00c87ac8183 0xe7444e83c8819b) (w 0x81657f880c8397 0x164133830b1ac5 0x2dd4634875a888f 0x12a659d8d1e88b7)) (q (w 0xec2296c09d0085 0x116e22d83b7051e 0x13e22d5c36f0dcd 0x36d40ad87150096) (w 0x16b636284d101fe 0x1fba2eac6a10635 0x1e34429462f9352 0x186461d463f82f6)))) (q (q (q (w 0x1d463068cbc8e5f 0x1d6a3b8c5151a9d 0x317a3bac36106d6 0x7a41718325050a) (w 0x201430d86fb1102 0xc143fd87fd02f6 0x16b421c478d9a12 0x256c3ccc5670b5b)) (q (w 0x23c426884e70052 0x193c33c88c88f4b 0x7a444089170df6 0x1b9c364835f064a) (w 0x114422c877f1172 0x34243c687a507c2 0x3e42b08559016a 0xc1426884e711e2))) (q (q (w 0x1e361ba88088cf3 0x1cd23d2c1b508b6 0x33fc53f81f7159a 0x2aec3d2863f1096) (w 0x15842ac800d1092 0x3044ad88f101f2 0x51439a463f860a 0x36c0f781e90892)) (q (w 0xfe4080870b030a 0x12ec25888bb1aee 0x26430d84270e76 0x139c1ef895b1182) (w 0x13440a883050622 0x40446747a587e6 0x10a40da86131042 0x145404c89fd06a2))))))) (q (q (q (q (q (q (w 0x139c1ef895b0d8a 0x13c43c987a509a2 0x15842ac83f308fa 0x18fc273802912b6) (w 0x3e40bd84d10cf2 0xd44467410191e2 0xcec10187a31176 0x40427c813119ee)) (q (w 0x19e431f83050ac2 0x23c407c817b09a2 0x159c37241018d8a 0x23c426884e70202) (w 0x27f2080c67902a2 0x212c40c863f836a 0xdd422683290d82 0xf8422c86e706be))) (q (q (w 0x158400686790202 0x30427388f101f2 0x4062b2830509a2 0x11363fd810f10bd) (w 0x1a842d5836f18a5 0x1e6433cc62f0fde 0x139c014895b07c2 0x134408080c111e2)) (q (w 0x172430687fe8f33 0x11f424181d30bb2 0xdbc14b86310636 0x1ff4350869d0b56) (w 0x256c478862f0fde 0x1b1406084e707be 0x1e6405a810109a2 0x13e409d8b228c5f)))) (q (q (q (w 0x18bc07f85ad08fa 0x1b14273802912b6 0x18be3cc88f109a2 0x1d5c38c872500f1) (w 0xfe438587051a86 0x3fc1f98d2110c6 0x21841b98d050fde 0x11642d586e70fde)) (q (w 0x256c00687990c5e 0x1b14273802916ea 0x40406088f109a2 0x1b8a317c565016a) (w 0x1e662da87198baa 0x20f43d2c5ab06de 0x21a456289588f83 0x217c4fe8351036a))) (q (q (w 0x1f043d286c509a2 0x1724305884c86a3 0x11f424181d30bb2 0x1a8434e82970636) (w 0x18c422c86e30eca 0x20f442585ab06de 0x18bc1a883df12b6 0x1b1426884e70202)) (q (w 0x3042b088f101f2 0x6d45624297801a 0x1b9422c86e713fa 0x54442f85670aca) (w 0x1344273810106a2 0x3042b088f101f2 0xa5e3178297001a 0xc6c169c2d303c9))))) (q (q (q (q (w 0x116437186a11a6e 0xd4414b85ab06de 0x139c01481010c5e 0x3426888f101f2) (w 0x2ada060c5610182 0xd22080c5150132 0x43c43442978a2a 0x44c3f74349900a)) (q (w 0x1ff2089c99f0fd2 0x1aec2f64351821e 0x159630d8c5e8907 0x16b66c7810d0b59) (w 0xc7a317c0c10a36 0xec2372c6ff0376 0x159c2d647a586ca 0x221c060851b0a86))) (q (q (w 0x1dca3e0c5610ff6 0x7460f481ef03a2 0x5440e885470309 0x156400688490f82) (w 0x5b20c2c5610182 0x74628a8c19159a 0x742436c7f314c1 0x2d44048123036a)) (q (w 0x45c22341d1801a 0xc9435581e91282 0x300208bc30516b6 0xe2c4e484479282) (w 0x78c63248a9860a 0x184c0aa887700e2 0x21d4171887d0c66 0x7a43f9823f048a)))) (q (q (q (w 0xcdc02b894104d2 0x47c3dd82130676 0x22a446b811701f2 0x13bc3f881390faa) (w 0x111c1c148b5860a 0x45e18281170716 0x21ac45a874117b5 0x3042a381d1001a)) (q (w 0x6ec0dc85670ab2 0x36ec11f4447830a 0xcdc1c9894103d2 0xc140a7821300ae) (w 0x363c3e482130676 0x47c0938447116b 0x151c0e8811701f2 0xc140c285590182))) (q (q (w 0x16b43f4411789de 0x84c3dd4447901e 0x1dcc4a080f1066e 0x6640ca83250502) (w 0x16e22d6c8d7060a 0x19ec0f18dab0ba6 0x21d4159863307c6 0x9a40f487f3047e)) (q (w 0xcec19b80571282 0x13ac3dd80450426 0x13e42d680f9023e 0x21f455d88d70e8a) (w 0x1fc443581391152 0xc1400686c509a2 0x61c22381170fca 0x151c2a1856703a2)))))) (q (q (q (q (q (w 0x30429581850a36 0xe0c49441878ab2 0x6522e9c3a71282 0x83c0a7838301e2) (w 0x174c19783370426 0x49c45a47e5860a 0x61c3f280f9023e 0x13bc2b38447022e)) (q (w 0x7442a183050a36 0x30429581850a8e 0x61e45485ac822f 0xc92223c1230c7d) (w 0x58c4a081e91a8a 0x58e182833b066e 0x1be404c833502dd 0x206c543864f123a))) (q (q (w 0x20640b18203042a 0x58e3628d09135e 0x4940af89230035 0xc140e08163023a) (w 0x6c0a2892282c7 0x58c4fe811d024a 0x151c0e88117088e 0xc142b080c10ab2)) (q (w 0x14540b74117830a 0xe240e541638132 0x56a0c2c32b0702 0x159c31741cb80d6) (w 0x3042a188570fde 0x27f441e41d1822e 0x202c0e881b5001a 0x3042b0885f0a8e)))) (q (q (q (w 0x14540b84381822e 0x484567882b0102 0xe042d6c1b50236 0x3042a3880b03a2) (w 0x158442f800d107a 0xe5448f4117822e 0xedc1d882bb058a 0x159c3ef81d186de)) (q (w 0xe0644381b1128e 0x345410a86130905 0x13e41f983f91176 0x2d7c0624483827e) (w 0x67c0bc809b123e 0xbfc63280e903be 0x1c2c03d8811155e 0x13e43fa8dab003a))) (q (q (w 0x2fe40b481310282 0x10e4391871d02a2 0x1ee4248099110e 0x1fd2074c1451255) (w 0x36120bcc11b0242 0x1fd41078b170842 0xf040b981410aae 0x1f7c17580931a5e)) (q (w 0x13ac074817900f6 0x10e41d08483000a 0xeb444384d117b6 0x45c2a187c10702) (w 0x205c00688490a36 0x1b1406085390a8e 0x3074460407b8ace 0x264690873b1172))))) (q (q (q (q (w 0x13e41f983f91176 0x13442728005027e 0x14e442488870d8a 0x16d4129419f801a) (w 0xbfc01586e10e16 0x13ac18e83230d42 0x13445ed8439033e 0x1f0444385430a36)) (q (w 0x14e403d887306de 0x99a03dc1170182 0x1ea0cfc2d705c6 0x4e463c407b8ace) (w 0x9cc39e81e483bf 0xac37087050b6a 0xbe418e83230d42 0x34087813b026a))) (q (q (w 0x1fa414887f0826b 0xeb63b481168703 0xedc3e583971acd 0x3dc0dc8ba50762) (w 0xfe469087fe8843 0x4fc3fe84f907e6 0x134427282771846 0x150c05a851b0d8a)) (q (w 0x2924129870a827f 0xc8c35082ff0056 0x4f409f84eb063a 0x150c5ed836f0842) (w 0x146c295855909a2 0x3dc2b3857b0182 0x2d41d683810fd2 0x3042a3811700f6)))) (q (q (q (w 0x202441c883e827b 0x7040da880c827f 0x9de09089fc84a7 0x9dc42c890f1a05) (w 0x92e09f824b0af6 0x265a13bc253001a 0xd141e4839105be 0x203437f83a10656)) (q (w 0x156408b831104ee 0x4f4129800d027e 0x150c0e8427780f6 0x6fc3e6856703a3) (w 0x54407b851b036a 0xeb628a8c0c8657 0x159c0e883bd0fa2 0x14ac28d815101ee))) (q (q (w 0x2aba0e8c00d0ab2 0x1a8401586e10b6a 0x744275831d0646 0x13442a1836f0ace) (w 0xcac0a880f70a36 0x45c03d813d04ee 0x1ee06085470182 0x30636081f11365)) (q (w 0x28ca08bc5a31a3d 0x262c41f413d80f6 0x1bc20e8c00d107a 0x9de206848d091e) (w 0x1f5202cc94100b1 0xcae0d88583094e 0xcba210c64f11ed 0x6a241c1230ba6)))))))) (q (q (q (q (q (w 0x12360098019002e 0xe0609c83810ff5 0x4c454c81390fe1 0x18bc09c87ee8c5f) (w 0x58a317c07b14d6 0x21cc478863f81f2 0x74453581311532 0xb7c62180588e0b)) (q (w 0x217c37f83a10792 0x1c8e0e8894310aa 0x60c4a38123030d 0x61c2a3880c830f) (w 0x14ac53581311532 0x18bc0e887230e0a 0x1fea0c3c07b027a 0x4e40bb41d18272))) (q (q (w 0xeca317c8f114d6 0x1ff43ff870596be 0xe4c3ab810906ea 0xcbc67b82690c5e) (w 0x2dd418280591a12 0x1c2c07c80b5030e 0xa406e84f300a2 0x256c47884d109ce)) (q (w 0x1ec53581310d8a 0x7460e88a6a8c5f 0x1f22391c1f10e5d 0x1cbe3f4811f024e) (w 0x84c09c87e90ba6 0x151c182832f0676 0x18bc5358131016a 0x34b43f7462f80f6)))) (q (q (q (w 0x116a317c07b0c5e 0x54407b81110e26 0x1344274837501ba 0x1440a884e902ee) (w 0x29ac26886c509e6 0x212424188168223 0x116e0da886c82ef 0x120e0b188090ee6)) (q (w 0x20243b9812308b5 0x120e006848288b7 0x49400d83051245 0x116c2418123023a) (w 0x151c2958131001a 0x29ac098800d02ee 0x58a00dc1110a8e 0x217c405883d0b5a))) (q (q (w 0x4c408885470036 0x61c317800d14d6 0x4d200dc07b027a 0xac058411186de) (w 0x4f403d81d0826b 0x205c0bc8afc82ef 0x134454f41878e62 0x21cc1d080e9030e)) (q (w 0x3a6621800d1092 0x37408a870b19f9 0x16d4058418786de 0x1a8417f802b0dc2) (w 0x134418e832309d6 0x16413481868163 0xdbc0588131110e 0x1440068849110e))))) (q (q (q (w 0x29ac26886c509e6 0x6c0bb807b01d2 0x2a7c1c040e9827a 0x134403d8a6b027a) (w 0x33f209ec01b016a 0x2c408a870b04d2 0xf9a0bbc78f06de 0x139c33c85ab08b2)) (q (w 0xcfa0c3c31109a2 0x85430989050d76 0x61c5ed83f50ffe 0x1c2c3c281771282) (w 0x2c406e8115000a 0x4c405a836f0222 0x13cc02883f30f1e 0x134403d8a6b0d8a))) (q (q (w 0x33da002c01b027a 0x94c12540b5861a 0xe8416f83c881bb 0x37440641118dfe) (w 0x4fc62180590222 0x134454f800d04a6 0x14074801b00f6 0xec41628c8c81bb)) (w 0x111876e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,684605424456622165),(4,1004367593928802326),(6,57180443811881),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,477438740945084468),(18,8412530502476195242009),(22,515045322516465967765447049350),(23,7674638256168252850309),(26,1044953874766020741),(32,604186074354943536044875022504),(38,59379332644893),(44,11544109206),(45,119989023840511190087385094),(47,7969961801733610061959),(59,1035947774888738918),(61,477438741481971797),(88,26297272820381279485853702),(89,104465551245351),(90,127004935635091),(96,125906699329705),(97,1085495069048881318),(99,9445818456959444320409),(100,815232903663026213),(102,8043708269822064246824),(110,477438740945084480),(114,35667148993257142550298631),(115,981902380337037398),(116,1008864597627297877),(123,548888),(128,1085491218543354009),(136,1783483730917556241),(137,810733705034899477),(139,727944410248868926824579923974),(149,98966516727957),(151,1031423831812808851),(154,2028451434957370807081445693210630),(169,141300197097568),(177,1013402835159793812),(186,9003096601389706879145),(188,8264848494286016135264),(189,6678387949557095637084),(190,75564874335441879278264467),(194,1153027618821636253),(196,64878367359026),(198,1085493417432424617),(199,15503605935),(203,66498963705999737574629509),(205,98967322140813),(207,132503634845865),(208,1315893708569132548068715563213403113769811972),(209,981897982156111924),(210,9224412491528900444350),(212,981902929958592644),(213,51681207427091),(215,617050326775963686),(229,13745371881479),(230,1013406683718885509),(231,869298644079419559),(239,47832312815641),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(250,99517413433477),(254,1085494517078237350),(258,58034195140031098231717913),(260,1008898681883779112),(261,1324083581899038726),(262,1324114368627269638),(264,1040433780048076967),(284,1035925232752582793),(285,436895897461628953),(286,508963389520125993),(296,4538430527368699109414),(297,1013398437112578076),(300,1806001728584532012),(303,17614319690372888063741565640026431525),(305,6510190609),(306,18777495616067495370434125211292254252),(307,12483674284),(315,9445858992104333172870),(328,123708011520157),(331,1085491218409136281),(334,125906229469205),(339,4353900032388126728239),(352,140753663410348),(353,14610330271413866733609),(361,30225949706237499448532996),(365,132504104681649),(377,62129320009764),(380,382843355748802585),(384,262462633392378466706752110620),(385,106115691421877),(399,1153027619627016352),(400,1153027620096802976),(402,103366241058964),(405,475417640142792266402249818176),(407,12752167062),(417,132506655170726),(418,140754267390145),(420,8855247886883912065045),(422,58336611337101117405700117),(423,20273120537384713750988959751904575532),(424,8412399899736201928725),(429,130857387729111),(436,26296055164115835592810500),(449,103915996954781),(454,864795044384964763),(455,747659117976141924),(456,103915929854108),(462,12953575596),(470,8302034753243592204433),(478,1013402835629580309),(479,77379554359467530802897044),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,468396903785209861),(499,1459221259950268420),(504,722988418740655753939327975428),(509,1468220762757849094),(510,1468229558850871302),(518,1035945575865442438),(519,972869339471618183),(520,2292182188181057955849465059819566),(521,1062975419496824969),(524,17614238560735380151424584671998345233),(526,1044942874816946247),(528,8818075149170713075782),(537,4169450606598088564777),(538,127006345101462),(540,15053020595190753755202),(542,112709740839044),(544,18777597050402363529304283675741339692),(545,113809252466820),(547,1013409433303359641),(548,120406322233476),(549,4169432579004164341805),(550,8264952076524132671509),(573,60480052568102),(575,73753330478608783041462468),(576,132506654916774),(582,981897982155915292),(593,968366839355875478),(596,727944410248868925175312482327),(623,119861130453138),(634,51682885550102),(637,2150158270771006118245676865765422),(651,490943490231140372),(654,52232909922324),(662,59243416400319521383055493),(665,508966138500735047),(667,106115557138606),(674,468400752277233669),(677,2150173130585465956269840052797468),(681,15034196124),(683,106115557081245),(690,9445818463006959730857),(692,77380144857964065150599372),(709,47833520742407),(717,9445746397716004733073),(722,16108069005),(725,59379802447925),(727,1153027619291398301),(733,7248248891),(734,436895898602479641),(735,8560104498502420471974),(736,972865490711117959),(740,1062977070777794724),(743,1071984270166614182),(745,860287045972762772),(746,67623992074276),(750,5704917069),(754,9445858993754741416114),(766,1035932379846656168),(783,3837233542096905895941),(788,8302030241949530955840),(789,454899300049461268),(790,8295797712875854511016283685928964),(794,4169432590551519699012),(798,6778691661),(799,1013402835159793685),(800,13429734148748914294828),(804,73752924623204367514050724),(805,131957301805228),(806,130307430383788),(811,1648379043718479918),(812,1648378493358686254),(821,1080995317645164718),(824,132506655170775),(825,8560329680133324923046),(827,1085494518689226902),(835,118210252030105),(836,3959857188),(871,1153054008711487648),(882,1013416031178530973),(898,292185285143143903719556874287),(899,436895898602283028),(900,1769950938648330244),(901,1787965337157812228),(902,1153027620096827559),(903,1751958533056086060),(904,797194311400996900),(905,1823994134176776196),(906,1842008532686258180),(907,3984965149814021595204),(908,50581561843748),(909,292763115857453076),(910,3252489),(911,105015844151461),(912,3318029),(913,9003042540049216643220),(914,4362461201),(915,9445602264933125587089),(916,123709487759495),(917,3318031),(919,6678405983748827086872),(920,869283249036984348),(921,3318037),(922,11946786966),(923,19949416080169151068422148),(924,3318043),(925,132506654679176),(927,3219749),(928,3252517),(929,3285285),(931,3350821),(933,3252519),(934,3285287),(936,9003051565391419875492),(937,1769972931565568044),(938,32038858743756181790359570),(939,1783483730447679532),(940,508965588744806441),(941,1819512527466643500),(942,1842030525603495980),(945,1153027620096704657),(946,6107603004),(947,14352044320389790793794),(949,14499618272979467206722),(950,14942340130748496445506),(952,8301796029477522948244),(953,12148113558),(954,14905446628856040955950),(955,106115355779217),(957,106114818695303),(958,123710025072775),(959,67076048461901),(960,3252549),(961,132507124637873),(964,3252551),(965,3285319),(966,756690503667785768),(967,5704802357),(968,127008022667411),(969,14610298737421724516418),(970,1085491220020134095),(971,132506050896044),(972,4021845122213212553269),(973,73752740007131645353918492),(975,3318097),(976,477901076598062975933941399685),(977,56631627399206),(978,4362584123),(979,9445768899768605802656),(980,1031430429687914644),(981,80273342496875),(982,756685010740740136),(983,1026900988382969956),(985,80273342496852),(986,132504104640672),(989,864771401797632064),(991,1080944183911415920),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(999,127008962322503),(1004,972895727750684808),(1013,56631627014151),(1017,125906229502109),(1018,1008886589873487968),(1025,53332488593477),(1027,1085493419378417797),(1032,4169455102501000355844),(1039,132506654875825),(1041,8301958157414907936913),(1042,15053034108739421585474),(1043,127008962699433),(1044,1035932380047982760),(1045,810728206269186100),(1046,59380540940324),(1047,1031448024155627655),(1048,1085495068847775951),(1049,1040456870329131143),(1050,1153054008711315613),(1051,8781650096413811916950),(1052,123708011421849),(1053,62129185767492),(1057,3984965149811403989012),(1064,30225949706249592599814150),(1075,123314344729317302069723202),(1085,14757926742553046450194),(1088,140752387981484),(1090,3837377668281373466665),(1092,2150098844208105591415719610859524),(1094,2150098844208105591415721020260358),(1096,8892362091552226476165),(1098,47831507476487),(1099,8560262111843518054532),(1100,77380144857964065217847501),(1102,106115355779241),(1119,8892371098751481725124),(1126,1013429776952729733),(1129,73752739953073056796950624),(1130,463924093772251215),(1131,846776247090651269),(1132,531476438915391510),(1133,6383316631413488566420),(1134,4353900032388126875727),(1135,8302025743848535761056),(1136,53332152991769),(1137,382838957635182617),(1139,972895731106570438),(1140,46732801155094),(1141,140753462083795),(1142,66498963579883003948712076),(1143,51682885394454),(1144,50583374045204),(1145,123709488226454),(1146,270245118056046617),(1147,4353927054535982620742),(1148,8302034753247350628512),(1149,119307280056404),(1150,508967237945262128),(1151,119307280056406),(1152,1153058959735447742),(1153,1049444273005002792),(1154,1044962122311188649),(1155,47834460635158),(1156,8338793068526037368872),(1157,1044962122311327910),(1158,1040449725516685462),(1161,7583834157),(1162,1026943867390058592),(1163,137454927200428),(1165,9445818456959310102681),(1167,262470492037476332793191841836),(1168,132507191689388),(1170,9445818439365111021737),(1171,118210855846020),(1175,12819243073),(1176,689132662241525788),(1177,132506654974145),(1179,47834460618772),(1180,1080989265095893016),(1181,1040440926672175236),(1182,1071984270166769833),(1183,104465350074518),(1184,1564844),(1185,6641553030194527731764),(1186,725163659089313856),(1187,725165861937872960),(1188,999917878961815702),(1189,382843355748802580),(1190,127005405552775),(1191,77380144857964063808397509),(1192,8560158544446727987336),(1193,1153054008711389344),(1194,1085473624411127944),(1195,454896551270359060),(1196,62129185718332),(1198,7969714099905612644497),(1199,53198639728292136364343429),(1200,972865490711134353),(1201,130856783601854),(1202,62126769537041),(1203,972865490979594373),(1204,648564530192195625),(1205,9003029041897000100018),(1206,45633759518740),(1207,15089936610131060293671),(1209,2150190453584585897409895756611588),(1211,8855504636049311998088),(1212,2271899778577775274351287710793772),(1213,554002134774620196),(1214,8560081976655388745861),(1216,1126034062429536443),(1217,3837377660034230853670),(1218,5903665252851260653701),(1220,436895898602479645),(1222,57181383336013),(1223,633898146676441616215547707565),(1224,9445818464106941382829),(1225,62126769553449),(1227,16845750444),(1228,4362510384),(1229,67077793128493),(1230,62128917299217),(1231,810733700538114069),(1232,14026547292),(1233,15905800284),(1234,414377898519330836),(1235,22541666271249),(1237,10133643284),(1238,67076383940677),(1239,1130509071734243476),(1240,81919790981188),(1241,134153036538020),(1242,3837138962656239230993),(1244,1099004215777730733),(1245,50581897388052),(1246,414377899324776473),(1247,58035080926024056462180377),(1248,137454927200319),(1249,59379802611732),(1250,554002134774620228),(1253,6174695484),(1254,50583239688252),(1255,8892402629997261234384),(1256,382843355278901268),(1257,1098977826827509908),(1258,382835108740366361),(1259,71333560125763489279221905),(1260,66497856775238581375606917),(1261,53332622876701),(1262,140753931976897),(1263,468429892288651341),(1264,14966071388),(1265,1126004373065261210),(1266,9999425558),(1267,29138735923205),(1268,62870636653085369849487502),(1269,6174507059),(1270,50581561843732),(1271,12751913011),(1272,62870046267194771252543621),(1273,140752992084143),(1275,67077793423452),(1276,67077793030189),(1277,1044943978355105801),(1278,1013402835629580436),(1280,35738154770449),(1281,864776894657568821),(1282,554007631661555782),(1284,972895731106242695),(1285,4362469405),(1286,1031423831812767891),(1287,9445818464106941358256),(1288,13825794191),(1289,4353927054535982473286),(1292,46734747344916),(1293,1044962122512515238),(1294,117657945956485),(1295,66497856833787026402869393),(1296,131407143190700),(1297,633897844481704544924962390160),(1298,57181383303245),(1299,1040455223679320279),(1300,118761685827731),(1303,137454054727873),(1305,6510329941),(1306,13356122247),(1308,1071984270167023791),(1309,69521204589670400624230553),(1310,7248289851),(1312,73752444805181622010978437),(1315,8486358055704008655001),(1316,67077793423420),(1317,972865490711134341),(1320,12752142359),(1321,9003029036946714640556),(1323,127006345150639),(1324,972891882009985093),(1325,12953469094),(1326,1013428677844287686),(1327,9224412490427845296295),(1329,47834460299284),(1330,262472305868950137102397882384),(1331,1044962122311188615),(1332,1044962122310688903),(1333,51682885672982),(1334,124806717800596),(1335,1153058956312453295),(1336,8560316189676816998536),(1337,9445818464106740195504),(1338,1013428677844189334),(1339,8855139778500810653716),(1340,131956697014313),(1341,127005539614855),(1343,1031423832416747653),(1344,140754267127919),(1345,16040476847),(1346,12148138134),(1347,4353927054535982620710),(1348,8560329700476370092167),(1349,1013428677844287638),(1350,137453853196399),(1351,137453852549183),(1352,1080943079768596521),(1353,126459138875433),(1354,106114818867350),(1355,463926291520200745),(1356,12953493654),(1357,1153052359242662060),(1358,1080943081043664937),(1359,46734747541533),(1360,140753461821619),(1361,1071984270167023814),(1362,8855301925678172479529),(1363,35736879603729),(1364,1153054010657718444),(1365,1035913683047817277),(1366,140754267390015),(1367,262473514794756239832709087236),(1369,6510329885),(1370,35737685065757),(1372,17282012711237326575327518455906025508),(1373,14942340133497879494722),(1374,62126769553425),(1375,1080989266974941236),(1376,131956697014356),(1377,131956831232101),(1378,98966516015165),(1379,950352440175247492),(1380,14942159953224739758086),(1383,810732055700734004),(1385,132506655146153),(1386,4169432557562009690129),(1387,454896551270432809),(1388,1153027619291521184),(1390,1098981675319574661),(1391,1747442840008957956),(1392,564567155771003225575670390932),(1393,486445941139406884),(1394,262468981064678267941168398340),(1395,62128917282893),(1396,56826191711672146827321412),(1397,752191854459879465),(1399,123314603042287727034376258),(1400,6678428501746964791380),(1401,15944596389893),(1402,6510313563),(1403,125359158239381),(1404,62126769537065),(1405,62129588469808),(1406,761196308224721044),(1408,12148064406),(1410,5704458259),(1411,6510305365),(1412,62128917225549),(1413,207993875794555023565875363844),(1414,14966071381),(1416,118761685926095),(1417,3837386660635610390535),(1418,981897982156210240),(1419,7674638256169058181253),(1420,1787975785739788313),(1422,36876591371251481760538674),(1423,53332153114644),(1424,123314603042287727168626754),(1425,30225949706249592599789572),(1426,125351909720131),(1427,6510256208),(1428,876604),(1430,876636),(1431,132506655146150),(1432,106115489988768),(1433,4169432590551452655652),(1434,6510215247),(1435,8892362091551019008153),(1436,123314603042287727034359874),(1437,4353900032388126400519),(1440,6174507067),(1441,6174498845),(1442,130857119236286),(1443,1098981675319459988),(1444,8892199942722308931744),(1445,2271892348216903025082114740076560),(1446,14905446628855839596585),(1447,277330607695589446404865884176),(1449,12433582936723997425730),(1450,277330608654923736974124138512),(1451,72539681652918763341316112),(1452,3099395315889445421062),(1454,6174416941),(1455,4353900032388327940143),(1456,58830852235300),(1457,97866601734192),(1458,4353900032386247581734),(1460,8892344075504718184593),(1461,531472589483352083),(1462,46731995848709),(1464,9445818456958974501009),(1465,486445941273698340),(1466,6174548027),(1467,262473817100029646078455365636),(1469,4353900032388127006799),(1470,140750441906352),(1471,6107603012),(1472,9445818460808339390640),(1473,486445941273698372),(1475,132506655170758),(1476,1153054011261960382),(1477,1324083581899038729),(1478,35738154827823),(1479,1643872141999194156),(1480,132506655146199),(1481,2089338278454304056201834943021062),(1482,1085495069049110703),(1483,132506050896053),(1484,132506655113431),(1486,486445941139210300),(1487,118761685926023),(1488,53332622827535),(1489,108312969494662),(1490,532539),(1492,50583642480708),(1495,4353854987594685947923),(1496,1837515932202229766),(1497,999917328870719511),(1499,508963939276161072),(1501,1130537659036631188),(1502,4169432590551452655684),(1503,1080983771162443888),(1504,123314603042287727168667714),(1505,8560262142083711697029),(1506,7248511067),(1507,4362469421),(1508,1040453574210543766),(1509,999919528229519510),(1510,8560316189677488537798),(1511,8486470663838111170694),(1512,9445858997602965242062),(1513,972890232742617221),(1514,122060287959175),(1515,8523395679932774531204),(1518,66498484090639526938181777),(1519,1153058959735111855),(1520,1031430430090764457),(1521,15089670863666976956420),(1522,92365487054888),(1523,46734747344921),(1524,35667149065325183559516207),(1525,468429893161066573),(1526,753731),(1527,10404369013426366930965),(1528,1468220762757849127),(1529,33853944789819434383802372),(1530,2271899776764091374508365482336317),(1531,1044928033423687729),(1533,17614299395585093018868970260237697028),(1534,1153054011328946352),(1535,35738154803217),(1537,85767544643645),(1538,15905554492),(1539,10469777501),(1540,132506655056041),(1541,120411020517574),(1542,8302034753247350358161),(1543,132506655146182),(1544,454914145603756037),(1545,67102393219790921095675942),(1546,67077457584181),(1547,119859250946199),(1548,972877036053012613),(1549,1004367593928802374),(1552,77380144830940816776732848),(1554,999917878962176153),(1555,53332153090070),(1556,1080989266169634856),(1557,131404995559591),(1558,972895730300928153),(1559,6510313559),(1560,62128917282833),(1561,97868078956694),(1562,122602056753181),(1563,1260136400224025753728053108804600303205023781),(1566,51682885648406),(1568,67075914219597),(1570,12953469078),(1571,53332488675408),(1572,6510272592),(1573,6678478045741919027240),(1575,1080995317645303982),(1578,414377900465627161),(1579,508963939410550852),(1581,743153319124181084),(1582,1035925232349929606),(1583,9445818463007429894320),(1584,7969961813278951940243),(1586,508966138433806372),(1587,6510305367),(1588,6174548013),(1590,9445818456959444770976),(1591,1044962120431952038),(1593,508962287592579113),(1594,46731190542358),(1595,6510256195),(1597,436895897662758937),(1598,1153054010657718447),(1599,9445818456959444811991),(1601,8264830478786988376160),(1602,1071984270166999247),(1603,127558852821199),(1604,1153058959735447774),(1605,544759511306622050728527675525),(1606,1783483730917580844),(1607,1153058959532761136),(1608,1153054010859184318),(1609,292763116192899092),(1610,382841706011574301),(1611,1810499),(1613,1031427680908943508),(1614,4169450606599497809956),(1615,14647165178680061501444),(1616,1044962122310951047),(1617,35738288988177),(1618,8818075149170713051206),(1619,999917878962176135),(1620,1652879341253935148),(1621,8302034753247350726816),(1624,81919455436868),(1625,22541666254865),(1626,382828510261223441),(1627,9445746396616225120464),(1628,963856088674582614),(1629,9445746396616225054880),(1631,140751515803838),(1632,1071984270166909094),(1634,35737685082148),(1635,77380144799411770892746909),(1637,8560081978854747472005),(1638,1062977070777794597),(1639,53332018872388),(1640,120411020517526),(1641,97867675459607),(1642,752158315597078536),(1643,999919528296767638),(1644,11141300371),(1645,8892375602351109079176),(1646,531478088182808646),(1648,4362584117),(1649,12818325557),(1650,1044962118485704840),(1651,972865490711134343),(1652,118757994471559),(1653,12684107824),(1655,62126769479721),(1656,1648379043718479911),(1657,12953370774),(1658,8560262142083107987609),(1659,127005539770518),(1660,1013428677843796115),(1661,12752216230),(1663,125906229428372),(1668,125906229469332),(1670,1040424433796546693),(1671,8744801651410700206278),(1672,119860593524820),(1673,815235655193903188),(1674,127006546477225),(1675,127006345224361),(1676,531474789647925273),(1677,72241878047170970334658756),(1678,30830486412040401280090116),(1679,727944410248868925175312482310),(1680,127008962560169),(1681,262463237744553761983627837444),(1682,53332018757692),(1683,981897982155882520),(1684,1080925486777049109),(1686,51682885672985),(1687,720660063086346385),(1688,1013431976379072665),(1690,131957436235919),(1692,1153059506269577376),(1696,1031423832416788613),(1697,5838675976),(1699,106114818891945),(1700,972895731106496665),(1701,118209446748295),(1702,4362584093),(1704,123709488152729),(1705,6510329933),(1706,436895897126084628),(1708,106114684551229),(1709,972895727750684820),(1710,47834460299289),(1712,963855542610223238),(1714,77380144799411771630887057),(1716,152464114477142015958780054190553332850734),(1718,1071984270166507670),(1719,8412679160296561352741),(1721,19948751844240868136501252),(1722,32038674249289998237229062),(1723,1008926177124515936),(1724,262470492037476332790507159556),(1727,77378373754336014173970577),(1728,122060287959187),(1730,1044931881915957381),(1731,702607724915138581),(1732,85765463941141),(1733,8744747577974843482260),(1734,118211661512857),(1735,5838675988),(1736,14647012045846229434372),(1737,7932820611758193541265),(1739,119687567288493311217205314),(1740,46733271146525),(1742,534850246823776878918754173062),(1743,7248535643),(1744,15053052129185513586754),(1745,53332018872340),(1746,11878801468),(1749,262474119257666047147430658054),(1751,118209446723737),(1752,972865490711109768),(1754,15089828501747556081668),(1755,382835107062530056),(1759,584377824689863835931275337753),(1760,262460819671553603842240454660),(1762,15089914069593136472110),(1764,12752167078),(1765,7248240693),(1766,468429893160902701),(1767,16443228326),(1768,8560257638483614703761),(1769,2150190453584401461496005454520324),(1770,7248502869),(1771,108307734503444),(1774,122601385664537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f440da851512b9 0x6fc3e6413d9012 0x4f43b8813f836a 0x1c2c07c81310222) (w 0xdbc0588103022a 0x3dc00684d1153e 0x1b14279805102a2 0x37403d8a6b09a2)) (q (w 0x1600d80e9000a 0x33da00dc0170199 0x1aec482407b860a 0x2412058c61319ee) (w 0xcda066c7c70c26 0x227412440dd842a 0x3a60f88be10c32 0x1c52088c51519d1))) (q (q (w 0x33209ec0ff021a 0x183412240cd87ba 0x1c0441a4177842e 0x2c649d80b0830f) (w 0x36c2db83e30e6d 0x235c06087ab118a 0x151c370881d06be 0x189412b86270c42)) (q (w 0x232a0e8c8651126 0xfcc1fc88c51a42 0x232a125c4f916c2 0x188c10182150bb6) (w 0x176c1fe42c58c4a 0x82e3a6878b0416 0x363c400814503a1 0x82c43d80e111e2)))) (q (q (q (w 0xb1419d813109f2 0x189c36284d10d52 0x18943118255086e 0x2194182800d109e) (w 0x4c412541d1800a 0xb143a1833b03c6 0x744003800110f6 0x213c12786c509a2)) (q (w 0x144328305001a 0x7c45b088c48003 0x296c43c41d183a6 0x189c31086e106de) (w 0xbec006884f058a 0x431286270d52 0x600284d10d8a 0x1724002c5a50085))) (q (q (w 0x82e13d8940801b 0x1fea125c337047e 0x1092127c8170212 0x14da162c4b907d6) (w 0x156454643819a8e 0xe06182838087fb 0x17aa21bc40d084d 0xb3c1d9445b8cbe)) (q (w 0x184c2038a708907 0x16de0db83c08b5b 0xc92317c9c513ed 0x19ea32fc1230706) (w 0xa2c133467984d6 0xc1c0f482668e87 0x10423a6c329064a 0x28341eb44118c72))))) (q (q (q (q (w 0x153c00c47238e46 0x11e453247698a9a 0x19ea3b8c67f0cf6 0x6123c2c67f08f2) (w 0xb5c53941858376 0xfa42e4478b8cc6 0x14cc25447c18c86 0x10b4242840c8953)) (q (w 0xfb42e447e58852 0x1440ec61903e6 0x252a002c1f307da 0x28d41ec48598056) (w 0x21ee3068ce490db 0x22a62a18531123d 0x323245acb8f0c81 0x1c2c64648c7993e))) (q (q (w 0x23c625d869491cb 0xf2a482c6450d29 0x35e2487c1b30aae 0x173a1fcc3f907ea) (w 0x244619b830b1442 0xc8a48cc61319c9 0xf1a09ac94b026a 0x1c342fe491d8eee)) (q (w 0xaac19e470d866e 0x24a617f89d49247 0x172a495c08f1309 0x22e2496c3ed03f2) (w 0x30a249ac8490c0a 0x181c410493b94f2 0x2274123495b9012 0x230430088b892bb)))) (q (q (q (w 0x25d633385ea92e3 0x20124bfc6050ff9 0x20f24c3c7ed0c0e 0x233a4c5c8690c0e) (w 0x19aa4cac84d0c0e 0x17ec46149a9854a 0x8444ba49b79192 0x2142d6421184ce)) (q (w 0x25d632e8c848b5b 0x171a4e2c5f916e5 0x160a020c04104f2 0x233401749c7893a) (w 0x1dd615e8774919b 0x11024e4c6671471 0x75418d44418ca2 0x276609089d893eb))) (q (q (w 0x8e2294c5290301 0x143c5134239853e 0x281e2ba8bca93ff 0x1f02506c3051a81) (w 0x1bec5b847c18c2a 0x1d663038758942b 0x24b21d6c1bf0759 0x183c4ba492d8d82)) (q (w 0x285e1e98ae492eb 0x2c8a510c4d71a31 0xf4468e4a27879e 0x21461e888509457) (w 0x254a0c3c1bb030d 0x4e41b449538dfa 0x16048800486d3 0x2aba3c5c6fb0f15)))))) (q (q (q (q (q (w 0xf446d54a2d879e 0xefe37f83be9463 0x1042391c6c10e45 0xf441fc44118c42) (w 0x1106311844087f3 0x18b251ac5f91305 0xcac4a3462d8d8e 0x251e50b8bfa8657)) (q (w 0x1e82428c04b10a1 0xde46cc47a1837a 0xcae0d9832a946f 0x1a2a0bdc60102f5) (w 0x1adc19f4a3f9a36 0x12e425780129487 0x19666548658948b 0x29360b98af70849))) (q (q (w 0x56c527c069084d 0x1fb4084880894ab 0x1ffc084881a94c3 0xb1c15e875c94cb) (w 0x212c2fb884c94e7 0x17fc45d4a7d9526 0x17fc3ff4a8d9092 0x25fc3f64aaf8fda)) (q (w 0x17ec2ff885292ff 0x213c30388d09563 0x2b2e35d8338956f 0x218a566c3f3120d) (w 0x22ea568c8610bee 0x17dc3ff4915922a 0x17dc40c4adb8ffa 0x6400983dc95cb)))) (q (q (q (w 0x2b0c4db4aed802e 0x20643008820936f 0x1aec18582109587 0x2bde10a8941066e) (w 0x218a57fc3f319b9 0x2222581c8690bf6 0x18ae315832303c2 0x27ba106c0490419)) (q (w 0x1dd41da4b0f8726 0x181442147758762 0x2c6e66983b09087 0xd8e1b183710eb5) (w 0xc721b8c30b067d 0x9ac1db4b2385fa 0x3442595c36b0646 0x10fc2bc4b3d8982))) (q (q (w 0x135c27b45798876 0xb2c16787d089af 0x2d60a080b4967f 0x2d4622f8489002d) (w 0x2d6221ac39d0869 0x23125acc32305fe 0x1af419b4b5b8bee 0x71c04b824696c3)) (q (w 0x7a41934b67841e 0x2dc6083815c96df 0x16525b9c56d1911 0x19ac37b4b79895e) (w 0x6be15981ae970b 0x1bd25c7c55909e9 0x26444a040098012 0x14fe29f85849737))))) (q (q (q (q (w 0x11ea5d3c2b50769 0x35a111c9c50446 0xb741334bab8566 0x836106822c85bb) (w 0x1de25d6c1bd0791 0x840f3425984b2 0x294617d8a508ef3 0x221229fc4a10a7d)) (q (w 0x2d660ed8ad716b2 0x36d25dac21b18dd 0x1cc5794bb980e6 0x2f2e03989e695e7) (w 0x2f6632883f511ed 0x28c23acc75911a1 0x14627984f700a2 0x28c625e84b30035))) (q (q (w 0x13c61f984f114a9 0x1c5252ac36d0761 0x1efa5edc10b01fa 0x17125fcc0850122) (w 0x201222fc46308be 0x21d25fdc7ff0bf6 0x2082600c8770bee 0x21da60ec81b0bf6)) (q (w 0x33ea60fc87d0bf6 0x21d2611c95d0736 0xd8a614c87d0c02 0x12ec00943639592) (w 0x13645d744b18962 0x30360dc8c0c975f 0x37224f1c39b13c5 0x2043fa4c39842a)))) (q (q (q (w 0x123e247866a9877 0x290c28682ab0bce 0x290e37a86f70d6a 0x232c4688c091165) (w 0x5244864c3f909e 0x15c42878504921b 0x17a44c782669887 0x1acc36886d3172a)) (q (w 0x1bf432d881f0de6 0x209c462498f8742 0x209e4688ab70c02 0x2e5651786b51885) (w 0x22f45968539114d 0x22cc2018b95189b 0x19c44134c519196 0x32243598b90904f))) (q (q (w 0x15c44658c538df6 0x7460e8824098b3 0x18340e88c1510c9 0x74610a86270c42) (w 0x8fa631cc590eb1 0x213c159821503de 0x1a4468875915f6 0x1d66465815b18b2)) (q (w 0x8540f7824b0649 0x318c626424b860a 0x1ec43c884f18b3 0x318e45988cb1532) (w 0x31444598c5910f1 0x100c30985ec98b3 0x31be4f28a7e98d7 0x21e457d82b303a1))))))) (q (q (q (q (q (q (w 0x213c10a838f18a2 0x232c462882718b2 0x305443c41d19166 0xe3e313862118a2) (w 0x7443008605187d 0x94125884e904f 0x56c07c88bd00d2 0x20043d581570eb2)) (q (w 0x4c40a4814b029a 0x21946288c6310f2 0x7442d48827071e 0x178a0e8c8cb1166) (w 0x188c4a482030d86 0x15c46a883f30c4a 0x234417189408497 0x17ec19b884f1b0a))) (q (q (w 0x176410182270be6 0x1894311815b0bc6 0x1bd419882278d86 0x1762198c1310df6) (w 0x188c19888d10bf6 0x14141f986c30c4a 0x15c46c08ca70f56 0x1adc11343319516)) (q (w 0x14141f981310662 0x15c46c08ca70f56 0x80c2f143319516 0x188c1f985011292) (w 0xe3e2b886c30c4a 0x56c087804b0e6d 0x89c3548b0502ae 0x4c40a687ab003a)))) (q (q (q (w 0x133c453838f14ea 0x189c6c083310d7a 0x1b0c449862504ae 0x744626850f0ae2) (w 0x14e437142279166 0x89e113880084af 0x31340a485110495 0x74645981d1044e)) (q (w 0x1412113c65d1545 0xd41eb424b8d5e 0xe3e4b684e88663 0xcfa280c6311829) (w 0x116432045e38292 0x11dc35184f28c47 0x180c33d462591ba 0x4dc38a47378c66))) (q (q (w 0x279c3acc4390266 0x224e55683b0904f 0x4d635382ff0269 0xd124b6c065067d) (w 0x3ac54c49e78ada 0x2ab60a58c449547 0x2de257dc3ff0a09 0x143c57d4b798ade)) (q (w 0xd41ed4afb8ade 0xffc57d8bd51b02 0x30fe2b7850f095e 0x1dc1eb81a9117d) (w 0x5c00c8013177e 0x1ae42f84c4d8a1e 0xf6c52e45f18a0a 0x10242f44a5d87b2))))) (q (q (q (q (w 0x7c0ab4c518cca 0x2dd43ab401f82b6 0x125405d4c5998d2 0x5740238b768177) (w 0x35a631cc1102ae 0x2543e94c718386 0x27d61bb89f498f3 0x13a40238023142d)) (q (w 0x285e0ab815d09da 0x56c024804b0bbd 0xaf45aa47eb8fd6 0x1af42824c818576) (w 0x326629c87b2990b 0x21c264fc3e91275 0xca2654c86f0002 0xc441af83751262))) (q (q (w 0x265c1aa85e49263 0xf241e2827b04ce 0xb6a1aac3a113e6 0x6c43ed45e58616) (w 0x1b8c3658410995b 0xf12657c5411686 0x53a65ec1bb0aae 0x14042e44cc381d6)) (q (w 0xc8c18e81d30d42 0x23461d4cc986de 0x334e147891e9877 0x33762bb85750345) (w 0x144c2118a090661 0x8b2198c4030f22 0x27160eb89c504de 0x1672504c36f075d)))) (q (q (q (w 0x43d94cdf8a22 0x33a6165873699cb 0x20da655c54f1955 0x16a248c491092e) (w 0x1354274405b8206 0x33b64e584e8906f 0x337e37f857119bd 0x2fc62ed8bf10bb1)) (q (w 0xc725e2c52f1789 0x270a36dc6a10db6 0x4246764cf78a72 0x34062a3835f19fb) (w 0x28662a389cb1431 0x340e1ed83d91885 0x992682ca330f65 0x1ecc1da8ba5057a))) (q (q (w 0x3414489855d0ac6 0x340c6bb83cd0f56 0x996224843d0886 0xe541cb875d1641) (w 0xf343d58c991226 0x10f42218d7704ca 0x9963d98d030892 0x1c4a683c52b0dc5)) (q (w 0x1232685c0ff021a 0x1236084882b0f52 0x1ea63c9878917e1 0x34661e2871f0795) (w 0x35da68ec69f13ed 0x110c2ac85711a0a 0x1232682c43d0892 0x55c3d980f911d2)))))) (q (q (q (q (q (w 0x11242218265162a 0x34142868131087a 0x349a132c3db07b2 0x112422182650292) (w 0xf64682850d087a 0xc94415426587b6 0x74c18c80f906be 0x14e459989c30dce)) (q (w 0x340c6bb86330f66 0x180421e84490886 0x3392132c2650f5e 0x110c13280e70c0e) (w 0x210a246c449087a 0x17ec06648438c66 0x12343d683d90002 0x112413280e70f66))) (q (q (w 0x329a066c443087a 0x70447c448d8ad6 0x339625e842691f3 0x1dee182877b1531) (w 0x341608e81250f89 0x349e0a081450f89 0x1c12695c0fd0e11 0x3702382c5a3054e)) (q (w 0xd2c55c822904d6 0x2c38283b70762 0x2a1a1a5c5a30006 0x78c11284330cae) (w 0x1b643e1873d144a 0x2c3ae870f123e 0x2fa2005c3470006 0x16e2112c5a3054e)))) (q (q (q (w 0x3734112800b0db2 0x1aa40c4851f0696 0x56c0ab80fd01c2 0x27ac56b400b8b46) (w 0x168c2fc8b7a854f 0xca4339874c868f 0x147e29e85848697 0x155a113c409044d)) (q (w 0xb2c50442d985b2 0x1c163508a488ce7 0x1d3654a830b04cd 0x2ae613a826f076d) (w 0x2fa610a8d1712b9 0x345e07580f10321 0x1b820c0c5270301 0x18b423e8719104a))) (q (q (w 0xbfc477810b09f2 0xc6c19186a10d4e 0x18ec37342ff8d8a 0x11dc256452786f6) (w 0x662256c5850b02 0x335a0c9c193071a 0x100c45f438d8ad6 0x10b425c89768ad7)) (q (w 0x2a7a316c3ed103a 0x3b41ec463b8d4e 0x1bec5c0403d807a 0x207664683b481db) (w 0x209629c85dd0b09 0x1a5245fc64711e1 0x1422478c6430c2e 0xffc00949778286))))) (q (q (q (q (w 0x11840d141a98352 0x322a243c523090e 0x5aa291c43f0a9e 0xac405e4c8b8242) (w 0x288e51186f28563 0x335e0a381431055 0x1ea65848b7b0f51 0x34ce25a84bf0345)) (q (w 0x34de0a6814b1055 0x32ca69dc0351055 0x6ec3f787d30226 0x25f269ec1c10386) (w 0x26a41e1497d85d6 0x32fc2ce49a98de6 0x198c45f89969a7f 0xb6c5fe86930346))) (q (q (w 0xf0a6a0c6d30da2 0x2b644874d458bca 0xb344da4ad98366 0x16bc16c87629a9f) (w 0x218c2f9898e85b3 0x337a2d7c0010bfe 0x355e1d4885f1286 0x15646afca3310bd)) (q (w 0xce435b86f5145e 0x16bc42e83a10292 0x15642b88d5e9ac7 0x359e2d7885d1abf) (w 0x15746b5cb190f25 0x215c5198b2708ee 0x358e6b187ef10ca 0x358c42f8d3d18d9)))) (q (q (q (w 0x1b4433081a3089e 0xe846b383450dee 0x30822d7c5af10ba 0x33742834c218976) (w 0xac624b82b099bb 0x216a24bc4c51605 0x359e42e8d638002 0x14ac4d04d718a22)) (q (w 0x30926bdc85f1af3 0x35743f74d7d8a26 0x4b44fe4d5d9016 0x357404c862d1b62) (w 0x68c4c58abf0a9a 0x118442e84af098a 0x164c2c7885b0be6 0x27fc0d145939af6))) (q (q (w 0x125c2c98d5d895e 0x217a2c9c4611af6 0x21746ae8d838b0a 0x14ac24c885b0002) (w 0x15426c2c59308c2 0x13146c14d95888a 0x2f426cdc4991b33 0x14946cd8d7b0b22)) (q (w 0x121c29584850352 0x68a243cd8508c2 0x121c23084af1816 0x14ac24c8d830a26) (w 0x1764428815c890f 0x1b7c4fb86390882 0x13b434f86a309aa 0x44c5a1852709d2)))))))) (q (q (q (q (q (q (q (w 0x14642a6885b1016 0x35e442f84af0346 0x1184295885710d2 0x361443186c30b26) (w 0x12646cc84870fde 0x23ac47344878a56 0x33e3bb80ce8a4b 0x121e2c984871acd)) (q (w 0x1492241c4830fa5 0x1092242c489090a 0x161424c84a718f2 0x139c08983df0a26) (w 0xdd40c189cb19da 0x1646000885d0a8e 0xce40df83930905 0x33435e808f02e2))) (q (q (w 0xdd46c08c250292 0x21742b884050a1e 0x442e8d510002 0x164e0898cec8907) (w 0xffc37186c917a1 0x1c0c2c085590b22 0x19b41d4848310be 0x151c2c9800110ba)) (q (w 0x1642241c18306ea 0x442e84830806 0x16446a8885e8b23 0x442e84830806) (w 0x60c1ba85470b26 0x164630d8cf48907 0x13a42c9c0291459 0x276c40548e789ce)))) (q (q (q (w 0x1af4199850c99eb 0x35e629589e08667 0x1a8c28283f30bb1 0x2c6441e4d7b899e) (w 0x202c08987069b07 0x36160a48c448e0f 0x360e3f788571b05 0x36661f580a908e1)) (q (w 0x4c43f7811302ad 0x35fe1788d7e9b37 0x30ba113c609044d 0x121c2cc4da78a82) (w 0x52c19d44878b3a 0x156c4734da9861a 0x1bfc24348e789a2 0xf026d6c5711b57))) (q (q (w 0x1b445e84db38aae 0x2e2637e8b889b6b 0xed41db839709f5 0x6e42cb44fb974a) (w 0x248649089169b73 0x148a27ec4fd0df1 0x460da80110242 0x32c06284a50135)) (q (w 0x1d6c3858721015e 0xb3c1cb8395191a 0x2d7c3f58d228137 0x34aa057c6c30b46) (w 0x1adc19b40c58216 0x11d431240cb8df2 0x5140a087b2894b 0x18963568b2e8a47))))) (q (q (q (q (w 0x1c864cd86a113e9 0x2396099813711c9 0x1c3a4fac1331b21 0x289a597c397072a) (w 0x2d7e27584e908ae 0xcfa691c40714cd 0xabe10d8a39055e 0xd4e18283530651)) (q (w 0x3bc1a980f5065d 0x169c1828a530d82 0x3d612e82610d82 0x621a9cc0310dd) (w 0x3bc35f8c870da2 0x171c2338285065a 0x86c13381f70b96 0x3d436083050b4e))) (q (q (w 0xcfc37786be9473 0x1b0418280eb01de 0x3be2d38a390bd6 0x7dc2e382850659) (w 0x272413346ef8d82 0x169c07a80ef0dde 0x24b41ec40ef860a 0x17ac2f4821d01eb)) (q (w 0x2e8a51cc0ef0b4e 0x192c23f85c71a46 0x265c35f84df087e 0x3bc36083050b4e) (w 0xf5a21fca390cb6 0x1bbc2e5803f1a46 0x1b0418285a703ee 0x10fe21f847f81de)))) (q (q (q (w 0xabc2f6806301e9 0xc142d3843f0436 0x3343df40f581de 0x102e2058a66855f) (w 0x171c009865d0c95 0x169c1eb8ba307de 0x196c3df443f8d82 0x10fc2e581f904ca)) (q (w 0x86c23f826712d6 0x1b0418285ed0bd2 0x169c07a840b01de 0x86c22d864a84cb) (w 0xfbc009896b04ce 0xf640fc85cb0b8e 0x3bc360830508fe 0x99420485a70816))) (q (q (w 0x1732077c60b01ea 0x3d636081f907de 0x9964558001116d 0xfbe36081f70c91) (w 0x1b041ce85371371 0x10fe0a28a7a8817 0x116e18289d30e69 0x33f223fca611431)) (q (w 0x49c15744df8a8e 0x2a44552411f823e 0x22ac0898a768b9b 0x192e185871e8c93) (w 0x1b9c1478455123d 0x31a45ba83b70762 0x1acc36982108cbb 0xca418480cc8d7f)))))) (q (q (q (q (q (w 0x1bbe19286c103f2 0x1b0c3d18cf111ed 0x25ae0dc8b688f7f 0x3b464482a1132d) (w 0x1bfc2b88b848543 0x26e66a383a11a2a 0x1be240ecb191039 0x28e6364869d194a)) (q (w 0x265205dc2ad0175 0x52469342ad9562 0x24fe1cf893e932b 0x27623d0c25d0f41) (w 0xe145b749d98362 0x299e0e08cde94a7 0x2de24f3c6d113cd 0x12542484a778a1e))) (q (q (w 0x123626d848c8923 0x25da24ac6151841 0x143c2b5497789ba 0x12162bb84848ad7) (w 0x2f62205c39f0815 0x12dc59e4aa58d8e 0x17e0a2805e896f 0x1492558c4b91ab9)) (q (w 0x17e44e245258aee 0x129636384a48bf3 0x35ea12ac2551901 0x24431649c58d32) (w 0x95612a8d688c5b 0x1faa59ecb2d18b1 0x2cb432e47eb8bee 0x2be2fb80ae8cbb)))) (q (q (q (w 0x36406882a30179 0xe7444e85be96d3 0xe6e10a8c390736 0x4b22dfc4c501d9) (w 0x2a7c561412d8522 0x4b43168121157e 0x134404c8db102e6 0x70428a80010be6)) (q (w 0xfc5668428825b 0x4c40b980010be6 0xfe28a81c102e2 0xabc20780630bd9) (w 0x17cc0b88db1007e 0x24ec2d381c10a2a 0xfe000812d055a 0x5b408d8a9f12b5))) (q (q (w 0x23c04182af0282 0x70428a84d1007e 0xfe000812d1316 0x449d80ef0559) (w 0x26dc2d682ae825b 0x2644fe80e91b62 0x70401f8c19025a 0x4a201fc0010a2a)) (q (w 0x17b2094c03f0522 0xdfc094834b0d5a 0x101c10b894d12ba 0xabc04280e9136e) (w 0x2b0a094c0010be6 0x4b649c86e517ce 0xfc00084d10e46 0x4b200ac129002a))))) (q (q (q (q (w 0x99a096c00109a2 0x1b045f08a53127e 0xc2400a80eb025a 0x4b200ac03f0252) (w 0xfc00a809101d2 0x5644288906802b 0x24dc26884e908ae 0xfc148812a81d3)) (q (w 0x11f45164129802a 0x241c0748a6b0006 0x44a074c1390007 0x2a7c60e412b8522) (w 0x13440008b030522 0xf640798a5a825b 0x348405882151a46 0x542f9812d0b4e))) (q (q (w 0xee40ca412d8002 0x3cc19b81bb030a 0x85456182af01e2 0x26dc53188330162) (w 0x4ac274852b025a 0x401f80150252 0x7ac1ce401589a2 0x144db891917d2)) (q (w 0x42f980150122 0x14c407440158252 0x43c49b84e908ae 0x261c2d480ef1316) (w 0x5449d8ab7055a 0x5600084d1007e 0xfe43e8607107d 0x43c079cdd71991)))) (q (q (q (w 0x262a094c0010be6 0xab4094812b81de 0x4b6000803f1276 0x449d812b0559) (w 0x42f980f28257 0x1c643188ccc81e7 0xdbc1ef84e50b56 0x64c13f8198830b)) (q (w 0x362c0c941958336 0x225c0b541938b4a 0x64157416b8836 0x165c643877d0ada) (w 0x172464f83ed02d6 0x139c29581950326 0x6d407980f9030a 0x4ac1888a9f12b6))) (q (q (w 0xfc09689870a2a 0x134449d82ad0b4e 0xfe00a80010be6 0x3cc4db412b93fa) (w 0x10a42038c1f1606 0x48449b82af07be 0x111c09580f90236 0x145400a80010be6)) (q (w 0x298a095c03f0132 0x460e812d877a 0xfa0b5c12b007e 0x5dc066412d825a) (w 0x20840f8812f125a 0x169c04c85f31016 0xfc000812d025f 0x3ca0b5c16b0256))))))) (q (q (q (q (q (q (w 0x5ac51b880d077a 0x5ae095803f002a 0x4ac0b5812d1585 0x4c40b1412b8002) (w 0xf7c21483f309f2 0x298c2a380f909ce 0x1b1400085f309a2 0x4b601f80990a2a)) (q (w 0x4bc09f836f12c9 0x203460e8ac31042 0x4095812d036a 0x1fc2095c03f002a) (w 0x115c298887901d2 0x134449b84e901e6 0xc3458d40e98b52 0x348c1f987c909f2))) (q (q (w 0xdbc2d38d21042a 0x3e408780050fe2 0x42f984d101d2 0x1b1400a803f0256) (w 0x307c0948bfa800b 0x540958001000a 0x4d409d8002800b 0xc7449b84570b66)) (q (w 0x26f43b28b290646 0x30a449c836f021e 0x4ac000878f000a 0x4c403d4005802a) (w 0x2afc0ab8015936e 0xfc0958939000a 0x162c51540e98002 0x11f4074810d01fe)))) (q (q (q (w 0x174400a890714d6 0x449c89b7157e 0x56002803f0256 0x5401f87cf120d) (w 0x147422b800281d3 0x2c0c14e893709d2 0x13440008a6b01d2 0x542d48005007e)) (q (w 0x3bc3f740038272 0x14095800117f6 0xf7c65840e9802a 0xbec4658751065a) (w 0x17ec36081f106be 0x23444328b290312 0x1400a80e90006 0x134400086c5007e))) (q (q (w 0x1617389048007 0x1b542ab817f13c5 0x1c040e080c6802b 0x13a45968592807f) (w 0x2fd45d440e989ce 0x10c429887651baa 0xf645c340f389a2 0x6400b80130257)) (q (w 0x190c32d89ce825b 0x42f98975025a 0x4b62d38003098a 0x4be37d86d116e5) (w 0x206a096c003025a 0x31c3f181b5154e 0x17fc3ff85151aca 0x21dc2ff883e827f))))) (q (q (q (q (w 0xacc17183b502c7 0xe4c4a0864518be 0x279c368856d0dea 0xc00085f30df6) (w 0x250467d416b825a 0x5fe1b98bfe82ef 0x16160800510ed 0x7dc33087c100ed)) (q (w 0x4a443182c11322 0x1ffc37d8ddd000a 0xc26280010be6 0x6a002c16b025a) (w 0x198417182790f82 0x1314322899118be 0x17fc2f982c10253 0x19141718c5e8313))) (q (q (w 0x53c18583388327 0x15cc3be801904ce 0x8d467d819e832b 0x4a40ca87c1092a) (w 0x1e2c0c485f30bfe 0x65469687ec832b 0x4a40c485591282 0x5ac00185f309de)) (q (w 0x1bec00080050bfe 0xf7c59b40058006 0x14ac27984e707e6 0x70401f891b0ab2) (w 0x1e52094c4d10e02 0xfa4273801b0a56 0xfcc0808b3707be 0x5ac00184d109e6)))) (q (q (q (w 0x42ff80050a2a 0x1bec2ca41898d8a 0x145400184c50a56 0xda20cac559000a) (w 0x3a422c86e706ea 0x614483840d08e6 0x336c0b183f30106 0xf7c0148297166e)) (q (w 0x6240ca84e909ce 0x1b1427780f30252 0xc33685f309a2 0x1428a812d0b52) (w 0x190c51f40e98002 0x4c431f412987d2 0xfcc1ef8907126e 0xc0b1c101052e))) (q (q (w 0x4fa0cac0050313 0x54400085590df6 0x3a40ca884d000a 0x14209fc003025a) (w 0x139c03b854308e6 0xfcc59b83df07d2 0x1b14079813f09e6 0x16a4001866d09a2)) (q (w 0x3a4465800502d6 0x15cc03b4051825a 0x21dc380803f0252 0x1428a80e900a2) (w 0x17cc277812d02d6 0x1600184c50002 0x24dc0ac83df149d 0x241c1f980010be6)))))) (q (q (q (q (q (w 0x1462f984f0807f 0x4f45158b5b0871 0x14c42a1815b0096 0x3fc02883df09ce) (w 0xf4423e803f021a 0x1314268890714d6 0xfe00080050006 0x375407985b11751)) (q (w 0xfa028c0010a62 0x58c56d403f8272 0x1453e8003007e 0x323c3f8403f8002) (w 0x2644159881f0d7e 0x131432d86fb01da 0xc00085f30312 0x306c2ca4077807e))) (q (q (w 0x1a2c687846b07e6 0x145432d86fb0ad2 0x1344362807712fe 0xc26280010be6) (w 0x15a2002c03f000a 0x207c0764077929e 0x265c14f85ea81d3 0x377464440f38d66)) (q (w 0x196c37d80ed01e6 0xc26280010be6 0x2642094c03f000a 0xfc094865b0df6) (w 0x42f98003098a 0xfe00982ae8007 0x89c4ff83e91899 0x4a633685d10ad6)))) (q (q (q (w 0x4b61ec83db1a91 0x4fe45c8a971175 0x58e365851b0dc5 0x245a0b5c26b0b71) (w 0x62612e82610cd6 0x21c20cac39d066d 0x23d20cdc86f0006 0x51c3fa421786f2)) (q (w 0x182c48542278286 0x4340ac42978b4e 0x12e42ca415980e6 0xa7e0ba8266853b) (w 0xa7a1a5c14d067d 0x312214fc6bb0616 0xa6c2f04369894e 0x11b406c437f852a))) (q (q (w 0xef60478c8a8773 0x103e21184651799 0x90220dccab0351 0x10c60f88be1113a) (w 0x332a223c5131791 0x7cc124446d8122 0x146e57f8b8689e3 0xbda28ec3e919c9)) (q (w 0xf1413d8a231a72 0x10322b4c3a10792 0x1bf45c0456b8c1e 0x49408e886c8b17) (w 0x158c3b64593860a 0x16b63558bba8b4b 0x16c60a3851319cd 0x33e22d9c5630f25))))) (q (q (q (q (w 0x2e0a316c5110286 0x854611463f8bee 0x13f661584fc8d17 0x1b560ab8bb902b9) (w 0x147a372c2bf178d 0x156c21c872395de 0x19323a8cda10abe 0x216a143c28708de)) (q (w 0x1c0430d883d0b5e 0x1df64b787c288df 0xff62bf83fd0cf9 0x1e2e42e800310b5) (w 0x1bdc69989910541 0xa8637d865b025e 0x18b466b83db19b9 0x40442e83e9080a))) (q (q (w 0x145441e80030b22 0x2b442ff880710b6 0x17cc1508863092e 0x35f435a88928203) (w 0x15c424381b5158a 0x36aa150c6fb1ae2 0x121e42f88551286 0x258224bc2cf1415)) (q (w 0x1d9c56f4591837a 0xa6c12f85b88f2b 0x29241d7869d0d96 0xb2c39b84790b76) (w 0x180c3198433144a 0x1fbc4d387d284bf 0x165c09881b50372 0x15c4558850f0a16)))) (q (q (q (w 0x100c295853910be 0x33542f843af9ace 0x1cdc212864f00d2 0x18cc301871707be) (w 0x2ac428784030596 0x202c1d78d670ae2 0x1bc22ddc6030906 0x1cdc364864f161a)) (q (w 0x16ec42f870313ee 0x216c241880b075e 0xea443186030cda 0x2c6464645bb8596) (w 0x151c1d7880a8f87 0x1cdc23c867e875f 0xc043b782b90ece 0x75c366810906fa))) (q (q (w 0x2b8c4fb86e71386 0x219431e8dd5075e 0x218c319860310ae 0xc063f7885b0b76) (w 0x355a1bec6031ac5 0x216c2dd88550a72 0xebe180837d10ba 0x129c38b8c7914b1)) (q (w 0xebc20185131aae 0x215443186330c06 0xdf442e885b0b76 0x10921bec4990602) (w 0x31e41ef84030a26 0x126442d84a7177a 0x180c1be867e875f 0x35c46d6437d8c66))))))))) (q (q (q (q (q (q (q (q (w 0xdf416687d3037a 0x16ec42a8d670602 0xebc2c242cd8c06 0x359c166885f0a72) (w 0x216c18088630c06 0x18cc1118736859b 0x11046ea885a8447 0xdcc2198223144a)) (q (w 0x215c432825f06ca 0x215416686330c06 0x194c10385da84bf 0x1bdc2b88d66840f) (w 0x147a180c3a10dfe 0x14e44fb437d88a2 0x2f1448f87950d9a 0x21941be83af8c66))) (q (q (w 0xc0442f437d90ae 0x774327865106fa 0x3194103822303ae 0x18cc30186c30c7e) (w 0x75e12f82cd0b46 0xb720eeca830bf9 0x1aac378420785d2 0x97e23185c88447)) (q (w 0x247a166c0911785 0x2546ce42dd8ac6 0xdf62858301880a 0x2c2a231c43b1b29) (w 0x19046ea451f96d6 0x34322ddc7b90872 0x1ac414f460383d6 0x2ac45148d3a853f)))) (q (q (q (w 0x15bc69847178a1e 0x87441544098812 0x85430180b08adf 0x9f420940b180b2) (w 0x2bdc0f6824110f6 0x183610a8d210c1a 0x2fda3b3c06902b5 0xe4c0ad83b500d2)) (q (w 0xc3452d80dd10aa 0x180c567882b0fde 0x1834309883315ee 0x2c610a80b10262) (w 0x359a06ec06b0e15 0x180e058883d0c0a 0x359a306c6ff13cd 0x22640d1476f9316))) (q (q (w 0x1f3e32d812f0df6 0x20ce13389971301 0x1be447386c90efd 0x14e427985590abe) (w 0xfcc42f885b09a2 0x1dbc32d8b870f9e 0x2c4432860b190e 0x21842d3885d0d8a)) (q (w 0x357c5cc46038c06 0x2684213476f90b6 0xfb461887d30116 0x2184305871710be) (w 0x3c058883d03ae 0x1c5c42f85390806 0x21a40eb88610c16 0x2c441e84030ede))))) (q (q (q (q (w 0x14320ebc85b001e 0x75c301471794be 0x16be37e85ae83af 0x1c0a3bfc76f0c05) (w 0x143c42f47cf8af6 0x34dc5eb8a430f9e 0x357c3bf860303ae 0xc342b7477f8c06)) (q (w 0x75c69b8c4519e6 0x75e42d877f0c06 0x2e9441282dd1465 0xed415a82dd960e) (w 0x20f4134885710ca 0x25041d0885510b6 0x15be05881d70726 0x216c001876f10b9))) (q (q (w 0xb2c434856f10be 0xe8442a883d076a 0x2c605881d70726 0x168c54387eb1ae9) (w 0x1acc0ba886115a2 0x1bd441e864f0d56 0xe4c3e183970dee 0xb04134885710ca)) (q (w 0x5d605888630d86 0x30441f186dd0c7d 0x19142b241d7815e 0x2c6415a87568adf) (w 0x75c430856f107a 0x5d41da83b10566 0x21943f78ba5160a 0x9a4058886310ae)))) (q (q (q (w 0xa820bac6fb0582 0x1da080c1750202 0x40203bc3f30842 0x1c945aa41018ae2) (w 0x28cc16e8b270ac6 0x14e46348825160e 0x19b442b886502eb 0x1b7a080c10110be)) (q (w 0x1904146829304a2 0x247c1cb8225076a 0x1edc3618ba518d2 0x14e461741d78eda) (w 0x2174001885f0543 0x144c1be41018202 0x31a415e82dc86fb 0x28cc584856309f6))) (q (q (w 0x215c4328539160e 0x270216ec10110d2 0x34d458883b50d6a 0x2c5c0688b690566) (w 0x6e4263808b013a 0x37404d44218a1e 0x1f4c0bf8abd191a 0x21943f78b050842)) (q (w 0x21a4241880b10ae 0x745818d671abe 0x5240da83bc8137 0x36045ea882b0136) (w 0x21a4241880b0a1e 0x359c6af82dd10be 0x26e05881011606 0x161206ec0e10d51)))))) (q (q (q (q (q (w 0x15041ba80e18cba 0xa3414985e08203 0x1b0c1bf83b505bb 0x108600f83f886ff) (w 0x1b7a04dc09b10b5 0x115629e857f08aa 0x1584241ca3310b5 0x4e45d784208adf)) (q (w 0x20f22f0c56111c2 0x16bc434460392a6 0x180c43445af9862 0x216c29c8c310b5e) (w 0x1b9a301c09b10aa 0x273467680291022 0x254c598886906be 0x14e430187d305d6))) (q (q (w 0x21542ae856310b6 0x20943c946038136 0x1dbe42b88651b06 0x143461286b709f9) (w 0x5246c68c4519e6 0x180c3b784fd8742 0x216c2ac85630aba 0x26c42a856f10ba)) (q (w 0x6dc67a44838906 0x26c42a885b0906 0x17ec33787a88c07 0x1a8c2ee86df16aa) (w 0x219438385850d3e 0x2c443186c310ae 0x6dc405853b037a 0x15bc42d84830fa6)))) (q (q (q (w 0x15742b1809b10aa 0xd12241c7d30c06 0x20f430d86fd1a82 0x16bc24c855910d2) (w 0x14e42c285811862 0x26c42a885b0906 0x15be6c68d7c8907 0x16be49f829f0671)) (q (w 0x1e2a278c09109e1 0xe7427885af1a6e 0x1c0417685f30326 0x20f4568809b10aa) (w 0x358c05888630bfe 0x1a520c9c48310be 0x19840d1864708de 0x15c416083a10dee))) (q (q (w 0x217451786d305b6 0x1c044f38d330326 0x120c42f809b10aa 0x68e09c84f48327) (w 0xe4413d866b1535 0x121c1e283c90ae6 0x2c41d086ff1072 0x250c42a819310be)) (q (w 0x15a2237c4830136 0xb6637f829105b2 0x34f46b3850f1b59 0x64c581848310be) (w 0x121e04d88550162 0x11bc2b88d9b1485 0x20f41d086ff0522 0x143c04d8855090e))))) (q (q (q (q (w 0x2c40c98b031ace 0x26e204dc48310be 0x28bc5ca86b707fe 0x26e04d885a8163) (w 0x36d20c9c0230c3d 0x143c20d446f888a 0x106e20d8a748907 0x121e41081091009)) (q (w 0x15a65068995065d 0xf243c186831a35 0x1ed404d45af8742 0xf242f28a468c07) (w 0x187e29b809a8bcb 0x3a6262860f01d1 0x39a22bc4571359 0x116a337c56d0ae6))) (q (q (w 0xd6413346838d5e 0x1c1e4d7809a86b3 0x2dda3b7c57508dd 0x35523bfc5391822) (w 0x43c58f4783821e 0x1ea631184ec8f17 0x22dc3dbc0031155 0x1f4e22c8bf28f9f)) (q (w 0x306463085b1055d 0x202e23b85848fdf 0x3612415c5130fdd 0x22da41ec09b060a) (w 0x6cc410883d1b4e 0x215e00088aa90ab 0x5340a58c6f055d 0x102c182832f0262)))) (q (q (q (w 0x2014156826510b7 0x73c218485d81de 0x21740608619039f 0x14dc1dd8b668863) (w 0x36a4132485d870e 0x2fe44a8819484cb 0x71a42fc30504ca 0x21860f788d712fa)) (q (w 0x445b814b1531 0x84c43082af1156 0xe6c4db885d10be 0x8dc551832490bb) (w 0x2d5a11bc5f304ca 0x16142b1855d17d6 0x71c2a089db017e 0x17cc46b88ab1042))) (q (q (w 0x217430988cf0b46 0x26c42a84311192 0x1dec04d40bf9182 0xeec107823e84cb) (w 0xabc0f780bf0a6e 0x2fe04d826517f2 0x217405f8381046d 0x230404d88550862)) (q (w 0x13645598b0a817f 0x30f40ab806f00e6 0x158400081391a86 0x2fc429893b004a) (w 0x26c42a88050862 0x27aa05fc8c11136 0x8de10b83790a82 0x6dc3f38d291965))))))) (q (q (q (q (q (q (w 0x2fc42982371042 0x22aa42ac8c1100a 0x21540d98821146e 0x30d46be4855817e) (w 0x21760d988211182 0x52442e86bd1889 0x217415088b690bb 0x2ab242ec8ab1182)) (q (w 0x2ec286485f861a 0x84c2028067067a 0x10e2033c2af158e 0xf8438a8b7b160e) (w 0x18fc09981370b46 0x186431881571192 0x11b436182890be6 0x99c46780a703d6))) (q (q (w 0xcf41858215113a 0x19c00e83a10672 0x226c468893f0aae 0x6dc42f8bf9021e) (w 0x29e09888e880cf 0x28dc410406780ce 0x201445580670177 0x230405f885510ba)) (q (w 0x12c2f08a2a80cf 0x2ebc2c18d5308ea 0x319c0ad801f09ea 0x2fe36285610272) (w 0x21744028067116e 0x285a033c8c111a2 0x14e451988250ac6 0x23444558289821e)))) (q (q (q (w 0x137451d44059182 0x292c157830d0f22 0x52428985b10946 0x4c446c88aa8947) (w 0x128c45b85610d8a 0x84c10e82ac8b63 0x2624410892b055e 0x128c45b800109a2)) (q (w 0x3114679830d1156 0x230420288050b62 0xe6c4db440580ce 0x1dfa1cdc5f31276) (w 0x2c9c2b18b5500d6 0x121c4ed8155131a 0xabc1c088d71042 0x940a6814b10a6))) (q (q (w 0x22ac0008b07116e 0x201421888c90736 0x556098889b11a2 0xabc506839b10ad) (w 0x20ac0a28141116e 0x101404d8a9902aa 0x2033c8c100ce 0x365c4e34155855a)) (q (w 0x153c46f42ad8872 0x101625c850f0376 0x208432486a7042d 0x54442d809b080a) (w 0x121e0d48b948863 0x4c442d834902ad 0x5442188487071a 0x10b2218c8ab0a1e))))) (q (q (q (q (w 0x70c0458b690076 0x4c44d387e7098e 0xee61f800f0a1e 0x26c2028b711041) (w 0x1a43d182031602 0xfac211842d07e6 0xec1c68bbf0972 0x884467861d187e)) (q (w 0xee21888c90a1e 0xec202c4031729 0x5340a582ae8077 0x121e2878cf88863) (w 0x10c42438729055d 0xee3db88b70076 0x2c642980b10f9d 0x2c2243c6130d15))) (q (q (w 0x128c3e7403b8076 0xec40240b18382 0x193201dc0670162 0x317c27882cd08da) (w 0x131438082ed0c36 0xb362b882c08163 0xd2236cd450e19 0x29da278c60f0806)) (q (w 0x1adc0ee45b18aaa 0xe842b88a2f0dee 0x143c27880b10e02 0x11142d840b1898a) (w 0x267c6c341dd8876 0x1b0c45844f18136 0xb9c45f45b18d8a 0x109c074840c8c93)))) (q (q (q (w 0x3c019843b098a 0xde44ab468b87d6 0xc40988451146 0x2052278c31109e2) (w 0x1f02386c89f146e 0x1c3427886150d16 0x24424384368d17 0xfac21d800f0c36)) (q (w 0x10dc0c3868a886f 0x1fe221bc0b1098a 0xb12002c7f7000a 0x14540478cdb0ad6) (w 0x121e1f5843b001e 0x4e442289a70fb5 0x32d43ee456b8006 0x1a2e44f8847102a))) (q (q (w 0x10dc04d8a1d1531 0x2c60588487000a 0xe844f38c910025 0x43c4d244378e02) (w 0xec0588436890f 0x18c41ef8ccc8163 0x20540018812886f 0x1ede30a8c5e8eff)) (q (w 0x1f3e07380031a21 0x1c041d089e71922 0xe340d447e78076 0xe36287814b1452) (w 0x53424688f3002d 0xe3452e448d8a1e 0x2c43f3848d0a1e 0x20ae0a687288fcf)))))) (q (q (q (q (q (w 0x20ac21e814b19f1 0xc452482b8a1e 0x3a607488559162 0x1f7242bcb970135) (w 0x15ae2b58847134e 0x15aa42dc2f118e1 0x15c002885b12aa 0x13140a2806100ba)) (q (w 0x13c4386405d8262 0x1b3c24a809b09e3 0x15ac0e182f11046 0x16243cb46cf8e02) (w 0x254c2b286491a1e 0x1b3c176861b11e2 0x50407880eb000a 0x174402e843d081a))) (q (q (w 0x10ec262870101d2 0x192402c405d8262 0x13c202cc7010c36 0x125454c809b030e) (w 0x80c51a40e98e02 0x1f0419f8847115e 0x15ac0fd830b0272 0xacc17882e705b6)) (q (w 0x26c1d0885501d2 0x24cc02e80591532 0x119449985ae80b3 0x140e085151236) (w 0x20ac262870100b2 0x16601d80b10fce 0x1761bc863b0639 0x20d2058c92508d9)))) (q (q (q (w 0x263a074c1b30dfa 0x372c48f40eb86aa 0x61e0e780c081e3 0x73e45089150001) (w 0xf0c492881f18b9 0x22c0a587f485e3 0xa1c32680d30af2 0x132434986910c2a)) (q (w 0xd5600088a0850f 0xa1c0e38149115a 0x198c4f982a9151a 0xe1429b83810776) (w 0x1dec52d82f1070e 0x54c3da8b971532 0x16020e3c3050742 0x2e5c2ac8287980e))) (q (q (w 0x296a0e3c1c7070e 0x1bf43bd82a985e2 0x16401d81c70742 0x14320e3c09b060a) (w 0x277c5aa42f18352 0xd861b088e288db 0x167a278c6a11829 0x29ec06645378982)) (q (w 0xc14092811d132a 0x15ae1b9875c8acb 0xb622c4c4f10639 0xe7c52b45af8376) (w 0x96012809a873f 0x21c231dc1bd13e1 0x21c066469398e6 0x5b40b985c10282))))) (q (q (q (q (w 0x1a863198c9c8b83 0x4a0c0c1810321 0x2bc2367c54f0a9a 0x247a380c813024e) (w 0x58c080470d8bba 0x135e2ad84d68203 0x10aa2adc6330c5d 0x18be21485ef16a2)) (q (w 0xaba078c9f901e1 0x2f5a3bdcbd7028e 0x1c9a0a1c77b0286 0x2a22181c7630606) (w 0x324599472794d2 0x3052064c5390c66 0xd7c692476392f6 0x1ed629c8ae90ef7))) (q (q (w 0x1f9e367876907b1 0x812415ca450069 0x10a2102c52b0c52 0x18ba41ac40714d2) (w 0x20fa030c05700c2 0xdd440a462f8f1a 0x5c01f485b90e2 0x153c3b4854d007f)) (q (w 0xfe00c803e8ed3 0x36e229bc1b90a6d 0x2ecc0ad485d8982 0x12e625c803e90bf) (w 0x362430c5e70a19 0x139437348638566 0x1102432cb9d063a 0x21a633d867f08a6)))) (q (q (q (w 0x1c16319870510c9 0x14da432c4d1199d 0xe1c04d45378a9e 0x224e2fa8c5690f7) (w 0x225e24d855f0afd 0x1bc434886c91345 0x36342de87ec913b 0x2a6404d83a1099e)) (q (w 0x144c14487ec8b7b 0x26c42785bd173e 0xc3462245bd9532 0x21142de87ad117f) (w 0x5340a587ac8b7b 0xe6c59945bd8b7a 0x19b437781d31096 0x71c1c38c4b064a))) (q (q (w 0x213c14443878136 0x52428983bc91af 0xe1c46b87ed0366 0xe1e42285bd001e) (w 0xef62ac89db1089 0x21143f68a6102ad 0x8dc04d832f0262 0xe841de84fd0fda)) (q (w 0x26a1c3c3871012 0x2f9461743bd95ba 0x21121c3c387108e 0x16f642384fd8006) (w 0x21240dd866d05b1 0x143c2ce48d7870e 0xe1c42486ff0ae2 0x16f61c388490b7a)))))))) (q (q (q (q (q (q (q (w 0x118424289e70035 0x211c2de86ff0b1e 0x163e1c388490006 0x1bfc1d089ab1485) (w 0xe1c42485710cda 0x14443f68a610b7b 0x211c2b8858f0b32 0xe1c42486ff0006)) (q (w 0x211a2c7c84511ae 0x235c0018a610b7a 0x21242c781c10fda 0x212402c8845070e) (w 0x200c50b4387870e 0x20245308c7b0a76 0x33022c7c7ed109e 0x19e42dc45998c1e))) (q (q (w 0x43c50b45bd8c6e 0x19760b1865c8c6f 0x21144128255164d 0x213442788410bf6) (w 0x14f45e082d08cf3 0x1c3c48f875f04c6 0x157433c837f0eba 0x2e9442788410ac6)) (q (w 0x183c2df437f909a 0x19e600188468b7f 0x2f3a401c387107d 0x30944a4850b00ca) (w 0x48c04d48d78292 0xc26184809a8247 0x23ba46cc52f0b01 0x9ac2ea48df8262)))) (q (q (q (w 0xdac55c83b7182a 0x299c37f848484d7 0xec40ce8156890b 0x26a0c5c3750316) (w 0x7a404d419d8716 0xc9e193809a83d3 0x26a0fac1f50135 0xca404d432f865e)) (q (w 0xe161c2809a8653 0x26a196c32d0135 0x49c04d4325864a 0x47608e809a824f) (w 0x26a092c1250135 0x7bc04d438b8d82 0xc16182809a83df 0x26a183c3070135))) (q (q (w 0x7dc04d41f183e2 0x7e60fc809a83ef 0x7fa0fdc31103f5 0xc4410041ff8622) (w 0x17564d9809a8403 0x26a360c311137d 0x2a6404d43838706 0x238e4e9809a91c3)) (q (w 0x26a3b9c7730135 0x29fc04d48e79482 0x23c6536809a91df 0x26a1c8c3110721) (w 0x2b8404d48f5968e 0x241e60c809a920b 0x26a485cc4b0135 0x326c04d47f38fe6))))) (q (q (q (q (w 0x24ae689809a9233 0x26a49fcd090135 0x20a404d494399fe 0x2526542809a9053) (w 0x26a4a6ca0d0135 0xefc04d48d391a6 0x253e580809a877f 0x11320bdc17b0135)) (q (w 0x1e9c04d444d8622 0xe061c0809a8f4f 0x26a089c3110225 0x1ec04d472f8e5e) (w 0xd26188834880f7 0x26a060c0c10135 0x174c04d431f863e 0x1e6e3cd809a8ba7))) (q (q (w 0x10232fc65f0135 0x24b404d40418622 0x24b6498809a8623 0x26a205c40b0135) (w 0x3d404d445b88b6 0xfbe1f7809a81eb 0x26a08fc11f0135 0x3bc04d46ef8dde)) (q (w 0x16b62d6809a81df 0x26a2c9c5930135 0x159404d45698ad2 0x61e0c3809a8acb) (w 0x26a3f7c7ef0135 0xe6c04d49319a0a 0x1a0e341809a8737 0x26a380c7010135)))) (q (q (q (w 0x32404d43038606 0x26e3da809a8193 0x8427586a713a9 0x20c49840238046) (w 0x5b23dac16d02e2 0x4444ca87c50236 0x33b2088c1c112ce 0x34043fc416d86be)) (q (w 0x6ec3bf889f0382 0x22bc319805892a3 0x270c0e1868b0182 0x7043fc85470212) (w 0x6ec3bf889f146e 0x2164191468b92a2 0x20e43fc4859822a 0x254644f8a370efe))) (q (q (w 0x764119860700b1 0xa441e388470566 0x1dfc34586ff0742 0x8c42c835f146e) (w 0x25464a8889f022a 0x19ec33f84791459 0x14c436e83c70566 0x310427484eb06be)) (q (w 0x1a6c34b8699063a 0x13ae303810f1086 0x4dc099c133128d 0x22cc37b866f089e) (w 0x14c45a9469b9106 0x18de03a86370956 0x18dc118804f0265 0x18e444188b30af6)))))) (q (q (q (q (q (w 0x1a6c327867b0cfa 0x13e1d086ff113e 0x294099c3e908e1 0x18c424c849f0fba) (w 0x102238c67b0cfa 0x22c435986310c16 0x19444ee86f30cfe 0x1da4238864f08f2)) (q (w 0xacc027847301ce 0x19b437f89e70742 0x43c42188af0c0e 0x28dc3bf8291108e) (w 0x86c4584041913e 0x1a94444833f1676 0x155c18e828b05f6 0x13ac02083c706be))) (q (q (w 0x1a2c44188b30c0e 0x1bfc08789510262 0x1dfc14888470742 0x10602c889f146e) (w 0x442027c1210a59 0x1046db411191fe 0xc8c09a81d500de 0x227c0878883063a)) (q (w 0x150c36e8770826b 0x1a7c22b44718a62 0x13a427684d5144e 0x8a4494870a893f) (w 0x1d424f84710586 0x1046db815900de 0x210c09a836706ee 0x220c459857b0c0e)))) (q (q (q (w 0x211a020c89f021e 0x28dc3bf80410522 0x4443fc4041913e 0x15ec51b877f0082) (w 0x26543da4041913e 0x2382088c8ff120e 0xb643bf41358082 0x1fe4336889f18ea)) (q (w 0x15ec34580410222 0x10602c81350262 0x34fa088c0f90639 0x4d62b983a10dfe) (w 0x12e20acc0411159 0x14ac62d4291895e 0xc9216cc905064a 0xd7c350447183a6))) (q (q (w 0x247a16cc63305b2 0x10cc14d8479144a 0x224a219c63319d2 0xa6c32c891f07c2) (w 0x11e6541866a8537 0x31b414889ff08dd 0x172a24fc5710b3a 0x1a5c12844af91e2)) (q (w 0x12e61b2856a84a3 0x19942f883350df1 0x100c28286b50a16 0x15ae09687c889d7) (w 0x41e083837913d9 0xec22f8c03b10f9 0x23aa31bc3a906a6 0x29d454583f3194a))))) (q (q (q (q (w 0x196637d850f0ae2 0x37020b5c26f02d5 0x2b8c2ad8b430056 0xde438c426f8c66) (w 0x1b442ba86f086f3 0x1a6e07780248d17 0x4c421887670589 0x13ac53a8b150ecf)) (q (w 0x15c4201850f13fe 0x30940a486828ee3 0xebe1d7855a8f6b 0xe240c0c1810331) (w 0x155465d455b84ba 0x23e2475c43b088a 0x11862b88a6708c2 0xfa432186150b89))) (q (q (w 0x48408d843c8b8b 0xbb437e8b7c91e3 0x2b601c80ac91f3 0x3054320c45d0c81) (w 0x562482c36f0dc6 0x265447049298a72 0x25464a68994928f 0x26ec1b781851a49)) (q (w 0x24a444f49558a72 0xe2c182832892af 0x17540fb877292b7 0xe2c4ad8125132a) (w 0xc24194495b86be 0x5ce091817292bb 0x25441d88393065d 0x254419c495b92b6)))) (q (q (q (w 0x256c43883050816 0x372c0ed86408817 0x32e2126c24d0d12 0x2e2407585590366) (w 0x3ae1d081590dfa 0x186c30a8d6f06f1 0x19064f0815886f3 0xb04368864901cd)) (q (w 0xde45fe8641068a 0x1bf41dd8541038e 0x6cc40a88b702b2 0xe8407580b110e2) (w 0x39e43888b70dfa 0x3ac07389530bc9 0x22dc43886fd0742 0x32cc087889e81cf))) (q (q (w 0x8dc40a40eb8ff2 0xde637e8d7f02b3 0x1f720acc55702b1 0x1fe40ac80eb06f2) (w 0x211c1d0865b1052 0x1d441389a681d7 0x16043ee849d0a5e 0x20546bf84550b06)) (q (w 0x22cc4148159046e 0x211c1d086fd1106 0xeee307898e86f3 0x1bcc2ac86c906f2) (w 0xe8437e80eb0dee 0x227a075c8ad0ff2 0x31f42ac88ad1466 0x22dc37e804101d6))))))) (q (q (q (q (q (q (w 0x3ae43880e70742 0x5643318aa11a8d 0x22b407588f90702 0x21c437e80410742) (w 0x39e07387f9116e 0x20242c0855f0201 0x3ae42388490c5e 0x40637e839d1249)) (q (w 0x1acc36885c51aed 0x18e031896c82b3 0xde632281f70b91 0x2f7a2f2cc050b91) (w 0x250437946418dfa 0x20a61ce86f2904f 0x2f6a47cc431065d 0x178236ac6d5112a))) (q (q (w 0x284c27945e19442 0x157e2af865107ea 0x3ae41f884101d5 0xcb2492c6fb1921) (w 0x14c6ba495183ee 0x254e519884480a7 0xa762b8850f0539 0x2114404862f08fd)) (q (w 0x18be2b88c7e88ff 0x18bc3b78a770035 0xeb214ec5d1053a 0x125c3e8847f0ae2) (w 0x23d2317c83f1012 0x256e3d6890b03f2 0x26641af8d8117aa 0x21743e88b3f12ca)))) (q (q (q (w 0x15c4287885d907e 0xa7437d88530c5e 0x25861c389531092 0x6e42b8850f0b2d) (w 0x18bc41f89650fa2 0x131c14e86fb10a6 0x214c41f89650fa2 0x256a4b6c29d0df6)) (q (w 0xdbc287848d1b02 0x15c441f896d06be 0xa7437d88530c5e 0x21241c38961053b) (w 0x23a43f6448d92a6 0x143c5458131184a 0xe2c3578571108a 0x19e44a98849091a))) (q (q (w 0x123642289531092 0xc4a9c9531091 0xe324adc845108e 0x1c9c21187ad07d2) (w 0x143c09482911056 0x100c30585a713fe 0xcc12f84cc8253 0x10a451884890962)) (q (w 0x1c9a01ac3ed006a 0xd43d6883516a2 0xd6c30585a71452 0x254a01ac1290806) (w 0x1234426895b0252 0xe1c11d890884bf 0x141428987ed01de 0x13bc2ac884509b6))))) (q (q (q (q (w 0x212420185a70ba2 0x1b04077438d8252 0x144c3f68539070e 0x4a4424838d006a) (w 0x3ba01ac84504be 0x1444612438d92aa 0x43c28b84868913 0x1f40a38168891b)) (q (w 0x10b422f81a880fb 0x1abc2e580330852 0x51e1f684db0d72 0x2cfc47e8a8f0769) (w 0x5a642984991462 0x2f44381885d0c5d 0x185442983ff0352 0x1ad426d86af028e))) (q (q (w 0x97c2ac8035070e 0x23c0ad87ec88bf 0x142c212813100d2 0x51c30a816908be) (w 0x20fc12f855907da 0x213426d86b5070e 0x2f541ed4147806a 0x97c2ac84dd028e)) (q (w 0xa741bf8848828f 0x2a43e883b717fe 0x23d4021852d06be 0x43c034838b03f2) (w 0x55c0ad880901f2 0xe1c41f825f18ea 0xd442688450fda 0xfb428283f30262)))) (q (q (q (w 0x329c2838d810f5a 0x309412f8559028e 0x10e12f8559028e 0x20242c7853b1015) (w 0x2c9c42240a9908a 0x51e021850f1092 0x177a0b4c25509f5 0x1ac0248b550bf6)) (q (w 0x139c0ad86a30096 0x43409e8a2d13ea 0x1b0c21c8793142e 0x51c2be85dd0093) (w 0x16a4420884f0aba 0x1fb4287884904be 0x213402188450a26 0x158c4244035806a))) (q (q (w 0xd412f80430a1e 0x10e2ae81d6806b 0x211c12f80030411 0xcb201ac845006a) (w 0x10c4521414783f2 0x52c28642099282 0x19a448b425f89ba 0xe0c0ce86e30d92)) (q (w 0x1eb40fc88f506be 0x1fb4360838b1b02 0xa7642280350a56 0xdfe2ae856303ad) (w 0x11462768451142d 0x117e2bd85530069 0x1972258cd790069 0x1604420847706de)))))) (w 0x133601a852b0b0a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,123709420666904),(4,77380476683121928182579222),(5,160630559239966440440132097873712752279571),(6,594281345004011761899538546821),(8,1013422626637553797),(9,119860593524869),(10,986394433817002141),(11,119860593524871),(12,119860593524883),(13,981897982156013608),(15,1677901829),(17,3136185197056112009221),(18,8412152194057900466201),(22,515045322516465967765447049350),(23,7674638256168252850309),(26,125908846706728),(29,16107708528),(30,896314743211597958),(31,131956026753228),(32,123709421002838),(33,152464114761150225514730733402938300448833),(36,144296839413392407836697275088420324524057),(38,59379332644893),(39,59243416400322270162124933),(40,61578758774869),(41,32039153918680209994088487),(44,15101075568),(45,14647097636781151133702),(46,46732801187860),(47,972895727750684807),(48,70126220915314025257164935),(49,109414159106183),(51,131956429299824),(59,348489191426497598753753808334996137369701),(61,127004935634996),(62,7932820611758059298951),(77,3837377684225969913908),(83,83018832584729),(84,6198808653877673189416),(86,918828893057712269),(87,17614360282423148789742580149585592324),(88,9445818459706277478588),(89,104465551245351),(90,127004935659667),(93,1080949679992774709),(95,58280626544665),(96,125906699231284),(97,1085495069048881318),(98,14499438108649850052614),(99,9445818456959444320409),(100,44734424758331830916784180),(101,130856783429798),(102,80273342496881),(103,58337533705856942135672968),(110,4501537032622733172755),(112,29319845731931171890667580),(114,35667148993257142550298631),(115,117655261069376),(116,132504104444057),(117,67707741969666279373242408),(118,8892375605650248040624),(119,15504023604),(120,20273019115432268041168146584536784942),(121,9261337509272361509036),(122,8707894651364148551732),(123,548888),(128,1085473625686245545),(131,50581091885081),(136,81917643235378),(137,702645110458195989),(139,727944410248868926824579923974),(142,84122639949876),(143,1080950232232017972),(145,86321931657268),(146,84122639835188),(147,86321663090740),(148,8523427210077968597032),(149,8892371100945806835844),(150,7969961797884849471620),(151,132506655138011),(153,8707894648065815584908),(154,1013428677307277472),(158,15089819494548301324294),(159,69521647351997886754103337),(161,72544072572557683256926340),(163,73752924452052735045443636),(169,141300197097568),(170,1080990365681115221),(172,75869098277419370285744224),(177,6376087612),(180,2271892346101135253292024943091770),(181,468429893160804397),(182,103910023536660),(185,7969714102104837128244),(186,4132548107403459575873),(187,12550766758),(188,8264848494286016135264),(189,666594874036551732),(190,75564874335441879278264467),(191,4362444817),(192,56826376431345253139759244),(194,70126146529278156947759125),(195,1044961020584730676),(196,9224453027224081776827),(197,414366901792350228),(198,1085493417432424617),(199,15503605935),(201,468412297619251205),(202,106114818867366),(203,66498963705999737574629509),(205,123709420994624),(206,103915459944500),(207,132503634845865),(208,1315893708569132548068715563213403113769811972),(209,51682885550105),(210,9224412491528900444350),(212,119861197504711),(213,51681207427091),(215,797212457570738214),(227,12952928308),(229,13745371881479),(230,1013406683718885509),(231,1035953273653952599),(232,876630),(235,18611342133929470703538687547902804033),(238,1153045214095073436),(239,47832312815641),(241,10773132750418941878276),(242,10773348923201055662084),(243,10773348927599370608644),(244,95119098552372),(247,92919806599220),(248,125905424130100),(250,95118292983860),(251,125905692565556),(252,125905155432500),(253,774711505958502453),(254,1085494517078237350),(255,1026913085091250229),(256,1026915284114505781),(258,557139818430878128198046449689),(259,132503634845841),(260,9445813951710079844484),(261,12819341489),(262,727940178934465571109608914953),(264,8560329705972452130985),(267,29140413816857),(273,140753931976926),(274,4353900032388328071215),(275,8265109703064537825376),(283,53329870954521),(284,126455716831369),(285,436895897461628953),(286,508963389520125993),(293,1103503968993730758),(294,13429734139950069620777),(295,8264843990133075779605),(296,554003234286264358),(297,1013398437112578076),(298,18611342099260499994968268333807779889),(299,67076719550524),(300,1436706559140151340),(303,122060220711059),(305,6510190609),(306,12953116724),(307,12483674284),(309,4362510381),(311,18777495633401980724570701735676674077),(315,9445858992104333172870),(323,10469777502),(324,477434892519907353),(328,131956496613585),(331,127008962699430),(333,153826075036891210272161813774804982382636),(334,2553737531867099259884119798715669578549084200),(335,1085493416291582121),(336,6510272597),(339,454914143926263849),(340,77380144655278989490143366),(342,8276203598841108847657971733774353),(343,131951194325124),(344,16040190086),(352,140753663410348),(353,14610330271413866733609),(354,8302007723402040770693),(358,1153054010859249836),(361,30225949706237499448532996),(364,37886405720871784228876496276336050212),(365,132504104681649),(366,4353900032386247565359),(376,8191336271657402204310),(377,62129320009764),(380,382843355748802585),(383,255041944664605417660546752534),(384,65289927255444318319722641),(385,1153027618217533492),(386,1466420),(387,12550823988),(388,12013690932),(392,1044961022799028276),(399,1153027618821636148),(400,1153027620096802976),(402,103365100077108),(403,1098981675118133300),(404,1098981675118002228),(405,5940558740996196384832),(406,9002857882567748780084),(407,12751913012),(408,70126220901799928511389849),(409,999917328065257639),(417,132506655170726),(418,140754267390145),(419,4353895527688920752169),(420,8855121764102300934165),(421,968378385436033159),(422,58336611337101117405700117),(423,20273120537384713750988959751904575532),(424,8412399899736201928725),(425,105563585937469),(426,123152282419287),(428,138001394286764),(429,130857387729111),(432,382841706414252057),(433,2150098845719558013830939430526982),(436,62128917241873),(440,104466155356310),(444,8892375604548789968948),(446,8191322728968857239697),(447,18611342133929470888028653979716567105),(448,106115557040180),(449,103915527053364),(450,106115557072948),(451,12953387048),(453,16443547700),(454,8560329707615746170945),(455,414377898989232148),(456,103915594154037),(461,1080989267847356468),(462,12953575596),(463,127006546477231),(470,1013431976714248337),(471,1260136400722567394167327512949789109623554052),(476,66800826302577616448790664),(477,16175128769),(478,1098981675117879348),(479,8301904131261742612532),(486,80273342496835),(491,108311694327940),(492,109411205955716),(493,116008275722372),(494,124804368744580),(498,468396903785209861),(499,1459221259950268420),(503,8449626711987856973876),(504,722988418740655753939327975428),(508,262474421489161483201370275844),(509,1468220762757849094),(510,619027447788554420687454470192),(514,127008694264001),(516,1040455223410811033),(517,1031441972680376372),(518,1035945575865442438),(519,8560316192426804510918),(520,34156176199688194714189870),(521,1062975419496824969),(524,17614238560735380151424584671998345233),(525,557140121105163047488917315734),(526,1044942874816946247),(528,2150190460839210870385625769623570),(536,131955824976004),(537,153825244228829025491736873224252082716713),(538,127006546428054),(539,1044961014946766885),(540,15053020595190753755202),(542,112709740839044),(543,127005539639431),(544,279808000370424893023302664236),(545,113809252466820),(547,1040453574142926998),(548,120406322233476),(549,4169432579004164341805),(550,8264825944947502260245),(552,32039928803547739469324308),(554,67076719624269),(555,8187912261),(557,134150486130740),(559,1031416684114354216),(560,8302007728900069138585),(561,15034196175),(566,18611342133928866166819387589742051344),(567,1153053461439037659),(568,103364025548837),(572,1080995317645164722),(573,60480052568102),(575,864783497902096424),(576,132506654916774),(577,68010268689594547740868765),(578,8302007728900203356313),(579,414377898519330841),(580,1013431976379170969),(582,490939092184629273),(583,1080995317645107374),(584,968387732090044559),(586,1153054011127603376),(587,62126769283089),(591,1153045214162247840),(593,131955825049753),(594,468430991934496847),(596,48851522449235982939337164330451140631),(598,12396716474023572766736),(599,73753035317174658703458356),(600,1031446921489424424),(603,1013429776952729684),(604,1842030526073380910),(614,8449365443827049340968),(619,531478088451285014),(623,46733270949913),(629,1040453574210543823),(632,59377990410291),(634,51682885550102),(638,123706333126696),(640,130300315705397),(653,72846304058932653953048658),(654,8560320687229130383496),(655,160627734245032853976265523599212177047556),(657,84122774044756),(658,9445804941212290506950),(659,62128581353501),(660,122608030015634),(665,508966138500735047),(667,9445746394416463192209),(671,62128917159965),(674,468400752277233669),(677,2150173130585465956269840052797468),(683,106115557081245),(685,58337054090517623159799948),(687,35667481111223211618132047),(690,8523084894718000807988),(692,1031428778540843060),(693,7969961794035753451544),(695,122060220645529),(700,123160269340877),(708,486424497910882324),(709,8892375605649107067056),(712,972883632652992657),(713,109411675840564),(716,1085498367583903910),(717,9445746397716004733073),(722,122407650382626227061620802),(725,59379802447925),(726,137999716352052),(727,131956496408733),(728,15436791927),(729,119687567288493311418531906),(731,7121298999746992775313),(733,8275500448898905409603325349347372),(734,4169459613798752862253),(735,132506655137968),(736,7969714099905478402161),(738,1099010815599329485),(740,1062977070777794724),(742,1080969473349263401),(743,1071984270166614182),(745,860280448097615924),(746,134153036398644),(750,5704917069),(752,35667222852299280850976793),(753,968378385436033177),(754,8560320682279045922876),(760,16107044928),(764,463926289976598566),(766,1035932379846656168),(769,132504104468532),(774,15101288641),(783,106115557081140),(785,13429734148748914237484),(786,134706349531302),(788,8302030241949530955840),(789,2150185501824687082370019671310342),(790,123709487784083),(794,4169432590551519699012),(795,85767544643646),(797,62871263752303636082950277),(798,6778691661),(799,59380540940356),(800,1126032410947338415),(804,9445818460806594437293),(805,105015374389413),(806,130307430383788),(811,1648379043718479918),(812,596755108945682171909834072162),(815,783716505653289012),(821,1080995317645164718),(823,1013432526067826774),(824,132506655170775),(825,508942496181952553),(827,1085494518689226902),(828,1013427575177519144),(833,116008544272436),(835,118210252030105),(836,3959857188),(837,140753462059223),(841,64684615408069254316466217),(845,8522832658500157775897),(848,508963939275997220),(863,1130531065322373289),(864,58034637861888865314603033),(871,1013431426018943109),(874,15089828501749435277337),(877,67626206666772),(882,4362444841),(887,8449455543861774262324),(896,671110017394835484),(898,4169432590550647144501),(899,1130509070056456244),(900,1769950938648330244),(901,1787965337157812228),(902,2150158272886810824055760099852332),(903,1751958533056086060),(904,797194311400996900),(905,1823994134176776196),(906,1842008532686258180),(907,619039843300095640392799936662),(908,50581561843748),(909,292763115857453076),(910,3252489),(911,105015844151461),(912,508942495577907241),(913,123314603042287727034343490),(914,4362461201),(916,123709487759495),(917,3318031),(919,5608481308422950846488),(920,869283249036984348),(921,3318037),(922,11946786966),(923,508967237810782249),(924,3318043),(925,132506654679176),(927,3219749),(928,3252517),(929,12483657775),(931,3350821),(933,3252519),(934,106114550431894),(936,15053052129185513529410),(937,1769972931565568044),(938,32038858743756181790359570),(939,1783483730447679532),(940,262470492037476332790977060868),(941,1819512527466643500),(942,1842030525603495980),(945,3984965149812209393700),(946,6107603004),(947,594279228904297681318298443801),(948,1080987620459790493),(949,14499618272979467206722),(950,14942340130748496445506),(951,1153053461439013079),(952,72544072586067930838990873),(953,11543953460),(954,14905478176593689428021),(955,106115355779217),(956,10773348927599370608649),(957,103910359081028),(958,13540410107939457957927),(959,123709420699676),(960,3252549),(961,436895897126084633),(962,508966138500735024),(964,3252551),(965,436896998315434009),(966,756690503667785768),(967,5704802357),(968,127008022667411),(969,14610298737421724516418),(970,262470492258846274375257702404),(971,132506050896044),(972,4021845122213212553269),(973,73752740007113499922038812),(975,3318097),(976,7121222419309793493125),(977,56631627399206),(978,4362584123),(979,9445768899767733321780),(980,901254202544546668358113001492),(981,80273342496875),(982,756685010740740136),(983,1026900988382969956),(985,80273342496852),(986,8191327264454321799220),(987,9445818463007228567728),(989,864771401797632064),(991,110620845033842073299173446),(992,132506520756388),(993,262468980437430415491586138137),(994,963850593599782998),(995,1035908187637710950),(996,684627416702812184),(999,1013429777288773836),(1001,4132561619850535206916),(1004,972895727750684808),(1010,70126184012817578937352326),(1011,8302030241950000717958),(1013,4353895527688987418631),(1015,8855410051108335460404),(1017,125905692500020),(1018,1008886589873487968),(1025,11274813480),(1027,1085493419378417797),(1032,4169455102501000355844),(1038,262468980437430407245248929817),(1039,132506654875825),(1041,8301958157414907936913),(1042,6510256205),(1043,140754267521196),(1044,1153058959533809836),(1045,8560302679978654875781),(1046,59380540940324),(1047,1031448024155627655),(1048,1085495068847775951),(1049,1099002567986626732),(1051,50583239294995),(1052,123708011421849),(1053,62129185767492),(1054,118210453250100),(1057,508962286787174420),(1064,3689691127350883926025),(1066,126458938441830),(1067,132506050895924),(1068,46733271146501),(1069,963875883843239997),(1071,8191322758108934250504),(1072,72241841117653475872006294),(1073,7674566190327542120497),(1074,53332153114692),(1075,123314344729317302069723202),(1076,18777536198221792527885992874081648684),(1078,109413353537668),(1085,106115556941876),(1088,140752387981484),(1090,3837377668281373466665),(1092,2150098844208105591415719610859524),(1094,2150098844208105591415721020260358),(1096,8892362091552226476165),(1097,62129320009796),(1098,47831507476487),(1099,508960090381541455),(1100,77380144857964065217847501),(1102,77380144857958566250020956),(1108,262471398990104467996261335084),(1114,277331515939669825596911108140),(1119,12953239699),(1123,262473513872351464558688509956),(1126,68010120926460533521105029),(1129,73752739826970614741860404),(1130,463924093772251215),(1131,8486502191785355575449),(1132,6510329947),(1133,6383316631413488566420),(1134,4353900032388126875727),(1135,83019436843059),(1136,12953239604),(1137,1098976177224319028),(1138,262463238002884740209696759812),(1139,73752444791660927054290996),(1140,46732801155094),(1141,9445746394416597434524),(1142,66498963579883003948712076),(1143,1031422181135917108),(1144,923324245542609030),(1145,123709488226454),(1147,4353927054535982620742),(1148,1080982120820670516),(1149,119307280056404),(1151,119307280056406),(1152,1153058959735447742),(1153,1049444273005002792),(1154,110016751094943378238251052),(1155,972865490710994996),(1157,6198813155830515793960),(1158,127008023134361),(1159,9445602257236074406041),(1160,1044962119895056550),(1161,7583834157),(1162,1035953273654026336),(1163,137454927200428),(1164,1031427680103465012),(1165,9445818456959310102681),(1166,77378373754336014845083793),(1167,262470492037476332793191841836),(1168,1126032412893462700),(1169,131404391637142),(1170,132506252337342),(1171,118210855846020),(1172,963876429371195477),(1173,689132665597231156),(1174,73751042726479547096080436),(1175,12819243073),(1176,7895895596213285339188),(1177,132506654974145),(1178,1026943871617933408),(1179,47834460618772),(1180,1080989265095893016),(1181,131956697530473),(1182,1071984270166769833),(1183,125905423990836),(1184,1564844),(1185,125905088446516),(1186,725163659089313856),(1187,869278849581105204),(1188,11745280052),(1189,382843355748802580),(1190,125904350126132),(1191,11141300276),(1192,73752924452052736723288116),(1194,8560320627847918526517),(1195,117660696944726),(1196,62129185718332),(1198,1098981673104728116),(1199,53198639728292136364343429),(1201,130856783601854),(1202,62126769537041),(1203,972865490979594373),(1204,648564530192195625),(1205,8892344075504718160017),(1208,1080989269927731296),(1209,2150190453584585897409895756611588),(1211,972895730300821651),(1212,2271899778577775274351287710793772),(1215,1026913084218613784),(1217,3837377660034230853670),(1218,5903665252851260653701),(1219,1080956279747059736),(1220,436895898602479645),(1222,57181383336013),(1223,132506722296001),(1224,9445818464106941382829),(1225,62126769553449),(1226,84122774044758),(1227,16845750444),(1228,4362510384),(1229,67077793128493),(1230,62128917299217),(1234,414377898519330836),(1235,22541666271249),(1236,633900866833313711629301956796),(1240,81919790981188),(1242,3837138962656239230993),(1243,131956832239721),(1245,50581897388052),(1246,414377899324776473),(1249,59379802611732),(1250,67103352950386161726840915),(1252,127558852845743),(1253,6174695484),(1254,50583239688252),(1256,382843355278901268),(1259,71333560125763489279221905),(1260,8117414155484079988869),(1261,53332622876701),(1263,468429892288651341),(1264,14966071388),(1266,9999425558),(1268,62870636653085369849487502),(1270,50581561843732),(1271,12751913011),(1272,62870046267194771252543621),(1274,1787965337627713540),(1275,67077793423452),(1277,1044943978355105801),(1279,127008694296791),(1280,35738154770449),(1281,864776894657568821),(1282,554007631661555782),(1283,120410953269398),(1284,35738289086512),(1285,4362469405),(1287,9445818464106941358256),(1288,13825794191),(1290,1085491219684073617),(1291,32039928803546090067664916),(1292,46733270949908),(1293,1044962122512515238),(1295,66497856833787026402869393),(1296,64877293658137),(1299,3689691126247949647876),(1300,118761685827731),(1302,32040223973969267557703684),(1303,137454054727873),(1305,6510329941),(1307,5704687645),(1308,67102393305367561158582342),(1310,7248289851),(1313,9445813951710079991958),(1316,67077793423420),(1317,972865490711134341),(1318,564567459035597411043312345224),(1320,12751101975),(1322,35738289086493),(1325,12953469094),(1328,6198808653876867432469),(1329,47834460299284),(1330,8486204919017993052181),(1335,1153058956312453295),(1336,8560316189676816998536),(1337,15089945617330784911409),(1338,1013428677844189334),(1340,131956697014313),(1342,126459139391593),(1344,140754267127919),(1345,16040476847),(1347,4353927054535982620710),(1349,1013428677844287638),(1350,1035951070872674400),(1352,1080943079768596521),(1353,126459138875433),(1354,106114818867350),(1355,463926291520200745),(1358,1080943081043664937),(1359,46734747541533),(1360,140753461821619),(1362,4169432591651232735311),(1364,1153054010657718444),(1365,1035913683047817277),(1367,1035920283473354776),(1369,6510329885),(1370,35737685065757),(1373,14942340133497879494722),(1374,62126769553425),(1376,131956697014356),(1380,14942159953224739758086),(1381,15235268758),(1385,132506655146153),(1386,4169432557562009690129),(1387,454896551270432809),(1388,1153027619291373721),(1389,1035953268822188056),(1393,486445941139406884),(1394,1026906483994714140),(1395,62128917282893),(1397,752191854459879465),(1398,124809201172684),(1401,22541934731269),(1402,6510313563),(1404,62126769537065),(1405,123709488251087),(1406,761196308224721044),(1410,5704458259),(1411,6510305365),(1412,62128917225549),(1413,207993875794555023565875363844),(1414,14966071381),(1415,10066845747),(1417,3837386660635610390535),(1419,7674638256169058181253),(1420,1787975785739788313),(1422,36876591371251481760538674),(1423,53332153114644),(1424,123314603042287727168626754),(1425,32989308690452),(1426,125351909720131),(1427,6510256208),(1429,35737685041172),(1430,876636),(1431,1751958533525987372),(1432,106115489988768),(1433,4169432590551452655652),(1434,6510215247),(1435,8892362091551019008153),(1436,123314603042287727034359874),(1438,217709476847662),(1439,756683909819277361),(1440,6174507067),(1441,6174498845),(1442,130857119236286),(1444,8892199942722308931744),(1445,2271892348216903025082114740076560),(1446,14905446628855839596585),(1447,277330607695589446404865884176),(1452,257522056647699677509469937670),(1454,6174416941),(1455,30226281806164425760096260),(1456,14161526950),(1457,97866601734192),(1458,4353900032386247581734),(1460,62871743399174749788635270),(1461,531472589483352083),(1462,46731995848709),(1466,6174548027),(1469,4353900032388127006799),(1471,6107603012),(1475,132506655170758),(1476,1085494518689046718),(1477,1324083581899038729),(1478,35738154827823),(1479,122601385541654),(1480,132506655146199),(1481,2089338278454304056201834943021062),(1482,123709488152769),(1484,132506655113431),(1485,9445818464106941382847),(1488,53332622827535),(1489,108312969494662),(1490,532539),(1491,35738289037353),(1493,7674566190327676338225),(1494,9445602264932789985425),(1495,531476438914899987),(1496,1837515932202229766),(1498,127558852591791),(1499,508963939276161072),(1502,4169432590551452655684),(1506,7248552027),(1507,4362469421),(1509,29139809804293),(1512,9445858997602965242062),(1513,972890232742617221),(1514,122060287959175),(1518,66498484090639526938181777),(1521,15089670863666976956420),(1523,46734747344921),(1526,753731),(1527,10404369013426366930965),(1528,807172572984498698003656917070),(1533,1080990364607520792),(1534,1153054011328946352),(1536,1035953271506542656),(1539,10469777501),(1540,132506655056041),(1541,120411020517574),(1542,8302034753247350333585),(1543,132506655146182),(1544,454914145603756037),(1545,67102393219790921095675942),(1546,67077457584181),(1547,119859250946199),(1550,1080990364875956252),(1551,1080990367291875392),(1554,999917878962176153),(1555,53332153090070),(1556,1080989267780247616),(1558,972895730300928153),(1559,6510313559),(1560,62128917282833),(1561,97868078956694),(1563,1260136400224025753728053108804600303205023781),(1565,8264902537481343279200),(1567,127558450077903),(1568,67075914219597),(1569,123709488251078),(1570,12953469078),(1571,53332488675408),(1572,6510272592),(1575,1080995317645303982),(1576,1044962122311327951),(1577,1085494518890610903),(1578,414377900465627161),(1585,32040260876468462656102420),(1586,508966138433806372),(1587,6510305367),(1588,6174548013),(1589,1040455773166313638),(1593,508962287592579113),(1594,46731190542358),(1595,6510256195),(1597,436895897662758937),(1599,9445818456959444811991),(1601,8264830478786988376160),(1602,999917878962077875),(1603,127558852821199),(1604,1153058959735447774),(1606,1783483730917580844),(1609,292763116192899092),(1610,382841706011574301),(1611,1810499),(1612,657599221734318173),(1616,1044962122310951047),(1617,35738288988177),(1620,117660629925952),(1621,8302034751047588905117),(1622,725165861937774608),(1623,279807395686100108130711355421),(1625,22541666254865),(1627,9445746396616225120464),(1630,9445746381771072979101),(1631,140751515803838),(1633,963853893275656326),(1634,35737685082148),(1635,77380144799411770892746909),(1636,8560320682272401825812),(1640,120411020517526),(1641,2150158270771006118244577152737324),(1644,11141300371),(1645,8892375602351109079176),(1648,4362584117),(1649,12818325557),(1652,508967237810921513),(1653,12684107824),(1655,62126769479721),(1657,12953370774),(1659,59380138156052),(1665,1013428123457339524),(1667,14832058428),(1669,14942245541958624911366),(1675,6936696433976968110220),(1676,9445602263833949544608),(1678,62129185718355),(1679,727944410248868925175312482310),(1681,127558852821127),(1682,53332018757692),(1687,720660063086346385),(1688,1013431976379072665),(1690,131957436235919),(1697,5838675976),(1701,118209446748295),(1702,4362584093),(1703,4169432557562143907857),(1704,123709488152729),(1705,6510329933),(1708,106114684551229),(1709,972895727750684820),(1712,963855542610223238),(1714,77380144799411771630887057),(1717,262470492295739762522475274265),(1718,1071984270166507670),(1721,19948751844240868136501252),(1723,1008926177124515936),(1726,122060220809369),(1727,77380144655278989489971345),(1728,122060287959187),(1732,85765463941141),(1734,118211661512857),(1735,5838675988),(1737,7932820611758193541265),(1740,8707854109071897763973),(1743,7248535643),(1745,53332018872340),(1746,11878801468),(1747,6510272541),(1748,14429765779),(1751,118209446723737),(1752,972865490711109768),(1753,7121298993149788815517),(1759,584377824689863835931275337753),(1762,15089914069593136472110),(1767,16443228326),(1768,8560257638483614703761),(1769,2150190453584401461496005454520324),(1770,7248502869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080858 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119407a83ef0411 0x2f442a886b308d6 0x118c077870308de 0xc144a085fc81eb) (w 0x26c4196420981de 0xde40fb83df07df 0x1d7414583830412 0x3d433686150b76)) (q (w 0xc144128c6916ea 0x161423b84cd0716 0x210442784b10b02 0x15ec01a852b0b52) (w 0x3d622f88450752 0x14ac07a8c2f108d 0x212207ac803006a 0xa72104c0f509fa))) (q (q (w 0x185423f87691216 0x15c41c38bd5006a 0x212410488470a1e 0x29844e1429d81ea) (w 0x30fc2e486cf0c62 0x1eb41f681f9053a 0x21142b88bd51b02 0x211c28780350a56)) (q (w 0xa7607a88490412 0x14ac42283870d81 0xd614e87ed006a 0x143c094857111ad) (w 0x211c07a8849006a 0x16ac61b40358412 0x14e45de8b331226 0x12ec19840f58c66)))) (q (q (q (w 0x2e442bb86b915da 0x144c5cc8c0b0902 0x3492094c60f0806 0x14e41b785ab0f32) (w 0x1ef432b8bf08413 0x1c94583876b0f0e 0x1b0c2c289df093a 0x4a44268a7d0b46)) (q (w 0x212c4228841109e 0xa7633684ef006a 0x2d2a07ac93b01e9 0x1b0c2c289df11ba) (w 0x2114420884f14fa 0xd4425884d0b46 0x19b414e81290663 0xdfa14ec387107e))) (q (q (w 0x21341988a7d04c6 0x14e451985591732 0xe1c41f866d006a 0xcc64278841108a) (w 0xde60d486610a49 0x16542a7854d0036 0x143c26285710df6 0x103a00dc3311092)) (q (w 0x1da40d484eb0c3a 0x6c01a854f0a9a 0x19ea198c5710a1e 0x5fc6ea87850536) (w 0x18cc49d8ba5076a 0xcc460687d1167e 0x212c4228841109e 0x20fc00d8853006a))))) (q (q (q (q (w 0x5fe2b8850f070e 0x27fc42685f5176d 0x12642638291167e 0x214c01a884b02fe) (w 0x5fe1c3883f0036 0x20fc0bf80f51091 0x212c420884f070e 0x6c4298845006a)) (q (w 0x3d636e84ec8037 0x5fe422801b0cf1 0x211c0bf82a11091 0x3aa00dc8450036) (w 0x151c27783a90006 0x200c00d8809108a 0x6c0a4847e81d7 0x1b0c32c80eb108e))) (q (q (w 0x2e644268a7d0b46 0xd442583870ae2 0x2a20bfc0eb108e 0x3ac42389db053a) (w 0x6c40488450a76 0x2562054c17f1092 0x6c01a884b0f1a 0x21142a380a910a6)) (q (w 0x6e401801b1012 0x28a201ac1ef0649 0x24e2054c413083e 0x1c12075cbfb01de) (w 0x53408f417f86de 0x6a03dc5d300f6 0x19b40bf807b1326 0x1fc43fe8d4d0fd2)))) (q (q (q (w 0x43fc83930742 0x3384077407b8fee 0xe843f8839300f6 0x176415e805280f7) (w 0x1104674867b0bb6 0x28f43fb8dd507c2 0x1ff42d186331126 0x1fc4361880101ee)) (q (w 0xa762878c0c8537 0x1fca060c0c10035 0x1ffc14d87f119c2 0xe844a0826900f6) (w 0x35343f4407b8726 0xe843f8839300f6 0x144aa87fa80f7 0x169c10a8c6b0fee))) (q (q (w 0x24e40758bfb130e 0x1fc4336807b0be6 0xa843fd407b8742 0x2e4400280eb8ff2) (w 0x3aa14dc7f70b4e 0x67c0fe85bf0806 0x1fdc14d897f042a 0x92405487c881d7)) (q (w 0x24fa054c3ed1a96 0x24dc3fd80f912aa 0xf7c05487f9000a 0x7b40c686450fee) (w 0x2abc56d829f033e 0xe843f885f301d6 0x20144a083a5074e 0x14ac44e400580f6)))))) (q (q (q (q (q (w 0xac40cc85730153 0x36402a872f017a 0x132c0dc86fb13d2 0x1fe202ac7e90146) (w 0x1cbc3fb8d4b0002 0x3ae18287e90ba6 0x1fdc41285390959 0xed43fd8b4d0f3e)) (q (w 0x328c3e5820700aa 0x3ac1af83650036 0xe4c4008d4d0762 0xe941d383a10fe2) (w 0x1ec40280051282 0xe843f8839319c2 0x1afc187817c800b 0x1fda02ac39d0422))) (q (q (w 0x310a03dc7e9146e 0x3e466440eb8806 0x4944ab817a82fb 0x102c45780e7128e) (w 0x67e1d4818d90e2 0xca20fec2490035 0x6a103c6ad0d76 0x20f40cf41f183e2)) (q (w 0x84608e895c833f 0x1422124c1491291 0xc1c1ae429b924e 0x1ecc3028000853f) (w 0x1adc194430f8f5e 0x301c0bd43318d56 0xd7645088a31156 0x25c41c3cc07185d)))) (q (q (q (w 0x309a1aec35d0002 0x2bf42dc81310d46 0x74c300863305b2 0x1eba16cc1b3033e) (w 0x7a401a80551942 0x42f989b71276 0xb641aa40359146 0xd4033819f0c02)) (q (w 0xefc10381b30c06 0x67c194838b064a 0x1560f48100806b 0x24d2033c387033d) (w 0x2304450800100aa 0xd7202ac19f00ce 0x67c01a80550cda 0xca41c58325077e))) (q (q (w 0x99c53783c2806b 0x7dc02a4067873a 0x180c37e81b300ce 0xc941df83310cda) (w 0x208202ac035060e 0xd72033c8c11b4e 0x181c1aa410183ee 0x15448c835c840f)) (q (w 0x228216cc19f077e 0xefc3038001050e 0xd7616c801b033e 0xe7437c855900ce) (w 0xefc198819f0202 0x2b21c3c055064a 0xf040c888db0eee 0x346437685790a52))))) (q (q (q (q (w 0xe74140855a815b 0x13bc0d980ad0df2 0xc941df8331033e 0xe1c01a8309060e) (w 0xc262b088a0815b 0xb640aa806706ba 0x199c15283c10366 0xc1c0cf83bf04ce)) (q (w 0x19e0568055006a 0x9e41e081b30201 0xc941df819f00ce 0x243c080406780aa) (w 0xe741d1871f0dd6 0xc1c02a80ad00ce 0xc940cf83bf006a 0x1563038000806b))) (q (q (w 0x15043738897195d 0x2a340c3891480cf 0x187c1cf80010be6 0xc1401a819f1142) (w 0x4061c08034815b 0x187c1458067038d 0xd7c0a880f71026 0x19e01a887b033e)) (q (w 0x6c0338055038d 0x19e0cf80ad0202 0xe7c37f831f0f4d 0xc1403381c10c3e) (w 0x9940664035806a 0xd601a8125023a 0x71a033c5ff0001 0x17ec0004035806a)))) (q (q (q (w 0x206040801a815b 0x167a080c305087d 0x2f20aac515149a 0xb943d080d90916) (w 0x61e04381bd04b6 0x2e220cfc2450035 0x35da122c5770742 0x1bf434582451266)) (q (w 0x321c0ac42458cb6 0x1bcc35986ab0c12 0x56637e865b0742 0x283c2c58cbf1aed) (w 0xe8437986d1103e 0xd52152c6fd0cb6 0x9144568159126a 0x17520acc2a50c22))) (q (q (w 0xec41af836f03d2 0x196c48b8b450726 0x1ab40ac88730d66 0x30ec39d42a595a6) (w 0x68c3fd40b5816a 0x22b41528559016a 0x184449e83f31812 0x166445640b58cb6)) (q (w 0x17bc1f985590346 0x24bc50742a58cb6 0x1f0c45042d98de6 0x8b41da83b704e2) (w 0x2282183c887117a 0xafc18fc7571632 0x22f45d28307056a 0x564439801b110e))))))) (q (q (q (q (q (q (w 0x80c2d380b5126a 0xc7a152c7fb054a 0xec41b283b5056a 0x245c5a282690726) (w 0x221c45e86b3054a 0x21cc05a801b0cb6 0x1d8a05ac7fb02b2 0x5243b942a583b6)) (q (w 0xc7e2888484860f 0x1cba106c20d0465 0x602119c0f91432 0x9740ce80a31a2e) (w 0x50418789948303 0x1f7400187da84bb 0x2ce09880b286bb 0xe062ba8577007d))) (q (q (w 0x37141c3cb39123d 0x1d741c3436b86d6 0xefe37d8cb6870f 0xfba1e0c16311b1) (w 0xfbe29c8d2506be 0x6a096c5130259 0x131414844138c36 0x107e2b8866e8523)) (q (w 0x2a921a6c34d0069 0x15dc275443f8bea 0x13e043804e88bf 0x1182043c50f093d) (w 0xe8c32044618a22 0x65618281948747 0xb32231c5130fdd 0x188445a42cd8df6)))) (q (q (q (w 0x11be1c584ae88d7 0x24b2007c00f030d 0x18844bc418786de 0xf3e1e7879488ff) (w 0x157a180c5130601 0xdbc2c444818d8e 0x122e34b8a38890b 0x8a24fc5f70f7d)) (q (w 0x1b1c2f04023821a 0x12c62d187ea895f 0x1aac47183590661 0xb7c00d43598d6e) (w 0xb86170801a85bf 0x6a171c2e30035 0x7a400d41eb83d6 0xb5616a801a83d3))) (q (q (w 0x6a175c2eb0035 0x185c00d42ed85da 0x133630c801a8977 0x6a275c6110035) (w 0xbbc00d44fb8c26 0x8d611a801a85df 0x6a16bc2d70035 0x25c00d40938126)) (q (w 0x26604c801a812f 0x6a046c08d0035 0x21400d40898112 0x7be0f7801a810b) (w 0x6a107c20f0035 0x7b400d4215842a 0x7ce0f9801a83db 0x6a048c0910035))))) (q (q (q (q (w 0x90400d42138426 0x8fe11f801a8483 0x6a123c2470035 0x88410f401b8486) (w 0x7ee11081fa843f 0xbda0ffc22103fd 0x88417a42438442 0xbd630a82ae8443)) (q (w 0x108a17bc52f15e9 0x172a211c50f0522 0x1f1a27ec38b03e2 0xbb41234507970e) (w 0x17fc1bf87ba8a1b 0x13f40e388251466 0x14e45c387c70512 0x1eac21187b31aee))) (q (q (w 0xf5c06683dd079a 0x112421e83d9055e 0x3363e482f50886 0x33217ac2150bd9) (w 0x26421440cd825a 0xf6c42f437f8a26 0xabc209837f0f92 0x28cc2ac83d707b2)) (q (w 0x126421380690f66 0x11242118d770b0a 0xabc209843d0886 0x35dc64c83d707b2) (w 0xabc1eb84130846 0x110c224843d07b2 0xf3610987ba86ff 0x108e04c84130851)))) (q (q (q (w 0x36ca0b3c16703f9 0x1fd2214c1b3073a 0x109c59b8499164e 0x17cc2fb87af0132) (w 0x1ecc15783d907ae 0x13c62788cc48a2f 0x17dc1bf80010f89 0x145a0ffc7af03fe)) (q (w 0x3343e280010bfe 0x1f120ffc7b303fe 0x19e06681f100ce 0x1f142898b0d0a09) (w 0x1ebc2fb85058002 0xf6c3d981ff00ce 0xf741ec8c0f0f8e 0xf6c2824067855e))) (q (q (w 0x13f43d741ff87b2 0x7fc2f985f70bfe 0xf6460787c707ae 0x20a20ffc2af07ba) (w 0x1aac32286850d02 0x172c2e484270f76 0x17fc3d7809912aa 0x1f1c1eb85f30bee)) (q (w 0xabc1ee83d9181e 0x1f12033c1ff00ce 0x1ecc0338001025a 0x2c61d080b080cf) (w 0x16e2096caa1066d 0x12ec27e41ff8d46 0x13f603387f4884f 0x10f427e837f0f9d)))))) (q (q (q (q (q (w 0x15aa21ec4430892 0xc3c3e281510a22 0x110e27e843d0b52 0x1f1400085ff0a0d) (w 0x10f422187af019a 0x10f63d982af07b2 0x1f240ed848d1059 0x3343d74443887a)) (q (w 0x2e4415744438886 0x110e22187c707ba 0xabc32d83d90bd1 0x3d417c43d987ba) (w 0x3d6087848d0b6a 0x155a221c44306fd 0x13ac1ec4449841e 0x110c3d943d9855e))) (q (q (w 0x2d6435380e489fb 0x93459e40e58636 0x3f4389870b169a 0x22545e587b9111a) (w 0xab2126c36f0daa 0x1d8459e82d10a7a 0x3f4062870b0e2a 0xdbc1e0862b0216)) (q (w 0x1fd2062cce1051e 0x10f43e480030f16 0xab63d984fd0f8a 0x161423b816301c1) (w 0x5b607c816c82c7 0x13bc1bf80cd0049 0x1f2468187f5055a 0x1c2c59e40cd887a)))) (q (q (q (w 0x160221ec4b1044a 0x4ac3e3450582c6 0xf5c15784270bfe 0x1f1400082ad07ba) (w 0xf643e3412b819a 0x4ac3d7830f0bee 0x33606687c50002 0x2640cf412b8f66)) (q (w 0x25040f5819e861f 0x7ac1ce43d78122 0x4aa1cec19f066e 0x1adc38b43dd8426) (w 0x109e6c68cf3188a 0x69437c85e71a61 0x145e0ce832c8a0f 0x26920ffc1ff09d1))) (q (q (w 0x76c54b84e109c6 0xb8c16b826689c3 0x149629c85aa89c7 0x91a296c2131859) (w 0xfb40064541842a 0x104c215400d83e6 0x85452d45518132 0x156e55d875a8aa7)) (q (w 0x36c40b881450255 0x5c4040812a82e3 0x9e01381e48abb 0xd9c17e8689063a) (w 0x4aa17ec73f0ea6 0x356c525805f0236 0x8fa02fc1490366 0x53419e455f83d6))))) (q (q (q (q (w 0x50409545798426 0xce41d3821e8afb 0x1e4418685899b52 0x23c04c80830256) (w 0x25da041c14902de 0x89c0958cd10352 0x89e3d188b8811f 0x80c35b8a8108f5)) (q (w 0x163e1d08cf3188a 0x24340a486af11a5 0xbec64a459f8ba2 0x284423480d28b73) (w 0x104c1778247085a 0xce2069c4bd0876 0x10b61d883930b72 0x7f2069c0d30391))) (q (q (w 0x1af414d41c985de 0xc94193812502be 0x84c67942118422 0x1334113429b828a) (w 0xf43a682df03fa 0x3114101820f07e6 0x20c14d8cf30a12 0xe8447c403d8292)) (q (w 0x99c185839c844f 0x67c16f82d50402 0x80627d8215048e 0xc92177c9270a59) (w 0x1622193c12503de 0x91a0a5c30d0296 0xe7619e833b0c96 0xc2c19e820f04cd)))) (q (q (q (w 0x7f2234c7351282 0x7c44a1452d85c6 0x4ac0a08cd88b13 0x18922dcc081011a) (w 0x24544b88605042a 0x22841c580011172 0x205a194c3050652 0x3e409188a114c6)) (q (w 0x13ac04985408b77 0x11ec46087df1176 0xa4c14682bd0576 0x162445c83b30566) (w 0xe5c2dd832906be 0x91a194c397174e 0x11a21d9c21509d6 0x7b40f982131906))) (q (q (w 0x22e425d81fd048e 0x24c1d988bb08f6 0xaf415d88c10fbe 0x2e341598293051a) (w 0x18144c142bb86de 0x172e2f983548a83 0xdbc15d82b51719 0x205a15dc8730652)) (q (w 0xbb44878329953e 0x2b42ff88c102a6 0x22ec450800109a2 0x174e15d80350516) (w 0xae439b82991305 0x3e04f800e8533 0x56415cc2071181 0xd522f0c2bb0bab)))))))) (q (q (q (q (q (q (q (w 0x17842f3c8bb0bfe 0xb7c046855e8bc3 0x1af418688330256 0xa6c10a86b10d76) (w 0x17842e9855f8aa6 0x2c8a145c28b0576 0x11f427b42bb86ce 0x13ec2f5447d89f2)) (q (w 0x154c10a86670d76 0x174e2ea855f8abe 0x134419445d58bce 0x54c17688a115b2) (w 0x22ec01a85fb1182 0xca61aa85d50ba6 0x22fa2e9cb650635 0x15f423445d58282))) (q (q (w 0x2640fe81ed03e6 0x17cc10a8213122a 0x15f42dc82468afb 0x73a2bec3550be6) (w 0x5040958999129a 0x21cc23482150426 0x138c0bb82b30652 0xd3a0e7c57d05c6)) (q (w 0x245a18bc1d5062e 0x11ac10d8269132e 0x22ec36b83170d12 0x28f40ea855a8437) (w 0x13cc2ac821b09e2 0x2e1c4e683f30a86 0x22ec0c2865b0686 0x17cc30285ff1172)))) (q (q (q (w 0xdbc450800109a2 0x19b414588bd110e 0xca443986c5039e 0x22e407788ba830b) (w 0x73c10dc6050bfe 0x6160c2831786aa 0xaec0ed845d08d5 0xc8c38d848513da)) (q (w 0x73c0c2831706de 0xca4439828b0cda 0xd520e7c2b9030b 0x230427889990cea) (w 0xa2e1948873030a 0x7f215cc69d0dc1 0x1f7c04982b30b96 0x21cc0c288c1059e))) (q (q (w 0x73c14581d30652 0x1a7c09880088127 0x9a44cd84690d92 0x1fd400e88c68013) (w 0xc5e45e81450282 0x85437a8c4f0de5 0xce419e825b0d6e 0xe4c004831708d2)) (q (w 0x73c14580931412 0x1c0c46088730d8a 0x1622004c329030a 0x2645c80090b76) (w 0x24e182818715f1 0x61446082070011 0x2430083548013 0x67a004c1851182))))) (q (q (q (q (w 0x6161098085073a 0x61e19b820b0481 0x2222044c0890391 0x22ea003c00701fa) (w 0x7264608873048a 0x2282053c0a71141 0xbec01a831d069a 0xc2c16d83c9188a)) (q (w 0xd7c0a483a1188a 0x43c4f7831c839f 0x29c45083a106be 0x19b40e381cf0ff6) (w 0xc1413282a8814f 0x29c05841cf8742 0x83c0ca40a782b2 0x281a0cac3850c3e))) (q (q (w 0x35f2103ccd1082a 0x15e2122c57509b6 0x84c286428b8742 0x2b5a154c0850826) (w 0x87a16dc58f11be 0x1adc1d186f30cb6 0xe843438149188a 0x9060f48240862f)) (q (w 0x4b6331820f0259 0x1ed20b2c16508d1 0xb8c34a43298b26 0x4aa1a6c4bb0c8a) (w 0x15521a7c807105e 0x249c66d83eb048a 0x143c20985510132 0x9160da862d098a)))) (q (q (q (w 0x1e8c47b877d093d 0xfae304889886ab 0x3b4079c99101e5 0x118401f40ed8cb6) (w 0x70c18144158ede 0x117618f84148607 0x4c00c80170559 0x127e0dd8cc688c3)) (q (w 0x249437a86d108c1 0x4c09544618ae2 0x12d4009c019002e 0x13ac176858b141e) (w 0x1a4200bc65b025e 0x17200cc4bf0c8e 0xfa02ec7e90226 0x11e209ac60d026a))) (q (q (w 0x28bc37b84030d6e 0x11e62b883a1172a 0x2ad42bc8179102d 0x1f7c55e82cf0726) (w 0x20404682ac859f 0x9f414181fc8103 0xe740f583dc811b 0x29545878c9283d7)) (q (w 0x50408e845a84fb 0xc14473855c873b 0x253c09283dc896b 0x1fc21eec39d08b6) (w 0x253a279c86f11d2 0x22b2286c213029a 0x29cc21c40098012 0x9b6136844a8aab)))))) (q (q (q (q (q (w 0x1412225c1e90cbd 0x15761b7855b8a72 0x12d22bcc15101ee 0xf741ce816102be) (w 0x1dea0afc38b0b12 0x7c4237832507be 0x1e3c2ae439d8976 0x43421e87d287bb)) (q (w 0x11be5bf8dd501fe 0x21fc60383530a09 0x33dc21b84ec896b 0x10de29c810f090e) (w 0x14e4060816d0739 0x83c1c1881682db 0x3e41af81871432 0x12ec2c481f10182))) (q (q (w 0x338c19c439d860a 0x15c424481490d7a 0x14162aa83b68977 0x1f642678a9f04a5) (w 0xe622aac5110912 0xfdc2ec425984b2 0x16241af82328733 0xfde3fe850d0182)) (q (w 0x15f6286811f0b11 0x1f3a2c5c6a11145 0x1bec49286f50da2 0xc8616f83208b1f) (w 0x52427e80811309 0x6cc01a828b0baa 0x16e629c8c308517 0x16ee23481eb03f9)))) (q (q (q (w 0xe84058812d0aad 0xf2a2e5c6fd0fd2 0x1bfc0dd887b0642 0xf2e51b85ca8643) (w 0x2f522e5c66d00b1 0x48419580670ab2 0x35f2195c5130236 0x26244ed84cf0ab2)) (q (w 0x21cc43e832b101a 0x48417780668657 0x48628980830236 0x10b2167c1b1059d) (w 0x2304167881706da 0x20c0a4832b0af2 0xb3e28980990fb2 0x29c408d80d30351))) (q (q (w 0xb8c0b381ed03d6 0x11a466882cf0826 0x2640a487d90106 0x25dc03340d38a26) (w 0xfa41f6808f0352 0x19e28981ed0b92 0x1412047c49b1669 0x1dd41cb839506d6)) (q (w 0x1e3c584808f0eda 0x1c943ad411b960e 0x4dc01187131ae6 0x23a4582815d1656) (w 0x46c402834906c2 0x6a627781d10f1e 0x5743c9802313e9 0x13cc583808f1612))))) (q (q (q (q (w 0xb3e3f8810f0f1e 0x13bc0e881a910fa 0x2af46b941a981a6 0x2c14011804711ca) (w 0x1e3c0ae81571656 0x21cc460844d0ff6 0x34c27781d10352 0x35cc3928756808f)) (q (w 0x8c582813713ea 0x10dc07a88748353 0x1fc408785391386 0x1f4a177c41307ba) (w 0xbe419180f504e6 0x11341b7848510b2 0x19b417788730ff6 0x6a2069c0d3008e))) (q (q (w 0x43c59583610f1e 0x6a6087815d02ae 0x5f2177c4bb01a5 0x1334048800d07da) (w 0x2f546c087fd06fe 0x6a20bec80502fe 0xb4a0bfc4ef03a2 0x252c2a182730b6a)) (q (w 0x26f424288590646 0x5f2139c10f06de 0x5f6287857102fe 0x28dc2b586cf0fd1) (w 0x143c5ea8d81187e 0x1bec63f841304e6 0x33220bec17d0ae2 0x2f546c0837f07da)))) (q (q (q (w 0x26dc2f9850f0ae2 0xb320bfcbfb021e 0x13144de8adb069a 0x15c437d8c7f0a56) (w 0x34c177817d02fe 0x13a42678afa82fb 0x15520bfc52b0c52 0x5f406980990ae2)) (q (w 0x1d2408b8b5e85a7 0x36041bf801d0e12 0x133c361886b17aa 0x4c453a8a8b07e6) (w 0x5740ab8b0500d6 0x20340bf8c0d0faa 0x143c2b88c1f146e 0x1ae43b87f1021e))) (q (q (w 0x14ac0bf8a03071d 0x43c03586fb18fe 0x15c40be82d30fe2 0x9142ce406b81a6) (w 0x1bec63f850f098a 0x3e413e40d38ae2 0x52409080831026 0x21bc450817d8a26)) (q (w 0x8409b8078848b 0x1e60ae832302ae 0x7945c5804b0ba5 0x1c4c4fa80af02b6) (w 0x1d2c03c80fd0216 0x32343ad871d0e82 0x1e614786c3072a 0x33844cc826b12ca))))))) (q (q (q (q (q (q (w 0x1fdc43f88a706de 0x229445585fb048a 0x21ba122c06b10de 0x844fa417d82fa) (w 0xaec19181570eae 0x72c385402182ba 0x323403c88e50397 0x8407e810b00f3)) (q (w 0x33844cc826b051e 0x1fdc453887f06de 0x19a010c86f02fa 0x334423481850c8a) (w 0x19e20985130292 0x5f615d846b0909 0x11ac3a081e509e1 0x42c1358ba5191a))) (q (q (w 0x1d84168826302fa 0xedc1d8828f05fa 0x19c3fb836f04d6 0x228c33688a1114e) (w 0x228412280210bee 0x8603588a510de 0x1a9422083990821 0x121444485350a92)) (q (w 0x362408382170576 0xacc16381cd1026 0x741d883b7051e 0x229c5ea8d8109fa) (w 0x25943ed850f10fe 0x1fdc2b886c30bf6 0x229401088ab0976 0x21bc1b7806b10de)))) (q (q (q (w 0x153c230406780d6 0x41c1d888130726 0x1fdc1b7852b0df6 0x19c26280d3077e) (w 0x1ac43780210a1e 0x22dc459811a8043 0x1fea033c001115a 0xf74035c00904e6)) (q (w 0x259c0b841858042 0x1dfc0f2c1b50132 0x1fe2122c515146e 0xc45982450352) (w 0x79628a81e48353 0x61601081a90309 0xa451685dd188d 0x1444328b1f11aa))) (q (q (w 0x17dc29c84d110f2 0x32a443888730bf6 0x840c288770336 0x14629184688053) (w 0x334a0c2c4b510dd 0x23645d283b1094a 0x31246a9826b1332 0x228443f88a70612)) (q (w 0x6a644f88a506de 0x916014802110de 0x31246178453095d 0xdc43142638fee) (w 0x6fc2e08171156a 0x145424b87db098e 0x170c32640378132 0x1a540fe828308ce))))) (q (q (q (q (w 0x1bec66d8ab50566 0xdc45584c50826 0x26428a81e50efe 0x914010802910de) (w 0xec407e8078806f 0x363c1358999003e 0x21fc453836f0272 0xdc3fb88a5113e)) (q (w 0xde010802910de 0xa3c24e875f05a1 0x2e941d88255165e 0x354c46c826b1332) (w 0x21fc45383091892 0x21bc44f836f1142 0x138c11a817680f3 0x15b43e784950f82))) (q (q (w 0xd344a082c1124a 0x1e40b8c4c50df6 0x17ec2fb88ab1146 0x8401488a5006e) (w 0x12c41fd8d1e8043 0x4741bf40298b46 0x144c2868083024a 0x3e450b872e806f)) (q (w 0xd7c1ba81e9064a 0x15640b184771102 0x14e458485810b0a 0x12a203cc30518ee) (w 0x1c4c0ab84390e9e 0x37541f184e50e2a 0x168c258883b02f6 0x47c45c86330c7a)))) (q (q (q (w 0x19b400081d10afa 0x137a0f2c8870a1a 0x79440b823586ea 0x143403c87fb160a) (w 0x7440108703006e 0x1e20f2c66d0002 0x22ec2868703006e 0x74401081e5006f)) (q (w 0xda03cc66d0002 0x8433680790d86 0x10a01bc00103a2 0x16142c084770bba) (w 0x230444d80438a72 0x75a03cc00103a2 0x1774634845108de 0x29c20ebca3308ee))) (q (q (w 0x144c0af80830b26 0x31dc02141e58132 0x22a413487728087 0x9160ab8c630262) (w 0x43409e88670879 0x12c4112863d048a 0x9160f4852c827b 0x55c03481310ee6)) (q (w 0x13941f8425582ba 0x9f6685843d0e8a 0x168c2588255021a 0xe743fd88b9160a) (w 0x104c0f28043110e 0x40e8802100f2 0x11dc0b44043806e 0x22ec44781748507)))))) (q (q (q (q (q (w 0xdc00081d10086 0x28cc58382828087 0x14e42c28c41174a 0x1a6436188bb111e) (w 0x74401b80430d2e 0x4741e640378002 0x144c0418daf024a 0x30440f14043860a)) (q (w 0xb840fe89031666 0x1d1c440826903d2 0x25c5198b210ab2 0x1c0c29c8c310faa) (w 0x21cc182886b0cda 0x1d3c3c48028823b 0x17742b1876d0f26 0x5b45938a3310ea))) (q (q (w 0x1fc4583811d10fa 0x21dc43986c30086 0x840e8803710d6 0xd7c6d240298002) (w 0x144c231821103fa 0xf8431a40378132 0x1265838048823b 0x10e429c84b901c1)) (q (w 0x22bc1128b07011e 0x220c45988b10816 0x7a4192416d9612 0x285c440835f01f2) (w 0x28cc24d855902c6 0x1fe43818539164e 0x841828b0902da 0x32a445688831166)))) (q (q (q (w 0x19b401485b10002 0x5d607c8cf682db 0x31a41ef841d06a9 0x14e404d8b750b0a) (w 0x102c45785a316f6 0x22cc45880210132 0x104c2d88ca9115a 0x4014816d116e)) (q (w 0x14e40eb8b268137 0x22b40b6809b0ff2 0x32a445888b31106 0xa600080290b62) (w 0xfdc04dc3291aa1 0x26a0b6c50f0ae2 0x258c621409b8ae2 0x1e8c23d83f30c9e))) (q (q (w 0xc1400283370406 0x15c40b6809b0ffe 0x19ac5a2416d8a1e 0x15c42668311187e) (w 0x75e1828337041e 0x5b6010816d0051 0x3040eb820b03f9 0x75e0f78091099a)) (q (w 0x84629886dd10d1 0x37543c2870d0cfd 0x36040eb80cc8507 0xa3e28785710a1a) (w 0x2a0c1c142d18cda 0x7d42d68325122e 0x45a169c305023e 0x1c2409e87490a66))))) (q (q (q (q (w 0x18cc2588b05174a 0xb4c40d88190d86 0x36041bf801d03de 0xb4459282350a1a) (w 0x143c2b8800103a2 0xe0c19641178cda 0xa408b816c85a3 0x151c68e41178042)) (q (w 0x7bc169880d17ce 0xa3c3f8837f10ea 0x15c4021850d1b02 0x1102021c66d0a1e) (w 0x27145a1852708ae 0x151c276869f09a6 0x10a0b6c10917ce 0x10e0148021022e))) (q (q (w 0x71208bc09b1009 0x103c43687e70112 0xd3426284131062 0xc141668d8103d2) (w 0x1bec63f80870a1a 0x15c408b80d3098a 0xb4a08bc0210a1e 0x14346c0837f03de)) (q (w 0x21f411a882105a7 0x4a170c50f0ae2 0x143c2a7854d06f2 0xbbe2b886fb18fe) (w 0x7140f4808906fd 0x15c428682cd1b02 0x22637d808705de 0x45c0a882e10826)))) (q (q (q (w 0xa4010850f0086 0x1dfc42d804c8087 0x45e0da8172809b 0x102c45786330099) (w 0x145404c81170002 0x336c03b842a809b 0x22dc20984c50df6 0x26420588af009a)) (q (w 0xe0a026c0010a2a 0x7c40608187041e 0x1d6a03bc305099a 0x4f438986510b7a) (w 0x28f411284b10b46 0x2c1444983e30c66 0x220c4598077115e 0x1fe411a877f0002))) (q (q (w 0x168c13e413d8002 0x22bc25880ff021a 0x4441817104aa 0x1fe409e88b70826) (w 0x16c465488b1009a 0x8400080290086 0x307c2f980368053 0xa44db838b03e2)) (q (w 0x15f44db40378042 0x14ec0c540438cda 0x10c60e804d94ca 0x307c45d803717f6) (w 0xa4010866d0bf6 0x79403b8ada806f 0x10e01080290be6 0x14e41ba816313b5))))))))) (q (q (q (q (q (q (q (q (w 0x10c0f287fb0fd2 0x8407b80290be6 0x10c0f287f08087 0x10e01485f30042) (w 0x2c9c51984770091 0x14e42fb8c77104a 0x18f41b281688093 0x28cc23b853902c6)) (q (w 0x223c4618b27160e 0x1dc0e889150092 0x84014803709de 0x1a40fe40378086) (w 0x3e41db815d0566 0x7c4060858906be 0x3fc024891481ff 0x13440d40498be6))) (q (q (w 0xdc0e880491176 0xa4021815109de 0x272c6d140378042 0xd7c07c80438a72) (w 0x21cc60080c10b12 0xde0148021006e 0x222024c28f136d 0x84024804d81a6)) (q (w 0xdc28780290be6 0x12603b89b6806f 0xdd44e683df0bc9 0x7c40248c1d0a8e) (w 0xa42f98021136e 0x252422587728093 0x197c16b81fc8113 0x5140a080cd03de)))) (q (q (q (w 0x3582069c0990112 0x248419b829f0426 0xc940f4894108d2 0xd7c22880f90662) (w 0x2c9c2ac816308ee 0x2b6c63b8b2d1466 0x1dc48a853901a6 0xa42f98021060a)) (q (w 0x156a024c049006e 0x3fc3fd835f01ee 0x2aaa069c15f0182 0x28cc0b1837515ca) (w 0x34c48a8c0718ee 0xa42f980210092 0x21c415088728093 0x22ba024c0370092))) (q (q (w 0x17ec2fb88b702e2 0xdc024800310aa 0x2dec1e740298052 0x14bc29e882d0056) (w 0x5ec31985a31076 0x14342be87011146 0x1b0c45380210306 0x228445288ab0bf6)) (q (w 0xa445081850052 0x143c2b882d2806f 0x75c0f1858a8093 0x14346c0812b003a) (w 0xec41638b2f0e7a 0x12440983531416 0x17ec01b85710a1e 0x229c43780211156))))) (q (q (q (q (w 0xd5201bc029114a 0x382024c4b91762 0x5ac48f80d38a7a 0x122070c3b70782) (w 0x12c45bd80e106e6 0x228c5d285a3044a 0x21bc09087f700ee 0x2294361887f114e)) (q (w 0x8401b866d09de 0x12601481850052 0x17dc451802100ed 0x12d401488a50092) (w 0x126014886f1142 0x104c024850f0099 0xf3a01bc021006e 0x20ec6a98c67003a))) (q (q (w 0x120404483090a46 0x840af88a30b46 0x22ac2fd889f114e 0xdc01488a1114a) (w 0x227c45388a104c6 0x12601488a5006e 0x13628a8099022d 0x2c2c26c800b175d)) (q (w 0x12c409c8d8f003e 0x228c21f800b8d86 0x12402687f700ee 0x21fc43780210306) (w 0x22ac2fd8037113e 0x2aca024c029114a 0xdc44f88a10612 0x13601480491026)))) (q (q (q (w 0x10fc3658549079d 0x1a8452486e70056 0x168c2fd88a71076 0x14203bc8a30c66) (w 0x24aa028c1e903de 0x2264a7816f0426 0x43619a820b047d 0x193c379858d0df1)) (q (w 0x43419b82030bb6 0x24ac19389070e0e 0x14404481450a46 0xc140af88a30b46) (w 0x8404c804d0a2a 0x229445585fb0d86 0x3fa026c0490052 0x1fdc1a98077099a))) (q (q (w 0x22ac0248813009a 0x227c452886f0042 0xa1a024c029006e 0x13644f88a10612) (w 0x1bec28a82770aa1 0x197c1ac804d098a 0x7f40a282d71256 0x264122805108d2)) (q (w 0x104c01b80290042 0x104c07f404d8092 0x7c1fa851e80a3 0x21fc0c181390016) (w 0x227c36184b10bee 0x5ac64640779146 0xd8c38583b70762 0x1dc40980fb020a)))))) (q (q (q (q (q (w 0x168c12a84b1044a 0x1fdc02888a30bee 0xdc0248413009a 0x229c43f88a50d86) (w 0x86010802910de 0xfa014c5b90f95 0xde36889970172 0x23a40478b070eb1)) (q (w 0x2ccc18c8cf68093 0x1363fe87050c66 0x14645d80ad1159 0x11a40f582df02cd) (w 0x144c0a484a30106 0x1d0a03bc0990baa 0x80c02981ed02ee 0x18c42ed85d90b92))) (q (q (w 0x134c22b86df0882 0xddc1ef869f0d46 0x10c2768da306ce 0xe62021c6c30a72) (w 0x204434e8a270ca2 0x1d9437386e30c72 0x16da029c5391a4a 0xd7c014808985d6)) (q (w 0x10c081811500a6 0xec07b87ff0d86 0x122029c5a90742 0x744584815d0046) (w 0x14c3c7810f09de 0x8e27781d10076 0xce4565808d1b7d 0x574098806908d2)))) (q (q (q (w 0x1124123404982ae 0x14e17580970112 0x8c22680490ff5 0x8e26680770742) (w 0x8c089804900b9 0x8426680770742 0x14c2dc87e28047 0x133401d85fb0742)) (q (w 0x12451b8c1c8093 0xec01185fb1176 0xf445d40238042 0x36342b78559050e) (w 0xe8404c828b0a26 0x2243f0403d8042 0x33dc618835f01ea 0x43c1d085390f06))) (q (q (w 0x2c72024c9b7009a 0x270c38283130db6 0x168c319883b105a 0x22ec22688b90d86) (w 0x2062024c9b70092 0x13a434f8a3713ee 0x205a044c113180e 0xf40248089146e)) (q (w 0x8e010803b0046 0x1bfc5ca83ff08f1 0x10a011c0210046 0xa6c156800d01f2) (w 0x1443c780990baa 0x22c445980210076 0xf626680230002 0xf43fc810f0085))))) (q (q (q (q (w 0xec028878f099a 0x445888b30042 0xc64274403d8046 0x18cc59986e70d3e) (w 0x10e000892913ee 0x144000803d115e 0xf6010803b0046 0x1f940b082df08d1)) (q (w 0x7cc1f6800d03fa 0x175414d87c7001b 0x1e2c5fd40498132 0x17ec4db88b10092) (w 0xec028803d0be6 0x10201ec0230042 0x8c01e80498006 0x2f8c0ff40238042))) (q (q (w 0x8cc3198b2106f6 0xd407b87fd0fd2 0x31ea01ecc0701f2 0x23c5838b09145a) (w 0x34746d140899032 0x84603803d0112 0xf607c84ef03a2 0xdec1378653150d)) (q (w 0x205c361854709be 0xf445d87fb1172 0x80c1cd8325024e 0xcdc060801d03de) (w 0xc140ca822703a2 0xd401d83a104ca 0xf627780210046 0x1bfc19081dd08f1)))) (q (q (q (w 0xf60108023007a 0x8c044c1950181 0x9c4373408d8042 0x18cc5998c11075e) (w 0x11ec32986511252 0xe8418283370406 0x1fe445785a3023a 0x444188b31162)) (q (w 0x124028808d136e 0xec0118035007a 0x29440ab40238042 0x27d40e5403d863a) (w 0x42c07e808f0f26 0x57403889f4811b 0x23c3c9808d02ae 0x1fdc2c2852f0a7a))) (q (q (w 0x129c43f88a700ee 0x8c1d080530fb6 0x227a038c0210076 0x14c3ed807106d2) (w 0xe8401188a10076 0x3415640538042 0x2642ea829b00ee 0x8dc3fb400d899a)) (q (w 0x22840298813001a 0x14e26680210046 0x6ec1e482d51979 0x10461f847880e3) (w 0x16bc3fb8d891b1e 0x133402986ff001a 0x1f6a006c0210046 0x15bc2c88559133a))))))) (q (q (q (q (q (q (w 0x2b9a029c5130292 0x23c1e780778a7a 0x20ec6328bc50056 0xec2d188a70c66) (w 0x228c01088a1114a 0x1032046c023001a 0x70414d815511d6 0x1bfc04c845d0a2a)) (q (w 0x25e30682910b5e 0x11cc21f84790081 0x152429a81e1079e 0x1fdc083863f05e6) (w 0x18cc2d78813012e 0x34451808d0dfe 0xec01188a5114e 0x354c257400d8042))) (q (q (w 0x10645088a70612 0xc941e7853f0e01 0x31945e281d30056 0x11ec32886331076) (w 0x296c1018265114e 0xae45185a3060a 0x265c44085731351 0x228437f83c305be)) (q (w 0x22452d820f0056 0x341d08305032a 0x8401d8023114a 0x17540a485ba801b) (w 0x104c1e580238132 0x594211402b85da 0x17540fe8ba304fe 0xf2415484130132)))) (q (q (q (w 0x22617686fd0742 0x156424c834d0f2d 0x1fec37e8a33164e 0x1034000808915b6) (w 0x19b41d4802b01ce 0x2c4154841317fa 0x8400682ed0dfa 0xac087803c8057)) (q (w 0x1bf41d080b106be 0x19b402c8021001a 0x1fda015c021001a 0x103404440418082) (w 0x204c11b87f70046 0x2c409688a10aae 0xac1d082a900b2 0x104c1768bfd0cda))) (q (q (w 0x8e010800d0dfa 0x34011866d038d 0x243fd400d8042 0x863b887f08013) (w 0x1ac00684fb12a9 0x25044884023808e 0x264187824704f2 0x24e2015c21509f6)) (q (w 0x11c3fc80010046 0x25c2044c00d0056 0x22401180670476 0xac3f84023808e) (w 0x21cc6548c29086e 0x3427d80470046 0x137403083da8047 0x100c0758a751056))))) (q (q (q (q (w 0x32023c50f13fe 0x9cc3fc40618056 0x3427d804700c2 0x11c0cd80230006) (w 0x8e00684fb0046 0x19e32d82150b31 0x2552044c00d0046 0x138c1d9408d89d6)) (q (w 0xcdc0a083a50102 0x13ac10a85cf1ada 0x8241a840818cb6 0x14e404689bb0056) (w 0x224011800d00d6 0xac3c587f080d7 0x224035887310e2 0x12fc009406b801a))) (q (q (w 0x322435980ed18a2 0x22609786fb0ae2 0x209c20f82e30031 0x8542f586b30de2) (w 0xc37d84eb0cb6 0x66006802300d6 0x8e2a986bb05e9 0x20cc04882df048d)) (q (w 0x173c203866707b2 0x373c5b086bb061a 0xe8410a85530046 0x6600c800d09f6) (w 0x2082011c4fb008d 0xf5c1ec4047846a 0x8546d4850d066e 0x6400684fb060a)))) (q (q (q (w 0xc940428cc280d7 0x25040f48187033e 0x854015833b066e 0x5ea015c4fb060a) (w 0x21629c863302ea 0x1ac00c802b0019 0x1ae18285528033 0xe541cb808f01c1)) (q (w 0x228c56085a10762 0x13ec201829705ea 0x21fc453800d042a 0x22841b780191156) (w 0x9a046c01910de 0x28f434482bb0c66 0x9ac15e87470eba 0x227c1b783b70ea2))) (q (q (w 0x21fc453886f011a 0x9e00c88ab1142 0x236013855f0019 0x56c03482970401) (w 0x53a048c131042a 0xc3404884fb1a46 0x8542a9833d0d76 0x643fb800d0742)) (q (w 0x19c013c027011a 0x4ec5c74067801a 0x9ac1c980c5168a 0xfcc4cc836f0762) (w 0x30c2f587f71146 0x854040886f0686 0x228443f88a7131e 0x9c275865b0cda)))))) (q (q (q (q (q (w 0x64033889f001a 0x8e0068023004f 0x13e40e986a71989 0xacc27d804b0036) (w 0x3f41db80691ae6 0x4e46c78d43003e 0x1b141b7896510fe 0x227c00682151156)) (q (w 0x6403087f70046 0xbec10b877e8037 0x1bfc1d08a5b00e2 0x1fdc011801b10de) (w 0x64006821500c2 0xb643e7401b804e 0xd0c2f588310d66 0x224097865b042a))) (q (q (w 0x1bec00b886f09d6 0x6400680270036 0x10c40fa8636802f 0x85418283370726) (w 0xcec43789410056 0xc1410a806b066e 0x6600c8017001a 0xe944a084e30481)) (q (w 0x13ac1828215066e 0x3600680170032 0x96c1d38923122d 0x1be42478332802f) (w 0x5e00b833d0672 0x157200cc71b1039 0x189c08d801b9136 0x8e29c836f0dc6)))) (q (q (q (w 0x340118cef1181 0x3e42678da28047 0x144c1808d930a12 0x52461887d50362) (w 0x14e451b880d059e 0x1540e8802310e2 0xe842b74027801a 0x16443e6402b804e)) (q (w 0x276c289814900be 0x9c0158559133a 0x281c20b80d68057 0x257a025ccd1040e) (w 0x34d402584310116 0x1b440c486f90eee 0x32a025c1b70742 0xe840688d351422))) (q (q (w 0x97c20b8d8080c3 0x19e045807f0886 0x4c05284bd00c1 0x2a52025c1b70096) (w 0xbc406886bd0146 0x10ec0db83a10922 0x245a030c4b3088a 0x3441728d35006e)) (q (w 0x184218809d162e 0x19c025843b0966 0xdc43bb4037836e 0x12e06880d91422) (w 0xcfc508823901a9 0x22c03f8443061a 0x2f4a025c3a10096 0x12c218850309fe))))) (q (q (q (q (w 0x4c24c80a50097 0x15642bb85750afe 0x1ec3e581b7006e 0xac29c82891862) (w 0x9c006805503a2 0x4443bb8d588057 0x311469782fb0616 0x1c42034c1b300c3)) (q (w 0xddc0818b3112e6 0x1a2438c89a506be 0x741f6804f03a6 0x1f740d98069132a) (w 0x1e3c1448c310ff2 0x22bc51b88150a72 0x3402a8607047a 0x3402a81d10056))) (q (q (w 0x6cc251402b804e 0x1ac14487fe80d7 0xac4588a371036 0x3402a81d1004e) (w 0xae0818836804f 0x17c2035c2891009 0x17a013c0270046 0x2b451b881711fe)) (q (w 0x21cc45d88c100a2 0x12a02fc023004e 0x15d400980a5097a 0x1f7c0db80370aee) (w 0x11343fd88731966 0x14402f8a37102e 0x9c00680231182 0xcfc155821e8047)))) (q (q (q (w 0x2032013c0630df2 0xe4c33982530906 0x1ad435e84db004e 0x15c46a884890292) (w 0xde0068a370046 0xdc18f86ff0829 0x5fc60640378046 0x203465987d50a1e)) (q (w 0x33bc3f8810f146e 0xdc011800d0ae2 0x70c3bb88cc8097 0x14ac62a805c80a3) (w 0xa444e285950376 0x1bdc327850f010e 0x1dbc2ff85710742 0xdc02580230dfe))) (q (q (w 0x6d42414037801a 0x122426d8a371042 0x176a025c5711aa2 0x1a946e9817d0caa) (w 0xc742a180f508fe 0x26f424288590eca 0x1e3c2ff871b06de 0xd2440288d10d86)) (q (w 0x3401b804b0be2 0xe4c33940378046 0x1af4517802710ee 0x354424481490d6a) (w 0x233a025c8cf0ae2 0x17601b800d19de 0x34d44d380510fc5 0x1bdc36981310862)))))))) (q (q (q (q (q (w 0x28bc30683a11486 0x15c402e88770dfe 0x34011804b0ffe 0x1da41d64037806e) (w 0xd74141841108e6 0x220c5008397072a 0x21c416585ff1166 0x1d9400188b70092)) (q (w 0x4ca025c00d10aa 0xa0c26080a50c62 0x28041cb839506ba 0x12c2b9841f0ed2) (w 0x1c8433988af0efe 0x220c3498a3706de 0xb2c42a85ff1166 0xc45b804910e2))) (q (q (w 0x12e00680370046 0x1c6c45988831039 0xb2c02587f9021e 0xc45b804910e2) (w 0x8e00680370046 0x1da42d584730821 0x28041ae83ad0a56 0x19cc1b78397072a)) (q (w 0x12e0d88bdc806f 0x1760a483a1084d 0x222202fc149088d 0x14a40c8406380b6) (w 0xc2c1c480ab02f2 0x33cc6228435043a 0x21cc40b87310baa 0x15d40098cef1466)))) (q (q (q (w 0x28dc02f85590aee 0x17e00680230292 0x1c61b386cd04ad 0xfc04e8015019d) (w 0x19c12f851d0886 0x6bc28e4015836e 0x15d43748013078e 0x8745088557002a)) (q (w 0x182c33286670406 0x6dc201835b052e 0xb3c3f48005009a 0x8c08d82890052) (w 0x28dc27781d10c0e 0x62014c05f001a 0x353c3ef40198596 0x80c10e8a11002a))) (q (q (w 0xa5c30586650cce 0x563fd840306b6 0x13611889fb0cf9 0x80c0268b190585) (w 0xa5c30583e90c9e 0x15d4009840306b6 0x6443980150aee 0x13bc0e8878f0046)) (q (w 0x28dc40b86070576 0x11343fd88431172 0x56014800d00be 0x6e00a801b1181) (w 0x14a405588f10321 0xc2c1c4821d0026 0x10d467985770aea 0x1742ea8c450366))))) (q (q (q (q (w 0x8c0a4801b10fa 0x1ac00a8a371042 0x5600a88d11182 0x6e37f81c1010d) (w 0x1af4014c5070bc5 0x19cc1c984890d6a 0x2032026c00d0ae2 0x33440098a370022)) (q (w 0x144402684090292 0x8c28881430036 0x3200dc0150ae2 0x1014010404d99de) (w 0x13400d80150046 0x4c00880ba8037 0x50c204814919a2 0x5400d85710a22))) (q (q (w 0x76c3e940158046 0x1c6c42c83231296 0xd242f8836f090a 0x56006801b002a) (w 0x31cc457860b12a9 0xacc24c83fc8037 0x3c59889f1132e 0x26542ab80bd013a)) (q (w 0x1a44e48c871a46 0xe8461887dd0c16 0x28dc40a81b30a72 0x21c402188af0b4e) (w 0x15430388ad0036 0x6e00a8023001a 0x22b400d82890ff1 0x5400680551166)))) (q (q (q (w 0x107c0528b688037 0x1142638037012a 0xa0c208806308e6 0xe5c1ca8c8d06ba) (w 0x6d45048a010eca 0x28dc42c87210efe 0xb2c45988830c0e 0x6c024887106de)) (q (w 0x8e00a800d00aa 0x8c3fc810f0031 0x22cc00d804910e2 0x5400680551106) (w 0x29e44aa85f08033 0xc00088c10be6 0x3400a8019116e 0xc140a48b62802b))) (q (q (w 0x116a00dc2cb0033 0x8e27781490aca 0x1e7456a87850955 0x2c64136827104ea) (w 0xb2c44387fb103a 0x35aa01bc60715f2 0x10e584808f160e 0x22f41c0844f006d)) (q (w 0x2c1c1cb8410806f 0x11dc37a86c90dbe 0x16042c283930ab2 0x2dd463b82cb076a) (w 0x341d487030a72 0x8b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,15100207189),(2,12819038232),(3,2150098844208105591415719946510340),(4,123159664394264),(5,141574580498294928518602043450045896032281),(6,40),(7,869289846107152517),(8,1013422626637553797),(9,14631420108),(10,16106823733),(11,75566719199019678519771286),(12,968358036886683696),(13,7932789064564864352297),(15,1677901829),(16,72544072586067930839711808),(17,9003051557691952341044),(18,8412152194057900466201),(19,619039541068568668145546608681),(20,619039843300095630497195376793),(21,50583239565331),(22,515045322516465967765447049350),(23,7674638256168252850309),(26,12953264180),(27,39881383685484937053692222863707742249),(29,16107708528),(30,855716918106202132),(31,131956026753228),(32,1008889886327627860),(33,34156065550752798139031577),(34,8855446023826032992321),(35,8855139778500810514457),(36,123709421002837),(37,66498484090637877402304657),(39,7231862353554964619397),(40,68010121003036020837564549),(41,64986884103266819451396180),(42,62128246136873),(44,15101075568),(45,14647097636781151133702),(46,1040453574143254681),(48,7121163872514973245493),(56,53332018683957),(59,7584096333),(60,72543813822683112144543809),(61,85772107948056),(62,7932820611758059298951),(65,118761685459092),(66,508962289740324916),(67,140752589611168),(68,1085495069049102551),(71,7584096335),(73,73750120209131876523606057),(77,1013428677843820596),(83,9445818456409219014752),(84,77380144857958567122698416),(87,17614360282423148789742580149585592324),(88,1153054011194613948),(89,104465550336023),(90,72846340961487932533964896),(95,58280626544665),(99,9445818456959444320409),(100,44734424758331830916784180),(102,80273342496853),(105,29319771890911131768201276),(110,4501537032622733172755),(114,19608222558516474070673989311232548900),(115,117655261069376),(116,132504104444057),(117,127008694264018),(119,15504023604),(120,20273019115432268041168146584536784942),(121,633901169101698146527235145905),(123,548888),(128,127003861770292),(143,1080950232232017972),(145,86321931657268),(146,84122639835188),(148,132506655056025),(149,9798992004),(151,132506655138011),(153,8707894648065815584908),(154,8855450584057690726560),(159,69521647351997886754103337),(163,73752924452052735045443636),(165,1035946121661300777),(169,141300197097568),(172,1085494518823264352),(182,36890458415854177118396534836745707545),(189,666594874036551732),(190,277328794749613409626547912724),(192,52291945363584463420923956),(194,105563586043988),(198,963854438668697652),(199,15503605935),(201,468412297619251205),(203,66498963705999737574629509),(206,103915459944500),(208,1315893708569132548068715563213403113769811972),(209,51682885550105),(210,9224412491528900444350),(212,69521499733013699924336693),(213,51681207427091),(227,12952928308),(228,8265109680521260826688),(230,1013406683718885509),(231,1153054008711544884),(232,876630),(238,1153045214095073436),(239,47832312815641),(243,10773348927599370608644),(251,125905692565556),(252,125905155432500),(253,774709854475821097),(258,557139818430878128198046449689),(262,88859885123836129285840932),(264,18777455066104475232828505643152703532),(269,1008864047334326313),(271,1035923583015108649),(272,8855301943827497320489),(273,140753931976926),(274,4353900032388328071215),(275,1080982121021997108),(282,46733606494233),(283,53329870954521),(289,8855234388183684874281),(292,118209245290548),(293,1103503968993730758),(294,152464114416257645016788940963889182744601),(295,8264843990133075779605),(296,554003234286264358),(300,3910998008641085620268),(302,8412404431376664789033),(305,5608287636599564066900),(306,12953116724),(307,12483674284),(309,4362510381),(321,18777536203173854621226421661844488236),(324,477434892519907353),(328,15101280465),(332,4169432590548499554345),(334,8302034753247283224721),(336,6510272597),(338,3984965149812209393705),(339,454914143926263849),(343,131951194325124),(344,16040190086),(348,7248568380),(352,140753663410348),(354,8302007723402040770693),(358,132506252402860),(360,73751042821099125910700084),(365,5192774734523558306082395724881961),(366,4353900032386247565359),(375,132506252402845),(379,794715),(383,255041944664605417660546752534),(384,7932996254342885589137),(385,1153045212618170420),(386,1466420),(387,118209043963956),(388,123151678365780),(395,77380144754359828210565161),(402,103365100077108),(406,9002857882567748780084),(407,12751913012),(409,999917328065257639),(417,132506655170726),(418,140754267390145),(419,4353895527688920752169),(421,968378385436033159),(423,8892362091552159506578),(425,105563585937469),(428,138000387440692),(430,123709420601360),(436,62128917241873),(446,8191322728968857239697),(449,103915527053364),(450,106115557072948),(451,2292174757820739140422202672136236),(453,16443547700),(454,8560329707615746170945),(456,103915594154037),(463,127006546477231),(465,137455128289455),(476,66800826302577616448790664),(477,16175128769),(478,1098981675117879348),(480,6510305340),(487,32039855012066195602448388),(493,116008275722372),(498,468396903785209861),(499,1459221259950268420),(501,77380144857963515462033613),(503,73751042776026291164971060),(508,262474421489161483201370275844),(520,34156176199688194714189870),(524,17614238560735380151424584671998345233),(525,557140121105163047488917315734),(527,123710025072726),(528,2150190460839210870385625769623570),(532,7121235941655359758489),(536,131955824976004),(537,153825244228829025491736873224252082716713),(550,8264825944947502260245),(554,67076719624269),(555,8187912261),(559,127008090284239),(565,33853944789819433645621292),(566,18611342133928866166819387589742051344),(568,103364025548837),(573,60480052568102),(574,531472590289100822),(577,68010268689594547740868765),(579,414377898519330841),(580,1013431976379170969),(581,8191210120283186585670),(582,490939092184629273),(586,1153054011127603376),(591,77380144799411770893017245),(593,131955825049753),(598,12396716474023572766736),(603,1013429776952729684),(619,531478088451285014),(624,3800484189481346703401),(632,59377990410276),(634,51682885550102),(640,130300315705397),(651,73751042816595526283329588),(653,72846304058932653953048658),(657,84122774044756),(658,486442091774746677),(660,122608030015634),(665,508966138500735047),(667,9445746394416463192209),(672,454892702644117542),(674,468400752277233669),(677,2150173130585465956269840052797468),(683,106115557081245),(690,8523084894718000807988),(692,1031428778540843060),(711,8892344075504315891902),(717,9445746397716004733073),(719,8523404686578112266292),(722,122407650382626227061620802),(729,119687567288493311418531906),(735,132506655137968),(738,1099010815599329485),(741,16175079617),(742,1080969473349263401),(764,463926289976598566),(774,15101288641),(783,106115557081140),(785,13429734148748914237484),(797,62871263752303636082950277),(804,9445818460806594437293),(812,596755108945682171909834072162),(815,783716505653289012),(824,132506655170775),(825,508942496181952553),(827,1085494518689226902),(833,116008544272436),(835,118210252030105),(836,3959857188),(845,8522832658500157775897),(882,4362444841),(887,8449455543861774262324),(896,671110017394835484),(901,1787965337157812228),(903,1751958533056086060),(906,1842008532686258180),(908,50581561843748),(913,123314603042287727034343490),(916,123709487759495),(917,3318031),(921,3318037),(924,3318043),(928,3252517),(933,3252519),(934,106114550431894),(938,32038858743756181790359570),(939,1783483730447679532),(940,262470492037476332790977060868),(941,1819512527466643500),(947,594279228904297681318298443801),(948,1080987620459790493),(956,10773348927599370608649),(960,3252549),(961,436895897126084633),(962,508966138500735024),(965,436896998315434009),(967,5704802357),(969,14610298737421724516418),(973,73752740007113499922038812),(975,3318097),(978,4362584123),(980,901254202544546668358113001492),(987,9445818463007228567728),(992,132506520756388),(999,1013429777288773836),(1001,4132561619850535206916),(1011,8302030241950000717958),(1038,262468980437430407245248929817),(1041,8301958157414907936913),(1042,6510256205),(1043,140754267521196),(1051,50583239294995),(1052,123708011421849),(1064,3689691127350883926025),(1066,126458938441830),(1067,132506050895924),(1068,46733271146501),(1072,72241841117653475872006294),(1085,106115556941876),(1088,140752387981484),(1090,3837377668281373466665),(1096,8892362091552226476165),(1098,47831507476487),(1136,12953239604),(1138,262463238002884740209696759812),(1142,66498963579883003948712076),(1143,1031422181135917108),(1145,123709488226454),(1149,119307280056404),(1152,1153058959735447742),(1154,110016751094943378238251052),(1163,137454927200428),(1165,9445818456959310102681),(1166,77378373754336014845083793),(1167,262470492037476332793191841836),(1170,132506252337342),(1176,7895895596213285339188),(1184,1564844),(1186,725163659089313856),(1188,11745280052),(1191,11141300276),(1192,73752924452052736723288116),(1204,648564530192195625),(1205,8892344075504718160017),(1209,2150190453584585897409895756611588),(1217,3837377660034230853670),(1222,57181383336013),(1223,132506722296001),(1227,16845750444),(1228,4362510384),(1234,414377898519330836),(1235,22541666271249),(1242,3837138962656239230993),(1246,414377899324776473),(1250,67103352950386161726840915),(1256,382843355278901268),(1259,71333560125763489279221905),(1260,8117414155484079988869),(1261,53332622876701),(1264,14966071388),(1266,9999425558),(1274,1787965337627713540),(1279,127008694296791),(1280,35738154770449),(1282,554007631661555782),(1285,4362469405),(1288,13825794191),(1290,1085491219684073617),(1293,1044962122512515238),(1295,66497856833787026402869393),(1296,64877293658137),(1302,32040223973969267557703684),(1303,137454054727873),(1305,6510329941),(1307,5704687645),(1313,9445813951710079991958),(1325,12953469094),(1338,1013428677844189334),(1340,131956697014313),(1349,1013428677844287638),(1352,1080943079768596521),(1353,126459138875433),(1355,463926291520200745),(1358,1080943081043664937),(1364,1153054010657718444),(1369,6510329885),(1380,14942159953224739758086),(1381,15235268758),(1386,4169432557562009690129),(1393,486445941139406884),(1397,752191854459879465),(1401,22541934731269),(1404,62126769537065),(1405,123709488251087),(1410,5704458259),(1411,6510305365),(1412,62128917225549),(1413,207993875794555023565875363844),(1414,14966071381),(1417,3837386660635610390535),(1420,1787975785739788313),(1431,1751958533525987372),(1432,106115489988768),(1440,6174507067),(1441,6174498845),(1442,130857119236286),(1444,8892199942722308931744),(1446,14905446628855839596585),(1447,277330607695589446404865884176),(1454,6174416941),(1461,531472589483352083),(1462,46731995848709),(1466,6174548027),(1469,4353900032388127006799),(1475,132506655170758),(1476,1085494518689046718),(1480,132506655146199),(1481,2089338278454304056201834943021062),(1485,9445818464106941382847),(1488,53332622827535),(1490,532539),(1493,7674566190327676338225),(1494,9445602264932789985425),(1495,531476438914899987),(1498,127558852591791),(1507,4362469421),(1509,29139809804293),(1514,122060287959175),(1523,46734747344921),(1526,753731),(1527,10404369013426366930965),(1542,8302034753247350333585),(1545,67102393219790921095675942),(1546,67077457584181),(1547,119859250946199),(1554,999917878962176153),(1559,6510313559),(1561,97868078956694),(1568,67075914219597),(1569,123709488251078),(1570,12953469078),(1577,1085494518890610903),(1594,46731190542358),(1595,6510256195),(1599,9445818456959444811991),(1602,999917878962077875),(1604,1153058959735447774),(1606,1783483730917580844),(1611,1810499),(1617,35738288988177),(1621,8302034751047588905117),(1622,725165861937774608),(1625,22541666254865),(1635,77380144799411770892746909),(1640,120411020517526),(1648,4362584117),(1652,508967237810921513),(1653,12684107824),(1655,62126769479721),(1659,59380138156052),(1667,14832058428),(1682,53332018757692),(1687,720660063086346385),(1697,5838675976),(1702,4362584093),(1705,6510329933),(1714,77380144799411771630887057),(1727,77380144655278989489971345),(1728,122060287959187),(1735,5838675988),(1740,8707854109071897763973),(1743,7248535643),(1745,53332018872340),(1768,8560257638483614703761),(1770,7248502869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080858 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x36045ea812507b5 0x1362898c250106 0x21e4021405f802a 0xfba031c86b0fe2) (w 0x2c1c1c581f9145a 0x89c042801d0ffa 0x10c27781d1060a 0x128424d84ef03a2)) (q (w 0x18c29c8c770b0a 0x3400a804500be 0x21ca022c53913c2 0x207200dc0350036) (w 0xb2c57c805f86e6 0x1fec45e888700c7 0x1be4355879a80cf 0x31d40ab82ab01f2))) (q (q (w 0xe8452d8131043e 0x19c439826511c2 0x54182801b0ff6 0x88a034c045001a) (w 0x1a0c381833b10c2 0xd42b280230292 0x2cc2011c30509de 0x1e4c0db87850566)) (q (w 0x269c58c824f0fbe 0xe7c098861f02ae 0x221c033887311c2 0x37544c68305117a) (w 0x18cc00686070ff6 0x11400a80ef1172 0x1a400a802300cf 0x21ec08f81908047)))) (q (q (q (w 0x205c29481b7013a 0x269c63a82610fbe 0x296c0a58131043e 0xc1413288e1044e) (w 0x6c3fd803710e6 0x54011801b00ce 0x26a00dc00d008a 0x5400d80238a22)) (q (w 0x1161518220806f 0x19e1da83731919 0x1a61c5819d12a1 0x310a035c50f0035) (w 0x15c435a86d10906 0x15c4668841a80ff 0x18e41f384e68103 0xa0c67489c50f02))) (q (q (w 0x8441cb864f191a 0x2e9437c801d06e6 0x142188af9076a 0x13bc0e880f70ffe) (w 0x3032041c6070596 0x18c4d387d7192e 0x13bc0e885710106 0x11406840838262)) (q (w 0x604045809d039a 0x47c4d387d5098e 0x20c3f88bd50862 0x1bfc03f80810262) (w 0x3400a806b010e 0x11601b801b0ae2 0x32ac4ff845f007d 0x6c2b880450a1e))))) (q (q (q (q (w 0x1fa41658a0a808b 0x203c031406b8fe2 0x5b443b407f846a 0x1fc040c80d10d6) (w 0x143c04386ff00d6 0x6c2b8800d0c0e 0x11427781d1006e 0xc4675832c808b)) (q (w 0x109402b83db0066 0x842cb82cb08ca 0x92c26e82910026 0x117c37f8c8514ea) (w 0x21c20180eb13fe 0x3400a80450a1e 0x8601b801b0ae2 0x9a018c11f0ddd))) (q (q (w 0x15c45458a750d6a 0x2bec3b48196804f 0x1ad436886d3065a 0xd7c01380830d56) (w 0x1418282cb076e 0x36045ea82af023e 0xb42022c5710a1e 0x1be416286670066)) (q (w 0x117c12586b50026 0x11420180eb13fe 0x146c0811f055e 0x3400a830517aa) (w 0x6c28780370ae2 0xcc035800c8067 0x1aa2019c0370fe2 0xf54447848b0d86)))) (q (q (q (w 0xe5c3aa83d107a6 0x2be41b98b0500c6 0xde1da83930c0e 0x2a2c61986af0a2d) (w 0x4c40e9811f0406 0x2b541828bd50462 0xdc3ea8075134e 0x143c2b881b90b9a)) (q (w 0xde27781d10c0e 0x20427781d100fd 0x842b88015006e 0x6c30380330a1e) (w 0x1d9c0094021801a 0x100c4ff845f0a16 0xcc28785710042 0xe141de40218036))) (q (q (w 0x28bc11388810d56 0x1bfc2b883050067 0x6e00d8021002a 0x233c2ff807910f9) (w 0x128a010c01b001a 0x11b201bc8050362 0x14ec4ed858508ee 0x2c1c54880371042)) (q (w 0xcbc1c983b51946 0x201453c88c90292 0x54010869b01de 0x2304468889b09de) (w 0xec006801b10fa 0x19c1db40218036 0xacc0e68a90806f 0x2f546c082af006e)))))) (q (q (q (q (q (w 0x234444d8b190a1e 0x11c01188050ae2 0x840068023100a 0xca01dc01b002a) (w 0xc1401d887d02a6 0x15c42bd801b002a 0x17e448f401b8042 0x80c0478b07072e)) (q (w 0x220c2b48337115e 0xd0458483051166 0x1fe2010c39315f2 0xb2c1da80210086) (w 0x22cc45688831162 0xc2010c00d00aa 0x31d440a403190f6 0x1fe409880250062))) (q (q (w 0x21c40c688e104ca 0x322018c055115a 0x3bc3fc88af0aca 0x5401880210d36) (w 0x15400d88ad0c0e 0x11c41164021801a 0xcdc0a282031262 0x1fe2018c305065e)) (q (w 0xd7c1c9803100c6 0x220c3038af9076a 0x12443882cb1166 0x8400a800d00aa) (w 0x1de411640218036 0x3bc46740338462 0x22dc00085ff14f2 0x3400a801b0042)))) (q (q (q (w 0x6e037870a802b 0x5342188701028d 0xca010c38b060a 0x16a4010833f0406) (w 0xe4c59780250e7a 0xc1400c83b50fee 0x60c1af836f06e6 0x181c453818515f2)) (q (w 0x22ac16583a909de 0x54450800d002a 0xe8402e80168067 0x5e0a48c450d6e) (w 0x541d080531155 0x1c5439187928077 0x55c03780fd0e16 0xbdc0478bcb02b6))) (q (q (w 0x2f2c04782f70eb2 0x21fc453804380ee 0x22ac450803b0fee 0x23ba022c00d002a) (w 0x89c012813113ca 0x1fdc022830511c2 0x2284277800d0076 0x54019886f002a)) (q (w 0xe4c01480268067 0x21bc35a86bd0ce6 0x26c0a480170912 0x5e2b888ab0a22) (w 0x540068cef1155 0x29d43f38c0c804f 0x143c39488f30fb6 0xcfc101823100ea))))) (q (q (q (q (w 0x14ac29040298ae2 0x1f6c06f80e3053a 0x2cbc39689a70232 0x1b2c6cf8813114e) (w 0x55c45186330866 0xa40988021003e 0xd7c1b983650726 0x9c1828af9076a)) (q (w 0x229c1658a0b1026 0x5c3fb857110fe 0x3445580330c0e 0x1443ed4021802a) (w 0x53421882b1134e 0x290c37b86d30262 0x1bfc517860d0742 0x5c3fb802110de))) (q (q (w 0xcc2b8800d002a 0x136422a83f8802f 0x13dc27a801d0d3e 0x229c098852309ae) (w 0x286c575804e803b 0x3c2010c60b07da 0x9e14c86330a66 0x845da82b30851)) (q (w 0x204c01388a30c16 0x1a7c1f98ab308aa 0x13dc27a800f114a 0x4c4291801d09ae) (w 0x1f6c2b0887f114e 0x21bc0de806106d2 0x181c1b487db19de 0x1b1400688a11156)))) (q (q (q (w 0x3e00a8017113e 0x229c00780430fed 0x3445088ab10fe 0xbdc1c3400f802a) (w 0x1dc1b98365072e 0x21fc4538af9076a 0xd443782cb1142 0x3400a88ab001e)) (q (w 0x3c05f87f6801f 0x5c44f88a71142 0x28431d400f802a 0x148c24982b1007e) (w 0x209c37a84b7028a 0x9ec4cb82430e9a 0xe841e283c90722 0x251437f860d1072))) (q (q (w 0x15ec006899910de 0x8600a87f7001e 0x6ec37f85370269 0x166c3648d068053) (w 0xce00786ff068a 0xcc369835f1239 0xe8400786ff068a 0x14cc2a586de8067)) (q (w 0x18c409988a28077 0x113c052803b004e 0x13dc27a87cf0d3e 0xcc2ac85730b0e) (w 0x1f6c0dd84b70052 0x28840ef89a71026 0x181c43f88a70272 0x5c44f86c50af6))))))) (q (q (q (q (q (q (w 0x183400680151156 0x2664013c86f001e 0x2eb2010c021002a 0x1bfc54e82b30742) (w 0x22ac01082cb10de 0xa60078015001a 0x22ac01082cb004d 0x5401487f7001a)) (q (w 0x14ac01c88ec8043 0xc9429181410a32 0x48c19c843302f6 0xd941c988a3036a) (w 0xe2c1af835306e6 0xc140498af9076a 0x3c303887f114e 0x8401a886f0596))) (q (q (w 0x9e00680151156 0x1fda014c4110cf5 0xa2013c015004e 0x8b410685670bae) (w 0x1c2c0f38baf16d6 0x7c21987410e96 0x4e45108037072e 0xb2c1da88950c0e)) (q (w 0x1b1457c836506e6 0x5c44f887f114e 0x54013800d1156 0x2a744da40178042) (w 0x296c18182030fb6 0xc1400b886f0dfe 0x3c00a88ab0c0e 0x3e0138021001a)))) (q (q (q (w 0x76408a819313a1 0x5e33888b8802b 0x209451982f70b49 0xedc1b9875b18ee) (w 0xe541cb8c2f03a2 0x171400940218a72 0xedc02f87fa804f 0x22b445e88870032)) (q (w 0x2664010821b0002 0x3a440d4021801a 0x1f4a014c8770ffe 0x3494373871903aa) (w 0x13b2019c53910b2 0xc6401bccf70fa6 0x96414a822d03b2 0x14e4019837706ce))) (q (q (w 0xa541bb82588073 0x76c4c182a70d12 0x21d201cc5390072 0xa201dc98f0ce2) (w 0x181401d803f8512 0x28dc01c85f30bfe 0x744007866d001a 0xbdc2d9403989de)) (q (w 0x31dc58c8a33104a 0x3c4f088568087 0x11e0a4832e808b 0x3402180450fe2) (w 0x11627781d10a72 0xe601083930072 0x19b401c82a101cd 0x22b201cc021001e))))) (q (q (q (q (w 0x22ec2ff8001014e 0xe443981590dfa 0x86007800d0042 0x1b9a01cc45908d5) (w 0x12629c8d250c46 0x13e29c87a919ed 0x1460c9854509d9 0x29a01bc539006d)) (q (w 0x14ac63f40538dfa 0xe5c23586df00ab 0x1b24227866d072a 0x15c437a86d10026) (w 0x841c989250df6 0x37441b4057801e 0x168c23d897309aa 0x12243ff405d8d86))) (q (q (w 0x17c028805c80bf 0x323402a8bed1632 0xedc1b2800303a2 0x1b24327865b00ae) (w 0x15c437a86f70d6a 0x3c010800d0df6 0x2c643fc40578726 0xedc1af836f0062)) (q (w 0xc4418393191a 0x74402b800d0042 0x3ca018c0210006 0x196c48085bf0c1e) (w 0x1ea02bc4c50df6 0x1bec3f88857093e 0x171443a405d801e 0x4c35986ab00b2)))) (q (q (q (w 0x15c449286f50da2 0x19b407383930df6 0x840188003001e 0x11ec0e7887680bf) (w 0xd0412c82950a82 0x17c02a86e306be 0x1b2432781d1001a 0x15c437b865b0dea)) (q (w 0x19b407383930df6 0x840188003001e 0x1acc36880268063 0x22437a8a930d56) (w 0x249437d800d0ae2 0x2152013c5f3001e 0x342ff802700ae 0x15c45544027801e))) (q (q (w 0x2f1c07340558df6 0xc413480550cda 0xe4c0108003004e 0xc61da8021801e) (w 0x1a8c22b88510bbd 0xc6427484ed0d3e 0x150411682311826 0xac00a807112e6)) (q (w 0x11402bc6c30a72 0x21ac00081d1001a 0x1865a28b9080bf 0x21cc02f88770cb6) (w 0xfa02fc031001e 0x3451b878f00ae 0x3c5c4800103a2 0x17c37e80a7008a)))))) (q (q (q (q (q (w 0xda02bc031001e 0x150411680330632 0xac00a807112e6 0x28cc43940158a72) (w 0xde02b85590062 0x19b414480150051 0x343c78a37001e 0x1bf458680a6802b)) (q (w 0xde0078057006e 0x52029c05310e5 0xa2400281490cee 0x5600081d1001e) (w 0x34021804d0009 0x54002c00103a2 0xed4029853913c2 0x5601b8021001e))) (q (q (w 0x19b400a83b501cd 0x560008021001e 0x75429c83770e31 0x14c0734021801a) (w 0xde000800f0cda 0x39c01b80210089 0xc4000800f0cda 0x27840024043802a)) (q (w 0x8429c8043000b 0xc40738015006e 0x56000800f0cda 0x249437a86d10025) (w 0x2032010c5710df6 0x28dc02c803785de 0x682021c00f0cda 0x42402888370d46)))) (q (q (q (w 0x20342a38be71686 0x21ac43b86c305de 0x193c02a826903a2 0x84021802300ba) (w 0x15c437d86f70cb6 0x3c000866d01ce 0x215c00a8031001a 0xc407385710086)) (q (w 0x3c00a80010cda 0x3c1d080368043 0xbbc00a4037946e 0x4007866d01ce) (w 0x4c432c40518062 0x20345f38c750d46 0x21dc3f886c300a2 0x39c01080370046))) (q (q (w 0xc4000800f0cda 0x8601083a1002a 0x39c010857118a5 0x4007866d0062) (w 0x215c3f84015802a 0xfa010c5710046 0xec43b81c7146e 0x19b427781c903a2)) (q (w 0x18142ff85f3001e 0x1e2c0144037801a 0x22ec43b81c7146e 0xdc073800d0bfe) (w 0x21d201fc00f0cda 0x17cc4c788730a36 0x1344362800d0c0a 0x3c336803701ce))))) (q (q (q (q (w 0x540188037807e 0x71404588908063 0x2f546c0834f019a 0xbbc287808700b2) (w 0x19b442a8a930ae2 0x3c37d800d0bfe 0x2e6a028c031002a 0x14432d812f0522)) (q (w 0x9c00786fb0be6 0x374200ac031002a 0xe2013c1490602 0x14e42928d2516ea) (w 0x150c0be403186de 0x9c3fd844d137a 0x1f7c40b86150992 0x16a43368a370062))) (q (q (w 0x3c15f82b50592 0x6b2013c00d002a 0x12b2018c5631742 0x2dd43ad879f104a) (w 0x2c643ab40398a72 0x1563fd8051974a 0xe444380010ad2 0x3c33682b5057e)) (q (w 0x15e00a800d0592 0x7dc40b835f13ad 0x25046a683b10c8a 0xe43ef80570726) (w 0xb2415a82bf004e 0xacc007866d001a 0x9e00081d1002a 0x8ba02bc3671681)))) (q (q (q (w 0x16c014897300da 0x12408781150632 0x1c3c5a787b1009e 0x28dc007866d0eae) (w 0x545ae802b0f1e 0x12629c800d00ae 0x1e0c37182510051 0x2144117404f8a72)) (q (w 0x368c62084e70632 0x176c12882dd0d46 0xa3429c802b0d86 0x6dc5a4402b8526) (w 0xac3f1881b10ee 0xa4c15b804f06be 0xacc0078049051a 0x28dc00081d1002a))) (q (q (w 0xac019404f801a 0x13c1d0804910ee 0x54007866d001a 0x114015c00103a2) (w 0xac00280270b52 0x14c01385a90a72 0xe2013c00f004e 0xad4164800103a2)) (q (w 0x13941914033857e 0x4fc0ed82a70093 0x152027c8b906de 0x221c15f82b5008e) (w 0x87a02ac015001a 0x48c0d8894f00fa 0x205c02887fb0292 0x1541c983a71a9a)))))))) (q (q (q (q (q (q (q (w 0xcc44387df009e 0x3416482b5057e 0x74400a800f0cda 0x1aa2013c0270002) (w 0xa436185a309c2 0x269424386d9062a 0xac0ed8ae30e32 0x14e4007800d146e)) (q (w 0x1600280448053 0x9c02985390052 0xafc01c4027801e 0x22b4014c2c9056a) (w 0x40e8802701ce 0x54007866d001a 0x22ec4658028804f 0x3401385ff007e))) (q (q (w 0x9e00a800f0cda 0x54019803b01cd 0x16a4000866d001a 0xae00780270c12) (w 0x21d41d089e11711 0x4a43f840398a72 0x1bf4307868c8077 0x2b8c24386310076)) (q (w 0x196c159803903b6 0xcc0738539004e 0x3c336800d002a 0x39c002802b0002) (w 0x3c336800d0066 0x1629c8001002a 0x2212015c5a9002d 0xdbc0ed82a70092)))) (q (q (q (w 0x6c41c18a1e8067 0xe612483070246 0x183c5c8859f0169 0x72401588b90066) (w 0x9c2e8800f0cda 0x340008005115a 0x17cc1c680268003 0x231401440058002)) (q (w 0x1814007866d000a 0xdc00680150002 0x123427840058002 0x5c43980090436) (w 0x1814115800502b2 0x3c00680270002 0x3e40344001802a 0x2632287b6800b))) (q (q (w 0x28dc16682ef1032 0x3c37d80150566 0x8d43e540178002 0x1bec00440278f9a) (w 0x541598001059a 0x1443fe4029801e 0x5c01180291116 0x3400a82bf056a)) (q (w 0x5e000800303a2 0x33404f808b0059 0x2f540ee80271b02 0x96c17784c50a1e) (w 0xacc01982cd0046 0x34164800f0df6 0x5c0008571002a 0x5415985be802f))))) (q (q (q (q (w 0xb32013c00f0002 0x181404488c30012 0x3400b85f30bfe 0x437d80150566) (w 0xee420f4017801e 0x6fc48d80c7012a 0x132c37d80030566 0x5400682c906ba)) (q (w 0xa60008017001e 0xad401480510ff1 0x220c4598015057e 0x3400080170006) (w 0x2db426a80ae802f 0x14ac10288751686 0x31fc004880d03ba 0x9a4435887705de))) (q (q (w 0x10c01082cd00b2 0x1bec00a82b303a2 0x19b400b80e70ae2 0x340008003001e) (w 0x28043ed4001804e 0x524026837d06de 0x400688a1030a 0x6c0ad40038752)) (q (w 0x3f400ac8e5191a 0x3384135803d002f 0x21fc453836f1796 0x6e00087f7001a) (w 0x2392010c54511c9 0x9e0ae815700e6 0x8b409582030695 0x4640f381f901b6)))) (q (q (q (w 0xedc1af8545065a 0x3e42d483050716 0x11ac15c8b7a8053 0x10bc069402b923e) (w 0x9c01483ab0056 0x1b0c597872d0e7a 0xe5427780250b52 0x19b4014c39705ee)) (q (w 0x6140c1887f114e 0x3c00086e50752 0x1cc4fa402d801a 0x2da019c15d02ae) (w 0x6ac06f81a70ac6 0x7a01bc11913ea 0x2c4c01b83e50166 0xcc07c832d03a6))) (q (q (w 0xc1427780250716 0xd7c3ab872b0e66 0xec43d282b5169a 0x6c01683b51946) (w 0x6140c1887f114e 0x43fb86e50752 0x14019401b801a 0xad401283050eae)) (q (w 0x25041da8ce10f4a 0x1fdc372801b0726 0x21fc45381850006 0x13bc45288a10752) (w 0xaa001c00d0002 0x11c48f836f068e 0x1617b8393072e 0xec43ed836f0071)))))) (q (q (q (q (q (w 0x3c33680051946 0x40c2887f114e 0x1b0c3728ba50752 0x2f2c00b4005801a) (w 0x1b941c98029004e 0xc45f78032802f 0x2d3448f87570e72 0x1fdc00b83b5056a)) (q (w 0xbdc5d286e5000a 0x16046a9852b1566 0x3c33680030ab2 0x2284006887f114e) (w 0x932001c001114a 0x1fdc1db86e5056a 0x400181a8800b 0xcbc184801c802f))) (q (q (w 0xe4c00b82631142 0x227c45286c3114e 0x6e00080031142 0x6c4184801d1a5d) (w 0x227c36188a10246 0x1f6c00b80410002 0xea40c2801b1946 0xc44f88a51142)) (q (w 0x182001c001001a 0xdbc32d83b10726 0x1fda00bc00f0006 0x227c00b869b009a) (w 0x400688a10006 0x6e0ed80e4802f 0x30541ca8d5308d6 0xe4c0d286c90612)))) (q (q (q (w 0x9ac4cc83b1056a 0x5c36283a90cda 0x2284007800306de 0x662012c001001a) (w 0xe4c1408ca3195a 0xe0c1ac81a5122e 0x1fdc091818f0cbe 0x229c617852b017e)) (q (w 0x3c450865b0752 0x941828001001a 0x22840018185002e 0xa9200bc3a90002) (w 0x183c451868f0c62 0xedc26182b30ce2 0x196c2bb85750026 0x28043ed800f0006))) (q (q (w 0x96000800d06de 0x1ec423a8a051209 0x2e94597891f0036 0xdbc1e08d530b06) (w 0x9ac1d883b7056a 0x21fc453800f0cda 0x4006836f0ab2 0x2284012889f0d8a)) (q (w 0x25a2012c001002e 0x1a6c3fb80190072 0x660068001113e 0x6c44ec825d1a5d) (w 0x63c1c184190fb6 0x2fc3fb81010246 0x3443f88a7174a 0x228400c830501de))))) (q (q (q (q (w 0x14ac29786e50002 0x942c085831aa6 0xea40c280170ab2 0x400188a1001a) (w 0xad400380148007 0x1fdc4cc83b11796 0x3c50087db142a 0xc000887f114e)) (q (w 0xb34134836f001a 0x3592003c00f0006 0xc37d857b11f6 0x3450087db001e) (w 0x8a44cc40178002 0xdbc09c8d4305fe 0x6c24a88a28033 0xdbc36189990566))) (q (q (w 0x15cc2b687cf089e 0x21fc00c87f7002e 0x3400780030df6 0x1c000889f06de) (w 0x269a003c001114a 0xb246518cb30042 0x5407d8026802f 0xbbc4098d4d15e6)) (q (w 0x21fc45380230fee 0x3400080070dca 0x163a00cc00f0006 0xe4c3fb81b5198e) (w 0x2804651801706a6 0xea4000887f114e 0x3400780030df6 0x1bec0df80c68043)))) (q (q (q (w 0x2a011c00f0006 0x1c2c56484d908fa 0x228c11287570eb6 0x363c44a801f0012) (w 0xba401187f70272 0x229c5d280210fb6 0x3c00186fb10fe 0x3445286c30dca)) (q (w 0xb0400c8001113e 0x3c00180070df6 0x44291832e8013 0x5c1a983930fee) (w 0x21fc4538a011946 0x25241c1400b8752 0x208c0258357182e 0xba008c54f0246))) (q (q (w 0xcbc19b85231422 0x35341db83930566 0x6fc008881306a6 0x68a008c3050752) (w 0x4e45108baf0842 0x2c3ed80110fee 0x227c3e7844f097e 0x15642b985710ada)) (q (w 0x1b0c00386e50012 0x4453800f114a 0x1a42003c00d0006 0x322417486c90a02) (w 0x228a004c65b0582 0x113c1f586c50036 0x15cc2b88013113e 0x28043ed84cb0012))))))) (q (q (q (q (q (w 0x196c00686fb06de 0x3c0018007025e 0x2a44b540098002 0x1f6c1a982b30996) (w 0xe4c65183b1076a 0x3437d83a90dee 0x3c00180070cb6 0x353458540178002)) (q (w 0x22545d7801f002a 0x443fb81391b1e 0x1b14372800b0fb6 0x15c4009889f097e) (w 0x2400b85590ae6 0x229c0078007025e 0x34001800110fe 0x28445d589988007))) (q (q (w 0x10041a180950362 0x13241d48185170e 0x3bc1b78a010fb6 0x17fc45286051146) (w 0x40068003001e 0x19b4077836f000a 0x19c444f887f114e 0x229400786051146)) (q (w 0x400680030bfe 0x4bc1f58012800b 0x2282003c65b0df6 0x2e1c2008007000a) (w 0x17fc30288a51146 0x4007800d0006 0x156455988128007 0x86403283330aae)))) (q (q (q (w 0xc5c0588687188a 0x3400786fd0292 0x4001886f0742 0x228c09b8b92800b) (w 0x113c24a89a700ea 0x1b446bf80130fb6 0x1bd417383890cc2 0x3c37e82c10dee)) (q (w 0xc43783a1001a 0x36640fd40078002 0x18543e086430c92 0x2a5c1a383ce8013) (w 0x14ac24c80091146 0x354c2c085830026 0x1c2ac85770aea 0x8dc40982f71796))) (q (q (w 0x228400786fd114e 0x4001886f0d86 0x143fb81c7001a 0x2294450800f0cda) (w 0x16000800310de 0x74c14286150b8d 0xc2c18d83a304ce 0x228c17d86b70d62)) (q (w 0x7416d8c451596 0xe8400686c30dfa 0xc437835f006a 0x2c41848001001e) (w 0x3c001886f0dfa 0x1444f88a51142 0x1444f80410002 0x21ba002c001114a))))) (q (w 0x1400080030776 0x172c0074005801e 0x4001800510de 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h15 h16 h28 h36 h44 h60 h62 h64 h81 h91 h92 h100 h106 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3934,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z934 u81 81),(R u100 Z1797 100),(R u60 Z2658 60)⟩,⟨⟨Z175,(R Z4082 u106 106),Z175,Z175⟩,(R u85 Z1108 85),(R u37 Z1971 37),Z2888⟩,⟨Z466,(R u57 Z1254 57),Z2211,Z3310⟩,⟨(R (R Z670 u69 69) u79 79),Z1529,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3957,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,(R u100 Z1861 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z286,(R Z4115 u106 106),Z286,Z286⟩,(R u85 Z1157 85),Z2025,(R u57 Z2925 57)⟩,⟨Z496,(R (R Z1313 u58 58) u154 154),(R Z2299 u173 173),Z3378⟩,⟨(R u15 Z741 15),(R u127 (R u91 Z1586 91) 127),Z2488,Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1037 u92 92),(R u101 Z1892 101),Z2776⟩,⟨⟨Z359,Z4137,Z359,Z359⟩,Z1194,Z2052,(R u121 Z2981 121)⟩,⟨(R u91 Z541 91),(R u21 Z1449 21),(R u62 Z2345 62),Z3491⟩,⟨Z822,(R Z1653 u92 92),Z2583,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1066 85),(R u101 Z1933 101),(R u127 Z2840 127)⟩,⟨(R u1 Z414 1),Z1220,Z2122,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z595,Z1501,(R u15 Z2389 15),Z3546⟩,⟨Z903,Z1729,(R Z2619 u179 179),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3943,(R u1 Z10 1),(R u1 Z10 1)⟩,Z946,Z1808,Z2674⟩,⟨⟨Z179,Z4086,Z179,Z179⟩,Z1128,(R u101 Z1987 101),Z2905⟩,⟨Z472,(R u121 Z1271 121),(R Z2220 u123 123),Z3319⟩,⟨Z689,Z1540,Z2468,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,(R u100 Z1868 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z291,(R Z4119 u106 106),Z291,Z291⟩,(R u85 Z1167 85),(R Z2032 u36 36),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z507 u106 106),(R Z1337 u92 92),(R u101 Z2317 101),Z3386⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1606,Z2541,Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),(R u101 Z1898 101),Z2798⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4144,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1199,(R u100 Z2056 100),Z3105⟩,⟨(R u91 Z548 91),(R u21 Z1458 21),(R u62 Z2349 62),Z3500⟩,⟨(R Z827 u79 79),(R Z1657 u92 92),Z2590,Z3868⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z1076,(R u101 Z1938 101),(R u127 Z2852 127)⟩,⟨(R Z429 u137 137),Z1224,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3245 127)⟩,⟨(R Z612 u92 92),(R u62 Z1510 62),(R Z2403 u63 63),Z3557⟩,⟨Z920,(R u100 Z1750 100),(R Z2641 u123 123),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3948,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,(R u100 Z1847 100),Z2680⟩,⟨⟨(R u100 Z183 100),Z4090,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1132 21),(R u101 Z1997 101),Z2909⟩,⟨Z477,Z1288,Z2256,Z3324⟩,⟨Z718,(R Z1551 u126 126),Z2475,Z3663⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3999,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),Z2753⟩,⟨⟨(R u15 Z308 15),Z4126,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1171 85),(R u100 Z2043 100),(R u121 Z2934 121)⟩,⟨Z512,(R u91 Z1379 91),(R u62 Z2335 62),Z3417⟩,⟨Z814,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2553,Z3810⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4029,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1049 21),(R u37 Z1906 37),Z2812⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,Z1205,(R u57 Z2067 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z565,(R Z1470 u157 157),(R (R Z2376 u106 106) u126 126),Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1672 1) 37),Z2594,Z3900⟩⟩,⟨⟨⟨Z152,Z4069,Z152,Z152⟩,(R u21 Z1081 21),Z1957,Z2863⟩,⟨(R u65 Z443 65),Z1228,Z2188,(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z616 u92 92),Z1514,(R u127 Z2414 127),Z3599⟩,⟨Z924,(R Z1763 u106 106),(R Z2646 u123 123),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z979 91),(R u100 Z1854 100),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z187 100),Z4094,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1142 21),Z2011,(R u57 Z2921 57)⟩,⟨Z484,Z1305,Z2276,Z3351⟩,⟨Z723,(R (R Z1575 u27 27) u63 63),Z2484,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),(R u62 Z2767 62)⟩,⟨⟨Z336,Z4133,Z336,Z336⟩,Z1189,(R u100 Z2048 100),(R u121 Z2942 121)⟩,⟨(R u15 Z519 15),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u62 Z2341 62),Z3447⟩,⟨Z818,Z1636,(R (R Z2563 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R Z2832 u63 63)⟩,⟨Z405,Z1216,(R u57 Z2080 57),(R u62 Z3167 62)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2382,Z3522⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3905⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4073,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R (R Z2880 u64 64) u184 184)⟩,⟨Z459,Z1232,(R (R Z2194 u44 44) u171 171),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u15 Z630 15),(R u62 Z1519 62),(R Z2430 u79 79),Z3610⟩,⟨Z929,Z1785,Z2651,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3935,(R u1 Z5 1),(R u1 Z5 1)⟩,Z936,(R u100 Z1799 100),Z2660⟩,⟨⟨(R u100 Z176 100),Z4083,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z2892⟩,⟨Z469,(R Z1256 u27 27),Z2214,(R (R Z3316 u124 124) u126 126)⟩,⟨Z671,Z1532,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,Z990,(R u100 Z1865 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z287,(R Z4116 u106 106),Z287,Z287⟩,(R u85 Z1158 85),Z2026,(R u57 Z2926 57)⟩,⟨Z497,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3380⟩,⟨(R u15 Z742 15),(R u127 Z1588 127),(R u57 Z2490 57),Z3756⟩⟩,⟨⟨⟨Z87,Z4021,Z87,Z87⟩,Z1038,(R u101 Z1894 101),Z2791⟩,⟨⟨Z369,Z4141,Z369,Z369⟩,Z1195,Z2053,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z542,(R u21 Z1452 21),(R u62 Z2346 62),Z3493⟩,⟨Z823,(R Z1654 u92 92),Z2586,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1068 85),(R u101 Z1934 101),(R u127 Z2841 127)⟩,⟨(R u1 Z415 1),Z1221,Z2126,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z596,Z1503,(R u15 Z2391 15),Z3547⟩,⟨Z904,Z1732,(R Z2620 u179 179),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z957 u27 27),Z1811,(R u100 Z2676 100)⟩,⟨⟨(R u100 Z180 100),Z4087,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1129,(R u101 Z1988 101),Z2906⟩,⟨Z473,(R u121 (R u91 Z1274 91) 121),(R Z2221 u123 123),Z3321⟩,⟨(R (R Z694 u16 16) u142 142),Z1543,Z2469,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1002,(R u100 Z1869 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z293,(R Z4120 u106 106),Z293,Z293⟩,(R u85 Z1168 85),(R Z2033 u36 36),(R u121 Z2931 121)⟩,⟨(R Z508 u106 106),(R Z1338 u92 92),Z2329,Z3388⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1608,Z2547,Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1901 101),(R Z2803 u126 126)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4148,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,Z1200,Z2057,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u91 Z554 91),(R u21 Z1462 21),Z2351,Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1658 u92 92),Z2591,Z3895⟩⟩,⟨⟨⟨Z146,Z4065,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1939 101),Z2855⟩,⟨(R u65 Z434 65),Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 Z3246 127)⟩,⟨Z613,Z1511,Z2409,Z3559⟩,⟨Z921,(R u100 Z1751 100),(R Z2642 u123 123),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3950 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z970 91),(R u100 Z1848 100),(R u100 Z2683 100)⟩,⟨⟨Z184,Z4091,Z184,Z184⟩,(R u21 Z1133 21),(R u101 Z1998 101),Z2910⟩,⟨Z478,Z1293,(R u100 Z2258 100),Z3325⟩,⟨Z719,Z1553,Z2476,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1876 37),(R u62 Z2764 62)⟩,⟨⟨(R u15 Z309 15),Z4127,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1182,(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨(R u15 Z513 15),(R u91 Z1381 91),Z2336,Z3418⟩,⟨Z815,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2557,Z3811⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u37 Z1907 37),Z2813⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1206,(R u57 Z2070 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z567,(R u85 Z1475 85),(R (R Z2378 u106 106) u126 126),Z3517⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2606,Z3901⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,(R u21 Z1083 21),Z1958,Z2869⟩,⟨(R u65 Z446 65),Z1229,(R (R Z2191 u44 44) u171 171),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R Z617 u92 92),(R u62 Z1515 62),(R u127 Z2416 127),Z3602⟩,⟨Z925,Z1765,Z2647,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3954,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u91 Z980 91),(R u100 Z1857 100),(R u100 Z2692 100)⟩,⟨⟨(R Z272 u5 5),Z4095,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1144 21),Z2019,(R u57 Z2922 57)⟩,⟨Z486,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3352⟩,⟨(R u15 Z735 15),(R u91 Z1580 91),Z2485,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4009,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1022,(R u101 Z1889 101),(R u62 Z2768 62)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4134,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1190,(R u100 Z2049 100),(R u121 Z2943 121)⟩,⟨Z521,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2342,Z3449⟩,⟨Z819,Z1646,(R (R Z2565 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4039 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1912 37),(R u127 Z2837 127)⟩,⟨Z406,Z1217,(R u121 Z2102 121),(R u62 Z3168 62)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2383,Z3524⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R Z2616 u179 179),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4074,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1104 85),(R u37 Z1962 37),(R (R Z2881 u64 64) u184 184)⟩,⟨Z460,Z1235,(R (R Z2195 u44 44) u171 171),(R u127 Z3298 127)⟩,⟨(R Z643 u5 5),(R u62 Z1520 62),Z2435,Z3613⟩,⟨(R Z930 u81 81),(R Z1787 u36 36),(R u60 Z2652 60),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3936,(R u1 Z6 1),(R u1 Z6 1)⟩,Z942,(R u100 Z1800 100),(R u60 Z2662 60)⟩,⟨⟨(R u100 Z177 100),Z4084,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z2899⟩,⟨Z470,(R u121 (R u91 Z1265 91) 121),(R Z2217 u123 123),Z3317⟩,⟨Z677,Z1537,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3983,(R u1 Z40 1),(R u1 Z40 1)⟩,Z992,(R u100 Z1866 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z288,(R Z4117 u106 106),Z288,Z288⟩,(R u85 Z1159 85),Z2027,(R u57 Z2927 57)⟩,⟨Z499,(R Z1335 u92 92),(R u101 Z2310 101),Z3382⟩,⟨(R u15 Z743 15),(R u127 (R u91 Z1592 91) 127),Z2511,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4023 u106 106),Z88,Z88⟩,(R Z1039 u92 92),(R u101 Z1895 101),Z2792⟩,⟨⟨(R (R Z374 u16 16) u136 136),Z4142,(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1196,(R u100 Z2054 100),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u91 Z546 91),(R u21 Z1455 21),Z2347,Z3495⟩,⟨(R Z824 u79 79),(R Z1655 u92 92),Z2588,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1936 101),(R u127 Z2849 127)⟩,⟨(R u1 Z420 1),Z1222,Z2135,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z598,(R u62 Z1504 62),(R u15 Z2395 15),Z3550⟩,⟨Z906,(R Z1734 u36 36),Z2627,Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3946,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z962 u27 27),Z1817,Z2677⟩,⟨⟨Z181,Z4088,Z181,Z181⟩,(R u21 Z1130 21),(R u101 Z1995 101),Z2907⟩,⟨Z474,(R u121 (R u91 Z1277 91) 121),(R Z2222 u123 123),Z3322⟩,⟨(R (R Z695 u16 16) u142 142),(R Z1548 u126 126),Z2471,Z3651⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z3995 u106 106),(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1870 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R Z2034 u36 36),(R u121 Z2932 121)⟩,⟨(R Z510 u106 106),Z1339,Z2330,Z3412⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R (R (R Z1627 u16 16) u28 28) u160 160),Z2548,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1046 21),(R u101 (R Z1904 u69 69) 101),(R Z2804 u126 126)⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4149,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1201,Z2061,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u91 Z558 91),(R u21 Z1464 21),Z2359,Z3503⟩,⟨(R u21 (R u1 Z842 1) 21),Z1659,Z2592,Z3896⟩⟩,⟨⟨⟨Z147,Z4066,Z147,Z147⟩,(R u21 Z1078 21),(R u101 Z1940 101),Z2859⟩,⟨(R u65 Z440 65),Z1226,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3247 127)⟩,⟨(R Z614 u92 92),Z1512,(R u127 Z2411 127),Z3560⟩,⟨Z922,(R u100 Z1754 100),(R Z2644 u123 123),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z971 91),(R u100 Z1849 100),(R u100 Z2685 100)⟩,⟨⟨(R u100 Z185 100),Z4092,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1140 21),(R u101 Z1999 101),Z2911⟩,⟨Z479,Z1294,(R u100 Z2267 100),Z3327⟩,⟨Z720,(R u15 Z1556 15),Z2482,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4003,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1016,(R u37 Z1879 37),Z2765⟩,⟨⟨(R u15 Z317 15),Z4128,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1187,Z2045,(R u121 Z2940 121)⟩,⟨Z516,(R u91 Z1384 91),(R u62 Z2339 62),Z3445⟩,⟨Z816,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2560,Z3813⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4035,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1052 21),(R u37 Z1908 37),Z2825⟩,⟨Z403,Z1213,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨(R (R (R Z587 u16 16) u44 44) u140 140),(R u85 Z1478 85),(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2610,Z3903⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,(R u21 Z1085 21),(R u37 Z1959 37),Z2872⟩,⟨(R u65 Z447 65),Z1230,(R (R Z2192 u44 44) u171 171),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R u15 Z621 15),(R u62 Z1516 62),(R u127 Z2420 127),Z3604⟩,⟨Z926,Z1782,Z2648,Z3927⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u91 Z982 91),(R u100 Z1858 100),(R Z2695 u124 124)⟩,⟨⟨Z284,Z4096,Z284,Z284⟩,(R u21 Z1145 21),Z2020,(R u57 Z2923 57)⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3353⟩,⟨(R u15 Z736 15),(R u127 Z1583 127),Z2486,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,(R u101 Z1890 101),(R u62 Z2770 62)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4135,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1191,(R u100 Z2050 100),(R u121 Z2944 121)⟩,⟨(R u15 Z525 15),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u62 Z2343 62),Z3488⟩,⟨Z820,Z1647,(R (R Z2567 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),(R u37 Z1913 37),Z2838⟩,⟨(R u1 Z408 1),Z1218,(R u121 Z2106 121),(R u62 Z3178 62)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1496,(R u15 Z2386 15),Z3525⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R Z2617 u179 179),Z3908⟩⟩,⟨⟨⟨Z172,Z4075,Z172,Z172⟩,(R u85 Z1106 85),(R u37 Z1969 37),(R (R Z2884 u64 64) u184 184)⟩,⟨Z462,(R u57 Z1242 57),Z2201,(R u127 Z3299 127)⟩,⟨Z650,Z1521,Z2437,Z3632⟩,⟨(R Z932 u81 81),(R Z1788 u36 36),Z2654,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u100 Z1801 100),(R u60 Z2665 60)⟩,⟨⟨Z178,Z4085,Z178,Z178⟩,(R u85 Z1112 85),(R u101 Z1986 101),Z2903⟩,⟨Z471,(R u121 Z1268 121),(R Z2219 u123 123),Z3318⟩,⟨Z678,Z1538,Z2462,Z3644⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3987,(R u1 Z43 1),(R u1 Z43 1)⟩,Z999,(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z290,(R Z4118 u106 106),Z290,Z290⟩,(R u85 Z1166 85),Z2031,(R u57 Z2928 57)⟩,⟨Z502,(R Z1336 u92 92),(R u101 Z2311 101),Z3385⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u127 (R u91 Z1597 91) 127),(R u121 Z2516 121),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4024,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1040 u92 92),(R u101 Z1896 101),Z2795⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4143,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1197,(R u100 Z2055 100),(R u57 Z3013 57)⟩,⟨Z547,(R u21 Z1456 21),(R u62 Z2348 62),Z3496⟩,⟨(R Z825 u79 79),Z1656,Z2589,Z3866⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R u127 Z2850 127)⟩,⟨(R u1 Z421 1),Z1223,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z602,(R u62 Z1507 62),(R u15 Z2400 15),Z3553⟩,⟨Z908,(R Z1735 u36 36),Z2639,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3947,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z967 91),(R u100 Z1846 100),(R u100 Z2679 100)⟩,⟨⟨(R u100 Z182 100),Z4089,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1131 21),(R u101 Z1996 101),Z2908⟩,⟨Z475,(R u121 Z1280 121),(R u100 Z2254 100),Z3323⟩,⟨Z711,(R Z1550 u126 126),Z2472,Z3661⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u15 Z305 15),Z4125,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1170 85),(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨(R Z511 u106 106),(R Z1340 u92 92),(R u62 Z2332 62),Z3415⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2551,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4028,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1048 21),Z1905,Z2806⟩,⟨⟨Z400,Z4150,Z400,Z400⟩,Z1202,Z2064,(R u57 Z3124 57)⟩,⟨(R Z560 u79 79),(R u21 Z1467 21),Z2370,Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1666 1) 37),Z2593,Z3898⟩⟩,⟨⟨⟨Z149,(R Z4068 u106 106),Z149,Z149⟩,(R u21 Z1080 21),(R u101 Z1941 101),Z2862⟩,⟨(R u65 Z441 65),Z1227,Z2170,(R u127 Z3252 127)⟩,⟨(R Z615 u92 92),(R u62 Z1513 62),Z2413,Z3598⟩,⟨Z923,Z1757,(R Z2645 u123 123),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u100 Z1853 100),Z2686⟩,⟨⟨(R u100 Z186 100),Z4093,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u57 Z2919 57)⟩,⟨Z480,Z1296,(R (R Z2272 u106 106) u124 124),Z3328⟩,⟨Z722,(R u15 Z1561 15),Z2483,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4005,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,(R u37 Z1880 37),Z2766⟩,⟨⟨(R Z323 u5 5),Z4129,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1188,Z2046,(R u121 Z2941 121)⟩,⟨(R u15 Z517 15),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2340,Z3446⟩,⟨Z817,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4036,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R Z2830 u63 63)⟩,⟨Z404,Z1215,(R u57 Z2076 57),(R u62 Z3166 62)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u85 Z1481 85),(R (R Z2381 u106 106) u126 126),Z3521⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2613,Z3904⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4072,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1102 u150 150),(R u37 Z1960 37),Z2875⟩,⟨Z455,Z1231,(R (R Z2193 u44 44) u171 171),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u15 Z622 15),(R u62 Z1518 62),(R u127 Z2425 127),Z3609⟩,⟨Z927,Z1784,(R u60 Z2649 60),(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z985 u81 81),(R u100 Z1859 100),Z2700⟩,⟨⟨Z285,(R Z4114 u106 106),Z285,Z285⟩,(R u85 Z1156 85),Z2021,(R u57 Z2924 57)⟩,⟨Z491,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3375⟩,⟨(R u15 Z739 15),(R u91 Z1584 91),Z2487,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4019,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),(R u101 Z1891 101),(R u62 Z2771 62)⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,Z1193,Z2051,(R (R u121 Z2945 121) u123 123)⟩,⟨(R u15 Z530 15),(R (R u91 Z1393 91) u123 123),Z2344,Z3489⟩,⟨Z821,Z1652,Z2574,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1064 85),(R u101 Z1932 101),Z2839⟩,⟨(R u1 Z411 1),Z1219,(R Z2112 u106 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z592,Z1500,Z2387,Z3545⟩,⟨Z901,Z1712,(R Z2618 u179 179),Z3909⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4081 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1107 85),(R u37 Z1970 37),(R (R Z2885 u64 64) u184 184)⟩,⟨Z463,(R u57 Z1245 57),Z2203,(R u127 Z3300 127)⟩,⟨Z654,Z1527,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3633⟩,⟨(R Z933 u81 81),(R u100 Z1796 100),(R u60 Z2656 60),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
