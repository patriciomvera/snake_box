import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 1585320401457250336) (lf 3342703)) (node (lf 82209907429036952849072140) (lf 68723570810909) (lf 1657386792662171728) (lf 123155772080156)) (node (lf 10330320810210796666888) (lf 745551) (lf 3326211) (lf 126458199326806)) (node (lf 1335331) (lf 1540282755446358086) (lf 3350935) (lf 1335331))) (node (node (lf 11074084997) (lf 132503030849681) (lf 61029808136231) (lf 3539321)) (node (lf 10403111059) (lf 139100905971885) (lf 1666398938913718322) (lf 131951999451166)) (node (lf 32437673631771) (lf 15906513101) (lf 3375385) (lf 131956831289446)) (node (lf 385063) (lf 14967087323) (lf 3342667) (lf 385063))) (node (node (lf 1677795335) (lf 846777897163456660) (lf 1958123) (lf 83572547584016)) (node (lf 99516339626131) (lf 140200551866527) (lf 8523849851) (lf 16643981347)) (node (lf 10478020867438799962132) (lf 1712209) (lf 3424553) (lf 139654889193596)) (node (lf 10994736881380318609442) (lf 1826911) (lf 3490139) (lf 10994736881380318609442))) (node (node (lf 86321394720901) (lf 16711622809) (lf 69826572574823) (lf 98966247473176)) (node (lf 2080563207) (lf 1630279) (lf 69827243532351) (lf 14362001475)) (node (lf 999886538786652302) (lf 123709085556881) (lf 3506485) (lf 999886538786652302)) (node (lf 11879686309) (lf 123710025195679) (lf 3457381) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 123709890961617) (lf 3457393)) (node (lf 114908697059465) (lf 11658900734476825231388) (lf 132506789224625) (lf 131951865233436)) (node (lf 1261025489527668744) (lf 1794253) (lf 3457285) (lf 136353804124246)) (node (lf 811043) (lf 999917878962077846) (lf 3342663) (lf 811043))) (node (node (lf 2617319431) (lf 16174686353) (lf 1612349146650951718) (lf 3391869)) (node (lf 1946329107) (lf 4228341791) (lf 2089191) (lf 12080021539)) (node (lf 10404369013426501148690) (lf 15906480269) (lf 3522841) (lf 16108052592)) (node (lf 6912532487) (lf 123709890977949) (lf 3424597) (lf 6912532487))) (node (node (lf 73733) (lf 103366241058964) (lf 7584194605) (lf 98965710602256)) (node (lf 99516339626117) (lf 12819308721) (lf 8523833403) (lf 17046986878)) (node (lf 846763051944411276) (lf 6510223437) (lf 3162411) (lf 846763051944411276)) (node (lf 1433763) (lf 69825498701911) (lf 3318163) (lf 1433763))) (node (node (lf 918828892453707908) (lf 8254890043) (lf 69826572574767) (lf 126454038577176)) (node (lf 87421443301523) (lf 5839052807) (lf 1720444884831944766) (lf 15435874371)) (node (lf 18144022470681) (lf 1008921229322190992) (lf 3424567) (lf 18144022470681)) (node (lf 11611185293) (lf 123710025097375) (lf 3408231) (lf 11611185293)))) (node (node (node (lf 1597587) (lf 3288719377) (lf 123709823844560) (lf 3391859)) (node (lf 936845489248239752) (lf 103916399665309) (lf 1085498367650955440) (lf 10940039198)) (node (lf 119309428007061) (lf 1925327) (lf 3383707) (lf 15033262176)) (node (lf 3020201989) (lf 136904298930329) (lf 3457353) (lf 3020201989))) (node (node (lf 4764917767) (lf 3557187603) (lf 16644907238) (lf 3506557)) (node (lf 1677893637) (lf 8523341871) (lf 3080313) (lf 14362001443)) (node (lf 120407060603027) (lf 7449747535) (lf 3522845) (lf 16913358972)) (node (lf 3288653833) (lf 139103322218653) (lf 3359063) (lf 3288653833))) (node (node (lf 204809) (lf 170428463464486) (lf 8389501005) (lf 15771762704)) (node (lf 17044108140563) (lf 12752224432) (lf 208915598884924) (lf 123157382692916)) (node (lf 34636831121435) (lf 6510223377) (lf 3326251) (lf 34636831121435)) (node (lf 1053944579064430754) (lf 69825364451415) (lf 3440993) (lf 1053944579064430754))) (node (node (lf 96217938927759) (lf 12819341499) (lf 110621361574202983892762670) (lf 136349643374616)) (node (lf 118207768879239) (lf 127008023044231) (lf 3162371) (lf 1597547)) (node (lf 53328528793625) (lf 6107619411) (lf 3359035) (lf 53328528793625)) (node (lf 1433647) (lf 122609976598687) (lf 3539303) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 7583703057) (lf 195720318304292) (lf 3424633)) (node (lf 1812127763) (lf 16980091061) (lf 1007667) (lf 123155906297886)) (node (lf 972878684850667668) (lf 1679437) (lf 3211543) (lf 138553498501216)) (node (lf 303109) (lf 136354476007576) (lf 3195211) (lf 303109))) (node (node (lf 10134610055) (lf 1387141674136125476) (lf 909419) (lf 3408255)) (node (lf 3556941829) (lf 17114325179) (lf 3080313) (lf 15436374118)) (node (lf 1286173) (lf 14027448519) (lf 3293473) (lf 138554572243056)) (node (lf 162730942447624) (lf 1135030266232520860) (lf 3490135) (lf 162730942447624))) (node (node (lf 83572078723204) (lf 1396149972701069334) (lf 139104396091565) (lf 85772107743256)) (node (lf 1677910023) (lf 581699) (lf 16980476092) (lf 131953475846196)) (node (lf 86441664369572614550765582) (lf 132506252353743) (lf 3375413) (lf 86441664369572614550765582)) (node (lf 7315267629) (lf 69825364353055) (lf 3539297) (lf 7315267629))) (node (node (lf 44533509398541) (lf 33539064504349) (lf 8855513644349823500462) (lf 10940022812)) (node (lf 1253401) (lf 180325276237832) (lf 3252619) (lf 16912449603)) (node (lf 53328528777233) (lf 22817685524) (lf 3178813) (lf 53328528777233)) (node (lf 4228243495) (lf 53332689952801) (lf 3211631) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 193520556703776) (lf 3375473)) (node (lf 82209907429036952849055752) (lf 68723570745373) (lf 1657386792662171696) (lf 126454307012636)) (node (lf 1261025489527685140) (lf 12175328519692063703106) (lf 3350935) (lf 14362173526)) (node (lf 303139) (lf 1540282755446358038) (lf 3547567) (lf 303139))) (node (node (lf 11074117765) (lf 11879686289) (lf 1612349146651181126) (lf 3187075)) (node (lf 84672462880915) (lf 139100905971869) (lf 2089209) (lf 136350046027806)) (node (lf 50029859676187) (lf 14027432077) (lf 3408153) (lf 136354877866086)) (node (lf 319495) (lf 14832853147) (lf 3178833) (lf 319495))) (node (node (lf 73735) (lf 103366442524836) (lf 1941613) (lf 85771570872336)) (node (lf 86321931657349) (lf 140200551768223) (lf 8389615707) (lf 16644333688)) (node (lf 10478020865789331144716) (lf 6510223439) (lf 3457321) (lf 10478020865789331144716)) (node (lf 1433773) (lf 53332690034775) (lf 3211615) (lf 1433773))) (node (node (lf 95118293082253) (lf 136351858458776) (lf 62129856897103) (lf 13087473688)) (node (lf 5838725143) (lf 5839118407) (lf 69826438225983) (lf 14362894422)) (node (lf 999903581552459926) (lf 132505178579089) (lf 3522869) (lf 999903581552459926)) (node (lf 12685025453) (lf 123710025162959) (lf 3506533) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 123709958095064) (lf 3482023)) (node (lf 792713258540826760) (lf 12685107381) (lf 1085498367919587536) (lf 136349911810076)) (node (lf 101715094462613) (lf 1925325) (lf 3482023) (lf 138552827412566)) (node (lf 1351843) (lf 136904298930391) (lf 3375433) (lf 1351843))) (node (node (lf 4764803079) (lf 1080961229026328720) (lf 1071984270166769830) (lf 3416479)) (node (lf 3556941843) (lf 8523341883) (lf 2089175) (lf 12080930868)) (node (lf 87421711769747) (lf 1695823) (lf 3244315) (lf 16643981419)) (node (lf 127005338427527) (lf 139103053766813) (lf 3473749) (lf 127005338427527))) (node (node (lf 1677860873) (lf 4228276247) (lf 68727060930637) (lf 13087408144)) (node (lf 702645114753925252) (lf 12685090993) (lf 2072701) (lf 12080144436)) (node (lf 990878240020267148) (lf 7583965261) (lf 3244331) (lf 990878240020267148)) (node (lf 1532079) (lf 53332690001951) (lf 3342687) (lf 1532079))) (node (node (lf 1171471) (lf 4228341787) (lf 69826438291535) (lf 10201423896)) (node (lf 118207768879251) (lf 6912794631) (lf 1720444884026638398) (lf 15436636262)) (node (lf 18144022470673) (lf 712787) (lf 3473719) (lf 18144022470673)) (node (lf 15906218149) (lf 140202833862815) (lf 3424615) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 7583703087) (lf 843875) (lf 3252619)) (node (lf 1204243) (lf 139100906021045) (lf 1085497268139327664) (lf 98966650126366)) (node (lf 119309428007049) (lf 1794243) (lf 3293455) (lf 15772418144)) (node (lf 368677) (lf 136354476007638) (lf 3490121) (lf 368677))) (node (node (lf 4765048839) (lf 483379) (lf 16644964585) (lf 3539325)) (node (lf 3556974613) (lf 8523341855) (lf 3080313) (lf 14362632278)) (node (lf 102815008776339) (lf 6375989319) (lf 3359007) (lf 17046683755)) (node (lf 3288637449) (lf 139103053652125) (lf 3408215) (lf 3288637449))) (node (node (lf 84122371432583) (lf 170428463464470) (lf 8389500973) (lf 136349106503696)) (node (lf 1677910035) (lf 12752191664) (lf 1711436586065690684) (lf 126455917625396)) (node (lf 52229017165847) (lf 7583965201) (lf 3178801) (lf 52229017165847)) (node (lf 1417261) (lf 69825364451359) (lf 3473761) (lf 1417261))) (node (node (lf 113810124972175) (lf 12819325083) (lf 140203907735783) (lf 138548666662936)) (node (lf 118208171532435) (lf 1035941177349128326) (lf 3187075) (lf 16107724912)) (node (lf 53328528793617) (lf 2785362) (lf 3391803) (lf 53328528793617)) (node (lf 3288719399) (lf 140202699514015) (lf 3178861) (lf 3288719399)))) (node (node (node (lf 9592469058911473827845) (lf 11216124826914795126800) (lf 23891558436) (lf 3449251)) (node (lf 5570224147) (lf 12684992669) (lf 811091) (lf 126454441230366)) (node (lf 972878684850667656) (lf 7315529805) (lf 3277079) (lf 139653010145376)) (node (lf 99517413499013) (lf 1794139) (lf 3244363) (lf 99517413499013))) (node (node (lf 13355901063) (lf 1387141674136125460) (lf 876643) (lf 3441023)) (node (lf 83417800140907063963435012) (lf 12819226783) (lf 16712016089) (lf 1925155)) (node (lf 33537319477269) (lf 14966989007) (lf 3326241) (lf 139654083887216)) (node (lf 162730942431240) (lf 9298167940976811278492) (lf 3539287) (lf 162730942431240))) (node (node (lf 1155085) (lf 12416622745) (lf 1080994218401956012) (lf 86871619387416)) (node (lf 5838675991) (lf 680003) (lf 16980345020) (lf 136351522422836)) (node (lf 87421577519247) (lf 123709085573265) (lf 3391797) (lf 87421577519247)) (node (lf 4094009381) (lf 105784551419033653416149022) (lf 3375461) (lf 4094009381))) (node (node (lf 44533509529617) (lf 68723570860085) (lf 1974385) (lf 98966515908636)) (node (lf 18143619768341) (lf 22012362760) (lf 3260675) (lf 16913031292)) (node (lf 53328528744465) (lf 2785300) (lf 3277117) (lf 53328528744465)) (node (lf 7449468967) (lf 193520556818512) (lf 3244399) (lf 7449468967))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 123710025212121) (lf 3408241)) (node (lf 97316511015053) (lf 11658617006051033448476) (lf 1657386792661942320) (lf 10469859356)) (node (lf 1261021641035644936) (lf 1695949) (lf 3416479) (lf 15772336214)) (node (lf 319523) (lf 1540278906820018198) (lf 3211591) (lf 319523))) (node (node (lf 11074183301) (lf 16174686381) (lf 1612349146651181094) (lf 3219847)) (node (lf 1220629) (lf 9298010295745849426076) (lf 2040039) (lf 138549069316126)) (node (lf 10404224882845128286226) (lf 15906611405) (lf 3424537) (lf 138553901154406)) (node (lf 843815) (lf 122060556427418) (lf 3375445) (lf 843815))) (node (node (lf 1677795333) (lf 103366442524820) (lf 8389533805) (lf 86871082516496)) (node (lf 99516339658901) (lf 1144019321196232862) (lf 8389615675) (lf 16912449571)) (node (lf 10478020867438799912972) (lf 7583965263) (lf 3506473) (lf 10478020867438799912972)) (node (lf 1532077) (lf 69825498701915) (lf 3244383) (lf 1532077))) (node (node (lf 112710479126669) (lf 4228358203) (lf 62129856897071) (lf 117657945423896)) (node (lf 5838659591) (lf 6912860231) (lf 1720444884832075870) (lf 15033172035)) (node (lf 999903581552459918) (lf 132506252353681) (lf 3359031) (lf 999903581552459918)) (node (lf 15906250925) (lf 140202833862871) (lf 3539301) (lf 15906250925)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 123709958095056) (lf 3539313)) (node (lf 936845489248256140) (lf 12685107357) (lf 1085498367919587504) (lf 138548935098396)) (node (lf 119309428007063) (lf 1695939) (lf 3514795) (lf 139652339056726)) (node (lf 1351717) (lf 123709622509721) (lf 3408201) (lf 1351717))) (node (node (lf 2617368583) (lf 434227) (lf 136905372803303) (lf 3441021)) (node (lf 29139004497941) (lf 69823216705567) (lf 1892567) (lf 548899)) (node (lf 102815008792731) (lf 5436465223) (lf 3277083) (lf 16644923512)) (node (lf 3288653861) (lf 139103322218701) (lf 3490133) (lf 3288653861))) (node (node (lf 1677860873) (lf 3422871575) (lf 68727060930605) (lf 117657408552976)) (node (lf 810733704834072708) (lf 104466222612656) (lf 208915598884972) (lf 13087703092)) (node (lf 990895282651873428) (lf 62128917192781) (lf 3260715) (lf 990895282651873428)) (node (lf 1925295) (lf 69825498701903) (lf 3375457) (lf 1925295))) (node (node (lf 9961593105863934074886) (lf 8254906427) (lf 69826438291503) (lf 15771828248)) (node (lf 87421443301511) (lf 56630687883271) (lf 14093884496544365527102) (lf 876611)) (node (lf 53328528793629) (lf 745555) (lf 3506487) (lf 53328528793629)) (node (lf 12684992653) (lf 122610245099679) (lf 3457383) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 3288702993) (lf 7315677221) (lf 3375481)) (node (lf 1543675923) (lf 12685058221) (lf 1007715) (lf 13087522846)) (node (lf 828746454143238280) (lf 1925339) (lf 3522833) (lf 131956428636256)) (node (lf 3557072901) (lf 123159866687640) (lf 3539273) (lf 3557072901))) (node (node (lf 10134560903) (lf 417811) (lf 1925227) (lf 3359103)) (node (lf 1946329093) (lf 11732696719070832476190) (lf 3080313) (lf 15033720928)) (node (lf 120407194820755) (lf 7449731143) (lf 3178785) (lf 17047576702)) (node (lf 162730942447652) (lf 1135030266232520908) (lf 3424599) (lf 162730942447652))) (node (node (lf 84122371432581) (lf 170427658059798) (lf 110016824881924623630434348) (lf 138548129792016)) (node (lf 17044108140551) (lf 12617973936) (lf 208915598770236) (lf 12080472116)) (node (lf 52228882915351) (lf 62128917192721) (lf 3211569) (lf 52228882915351)) (node (lf 3288703013) (lf 69825364418639) (lf 3490145) (lf 3288703013))) (node (node (lf 113811198828687) (lf 104466222637210) (lf 132507192058063) (lf 139648178307096)) (node (lf 118208171532423) (lf 22012362822) (lf 3195139) (lf 16643981379)) (node (lf 18143888220177) (lf 22817685524) (lf 3506491) (lf 18143888220177)) (node (lf 4228259887) (lf 9371950412022486253726) (lf 3195245) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 11879702673) (lf 23891640356) (lf 3473785)) (node (lf 10134659219) (lf 16980091053) (lf 811059) (lf 10604077086)) (node (lf 972878684850651272) (lf 7315496973) (lf 3293463) (lf 15435915366)) (node (lf 94569074278532) (lf 6376087635) (lf 3260747) (lf 94569074278532))) (node (node (lf 1122313) (lf 1387137825643986964) (lf 1007723) (lf 3506559)) (node (lf 86321931657363) (lf 17114325167) (lf 16712016057) (lf 1335403)) (node (lf 33537050976269) (lf 14027448463) (lf 3375401) (lf 138555109113976)) (node (lf 385069) (lf 1135028616763637916) (lf 3391835) (lf 385069))) (node (node (lf 24740957921293) (lf 16711622837) (lf 1135037413930401964) (lf 10200834072)) (node (lf 2080563219) (lf 811075) (lf 139104060407996) (lf 138550545711156)) (node (lf 122606218076303) (lf 132505178595473) (lf 3424565) (lf 122606218076303)) (node (lf 7315234853) (lf 105785658223678075989245982) (lf 3391845) (lf 7315234853))) (node (node (lf 82208726765350394861289480) (lf 68723570860061) (lf 62129856946257) (lf 13087506460)) (node (lf 18143619768329) (lf 647245) (lf 3293443) (lf 17047249022)) (node (lf 10625756950164884652056) (lf 1761367) (lf 3309885) (lf 10625756950164884652056)) (node (lf 7449600047) (lf 1585320401457250336) (lf 3285391) (lf 7449600047))))) (node (node (node (node (lf 1597573) (lf 12819226767) (lf 123710025212113) (lf 3441009)) (node (lf 114908697059469) (lf 11658900734477227884572) (lf 1657386792527724592) (lf 15771861020)) (node (lf 1261025489527685128) (lf 1679555) (lf 3449251) (lf 131955757547606)) (node (lf 417827) (lf 1540282755446259734) (lf 3227975) (lf 417827))) (node (node (lf 1105927) (lf 132503030833297) (lf 1612345298024710182) (lf 3375485)) (node (lf 1677893651) (lf 1564735) (lf 2040023) (lf 139648580960286)) (node (lf 10404368998033204142098) (lf 14832738445) (lf 3473689) (lf 139653412798566)) (node (lf 6912598055) (lf 139103322218715) (lf 3391829) (lf 6912598055))) (node (node (lf 1677795333) (lf 101167217803412) (lf 7584194637) (lf 10939924496)) (node (lf 99516071190661) (lf 12819341489) (lf 8523833435) (lf 16912769148)) (node (lf 121508719730843) (lf 62128917192783) (lf 3522857) (lf 121508719730843)) (node (lf 1925293) (lf 53332690034719) (lf 3293535) (lf 1925293))) (node (node (lf 112711552966797) (lf 4094124083) (lf 69826572574799) (lf 123155503644696)) (node (lf 84023517438318590189256710) (lf 6912925767) (lf 1720444884832075838) (lf 15033983072)) (node (lf 999903581552427150) (lf 1080987069898670284) (lf 3408183) (lf 999903581552427150)) (node (lf 12684992677) (lf 123710025162911) (lf 3359079) (lf 12684992677)))) (node (node (node (lf 1335443) (lf 1450033) (lf 123709958062288) (lf 3359091)) (node (lf 936845489248256136) (lf 16980091067) (lf 1085498367919390896) (lf 139648446742556)) (node (lf 119307280490633) (lf 1794255) (lf 3547567) (lf 126458870415456)) (node (lf 3557138469) (lf 136903762043033) (lf 3424585) (lf 3557138469))) (node (node (lf 2617434119) (lf 3959857203) (lf 16108036326) (lf 3473789)) (node (lf 1946361877) (lf 4228243487) (lf 2039929) (lf 1335363)) (node (lf 120407194837147) (lf 6376005711) (lf 3490077) (lf 16912449643)) (node (lf 2617548809) (lf 123709890863261) (lf 3539285) (lf 2617548809))) (node (node (lf 139273) (lf 4228177943) (lf 62129722466349) (lf 123154966773776)) (node (lf 1237015) (lf 12752224440) (lf 1711436586065690684) (lf 117659824472116)) (node (lf 990895282651824268) (lf 7584096337) (lf 3309867) (lf 990895282651824268)) (node (lf 1532067) (lf 69825498701855) (lf 3408225) (lf 1532067))) (node (node (lf 87420906365063) (lf 94905178124558541550665754) (lf 110620845065368920025317422) (lf 131951596797976)) (node (lf 118208171548823) (lf 98531217821735768159698950) (lf 140203706269886) (lf 1925187)) (node (lf 18144022437905) (lf 679955) (lf 3522871) (lf 18144022437905)) (node (lf 15906218125) (lf 140202699612319) (lf 3506535) (lf 15906218125)))) (node (node (node (lf 2483101701) (lf 7583703085) (lf 23891640418) (lf 3408249)) (node (lf 1812111379) (lf 12685058205) (lf 1007699) (lf 117658348077086)) (node (lf 972861642219094152) (lf 1053962173398220994) (lf 3178773) (lf 136354475212896)) (node (lf 434213) (lf 136354006220952) (lf 3162443) (lf 434213))) (node (node (lf 13355786375) (lf 1482805) (lf 893035) (lf 3383707)) (node (lf 3557007381) (lf 12819325087) (lf 3080313) (lf 15435874339)) (node (lf 981886983818403986) (lf 7449862223) (lf 3244321) (lf 136355548954736)) (node (lf 162730271342600) (lf 1008927827197264028) (lf 3473751) (lf 162730271342600))) (node (node (lf 79174032212100) (lf 170428463366166) (lf 139104396091597) (lf 139647641436176)) (node (lf 2080579607) (lf 1597507) (lf 16980476124) (lf 15772057652)) (node (lf 52228882882575) (lf 101553901350691461298487312) (lf 3326257) (lf 52228882882575)) (node (lf 4094042157) (lf 69825364418591) (lf 3514795) (lf 4094042157))) (node (node (lf 927837190414786694) (lf 1548349) (lf 140203773452463) (lf 86871887822876)) (node (lf 711652314142883974) (lf 22012280840) (lf 3227907) (lf 16644595832)) (node (lf 53328528777241) (lf 22817685524) (lf 3522875) (lf 53328528777241)) (node (lf 7449485359) (lf 1843297) (lf 3342701) (lf 7449485359)))) (node (node (node (lf 10000343173) (lf 16174686383) (lf 1892455) (lf 3506553)) (node (lf 10403094675) (lf 16980091037) (lf 679987) (lf 15771877406)) (node (lf 1269787) (lf 14832771277) (lf 3326231) (lf 15772467302)) (node (lf 1368103) (lf 12765696389844703002650) (lf 3293515) (lf 1368103))) (node (node (lf 1677795335) (lf 1387141674136010772) (lf 1941739) (lf 3539327)) (node (lf 99516071190675) (lf 17114325151) (lf 136904768684216) (lf 16107462768)) (node (lf 10477894764999764770828) (lf 16040714383) (lf 3408169) (lf 139654620758136)) (node (lf 483375) (lf 1135030266232406172) (lf 3440987) (lf 483375))) (node (node (lf 42333143965709) (lf 136901614280857) (lf 1957999) (lf 10939990040)) (node (lf 5838659603) (lf 1630403) (lf 2089087) (lf 139650057355316)) (node (lf 122608365592731) (lf 132506252353741) (lf 3473717) (lf 122608365592731)) (node (lf 7315365933) (lf 123710025195735) (lf 3424613) (lf 7315365933))) (node (node (lf 82209907356971112272592904) (lf 68723570810925) (lf 62129856716849) (lf 117658213859356)) (node (lf 18143619751945) (lf 745549) (lf 3318163) (lf 123159664394326)) (node (lf 10625756950164884652048) (lf 52232641372183) (lf 3277119) (lf 10625756950164884652048)) (node (lf 11879702695) (lf 193520556818464) (lf 3309935) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a23a1c2e70701 0x1d1e15987458982 0xdca3a4c36b0705 0x16ac3a5c4cd092e) (w 0x1784283850b0c5a 0x1d36222841d0bbe 0x1d3e15c82bd03a1 0x17723a8c49709d1)) (q (w 0x2cc11d47538c56 0x96c1224755845a 0x18dc2d84757852e 0x9523adc58b0eb3) (w 0x17b42b68427093a 0x16dc2dc850b0a1a 0x142e17381a5070e 0x14843aec6370ac9))) (q (q (w 0x8b408182530ebf 0xf3c3a347618166 0x1d9631586288ec7 0x68412847678b9e) (w 0x13e42a581c10562 0x1da3b4c00109ee 0x118427340778416 0x13a424c82528ed7)) (q (w 0x143431d856d0edb 0x1dbe2da85b90a0e 0x94a3b8c49f0705 0xdac1ba4773845a) (w 0x1dde31b86348eeb 0x134427487798c4e 0x1df626083d70ef7 0x1dfe07480ed0025)))) (q (q (q (w 0x7423c0c7650c09 0x108a3c1c2b70576 0x18dc30a47858826 0x16923c3c4b50c6a) (w 0x16623c4c5b10c6e 0xa6426d45998c4a 0x1e3631b85cc8f17 0x183c250478f8c6a)) (q (w 0x182c2db460f8a22 0x1d742ac47918bda 0x1e5624d841a8f27 0x173c3cbc62b0b4d) (w 0x1e363c685b08f33 0x16a23cdc5d70ba9 0x18dc31345a98c36 0x1e7e116823c8f3b))) (q (q (w 0x128c3d0c4a70e19 0x1e9631b86028f47 0x14ba27fc4ff0a39 0x143430f451d8a1a) (w 0x167a297c5d5096a 0x704181854f0b92 0x70428185508bab 0x156c31586168aa3)) (q (w 0x1e7c3d4c4b50f4f 0x1eb615f81668f57 0x136a3d7c49d0835 0x140c28f47b18546) (w 0x7860f081d08a3f 0x4a3d9c62b0ab5 0x137237bc6c30dee 0x15821d9c3b308ae))))) (q (q (q (q (w 0x8f43dac5ad0bae 0x16aa3dcc3770f6f 0xddc3ddc5e10c16 0x100a3dfc41b0f7b) (w 0x127c1bc47c18f32 0x1f063e0837a8f87 0x18623e2c5d70b59 0x1e5c30b47c78c36)) (q (w 0x1f2e1f383888f93 0x176c3e6c6370bcd 0x1f4626384e88f9f 0x18d22a7c54f0381) (w 0x1e9627386358f4a 0x12c23e9c3b10f61 0xfac3d647d58f92 0x1f5e062811c8f5b))) (q (q (w 0x1a5634886950025 0x1f6607780f101d6 0x1acc371877f0d2d 0xa7c16a477f8fb2) (w 0x1f7630d862c8fb7 0x8e23efc44509a9 0x18ac29f47e1845a 0x16642fc455b8ab6)) (q (w 0x16d22fcc46f0606 0x163a2dac63b0c36 0x1f8e2e8858f8c36 0x15a631d861b0ad1) (w 0x19023f2c4e904a2 0x184c27b4641809e 0x1fa6000854b0fcf 0x15023f5c2a103a1)))) (q (q (q (w 0xa4c3f545418c36 0x43f3859a8fd7 0x18a426847e78606 0x1d9c26847ed8a0a) (w 0x10623f7c4030ecf 0xf241c047f1892a 0x169c315858c8fe7 0x1fde11682508feb)) (q (w 0x13a23fcc1970835 0x140c28047fb8f1e 0x140e24d84168a03 0x14142d385dd06e6) (w 0x18f43cd83fa8bbb 0x16e23fec763079e 0x1ffe2b685b98bae 0x25e1ba80970249))) (q (q (w 0x1332400c1970e99 0x126c1bb48038982 0x201e05b8374900b 0x16c428885a506e5) (w 0xf3c15987e49013 0xd443e047e58982 0x202e0cb841c8f83 0xb42406c49f06e5)) (q (w 0xd3c201480f84ee 0x1d9e3b383fe9023 0x117424881e50915 0x1ffc12a448b8916) (w 0x164e2eb85928923 0x143c29445458a8a 0xb4c14d87828a53 0x2bc33d47ff85aa)))))) (q (q (q (q (q (w 0x16a62d4862c9027 0x16b4268849706e9 0x1584283850d0c5a 0x13dc00045078aba) (w 0x16b41bd44f789f2 0x8f427cc5610a1a 0x2cc286c22d032e 0x16b622284cc8abb)) (q (w 0x8f240ac1970479 0x4b40b148178f86 0x206e02581069033 0x151a40ec05105ed) (w 0x143c2b745478a1e 0x1e7e059879e8adf 0x702287c50f0ac5 0x2bc08445638fd2))) (q (q (w 0x207e3f184028fd3 0x702283c5070475 0x1274128454b8a96 0x208e2d483749043) (w 0x125c2664825899a 0x125420b482786ea 0x166e2cd83029053 0x1342415c28b03a1)) (q (w 0x169c3148373092e 0x182c30446298a0a 0x121c416c5d30c13 0x1d4c2c6482f8806) (w 0x20ce2c982f49063 0x91241ac7530a7d 0xacc3b041e783ce 0x182c2c8476181ae)))) (q (q (q (w 0x204e05988128b23 0x20de28285a706f5 0x148a41cc0d704ad 0x13c4000483b8f2e) (w 0xacc41c44f189e6 0x14142d3837489e7 0x20f614b868c8a0b 0x149c2a1c60b0a85)) (q (w 0x21062488384907f 0x210e1ba883b0205 0x1932422c3c107fd 0x36408348478096) (w 0x149630d85249093 0x6da425c22d04a9 0x159412a484d832e 0x18c04645118a22))) (q (q (w 0x213e31b853c80c7 0x38c35245658aca 0x214e13084be90a3 0x141e14080b70a0d) (w 0x96204fc09f02c1 0xf417c42598ade 0x1f9611687e490ab 0x294067803d0229)) (q (w 0xc0c2cc85c290af 0x20aa2e1c3dd0b33 0xe44429482b852a 0x21662a381b490a7) (w 0x120a42dc0510371 0x126c21147a58f4a 0x874415485d870a 0x1dd242fc2d3059e))))) (q (q (q (q (w 0x88c3a74861815e 0x1362431c2cf05aa 0x1184272486583ca 0x48409185d490cf) (w 0x48e31a84848243 0x177a31ac7f505f5 0x213c2d847f58fba 0xa64398882a8b63)) (q (w 0x21ae2d2837490d3 0x21b6146829b03a1 0x179a080c5290201 0x111421284cf0f3a) (w 0x208c268479d8826 0x7140ce82429047 0x21c631585e890df 0xbda439c18d0481))) (q (q (w 0x11b42ea48319062 0x126c213446d88d6 0x21de30d860690eb 0x175243cc5eb0906) (w 0x113415582b107a2 0x139c272832f0636 0x180c31d84850906 0x179c2f586370c36)) (q (w 0x118426081a50852 0x21e643c84248c07 0x1e7626084610f39 0x104c230844510f1) (w 0x474010824690f3 0xf5c3a3487b818e 0x21f610f82d28e8f 0x21fe1bc85a909a5)))) (q (q (q (w 0x10622efc61b0bbd 0x114c0c984d30fea 0x220e3dd84169103 0xb3c16a82250f05) (w 0x17b630585ec910b 0x103a2d3c8710b4d 0xf9c207487186b2 0x22260d28426910f)) (q (w 0x103a440c2831101 0x1042445c35907c6 0xea4205488d875e 0x179e42785e6911f) (w 0x1d12427c445099d 0xf5c3524891854e 0x1782449c70b0e82 0x7c08c45e18c16))) (q (q (w 0x10b425f48958236 0x1e0c0ff82d2912f 0x1e0a0ffc2951056 0x226616782d50446) (w 0x1e0c10e80710419 0x226414a882b03fe 0x8363ee861883ff 0x13043eec4b109a2)) (q (w 0xe1c3ac86149137 0x109a44ec2e70962 0x4b413a489f85c2 0x16d62da874884eb) (w 0x902450c7870e89 0x532451c01f0042 0x1f241ba48a5825a 0x8040f047c98962))))))) (q (q (q (q (q (q (w 0xf5c2da874683c3 0x2941ba474781c6 0x13343c08486914f 0xdcc2d484cc9153) (w 0x1dd43c487489157 0x22b61a982fa8f13 0x1df2190c3210821 0x1404000477d8566)) (q (w 0x51402e81208a03 0x123a02ec16b0282 0x50610f82d30412 0xbea454c4c11151) (w 0xa9c16748af809e 0x20241c148b184ee 0x104c21248b386d6 0x22de1b587c8916b))) (q (q (w 0x18620f3c1e7048d 0x9dc439461990ee 0xb9c209842690e7 0x22e622184d890ef) (w 0x22ee32a82190e71 0x17aa45ec78305a5 0xa3c0e845eb8c36 0x72c152461b853a)) (q (w 0x89416a42a58386 0xa6412248bf852a 0x8c0f4819c9183 0x1de19f80769187) (w 0x11e2461c18b1185 0xb7c17944798882 0x116e21f845a85e7 0x67222ec43f08b9)))) (q (q (q (w 0x62c0f0419d8316 0x1d5e062875683c3 0xbba22ac43708a9 0x10e423842ef85b2) (w 0x11be21c846e88e3 0x21923ebc25b0fad 0x73c43742a18542 0x11b621c846c839f)) (q (w 0x23b4c1830ed1 0x13d400044fd89fa 0x627d800089eb 0x70200dc5090035) (w 0x15340e044fb8a92 0x14262b8826e8383 0x9ba2a4c57304dd 0x15dc137454d8aea))) (q (q (w 0x15c62cb830284df 0xc0a2b9c59d0605 0x168418145758b3e 0x15de2de839e8607) (w 0xe7a2cbc5c1073d 0x1844250439f8b7e 0x14ce31b85328943 0x1522284c6370a11)) (q (w 0x18ac2bb45498c56 0x128631584a08aef 0x165a00dc60b0035 0x160c29845978bae) (w 0x14562c185148a63 0x13ea137c58304dd 0x188c2b844fb8c46 0x160e31285f48ae3))))) (q (q (q (q (w 0x161a27ac62509e9 0x17f400045878c26 0x7062fe81c08003 0x144a2b9c5fd0ae5) (w 0x172429c45138b92 0x16762e485c68a73 0x15d227ec5c909f9 0x160429d45758b92)) (q (w 0x155e2c085568a77 0x4a186c30d0025 0xb5c00945818de2 0xb7e16f801285af) (w 0x4a183c3070025 0x1bec00943138626 0x168637e80128b3f 0x4a2dec6f30025))) (q (q (w 0x1bac00945bf8dc6 0x171e33180128b83 0x4a2e4c6e70025 0x192c00945d78d9a) (w 0x4e33e80128beb 0xc5a008c011062d 0x3418b4007800e 0xc5e35e8580801b)) (q (w 0x167a16bc6af05ad 0x1b242d045818d8e 0x168635f85bc8b3f 0x17022dec6b30b7d) (w 0x197c2e345bf8d72 0x171e35a85c88b83 0x17d22e4c6ab0bad 0x19e400945d78c8e)))) (q (q (q (w 0x65c3d782388027 0x8c411785628beb 0x79c010819c8463 0x1d4c2fa45fd848e) (w 0x4437b45f58f66 0x182e3968007001a 0x8ea308c56f04a5 0x184e11684b30f4e)) (q (w 0x188e36c84610da5 0x121a312c76f0e91 0x18ae1a984b10c32 0x22a31bc2bd05a5) (w 0x90a045c201040e 0x73e0e78025804a 0xb3c150820103a2 0x53a323c8c105aa))) (q (q (w 0x1254266464b9186 0x198e3a987650832 0x19f61b7836d0fcd 0xbea366c0af06f5) (w 0x1b9e02886e3869e 0x1bae084883b06f5 0x106a378c81f05f5 0x29424d8241031a)) (q (w 0x116a379c37b06e6 0x1d4c37941eb83d6 0xfc33e46f38f2e 0x90c19281ea8df7) (w 0x191a0f5c4d909b6 0x73c12246478532 0x88c10e81d0839f 0x1dbe06984f68dfb)))))) (q (q (q (q (q (w 0x104c23081a50849 0x6d40c9854e8f4f 0x1ebe158824f0556 0xc0a3d9c3c50fa1) (w 0xc0a3e8c347069a 0x100424383cd088e 0x13f43d787b30fa2 0x11401f80d30a02)) (q (w 0x9223d7c1090206 0x29407f81bb031a 0x6e41278104903f 0x21be27183fa90cb) (w 0x139204cc099024d 0x11fc3e888c5898e 0x111c24048c787f2 0xf341e284e30aea))) (q (q (w 0x15442a788c707f6 0x6b420d48c78556 0x231c1298257093a 0x6b610b821301f6) (w 0x231e08281b104ad 0x11fc3e883c51189 0x139c2648550918b 0x11fe3d9847f0fa2)) (q (w 0xffa45ac1a51169 0x9d437e48c9878e 0x93c0dc48cb85a2 0x35c3b648cd820e) (w 0x8cc2b148cf8566 0x234e45c848091a3 0x235624284e30801 0xd1c1a6867d06e9)))) (q (q (q (w 0x235c437848491af 0x207c4328045007e 0x25c2cb481f8f2e 0x14b43e8836d098e) (w 0x235a04bc1c10aa2 0x21be022803f01fe 0x235e21b84390905 0x23660c281830369)) (q (w 0x158a46dc2db06e5 0x64c0cc81a3014e 0x23760dd81b910ca 0x30409580f30145) (w 0xf14263859691bf 0x13dc295859b024a 0x2c4053803f0cfa 0xac43d788dd015e))) (q (q (w 0x1ddc29482ab0566 0x18842a388d90c2a 0x23541a6834711ae 0x187c3cd861d0c12) (w 0x151c29488cc824b 0x233605783748f5f 0x23562ec860d11a9 0xd3c46a80510f5d)) (q (w 0xdd402286fa8f5f 0x165a37dc0af0212 0x23743e8826b04da 0x68c0d0867d0a02) (w 0x21940dc80b1014e 0xfe41a3834d10de 0x165e07d825284d7 0x1d4424c886586ea))))) (q (q (q (q (w 0x92246ac3f909d2 0x111c3f348dd814a 0x41406988e18332 0x6e40c681a311ba) (w 0x94a471c8d90376 0x3f407f87c38f86 0x121c242846711c6 0x236c3d988d711aa)) (q (w 0x151c3cb87770c12 0x185430e856f0a52 0x238e25c86210c2e 0x49c472c36d06e9) (w 0x14b414484c904de 0x13f4000857d0a9e 0x237408280d3049a 0x64c0cc81a30342))) (q (q (w 0x8dc0dd81b9031a 0x14a40b881770996 0x34c23388e084df 0x4143d98487090a) (w 0x16ac46e87770c12 0x9bc0c681a30b4a 0x14a402881bb0372 0x238637a872b0d82)) (q (w 0x1402473c67d06e5 0x41c05880a701b2 0x29c08148e98212 0xfc28048eb81a6) (w 0x23ac47488ed808a 0x23ae3e8840291d3 0x235c46d88ef91d2 0x1e6c30488d90f66)))) (q (q (q (w 0x14a42a387970eee 0x185c30a861f0c3a 0xffa478c4b90c42 0x1e3e1e287b30f1e) (w 0x121422384670605 0x1f442e98609090e 0x94a479c8e911de 0x1544280823301a6)) (q (w 0x6640c981a30342 0x94a47ac1bb0372 0x23d247bc0d3046a 0x150c476c8f711da) (w 0x14943ae85d111d6 0x1e3c47985210a4e 0x11a40c980968a4b 0x13a427581bb0992))) (q (q (w 0x5c40bb83f910de 0x1e3e2a1861c812f 0x1b0446c88eb8972 0x235c30c84b891e7) (w 0x49c2a446198e56 0xc0424f84970512 0xddc2be854f0a5a 0x237427e800108e2)) (q (w 0x6640d281a30342 0x8dc0dd81b9031a 0x180447b87970996 0x207c092412791da) (w 0x18842a385290c2e 0x1874304861f0f36 0xa2647188f0824b 0x185c3cb88db0249)))))))) (q (q (q (q (q (q (q (w 0xf141ff41258972 0x23cc09282888603 0x232c32b41258c32 0x1b2439a868f0d4e) (w 0x9ac45c84868513 0x12ac144454991b6 0x1f4437d83ff078e 0xa264748347069a)) (q (w 0xd1e16e88b9082d 0x152420183550511 0x1e6c2a38529054e 0x63446e837a8513) (w 0x23921a6c86f0376 0x49c19b83dd01fe 0x23b422483fb0b96 0x5c41a68487090a))) (q (q (w 0x1d4c1a3879702ee 0x49e1b6837281ff 0x3fc20188e90fa2 0x18842a385290ade) (w 0x182430f879b0f2e 0x185c3a983470c3a 0x34408140ff8972 0xa2407f40d1814e)) (q (w 0x182430f87970c42 0x185c3a983470c3a 0x211427742898972 0x14a407f82a704d6) (w 0x1e6c3cb86210a8e 0x185c3a983470c3e 0x110c241845f090e 0x12e430e860909b2)))) (q (q (q (w 0x186409282890e1a 0x14413740ff91e6 0x1bd439586c10a8e 0x23542b28096824b) (w 0x9ae2568722812f 0x1834469826f88c2 0x235404b856c8513 0x1b04092863f0512)) (q (w 0x232c15386f50e56 0x5dc34581710d46 0x1b0c396817b0ca6 0x23b43d987d0812f) (w 0x15bc2a3877711c2 0xa9c04b85af0b4a 0x1a2c35186531196 0x1b0c0bb817102f6))) (q (q (w 0x1bd4396872b0d82 0x25c29287af012f 0x25e37a872b0d82 0x5c416882bf0d45) (w 0x1e5c3ae87c2824b 0x35c08185230a42 0xd1e255873e8513 0x25e07f8709012e)) (q (w 0x3fe1f883ed0c15 0x94204bc299012d 0x6b41bd434d8932 0x1d4c310856f035b) (w 0x182430f879b0eee 0x185c3cb88db0c3a 0x6da1e3c4b90c2a 0x61c0c1825501fa))))) (q (q (q (q (w 0x3f62a3856f030a 0xf1e25c8621078e 0x10e424083f909c9 0xbea1eec437087a) (w 0xf741e343ed80a2 0x18543bb861d0c12 0x68c46843c78972 0x231c12b82530162)) (q (w 0x342cf43dd91ee 0xdea1f8c735000e 0xa9c168452581f6 0x83c29283dd0a93) (w 0x14a42b782170426 0x3f430b879711b6 0xb422b6c4b90c42 0x1ccc34e860d857e))) (q (q (w 0x5c410783c70ada 0x13a21e3c299012e 0x2c400d42ad855a 0x41a00dc199008a) (w 0x100a2b6c03f01aa 0x186625c861f0f36 0x204231fc43b082d 0xf1c25c861f0f36)) (q (w 0x1a7606c876e878f 0x231423f82ab0aa1 0x1dbe06b825288ff 0x181c0d681250e7d) (w 0x1e5c3a987770ba6 0x162c2c8858f0ade 0xd3c1f685950b1a 0x1bd439586c1041e)))) (q (q (q (w 0x1e9c13541258532 0xc0447785210f9a 0x6b637a872b0d82 0x1ddc2c7847f07d9) (w 0x84c0d685cd0ba2 0x1bd439586c1042e 0xf1c3848347024a 0x13044274097812e)) (q (w 0x6b62bc8284824b 0x9a613483c789f6 0x13da23fc4450cc5 0x152c0d180b1014e) (w 0x125c262825506ea 0x9941e346078932 0xf1e1ee860709a2 0x12e430f85930dcd))) (q (q (w 0xad40e0857e87bb 0x10f413442b584ca 0x1332134c4d5099a 0x1314268457f887a) (w 0x163c373427d84fa 0x8dc0bb82690c5a 0x85c10984450d82 0x131604b83dd0e7a)) (q (w 0x11fc13481b30fd1 0x17642e785290eca 0x1b0411b84c51022 0x25c1ee873d088a) (w 0xd1a23fc2170426 0xd1e22284cd0982 0x18bc304834f090d 0x1cf43848445068e)))))) (q (q (q (q (q (w 0x3cc07a86f6868f 0x25c1ee8346898b 0x7dc273409788fe 0x125c432434783ea) (w 0x1e5c310856f0932 0x116426c43dd8c2e 0x35606a87e688ff 0x12e430f859307d9)) (q (w 0x11542c185548c0f 0x15560ec831b0436 0x7d40f9852504ad 0x1e5c310856f0aaa) (w 0x185c30385dd0c2e 0x11522aac17b0972 0xc6c2c1c5710be6 0x236c093843703b2))) (q (q (w 0x177420183ff065e 0x185c3cb80970aaa 0x155625c861f0f36 0xd1a2c1c4370b05) (w 0xd360fa81f3069a 0x17ce10d84fb0aa5 0x11522d1c5710b45 0x1274213445583b2)) (q (w 0x35606a85c28c5f 0x114410d85570605 0x13341a381d7086e 0x130444d83c5079a) (w 0x7d40f982568dcf 0x76429283c703e7 0x7d413443c791b6 0x135426681d707ba)))) (q (q (q (w 0xf1a134c6170eca 0x8dc07e8269086e 0x1e5c31085290ade 0x5dc25c86170eca) (w 0x17cc13384a081fb 0xb6c35686ed05ba 0x226c373834703ae 0x6da134c7650982)) (q (w 0x7d412843c78332 0x149621b857e87bb 0x60c0db804b04d1 0x236c18188e9030a) (w 0x1e5c31085470a52 0xcbc29286150eee 0xf1430f879b0806 0x1d9426084cd08a2))) (q (q (w 0x6da134c4b90c2e 0x9a22bfc1850306 0x75c26a4269812e 0x49c2e146ad88a6) (w 0x100c19787650a4a 0x1e5c46d861f0f36 0x17722e1c4b90c2e 0x185c2e186e788a2)) (q (w 0xa1431445c38972 0x154c2bc821b037e 0x1bec2e188c90ae2 0x1ab429286210a52) (w 0x1e6c201832f0eca 0x1b9c3cb88db0c3e 0x15fa0dfc4b90c2e 0x151c0df855380a2))))) (q (q (q (q (w 0x3520dfc4b90c42 0x15fc00d80a7024e 0x12c03c8109020e 0x187446d86e7037e) (w 0x1e5c31085470a52 0xcbc30b87650a4a 0x12e430f879b0806 0x25c11b80fd04d2)) (q (w 0x3f41ff401b8aaa 0x187c3cd85550036 0xc4213401b8972 0x114058810880f3) (w 0x3f62f0861c81ab 0x1e20dfc2991079 0x14a43104079805e 0x149625b810704d3))) (q (q (w 0x9222aac413082d 0x10e427245718532 0x9a425c457f887a 0x11ce23984ee8b87) (w 0x133a356c05105f1 0x133a376c45303ae 0x14408446fb9052 0x1bb63f886ec8f5f)) (q (w 0x21223d9c4590339 0x26c1ba47d1807e 0x66402281ba8137 0xa6436388688fd3) (w 0x204647581ba8fe3 0x17722b8c64b0ae1 0xcc3f3464b8636 0xdb41b7864b0686)))) (q (q (q (w 0x6e41b983ed05ee 0x187c2a387970b26 0x1f9e02886210c2e 0x1f9a40fc3cd09d1) (w 0x1e5c2ee88db086e 0x60c0cc84b70c2e 0x6e00d80511022 0x139a31fc4370c7d)) (q (w 0xc6c3a547e78992 0x20a6300846e8e97 0x44003800d0b79 0x1f8c17d483d8e0a) (w 0x3240a444018802 0x152c1e384f68fc7 0x14437843c7849e 0x179e2f381b8908b))) (q (q (w 0x6c39f84ab0e11 0x149c2c882fa9093 0x7640ea86ec90cb 0x21a63b287530ddb) (w 0x21a43bb834d0435 0x16542c6858b0ade 0x1d740f9821a869b 0x41c291852110d2)) (q (w 0x106c41a81b68b2b 0xbbc434c413034a 0x36427b819905ee 0x155c1a6859501a6) (w 0xd242cd83030b0e 0xd36028884506a2 0x114c15582b10aa1 0x1d742a184cd11da))))))) (q (q (q (q (q (q (w 0x148c29085270eca 0xd2418188e90982 0xf341e2834d108a 0x25c37a872b0d82) (w 0xf1a1a6c8490036 0x34c22981fd0556 0x41c26684e50e8a 0x151c3b287770fa2)) (q (w 0x17642e785cd0a52 0x1b04260834d07fe 0x6c02886f50e56 0x11fc3c1434d9092) (w 0x194c11483c785a2 0xf3c351884506a2 0xa64424872d0d86 0x6c39b834d0e7a))) (q (q (w 0x1ddc2744595812e 0x21be0d281b6908b 0xff42e8858f07d9 0x144c2ff846e87fb) (w 0x68424c806d09da 0x13cc129802d034a 0x14cc3ae877702b2 0xacc06b81070a42)) (q (w 0xb41e386a2805b 0xd441a186530452 0x1cf414c859507fa 0x1b0c0288849069a) (w 0x25c00d87370e5a 0x95c27188b4805b 0x56611482d080db 0x35c083875f09e5)))) (q (q (q (w 0x13cc2b48762869b 0xe243e6889e878f 0x3241bd84c50b4a 0xe6414b8249014a) (w 0x21a40c6841307ee 0xff62568723034a 0x1bc0ae87e300b1 0x1941b1808d0122)) (q (w 0x3e402883fd01fe 0x1a8c3298229052e 0x5dc0b8817b0d16 0x6c3848737005a) (w 0xf3c3a0401b812e 0x110c2ee402d8d4a 0x7443f5847e80b3 0x34406a84f6812f))) (q (q (w 0x13043b340d18ada 0x5762b785f081ff 0x20d420d43fd84a2 0x1cd400883f08a27) (w 0x6942f3842687e3 0x20fc08345338826 0x824415456d8372 0x7fe44c81ff10be)) (q (w 0x826112821f03a1 0x90a200c3510801 0x161417745958316 0x1e6c18088ee8ba3) (w 0x133431986310a52 0x1bcc13b86288603 0x17fe22285dc8bcf 0x2214319c2290ca1))))) (q (q (q (q (w 0x6a3afc59505aa 0x342d04767894e 0x9123f1c7290022 0x13042724025804a) (w 0x884038808c8fd7 0xfdc07c83948443 0x6c12e84bf0ece 0x20d606b8696872b)) (q (w 0xd4441fc1ff0c99 0x1c341e386f10d2e 0x69435987050946 0x974216870100a2) (w 0x1a5c14b875e878f 0x5dc0b8817b0cfe 0x1bc41e383948de3 0xe5600d876704ba))) (q (q (w 0x136401287b30485 0xe543858299078f 0xe5600d825d0ece 0x5c40bd883f0d2d) (w 0x1b8435883008de3 0x1c1c26084450e06 0x1bc2180c767072a 0x1e8a378c6b30e0a)) (q (w 0x9743b386f10602 0x162417743018036 0x1c2c14c81ea8de3 0x1d9c12e83950602) (w 0x114420b401b8036 0xe563e283728603 0x1f1c25a45e38bc6 0x1d9e058837a8ebf)))) (q (q (q (w 0xffa3d9c4970fb9 0xc241dc452f8a5e 0x1e6c30f4309877e 0x23c00e80688773) (w 0x13043d2401d811a 0x79c3a743bf888a 0x33400480568f4b 0x20fe44a81190236)) (q (w 0x21fa424c63d09d5 0x1ef2434c4950936 0x21a42698417092e 0x34003805689a7) (w 0xe0a3dec36506be 0x18e23c6c3ff0f1a 0x3b408d47ed8fda 0xb94211486980a6))) (q (q (w 0x118427542e588c6 0x121441684028847 0x22fc3a782ce905b 0x2256071874890ff) (w 0x4720f5c3c703d5 0x6721e3c119006a 0x13a20f3c24703ce 0xee41fd489f8992)) (q (w 0x22e61e583b98962 0x212243ac8750e85 0x16e63a184610b72 0x160a3fdc7fb07fd) (w 0x1bf416a484983ba 0x231e3c88426918b 0x2172464c6fd0599 0xbe242ec7590f9a)))))) (q (q (q (q (q (w 0x104c20c48cb8b16 0x13043c384e691a3 0xe761ce83748f0f 0x234e0c2818704a1) (w 0x12c246ac0db0709 0x9cc0f048d781fa 0x236a470c2d5059e 0x238e25a86170f2e)) (q (w 0x102a472c75d0c29 0x1ed411d48e98722 0x23b605b87b5900e 0x23be277820b02cd) (w 0x38c1e5816d0f19 0x23c630a84b48f1b 0x12da471c8e30de9 0x3f420b48f38c2e))) (q (q (w 0xd9420640fd8966 0x1d603a816691eb 0x137247cc7d506e5 0xb6444448fb853e) (w 0x238412042dd85ba 0x1d61f480749113 0x16ea16ec7cd05b9 0x97401246118c22)) (q (w 0x23f61ad840e91c3 0xde42d7850f1029 0x23fe28785e486f3 0x240613083910231) (w 0x912481c25f0489 0xb742d2490584ba 0x207216ec8db0dd2 0x8b425046e98b26)))) (q (q (q (w 0xbdc3ad88d491b7 0x241e3cb83728eb7 0x12d216ec4a505b9 0x242624c825311ca) (w 0x137216ec2dd11c5 0x8b411d43218642 0x45c12d80cc91c7 0xacc450490b8236)) (q (w 0x3ac05f80a2921b 0x24461d68410921f 0x242489c29903d5 0x20ec082491580ca) (w 0x245e15182489077 0xbda3b8c77104a9 0x6be43b82e7035e 0x246615582b10ba9))) (q (q (w 0x140207ec44501f9 0x170248dc0ab0172 0x19b4003800d0022 0x27e04e809e923b) (w 0x74248fc273026d 0x1c3f1492184e2 0x8c411d47e38e52 0x82c19f84788463)) (q (w 0xcfe2e181028417 0x6240c282e7084d 0x154e475855288f3 0x6260c481830835) (w 0x185a134c2690211 0x96c32349238cc6 0x19720c0c6bb0302 0x1aee0c085538aa6))))) (q (q (q (q (w 0x129c35880db04a9 0x1440db853d0eba 0x19740c18187030a 0x60635d86c10302) (w 0x2364153820f05a5 0x6162b7854711a6 0x129435b84790be2 0x11e612e84a70d62)) (q (w 0x17c626083c909c9 0x12da358c5e711e5 0x248c25946b78c42 0x96c35846bb888a) (w 0x11e436081810d8a 0x60623c86c10aa6 0x22fc415874f10f9 0x83c46c447990fe))) (q (q (w 0xca40f7845a8aa7 0xca626e81ef829e 0x234c153855305a1 0x143c11c82770a8e) (w 0x1aa40c184b50c42 0x61c3ae86c10302 0x136a0c3c6c111e2 0xcec208445b8762)) (q (w 0x157c2f081888aa7 0x98432e81830f3e 0x17940c281810d52 0x1f6a0c0c1870312) (w 0xeb41904183841e 0x61e13b8238830b 0xeca0c4c365081d 0x9dc16a4321853e)))) (q (q (q (w 0x1976114860c8767 0x1ef2354c25d1181 0xf242dc46c186b2 0x1b160cb87aa8b73) (w 0xd241a1804311cd 0x60405c82f505ee 0x21f620987f88f7b 0x185a320c0510c81)) (q (w 0x1e42b1487f920e 0x8e40fa8265012a 0x1fdc12a81b5047a 0x8b42b785470a1e) (w 0x8e203cc181034a 0x143c03c81b503ae 0x1e60d2822d0a8e 0x2560cb84130a25))) (q (q (w 0x143c03c80150479 0x106a03cc2dd045a 0x6dc03cc0790bca 0x65c20981a5012a) (w 0x1e20ebc8b50872 0x6940db88b50872 0x111423740798826 0xac40ef85510c02)) (q (w 0x134417182e704ca 0x1d14272857f099a 0x1d643bb86310702 0xdac1b985a50f8a) (w 0x2d414245138302 0x18d41b945638172 0x22aa2f2c36b0aff 0x69412a48d38936))))))))) (q (q (q (q (q (q (q (q (w 0x169e2d3887691b3 0x17840d7c1af0835 0x16942d587cd0b22 0x239e209836b06e6) (w 0x23c63ae87590ee1 0x23ce11e88ff0835 0x208e24c849f1045 0x99e132826704a1)) (q (w 0x7dc0fa88210849 0x7de24d87c883eb 0xe123e4c8e504a5 0x111c20b438585ce) (w 0x8d412a48218936 0x145c05d48e581be 0x46205dc18109e2 0x185228bc0eb017e))) (q (q (w 0x23fe06d84b711e2 0x248e1e783cb0e19 0x248c34b83c90d4d 0x11de23b842a9247) (w 0x19da492c3d71219 0x190a322c64502f2 0x190e322816d02e6 0x3400380110bad)) (q (w 0x154c20545d78ca2 0xd7c1d7840c8aa7 0x19de0cb86ba8c8b 0x53410381ed1241) (w 0x52e0b181610296 0x94c128802f01cd 0xd401b8388805f 0xde09184ea806b)))) (q (q (q (w 0x187a091c90909cd 0x1a275c4b51066 0x185a35dc36106b6 0x60409048338bba) (w 0x1760c0805c8243 0x11b2301c1810c05 0x604278446d8302 0x60c0800089e3)) (q (w 0x19f227ac18109e9 0x604280467d8302 0x13de0c084f68a03 0x153a27ec18109f9) (w 0x6042a8454f8302 0x152e0c0854a8aa3 0x70227dc18109f5 0x6042ea41c18302))) (q (q (w 0x17ce0c085f28bab 0xad2068c18101a1 0x60434e42b58302 0x24660c089188d3b) (w 0x246a118c1810461 0x30c37b41818302 0x13dc2fd40bd817a 0xd4432a446f88de)) (q (w 0x246e1a784848bf7 0x248625184a50e4d 0x44003800d0b8d 0x140418149278e26) (w 0x24ae43682d49253 0x1092496c0a506f5 0x15bc3e68255093a 0x12dc0d286210c2a))))) (q (q (q (q (w 0x16ac2f0887c925f 0xe34208493186f6 0x20c641884169267 0x24d625682f30711) (w 0x18ea49bc36b06e5 0x69427381b50a82 0x1fe22a0c4c108c2 0x143c2f0823d093a)) (q (w 0x2dc1bd85af0b56 0x10fc26e83b10d0e 0x19dc39447f9832e 0x6ec02786510452) (w 0x1adc0cb820f0a8e 0x143c3cb88168d6f 0x175240bc6210c2e 0x11a444d83c504f6))) (q (q (w 0x10d619b86ef086a 0xfec21a84a90e69 0x1cc221ac44b089a 0x246c243843509b2) (w 0x187c30e879b0c12 0x83c394834f0972 0x129439682c7087e 0xbec2a281ba886b)) (q (w 0x175c1a8804f032e 0x249c10784350452 0x10d618a830b0622 0x151632882290e51) (w 0x10d616387f90869 0x1cc425286b70e59 0x29445b4435886a 0x12b412287050d6f)))) (q (q (q (w 0x129439682c70592 0x188221ac4350dae 0x1362377c4b710b2 0xf2428947f9887e) (w 0x90a45bc4c110b3 0x940e38939833a 0x6e2012c2c9058e 0x4723c7c4b70f1e)) (q (w 0x6e204ec11b013a 0xf40d287f70aca 0x1e4c11e493b841e 0x33c052819704a6) (w 0x8b449d811b023a 0x1b5c21a871f054e 0x1fda3c9c2c9004a 0x18842b7893b834a))) (q (q (w 0x24f638f82a7096e 0xdac2dc84a30e69 0xe441c789270e0a 0xa9c18a83110616) (w 0x23e61b588f88b73 0x1c1402783510bc9 0x1cb41c8838f124e 0x1ca411485d7127a)) (q (w 0x10d418a83110616 0x24fe3c980250dae 0x24fc2dc893d0e59 0x1c7c01286d70f26) (w 0x69441c4025886a 0x118402585448f27 0x1cd40d287870372 0x151c153820f057e)))))) (q (q (q (q (q (w 0x9448e84b70c42 0x1c7c1858311062a 0x1e4c34f4839886a 0x12dc310856f1072) (w 0xc54012891d054e 0x10d438f830b0622 0x1dae260876a8d3f 0x1fe241cc0b30d89)) (q (w 0x15bc3c9493d858e 0x1cc249fc4b70c42 0xefa34fc93d0d3e 0x128c39643bf88c2) (w 0x83c1df87350d3e 0x24f621a871f054e 0x24ec36b88e11271 0x6940dc853d0eba))) (q (q (w 0x175c02582a7038e 0x83c49e87290452 0xc54012891d0592 0x10d438f830b0622) (w 0x1a7c39687f90e62 0x14a40824025858e 0xb1e22685d4838f 0x1b5c12d86b7048d)) (q (w 0x83c377818d032e 0x1c140d288ff0cda 0x1cb427784ab0782 0x10d622080250946) (w 0x18ca34fc1a50371 0x1e9c34f8729009e 0x188430a85470f9a 0x10d439a820f0962)))) (q (q (q (w 0x65c04a81b48c67 0x1bbe36b86b7834a 0x20f2470c20f0d6d 0xc2c1888315094e) (w 0x144a47fc6330e5a 0x135c39885138982 0xc2c49383b70792 0x135e21f83150622)) (q (w 0xef439484890821 0x9dc3f882990f3a 0xc2c3ab84d7059e 0x69425f88ff062a) (w 0x10d439a81cd004a 0x1cc43f887f8804b 0x1442994489839a 0xc2c012891d05ce))) (q (q (w 0x83c47f83150622 0x1f3403688f0804b 0x12c0dc853d0eba 0x249a036c1a501b6) (w 0x1b4336839110b2 0x1ca411485d7004a 0x69424484c110f2 0xc54188830b041e)) (q (w 0x9647f84350e6a 0x1bbc01286330e59 0x21e42a24025841e 0x2474398806d034a) (w 0x238436b825b0ff2 0x1cd447f80250596 0xc44185820f086a 0x156c11c4025862a))))) (q (q (q (q (w 0x1b60cb822d0376 0x187a165c4a50e3d 0x6e221ac4b70dd2 0x12b441e44d78096) (w 0x1516256871e8a67 0x156e3b28797104d 0x1c7c25b84a50e59 0xc542994633804a)) (q (w 0x9438f830b0622 0xc2e0cb8238804b 0x185c3cb89370049 0x229c12240258c66) (w 0xc5641b86168623 0x10660ed81df0831 0x21d2299c0ef0229 0x18bc128463385ce))) (q (q (w 0x6ea317c56f0f9a 0x1f3431946e980a2 0x154430046338eb2 0x1bbe23285d48c03) (w 0x15643e687a70595 0x1a1c0568197047e 0x98414f86d70cda 0x9424687290912)) (q (w 0x1fe413b843f0882 0x8fe39884a30e6a 0x23440ebc7cf03ad 0x129438f8445032e) (w 0x133a165c25d0dae 0xb2c11f47cf8982 0x1104012848d0e52 0x16e4169423f887e)))) (q (q (q (w 0x123439484a50e3e 0x12fc21f8441004a 0x15643aa42cb847e 0xb9c23080db10ba) (w 0x128c25387350e0a 0x1b5c25282770e3e 0x1ca439884890ff2 0x10fc2208025091a)) (q (w 0x36c2da85f08b73 0x1cd438284610792 0x129438f84a3094e 0x1104012848d0e52) (w 0xb2c33685b9087e 0x21742ed84168b6b 0xb9c23084450826 0x1294251871f0e6a))) (q (q (w 0x1104012848d0e52 0x12fc1c58705087e 0xe2c38280db047e 0x19b42dc85b50e26) (w 0x8fe11f84bf0596 0x8ec2ac875d1275 0x9416982a7016e 0x9dc252871f0d0e)) (q (w 0xa6436b822d053e 0x86445442cb8ff2 0x1ddc44882d2891b 0xb9c1a086ad0b16) (w 0x10fc2208729091e 0x46a2dac3c9004a 0x18cc067858b10aa 0x16d40d2850b0cda))))))) (q (q (q (q (q (q (w 0x1ca424782e70682 0x1cc4012843f0882 0x1c7c11f84bb0596 0x129c38283c9094a) (w 0x22d225dc4a30e6a 0x1184433863b0bd6 0x129438f83c90976 0x1cd426084a70e0a)) (q (w 0x12ee16587310946 0x13c2f7859305f1 0xd940d28651084e 0x1ca424782e70682) (w 0x104c012843f0882 0x941d9879c85f3 0x12ec38982f9034a 0x129c39a871f0e0a))) (q (q (w 0xb2c39884a3094a 0xd3c1e483fa8597 0x112422385d485f3 0x162e3e687a68977) (w 0x180a2d4c5a906e5 0x12f416545b585ce 0x254426423f847e 0x181c3364095834a)) (q (w 0x123c1a0823f0e5a 0x9421f87290882 0x187c2c982fa8597 0x34c081443f896e) (w 0x16e613b889a897b 0x8e22f5c23f0e5a 0x168c1ab422f845e 0x168e053810486af)))) (q (q (q (w 0x40a2f7c1990835 0x2b447141038d3a 0x1fe413b829f0d0e 0x17c626584890dae) (w 0x16b2301c1a30a01 0x17c439884c10eca 0x12e4310850f0c2e 0x8fc396866d0596)) (q (w 0x17c623384848597 0x181e2a581a309ed 0x1dc40d284a90e3d 0x1c7a328c0db0eb2) (w 0x1c12343c257034a 0x18542b784ab0ca2 0x1cd433684b90c42 0x194611f872d0596))) (q (q (w 0x1cd422082a709dd 0x110632883c10596 0x1c1425480db0d0d 0xb2c39a84410956) (w 0x19b425c86210ade 0x152a165c23f0e5a 0x1a74129444188d2 0x19b61d888fa8ca3)) (q (w 0x12cc310850f0615 0x8fc3968687845a 0x23e439647138dae 0xd94247471f847e) (w 0x219c24a84248e53 0x94407473188c2 0x6943194771854e 0x1e7607284f68c67))))) (q (q (q (q (w 0x1e9e0fc81fd0849 0x1fc42f584ab0e69 0x1c1401281cd059a 0x96165825b0e3e) (w 0x1cb401286870dad 0x1512012c2a7047e 0x73638f8705034a 0x94424c84d10911)) (q (w 0x185c3b286210ade 0x1cb425c8025039a 0x1222012c713047e 0x8fc396825b0d62) (w 0x29440a42cb8596 0x12dc310850f045a 0x15161a783fa8913 0x1fda012c7710049))) (q (q (w 0x18842b78025039a 0x1b5c11f872d096e 0x2e427b40258596 0x8fe19a87ea839b) (w 0x412165c3d50702 0x98c16743d5807e 0x1a1e119854e8bd7 0x6ea36bc29905a9)) (q (w 0x183a382c0150032 0x152a389c43d0876 0x96c36b42118422 0xab626482ac8daf) (w 0x10742fa81df050d 0xaac44f42878ea6 0x8b40c787688beb 0x132413284e88e3f)))) (q (q (q (w 0x85c109854a8993 0x84610a82108e5b 0x183a10ac27b045d 0x1332117c25104da) (w 0x96c120426d8932 0x1cd601e81b88c1f 0x69449d84e30851 0x96c3d282ce89c7)) (q (w 0x943a74771804a 0x74601281d08e9f 0x1ffa3c1c0250f05 0x9441547a5804a) (w 0x1ffe012886c8ff3 0x2212245c0250915 0x940f0480f804a 0x2056012889883c3))) (q (q (w 0x186a413c0251179 0x9442f461b804a 0x1e01280069057 0x218a323c0250c8d) (w 0x9437e4837804a 0x36012800c8dfb 0x25a008c0250021 0x943604097804a)) (q (w 0x7fe01281fe8d83 0x11e2104c0250411 0x944644479804a 0x21560128888909b) (w 0x1aea42cc0251189 0x940a546bb804a 0x96012892a8297 0x8ba2f9c1d50be5)))))) (q (q (q (q (q (w 0x5e4201422f8466 0xb4c10287f890bb 0xb3a102c25b0ee2 0x1c2e4485f852e) (w 0x198c43984d490c7 0x21b627d81ac90cf 0x16fa439c0110b01 0x21d60038011001a)) (q (w 0x12c430b876510cd 0xcbc17a4867888a 0xa543a748798666 0x440068862910b) (w 0x1c006887290c7 0x199c05986d090e7 0x13bc10581669113 0x82e0e884a90582))) (q (q (w 0x1982161c2c311dd 0x22464098659016e 0x4a105c2c30415 0x4e0038011001a) (w 0x14022bbc4c30aed 0x139a44cc0a70162 0xfa4431489f88d2 0x29408a48bd87c2)) (q (w 0x232610482d0918b 0x1e461c2879110ed 0x21de34580af0ce1 0x234634780af0ce9) (w 0x238634080af0ccd 0x7f4477c1df10d9 0x169e2d3877491f7 0x1bda3c0c781109d)))) (q (q (q (w 0x182a427c0e901da 0x231c46a48ff8752 0x23561b28410918f 0x182a495c3e90c15) (w 0x16a426843ef87de 0x24de3cc83728b53 0xbe61b9879905f1 0x139a0e3c1c70b75)) (q (w 0x112c16347998932 0x3a607485c8858f 0x19ea225c88306e5 0x21940834883853e) (w 0x23fe1d788fe90cb 0x210a1f7c3f307dd 0xeb443143f382ea 0x117c2154843874e))) (q (q (w 0x24e609586f68857 0xad612a81f90569 0x1042160c2c11031 0xb84215493d86be) (w 0x10ae308874885c3 0x18461d383ad0c15 0xbb60d482ed1081 0xe124a0c391081d)) (q (w 0x1a3a1c2c36b1012 0x65438f4809816e 0x124624883828e3f 0xa9c0dc85651275) (w 0xbb607282ec9287 0xaac38f87bd0479 0x69449d88e505da 0x15bc28787970b22))))) (q (q (q (q (w 0x1fcc2dd85b30b6e 0x8f6173822d06d6 0x1d643e684e30701 0x60c0dc42ed8eba) (w 0x2314480803d0d02 0x116a0c1c0b7014a 0x222432c8381853e 0x16941ba80b70306)) (q (w 0x210406782ed0a7a 0xdac173823d034a 0x60e116823705ba 0x8b411ec36b06f1) (w 0x12941c0868288b7 0x94c42b81ba89c7 0xdcc2d7856f0a8e 0x1f6c167820f054e))) (q (q (w 0x138c3408197053e 0x138e05b822d06d6 0x138c29ec4a50cd1 0x8b41bc44e388b6) (w 0xdac1ca85608f7b 0x6ec483853e872b 0x8e413b82d5041e 0xdac08a803d072a)) (q (w 0x33c0cb80a5045a 0x1c7c0c343958a7a 0x68c2b7850f059e 0x124415382ab0b76) (w 0x2ac1ca842b0e92 0xdac27183c908b6 0x60e0c1822d05ba 0x60e0c182610a79)))) (q (q (q (w 0x61e0d182e91081 0x21f2011c0230291 0x60c17382ed0bb6 0x15e4143418386d6) (w 0x1d2427882ab0b66 0x8b41b581870856 0x65c05580b9016e 0xbb649b83fa850f)) (q (w 0x22b217cc36b05f1 0xd444574395809e 0x60c251867489c7 0x110c2f1880a8a7b) (w 0x1e0c07186a68a7f 0x13640f282cf1082 0xa7c3ed822d034a 0x2484364868f05ce))) (q (q (w 0x9841b580b70946 0x60e0c1853d08b6 0x191a0f2c75d045d 0x8be330825d0cbe) (w 0x6ba22dc6a90cc1 0x16dc3a985910bda 0x1b443f984130b66 0x24020d7c2e706d6)) (q (w 0x239c369453d819e 0x129413082450af3 0x6bc29e8790848b 0x1b7c36981a506d6) (w 0x116c25282450532 0x9840f58578835f 0x6942d341eb894a 0x12940f582990da6)))))))) (q (q (q (q (q (q (q (w 0x60c0d780a5045e 0x1edc40341838946 0x1bf416841af816e 0x8be12e891283d7) (w 0x8f611680b30479 0x1dd20e3c1c70e91 0x91606d80511076 0x1b4c0d280db0f21)) (q (w 0x14f611e818288b7 0x12941b5822f08b5 0xf5c159842a88b7 0x14f422d81828857) (w 0x109412784ec8307 0x16cc2f486390706 0xa6412e8310884b 0x10943cb88db0daa))) (q (q (w 0x10e421e836b0792 0x1c7425187330876 0x1c4c4354311894a 0x10961b5822d016e) (w 0x1a14212822f0da9 0x60c18887110702 0x6ec22a880a8307 0x16ac1a485470bc2)) (q (w 0x17dc1b985e50b5e 0x39408b8181007a 0xf241c98287019e 0x2940cb837d07ee) (w 0x10aa0c0c36b0f7a 0xbe40c0428781c6 0x12a439f82dd0996 0x19c412d86db0e46)))) (q (q (q (w 0x1a2a0c0c18311f2 0x1c5c3de80b70702 0x96c36d836b0302 0x6060c188f90ce2) (w 0x94a17cc6470db5 0xf406781bb0aca 0x47408c820f054e 0x1a2c14f87db059e)) (q (w 0x8b41bc81af014a 0xfdc1c988f906d6 0x19c417c819706fa 0x6040c188f90d86) (w 0x5341398208835f 0x1f6c1d882cf0652 0x29405b868b053e 0x1c5c32386db0f7a))) (q (q (w 0x23e4361836b035e 0xfea0c0c1810306 0x2dc49841af8b9e 0x1f343bb873084e7) (w 0xdac11687b485f3 0x172188c277016e 0x60202ec14500be 0x8dc131405f91ce)) (q (w 0xf042078716828b 0xfb43a4834107f2 0x148c2c685b3020e 0xdf41cb836b120e) (w 0x60c06d805101f2 0x182a02fc8f900be 0x5340a7812f00ce 0x6060cf82e080cf))))) (q (q (q (q (w 0x60e49d85690845 0x8e20cfc4630ddd 0x10c0dc4239831e 0x396072818685c3) (w 0x2ea0c3c2db0cf9 0x10dc16340bb85ba 0xca621b84ba858f 0x7d20cfc439033d)) (q (w 0x65c03c41a7834e 0x24aa03cc7cd0a86 0x18bc2d241f587c2 0x57421343798b5e) (w 0xe5e288852082bb 0x17521fcc60108e1 0x12744204423898e 0x19e2212c0db118e))) (q (q (w 0x73a213c65f015e 0x15408b42938526 0x10ae40486de822f 0x10ee36980b70d05) (w 0xa8e15183b10ae1 0x1044205835f03e9 0x115612d8912887b 0x1a0a22dc1f50819)) (q (w 0x1a52238c669015e 0x3b407444bb8022 0x14462e1810881d3 0x1cc0b3453d80a2) (w 0x754243456587d2 0x8040e8456983ba 0xe7e263839e8ae3 0xe0a26dc29f09b5)))) (q (q (q (w 0x113c22045a786e2 0x1cb41a58487090a 0x13c0dc44418b36 0x1544414444f8432) (w 0x16de116830a8b67 0x70e0e181c50589 0x210412a849b02b9 0x1096212849f02bb)) (q (w 0x10922e1c1751035 0x10960d282e701b6 0x59c0b280a1026d 0x4de10787348143) (w 0x17522edc21f0c35 0x7b400e45e383f6 0xa64441401d811a 0x1526107854883db))) (q (q (w 0x1aaa17cc1a505f1 0x118449745958b2a 0x17de02486e28bdb 0x1e72300c1990369) (w 0x211430a40df81be 0x10241d183b48c5f 0x2440a78149063e 0x23cc24f87be8cf3)) (q (w 0x834259467d832e 0x1c0088316841b 0x1a161d383ad001a 0x2252303c1a10c0d) (w 0xa2c10443d787ae 0x22fc40788270ddf 0x17c3a3873c8e27 0x6543dc471f8d46)))))) (q (q (q (q (q (w 0x1cc61d3840a8e5b 0x1b3a39ac1750a21 0x17c359479180be 0x1ed602f883c8f3b) (w 0x33606680570239 0x1ede36d89310e45 0x1edc3dcc315096d 0x1b623dec0a50f6f)) (q (w 0x10ac04a86db0bda 0x47401e87b70876 0x222c25684ab0f7a 0x3c407580cd000e) (w 0xe34253883f019e 0x3361d383b1075a 0x10ae19c800d05e5 0x69431082b304b1))) (q (q (w 0x21d425b822d0fb2 0x1844421800707e2 0x96606783a7075a 0x12dc39b844f0ca5) (w 0x15ac3ae85430c2a 0x10ee11681a504aa 0x1c9c25b82b30f91 0x8b421d87230d36)) (q (w 0x1b642f686d28877 0x222c21d86df0db6 0x3bc067826104b2 0xe9c207842b0712) (w 0x12ac215c38d075a 0x15c485443b819a 0x34008800704b2 0xe3421d83e307ca)))) (q (q (q (w 0x9841d383b1075a 0x16da21dc4ad019a 0x22bc2eb444f84ee 0x143c2c9844f030a) (w 0x154c25b86210c3e 0x864036444f8682 0xd7c02782770e6e 0x113c3058653030a)) (q (w 0xf7c2a98933094e 0x108a227c38d0816 0xab4274846703ba 0x1ddc31580370376) (w 0x18540f882190a8e 0x12dc30d86d90c42 0x6141af82b3009e 0x218c34986490632))) (q (q (w 0x113c36a86df0db6 0xf041ef83e507ce 0x24cc20585530682 0x129c1c682dd0876) (w 0x24cc355886306c2 0xe3420583df0aa6 0x60c2568874830b 0x441f886950566)) (q (w 0xd8435d87e3001a 0xf9c0c2844f11aa 0x154c1e083df07ca 0x60e1c689330816) (w 0x24d425584ad04b1 0xe341ad8407001a 0x1da20c2c3a7075a 0x238c0d180dd04f2))))) (q (q (q (q (w 0x6540c787f704a6 0x188440b856f0a1e 0x8b405b82b3096e 0x1c00983f10d2a) (w 0x1844342800d0022 0x103c44383e307ca 0xeb4253838d05ba 0x10aa0c7c3a70762)) (q (w 0x61406684ab095a 0x3360c184a7080e 0x103c0c783e31085 0x3361c68183019a) (w 0x3320c1c3e311f9 0xf7c39840cd88aa 0x63e14e8782830b 0x7160e281cb0455))) (q (q (w 0x1bea0e5c27f0471 0x8e63af862d11ae 0xb1a12cc391112d 0x9e613e84d10986) (w 0x1e72156c8050cf9 0x16641ed43f1894e 0x108e19985d4880f 0x10a20e6c0ab0399)) (q (w 0x21f20d4c1a905d6 0xce417941d783ae 0xbce47c86b285d7 0x1aac12d86b10d55) (w 0xdd2214c6c70cbe 0x75c214442b8f66 0x1aac14c85948853 0x129c47386b28877)))) (q (q (q (w 0x96c21d84290d86 0x10a60eb86ab0cbe 0x1b1c1a785ff035d 0x23e437b41af80be) (w 0x11561a783b8889f 0x16f422a84a70d85 0x2c002800f035e 0x115615587e6835f)) (q (w 0x120415582b10651 0x2cc156432989ce 0x119e25385bc855b 0x181424381b305f5) (w 0x17fc3a684450b1a 0xfc436344c3869e 0x5449444c38986 0xdcc1bd836f1042))) (q (q (w 0x49c3a986bd0d5e 0x6bc43c86170f2e 0x164c17d82f50056 0x130c37b84b90c3e) (w 0xd3c0058005001e 0x130e15882c6835f 0x13a6258858b0c29 0x2cc21389170d55)) (q (w 0x109e07c818b014a 0x162e355825b0875 0x111425a855b0c2d 0x1aac12e843a8ab7) (w 0x156403c855e8877 0x1acc173883080f3 0x10bc02884bf0716 0x12fe20f84290826))))))) (q (q (q (q (q (q (w 0x11ec25f84a50d71 0x1ad41f886c7088a 0x15742e043f1835e 0x97413085c9097f) (w 0x2c002800f07e2 0x13043c0848287e3 0x922241c44508c2 0x62c3f8858b0196)) (q (w 0x1426582370392 0x1f5421540cb801e 0x113a215c0af0393 0x2c007800507e2) (w 0x200c25586c8889f 0x1d9422785bd088a 0x32c36384b10c2e 0x3c00583f10dee))) (q (q (w 0x111411c40cb800a 0x3c00283f10dee 0x1114136458b8016 0xfc42ad86f68b2b) (w 0x2374005800f000a 0x156e2c582770316 0x1ad42ad87d30d8d 0x1b1a065c0cb035e)) (q (w 0x1ad432f80cd0cee 0x16f406585c9035e 0x141f886f7089e 0x17220d7c00b001e) (w 0x3c0058005055a 0x6bc25986170f2e 0x141f886f70196 0x1f2a065c00b001e)))) (q (q (q (w 0x1dfa0d7c38d01de 0x1852156c37d0566 0x1bdc2df84b905f2 0xfc61e084a7095a) (w 0x13841e283cd0651 0x1ddc3cd86090a8a 0x118430a861f0c3a 0x1bdc2df84b1069e)) (q (w 0xe341c784ad124e 0xb5c15683f10712 0xc1c189830d05be 0xd3c19442ad8196) (w 0x18543bb846105ae 0x16fc25c861d0c12 0x13841e683c50dee 0x101a16fc4a7095a))) (q (q (w 0xc5c1a58345024e 0x185c3cb837d05ae 0x2c427e43f18972 0xb941ed444f814e) (w 0x1674227839d03ee 0x120424281d90a9e 0x182416f81a907e2 0x185430e87970f9a)) (q (w 0xb5c18b84b90c2e 0x170415882ab06fa 0x118425386f7055a 0x6a615984ad0b7e) (w 0x6a425682f90b7d 0x129c37b84b30c2a 0x6c2ae85c88353 0x7de26085ac83b3))))) (q (q (q (q (w 0x16fa156c1e105a9 0x6a42738461095a 0xb960d285be85bf 0x12640d484ad04a2) (w 0xb7c25a86210ade 0x1bda0d4c4a70dee 0x18ec3e384a70962 0x12ac2cf41a98352)) (q (w 0xdac45541a98352 0x1ed42c082df888a 0xc1c18681a9107a 0x112a17cc0cb0626) (w 0x111417c83f1892a 0x1ed42c0883d06d6 0xc3418383130352 0x125c1f841a98196))) (q (q (w 0x31c2de42f9899a 0x14c2de43f1817e 0x1c0d4444b80aa 0xa0447644618fc6) (w 0x156e3ca837289c3 0x5722c5c7970ea6 0x21ba0aec1a505ce 0x364292459980a2)) (q (w 0x9ec303459d8082 0xa0c22684d48b6f 0xad615a82528507 0x144226ac74b0c31) (w 0x17b636d866102ee 0x218a07fc3c901fd 0xcee1d0833b063e 0xefe24188b1077d)))) (q (q (q (w 0xa9c26787790ed5 0x83c16a82d304ee 0xefe2608445077e 0xd0425385e50d9d) (w 0xf261b28649009e 0x1b3c13082590af1 0xf261c883c9110e 0x1304241c4451155)) (q (w 0x1b741b583c90db2 0xf2625386cf00be 0xf261e484a30dbd 0x133e1b0835b10c5) (w 0x1b742ffc4a70f21 0x18ae47386ce8c0b 0xb4c15282710589 0xa96454820f05aa))) (q (q (w 0x105a162c2b30d25 0x16b431685df11a6 0x17922d6c4450982 0x24f4431463b809e) (w 0x19f607188b28cef 0x1b3a2bcc42d0af1 0xfac1f286930cfa 0x1b6233ec3c10dbe)) (q (w 0x1b7426085790906 0x19f41be879106d6 0x129c367448390a6 0x23a4241c4830af3) (w 0x128c24686de8cfb 0x25041a084450c92 0xa92246c4830db2 0xd041e4844509be)))))) (q (q (q (q (q (w 0x1b7c24186dd1282 0x123426783a90946 0x1b7433e84831282 0xa962ff82610db2) (w 0x18aa1e4c0eb0b91 0xa9412c86d3094e 0x3c41e4425984c2 0xf260c9841a854b)) (q (w 0xbd4371804305dd 0x210c33b4483869e 0x1b32246c1851116 0x109433044cf8f2e) (w 0x1b4c25386cf04b2 0x18ae25186da8bff 0x181a33bc7ff05a1 0x18dc012467d8466))) (q (q (w 0x18de25386da804b 0x1f4406c81a3072d 0x86426b4397893e 0x1b7c45b860489af) (w 0x21b2342c6db0c56 0x15e234ac2ab0562 0x61a2bcc6db0d0a 0x87c3ff45ef8bde)) (q (w 0x121a342c7a5101e 0x144c3024487842e 0x1abe36d862b0dbe 0xb7a35dc47510c5) (w 0x181431b86cf0982 0x1b6c31586df0db2 0xea435d848a85bf 0xdfc08288910c8a)))) (q (q (q (w 0x1034294859105ee 0xdcc1a085af0b56 0x1441b583c10bca 0x96430284cb0cc2) (w 0x10b431b86cf0d5e 0x1b4436d85ff05be 0xdfe47c82df8af2 0x1b3c216c4ab0dbd)) (q (w 0x23e436745ff86fe 0xe2231bc38d0c57 0x1abe00484ad05d6 0x58409a812b0775) (w 0x15402985c901d2 0x22618f833b0112 0x28a074c5790da1 0x43c18483b50262))) (q (q (w 0x22e436782a50d5e 0x2242e4869301d2 0xcec1a0805500a6 0x2052044c6d1063e) (w 0x192434981ed04c6 0x19840bd817102ee 0xee2074c6d10d56 0x3343c8410f879e)) (q (w 0x4c625587908257 0x126436c86230651 0x1e0c12884d908b2 0x6941db8147054e) (w 0x3a4077816102ce 0xc7c1a086ab0d96 0xcf4195830f095e 0x12b4369833b07ee))))) (q (q (q (q (w 0xfec36f83c50f22 0x1ddc3cd86090262 0x185430f861d0ade 0xd0425886190c42) (w 0x33c0ba833e81d3 0x19ec44886490cc2 0xec41ad81af0712 0xcec07486d10812)) (q (w 0x1882074c7910672 0x12c40b5804d0202 0x22443248661019e 0xd6c09583890cf6) (w 0xce419d84090762 0xd0408741018f22 0x1e4421681010da2 0x40407486928203))) (q (q (w 0x186c23f836681d3 0x5840b180710f06 0x5e4349864901de 0xd04355861902da) (w 0x19ec1d187910676 0x1b4418f88630756 0x1862080c0e91086 0x19ec080866102ee)) (q (w 0x218c42183ab0da2 0x3a618f834101d2 0x952080c30f0769 0x43e24f836f0c0e) (w 0x4ae47c84ad0d9d 0xbac01d806f02c1 0x1a5405287c28077 0x18413b81df0292)))) (q (q (w 0x1b7c189889b1006 0x12ac06780f301ea 0xe8c1cc803b0712 0x1924349835d10c6) (w 0x5dc0bd81710cf6 0xcec35586d501f2 0x18842b784af063e 0x12c430b87650f2e)) (q (w 0x1b74095861907ee 0x19e2079c34101d2 0x81c04387ff125a 0xec0b081630712) (w 0xcec355869301de 0xfdc07480890256 0x1dc3a30cc2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,119860593524869),(6,119860593524871),(8,119860593524883),(9,981897982155915292),(13,99512312578073),(14,62871669742819887648219278),(17,6936718951975306297477),(18,1148519071861719197),(22,9372080983420290474079),(23,767606847874518218509843103762),(26,999917878961578119),(27,38387564232372776082063408),(29,254438394460153489901843044564676092001071815356301336),(44,3416301),(46,386578382675321619935310031556661039235089),(47,2072663),(49,7674638263315883761806),(51,5030582337589516297595148469174392),(54,32988905996296),(58,8301967182757513912470),(59,131401304367238),(60,20737482805),(69,860283745827127432),(74,6912647176),(75,9335137971073958920354),(76,10404368998033204142103),(77,186918520389651),(78,972878684850643080),(79,999886538451083406),(80,67103426624814251014062222),(93,15717068780756244143063044),(94,9150292209824074612856),(101,1335409),(102,139103322169497),(104,14647975838707079176217),(106,153933775577093),(111,1787976885251268612),(114,47834259144711),(116,9335047911725727686708),(121,4888607948964891064276381596024857),(126,68727597834338),(127,4686035998007800332320),(128,1135030266232430796),(129,119996218070688392208875524),(135,767554863953612343810568929284),(139,7969682573058819367045),(144,2150128559605231334346751075393563),(145,14093884495994609451030),(146,1711437685778686012),(147,2785371),(149,127005673594932),(155,162739600302118),(160,1085497266528518319),(162,136351858229301),(165,549711874340248885204465402004),(172,132503903371409),(174,56630687711254),(192,1044962114592628775),(193,1013428677844263057),(194,1139534415481471191),(195,3911083585281550499844),(196,1085491220154351761),(199,1139515721770090655),(206,11544076420),(207,279808000370424893023302664236),(211,1612459097813557295),(212,80273342496881),(214,14314948152665208881180),(223,103915996545052),(224,1806001728584532012),(225,139650795937950),(226,131953946140816),(227,3468379712770348843016),(228,68727597400084),(229,1387177408264028205),(230,1787965339506745350),(231,103366643876021),(232,102266259734690),(235,843829),(236,5387052824447534415897),(240,105015844151461),(242,1860040527677186086),(243,101167217672324),(245,855787295776981137),(246,139100904914972),(247,8855504629451168391316),(249,170427591024662),(250,9150598493085333971064),(251,208915733127281),(255,828761848111423633),(258,77077839399883288928788628),(260,132503634845858),(261,77077876437481676621471894),(262,3121273),(264,1783483730447704081),(266,1387177408666705956),(272,8892267488468435869836),(279,16980582581),(280,51177427936563469212387987540404125700),(284,68727597793340),(286,5838905369),(287,14093884498192559104071),(290,5838675988),(300,1121520014354227252),(307,170428396429350),(308,1697874653382606856),(309,136353871233126),(310,208915598770227),(311,9150553404306864611439),(313,6912647197),(314,855787295844065437),(316,7707625168553632251807081982967837),(318,208915598368797),(321,1711436585461194781),(323,69824827244575),(324,279240771163594772),(329,139100771778741),(336,139100369068205),(337,1139534412930850964),(342,860290895404531877),(346,767560909431238121950898536470),(352,9408839379524156366998),(353,1148539962515513494),(354,810734802868625460),(355,309519165997544756919495245870),(357,115465033918169381509677135),(363,80273342496835),(366,67),(367,12080578612),(368,162730942447623),(370,1035908187637710887),(374,53332622852176),(375,12027736550504854511622),(377,14362632313),(380,25502392428),(384,195721459155021),(385,15053020595190753755202),(387,923326993851793540),(388,138553499295900),(389,169328817643570),(390,932334193106534532),(392,103909687730205),(393,986377388634980484),(394,3088404),(395,80273342496875),(400,139104395829405),(415,544953148775776276),(419,1720444884831576111),(422,4685644149102332813320),(427,2271892347914856037619194541916176),(444,1535784102480298022),(447,12080308276),(448,16980385949),(450,6912925718),(458,22012633105),(459,45631880241159),(462,186923352809492),(463,15495837030751853494298),(473,12349472829),(479,828732158814068839),(483,972878684850651271),(484,23891558445),(490,1261021641035644935),(491,188025011888159),(494,1396143375564267558),(502,22012362777),(503,9408956492908697215096),(504,7896021699202881994838),(505,3025396646222932115473),(508,311994441502579288907440308268),(510,197366498344998),(512,436900843049066504),(515,2150173131189928875084353894891550),(524,195719646912557),(529,2150170653798176453410861072367660),(530,6912925721),(531,139099159863317),(532,10939588632),(533,563016477901561881),(538,8120746009),(541,139104932356148),(542,74962293160181413769896056),(543,8120827912),(544,8032745365302539742121615679832122),(549,7895895594564756512854),(551,1823994134646661126),(554,210015244632123),(557,74961702841846459052318840),(558,138554371571884),(560,8855419053362740609158),(563,1121476580557750358),(566,314470321470415540720478142508),(567,2271904729128194831414527776571396),(568,1035913686403563541),(569,1148550411634589886),(571,9408884439712303276198),(572,1148550408480137378),(577,99143944994498490449707086),(579,1657386792527724589),(580,10000212021),(581,9298244511517264969932),(582,76473450434697501148086324),(584,3468379744108309430294),(592,1878068121400131634),(605,65894058146376852752597022),(606,1261025489527668755),(607,684627416702812213),(609,2576175538829759688598220408610874),(610,9150553421901131186296),(612,1720444882952626235),(615,27984633881),(617,1711436585125773332),(618,114860497212376374477168672),(619,1333127614658977809),(621,16980344989),(624,562995036955230237),(625,22012502033),(628,69827109462119),(629,8120827974),(632,1751936540138848260),(633,1396185706023608345),(634,1769950938648330244),(635,1787965337157812228),(636,2531348),(637,1751958533056086060),(638,1823994134176776196),(639,3318039),(640,1842008532686258180),(641,23891640403),(642,27985068052),(643,68723033915421),(644,124826092160020613624643610),(645,56631157776406),(646,434196),(647,3547445),(648,544953148775759880),(649,69827377741911),(650,3547409),(651,7969961814929628668051),(654,3514653),(655,3350807),(658,544953148775776264),(660,3547417),(663,66526963810336),(664,3547421),(665,7932928701447986643080),(668,3318049),(669,3350817),(670,66522601168916),(671,15905472565),(672,38388006967746290587664420),(673,3481897),(674,193521630584926),(675,3547433),(676,12616982577),(677,1783483730447679532),(678,129359563983575473029791770),(679,1819512527466643500),(680,1842030525603495980),(681,123709823844559),(682,23891640423),(683,3350833),(685,23893540900),(686,434201),(689,11658617006050496389125),(690,8301967182756440096913),(692,1657386790648389669),(694,1771058585455820980232),(695,3547447),(696,860289795288826018),(697,14794766178158820032578),(698,14942340130748496445506),(699,15385147559110341443610),(703,5503582216),(704,1134987379439861884),(705,307042983687519092713074475052),(707,3252551),(709,3416100),(711,3449161),(712,3481929),(713,3514697),(714,208915598811187),(715,11437260576366824464405),(716,162734633418777),(717,14610298737421724516418),(718,66522601168903),(719,1143994578694602878),(720,1080944183911415920),(721,1261021641035636744),(723,1540282755714834454),(724,68727664689212),(726,8523849841),(728,2810153),(729,277332120402588641210264829996),(730,314474553079791145835634901040),(731,2535563663694314068745031096877060),(732,103912372674681),(734,963850593599782998),(735,1035908187637710950),(736,684627416702812184),(737,1261023840260243473),(739,1008886589873487968),(744,14462706768234515324934),(746,262470492037476332793191841836),(747,981897982155816976),(749,1139543209560907938),(750,3416172),(751,3449189),(752,3481957),(753,2251609936497372893390938084573223),(754,5839126536),(755,229260523905149),(757,1116997173810462872),(758,614072666755678350823634665480),(759,107598309096844021423767558),(760,13577375657530682368048),(761,33853833920188962826395664),(762,210015244501051),(763,180327491051525),(764,2271904730338006202848682145497134),(765,1134986279256858705),(766,101167217672329),(767,12080627764),(768,162730942447621),(769,1842008534095642628),(770,136901278269492),(771,32038969451238373051219972),(772,3481969),(773,1117012568181407864),(774,140200350449823),(775,846776246755074196),(776,9335169517714511872120),(777,66524480446484),(780,66526963695648),(785,8855473082259450224692),(786,572008835561537558),(788,27985420348),(789,117659824758836),(791,1697926886695092286),(793,227056064118871),(794,22884777992),(795,8302012213254752772148),(797,5839126545),(799,2916459),(800,10201726985),(801,711654512695975969),(802,1085491220154261661),(803,139100570427554),(805,27985059917),(808,119997324875349309134151684),(814,1148550408748392593),(817,229256563884068),(822,139104060448925),(827,855780697901908125),(830,32038969419713175659626500),(834,1085468676138983581),(835,1819512526996881452),(842,38387305766268417840873500),(846,1787965337627713540),(847,162734633517064),(852,139104932503700),(854,180325276237849),(856,101167217483897),(859,6912647216),(864,1085491219885858953),(866,8120606740),(870,22817251353),(875,139100369059993),(881,180327491051528),(883,27985420365),(884,162730942431257),(885,17593863929864),(886,1711563579859542061),(887,1085471426193268898),(888,15053002578593220976646),(889,229260792365237),(891,1116972980930379896),(894,102266460979345),(898,162730942308357),(905,1085468677414076575),(911,1116979577530286167),(916,8892402629996791070865),(918,369324309858123781),(922,4464242683972142899208),(929,1540287703718486098),(930,1720444885033271358),(931,69827377684511),(932,188022797295638),(933,1711554783766782029),(935,140200551743650),(936,1720444882952806462),(937,3416421),(938,169328817643545),(939,12147990681),(940,3383639),(941,391858252255797256),(942,3383607),(944,571986291881926681),(945,1720444885033295903),(946,3416445),(947,22817218565),(949,14093884498193834369086),(950,14094708658023879393302),(951,1396149972701011993),(952,9408686253838492180628),(953,170428463489046),(954,22817726484),(955,3383679),(957,4686036011752165457980),(958,572025877991751711),(961,105014904504479),(962,196819964190790),(963,572025880273862718),(964,51682885156884),(965,16980345013),(966,436896998113927197),(967,66523675017224),(968,139102583685172),(969,1396172513494687769),(971,3416405),(972,1720444884026376243),(973,3514721),(975,169328347742233),(976,139654687866966),(977,16711139414),(978,828759099332354205),(979,1612345298024652847),(980,2531449),(981,66524010545172),(982,1148541610709139598),(983,153933775577108),(984,139102986346653),(986,1139530566855147724),(988,991252),(989,2924885),(992,53328461594641),(994,3514709),(995,3449209),(998,3383655),(999,1711437685778645052),(1000,153933775577095),(1003,972877035851686024),(1005,139100570386589),(1006,68727665008700),(1007,208915598811196),(1008,169328817643556),(1010,4686035998005518450719),(1012,162730942341125),(1013,1720444885033402462),(1014,210564866326588),(1015,4612235510913610252320),(1018,3121509),(1019,170428463489062),(1020,103915996954786),(1021,4686022487209387999264),(1022,572025878663004191),(1023,103915527094429),(1024,8389533749),(1025,208915733127276),(1029,23891640373),(1030,2785331),(1031,1085470876638658719),(1032,66523675000840),(1033,98966515687445),(1034,846777895888347281),(1036,8191210155471250104470),(1038,22012280857),(1039,14093884496543492988990),(1041,68723503685652),(1042,563017030879035412),(1045,855785096418181265),(1046,4169459609949052469280),(1047,4169450602749797728288),(1049,3088492),(1050,963857187447447575),(1051,1148521271421845649),(1052,8120606745),(1054,981902380337037398),(1055,65288783471742805651669136),(1059,963849490866053129),(1060,307042983687519092713074475045),(1061,170427859386390),(1062,7010609527006506008721),(1063,9150301217023463555192),(1064,1134993975838171159),(1065,136904768757913),(1066,846777897163382932),(1068,846778996876394641),(1069,162730942447641),(1070,1585320400517308433),(1071,104465954152605),(1072,186922815430681),(1073,981897982156111924),(1074,360305564053585928),(1075,6789217052029919109233),(1076,7969822189595405721735),(1078,32038784983802034472189980),(1080,1085491220154351823),(1081,1135026966690889852),(1083,1116978479696379925),(1084,22012485711),(1085,972878686729740421),(1086,23891599413),(1087,3088466),(1088,563017030207643677),(1090,1148522921024987298),(1091,1013428677844271263),(1093,1085491219751690447),(1094,1013428677374484637),(1095,1013431976647655581),(1096,98966516727829),(1097,9372081014208897974367),(1100,1842008533156143110),(1101,69827377963068),(1102,544992186069606422),(1103,14093884496544566591535),(1104,572025880273731646),(1105,846777897163235461),(1106,8117414171977157157012),(1107,22818234450),(1111,22012362769),(1114,24025874535),(1115,69827377766487),(1117,1135039057157390385),(1118,8302039248048468779060),(1119,132503500660909),(1120,139100570427540),(1121,1351821),(1124,1085471976418918562),(1125,226504764604424),(1126,186922479886361),(1127,14094708658023879139353),(1128,1144000077460652053),(1132,170431214927894),(1135,968373436358566035),(1136,1008892088639291413),(1137,169328817643540),(1139,843863),(1141,2433145),(1143,32947139568993738032529436),(1144,1860038328989302806),(1146,1085491220154384529),(1147,170428463259667),(1148,991319),(1149,274855635860932423614562992156),(1151,9150598491985956544632),(1153,1121499673456222356),(1154,136901815607444),(1155,3416146),(1156,67628085788694),(1157,65287750332474188973015172),(1158,572025880273731615),(1159,968373436022988947),(1160,1139534415280079053),(1162,7674768869354344947848),(1164,314468809833471633322033012780),(1165,1657386792662081584),(1166,981897982155882520),(1167,981889732597473426),(1169,1144031963700273247),(1170,572025880273674271),(1176,6912647188),(1178,8191327264457878585478),(1180,74959267587872811111186552),(1181,170431215026229),(1183,544992183921664025),(1184,1121520017173250201),(1185,7047120136058947551240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c01d83cf0bfd 0xee114831f06ba 0xec1fb80e90611 0x1e6c1fd86170f2e) (w 0x3cc1a084b10c3e 0xec08083688077 0xee074831f07ee 0x187c2c98341115d)) (q (w 0xec36883650c92 0x22441bd403b8962 0x9dc2a48484810f 0x1b7c44d86230ed6) (w 0x18543bb83410956 0x1b64258861d0c12 0x1b7409586d30076 0xee16f862b01d2))) (q (q (w 0x35c25a89090c5d 0x1c400e40898566 0xf3c044401d843a 0x3a61e683fa8113) (w 0x3ce24f836f005d 0x203a07ac8910bd9 0xd0c1fd410184c6 0x1b2c2c1812b879a)) (q (w 0x2362098c4cb08f6 0x162428c82ef01ce 0xf3c015850109ea 0xfec17d82f50032) (w 0x192c24f836f06f6 0x77409882fd06e6 0xdf4365841b082e 0x1d4c310856f0f22)))) (q (q (q (w 0x49c30f879b0b26 0x1b6c25886170f2e 0xbd200cc4cb0c0a 0xf341a184e5066a) (w 0x6424d83728263 0x1b6c25886170f2e 0x1faa00cc4cb0c0a 0x1d943bb84cd11f6)) (q (w 0x226c30b861504ca 0x4d626084b11142 0xee207803b0815 0x51e058818706e5) (w 0x10720b8c2290e51 0x5dc09a417b83b6 0x8cc2f1413587fe 0x24643c3825304ae))) (q (q (w 0x4d20d7c135078a 0x4d6258861f0f36 0x7761ef83e310c5 0x1e5c222850306ed) (w 0x78c2b842a58ea6 0x2b433f41e384e2 0x170c32440ad8cca 0xbae0d485a084e3)) (q (w 0x1992065c0cb0d7d 0x2dc41142fd80be 0x141c33f43098a0e 0xdac27043298e16) (w 0xcf631b86da8677 0x12e21a1c62b0db5 0xdb42bb435d9066 0xda613288ee86cf))))) (q (q (q (q (w 0x71411582030141 0x10a425686b88143 0x12b449f86b88407 0xafc34882a70406) (w 0xdea101c74f05e6 0xc6c17a4147828e 0x164c30b87651006 0x1faa115c4b10c3e)) (q (w 0x592179c74503fa 0xec447a4165825a 0x96612c833c8733 0xda2184c2810611) (w 0x10e42d9433d886e 0x82e065820a86d3 0x1721d1c0b90e59 0xb6c087405d82d6))) (q (q (w 0xb6e18283bc821f 0x42408380d91131 0x140444c84bc8213 0x10608480470082) (w 0xda2023c3dd0369 0x11b40fe847d0662 0x42645087eb07f6 0x1f820fec0c70c1d)) (q (w 0x217a03cc19700f2 0x2c4082436984ba 0xccc11f4045808a 0xcc419787ea847f) (w 0xe3447c870a865f 0xcce1af842e8663 0x6943a185b10371 0xed625287248757)))) (q (q (q (w 0x102c02783c10756 0xd8418f88bb0caa 0x1c2c1b5839106be 0x18ec32a431f894e) (w 0xc7c439835b06c3 0xc7e1a084a70e16 0x1b721adc34106c1 0xd6c0ff88150622)) (q (w 0x129c38586c704c2 0xc7c1f0888f0d1a 0x33c41f43118722 0x1c2c36e80b70f12) (w 0xebc34683c1094e 0x25041f083e910e6 0xc7e1c883110822 0xf41d587131175))) (q (q (w 0x25041b583c10d8e 0x1c94253870b0622 0x16021adc31f094a 0xd6c04e811b01da) (w 0x2761c8831f10f6 0x16943ac87430769 0x1a341e080b70eea 0x129c385836b075e)) (q (w 0x25041f083e910e6 0x3b61c883110822 0x1b1c07681ff0c09 0xfd204ec261013a) (w 0x250420883a105b6 0xacc31240ed8722 0x1c2c44986a510a2 0x2742518741094e)))))) (q (q (q (q (q (w 0xb6e22f848a813b 0x19cc21284a70e15 0x90204ec3b5013a 0xda416a81cf03c2) (w 0x4bc1d483a483c3 0xc7e47c873c8623 0xd6e06380bf0b01 0xbb61b5834f05d9)) (q (w 0xc7a1b0c261101d 0x46218fc8e7076a 0xc9c04643318662 0x1540298580864f) (w 0x3c4075858086d3 0xda427186548743 0x164c1bd80a5022a 0x12c430b861f0f2e))) (q (q (w 0xc7c38580f10012 0x12dc05283148013 0x2438c838d0232 0x96c18f870b01e2) (w 0x47401083a08013 0x160208cc38d0662 0x3bc46f81150042 0x183c08c8719005a)) (q (w 0xc7c385868d037e 0x46612d800906b6 0x19542fd81790c31 0x96c363802d03fe) (w 0x2034129402d8232 0x3bc35282b30233 0xb438c8331019e 0x241ad831f0e16)))) (q (q (q (w 0x185c3cb86210ade 0xb612d87410966 0x3bc35282b30ed9 0x1d441b940ef819e) (w 0x185c3cb82b3037f 0xc5625986150eee 0x1ddc30b8797037d 0x6e20dfc4b30c2a)) (q (w 0x13dc0d181b703aa 0x88402d8143016a 0x14b40e9812903a2 0x4a62cd85730baa) (w 0x4a408f836d073d 0x4cc346884d04ee 0x1ce404980a311be 0x17ec1a7834906d2))) (q (q (w 0xac409583fb0682 0xc5435281bf054e 0xcc408a8719007a 0x96c01685f501de) (w 0x151c29887770f36 0x185430f87c70ade 0x1be439784b30c42 0x1d0418f870b0d8e)) (q (w 0x462004c00906b6 0x12ac004402d819e 0x1cf2004c31f0e16 0xc7c3858009094e) (w 0x24e159876e8013 0x28e14b825d03c1 0x7cc03d85950435 0x6e40db825503aa))))) (q (q (q (q (w 0x1a742ab80410346 0xcb42cd830309ee 0x164c09383ed103a 0x151c3cb87650dce) (w 0x185c30f856f0a52 0x28c38484b70c42 0x6c37f82a30e16 0x29402887030dc2)) (q (w 0x2cc36780a70162 0x1baa051c0af0cfe 0x1ee438440a780a2 0x28c2ae86cf045e) (w 0xc042f740ef8e16 0x97438941198936 0x12dc06b87090d2e 0x34c27a411f8d66))) (q (q (w 0x15540cc82ef0b0a 0x47c3838445083a 0xfb440e832d0062 0x16442f08617020a) (w 0x16bc2d587970a52 0x3bc02886e106f6 0x1bc2018c55d0d9e 0x28c01840ef9132)) (q (w 0x246428f802e8063 0x127c1b6836f0606 0x114c20c87ce805f 0xb7a051c7650ea6) (w 0xd7436d411f895e 0x19b404341298c0a 0x1e4406681290886 0x1b7425b86170f2e)))) (q (q (q (w 0x1b4a043c6050db6 0x120a094c1a5095a 0x61c2c381e5033e 0x105448d83350b36) (w 0x111c224858b0366 0x18541be86cb0daa 0x1e5c093861d0c12 0x13ac09480430bee)) (q (w 0x21c36886e3069e 0x12dc30b861f0b26 0x181436e86db0f22 0x1b6c25b86170bba) (w 0xf9c16240438c0a 0x11141ae40879142 0x342021c04305be 0x1fd42aa40d182de))) (q (q (w 0xcf4268412985f2 0xb1a099c4c11006 0x137c2ff414388d2 0x30e06181168333) (w 0x45e1fd831b0999 0x203c14f80f503d9 0x14404482630d26 0x66436f86ab01f2)) (q (w 0x1b7c00c811f0db6 0xbc1b940198332 0x12405d837a8113 0x8ac1b782fb0056) (w 0x1b2c04483730692 0x164c3cb86210ade 0x1a5440f87630c3e 0x134426681df0daa))))))) (q (q (q (q (q (q (w 0x1ddc26086170eca 0x47c36d84b50c2a 0x135409d837a8093 0x12404487650f2e) (w 0x15bc36586d50256 0x187c3cd87970c42 0x18543bb876306fa 0x130426884cd03be)) (q (w 0x1b7c25a86170eca 0x1b4408f86db0332 0x1a740d740498dba 0x4d41e286cb0b36) (w 0x1d9c08f86db0daa 0x1b6c36a8135079a 0x1a542cb4089823e 0x241c0bb849f06f6))) (q (q (w 0x47c36d86d509aa 0x2240ef87650f2e 0x1e6c3cb86210ade 0x134426681df0c3e) (w 0x12d430b87650982 0x1b74024811f0db6 0x1b440cc86df0032 0x121a00cc11f0686)) (q (w 0x10c36c4049889a 0x17e200cc0190087 0xe3401d4089847e 0x1b6c47c86cf07ca) (w 0x123205dc019023e 0x3d600c8791071a 0x62095c2590031 0x9c433d4135881a)))) (q (q (q (w 0x115c190845f02e2 0x228424c86dd09da 0x1a4c15980d70ede 0x4d41e083e703ba) (w 0x18542b785290eee 0x17fc00c84b70c42 0x22209ac11f0db6 0x2274179831906e2)) (q (w 0x22f41c183870fd6 0x1ddc349840d0782 0x1b7430a89250eb2 0x1b3c3c884b701b6) (w 0x11ec36586d5026a 0x47c36d85ff0032 0x1924026843e8113 0x64044834106ca))) (q (q (w 0x1b3a026c11f0db6 0x1dba043c37f010e 0x185c2b78797101a 0x17fc15984b50c42) (w 0xf52044c11f0db6 0x204c3dc413581b2 0x1b6c02680190762 0x9dc080404d823e)) (q (w 0x13436e84c10fba 0x3e435580890d26 0x13608f86db0bfe 0x4ac01d83c1010d) (w 0x47c36d80f50dba 0x198400c80bb0dbe 0x15f41424019809a 0x64021403b889e))))) (q (q (q (q (w 0x524096884c8033 0x23c19180688087 0xa540f182070116 0x6342a0404d8ff2) (w 0x129412187070e02 0x24386820f0452 0x13411784a305aa 0x31412d86b3054e)) (q (w 0x20ac05f844b018e 0xb3a026c25b0d66 0x1bbc16940698532 0x73c1044087859e) (w 0x96c14c86d70113 0xb5414c8088811f 0x1acc04740898532 0x15bc2a38046811f))) (q (q (w 0x96c23c40478342 0x3d605b88e28177 0x1a7a05dc0bb0031 0x4061078229108e) (w 0x6208fc7f90031 0x13dc220412b8532 0xa5411182d08277 0x6663d4875482ef)) (q (w 0x1bf4111878302c9 0x6be11a867c833f 0x1adc10783b300f1 0x6ce18f870a80f3) (w 0xcfa0dbc3e10621 0x8dc2f541bf82d2 0x77647c873683ab 0x78625a84cf0c2d)))) (q (q (q (w 0x200a0f1c32508b9 0x12c13441e5841a 0x19fc32684b5015e 0x7ce47c870c83db) (w 0xd9a103c8f90cfd 0xffc08b810902a2 0x13041e788a10992 0x187c3cd86150eee)) (q (w 0x185c3b2880303be 0x25c00c41098962 0x8243ff88a4812f 0x243394117843e) (w 0x66e0cd81fc82a3 0x1c62106c38b0309 0x17842ad409d813a 0x86e2b087c50abe))) (q (q (w 0x18e113807300c5 0x16bc0e580470a95 0x65c1b9821b042a 0x11e07281cd045a) (w 0x1bfa10ac3c30b4d 0x95a110c66510a6 0x6be16e8253035e 0x88e16e827f0b6d)) (q (w 0x8b416e80470a19 0x162c2c6404786d6 0x5b43fd422789c6 0x20aa115c3cf0566) (w 0x88a12cc837110a 0x62131c0ab0172 0x36c41a42699206 0x44006846084e3)))))) (q (q (q (q (q (w 0x133426184e6850b 0x130416e86310c7a 0x35444c81028533 0xa6206ac2dd0fa2) (w 0x16943bb87c508aa 0xa6614b80188207 0x62162c25d08f1 0x2bc1f9425d84ba)) (q (w 0xadc13a42df86d6 0x8a448a42b7852e 0xa5c0cc801885df 0x824306419984ee) (w 0x426084889a852f 0xbce16985db059d 0x62074c32f01d1 0x96c00c40c5818a))) (q (q (w 0x97e12f801884b7 0x6217cc7570031 0x91c00c42438486 0xa2e1458018848f) (w 0x6214ac2950031 0x90400c42498492 0x32606480188483 0x62060c0c10031)) (q (w 0x31c00c40bf817e 0xa461488018818f 0x62188c7d70031 0x22fc00c43158f62) (w 0xc6e45180188633 0x62150c2a10031 0x73c00c43239056 0xcc64608018839f)))) (q (q (q (w 0x6219ac6f30031 0x1e2c00c433d8bfa 0x6e00d8018867f 0x620ffc1ff0031) (w 0x241400c434388f2 0xd6e42a80188693 0x621b3c90f0031 0x145c00c43698d52)) (q (w 0xdfe358801886e3 0x621cfc7710031 0x81400c43a190ce 0x8de11b8890840b) (w 0x621d2c6470031 0xa8c00c422f845e 0xa4e14980188547 0x621d4c7130031))) (q (q (w 0x79c00c43ab8c1e 0x26004801883cf 0x620fec1fd0031 0x22400c415182a2) (w 0x21e04380188113 0x62047c08f0031 0x13400c43b387e2 0x5de0bb8018809b)) (q (w 0x62034c0690031 0x96400c419b8336 0xed62f3801884b3 0x62162c2c50031) (w 0x1c7c39f4019856e 0x65411142b78e12 0x1fdc47187ab01ba 0x96c19842238ee6))))) (q (q (q (q (w 0x19943dc80a5016e 0xede1d8820703c2 0x27e0b0809f123d 0x1e0c04681e90491) (w 0x2362b280730592 0x586326817503d9 0x12d430b87531015 0xedc26e8443067e)) (q (w 0xa7c07a820683d3 0xedc19f81e904ee 0x7a625a86210a1e 0x33c13883eb0415) (w 0x1d1419b840683db 0xdfa105c4c109ce 0x344332827184b6 0x14a437087030b36))) (q (q (w 0x5c432683370c42 0x1c1c26084e708be 0x185c3b288030886 0x7a40d9874507a6) (w 0x34625a86150eee 0x54c04081b100fd 0x127c129825102ae 0x3443a58907063a)) (q (w 0x1e5c31085150ade 0x117c0b8864d0e8a 0x130430a877709ce 0x1d9440184430e0e) (w 0x7a40d984b50c2e 0x1714058865080ff 0x241c1ed837b093e 0x82a040c79705fe)))) (q (q (q (w 0x199404080d1824e 0x1fc34b880f04b6 0x1b84359870307ee 0x9dc3cb86210ade) (w 0x1c1c30b876509a2 0x1ddc2738745066e 0x6cc26084b50c2a 0x98c362407f83d2)) (q (w 0x15bc381807f0fee 0x6cc26084d10c42 0x12d430b876503d2 0x52402d807c80ff) (w 0x58c035810b009e 0x193410782cf02ca 0xb44104812d0452 0x4440a6406b8d66))) (q (q (w 0x20f41af83af111a 0x5f403583e907c2 0x51419480f9025a 0x6cc1fb822d0612) (w 0xb441048697059e 0x584332406b8d66 0x1ac34a825b0272 0xb4427d82290a6a)) (q (w 0xacc15882ab059e 0x12bc383807f054e 0x9dc31085150e06 0x1304268880303be) (w 0x185c3b281e90366 0x7a40d981f7096a 0x1ae25a86170eca 0x1f60d284a90e01)))))))) (q (q (q (q (q (q (q (w 0x12d4310856f04ce 0x181a03fc06b03e6 0xdcc1bd836f016a 0x1e5c370870310da) (w 0x77c03f84b50c2e 0x65434e40818342 0x88c1ba87ab01e6 0x6cc370808104c6)) (q (w 0x1884287856f03d2 0x152c25a86170f2e 0x1c0c0d0854f09fe 0xdd2040c07f03be) (w 0x94c0d7849f0ac6 0x6840e0857b0102 0x1e5c310856f0e06 0x77c03f84b50c2e))) (q (q (w 0x2bc06c803a8103 0xdd4052839f0cca 0x1fdc1288257093e 0x1b8435981df0102) (w 0x185c3cb86210ade 0x9dc03581f3096a 0x1f4128403b80fe 0x6cc01d826d00ff)) (q (w 0x1d94310856f03d2 0x1ac0f984b50c2e 0x134424c807e8077 0x18842b781e90366) (w 0x7cc25a86170eca 0x95201dc03b00d6 0x6cc268849900fa 0x1d94310856f03d2)))) (q (q (q (w 0x1ac0f984b50c2e 0x654087837480fb 0x15bc13f82630f56 0x12d430b87970c42) (w 0x77c0ed866280ff 0x204366886c8103 0x7e403f825b0cca 0x1e5c0f481b30e06)) (q (w 0xb3c13284b50c2e 0xec153807d04ee 0x76c27881ac80ff 0x23340dc81b5007e) (w 0x8d412d8665008a 0x1fc12a849f045a 0x99416782d1041e 0x15bc370807d04ee))) (q (q (w 0x1e5c31085470a52 0xec15384b50c2e 0x6e40bb8846807f 0x18842a3847b03da) (w 0x83c01f824f096a 0xb3c12d866505a2 0x1ac0f9803b054e 0x12a4080870080fb)) (q (w 0x96c332807d0e0e 0x18842a382cf05a2 0xa9c03581f3096a 0xcf408a407d8076) (w 0x125c12d8375014a 0x81c21584d10cca 0x6cc03e82770532 0x185c3b2879703d2))))) (q (q (q (q (w 0x1f601f80cf096a 0x1fe16981370229 0x39c15482af0a9d 0x600084fd0a36) (w 0xb0403b87ff03d5 0xfac3d684ef0586 0x1acc01380e10d2e 0x6640ea4077819e)) (q (w 0x26a040c4af01f2 0x12d430b87970156 0x1eaa04dc07d007e 0x26c00080b9032a) (w 0xca40e580770102 0xa9c01f824b00fa 0x143c03581f30076 0x1b8438184b50c42))) (q (q (w 0x101a000c1e90366 0x2bc0df403b873a 0x1ae0e981ae807f 0x1c042af85430b31) (w 0x1de12e8197094a 0x65c03b879f04b9 0x2b411d407784ba 0x1b3203ec277053e)) (q (w 0x136422185550f76 0x20427c807c8103 0xe0433f822d01f2 0x1f605984a50e02) (w 0x20600680070975 0x26e0d283fd1169 0x492055c2910491 0x2b63a286390eca)))) (q (q (q (w 0x13f200ec01d023d 0x134a059c60705c2 0xc7a05cc5550fea 0x96c12c40e780be) (w 0xc3c1de855281e7 0x9843324101860a 0x874166407780ee 0xbcc0c7880e821f)) (q (w 0x49612f8246822b 0xecc25289310e01 0xe4403b811d014a 0x25409240038006) (w 0x7c01e84a50e02 0x1412001c0030042 0x22d404d85e9093e 0x8cc28e854c803f))) (q (q (w 0x11ac236812100ba 0x7c4228839b003e 0x47c05c8881107a 0x90c199864d04ee) (w 0x40407680a5009a 0x79c34b819d054e 0x19fc1d48319010e 0xefc26082f90e0e)) (q (w 0x1acc381822f0e16 0x104c00183910dc2 0x88403b84a50e02 0x1e426f80f907ee) (w 0x1c2403b84a50e02 0x4a2001c7090f46 0x4f41bd401f888a 0x1e5c3b282790106)))))) (q (q (q (q (q (w 0x173c23284630a2a 0x20b4417804f0bb2 0x17610c83550806 0xa8410081c503a1) (w 0x23c095804d05aa 0x1dc359836900d2 0x17438340698e12 0x1c2c25287010dc2)) (q (w 0x134326817900d2 0x1e638480030dfe 0x1c3434b83510ff9 0x1acc03c82c506c2) (w 0x1a438580030dfe 0x136384804d0c9a 0x7e252801f0e01 0x136384804d0691))) (q (q (w 0x1a5c26087ed0ec5 0x1acc15e87830e1a 0x47203cc2770e16 0x5e402e4083867a) (w 0x21c19187070c9a 0x129438086e100f2 0x1c2403b80030dfe 0x1acc08f80690e16)) (q (w 0x1c04139804d052a 0xb3a026c709094a 0x1934146804f1286 0x1acc10782290412) (w 0x1f94386405d834a 0x1743ed80250e16 0x1a1434b81a505f2 0x129438086b30e0e)))) (q (q (q (w 0x1c2403b80030dfe 0x1a5a02ec04d0cfe 0x1e94385870d0fca 0x1bfc35987db004a) (w 0x13433f80770006 0x1c242528701034a 0x129435b8700804b 0x96012820f0e12)) (q (w 0x1c2c384801f00b9 0xeaa00fc02500d2 0x2042012c2b9055a 0x65c326820f009e) (w 0xae4359885905aa 0x1b12012c01f004a 0x13633f801f016e 0x17600f84890049))) (q (q (w 0x16c1298155027d 0x112c37e8091093e 0x14c43cb864d06ea 0x185c1a083550ade) (w 0x12c430c852f0c42 0x2fc33f870702da 0x1bfc02e80c50686 0x1acc01280a50002)) (q (w 0x1a5c15c801f054e 0xa6c0264025857e 0x80c15e8025023e 0x1fa012c01f0d66) (w 0x15bc2a3884b019e 0x12cc0d280a50c42 0x12a413b87010c26 0x7c3868025059e))))) (q (q (q (q (w 0x4ac3ef870a809b 0x12cc30b876504ee 0x1acc02683430e0e 0x94167801f0e1a) (w 0xc433240258e1a 0x8740388326809b 0x140200ec11f003a 0x77c0bd402b8056)) (q (w 0xbec19682f680b7 0xfe06b803e80bb 0xc034c05f0001 0x28203bc0cd00be) (w 0xa3c14f829d0dfa 0x196c08a82cf05a6 0x1e632f82a70566 0x1e449d84ad0cd1))) (q (q (w 0x15bc17e83e3061e 0x12bc03b81450c42 0x12a443e866880f3 0x1d4c03b80790cea) (w 0x8dc1bd40798c2e 0x1e603c84b680ff 0x19a40c186410129 0xbf433884a50716)) (q (w 0x1e62ae807700f2 0x132047c1450229 0x182a001c05f0006 0xc841cc804d87be) (w 0x5a40b7868b0ca6 0x33433880790ec2 0x23c35140918006 0x12ac39f80cd0122)))) (q (q (q (w 0x2472047c0030d86 0x2561af80918aba 0x25448880790121 0x334047838b041a) (w 0x238a001c0790006 0xc8426e8277046e 0x188428783ad08ae 0xa047c003096e)) (q (w 0x136c03f40919072 0x1e4048891d074e 0xc25b86170f2e 0x19c2001c077011e) (w 0x2462ae808f894e 0x9dc14f80f50cb1 0x126c45381ee812b 0x1374221807f082e))) (q (q (w 0x1e5c00183ad00ff 0x143c04a86170ea6 0x1fa04dc4b70c42 0x25404d8285074e) (w 0x1884287800300f2 0x12dc30b87530f2e 0x1c22001c0911072 0xbf402f806900fa)) (q (w 0x232001c0770006 0x19c2034c565013e 0xc19f40798dd6 0x247401f808080fb) (w 0x129c1f186110026 0xeb41d8818500ee 0x3dc49a403f80fa 0xfc445800d0022))))))) (q (q (q (q (q (q (w 0x1f41d6818500ee 0x19040578734807f 0x1844009891d0bae 0xfc443888b06ca) (w 0xec40c28077094e 0x10fa009c07d075a 0x694135403f8c82 0x194c0ba82190ada)) (q (w 0xfc338868b0e6e 0xce41c48641019e 0x1dc25388870682 0xa140c183e30762) (w 0x1f41d681850026 0x5a41598288807f 0x1a2c351873f10ee 0xd04255843f0ce2))) (q (q (w 0x129c03b840f0c82 0xa140c183e30762 0x1f41d681850026 0xa8c43b4013807e) (w 0xec418a403f814a 0xfc03c81750d16 0x1dc253867100a2 0x1f600184a70ca6)) (q (w 0x41403980cf00d1 0x16bc0b485290d46 0x1024308837b0d16 0xcfc1d883a7080a) (w 0x1f41d2803f00f2 0x4ac361867100a2 0x4c03b8003094e 0xdec25684708027)))) (q (q (q (w 0xdcc24f8251034a 0x15bc1d882a7007f 0x12dc30b87970c42 0x153a034c01300ee) (w 0x162a039c2dd0166 0xac415580730326 0xdbc1bd88d10e0a 0xb441078373007e)) (q (w 0x1d4c31f80690956 0x185c2b785470f2e 0xc09584b70c42 0xcfc1d8801300ee) (w 0xc417e40038006 0xe03b805f0006 0x4e014803305ed 0xaa014c8b701cd))) (q (q (w 0x5617d82f5002a 0x92015c35510b9 0x7a012c25b09be 0x1c32019c25b06fe) (w 0x4ac19a4025804a 0x12c430b80330e16 0x1c5a019c01f04b6 0x96c08e403f894e)) (q (w 0x841234069818e 0x31c12d806980d2 0x12dc19a861680e7 0x1e612d812b00ef) (w 0x1e603c82710011 0xcc039838f0e2e 0xdcc02e811880e7 0xe34034407d8e66))))) (q (q (q (q (w 0xcc12d80c700e6 0xf040c4805680d3 0xb448540739142 0xb3c15380730622) (w 0x185c2b787970b72 0x2417584b10c42 0xdc425386f7019a 0x16fa016c38d04b6)) (q (w 0x2ec10184730852 0x129c37b80f907ca 0x96c1b882eb0632 0xb42cf4073871a) (w 0x96c1c6837100e6 0x2fc1ad8366805b 0xcc034802d0b8e 0xe8438a407384b6))) (q (q (w 0x9dc44d871b0176 0xcc400486b500e6 0xb412d85c7017e 0xb401f803300d2) (w 0x11da016c03300d2 0x226c38d80bb0866 0x9dc095811f0012 0x96c167403f8e2e)) (q (w 0x47c0d5803e80d3 0x129c00582f100d2 0x9f4141854e807f 0x2d4054876509fa) (w 0x1c5425881c90c2e 0x7c444d871b0176 0xa6408f80090d02 0x1c4416e82770256)))) (q (q (q (w 0x6d40c6824280d3 0x151c107825b034a 0x1a416684b10c42 0x9c005803f0e1e) (w 0xfe253871704b6 0x129c38b825b00ed 0x226c38d40698066 0x4ac14a80090e9e)) (q (w 0x1c5c01f806904ee 0xb40058033094e 0xf444d807c807f 0x187c3cb87530b26) (w 0x502034c4b70c2e 0x1cdc3608411064a 0x1a8c39f82b3015a 0x129c13b811f00d2))) (q (q (w 0x1ce10f82d480d3 0x8641a9826f006d 0x73c0e840378e6e 0xacc01b80730632) (w 0x129c32986a30e7e 0xf8c006806900a6 0xf041f383df07ca 0x24078811b006a)) (q (w 0x2c01380cd071a 0x12b4393403784b6 0xf445088eb0d3e 0xb3c16a82a7041e) (w 0xf941f1800d00d2 0xd41e083e707be 0xe3400480f10236 0x96c0058027019a)))))) (q (q (q (q (q (w 0xcc016803f006e 0xb621486b8804f 0xd606282990755 0xba01bc2950335) (w 0x15bc16e810901d2 0x12d430a87770c42 0x1a84115873a805f 0x96c0ff403d8d12)) (q (w 0x5e41a887ee807f 0x14e29980550ca6 0x1ddc02987630d45 0xa6434584d10c4e) (w 0x1304063825b04ee 0xed431c876280a7 0xc6c29986a300ab 0x9c019825b00a6))) (q (q (w 0x43a029c0c700f2 0x13c20040698116 0xf3c034865302e6 0x74446185330d46) (w 0x4ac14981fd0636 0x31c01b80530012 0x1b0c013803304b6 0x5e43e0403780f2)) (q (w 0xd4120868b014a 0xd603c802704b6 0x14e07580f10ded 0x9c01a818d044d) (w 0x138a01ac0790ca6 0x1304268862d0b1e 0xd413b812b0012 0x9c03c873f0ca6)))) (q (q (q (w 0x17541e085f4806b 0x4c4440830102ce 0xdb42ef878300e2 0x1a8c2c686390936) (w 0x15431485a90c5a 0x1a2c0f884c109a2 0xa6414a811f0012 0x96c16e82770256)) (q (w 0xfa034c6c30e56 0xfe03c80350d86 0x241a780890e6d 0x1a8c1e7805507f6) (w 0x1a419a85cf007e 0x1cfc01b8053006a 0x9c019825b0d86 0x12ac01984a700f2))) (q (q (w 0x96c19140278066 0x5e407f40338d86 0x1a2c39f8277004e 0xd6095873d0532) (w 0x1e0c01a80330ca5 0xe7a019c6c3052a 0xf201ac3ab0316 0xde39d87150982)) (q (w 0xf61be88f9056d 0xfe01a8269004e 0x23e439b85ad0e7d 0x96c19882690012) (w 0x1a6201ac035004e 0x14e013871b0e8e 0xfa02ac8f90e7d 0xeac0c580350752))))) (q (q (q (q (w 0xe44041403584b6 0x23e4361403f84b6 0xada038c1ff00d3 0xdf447c86c301e6) (w 0x9c12d8071004e 0x16c43a44071807e 0x63410783c10376 0x91c02782d309de)) (q (w 0x47c07182bd040a 0x1b0c35182b70ca6 0xfc01a825b11f2 0x1ce038802706fa) (w 0x13c39b83530bc9 0x23e436186530752 0xfc12d807100e6 0x96c169403f804e))) (q (q (w 0x91c010805680e3 0x1c437e83c7023a 0xa5412d86c30e9e 0xfc1c980350516) (w 0x9c47c802706fa 0x5ac32740218946 0x15e32186990d02 0x1c5c25285b50e1d)) (q (w 0x1e0c169820f11f2 0x1c6c388877d0d32 0x9dc12d802705ba 0x8423d80cb052a) (w 0xd40958009007e 0xac31485ce80e3 0x1c445b868f0cae 0x2414c8277004e)))) (q (q (q (w 0xae01a80210256 0x1c6347878d0d4d 0x248c03884c10ef5 0x1a62039c36b06fa) (w 0xa9c039871b0efa 0xac0ff832300e7 0x9c12d847b0196 0x4ac004829904ee)) (q (w 0xae010803f006a 0xdc114807305a5 0x2414c827704b6 0x8401f80350256) (w 0x1a201bc0270056 0x7fc21486b9094a 0x96c01380f9006e 0xce0198716806f))) (q (q (w 0x21c39d80290e29 0x1a6252802d0f06 0x3e403488f90065 0xd414a825b004e) (w 0xae0158021007e 0xdac02980ff00e1 0x2414c8277004e 0xac02b80210256)) (q (w 0xd414c803f006e 0x8647c87168013 0x40a015c8e7004d 0x209428983d10286) (w 0x1d641b5827d0596 0x1f1431885a50eee 0xce07384c10eea 0x1cfc15b83a90e6e))))))))) (q (q (q (q (q (q (q (w 0x1b0c052837d05ba 0x96c00480c50d16 0x194a01ac02711f2 0x2ec0798737072a) (w 0x1dd42d58591006a 0x23e400486c3014a 0xcc3904035804e 0x1c9c1eb869b0752)) (q (w 0xb412d82dd0946 0x1dd42d2875901f2 0xd42528683014a 0x9c0158009018a) (w 0x129438e80470013 0x8b40ae402791ce 0xb60cb82268057 0x9c019c4a7003d))) (q (q (w 0x39c0194027895e 0x162a013c4af004e 0xce25b8617032e 0x24e201ac0e311e1) (w 0xac444f403780de 0x193447c8652807f 0x14e00185c6808f 0x2401380330ded)) (q (w 0x109c362801a80af 0x1b0c2ae843a80d3 0x39c02b85c100d2 0x1a62c080030b8e) (w 0x1ed401984a70c15 0xc3418385810626 0xd8c177406980d2 0x1c621c83f880df)))) (q (q (q (w 0x17e2039c2d901dd 0xa6400e40778872 0x1e60348008803b 0x17042c0805f0035) (w 0x1604029806900f2 0x17e02b84be80a7 0x1bdc25288e70b7d 0x4ca034c6f708ce)) (q (w 0x12ac2cf82b1015e 0x17c02b85c100a6 0x12dc28886170eca 0x17e02b85c100d2) (w 0x15bc128849f10fd 0x17c03484b70c42 0x17c25682e480bf 0x15c02885c080bf))) (q (q (w 0x68c0a3405f80be 0x1741ab807b0372 0xfdc373812707da 0x1e5c310854700a2) (w 0x12dc30f85930c2e 0x17040d4831705ae 0x1a402f805300ae 0x171c1be81d880a7)) (q (w 0x14e02b85c100a6 0x14c2de88f900d1 0x1294013866880a7 0x1361f1804c80af) (w 0x532000c8f90001 0x1e643b7405f84ee 0x188430a856f0eee 0x82034c4b30566))))) (q (q (q (q (w 0x1c42404021804e 0x1e9c21140498092 0x11b427387850fd6 0x14a038c4c10826) (w 0x1e008800d000e 0x14a006c0210dfd 0x1600780050016 0x8c2005c00d0ccd)) (q (w 0x10cc0c0400d839a 0xd4c42d86ad090a 0x18842a384af0432 0x1874304861f0b26) (w 0x6c332400f8966 0x1bfc01984df004a 0x12ac00088f90956 0x4611681ca8003))) (q (q (w 0x863ee81df0999 0x1e0a012c55d0ce1 0x1404b4079800a 0x1fe002820880fb) (w 0x52a040c0051099 0x144644083800a 0x2260028684810f 0x45a021c0050085)) (q (w 0x140cf408b800a 0x2560028296811b 0x7204bc0050751 0x1433b401d800a) (w 0x26e0eb8722800b 0x13da04fc8690179 0x1cf2050c0e101ba 0x12a404d40a99002)))) (q (q (q (w 0x26e256809a815b 0xdea016c02d0ca5 0x9c04840af8c6a 0x39c38440918136) (w 0xd6422d409b8122 0x86c18540b3860a 0x1c2205ac22d032e 0x232a015c0910056)) (q (w 0xd4402782e70c66 0x1c24014873e816f 0x13c2bf40b98122 0xda05dc36b069e) (w 0xde0b381630186 0x524306815b0119 0xdc085884f00c2 0x9dc1c980bb0ca6))) (q (q (w 0x26c140868b07ee 0xafc0128737016a 0x24438483c10172 0x1cdc048870905da) (w 0xb8c1638048806f 0x182410a83870342 0x17342e98759006a 0xd6071850b0a8a)) (q (w 0x1bd401b86a30796 0x26c13d80b909be 0xd3c0488709016a 0x2f402140378e6e) (w 0x2341608039010a 0x12615f82cd0102 0x1c241e586a3005a 0x1a2c01b83c10122)))))) (q (q (q (q (q (w 0x9dc05c809b0502 0x27a030c025016a 0xfbc03280430726 0x24415f802d0092) (w 0x1a2c05c827707ee 0x9405a809b0502 0xd4351402d806e 0x2e426f86f5005a)) (q (w 0x1c2405a809b04f6 0x18439b834f0122 0xafc13a8094805b 0x1c8a01ac3cb0d46) (w 0x19742548653016e 0x10e2548722806f 0xdc35180e30056 0xa04345802d006a))) (q (q (w 0x24438480b90136 0x20a015c0b504ee 0xc054402d825e 0xd639b802b0e2e) (w 0xb60fa802d0c15 0xb442a582770019 0x94c00882a70556 0x6842dd856f0a1e)) (q (w 0xdac11684910706 0x49c04c400d81ce 0x15642b085090f8a 0xa1c26082ab0616) (w 0xf0400680df0a56 0x39c19d868b0c8a 0xe8c37a872b01ca 0x1c5c048870906d6)))) (q (q (q (w 0x1b2008c22d0056 0x37c02780110422 0x1a2c32283c1001a 0x1cac07280e70676) (w 0x1c241b583a30dea 0x8b401587170122 0x17c0af82d0801b 0xb4322800d04ee)) (q (w 0xcec34580b30116 0x24438480e7045a 0x2062006c02b0e2e 0x123a008c07f0592) (w 0x1c241b584750a7e 0xde41b940378122 0x12024c2e706d6 0x69402482a700ea))) (q (q (w 0x102400880370e46 0x1a2c04488ff080a 0x8b401587170676 0x16048870901ce) (w 0x34016806f0ca5 0x44c08880050166 0x1c5c19d868b0112 0x94073822d0056)) (q (w 0x21c2002c0910e12 0x10f41d788ff03ea 0x340868004801b 0x9439f803d0112) (w 0x1c5c19d868b006a 0x1c24073822d0056 0x1cf2002c0ad0122 0x9c337400d8006))))) (q (q (q (q (w 0x9e00f8664804b 0xc2015c4250e4d 0x15a016c23d0122 0x9c002803591ce) (w 0x160198091005a 0x1c2a013c0030e5d 0xc339402d8006 0xd2c00a85ca8067)) (q (w 0x21e4093840707b6 0x187c2c986170f2e 0xde000871a802b 0x1c4201ec07b0371) (w 0x11442aa4027804e 0x8fc19784ea8093 0x94c0d08686809f 0xabc2a8405784ae))) (q (q (w 0xc0c2ba80570552 0x24332405785ba 0x1400c405f800a 0x18600282488033) (w 0x1f2036c0050255 0x1400d406f800a 0x1d600283488037 0x54203ec0050d29)) (q (w 0x140604081800a 0x21600282988107 0x25a044c0050191 0x1400e408b800a) (w 0x23600280aa803b 0x6ba002c0050011 0x22402940098142 0x6841ec846e80a7)))) (q (q (q (w 0x11409188f70346 0x35c15984f3119e 0x1ddc31085290ade 0x23d2044c4b50c2a) (w 0x761b28159003a 0x6e40ba81a70be5 0x151c3e687af0b32 0x23342d785a50a52)) (q (w 0x1cac128849f0466 0x1c22048c1a500a2 0x8cc09d4095884a 0x11447b81a3066e) (w 0x233c3b7806907a6 0x15bc06b82b309e6 0x18543bb86210a52 0x1a6258861d0c12))) (q (q (w 0x17c204bc09d0e79 0x16742274099868a 0x26e29c817f0a7a 0x27610b82130a9d) (w 0x5fc250824d0a49 0x61c2cd8537098e 0x15a40c8834b09ee 0x216c0d181a10a9e)) (q (w 0x185c04e80990dd2 0x187430486210a8e 0x1a404d80510966 0x26606985a280d3) (w 0x1c5a04ec4a70e45 0x433a4037806e 0x1b9c105409f8ce2 0x10c2054c797024e))))))) (q (q (q (q (q (q (w 0x1cc1bb40ab88ea 0x14e0418052815b 0x185c37380a30ba9 0xf643b78233093a) (w 0x48c0fd88cf07a6 0xacc30a877701ae 0x12d4310856f09e6 0x8401783728107)) (q (w 0x19ac04084c10dce 0x185c3b28797000a 0x6c25b861f0f36 0x16602c84d8805f) (w 0x185a05ac1271091 0x12dc017806d00b2 0x16622385dc805f 0x226c010807d01a1))) (q (q (w 0x18543bb87650f2e 0x185c37380830982 0x1c6409c807d896e 0x1b9438880050cce) (w 0x23841bd4083805e 0x1e5c0028083016f 0x20e01784b70c2e 0x22615987930111)) (q (w 0x6404382bb00dd 0x1b9438a80890d32 0x18842b780050cce 0xf2200cc06d096e) (w 0x1dbc02281af093a 0x14a42b780d70566 0x12dc30b87530c42 0x135c04c860280db)))) (q (q (q (w 0x14ec06a817f0096 0x172037c3030b36 0x164c002866700a2 0x1ba043c4b70c3e) (w 0x1d9c02c8087024e 0x1b9409c801900da 0x14a400286670e22 0x185c3cb86210a8e)) (q (w 0x1404180b7096e 0xbc25b86170f2e 0x19c400d87168033 0xd3200cc0050032) (w 0x129c00c402f834a 0x1bfc00d866480b3 0x642578059003e 0x67200fc0290033))) (q (q (w 0x23e400c40298046 0x12941c2870e80b3 0x2c06d80590e2e 0x2e00c801f06fa) (w 0x28417b80170835 0x8cc12882530842 0x12405180710b36 0xf4c1ec87870826)) (q (w 0x18842b782b31142 0x1ddc3e686170ea6 0x12cc30f85930c2a 0xd1c3008008802f) (w 0x1dc2cd81bd0342 0x11440f240098566 0xf4c00b80088033 0xacc486878707b2))))) (q (q (q (q (w 0x15bc260866b05ba 0x18543bb86210a8e 0x2c01980190966 0x8448c4009800a) (w 0x240548127009e 0x1e5c3b287770032 0xfdc25986170c2a 0xcc260866b05ba)) (q (w 0x23a004c0050016 0x2602f8009000a 0x192c1ae80b50b15 0x2402883ed00ba) (w 0x164c30b879705ba 0x1f200bc4b30c3e 0x18fc16e800b07ee 0x12cc30b80090ea6))) (q (q (w 0x185c3cb86cd002e 0x25a00bc0090966 0x2c1fb80170006 0x127c19680ac8033) (w 0x1d742c8809305ee 0x148c29085270f2e 0x41c01788650346 0x7e06b8051069a)) (q (w 0x1d741bb849f0125 0x41429185210f2e 0x194026402181ae 0x2141b2840d029e) (w 0x5c40558492805f 0x70c01788ff03c6 0xd9426f808502b2 0x29443b82290016)))) (q (q (q (w 0x7c0b786530042 0x14426580f90d46 0x7e00b80090032 0x51a010c0b300cd) (w 0xb6a017c7970dce 0x1cc20f88b50862 0xbc2c685e905ee 0x8447f832b06b2)) (q (w 0x36400882d100f2 0x14439584cb019e 0x29432280850116 0xdcc1cb802e8043) (w 0x1e5c2c882f7065a 0x41c43285230a4e 0x84053403380a2 0x1baa010c72b0066))) (q (q (w 0x14407c802110ee 0x2cc0db80068043 0x1742003c3e70c8a 0x1fa40dc84f5034a) (w 0x18c329403385ba 0xb4403c803300f6 0x4d417b80cf0022 0x151c2c881050132)) (q (w 0x2bc2d785ab0a52 0xcac042805106f6 0x23401184c48093 0xb4403f8011025a) (w 0xf41ab4023810a 0x164409381a307da 0x1e5c373802f0a86 0x74c0d785670ad6)))))) (q (q (q (q (q (w 0x3ec01182a700f2 0xd6402480a50162 0xfdc00388ff0656 0x22c028872b05ba) (w 0x272003c3e70042 0x15bc1538091095a 0x1b3432985af003a 0x1c345887702ea)) (q (w 0x2c00f83e70042 0x6400b800901f2 0x1e0048031094e 0x1c1c00b84a70e6d) (w 0x1ac03c4007800e 0x1a004c01d054e 0x14338401791f2 0x1c7c0034019802e))) (q (q (w 0xa4030401d802e 0x4401c8164803f 0x29402981c70782 0x894025812d003e) (w 0x564168804700fe 0x46042808b06fa 0xb8c174802f0acd 0x144058875b035e)) (q (w 0xa9c03c81d3048a 0x1cf406d872b0022 0xdac005801d0006 0x4600c8007002e) (w 0x194c1e080450011 0xb7c3c4856f0a52 0x1a2c43b88610b5e 0x2c06d801d0022)))) (q (q (q (w 0x3e400b872b000e 0xd400340098032 0x21403a40118012 0x109412280a508e2) (w 0x1c00480f9094a 0x77400340098022 0x109401240118012 0x2400884a50e42)) (q (w 0x112420e4007800e 0x13a400340098326 0x2c00180808023 0x153c24a803e802f) (w 0x26430a877700d2 0x12cc310852900a2 0xfdc003806d0136 0x5401d40198016))) (q (q (w 0xd2c0f080190bea 0x3c004805d0132 0x1c94036805107da 0xb7423d80170006) (w 0x1d4c3cb86210a52 0x9c30f85930c2e 0x1c25986150eee 0x26008800b07ee)) (q (w 0xb400484a70019 0x16b400340098016 0x1c2d680e70012 0x16c24e82b4800f) (w 0x1c222823901fa 0x2e04a80428013 0x109400d400d86fa 0x1c0028674801f))))) (q (q (q (w 0x1c6c00787268023 0x6c01b400f800e 0x1c3d04015800e 0x44251809e802f) (w 0x152002c007000a 0x1c6c007801b094a 0x52007c007000a 0x3c0008005001a)) (q (w 0xca006c00f0946 0x23e421a878f0026 0x188429480990a8e 0x12cc30f859300ba) (w 0x1c39f800500a2 0x1406b8056801f 0x4407d80088023 0x1bb403d8357054a))) (q (q (w 0x1741818041001e 0x1b9c2c9812707da 0x14a43cb87530eca 0x188430b861f0ade) (w 0x1d0439f80510966 0xc1fb82dd0e66 0xe0038005001a 0xc000800b0956)) (q (w 0xac00b4001800a 0x1c00084a5000a 0x10946 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h36 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h114 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R (R Z2460 u44 44) u64 64),Z3825⟩,⟨Z377,Z1519,(R (R Z2880 u52 52) u64 64),Z3952⟩,⟨(R Z587 u44 44),(R u37 Z1879 37),Z3327,Z4126⟩,⟨Z830,(R (R Z2191 u44 44) u59 59),Z3613,Z830⟩⟩,⟨⟨(R u65 Z64 65),Z1218,Z2613,Z3864⟩,⟨(R u65 Z443 65),Z1544,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3977⟩,⟨Z621,(R u101 Z1934 101),Z3432,Z4150⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z2304 101),Z3670,(R u27 (R u20 Z941 20) 27)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1335 u89 89),(R u101 (R u85 Z2742 85) 101),Z3895⟩,⟨Z491,Z1595,(R u57 Z3106 57),Z4011⟩,⟨(R Z694 u46 46),Z2011,Z3510,Z4167⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2382,Z3739,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z284,(R u96 Z1439 96),Z2811,Z3923⟩,⟨(R u27 Z529 27),Z1765,Z3227,Z4083⟩,⟨(R Z772 u80 80),Z2052,Z3569,(R Z772 u80 80)⟩,⟨(R u85 Z1103 85),Z2412,Z3780,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2472,Z3829⟩,⟨Z386,(R Z1526 u32 32),Z2904,Z3957⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1891 101),Z3334,Z4130⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2218 u105 105),Z3651,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1228 96),(R (R Z2619 u52 52) u59 59),Z3874⟩,⟨(R u42 Z466 42),(R u27 Z1565 27),(R u123 (R u121 Z3036 121) 123),Z3983⟩,⟨(R Z644 u5 5),(R u101 Z1941 101),Z3439,Z4155⟩,⟨(R u27 Z956 27),Z2359,Z3710,(R u27 Z956 27)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R (R Z1339 u89 89) u122 122),(R u50 Z2766 50),Z3901⟩,⟨Z502,(R u96 Z1637 96),(R u57 Z3118 57),Z4016⟩,⟨(R Z718 u80 80),(R u36 Z2022 36),Z3517,(R Z718 u80 80)⟩,⟨(R u85 Z1065 85),Z2388,Z3756,(R u85 Z1065 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1456 21),Z2815,Z3933⟩,⟨Z539,(R u36 Z1774 36),(R (R Z3234 u59 59) u64 64),Z4089⟩,⟨Z778,(R Z2059 u100 100),Z3575,Z778⟩,⟨(R u85 Z1108 85),Z2417,Z3786,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u20 Z1188 20),(R (R Z2487 u80 80) u128 128),Z3835⟩,⟨(R Z405 u80 80),Z1532,(R Z2910 u128 128),Z3962⟩,⟨Z607,(R u101 Z1896 101),Z3341,Z4135⟩,⟨(R u20 Z895 20),Z2268,Z3656,(R u20 Z895 20)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3878⟩,⟨(R u42 Z474 42),(R u27 Z1571 27),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3997⟩,⟨Z651,(R u37 Z1961 37),Z3458,Z4159⟩,⟨(R u20 Z995 20),Z2371,Z3716,(R u20 Z995 20)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u50 Z2770 50),Z3913⟩,⟨Z513,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4041⟩,⟨Z727,(R u36 Z2029 36),Z3525,Z727⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2394,Z3760,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z334,(R u85 Z1475 85),Z2832,Z3937⟩,⟨Z547,Z1811,Z3317,Z4093⟩,⟨Z784,(R u57 Z2076 57),Z3589,Z784⟩,⟨Z1129,Z2426,Z3792,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u20 Z1201 20),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3860⟩,⟨(R u1 Z417 1),(R u96 Z1539 96),(R u57 Z2925 57),Z3972⟩,⟨(R Z614 u80 80),Z1905,Z3424,Z4139⟩,⟨(R u50 (R u20 Z899 20) 50),(R (R Z2275 u100 100) u106 106),Z3663,(R u50 (R u20 Z899 20) 50)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),Z3882⟩,⟨(R u42 Z479 42),(R u96 Z1583 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4004⟩,⟨Z671,(R u101 Z1985 101),Z3473,Z4163⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z2378 u106 106),Z3722,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R u27 Z1367 27) u59 59),Z2794,Z3918⟩,⟨(R u27 Z520 27),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4046⟩,⟨Z749,Z2045,Z3563,Z749⟩,⟨(R u21 Z1080 21),Z2402,Z3764,(R u21 Z1080 21)⟩⟩,⟨⟨Z369,Z1506,Z2855,Z3942⟩,⟨Z565,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3322,Z4099⟩,⟨Z792,(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3598,Z792⟩,⟨(R u21 Z1140 21),Z2444,Z3820,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3826⟩,⟨Z379,Z1520,(R (R Z2881 u52 52) u64 64),Z3954⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),Z3328,Z4127⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2193 u44 44) u59 59),Z3620,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1222 96),(R (R Z2615 u52 52) u59 59),Z3866⟩,⟨(R (R Z455 u89 89) u105 105),Z1545,(R u123 (R u121 Z3026 121) 123),Z3978⟩,⟨Z622,(R u101 Z1935 101),Z3433,Z4151⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z2311 101),Z3689,(R u27 (R u20 Z944 20) 27)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R (R Z1336 u89 89) u122 122),Z2753,Z3896⟩,⟨Z496,Z1599,(R u57 Z3111 57),Z4012⟩,⟨(R Z696 u46 46),(R u36 Z2016 36),Z3512,(R Z696 u46 46)⟩,⟨(R u85 Z1060 85),Z2383,Z3752,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,(R (R Z1444 u84 84) u91 91),Z2812,Z3927⟩,⟨(R u27 Z531 27),(R u36 Z1770 36),Z3231,Z4084⟩,⟨(R Z773 u80 80),Z2053,Z3570,(R Z773 u80 80)⟩,⟨(R u85 Z1104 85),Z2413,Z3782,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),(R (R Z2484 u80 80) u128 128),Z3830⟩,⟨(R Z400 u80 80),(R u96 Z1527 96),(R Z2906 u128 128),Z3958⟩,⟨Z594,(R u101 Z1892 101),Z3335,Z4131⟩,⟨(R u85 (R u65 Z862 65) 85),Z2255,Z3652,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1231 u84 84),(R Z2643 u113 113),Z3875⟩,⟨(R u42 Z469 42),(R u27 Z1566 27),(R u123 (R u121 Z3037 121) 123),Z3984⟩,⟨Z645,Z1958,Z3445,Z4156⟩,⟨Z981,Z2365,Z3712,Z981⟩⟩,⟨⟨(R u20 Z158 20),(R u27 Z1353 27),Z2767,Z3905⟩,⟨(R Z507 u106 106),(R u96 Z1643 96),Z3158,Z4036⟩,⟨(R Z719 u80 80),(R u36 Z2023 36),Z3521,(R Z719 u80 80)⟩,⟨(R u85 Z1066 85),Z2389,Z3757,(R u85 Z1066 85)⟩⟩,⟨⟨Z300,(R u21 Z1461 21),Z2823,Z3934⟩,⟨Z542,(R u36 Z1775 36),(R (R Z3236 u59 59) u64 64),Z4090⟩,⟨Z779,(R u57 (R u42 Z2067 42) 57),Z3577,Z779⟩,⟨(R u85 Z1109 85),Z2418,Z3787,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u20 Z1189 20),(R u57 (R u50 Z2490 50) 57),Z3854⟩,⟨Z406,Z1533,(R Z2911 u128 128),Z3964⟩,⟨Z611,(R u101 Z1898 101),Z3388,Z4136⟩,⟨(R u50 (R u20 Z896 20) 50),(R (R Z2270 u100 100) u106 106),Z3658,(R u50 (R u20 Z896 20) 50)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2699 u84 84) u100 100) u114 114),Z3879⟩,⟨(R u42 Z475 42),(R u27 Z1572 27),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3998⟩,⟨Z656,(R u37 Z1969 37),Z3460,Z4160⟩,⟨(R u20 Z1001 20),Z2375,Z3718,(R u20 Z1001 20)⟩⟩,⟨⟨Z172,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u50 Z2771 50),Z3915⟩,⟨(R u27 Z515 27),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z3183 u46 46) u58 58),Z4043⟩,⟨Z731,(R u36 Z2030 36),Z3545,Z731⟩,⟨Z1076,Z2398,Z3761,Z1076⟩⟩,⟨⟨Z335,(R u85 Z1487 85),Z2837,Z3938⟩,⟨Z551,(R Z1814 u100 100),Z3318,Z4096⟩,⟨Z786,(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),Z3591,Z786⟩,⟨(R u21 Z1130 21),Z2428,Z3810,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R Z61 u34 34),(R Z1206 u32 32),(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3861⟩,⟨(R u1 Z421 1),(R u96 Z1540 96),(R u57 Z2926 57),Z3974⟩,⟨(R Z616 u80 80),(R u37 Z1908 37),Z3427,Z4140⟩,⟨Z926,Z2276,Z3665,Z926⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1311 u28 28) u58 58),(R u37 (R u21 Z2719 21) 37),Z3883⟩,⟨Z480,(R u96 Z1587 96),(R u123 Z3086 123),Z4006⟩,⟨Z683,(R u101 Z1986 101),Z3475,Z4164⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2379,Z3724,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z247,(R u96 Z1432 96),(R Z2802 u114 114),Z3919⟩,⟨(R u27 Z522 27),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4047⟩,⟨Z761,Z2046,Z3564,Z761⟩,⟨(R u21 Z1081 21),Z2404,Z3775,(R u21 Z1081 21)⟩⟩,⟨⟨Z373,Z1507,Z2859,Z3944⟩,⟨Z566,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z3323,Z4100⟩,⟨Z795,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3602,Z795⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3821,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1159 85),Z2462,Z3827⟩,⟨Z382,(R Z1521 u32 32),(R (R Z2884 u52 52) u64 64),Z3955⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),Z3331,Z4128⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2194 u44 44) u59 59),Z3644,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1223 96),(R (R Z2616 u52 52) u59 59),Z3868⟩,⟨Z459,Z1551,(R u123 (R u121 Z3027 121) 123),Z3979⟩,⟨(R Z639 u5 5),(R u101 Z1939 101),Z3434,Z4152⟩,⟨(R u27 (R u20 Z945 20) 27),(R (R Z2325 u105 105) u125 125),Z3707,(R u27 (R u20 Z945 20) 27)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1337 u89 89) u122 122),(R u50 Z2764 50),Z3897⟩,⟨Z497,(R Z1605 u91 91),(R u57 Z3112 57),Z4013⟩,⟨(R Z697 u46 46),(R u36 Z2017 36),Z3514,(R Z697 u46 46)⟩,⟨(R u85 Z1062 85),Z2385,Z3753,(R u85 Z1062 85)⟩⟩,⟨⟨Z288,(R u21 Z1449 21),Z2813,Z3930⟩,⟨(R u27 Z532 27),(R u36 Z1771 36),(R (R Z3232 u59 59) u64 64),Z4085⟩,⟨(R Z774 u80 80),Z2057,Z3572,(R Z774 u80 80)⟩,⟨(R u85 Z1106 85),Z2414,Z3783,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,(R (R Z2485 u80 80) u128 128),Z3832⟩,⟨(R Z403 u80 80),(R u96 Z1529 96),(R Z2907 u128 128),Z3959⟩,⟨Z601,(R u101 Z1894 101),Z3337,Z4132⟩,⟨Z883,Z2256,Z3653,Z883⟩⟩,⟨⟨(R u1 Z100 1),(R u57 (R u27 Z1239 27) 57),Z2678,Z3876⟩,⟨Z471,Z1569,(R u123 (R u121 Z3039 121) 123),Z3989⟩,⟨Z647,(R u37 Z1959 37),Z3446,Z4157⟩,⟨(R u20 Z990 20),Z2369,Z3713,(R u20 Z990 20)⟩⟩,⟨⟨(R u36 Z159 36),(R u27 Z1355 27),Z2768,Z3908⟩,⟨(R Z510 u106 106),(R u96 (R Z1653 u80 80) 96),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4037⟩,⟨(R Z720 u80 80),Z2025,Z3522,(R Z720 u80 80)⟩,⟨(R u85 Z1068 85),Z2390,Z3758,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1462 21),Z2824,Z3935⟩,⟨Z543,Z1785,(R Z3237 u59 59),Z4091⟩,⟨Z781,(R u57 (R u42 Z2070 42) 57),Z3578,Z781⟩,⟨(R u85 Z1110 85),Z2421,Z3789,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u20 Z1194 20),(R u50 Z2548 50),Z3858⟩,⟨(R u1 Z408 1),(R u96 Z1537 96),(R u57 Z2923 57),Z3968⟩,⟨(R Z612 u80 80),(R u101 Z1901 101),Z3399,Z4137⟩,⟨(R u20 Z897 20),(R (R Z2271 u100 100) u106 106),Z3660,(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1251 27) 57),Z2700,Z3880⟩,⟨(R u42 Z477 42),(R Z1577 u32 32),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4000⟩,⟨Z657,(R u37 Z1970 37),Z3469,Z4161⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R Z2376 u106 106),Z3719,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨Z178,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2777,Z3916⟩,⟨Z517,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4044⟩,⟨Z737,Z2031,Z3546,Z737⟩,⟨(R u21 Z1077 21),Z2399,Z3762,(R u21 Z1077 21)⟩⟩,⟨⟨Z346,(R (R Z1496 u89 89) u125 125),Z2838,Z3939⟩,⟨Z556,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z3319,Z4097⟩,⟨Z788,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3595,Z788⟩,⟨(R u21 Z1131 21),Z2434,Z3811,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1216 96),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3862⟩,⟨(R u65 Z434 65),(R u96 Z1541 96),(R u57 Z2927 57),Z3975⟩,⟨(R Z617 u80 80),(R u37 Z1915 37),Z3428,Z4148⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z2287 37),Z3666,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨Z141,(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),Z3885⟩,⟨Z486,(R u96 Z1588 96),(R u123 Z3087 123),Z4007⟩,⟨Z688,(R u101 Z1988 101),Z3508,Z4165⟩,⟨(R u21 Z1044 21),(R Z2380 u106 106),Z3735,(R u21 Z1044 21)⟩⟩,⟨⟨Z261,(R u96 Z1433 96),(R Z2804 u114 114),Z3920⟩,⟨(R u27 Z524 27),(R u37 (R u1 Z1678 1) 37),(R (R Z3210 u122 122) u128 128),Z4048⟩,⟨Z765,Z2047,Z3566,Z765⟩,⟨(R u21 Z1083 21),Z2408,Z3776,(R u21 Z1083 21)⟩⟩,⟨⟨Z374,Z1510,Z2862,Z3948⟩,⟨Z570,(R u37 Z1873 37),Z3325,Z4102⟩,⟨(R Z800 u32 32),Z2170,Z3603,(R Z800 u32 32)⟩,⟨(R u21 Z1144 21),(R (R Z2457 u44 44) u46 46),Z3823,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 Z1169 85),Z2463,Z3828⟩,⟨Z383,(R Z1524 u32 32),(R (R Z2885 u52 52) u64 64),Z3956⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1890 101),Z3333,Z4129⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2195 u44 44) u59 59),Z3645,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z88,Z1224,(R (R Z2618 u52 52) u59 59),Z3873⟩,⟨(R u42 Z463 42),Z1553,(R u123 (R u121 Z3028 121) 123),Z3980⟩,⟨(R Z640 u5 5),(R u101 Z1940 101),Z3436,Z4153⟩,⟨(R u27 Z954 27),Z2358,Z3708,(R u27 Z954 27)⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1338 u89 89) u122 122),(R u50 Z2765 50),Z3899⟩,⟨Z499,(R u96 Z1634 96),(R u57 Z3117 57),Z4014⟩,⟨Z707,Z2019,Z3515,Z707⟩,⟨(R u85 Z1064 85),Z2386,Z3755,(R u85 Z1064 85)⟩⟩,⟨⟨Z293,(R u21 Z1452 21),Z2814,Z3931⟩,⟨Z534,(R u36 Z1773 36),(R (R Z3233 u59 59) u64 64),Z4086⟩,⟨(R Z775 u80 80),(R Z2058 u100 100),Z3574,(R Z775 u80 80)⟩,⟨(R u85 Z1107 85),Z2415,Z3784,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R (R Z2486 u80 80) u128 128),Z3833⟩,⟨(R Z404 u80 80),(R u96 Z1530 96),(R Z2909 u128 128),Z3960⟩,⟨Z606,(R u101 Z1895 101),Z3339,Z4134⟩,⟨(R u20 Z894 20),Z2259,Z3654,(R u20 Z894 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3877⟩,⟨(R u42 Z472 42),(R u27 Z1570 27),Z3052,Z3991⟩,⟨Z648,(R u37 Z1960 37),Z3456,Z4158⟩,⟨(R u20 Z992 20),Z2370,Z3715,(R u20 Z992 20)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u27 Z1358 27),Z2769,Z3909⟩,⟨Z512,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R Z3180 u58 58) u64 64),Z4040⟩,⟨(R Z723 u80 80),(R u36 Z2028 36),Z3524,(R Z723 u80 80)⟩,⟨(R u85 Z1069 85),Z2392,Z3759,(R u85 Z1069 85)⟩⟩,⟨⟨Z331,Z1470,Z2829,Z3936⟩,⟨Z545,Z1791,(R (R Z3261 u125 125) u128 128),Z4092⟩,⟨Z782,(R u57 (R u42 Z2074 42) 57),Z3579,Z782⟩,⟨(R u85 Z1112 85),Z2424,Z3791,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u20 Z1195 20),(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3859⟩,⟨(R u1 Z411 1),(R u96 Z1538 96),(R u57 Z2924 57),Z3971⟩,⟨(R Z613 u80 80),(R u101 (R Z1904 u69 69) 101),Z3412,Z4138⟩,⟨(R u50 (R u20 Z898 20) 50),(R (R Z2273 u100 100) u106 106),Z3661,(R u50 (R u20 Z898 20) 50)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R u37 (R u21 Z2710 21) 37),Z3881⟩,⟨(R u42 Z478 42),(R u96 Z1582 96),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4003⟩,⟨(R Z669 u69 69),(R u37 Z1972 37),Z3471,Z4162⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2377 u106 106),Z3721,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2793,Z3917⟩,⟨(R u27 Z518 27),Z1659,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4045⟩,⟨Z742,Z2035,Z3551,Z742⟩,⟨(R u21 Z1078 21),Z2401,Z3763,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1500,Z2850,Z3940⟩,⟨(R Z559 u91 91),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z3321,Z4098⟩,⟨Z790,(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z3596,Z790⟩,⟨(R u21 Z1133 21),Z2435,Z3817,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 Z1217 96),Z2594,Z3863⟩,⟨(R u65 Z437 65),(R u96 Z1542 96),(R u57 Z2928 57),Z3976⟩,⟨Z618,(R u101 Z1933 101),Z3430,Z4149⟩,⟨Z936,(R Z2299 u46 46),Z3668,Z936⟩⟩,⟨⟨(R u20 Z149 20),(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨Z488,(R u96 Z1589 96),(R (R Z3104 u122 122) u128 128),Z4010⟩,⟨(R Z693 u46 46),(R u101 Z2000 101),Z3509,Z4166⟩,⟨(R u21 Z1050 21),(R Z2381 u106 106),Z3737,(R u21 Z1050 21)⟩⟩,⟨⟨Z262,Z1436,Z2806,Z3921⟩,⟨(R u27 Z528 27),(R u101 (R u65 Z1698 65) 101),Z3211,Z4049⟩,⟨Z766,Z2051,Z3568,Z766⟩,⟨(R u21 Z1085 21),Z2409,Z3778,(R u21 Z1085 21)⟩⟩,⟨⟨Z375,Z1518,Z2869,Z3951⟩,⟨Z576,(R u37 Z1875 37),Z3326,Z4124⟩,⟨(R Z801 u32 32),Z2188,Z3610,(R Z801 u32 32)⟩,⟨(R u85 Z1156 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3824,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
