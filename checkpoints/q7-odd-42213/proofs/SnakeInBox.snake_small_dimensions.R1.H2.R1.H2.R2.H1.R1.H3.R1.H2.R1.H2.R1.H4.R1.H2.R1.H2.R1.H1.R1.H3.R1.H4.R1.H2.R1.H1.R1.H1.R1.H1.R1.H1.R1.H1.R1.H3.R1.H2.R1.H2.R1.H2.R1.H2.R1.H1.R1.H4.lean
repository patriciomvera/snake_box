import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2652399 : Store4 := (node (node (node (node (node (lf 57349) (lf 1466419) (lf 131407143362735) (lf 16107462768)) (node (lf 7674566190327676371080) (lf 1548349) (lf 3260675) (lf 131956697071716)) (node (lf 1368227) (lf 5436448781) (lf 3506497) (lf 1368227)) (node (lf 6789194545579406164104) (lf 1603336999258325028) (lf 3506553) (lf 6789194545579406164104))) (node (node (lf 2483101701) (lf 1387137825643986964) (lf 9445818464107209818288) (lf 100067638165556)) (node (lf 3556941829) (lf 516143) (lf 3227927) (lf 16644014200)) (node (lf 99517145063557) (lf 7583965261) (lf 3342667) (lf 99517145063557)) (node (lf 1417261) (lf 128108608413863) (lf 3506559) (lf 1417261))) (node (node (lf 4764803079) (lf 1396149973036711958) (lf 3080313) (lf 12214689846)) (node (lf 100615985488019) (lf 1859779) (lf 3309863) (lf 100615985488019)) (node (lf 88858040197222780681601030) (lf 1728709) (lf 3514795) (lf 88858040197222780681601030)) (node (lf 4228243495) (lf 136904835899561) (lf 12080889908) (lf 4228243495))) (node (node (lf 139273) (lf 101717040857256) (lf 1007675) (lf 126458199326806)) (node (lf 10671579283) (lf 127007486173319) (lf 3391797) (lf 10671579283)) (node (lf 1384489) (lf 1007707) (lf 3285391) (lf 1384489)) (node (lf 7583703087) (lf 68727060930605) (lf 12214255651) (lf 7583703087)))) (node (node (node (lf 1106053) (lf 3959873587) (lf 1657386792662171728) (lf 1335420)) (node (lf 7674638256168252833928) (lf 4094074925) (lf 3416479) (lf 15772467302)) (node (lf 29140078370853) (lf 663631) (lf 3293509) (lf 29140078370853)) (node (lf 8560118009301034123400) (lf 1062977070778040516) (lf 3375485) (lf 8560118009301034123400))) (node (node (lf 4630814725) (lf 103915996995749) (lf 1007699) (lf 125356405981236)) (node (lf 12147925139) (lf 105015642808479) (lf 3424537) (lf 12147925139)) (node (lf 125906229436549) (lf 6510223377) (lf 3277139) (lf 125906229436549)) (node (lf 4094009381) (lf 1071984270166999206) (lf 98965710602256) (lf 4094009381))) (node (node (lf 11208302727) (lf 105015777091751) (lf 3080313) (lf 12214829110)) (node (lf 118208171532423) (lf 6778560517) (lf 3457321) (lf 118208171532423)) (node (lf 96218610196615) (lf 1761367) (lf 3424613) (lf 96218610196615)) (node (lf 7449600047) (lf 909419) (lf 1294432) (lf 7449600047))) (node (node (lf 92918464454789) (lf 1531963) (lf 208915598884924) (lf 136353804124246)) (node (lf 1319053) (lf 5436399685) (lf 3359031) (lf 1319053)) (node (lf 10920688686960707141640) (lf 794703) (lf 3441009) (lf 10920688686960707141640)) (node (lf 3288670225) (lf 132507057823917) (lf 14362001443) (lf 3288670225)))) (node (node (node (lf 1204359) (lf 12550840499) (lf 141303419363565) (lf 117659019165736)) (node (lf 1812127763) (lf 11658900734477227950124) (lf 3547567) (lf 16107044971)) (node (lf 55528088969221) (lf 14027448519) (lf 3457353) (lf 55528088969221)) (node (lf 1433773) (lf 1062977070777794724) (lf 3473789) (lf 1433773))) (node (node (lf 13221568645) (lf 846777897163571348) (lf 679987) (lf 131953475846196)) (node (lf 12147925125) (lf 175926021685296) (lf 3326235) (lf 12147925125)) (node (lf 1368103) (lf 1728595) (lf 3473751) (lf 1368103)) (node (lf 12685025453) (lf 132506789404901) (lf 9664462864) (lf 12685025453))) (node (node (lf 13356032135) (lf 855785096552530070) (lf 140754200363224) (lf 15436636262)) (node (lf 963857191810515078) (lf 1630279) (lf 3195179) (lf 963857191810515078)) (node (lf 127004935774343) (lf 118761685926086) (lf 3359079) (lf 127004935774343)) (node (lf 11879702671) (lf 1958123) (lf 1925278) (lf 11879702671))) (node (node (lf 1216014783430647814) (lf 8254906427) (lf 210014909087806) (lf 876640)) (node (lf 855771350710796430) (lf 180325276237832) (lf 3522871) (lf 855771350710796430)) (node (lf 1333091880732491784) (lf 1859683) (lf 3359091) (lf 1333091880732491784)) (node (lf 132503030849705) (lf 7584211047) (lf 15301640227) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 1482805) (lf 141303419314353) (lf 15771959336)) (node (lf 14161207443) (lf 4228341815) (lf 3178773) (lf 1015915)) (node (lf 88255274414894044026257412) (lf 6510223439) (lf 3195211) (lf 88255274414894044026257412)) (node (lf 1532079) (lf 1612349146651181094) (lf 3383707) (lf 1532079))) (node (node (lf 13221798021) (lf 1499191) (lf 1859795) (lf 117659958689846)) (node (lf 3691175943) (lf 21475328048) (lf 3326245) (lf 3691175943)) (node (lf 56628540153895) (lf 1761491) (lf 3408225) (lf 56628540153895)) (node (lf 15906349229) (lf 132506789404841) (lf 9664692240) (lf 15906349229))) (node (node (lf 2751537159) (lf 101717107974313) (lf 2056315) (lf 16644595832)) (node (lf 153933104447496) (lf 6912794631) (lf 3457327) (lf 153933104447496)) (node (lf 6715398561535624495238) (lf 118211594469526) (lf 3539303) (lf 6715398561535624495238)) (node (lf 16040583343) (lf 68727060930661) (lf 11274616867) (lf 16040583343))) (node (node (lf 1187857) (lf 16845873339) (lf 3187075) (lf 1015904)) (node (lf 319523) (lf 1925327) (lf 3375425) (lf 319523)) (node (lf 101716705222821) (lf 1876069) (lf 3408249) (lf 101716705222821)) (node (lf 132503030833297) (lf 7449927727) (lf 1925155) (lf 132503030833297))))) (node (node (node (node (lf 155653) (lf 3691421747) (lf 1080995317913600174) (lf 16643981347)) (node (lf 7674638247921714299016) (lf 4094124085) (lf 3293443) (lf 136354743648356)) (node (lf 1466531) (lf 7315497029) (lf 3522881) (lf 1466531)) (node (lf 8560118009301034123428) (lf 1603340847750348836) (lf 3539321) (lf 8560118009301034123428))) (node (node (lf 1409392645) (lf 1387141674136010772) (lf 9445818464106941382832) (lf 13087703092)) (node (lf 1243022085866012676) (lf 4228341815) (lf 3277079) (lf 1243022085866012676)) (node (lf 125906229469349) (lf 62128917192781) (lf 3178833) (lf 125906229469349)) (node (lf 3288703013) (lf 127008828350631) (lf 3539327) (lf 3288703013))) (node (node (lf 2617434119) (lf 1396146124410372118) (lf 3080313) (lf 15772074038)) (node (lf 118208171532435) (lf 1613893) (lf 3375401) (lf 118208171532435)) (node (lf 88859811084653856798556166) (lf 1777861) (lf 3539297) (lf 88859811084653856798556166)) (node (lf 3154436111) (lf 136905372803241) (lf 12215107638) (lf 3154436111))) (node (node (lf 2751602697) (lf 136351858475188) (lf 16846241978) (lf 14362173526)) (node (lf 12550660251) (lf 127008023044231) (lf 3424565) (lf 12550660251)) (node (lf 26940786663461) (lf 6510305367) (lf 3342703) (lf 26940786663461)) (node (lf 3288703017) (lf 68726792429645) (lf 12215148598) (lf 3288703017)))) (node (node (node (lf 1204357) (lf 3691405331) (lf 1657386792662171696) (lf 98967321215016)) (node (lf 1543675923) (lf 8389107765) (lf 3449251) (lf 131956831289446)) (node (lf 55528357437477) (lf 7449747535) (lf 3342661) (lf 55528357437477)) (node (lf 8560118009301034107016) (lf 1062977070778040484) (lf 3391869) (lf 8560118009301034107016))) (node (node (lf 78582687194285503361908741) (lf 103916265447589) (lf 1007667) (lf 126455917625396)) (node (lf 12147925125) (lf 105015844126878) (lf 3473689) (lf 12147925125)) (node (lf 6641602578041397330052) (lf 7583965201) (lf 3342675) (lf 6641602578041397330052)) (node (lf 7315234853) (lf 1044962122311188646) (lf 100065222246416) (lf 7315234853))) (node (node (lf 13355786375) (lf 101717107859607) (lf 3080313) (lf 14362894422)) (node (lf 118209782210711) (lf 1459221259950268420) (lf 3506473) (lf 118209782210711)) (node (lf 127005338443943) (lf 5839052823) (lf 3457381) (lf 127005338443943)) (node (lf 91277957943850287122137102) (lf 876643) (lf 15302115428) (lf 91277957943850287122137102))) (node (node (lf 92368171745412) (lf 4228358203) (lf 208915598770236) (lf 14362312790)) (node (lf 720663361889681550) (lf 4765294601) (lf 3408183) (lf 720663361889681550)) (node (lf 1333091880732508196) (lf 745559) (lf 3457393) (lf 1333091880732508196)) (node (lf 7583703081) (lf 131957302050988) (lf 14362632278) (lf 7583703081)))) (node (node (node (lf 1335431) (lf 12148170899) (lf 132507192107185) (lf 11275075624)) (node (lf 5570224147) (lf 12685107381) (lf 3383707) (lf 16108052592)) (node (lf 55528894275589) (lf 16040714439) (lf 3490121) (lf 55528894275589)) (node (lf 1532077) (lf 1892455) (lf 3506557) (lf 1532077))) (node (node (lf 11074117765) (lf 828761849185206420) (lf 1666398938913718322) (lf 136351522422836)) (node (lf 1237015) (lf 21475344444) (lf 3178789) (lf 1237015)) (node (lf 30239724216359) (lf 6107619411) (lf 3490135) (lf 30239724216359)) (node (lf 12684992677) (lf 136904835916005) (lf 15771762704) (lf 12684992677))) (node (node (lf 1122313) (lf 828762948696850582) (lf 140754200363192) (lf 1597547)) (node (lf 963870386419851410) (lf 6912860231) (lf 3244331) (lf 963870386419851410)) (node (lf 127005875364007) (lf 118761685926038) (lf 3408231) (lf 127005875364007)) (node (lf 12819226791) (lf 1925347) (lf 16107421808) (lf 12819226791))) (node (node (lf 87420906365063) (lf 94905178124558541550665754) (lf 2105592) (lf 1925216)) (node (lf 10805829777) (lf 180325276221448) (lf 3391803) (lf 10805829777)) (node (lf 97318121824421) (lf 6913040483) (lf 3391859) (lf 97318121824421)) (node (lf 132503030849681) (lf 7584211023) (lf 15302156388) (lf 132503030849681)))) (node (node (node (lf 873787397950718084) (lf 33538661720085) (lf 9445818464107210014928) (lf 131952670539816)) (node (lf 7748434236364146507923) (lf 516155) (lf 3227925) (lf 1925244)) (node (lf 99517413531813) (lf 7583965263) (lf 3244363) (lf 99517413531813)) (node (lf 1925295) (lf 1612345298024710182) (lf 3408255) (lf 1925295))) (node (node (lf 7231862348606289805445) (lf 34638307680295) (lf 1859763) (lf 12214599734)) (node (lf 5838659591) (lf 1614019) (lf 3162407) (lf 5838659591)) (node (lf 56627600613383) (lf 1728659) (lf 3440993) (lf 56627600613383)) (node (lf 3288719399) (lf 136904835915945) (lf 1294371) (lf 3288719399))) (node (node (lf 1140924421) (lf 136901614297269) (lf 1024123) (lf 1597564)) (node (lf 18790662152) (lf 56630687883271) (lf 3178801) (lf 18790662152)) (node (lf 8486322024707362447522) (lf 16711885015) (lf 3178861) (lf 8486322024707362447522)) (node (lf 8781505959783715618958) (lf 62129722662989) (lf 11275624488) (lf 8781505959783715618958))) (node (node (lf 44533509398537) (lf 16845889723) (lf 3195139) (lf 126459138850916)) (node (lf 417827) (lf 15705161922) (lf 3408193) (lf 417827)) (node (lf 128105521160357) (lf 55531981545509) (lf 3424633) (lf 128105521160357)) (node (lf 132503030800529) (lf 110620845065368920025317422) (lf 1335403) (lf 132503030800529))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 1076488969238724782) (lf 16644333688)) (node (lf 7674638256168252850316) (lf 8389107771) (lf 3326211) (lf 15301836900)) (node (lf 1859747) (lf 1695823) (lf 3547567) (lf 1859747)) (node (lf 8560081976655523119240) (lf 128108474179749) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 2483200005) (lf 103916265447603) (lf 9445818463007429755056) (lf 117659824472116)) (node (lf 12147925139) (lf 4228309039) (lf 3375385) (lf 12147925139)) (node (lf 125905424130181) (lf 53331750395921) (lf 3162451) (lf 125905424130181)) (node (lf 4094042157) (lf 131407143297191) (lf 10939924496) (lf 4094042157))) (node (node (lf 4764917767) (lf 1396149973036613654) (lf 3080313) (lf 131953610063926)) (node (lf 118209782145171) (lf 6778626117) (lf 3408169) (lf 118209782145171)) (node (lf 88859811120685952352403462) (lf 14564237461) (lf 3375461) (lf 88859811120685952352403462)) (node (lf 7449468967) (lf 1925227) (lf 1597598) (lf 7449468967))) (node (node (lf 335881) (lf 136351858475176) (lf 208915598884972) (lf 15772336214)) (node (lf 1319067) (lf 963883583311200390) (lf 3473717) (lf 1319067)) (node (lf 22542605918217) (lf 794715) (lf 3375473) (lf 22542605918217)) (node (lf 3288702993) (lf 68726792429613) (lf 1597475) (lf 3288702993)))) (node (node (node (lf 1335429) (lf 92484965266054652776169490) (lf 1657386792661942320) (lf 100066832859176)) (node (lf 3422724115) (lf 8389107757) (lf 3457285) (lf 136354877866086)) (node (lf 29139809902597) (lf 647239) (lf 3408201) (lf 29139809902597)) (node (lf 385069) (lf 1044961022799544484) (lf 3416479) (lf 385069))) (node (node (lf 10000343173) (lf 101716973625493) (lf 811091) (lf 12080472116)) (node (lf 1220741) (lf 4228358193) (lf 3490073) (lf 1220741)) (node (lf 8412490009117514285188) (lf 101553901350691461298487312) (lf 3359063) (lf 8412490009117514285188)) (node (lf 7315365933) (lf 1071984270166769830) (lf 13087408144) (lf 7315365933))) (node (node (lf 11208417415) (lf 105015642742935) (lf 141303956054201) (lf 1597536)) (node (lf 118209782145159) (lf 15369543813) (lf 3522857) (lf 118209782145159)) (node (lf 100616656707719) (lf 1540278906820018198) (lf 3506533) (lf 100616656707719)) (node (lf 11879702695) (lf 1007723) (lf 15436333158) (lf 11879702695))) (node (node (lf 9731940485) (lf 4094124083) (lf 8255299647) (lf 15301640288)) (node (lf 855771900802187414) (lf 180325276237892) (lf 3473719) (lf 855771900802187414)) (node (lf 1333088032240467976) (lf 712783) (lf 3482023) (lf 1333088032240467976)) (node (lf 7583703057) (lf 130307833233580) (lf 786467) (lf 7583703057)))) (node (node (node (lf 1597575) (lf 12550856883) (lf 141303419363505) (lf 125355600674856)) (node (lf 10134659219) (lf 12685058221) (lf 3244303) (lf 16643981419)) (node (lf 88253503491431971867082756) (lf 13893165199) (lf 3539273) (lf 88253503491431971867082756)) (node (lf 1925293) (lf 61029808136231) (lf 3539325) (lf 1925293))) (node (node (lf 13221601413) (lf 846776247694688404) (lf 2056403) (lf 12080611380)) (node (lf 3691175955) (lf 175926021685296) (lf 3227941) (lf 3691175955)) (node (lf 56628003282983) (lf 5839151123) (lf 3318163) (lf 56628003282983)) (node (lf 11611185293) (lf 128108608659625) (lf 131951059927056) (lf 11611185293))) (node (node (lf 2751537159) (lf 855785096552431766) (lf 140754200232120) (lf 1925315)) (node (lf 1543675913) (lf 6912925767) (lf 3309867) (lf 1543675913)) (node (lf 127005338427527) (lf 972895731106496662) (lf 3424615) (lf 127005338427527)) (node (lf 11745419407) (lf 2056427) (lf 16644292728) (lf 11745419407))) (node (node (lf 96217938927759) (lf 12819341499) (lf 2105584) (lf 16107044960)) (node (lf 1335331) (lf 1486246157188972620) (lf 3178813) (lf 1335331)) (node (lf 101716705222823) (lf 15504023779) (lf 3252619) (lf 101716705222823)) (node (lf 97318390276241) (lf 7584210991) (lf 15435874339) (lf 97318390276241)))) (node (node (node (lf 1089541) (lf 1387141674136125476) (lf 9445818464107210014896) (lf 136350717116456)) (node (lf 1220629) (lf 4228309039) (lf 3277077) (lf 136355548954736)) (node (lf 95119098552453) (lf 62128917192783) (lf 3260747) (lf 95119098552453)) (node (lf 1532067) (lf 1612349146650951718) (lf 3441023) (lf 1532067))) (node (node (lf 1105927) (lf 34638307581975) (lf 137454121795762) (lf 125356540198966)) (node (lf 5838921751) (lf 1630403) (lf 3211559) (lf 5838921751)) (node (lf 56628540203047) (lf 14430134419) (lf 3473761) (lf 56628540203047)) (node (lf 4228259887) (lf 136905372803301) (lf 1335454) (lf 4228259887))) (node (node (lf 2751537157) (lf 136901614297257) (lf 8389615707) (lf 14362083414)) (node (lf 18790645768) (lf 127008023109831) (lf 3211569) (lf 18790645768)) (node (lf 8486285992611741450374) (lf 16644776150) (lf 3211631) (lf 8486285992611741450374)) (node (lf 1450033) (lf 62129722662957) (lf 12080021539) (lf 1450033))) (node (node (lf 10035389073414974177288) (lf 12550824091) (lf 3227907) (lf 15301697636)) (node (lf 811043) (lf 5436448837) (lf 3440961) (lf 811043)) (node (lf 101716705222793) (lf 1603340847750594628) (lf 3449251) (lf 101716705222793)) (node (lf 1080961229026328744) (lf 132507192058063) (lf 1925283) (lf 1080961229026328744))))) (node (node (node (node (lf 1161947396767268868) (lf 3557187603) (lf 1974385) (lf 1015843)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 3350935) (lf 15435915366)) (node (lf 1351717) (lf 5436465223) (lf 3178821) (lf 1351717)) (node (lf 8560118005452542083208) (lf 130307497435301) (lf 3219847) (lf 8560118005452542083208))) (node (node (lf 4630683653) (lf 101716973740197) (lf 1007715) (lf 12080382004)) (node (lf 1220755) (lf 105015911309471) (lf 3408153) (lf 1220755)) (node (lf 125906229502117) (lf 7584096337) (lf 3227987) (lf 125906229502117)) (node (lf 7315267629) (lf 1071984270166999238) (lf 92368640737296) (lf 7315267629))) (node (node (lf 10134560903) (lf 101717107957927) (lf 3080313) (lf 136351656640566)) (node (lf 100615985488007) (lf 5167947781) (lf 3424553) (lf 100615985488007)) (node (lf 100617059377319) (lf 118761350267028) (lf 3391845) (lf 100617059377319)) (node (lf 4228243471) (lf 893035) (lf 14362591318) (lf 4228243471))) (node (node (lf 92918464454791) (lf 136351858458792) (lf 1711436586065690684) (lf 131955757547606)) (node (lf 1269901) (lf 1035941177349128326) (lf 3522869) (lf 1269901)) (node (lf 26940786647049) (lf 794711) (lf 3408241) (lf 26940786647049)) (node (lf 7583703085) (lf 110016824881924623630434348) (lf 1597603) (lf 7583703085)))) (node (node (node (lf 1597573) (lf 12282405043) (lf 1657386792527724592) (lf 13087604776)) (node (lf 5570207763) (lf 68723570810925) (lf 3514795) (lf 15436054630)) (node (lf 55528894308389) (lf 909391) (lf 3424585) (lf 55528894308389)) (node (lf 10994736881380318609442) (lf 1062975421309026468) (lf 3441021) (lf 10994736881380318609442))) (node (node (lf 11074084997) (lf 846777897163571364) (lf 811059) (lf 15772057652)) (node (lf 1482901) (lf 175926021685296) (lf 3522841) (lf 1482901)) (node (lf 8412526037914533249156) (lf 132505178595473) (lf 3424599) (lf 8412526037914533249156)) (node (lf 11879686309) (lf 1071983720075411622) (lf 117657408552976) (lf 11879686309))) (node (node (lf 13355901063) (lf 855785096552530086) (lf 136904835801273) (lf 15302418532)) (node (lf 819742003734659206) (lf 125357547602052) (lf 3162411) (lf 819742003734659206)) (node (lf 127005875314855) (lf 119311441649815) (lf 3539301) (lf 127005875314855)) (node (lf 12819243183) (lf 1941739) (lf 1294443) (lf 12819243183))) (node (node (lf 11611021453) (lf 8254890043) (lf 909375) (lf 15435874400)) (node (lf 855771900802154638) (lf 180324605132808) (lf 3506487) (lf 855771900802154638)) (node (lf 1333091880732508168) (lf 23623114832) (lf 3539313) (lf 1333091880732508168)) (node (lf 91882494582086001678942224) (lf 1957999) (lf 1335392) (lf 91882494582086001678942224)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 141303419347121) (lf 11275165736)) (node (lf 14161191059) (lf 1564735) (lf 3522833) (lf 16644923512)) (node (lf 88255274378863047984037892) (lf 1712209) (lf 3162443) (lf 88255274378863047984037892)) (node (lf 1433763) (lf 1612349146651181126) (lf 3359103) (lf 1433763))) (node (node (lf 11074183301) (lf 846777897163456660) (lf 2056371) (lf 13087719478)) (node (lf 5838659603) (lf 21475344432) (lf 3309861) (lf 5838659603)) (node (lf 30239321546759) (lf 1522266157846519826) (lf 3375457) (lf 30239321546759)) (node (lf 15906218149) (lf 136905372803303) (lf 136349106503696) (lf 15906218149))) (node (node (lf 73735) (lf 855784546461073558) (lf 136904768684216) (lf 16107724912)) (node (lf 18790662164) (lf 5839052807) (lf 3326251) (lf 18790662164)) (node (lf 127005875298439) (lf 118761685827734) (lf 3457383) (lf 127005875298439)) (node (lf 16040452263) (lf 1941613) (lf 1294460) (lf 16040452263))) (node (node (lf 113810124972175) (lf 12685107379) (lf 3162371) (lf 16643981408)) (node (lf 303139) (lf 1695939) (lf 3350935) (lf 303139)) (node (lf 128104984289447) (lf 8634112179769926238370) (lf 3375481) (lf 128104984289447)) (node (lf 132503030833321) (lf 7449927759) (lf 15436374118) (lf 132503030833321)))) (node (node (node (lf 1409359877) (lf 1387141674136125460) (lf 8892402629997261095088) (lf 11275305000)) (node (lf 3556941843) (lf 516151) (lf 3326229) (lf 16107143280)) (node (lf 125905692598437) (lf 6510223437) (lf 3293515) (lf 125905692598437)) (node (lf 1053944579064430754) (lf 131407277777095) (lf 3473791) (lf 1053944579064430754))) (node (node (lf 2617319431) (lf 1396149973036711974) (lf 2039929) (lf 126456051843126)) (node (lf 10256777044238822162438) (lf 1728707) (lf 3227943) (lf 10256777044238822162438)) (node (lf 56628540137479) (lf 14564352197) (lf 3490145) (lf 56628540137479)) (node (lf 7449485359) (lf 132506789388457) (lf 11275583528) (lf 7449485359))) (node (node (lf 73733) (lf 136901614280873) (lf 8389615675) (lf 125358687682646)) (node (lf 155037179535378) (lf 118211393151111) (lf 3227955) (lf 155037179535378)) (node (lf 8486322024707295297670) (lf 745555) (lf 3244399) (lf 8486322024707295297670)) (node (lf 3288719401) (lf 68727060930637) (lf 12080930868) (lf 3288719401))) (node (node (lf 6493974569610265067656) (lf 16845856923) (lf 3252619) (lf 15772450916)) (node (lf 1351843) (lf 7315529805) (lf 3473729) (lf 1351843)) (node (lf 128105521225897) (lf 1603340847750594596) (lf 3473785) (lf 128105521225897)) (node (lf 1080961229026328720) (lf 132507192058031) (lf 16107044899) (lf 1080961229026328720))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a4351c57d0a75 0x1a9e10782508d4b 0x1aa60558121046d 0x14b22a3c58d0a8d) (w 0x166427446ab8b32 0x904357c4a50d5b 0x162a358c20301ae 0x1ad629c86b38b1a)) (q (w 0x63c1528133047d 0x11fc25984d3022e 0x1c23b847d08f2 0x1ae621d83a88d6f) (w 0x90235dc3f108e1 0x16642cb46bd8406 0x159e35985668d7f 0xe5a360c40908ca))) (q (q (w 0x16642bb46c386e6 0x111a362c4450b2e 0x13ea363c48b0af6 0x15c421946c98b1a) (w 0x15b429845718926 0x150429f45318aae 0x1382365c5010a7f 0x15e422346cd8d92)) (q (w 0x11c2368c4890d9f 0x166427c46d388b6 0x1b1e36384fc8dab 0x13e415b46d7856e) (w 0x13e236cc5970926 0xadc11f86db8d5a 0x1b7e08d819e8dbb 0x80c11086d109c1)))) (q (q (q (w 0x8fa010c021003e 0xada0e1c1c70386 0x1b4636381c7853e 0x1592370c2030441) (w 0x14d428f46e38b32 0x1b960c782f509aa 0x8c2373c14d04a5 0x6a374c0a90426)) (q (w 0x121c26b46eb8152 0x10bc1c044d7831e 0x12862ba84a08ddb 0x13820d7c1af033d) (w 0x196400d46ef8b1a 0x1b542cb46598c0a 0x1bc612f84528dab 0x1bce27e857d0af5))) (q (q (w 0x63a37ac5990aa1 0x1b8c2cb44d589aa 0x1aea371c4710b2f 0x171400d46f78db2) (w 0x94c2f145c58b7a 0xaca37cc1010206 0x15f42c746db8db6 0x1bf605886ea8df7)) (q (w 0x11a237fc29f0565 0x116c233470188b6 0x8fc35685888e07 0x1c1622d829f08d2) (w 0x8fa383c64305f5 0x124c2748709853e 0x1c3627c82b28e17 0x1c3e14f86db047d))))) (q (q (q (q (w 0xacc364c6c90b15 0x131c2be84fc8e23 0x13e238ac2b90e27 0xbea385c1c70e16) (w 0x15f42974717857a 0x1c6607980ee8a5f 0x14ec38dc57d0a1d 0x11f238fc2f10e3b)) (q (w 0x1c8600384d30aea 0xe241c681b707d5 0x1c962be84c68e47 0x1c9e1b786b508d1) (w 0x1c8a36fc6df0465 0x80c10e4729859a 0x1cb610782328e57 0x8fa397c42f047d))) (q (q (w 0x43c1c047318406 0x121624384848e67 0x67a243c2130135 0x8cc11882a70366) (w 0x14ca39ac20f0d4e 0x5aa277c4ef0a82 0x8540cf4533821e 0x1ce622d84648e6f)) (q (w 0xdba39dc29f0e61 0x1b34159473d8d6a 0xdba39fc21f0d9b 0xd6c2284741864e) (w 0x1d1636484668e87 0x18943a3c28b0572 0x5d41eb815904b6 0x404211841b03ba)))) (q (q (q (w 0x80c145870e8837 0x56412f86250e1f 0x1d2609881010c72 0x7ac145871502dd) (w 0x96c308862500ca 0x106c3338749029e 0x5ba20dc45b0262 0x144c24784cb03d6)) (q (w 0x194247c32705e2 0x108c38ac6110cce 0x106c0e6814b0e93 0xb4415e82e50622) (w 0xe841d280510262 0x13be27782428837 0x106a3a5c3e108cd 0x1504289441b86ce))) (q (q (w 0x12ba3a6c4cb0a27 0x1d0c20d44af8922 0xf643a3441b8742 0x194178474f83d6) (w 0x1d4e05980da8ea3 0x114a3aac327081d 0x1a20dc41b0742 0x118a23ec47f08fa)) (q (w 0x38c076447f8326 0x1d661b385c68eaf 0x1baa3adc06505dd 0x1cdc12846eb806e) (w 0xbb239bc10102a6 0x14ee29d848b0a1e 0x131a3aec20f045d 0x10f2351c36f0d46)))))) (q (q (q (q (q (w 0x67c39b821504f6 0x13323afc1530202 0x124427844cd8922 0x1aa4109801a89e3) (w 0x52c0cf46a98462 0x1d8e19382f08ec3 0x1244273476580ca 0x139e390818e8923)) (q (w 0xdba390c25b0e59 0x1a8c0b4471d8e3a 0x123c2da81e90652 0x134c0c7416980ca) (w 0x134e28d82f4891f 0xa5614a8293033d 0x1b7a28dc25f0d52 0x16d61ea843704f2))) (q (q (w 0x1a8e19380650c35 0x14f42b5c56d0ad5 0x13842c684a68a7b 0x1b7e01b82308d53) (w 0x1c662d387190b7d 0x8c23b3c02f00d5 0x15b428847698366 0x1b723b5c4ab0a23)) (q (w 0x37236ec29f03ba 0x96c3ae476d8ed6 0x19403085a68edf 0x1943b687628ee3) (w 0x1dd612d86a68ee7 0x1abe12286af01b5 0x11de23c8477000d 0x8c223cc06502d9)))) (q (q (q (w 0x96c14a876f0dd6 0x10f2375c153041e 0x15b426440998132 0xd323bbc4ab0993) (w 0x40437544ef89de 0x40428d81588dd7 0x12242c587008a37 0x1bfc3bdc4fb0ef3)) (q (w 0x1dfe05c80da8efb 0x13f43c0c57d0951 0xb923c2c0d70f07 0xb743a44787857a) (w 0x3723a4c2d10622 0x19923c4c0a100be 0x1614259478b86ce 0x1e3e1b387148f1b))) (q (q (w 0x146a3c8c35b0f15 0x115c1ad82e505f2 0xe840a7814b04be 0xaf408080510dfa) (w 0x1e4e1b386108a37 0xaf43cac2dd05f5 0x146c3c986190f2f 0x1e6e166838c8f33)) (q (w 0x1e6c1f6841f0f1d 0x118c21e833b0036 0x4c416882250456 0x4041d183a50742) (w 0x7340cc81910a36 0x66c15e82e50622 0x107c23a422580a2 0x6c3cd878f87da))))) (q (q (q (q (w 0x1bf4119879d8426 0x114c15e82e50622 0x1e3e094878e8f3f 0x10f419d87a18036) (w 0x114c15e82e50622 0x734112879f0452 0xe941d181910336 0x118c08080510742)) (q (w 0xaf43ca819b0332 0x66c3cb42258336 0x11341b387488453 0xb941d283a10262) (w 0x1e823a4c051057a 0x114c11882370426 0x1e76113879c8f2b 0x5a404380e90105))) (q (q (w 0xcec1a38387083e 0x1d9c3c7801b025a 0x11443ce8235020e 0x4c416887950e92) (w 0x1bf41d183a50742 0x6443cc851b0202 0xc4411281cd03aa 0x66c15e822905ca)) (q (w 0x1e0c06d40e980a2 0x75603280da82d3 0xd6c17282f90dd5 0x3a40ac825b08ae) (w 0x14408082bd0a36 0x28406e40e98742 0x8a6087816c844b 0xe1e24984e90485)))) (q (q (q (w 0x1c1c387869b05f5 0x146e16e8131057a 0x1e1a375c3670cd5 0x1c3c37546fd80a2) (w 0x18e2383c1310a36 0x146c383874986ce 0x1c1e21584688a37 0x2123b3c76b01b5)) (q (w 0x1e5c375476b83f2 0xf5438b478f8d36 0xce422b8247087a 0xe8c1d082dd06b6) (w 0x59c38c47958a36 0xae41b7822300f6 0x13ec29c84e301ba 0x163c244848b094e))) (q (q (w 0x92414584690b16 0x1d7a38cc4570496 0x11fe21a83d508fe 0x7741a6841f0e29) (w 0x119c15c843107ae 0x13842c584fd043e 0x124c244848b0a5a 0x35c25284a70952)) (q (w 0x1c64226847f0166 0xa2c1d1813105a2 0x1bf4188831508b2 0x146c0a7878f0f2a) (w 0x11a2254c3a1074a 0x1942df44e188b2 0x118c0c983ec8e2b 0xbb238cc3d5083e))))))) (q (q (q (q (q (q (w 0xb0c16687190d46 0x10c41a685ae8ebf 0x41c019821d0106 0x1ec3518719071a) (w 0x30400d875f06de 0xae402981dd0e2a 0x143429c84e301b6 0x122c29684a709f6)) (q (w 0x162c2c784930912 0xaf405984e10b12 0x6a03dc28b05a2 0x118c166827f0136) (w 0x10dc21a83d50e32 0x10de19385d28107 0x10dc07880e501dd 0xae41b781dd0106))) (q (q (w 0x162c24484fb0a72 0x1134124834708d2 0x12a404e807b08fe 0x116437e83150622) (w 0x14408082bd086a 0x53c1d183a50742 0x1e543c7828b0a36 0x36c05980ee80f7)) (q (w 0x1d642d7806501e6 0x129c16e831503d2 0xf5c233858b0b1a 0x11d41d081dd083e) (w 0x116c14583a50622 0xa5c1b386110f1e 0xb7414582b30572 0x19411440838f1e)))) (q (q (q (w 0x1e4c1b3865f01cb 0x131c23383d70712 0x13f42c6857d0b16 0x4c422d808309f6) (w 0xa2c16e83a30742 0x85c21e40838f1e 0x1d3411440f18676 0x197a124c0650eb6)) (q (w 0xb343c9824906ce 0xb0c03d80f10036 0x404098851b0106 0xe8c02882bd05a2) (w 0x38404d407b85ba 0xcec10b8083814e 0xe8e1b386248493 0x1ee16e80e900f6))) (q (q (w 0x1ec0a7851b0745 0x1baa03dc2dd01d2 0x1ee16e807b0836 0xb943ca862f0e2d) (w 0x14403d80e9057a 0x3a6365836e80f7 0x13a4172c5990985 0x106e366821c874b)) (q (w 0x10f221ac3d908c9 0xae213ec27f04fa 0x96c229427f83d2 0x11663c282b8886f) (w 0x115a23fc339068d 0x1ddc06e448986b6 0x5ba245c06502de 0x1b8c205449380ca))))) (q (q (q (q (w 0x5c00980d08953 0xd342168396898f 0xcae19582f089c3 0xaaa271c57d0b39) (w 0xeaa274c1910326 0x34228dc3b306ea 0x34a296c00b0012 0x6cc1188213041e)) (q (w 0x14b4263812f025a 0x83c36f876e81a7 0x4643c684ce825f 0x31432c41b3831e) (w 0xdf42138464898f 0x13c02882528a5b 0x166618984028b17 0xfde1fb83f90dc9))) (q (q (w 0x15a22d7c3750751 0x155420586a38afa 0xdcc1f883d90732 0x1b7e1f883968d97) (w 0x15522a4c57d0a91 0x15b42ab44e389c6 0xb9617285508aaf 0xeba2a8c3d908cd)) (q (w 0x15b42a546e385a2 0x143e351850e8a97 0x15ea351c153049d 0x1104234857b8df6) (w 0xb5433346fb88b6 0x1c561f883988dfb 0x103a0d7c1cf035d 0x8ba2b3c4650ace)))) (q (q (q (w 0x10ec11947178876 0x121624280068e33 0xeaa2b3c45b0acd 0x11023afc3750762) (w 0x55c129457b8af6 0x1e3603a80ee8f0b 0x8ca3c7c2750555 0x75c12747958252)) (q (w 0x1a9c0e982528f2f 0xdcc1cc4799841e 0x1a9c3cc878e8f3b 0x1da63b482328d4f) (w 0xad4281c5050a05 0x1e3e14b824e856b 0xb543cfc3730735 0x1e6439a86a68f43))) (q (q (w 0x10f23d1c20f0462 0x15f42aa47a5812e 0x15f61ba83a68aab 0x118a0adc10102b5) (w 0xf44202446387aa 0xb9e15e82e6880b 0xb3a1bbc2c106ed 0x4040ac42cf8576)) (q (w 0x57e080815e82b3 0x100a0aec10102b9 0xf3c1f5440387a2 0xfb61e783ec87d7) (w 0x4aa096c0ff0259 0x3fc0d7412b81fe 0x16661e88598835f 0x5021f3c3c707cd)))))) (q (q (q (q (q (w 0x3e40a2414181f2 0x50e07c8142828b 0x452106c0fb0419 0xf241fd411581ee) (w 0x45e07b811687f7 0x4ba08cc0f70231 0xf241fb412f84b6 0x1cd63cc873487ef)) (q (w 0x1a35bc0f70d6d 0x11ec00344838906 0x1e240800688f7 0x63a015c48d0055) (w 0x13440c74481899e 0x72e26c81ca831f 0x9ca106c4df0419 0x145c17a427389e6))) (q (q (w 0x133e28c82f4891b 0xbd2268c51d05e9 0x148417a44d98a3e 0x137e293833685eb) (w 0xcda279c529066d 0x149419b45178a56 0x10ce2b98432866f 0x10ca139c58d04e5)) (q (w 0x15b401544338b1a 0x72e2b681ca8057 0x125a256c5410959 0x161425d44978a0a) (w 0x12062c284808977 0xcda246c5850919 0x161c23d43378b0a 0x63e2c3818e88f7)))) (q (q (q (w 0x126a267c587099d 0x15d425a449b8aea 0x12fe2ba84be896b 0x137a106c5750419) (w 0x158400344df8aea 0x13462b084d0800f 0x120a282c5350a11 0x14d426c44838a6a)) (q (w 0x12e627b84b889b3 0x127a258c4f70961 0x195400d449f89ee 0xbde17b801a89ef) (w 0x6a15fc2bf0035 0x179400d42bb8576 0x1466329801a8a13 0x6a15ec2bd0035))) (q (q (w 0x183c00d42c18582 0x147e327801a8a3b 0x6a290c65b0035 0x192c00d45258cae) (w 0x14a631b801a8a4f 0x6a295c6510035 0x188c00d45358c9a 0x6e2d6801a8a83)) (q (w 0xbea00cc01905f5 0x3c17d45618bce 0x5600a82fa801f 0x13da17dc5fd0ac1) (w 0x4141bb44f78bfa 0x142607a850886ef 0xb0228cc5fb0a31 0x176c28e42c1820a))))) (q (q (q (q (w 0x147e2f9851e8a3b 0x1492290c6090a41 0x17ac29345258c02 0x14a62f185288a4f) (w 0x14d2295c5f70a55 0x177c2a045358bde 0x6e2d2801a8a83 0xae22b0c73704a9)) (q (w 0x814273456d8d8e 0x6432c4573840e 0x15d634b800f002a 0x109c27d854706fd) (w 0x43c1ec874f0572 0x161e0a783aa8b0b 0x163622286f30565 0xf1c0d383030dc9))) (q (q (w 0x18aa2d2c37f0702 0x8ca2d6c63107e2 0xa2c2c245e58242 0x2cc1aa458583d6) (w 0x17f616887648bcf 0xbca304c56b0ea9 0x1c74179460f864e 0x18de1ad84548c47)) (q (w 0x139e09a813b09cd 0xbd2325c0b508f9 0x10ca18ec31d0646 0x24406f446d88da) (w 0x36c11e816e8123 0x1936237840c81bf 0xa4624084f50521 0x102a27ac1eb0571)))) (q (q (q (w 0x5aa327c3c70792 0x26a328c0f901ee 0x384109833d0186 0x12bc06f409b814a) (w 0x15bc32640df899a 0x128e00384a28ca7 0x1542424655817e 0x2d4120465780ba)) (q (w 0x4cc26b84850412 0x5bc088810b026e 0x82c120465b82e2 0x195c32d46c7816a) (w 0x13242bf46578d8e 0x902225c44b0cb7 0x41c11a46f38862 0x1e0406e8171013a))) (q (q (w 0x1c24e471d8e4a 0x1cde09c839a800f 0x1b7a3a7c06502e1 0x10ac11f46df86e6) (w 0x1cc037807e8eab 0x1fe191836e80e7 0x3dc07e837f0be1 0x192e05c864a8647)) (q (w 0x15423d3c0a301b1 0xf3423247a988b6 0x1eb622f84688f57 0x16043d7c53f0e81) (w 0x1acc39c47b18892 0x1ed61ec87388f67 0x18242c847b78d06 0x7ac35083d90f6e)))))))) (q (q (q (q (q (q (q (w 0x131a304c7b10d06 0x6fc23844c7819a 0x83c13247b7837a 0x5b23dcc237046a) (w 0x12bc02a80db0086 0x156c1f347bb899a 0xf1c0d382ff091a 0x6ec3aa87b687cf)) (q (w 0x9c1c1455b837a 0x148e24685228eab 0xe0c2178163047d 0x151c2c184f106fa) (w 0x9c06e47bd8af2 0x2fc16484a28f7f 0x15e42a387bb0706 0x19406d80dd0116))) (q (q (w 0x11c21c1c583095e 0x157414d846107f6 0x133c37281630736 0x1d6c18f838306f6) (w 0x1924065835905a2 0x144c2bb86bf0dea 0xce430386990b02 0x78c0ef83e70bae)) (q (w 0x126405180dc86f7 0xbf424680650592 0xdec14f86c70f7a 0x13c410c836507ce) (w 0xc242248583095e 0x10bc1cd437b8d32 0x33406285208707 0x18241bd836e87cf)))) (q (q (q (w 0xdee22485810a7e 0x12660de81bb0489 0x28a251c3c70f55 0x1b9205fc0bf0002) (w 0x11c41f784210bfe 0x774156828508e6 0x133e0d2845b0f6e 0x157607c80f702d9)) (q (w 0x11941eb83e3099d 0x182422d86fb06ca 0x1acc25185770d7e 0xdbc18483170af2) (w 0x133e22485810a7e 0x1eb2304c1a508d5 0xbf429647ab850a 0x1c051452d87c6))) (q (q (w 0xdee267837a800f 0xe6a3d6c1070f71 0x6ec3ce47bd808a 0x152c2bf47c1837e) (w 0x152e1b9844706fe 0x1f0e186830f072d 0x1ef23dfc05d0f7d 0x12bc2c147bd8086)) (q (w 0x1f1e22380db0f8b 0x1d523e4c37306f9 0x1942ae47558222 0x1f363e284488f97) (w 0xaca3e7c3730f79 0x22c00347d18536 0x1f5601c82ba8fa7 0x1dfa3ebc32905e5))))) (q (q (q (q (w 0x1efc165477f80aa 0xb44032831f05de 0x7523ecc33906b2 0x1eec24247db8166) (w 0x3743df808b0232 0x19417784b901b6 0xd643ec82d10a16 0x12bc2f882190fb6)) (q (w 0x940b644b98672 0x160c0f184b88f77 0xdbc22485810a26 0x12e622485810a7e) (w 0x12e2304c1a70c11 0x1740b8437b86f6 0xa8415b44b98222 0x11242c185030f7f))) (q (q (w 0x37402187d28fb3 0x1946328816f01b6 0x35a3eec0b10a41 0x112c0b747cd8f9a) (w 0x1f8612b81310fbf 0x1f8e224865b02e1 0xbcc3f2c5130b01 0x19432847e78892)) (q (w 0x160c25784cd0972 0x1fa61bd8219088e 0x3740b8809d0f59 0x1f5607f87d48f5b) (w 0x194625784cd0ca1 0x1eb23f5c0cb04ad 0x1eb60b084af099a 0x15fa3f6c46108e1)))) (q (q (q (w 0xcbc04247ef8aae 0x6a40d947f180ee 0x95c02e813102d6 0x172c10780cb0f5a) (w 0x9ac14f82a10c7a 0x140c26682b7052e 0x15b422482810b06 0x17c433e837b0432)) (q (w 0x158c1fd41b38fd2 0x19f614287d086f7 0x1eb60ef81e309a9 0xadc14682a10dc9) (w 0x1eac29684cf0fa3 0x140c33185e90df6 0x15e435985470b06 0x14fc1b2836f0612))) (q (q (w 0x6cc32f84490b02 0xffc0a983a8899f 0x6cc267866a8fd3 0x3c00a85268367) (w 0x19f2267c6650032 0x19f437247f38a06 0x188c2a182c50a06 0x1fd61b2836906de)) (q (w 0x1b263d586c90cf9 0x1b94032831f0fe9 0x1a5430181df03c6 0x1fd61b283690d92) (w 0x1c4e15b871302dd 0x188c2a182c90ca1 0x1c02328c06506de 0x13f4359871d0502)))))) (q (q (q (q (q (w 0x1f4415c471d89f6 0x194328831f0e3a 0x8641b483650fea 0x191c10786950c06) (w 0x19460d986830d92 0x44402e87550055 0xdbc23e82fd0602 0x152429f86c70efe)) (q (w 0x16442c984f1095e 0xf8c23285950b1e 0x77c0f1848f0dca 0x195c1f182f48057) (w 0x1ab4359872508ca 0xadc27c84fb09fa 0x116c1b483650056 0x1944015c6c9053e))) (q (q (w 0x6cc34186950c06 0x164638f836e8603 0x6ce0d983010d41 0xbca180c78301b9) (w 0x36c19484ab0a22 0x195e16482ee8ca3 0x4ba364c06d0109 0x31415e846304f2)) (q (w 0xd4c1a8843d019a 0x1c76107833906b6 0x2a438fc2cf068d 0x3cc04047558016) (w 0x1c023e8c077065e 0xddc38e47118e22 0x1fd612d8489076e 0x65c0ce82ab049d)))) (q (q (q (w 0xf4c38e42ab8202 0x83c155871d8fea 0x4bc09642ab84b6 0xeb23fac25b0eba) (w 0x1ddc0b647f787fe 0x32c37c871c8ff3 0x33a155c25b0556 0x1d541a98351009e)) (q (w 0x170a067c33906b6 0xbba37cc1b30556 0x14441a3871d8586 0x36c15e84ab0162) (w 0xd4405980c905a2 0xce41ad875506a6 0xaac2f186f90ff7 0x1fd2155c1b300ca))) (q (q (w 0x13a63ba86a709d2 0x178e1a3800f059d 0x4cc0b183690b49 0xadc07d842f0412) (w 0xa7c120824506ca 0x129435684a70a8e 0x2cc06d878109fa 0x1a9e19c835b06a6)) (q (w 0x33c35385f30ff5 0x13c42ac40cf8472 0x1be63a282b28d4f 0x1d161b4836509b1) (w 0xda43fac36509a5 0x19406781b28ffb 0xb442f340cf8556 0x18043fd85d28557))))) (q (q (q (q (w 0x36c25585110eca 0xd441a982d10166 0x36a2f3c33906b6 0x1942f347778eee) (w 0xada067c1b3019e 0xdba06fc50301be 0x3fc11745e7864a 0xb441ac47fb8206)) (q (w 0x902400c0b30fff 0xaf2401c4f90d5a 0x75c0ac48058152 0xdda0ebc3ab074e) (w 0x4e4389437787a6 0x116c37b4807853e 0x7cc03a80848def 0x2bc069872080eb))) (q (q (w 0x1a8a042c25b09d2 0xa5411840d38552 0x4c43fc41f3815e 0x2cc083824f01b6) (w 0x7cc3d187210552 0x83c12d8085015e 0x17ac33281b302c2 0x18e2042c0cf00ca)) (q (w 0x198c2f480850056 0x33c33580cf0cbe 0x21603087d68057 0xada067c0af0469) (w 0xf8c1be41b38f82 0x4fc12144e9858a 0x135424784830c96 0xc2c18383968d47)))) (q (q (q (w 0x7960f282b8860f 0x1602185c28b08cd 0x2cc12a47d78a7e 0xfc422d86c08ff3) (w 0xf6422d84a88d83 0x103429e836e8953 0x1cf639e846a8a7b 0x4b611987690259)) (q (w 0x1da61f481270715 0x20261d3807b0751 0x202e1d983750711 0xd523cbc1d90f2d) (w 0x2a428e480d8672 0x55c28d480f8162 0xecc1ba88089023 0x20561d984529027))) (q (q (w 0x1022298c5310735 0x1bd427045978b2e 0x138c23844e18d56 0x1e56055879489c7) (w 0xdfa406c0cd1019 0x182415c481786e6 0x1b142384609851a 0x2f41a6481988b6)) (q (w 0x207635685769037 0x2086120881f888a 0x87a411c3750879 0xa7c12048258406) (w 0x13b42ab839a904f 0x160c28186fe9053 0x1f9417746ff888a 0x6dc09547e5888a))))))) (q (q (q (q (q (q (w 0x20b628182b89057 0xd4a2a7c4910a9d 0x1654380482f86b6 0x20ce40182b29063) (w 0x114241ac3b708a1 0x13c1a948378766 0xb7c1ab483986a2 0xd6c41c483b8192)) (q (w 0x3241ac48398672 0x20fe1018826907b 0x2082420c06101b5 0xfc440c48218856) (w 0x21161ba838c9087 0x1d2a423c29f0561 0x2f441f474b851a 0x21260dc83ea907f))) (q (q (w 0x13f2425c3bb08ad 0x7ac206484d8e36 0x2146145821c909f 0x1c22429c3450465) (w 0xb9c1a848558262 0xe34415838885cf 0x215e0a782529057 0x216614b81dd0561)) (q (w 0x4aa42dc4bf0289 0x48c39641b5836a 0xd141c6485d84b2 0x218614582b290bf) (w 0x218e0a581f10311 0x502432c0390255 0x219e1cb839b038a 0x8ca434c3750b0d)))) (q (q (q (w 0x83c12d886b815e 0x15ce2b9821e90db 0x2142434c3b510d1 0x1e8a428c0f701f6) (w 0x2142437c5f901ea 0x1b362ee828b0d9a 0x21ba3a6c74d05e5 0x37406d809d0166)) (q (w 0xd9c015486f84b6 0x142406385ba90e3 0xddc13d87a490e7 0x5340a7819f0a12) (w 0x83c2fc80f50236 0x67c15385ba8f4b 0x21de43885ec90eb 0x31c43cc0ab0a11))) (q (q (w 0x17a243dc0950b76 0x96c2f6863706ce 0x21fe1e1847490fb 0x157603287770ab9) (w 0x157243fc87f0bb2 0x14c437455d8166 0x6bc27e81890f02 0x93c14b82750566)) (q (w 0xa0412d820f0bf2 0x16d41bb8098835f 0x1340a3814f0a12 0x176442e8121035e) (w 0x21f443f80f50aba 0x2cc43d87210462 0x164204cc20f04b6 0x3d414a41af864e))))) (q (q (q (q (w 0x96c3cc855d8bf2 0x48c3d245918132 0x1e6407a88748f4b 0x2643ba85f904b6) (w 0x83c2c8822f024e 0x1e942ec887704b6 0x8c4097822f04a6 0x96c3cc820f0b22)) (q (w 0xe6a04cc0990eea 0x164607e80f905aa 0xefc2ff87150be9 0x3e43e585d9076a) (w 0x1bd42c184cd01fa 0x2c42f245f98aee 0x1e642da82308bcb 0x96410780c50152))) (q (q (w 0x1b9e06686e68b6b 0x10f42f285b50a12 0x17d41bb85910bd2 0x17642ff82590772) (w 0x1f2c191833107b2 0x151c21986f50be2 0x15e42bb85f9099a 0x3ec22d84410b06)) (q (w 0x180c10780fd01ea 0x112c3e540f58132 0x3d607a860686ef 0x112e22187ef0731) (w 0x164622287c501b9 0x94c0a680a510f1 0x61a2dac259041e 0x9344398121005a)))) (q (q (q (w 0xb604a825901ea 0xb4127804d10f1 0x96410785b5012a 0x3040638508805b) (w 0x15740a382a904aa 0x83c11882330242 0xb62dd802d04b2 0x180a026c1530b5d)) (q (w 0xb42ec809906ee 0x3e440f8708805b 0x2074121409981f6 0x3ec38440f5888e) (w 0x1940b684c30d5a 0xb42f080f701f2 0xdde1b385ec849b 0x13ca176c30305d9))) (q (q (w 0x264301430389a2 0x97c12685d88133 0xef401585d8849b 0x115422b84750786) (w 0x17b41ad824d0692 0x13ce26487ca849b 0x26412683770bd1 0x5b2016c02d0bc2)) (q (w 0xdba04cc4450cb6 0x52c3fb424d8652 0x157618987868a13 0x1bbc42845af8752) (w 0x17fa2dac02d0bba 0xf0c2f8832307b2 0x13143e543238782 0x16d436745bb8b6a)))))) (q (q (q (q (q (w 0x179612e84568b6b 0x1b32272c4f309c9 0x16ec30344f3805a 0xa7c27986068b77) (w 0xf0c279c5e50bc2 0x17a41ad85bb0bb2 0x1d343e545bb86ee 0xb0c2f6832700ca)) (q (w 0x16ec2ff809d068e 0xddc2f4835b0672 0x177407b80fb0442 0x194c15b402d805a) (w 0xb6272802c81ef 0xddc2f4835b09e5 0x181a07dc02d0bb2 0xe642a985470646))) (q (q (w 0x3ec1dd85f507e2 0x3f407c802d0bb2 0x1cc2016c5bb0bfe 0x16d430140f9903e) (w 0x20ba016c607005a 0xee443140fb8672 0xc8e1dc850881fb 0x1cca1bbc33b0ea9)) (q (w 0x44c11044e586e6 0x13ce12e84528227 0xd3222ac25b08a9 0x142616a8335016e) (w 0x153e110854f0701 0x16d6135826d047d 0x6f42ddc72f0731 0xe1416745d9837e)))) (q (q (q (w 0xf6439e43858072 0xb541cb45dd864e 0x5022f4c3730bc3 0x1f5c1b745ed807e) (w 0xb541a645f18882 0x17e605888048beb 0x17c208cc1a30231 0xd9c33445ff8652)) (q (w 0x181e01382f28c07 0x194e0dd81c50819 0xac232dc28d08d1 0x1b3614f82031006) (w 0x1b92367c82108e1 0x1c56016836b06da 0xfda15ac2b50b29 0xb427343f7805a))) (q (q (w 0x169601685a489cf 0x11ea23bc02d08ed 0xb4242447b805a 0x11f6016847c890b) (w 0x1352241c02d0905 0xb426b44d5805a 0x123e016848e89af 0x63a240c02d0901)) (q (w 0xb432a418f805a 0x1b9601686e48cab 0xa42397c02d0f59 0xb40034291805a) (w 0x1cce01687d2800f 0x1a8a325c02d0c95 0xb42b946a3805a 0x15ce1458700805b))))) (q (q (q (q (w 0x50a39ec3c10bc9 0x13523a6c4830982 0x1ae412947558906 0x53c1da83a88f4b) (w 0xca42dc47ad86ea 0x45c24184b68f8b 0x123c25f8140896f 0x12fe193840c8283)) (q (w 0x6400780150a69 0x121417a47cb8ce6 0x62401781828fa7 0x1d8608087608faf) (w 0x9425b47ef875a 0x102225bc21d043e 0x15fc2b583f30612 0x1d7612c875c8fef))) (q (q (w 0x5460a882e30755 0x16721fdc1bf07f5 0x11c40b588038e4a 0x201622d83f10272) (w 0x902371c1310dc5 0x2086101881f817a 0x5c2025c04b0f0d 0xe9a417c4cd021e)) (q (w 0xf44428c3a900a2 0xb8c41e486387a6 0x21be09c8730907b 0x12a2439c45b0d75) (w 0x32c2e8487587e2 0x20e419c82e690ef 0xf861f086e485cf 0x5ba43cc2e50925)))) (q (q (q (w 0x21dc12a487b8272 0xce421e487d8c86 0x220616883ac90ff 0x53c30c80650fbd) (w 0xf4c1e883a90262 0x220e24986188fbf 0x206a442c0ab09ed 0xe22443c2430862)) (q (w 0x654432c38b10ca 0x19ca444c3d3079e 0xf4c1e8888b9012 0xf54198843c911b) (w 0x7743ef488f87a6 0x218c0ac888d0d2e 0xf441e983a90336 0x223636886428fbf))) (q (q (w 0x160a448c8890cfd 0xac224862f105e 0x194339867f03ba 0xedc34b83b10c32) (w 0x66c0ca81fd0fbe 0x2dc3e9482f8692 0xd3418482c506d6 0x223c3a8875b007a)) (q (w 0x18bc1688787041e 0x5c4098810f075e 0xf4403284b902de 0x7741e983c505f2) (w 0x1aac2c184cd0c32 0x111c2c085130aee 0xec433f882f0cca 0x7f43ef83b70d2e))))))))) (q (q (q (q (q (q (q (q (w 0x1a6a417c19b032a 0x20bc44648938516 0x7f43ef83b70d2e 0x1f7e0ee819b032a) (w 0x15ac20783d90d35 0x1a4c19384410afe 0xed41dc86970cfe 0x19cc3ef81dd0776)) (q (w 0x1a5c0a7888c905f 0xf4441788090752 0x19cc3ef81dd07a6 0x20be379881a8fbf) (w 0x1aac2c184f1017a 0x77436848958aee 0x225e28182b68da3 0xfc435d84270bc1))) (q (q (w 0x1a242d981fb0d26 0x226635f86f50fbe 0x1a241f882d509c1 0x5e411a489b8fbe) (w 0x2f406b809d0462 0x224c15c41798502 0x160c28181dd113b 0x48427b489f888a)) (q (w 0x964107824e89ef 0x140c42c88470c86 0x18bc0ee84410b06 0xd2c1224859913e) (w 0x228e05985f49143 0x9641078253111e 0x229633287df0d12 0x11042c184af02f1)))) (q (q (q (w 0x229e012811482f3 0x8042c184f1103d 0x1aac452864302f2 0x199442c84410aee) (w 0x190c14f889f0c5e 0x11042bb86ab114a 0xdfa0bcc89f0c5e 0x61a1bfc1a9035a)) (q (w 0x96410786e709ee 0x9641078253018a 0x227c31786d10c86 0x21dc12944f782f2) (w 0x13dc0be888d041e 0x77444f862f02f2 0xa0c14484d682f3 0x1a5c3c8867282fb))) (q (q (w 0x3ec33244f782f2 0x224c36680b3017a 0x1b3632181dd0c5e 0x1994373c3670ce5) (w 0x1b3412f881f8912 0x5e434b84f70bca 0xa7c2f2864282f3 0x984438867289ef)) (q (w 0x1b3622b86190472 0x21661b383390cc9 0x115c113843d0ce6 0xf54366838b1112) (w 0x139a366c3d3079e 0x12e40b58205040e 0xf943778725043a 0xae43a384fb09fa))))) (q (q (q (q (w 0x19fc22d828b021e 0x7741e288890d36 0x18bc30c87df0d12 0x1b34321887784b6) (w 0x1ff2366c17908ae 0xb143de809f08fa 0xe0406d80dd044a 0x132c2a386f5095a)) (q (w 0x43c0b884c50986 0x2224032867f06e6 0x7741e2825b0c5e 0x1ef630c87df0d12) (w 0x4e414f80650e25 0x19cc3de888d8c86 0x18643ef868903ba 0x19cc3c886cc8f7b))) (q (q (w 0x4e41c187088d9b 0x15dc37a858309e2 0xa1414686e48707 0x22c01286548f23) (w 0x5c406d80dd0276 0xd24032887b02de 0x11242c184cd095e 0x5e43ef86890c32)) (q (w 0x1e2c0ee86cd0d2e 0x12d424741798ce6 0x13fc44e4115822a 0x19408781710992) (w 0x18dc0ee825b0c5e 0xef433f84190c32 0x5e40cd819503fa 0x77444686e70cca)))) (q (q (q (w 0x1b3630c87df0d12 0x1e2e25f88970add 0x19fc0ee88750d35 0x1b341e186930782) (w 0x21d63ef868902f2 0x21ee14b829f10f9 0x5e4366817f10ea 0x159425f867290eb)) (q (w 0xdcc0ee85e10dea 0x1a4c1f883c10cfe 0x1a240bc86cd0786 0x21d433246cd8fbe) (w 0x1b4434b46cd8d9a 0x83c43f46d18d9a 0xf5434d828b0c5e 0xac4368864307a6))) (q (q (w 0x21d62c1850303ba 0x32c12b820f04cd 0x21d414b887b0ba2 0x99e36886430d9a) (w 0x99c0bf887b056d 0x5e40ee85830a06 0x99e36686970886 0x11242bb86ab0be9)) (q (w 0x95c14b82b68beb 0x77444788a310eb 0x160c28187df0d12 0x199422485770d56) (w 0x21f6366869704ce 0x15da43fc2970ff1 0x99c33284491132 0x66c0ff807903fa)))))) (q (q (q (q (q (w 0x1e63668697032a 0x7fe43e86d10c85 0x160c1c184f11141 0x11241c1c139053e) (w 0x594237839c8da3 0xe3c16182d505de 0xac4083810f0cfe 0x83c3178893043a)) (q (w 0x124437a85130c86 0x15dc2c083830a06 0xf3c30c84490b06 0x1f7c34481dd07a6) (w 0x99c33286cd0d2e 0x15b20b2c1ff0402 0x7fe366869703ba 0x1a6c14284e90e29))) (q (q (w 0x17a41fc81ff06fe 0xf141df867f06e6 0x99c33287df0d12 0x1bd42bc854702ca) (w 0x1a5c0bc84490aee 0x1fe432141ff8d9a 0x1e414b829f1136 0x11242bb81ff0d26)) (q (w 0x99c33286cd0d2e 0x1e60bc816502fe 0x5740ad80511019 0x5dc0b9838a82cb) (w 0x5e603c83d3079e 0x1a4c0fd85ff0b65 0x5e433f879d07e2 0x15dc37a80790262)))) (q (q (q (w 0x1f7c34484490ce6 0x11242c184cd1106 0x5fe03c813103ba 0x22120ffc4d70ac5) (w 0x83c390843d012e 0xf4c0cd83d502be 0x5fc34b81730fbe 0x2f422c409780f2)) (q (w 0x1a5c0ee84890cca 0x190c0ba817702fe 0x27403c8097029a 0x4c436e415f8502) (w 0x80404b814d0c86 0x5cc0af822f012f 0x8ca0afc07902ea 0x5cc0ba815f012e))) (q (q (w 0x20b42ac409780f2 0x86c15c415f8f42 0x5dc0ba848882e7 0x5d60bf869700f2) (w 0x1a240ee889302bd 0x18bc03c81310fbe 0x19940bc867f012e 0x106440f409782ea)) (q (w 0x1a5c0cd819503fa 0x106443b809702fe 0x6540fe817f0d2e 0x1e40cd809702b6) (w 0x1ef4229415b8fbe 0x56c0bf8697012e 0x57e1ad816482b7 0x57c33288790f41))))) (q (q (q (q (w 0x7740ad83bd0cfe 0x7f430c81310d12 0x1e40cd8097032a 0x1e60bf86970fbe) (w 0x25e1e983cf0715 0x19fc29982e50f39 0xfc4004812b012e 0x66c0ca868902ba)) (q (w 0x222c09886190c5e 0x18640f5843707a6 0x1e420e869304ba 0x10320adc3cf07a2) (w 0x15bc27286df05d2 0x130c26685470dea 0x1a4c1f881eb098a 0xf3c1e88079083a))) (q (q (w 0x107434981eb0e9e 0x43c1e783d100f2 0x97430c84370c5e 0xf4c0ad83a90d12) (w 0x10dc12e889107a2 0xea4431815882b7 0x5961e9819b07a2 0x19920bac6db1041)) (q (w 0x190c14f81750e86 0x1a6c12f862f0516 0x41c04b417582b6 0x4e436588050cfe) (w 0x18640b281eb0d12 0x1a4c34d829f02ea 0xf3c1e88079083a 0x56e229815b0c86)))) (q (q (q (w 0x87c120808b096d 0x154409f820310de 0x116c145873b0e96 0x1acc2d1849109e2) (w 0x59614f88730b36 0x5d643384830981 0x207c12f88710c31 0x5e63be864282ef)) (q (w 0x5e40bfc0cb01f5 0xa2c2e883670cca 0x1a6c1bc81770c5e 0x89c42c843c82ef) (w 0x25c1e9881f07aa 0x106a0bcc1770cfe 0x97432184f70406 0x5e431788890516))) (q (q (w 0x5dc33f8097020e 0x56c40f844d0d36 0x9ac37240978ce6 0x102c15686ba82b7) (w 0x1acc2b2859f0aa2 0xf642a986f50aae 0xb9a0bbc45b07e2 0x5e61b3866505f2)) (q (w 0x15ac1be82e90811 0x21cc2cd859f0a8e 0x1e74332813110f6 0xf640bb86df0bd2) (w 0x1a4c1b983f10d36 0xf041e186890cfe 0x65604b86190776 0x10f443d82010835))))))) (q (q (q (q (q (q (w 0xa2c087833902be 0x66c1ea802b0c5e 0xedc0ca816107a6 0xef433f869b0ce6) (w 0x1b9c33280970d26 0x133427f80f682bf 0x21c431740f78992 0x3dc0b88379021e)) (q (w 0x66e0f58065064e 0xfc4179850f097d 0xecc1c786890586 0x5c4083819b0cfe) (w 0xf4c1e7806501ee 0xc9c0ca81eb012e 0xf6c37240f782be 0x3dc339415f87ba))) (q (q (w 0x5de0bb86de81ef 0x5e20cac10f0439 0x1a4c1db80f7089e 0x18ba0bcc673012e) (w 0x97c344864302ca 0x3dc04b83bb04ba 0x15420cdc69b02f2 0x12e423e41fd856a)) (q (w 0x4dc35687250d8e 0xadc38984f909fa 0x7f4142828d091e 0x190c14f84a907ea) (w 0x1614032862f04b6 0x3dc1e283b30cfe 0x7ac34d845b012e 0x25e0bc819b0c32)))) (q (q (q (w 0x4e443988030925 0xae210dc1eb053e 0x96c31788930ef6 0x25c344821b0c86) (w 0x1a6c0cd861903d6 0x1f4a04bc0f702f2 0x81410e40f7813e 0x66e104823e82f3)) (q (w 0x11ca113c0270e65 0x78c0b8422f812e 0x148c196410b8216 0x85c0608082847f) (w 0xb6c3cf40838676 0xdbc33942678276 0x1a5c22485810a7e 0x8bc2108317012e))) (q (q (w 0x1a4c03c83cf07a2 0x8be18f836e80f3 0x17c02b847b09b9 0xa6c3f642ad83de) (w 0xb9609c847885b7 0xbce18483f30819 0x4de247813708f9 0xbe605b80bb0909)) (q (w 0x2f4020803f110d 0x50c0c784bc865b 0x1a5c3d880788287 0x135203cc673012e) (w 0x1d1404bc2a10536 0xf1623086ba8707 0xe621e7c1310489 0x7241cc43d1884e))))) (q (q (q (q (w 0x58c10e43d38382 0x13c424882b10e62 0x2ec06c41638a06 0xdac17a43d580aa) (w 0xf761f2846687b7 0x5b40b881bb0289 0x103622f846687e7 0x11c220cc4090d21)) (q (w 0x4640b74421853e 0xe54122411982da 0xf72226c6cf084f 0x216c24743dd851a) (w 0x117e137857088b3 0x1eea254c1570755 0x940b844b7803e 0xf2c2b844c1803e))) (q (q (w 0x12f41f944e5879a 0xf1c39c869889ef 0x80c08486b68a1f 0xa1c0bc4523821e) (w 0xce01981b482f3 0x16616b805905dd 0x6d61ba83b10711 0x1ca20cfc079033d)) (q (w 0x1e42b042d780f2 0x154603c87348a67 0x1c8a14ac0790529 0x1e43d1455380f2) (w 0x3e03c800e8aaf 0x6200ac0790029 0x1e42f1401980f2 0x7ce03c81f28ab3)))) (q (q (q (w 0x1d822b0c0790fdd 0x82422f407980f2 0x158e007854088bf 0x158a2b2c29d09a9) (w 0xe2a2b1c019002a 0x47e1df811f07d2 0x15c608180ff0465 0x16ce00780190a39)) (q (w 0x8722e8c06d0075 0xed442245e38856 0xa0c14484d48bd3 0x178e2f184688bff) (w 0x163230cc3730701 0x48c2f4462f850a 0x190e091875c8bd3 0xa9e15482a7033d))) (q (q (w 0x1b5a2d9c0150b65 0x14d2332c29d03c2 0x19ba339c0c1018e 0xa5411a467f85aa) (w 0x1a4e1fa84708d13 0x1a5e1538757033d 0x17da34dc3f50815 0x19622fbc10310ae)) (q (w 0xeaa35bc0c70182 0x1b2e1dd85af8b5e 0x62235bc6b70ba9 0xc4c0cf81f70096) (w 0x1ae42c381d90b32 0x85421d82550776 0x1842db418984a6 0x1b361ff83a88d73)))))) (q (q (q (q (q (w 0x1b92298c5311035 0x19c03946db827a 0x1a6e3db869a80e7 0x67a36ec6a70f39) (w 0x8c411b82110236 0x1ca373c2950dbf 0xf7c1f0407383ea 0xf86052853483eb)) (q (w 0x1e60cf80790d99 0x1b2a389c14f0311 0x138c3ce46cb829e 0x1c8e2c582bc89c7) (w 0x115a394c34b0735 0xaa412b47358782 0xc0618082b28e97 0x60a3abc3c109e5))) (q (q (w 0x45a3aec0ff0202 0x45e10f82210512 0x1c4a14cc2990ac9 0x434291456584ba) (w 0x19bc40a866c8a47 0x75e2ae81d68e27 0x12fa2aec5991021 0x4c428d47618ad6)) (q (w 0x133423c479f85a2 0x1e8e354822288f3 0x17fa3ddc2a701dd 0x15406d47bd8906) (w 0x1d2e0a9874a80ab 0x1b9a173c35b05cd 0x1fec36f46e78ae2 0x15462b885508dbf)))) (q (q (q (w 0x57a0fac3c703e9 0x15c42ab415f878e 0x15c609e85d88aaf 0x372039c0f300e5) (w 0x1e3434b45d980c2 0xe1c2524697854e 0x1e360868220870f 0x2f4298842f09dd)) (q (w 0x79c0f084d68a63 0x3f402585608fbf 0x1e4a025c19907fe 0xd9c31d40fd8692) (w 0x1fbe168871c8ac3 0x1cba3fcc0650b21 0x40412947fb8506 0x54c0cf48038206))) (q (q (w 0x9742fb8188900b 0x161a0c4c14f0726 0x17de1dd86cb009e 0x189a0e7c1cf033d) (w 0x4943cd46cb86ce 0xaf42c3481186ea 0xb2437648158582 0x207e05385288ddb)) (q (w 0x225210fc205043d 0x1b3c22283ef1102 0x1ab41e780bd0d7e 0x29c2a043cf817a) (w 0x88c0d182b89043 0x7a40b8482d8512 0x6415d484580ca 0xbee16682fb002a))))) (q (q (q (q (w 0x15227bc47b09ed 0x1ddc0b840558176 0x5ce0b9817090af 0x12ac25684c90a02) (w 0x21660f5806501b6 0xae4159829b0e5d 0x140c266817290b7 0x14541a5876482e7)) (q (w 0x1940f5885902e6 0xd401880808a2b 0x135c1bd4859859e 0x80c09c80f486f7) (w 0x1e8e3d180dc81eb 0x20a23b3c76705e1 0x10c42778243085a 0xb241c0442d8a62))) (q (q (w 0x2f421643818222 0xeba216c13905aa 0x556200815505c2 0x20ba277c09d01b1) (w 0xeb435686ab05a2 0x1abc06d8131094a 0x3f43094531817a 0xa840ef82b681fb)) (q (w 0x20a616a875a83bf 0xae415981e70531 0x219e02e82f890c7 0x141a437c05d0449) (w 0xf2420c487188ee 0x27c2424419878e 0xbe428548778142 0x21ee063825690f3)))) (q (q (q (w 0x2f414f844d1129 0x15dc35f858309e2 0x195e02f8656889b 0x5d616a850902e9) (w 0xf3a226c44d0891 0x7ac3a743cf853e 0x21ee0ab887a90fb 0x220609482cd071d)) (q (w 0x5d635586f502e9 0x136a28ac5150ee5 0x60a441c1ef0902 0xc9c20c488584b2) (w 0xf2422544198d22 0xff42be444b8796 0xf2c1e483968afb 0x15e4359850e872f))) (q (q (w 0x5fc2e743cb888a 0x198c1e5850f8d2a 0x4cc09b43cb8c82 0x173e0fc819e826f) (w 0xff41a7858b0f0d 0x162e1d483ab04a6 0x138e152813d09c5 0xea41d3805102b1)) (q (w 0x36c40082f080a3 0x160c2c084af0a26 0x40c082843c82b3 0x8a40dd81709003) (w 0x2012443c10f00ca 0x20161ba83af0202 0xaea444c439075d 0x35a445c0cd018a)))))))) (q (q (q (q (q (q (q (w 0x1c5200fc0db003e 0x1a4238ac28d050a 0x1c643cd464f8c9e 0x1041cd488d8252) (w 0x1063e780db007e 0x1b5c222881d0931 0x82401f87548f9f 0x904122801f01b6)) (q (w 0x13c436384af0f9e 0x156a01fc4450b06 0xafc1a846c58d8a 0x116c0fe481d857a) (w 0x11cc21241fd853e 0x22461d9838c911f 0x54c29981d90f49 0x2742a845338322))) (q (q (w 0x224e06d80dd0166 0x1f5e3eb81f7054d 0x184244ac3ed083d 0x4141d548978056) (w 0xef441548998202 0x226e0f5851c9057 0x41408080130b5d 0x1b3e14f86ce8b5f)) (q (w 0x227608280ff0715 0x138244fc31f0dc9 0x1afc1f8887310fe 0x213c06f856e89c3) (w 0x1a8a06fc06503d6 0x79c21582910f12 0x1b1c35d87ed10e6 0x12ac2cf82b70566)))) (q (q (q (w 0xa7c2fd84ff09da 0xe2c1e0860489db 0x1fb40af85f30be2 0xfc408280ff06ca) (w 0x1ebc2d0415f87ae 0x13b42b5840902be 0xfc406f85db053e 0x1e2c0f08369064e)) (q (w 0xada06fc29f07e2 0x57e0f58765109a 0x974204c89b0f15 0x37c29480cb1006) (w 0x16f4009800d002e 0xd9c293852b07e2 0x5c00687b10c0a 0x57c28e40df8026))) (q (q (w 0xea41d783bb05a2 0x404009800d002e 0xeec2044105820a 0x57e009800d002e) (w 0xfbc0af85991131 0x65c20380df020a 0x21aa06fc7b10c0a 0x16f2082c0ff0206)) (q (w 0x5c14f85290fd6 0x404009800d0206 0x341b38527052e 0x37e06f8013002e) (w 0x177a0afc4410cb1 0x118c4004409819e 0x1fb20cec339033a 0x1ecc2bc44ed8546))))) (q (q (q (q (w 0x11d4228456f8892 0x41608285de8b3f 0x40c140828b0811 0x37c2f7440981fe) (w 0x7b60f682b881bf 0x111414587790af1 0x17ce06586968b7b 0x17ee101828b1065)) (q (w 0x20721bec2e906f9 0x57c34bc0df06b6 0x1aee059835882bf 0x140c15b81e7007e) (w 0x146414f815f0b06 0x196406f82bf057a 0x32c1ac415f8d2e 0xafc15e85c50d2f))) (q (q (w 0x57e0af852901be 0x133a3c4c35b068d 0xbdc3e5815f06ce 0x10a41a644cf81be) (w 0x1ece16e80188853 0x1fae06d822701b9 0x1ee41c683b11091 0x217416681291102)) (q (w 0x27c23d47b986ea 0xf4c3e082ae88f7 0x1bd42c1850306e6 0x68c08a42af8aee) (w 0x163413885a502ce 0xdcc00182af0ada 0xe22385790a8e 0x456137845b0521)))) (q (q (q (w 0x4541b983d30365 0x13941b0800306fe 0x1f3404f808d0866 0x160c28183730f8e) (w 0x15dc37a85790a8e 0xe141a34003888e 0x1acc3838194822b 0x1acc2f141678dde)) (q (w 0x15c0ba41958dde 0xb742be417580be 0x9be14587a28367 0x9fa138c1eb0f15) (w 0x36a074c32901d2 0x4fe02b813f070e 0x1e22157c3390f11 0xde19c8039006e))) (q (q (w 0xd8602b804301b5 0xba617582e902b1 0xbae0d681a70ad9 0xdfe02b80b90f8d) (w 0x2242165c2fd0595 0x1d1426a438586ea 0x7521e9c1df070f 0x5dc31545e38d4a)) (q (w 0x153629f854c82ef 0x1e92202c7f10809 0x14ce1a785330b32 0xd4405982d10ecd) (w 0xce41ad80fb0d4b 0x13c42aa85ba8e0f 0x16ee06582608aab 0x13823c4c0c30b81)))))) (q (q (q (q (q (w 0x1192270c39d0262 0xdf4361446583ea 0x16242c786f50a92 0xb8c406437d86e6) (w 0x1c1e03287068f4b 0x11c42d185550b39 0x1c1e19387068aab 0x18d42b7c3d70add)) (q (w 0xba430747ed8712 0x1604289876500ca 0x18c422083390c16 0xb742b142e98c4e) (w 0x30c19c83590ecb 0x54440885410b82 0x54617483b506ea 0xec40d982fb0fd9))) (q (q (w 0xe220a8c37502a2 0xf5c39c42e985f6 0x12dc10580068fdb 0x36431081390486) (w 0xd5c2ef80b31116 0x144c17782d105b2 0x160427884af099a 0x19416184490b06)) (q (w 0x17c02b847c9003 0x200e18b85f088fb 0x189a312c6cb0c49 0xce41a846cb9006) (w 0x20462f886269007 0x16c03e802301b9 0x16e1ad88028047 0x189c2b183110746)))) (q (q (q (w 0x150203ec6cb0c66 0xec40d943a38186 0x17ce07985f28367 0x23e1af808f0605) (w 0x94a181c2e306a9 0x1b6a1afc217018a 0x13a43d5839b07ca 0x151c35986f50f92)) (q (w 0x1b2e1b985390a6e 0xf041dd81770c51 0x18d431887070c16 0x5de02d82d10e86) (w 0x5dc1e185bb0b81 0x189c31b874301f6 0x2b4410417788ea 0x16a4365824c8b77))) (q (q (w 0x170406587d10c42 0x1c7c018803506ca 0x18d43168563060a 0xb4431481770c4e) (w 0x18ac19c83470586 0x20e42dd80fb00b6 0x3ec04a82bc82ef 0x16ea365c05b1072)) (q (w 0x1e2415e46db9072 0x177c02d883901f6 0xce436d8347059a 0x1d9402d417782ee) (w 0x3241d1417782ee 0x7ec1df888e8747 0xd940de815a8db7 0x16b425f887307be))))) (q (q (q (q (w 0xf5c0d686db0c62 0x16a431a86fb0e72 0x200404283690c16 0x18b40a882cd0c56) (w 0x1f416181770c66 0x3cc2e041518c4e 0x182c13483d282b7 0x7440fc81fb033e)) (q (w 0xd40ad88590112 0x21416785a90062 0xf8c16185df0c5a 0x10d439c8631035a) (w 0x18d4314845b0df6 0x160c281807d02a2 0x15dc35f85790d66 0x15fc2b585810a26))) (q (q (w 0x5dc31986270892 0x158a03ec339068e 0x1704064835705be 0x18ca03ec07d0b76) (w 0x21603e835b1022 0x16ec2a0811d0075 0x32c124807300de 0x20201dc5df0be6)) (q (w 0xe8c06c806d00a6 0x173a039c0f30166 0x150403686c900ea 0xd6407080e305be) (w 0x177c03b807301d6 0x11242c184af0672 0x3cc03e835b0c66 0xc9c31883170ac6)))) (q (q (q (w 0x189c04283290b52 0x69415b40738b82 0x20601f86ff00eb 0x11242c18503053e) (w 0x170434b8621010b 0xce431680b3069e 0x22603e835b0c66 0x38607780770ac5)) (q (w 0x1b1c31083430075 0x182c27880e1052e 0x15c003805303aa 0x21042d4801f01b6) (w 0x11242c184af0112 0x1cc03e835b0c66 0x21042d4815b0b82 0x18cc2248583095e))) (q (q (w 0x1fd201dc07d06b6 0x28c178849b0632 0x3543168001008a 0x1ffc17740018116) (w 0x35411780010fd6 0x144c29f80890076 0x11242c18581095e 0x18cc313833900e6)) (q (w 0x100a000c07d06b6 0x1043aa403b83b2 0x11ea039c3730f82 0x6c40e7407d8142) (w 0x84112408984ea 0x12c18888948043 0x10ec0f981f10646 0x97c1e184891012))))))) (q (q (q (q (q (q (w 0x8c4125848681c3 0x76412b40e3841e 0x1360a9804d01d7 0xc4c077c0c50f0d) (w 0x441d583a904ae 0x83c19d843d04f6 0x2a4071411d86ea 0x10f413e8279023a)) (q (w 0x38e10783750676 0x6e408ec0a50469 0x54c0cf81270716 0x38c00b820f06ea) (w 0xe2c1f4803a82a3 0x95c129819f045a 0x5c1078095009a 0xea41d5831301c6))) (q (q (w 0x8d201dc37502a2 0x256093838b0372 0x2540cf80ef0099 0xeac1d483130076) (w 0x4400b80e302a2 0x1e1a01dc20f06ea 0x160a04ac3fd002a 0x147432c844308f2)) (q (w 0x55c09881070252 0xe343cd82ba81c7 0x104421b80e281df 0xeac0ab80ef10d2) (w 0x16bc1ba803b012a 0x55c07787d50712 0xec1ba80950756 0x4a407740958b5e)))) (q (q (q (w 0xea41d38157057a 0x38e2d7803b06ea 0x4a40a8c4cf0a49 0x1342cc415b81de) (w 0x56c0ab83ab009e 0x16bc01d820f06ea 0x136071809501c6 0x19421b80990cb1)) (q (w 0x1d7c1d384110262 0x1f5428e82bd0712 0x56c08381230252 0x2561ba803b01de) (w 0x147204cc0650fc9 0x10dc3028099110a 0x104420982d10586 0x227444c838d0752))) (q (q (w 0x3fc08080df0c02 0xdd401d8095001a 0xec17184a88077 0x180201dc375009a) (w 0x21241c7404d81be 0x37e0b484f4812b 0x123417c83330699 0xc8418d85070a16)) (q (w 0x1d3c3a880290596 0x160426686ab0a26 0x26422485830aee 0x8ac04a40e383d6) (w 0x3be1d985d4812b 0x26630880990cd1 0x95c02780c10579 0x83c0948127054e))))) (q (q (q (q (w 0x1d2c05984288203 0xf5c140829508ce 0x2bc080838f046a 0x1acc10783750ba6) (w 0xb0c2bb86ab0af2 0x111c2c0851305de 0xe8403282d10d3e 0x1a741da861b009a)) (q (w 0x199c01d83b10766 0x16fa0adc03b0762 0x160c28182b103d6 0xa5c15485d50892) (w 0x193c07185be82d3 0x1754224857f0ad6 0xb441da83b306f2 0x38e01d815b0762))) (q (q (w 0x30415e82cd0129 0xc540ed81dd01c6 0x93c12b804f0f0e 0xecc107837502d2) (w 0x1341d0839f076a 0xa040ad803b0762 0xec1d8804d052a 0x16fc08080ce81c7)) (q (w 0xe841da81eb041e 0x56c01d83b1009a 0xd7408a416981c6 0x17e41988115846a) (w 0x83c059804f069a 0x15dc35582d10766 0xec402680e30892 0x160c28188750076)))) (q (q (q (w 0xec1d0820f0892 0x404077404f82d2 0xec1d8804d0742 0x83c071804f019e) (w 0x1402187a6809f 0x127c20581c5028a 0x141c28583d70976 0x41c01482cb071e)) (q (w 0x15ac249874f0ea2 0x15fc25784cd0a26 0xb0c22485830b02 0x19a404c81eb00ca) (w 0xde411c804f0c22 0xecc10c83750726 0x56c01d82d1076a 0x3c3d982bc800b))) (q (q (w 0x13400282e305ba 0xd62002c03b0762 0x13e19c8005018a 0x8d204cc15f0a49) (w 0x33e09488811092 0x33a071c0cd06b1 0x13c04c40cf8162 0xdd419c80e3019e)) (q (w 0x1401d83b1041e 0x20140a980ea809f 0xec4026820f033e 0x118a04cc0050076) (w 0x4541ba80f104f2 0xcec02783b3041e 0x10f2067c0a90076 0x38e1ba820f08c6)))))) (q (q (q (q (q (w 0xecc07182790229 0x83c21e804f0076 0xbec04a40e386ea 0x16fc43e85d2812b) (w 0x3bc2248583099a 0x41c09482bf018e 0x1e5c2008095046a 0xdd44028099033e)) (q (w 0xec402683b5041e 0x38c06780050076 0x1f8c0838688812b 0x16fc2e9806503d6) (w 0xd9c33c4099809a 0x2064075c66b01c7 0x116c36c847081df 0x187434e81eb0d42))) (q (q (w 0xec41da829701de 0xdd40ab83af07de 0xec1d9804f000a 0x26403284ee800b) (w 0x11242c184af0b7e 0x2bc04a404f8baa 0xec402781910332 0x21ec01d83b3076a)) (q (w 0x55c00282570166 0x2c43dc4005841e 0xecc1d8800502a2 0x16fa002c0cf0076) (w 0xbfc372403b8196 0xae4159846b037a 0x1b92027c6090f56 0x7d439c4095845e)))) (q (q (q (w 0xfec36281fe8133 0xac40d38466819f 0xbfc17640ef851a 0x144c2bc86b30e72) (w 0x2232080c4410b02 0xec42be41158162 0x54e1e4837a828b 0x1f3a025c1910095)) (q (w 0x2e409f4157853a 0x56e0328174827f 0x142027c4a3009d 0x57e20f83a9039a) (w 0x5420b4c28d03c9 0x11742344175801e 0x71c0f3803e82ef 0x9ac120403f853e))) (q (q (w 0x10b433741a784da 0xabc1c2865d035b 0x6c609482cd0162 0x51600a82e10289) (w 0x4da0dec25f1095 0x824215823b01de 0xa7c12082450416 0x85408f819e826f)) (q (w 0x178c3a0411f8876 0x7040e4839c839b 0xbc416582ee8383 0xea41f784208393) (w 0x74605980fa839f 0x76624983a50489 0x162a0edc8710391 0x43424241e5829e))))) (q (q (q (w 0x7ce12d8456821b 0x1ef20ffc20f04a5 0x7ac1fd422b8042 0x2e4325874d0abe) (w 0xb8c44483588477 0xfbc11d801d0a42 0x16d416d83690262 0xa7c36382910136)) (q (w 0x2cc3478699034a 0x2e411586350bae 0x1bfc34c866b010a 0x1b1414f86c7095e) (w 0x160c28181c709e2 0x11242bb86bf06ce 0xda423280ce803b 0x1acc22d8819050a))) (q (q (w 0x160c27886c50af2 0x69414f844906ca 0x160c28181c7003a 0x37200ec6ff0892) (w 0xdba042c0d710ce 0x1032067c363063a 0x8ae142829b056a 0x1e9a000c0010c49)) (q (w 0x8ee1ed849f05f2 0x926162852d0fcd 0x95e35686ab105d 0x41c28d87ef0709) (w 0x1c940b7874f0262 0x1c7a134c0650e36 0x135c3390d96 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1474612),(1,36573806527530364278325267),(2,127008962437301),(3,234198726703366148),(7,1687685),(10,1687687),(12,1687699),(13,657604719426961424),(14,544993835874000951),(15,18790662149),(16,1261074419808641029),(17,10331401704357599756293),(21,1026920227353051177),(22,6247244619348885847475056300572676),(25,98967322140813),(27,136903627415685),(29,968374536474124328),(31,11806461204858545823766),(32,13209129821303330324487),(37,596757225156450586629628092585),(38,1966243),(39,114859759342596382591139900),(40,71939646596776408078729384),(42,153937466695687),(44,1477228511097069575),(45,16711868614),(57,59488632148538429675023304766473256964),(58,175926021693485),(60,596757225156504618829234905250),(61,1121523314164293729),(62,216057591799814),(63,193521630584909),(64,11806461201007302336534),(65,12282224787),(66,1842126185061228564),(68,105016045478050),(71,3911097098829346471957),(72,155037179535383),(74,871541827770201218353075699756),(75,222108462866476),(76,114852565058364440136073262),(77,118209647992979),(95,688378080897308045903734677522),(103,15054128493345349836887),(105,8523224525002509770911),(111,508939745993342984),(112,41377110018849269175157465439060377697),(113,1015895),(114,1333121018595975206),(116,53330340814865),(117,1753212),(119,14020966716627682312237),(120,137454121574547),(122,4464575966839457521686),(123,262470492037476325643882905604),(124,544969643463712806),(125,16711868566),(126,11275001896),(128,68727597539398),(130,12349366324),(133,1333121018059104264),(134,15089675365617135403014),(137,11363649242107861958661),(138,1044961019980849285),(139,762659319474213650280250245124),(140,732948758531360015135107252228),(142,846776247694688403),(143,72846230064824316528500898),(149,810742502202318980),(150,68915560935102388437680260),(151,1121499673590669445),(155,7708108024709140588039879178502148),(159,56628540227591),(160,262460819745340580137078677510),(161,262474118076930293647676858374),(162,132506655170695),(168,131951194325124),(169,33854018585804027250196524),(170,1040455772629491847),(171,66524144853014),(172,1697975271112179720),(173,15237474529527617470473),(174,1035923583082487942),(175,4888650045273936100151234779332776),(177,130868507639794965915516969),(178,563012082740944949),(179,15385147562956551528489),(180,175930249420817),(185,15975119085003753037832),(186,131955220955270),(187,208915598630972),(188,1387177408666705956),(190,1842030525804879918),(191,136903627563167),(196,9187518997881305768086),(199,1769972931565568044),(202,1878069768117198884),(205,1396149973305188390),(206,1761443),(207,102266259734690),(211,1396149423549374486),(214,1035880696692269097),(215,62128917102600),(216,75264081695021081620308009),(217,1085494519158989007),(218,1085497268072390852),(222,1121523315305259177),(224,1612345296145604655),(225,1396146124410445839),(227,21475287088),(228,12102523333613012975620),(229,128452426897000134244352014),(230,62128916865046),(231,115460976102903057293983799),(232,16711868439),(234,18790817814),(235,591805464999363113123472277638),(236,2287643989510520619030),(237,99135606872476204293734404),(239,21475221545),(242,4888635188482085977067278801715369),(246,175929444237329),(249,1121523865061089461),(250,37783101318059662709833774),(254,4612194980714644955184),(255,828762948898177174),(262,14646976032994075500562),(269,563012082740944937),(271,1387141674538803220),(274,153935184723973),(275,310776963134562310),(276,10920927384338228887560),(277,68726724976688),(279,23623114829),(285,5679337158607810830319352404836356),(287,277330608876325199904686833680),(292,114861087508186733451255816),(294,23623114769),(299,15237402456538739040278),(307,13208332683068834127879),(308,15533280033379619045417),(309,9187505488184082710660),(311,562979092895531016),(312,508967237542461481),(313,126035017979635242799349786),(319,175925887311889),(328,37480611392548597437677612),(330,103915996954786),(332,1819512527802261548),(339,860288145685758111),(341,972895731105456151),(342,277313379838514095941117673481),(343,136903627669652),(349,887298196832829572),(350,896305396087570564),(351,950348591616016516),(352,124804368744580),(363,1080991469287522437),(370,1333122118241820708),(371,136904634458318),(372,1062977070778040526),(373,8121065517),(377,202317723459632),(378,1837526928123871308),(379,932334193106534532),(381,15369617605),(384,34088887156744),(385,8523368657784918950023),(387,1612345298024800335),(389,1711436586065690677),(401,1085494517078286505),(405,1477242804882251784),(406,12618969110134265028615),(411,1751949738842415122),(431,968375087236694163),(432,18790801415),(443,125358822563987),(446,14056914439506230026321),(447,8120623111),(448,1603336999258103813),(449,477434891916009516),(450,1121523316177797284),(451,3911146634575614427180),(459,196819762864198),(482,1720437186975219771),(485,7181353014),(487,15238055566999353483319),(488,1612356293946564646),(490,1261055727171174407),(494,1711436586065633325),(496,815233455163998304),(499,968374535333118076),(501,16108069036),(502,15906668716),(505,732949363068065805943653335046),(507,4095641104608263618604),(514,4888652519338559649412119413268620),(516,10939768893),(524,202326246514785),(525,279256165802983460),(528,210014909087799),(531,93695846661227923003334678),(534,56630687752233),(537,1878068121400131634),(549,66527634972710),(550,66527366406199),(554,1153058408301519029),(556,262474118076966323544475885574),(559,15237452002731642806327),(561,2056378),(566,15385084510913977376818),(571,213856219611140),(574,26642366473),(575,118761685811348),(576,1751958533056086060),(577,222652312633348),(578,224851335888900),(580,136904768676024),(581,26391030841364),(582,1751958535203831884),(583,1783483730447679532),(584,3547445),(585,162730942472230),(587,3547409),(588,1396146124343336982),(589,3252501),(592,3252503),(598,3514649),(599,3547417),(600,3350811),(602,3252517),(603,1333088032240345093),(604,1333121018260430853),(608,1333091880732368901),(611,9150553435095270719608),(612,3481897),(614,3547433),(615,80273342496881),(616,1806001730732277836),(617,1783483732595425356),(618,1819512527466643500),(619,1842030525603495980),(620,1824016129241759820),(623,1787978535861379090),(624,68628656840651636662133108715886927942),(625,4501501006575768625199),(626,227056332455986),(627,262474420308376188456381071364),(628,1603350193599430733),(630,210014103363639),(632,3547447),(633,1153058409375260841),(634,175929444237353),(635,6003845798770920023015486570676228),(641,3547457),(642,3318085),(644,188023401275411),(647,118209781891179),(648,3481929),(649,3514697),(650,4169401057655667466281),(651,1837518131762454546),(652,80273342496875),(654,756685010740740136),(655,1026900988382969956),(656,80273342496892),(657,6287809437951800097015480319098886),(659,963850593599782998),(660,819735405523927094),(661,1035908187637710950),(663,3449175),(664,71939646596699983966560264),(665,4868352778878102256251051928117414),(666,80273342496864),(669,194069171585092),(670,508967237542608944),(671,3514721),(675,3416421),(676,3449189),(677,544994935452770340),(678,2924897),(679,30528992813381748808515604),(680,6789226077373397647508),(681,1080991469287522500),(682,4501501006573151379494),(683,828762948898046100),(684,1026939476390822036),(685,1720545485649223727),(686,616566683931880379303698219143),(688,12214526006),(690,75264155630643656852258966),(691,563012083076694064),(693,3481969),(694,8120664112),(695,15905824889),(696,13209264929289064030255),(697,25502392373),(698,16644685944),(701,3121273),(706,563012082606710825),(707,8560329705973257527465),(710,8120680508),(712,8120336392),(715,1724940787072729168),(716,131957435981998),(719,136905305686232),(722,7220787912409933663545093641322532),(727,127558852722851),(729,13825802280),(734,8389599285),(738,86871217586308),(744,7231862348606625349765),(748,18790645777),(750,563012082607071292),(752,1612349146651181143),(754,1121523865061089449),(755,193520556679185),(756,1040457421158785193),(758,10846928735012546469897),(760,8120967248),(762,544992185599803414),(763,75264155684703895750516887),(765,562984041973194774),(766,1477290086768582697),(767,1819512527668027438),(769,136353804124257),(771,1477224659651985413),(772,208928685137965),(775,1477242806694608904),(780,1603338098971279396),(785,53331683213320),(791,68727597416507),(795,140754200223928),(801,1031427681043259561),(805,218256749289476),(806,1657386790648537136),(808,436886548726816776),(809,1657386790648406055),(810,3173083187703512612868),(811,180326685523973),(812,1116972980930379896),(813,208915598884909),(818,66528037232687),(825,824246153117728864),(830,21475860539),(831,126450280357959),(841,1720442135448633391),(843,968389381894627487),(845,14094969864054763257903),(849,51509735027116656698627264127892078596),(850,7969961829221265965064),(851,2941239),(852,2531609),(853,3383639),(854,3383607),(855,279253416017051656),(856,279253417023684628),(857,3416445),(858,3121505),(859,1116993323036344440),(860,136349106503689),(861,118211594469399),(862,1396149973036736534),(863,3383679),(864,563012083076882512),(865,1612349146651205702),(866,1396182408629723183),(867,170428463505427),(868,7674638256168252850309),(870,8892375605650314879142),(871,1720441585491435542),(872,544992185599582249),(873,210015110414398),(874,3137857),(875,8120680496),(878,1400679964164792358),(879,6936804533563708219540),(880,1387138925356941332),(881,1071983720074371111),(882,32039854985043497118449708),(883,828761848916811924),(884,103366442524819),(885,14362312801),(886,1603336996103946245),(887,3416373),(888,1153058409375244457),(889,1396161518378606614),(890,3383655),(891,563012082741002288),(892,563017030878871612),(894,1080981565830127687),(895,8120664119),(896,25502392380),(897,208915598770236),(898,562982942461542438),(899,1121514512299335721),(900,170427993702438),(901,30239925600294),(902,27649359932),(903,68723168157734),(904,8389115964),(905,9445854463208421359712),(906,4612163447821745758254),(907,1022420481855627428),(908,1022418282630906004),(909,3449161),(910,180333127974920),(911,1026939476390346884),(912,1121496924677243028),(913,60150848751903525773131908),(914,3449129),(915,563017030140821564),(916,13208332681419566661655),(917,1387141674270367780),(918,828762948898160788),(919,1819512527466668073),(920,1396149973036736550),(921,234199826416320516),(922,1121522215793655977),(923,13208332681418425950249),(924,25502392428),(925,170427993727014),(926,1121522215793647785),(927,279256165802983444),(928,23623245921),(930,222658218958924),(931,563017030878797872),(932,117659958779958),(934,30829305680793252013326340),(935,162730942472228),(936,180325276237865),(937,18791718920),(939,1153058409173934249),(940,14362591329),(941,180324605132841),(942,1044936280432255139),(944,1914091971422199856),(945,1477242806694625288),(947,43985162911752),(948,8892375604550803300525),(949,72845455256526777146785932),(950,22078980104),(951,1121499673590669476),(952,11275468809),(953,508960088904769556),(954,1121500773102297238),(955,19931512840),(956,27985420348),(957,21542969404),(958,8389099575),(959,153935319212039),(960,3449113),(961,2629913),(962,8523224525002509566087),(965,508967237542461488),(966,11363433067675876753413),(967,828762948696850495),(968,37782842978067640652111918),(969,117659019255848),(970,1031425481885761669),(972,828762948898250902),(973,1044961022799282309),(974,1612349146651205670),(975,1121523316176773159),(976,1612345298226176038),(977,270245117116448776),(978,1040450275608289415),(980,1711436585461653564),(981,25502392379),(982,1071983720276615337),(983,28790628449),(984,8121098337),(986,208915598811237),(987,210014908588079),(989,55314702657001752064344206),(990,32038784961280735921094660),(991,21475229743),(993,196819494387791),(994,79173159493713),(995,8120352776),(997,1687648),(998,8120352788),(1000,8892262976071775912072),(1001,32039854985043494433767428),(1003,40047699364997350205752611991805223045),(1004,8120565807),(1005,18791718953),(1006,815233455969321084),(1007,1842034377115516977),(1008,470472529852408370454791004168),(1012,8892375605650314944687),(1014,25503309949),(1016,72845418376549429549342860),(1017,29059162171),(1019,207265526022223),(1020,8120508436),(1021,14905446626656480796713),(1022,217710416633932),(1027,463901001410486280),(1028,9187550532977523703905),(1029,1121526065091354820),(1030,972895730301067399),(1031,815243901531111464),(1033,1121527164602982497),(1034,574474000446768720772995268740),(1035,1603340847884836900),(1036,68727597809726),(1037,1540278906820018231),(1038,7969961802832651796612),(1039,819737054791368758),(1041,1126026915805282482),(1042,1387141674270367764),(1043,170427993702422),(1044,1477237308465381417),(1045,616566985794377865346520776836),(1046,1441321209106374676),(1048,28992053308),(1049,279256165937201174),(1050,1153058409979633880),(1051,1153058409308528856),(1052,16711868551),(1053,972895730904850567),(1054,1040449725516734599),(1055,170430141227061),(1056,18790662161),(1057,563016481458937918),(1058,162730472669201),(1059,175925887426608),(1060,16108069053),(1062,2695489),(1063,1657386792661942313),(1064,1071984270166999175),(1065,8006774238283755307172),(1066,170435509936178),(1067,216195324518252552),(1069,1819630178432155689),(1071,8560320698775277699221),(1072,175930249560117),(1073,14906410425567597264951),(1074,71335183677961894102401192),(1076,1040457421293019305),(1078,136901480063140),(1079,153935184994309),(1081,1720443784716410942),(1083,224853684822022),(1084,178676478173188),(1089,277330607474187983474303238160),(1091,1333121018596024361),(1097,10331005444226247024648),(1099,8412679167448890220630),(1103,262472608100405040758483435564),(1107,10773132750418941878293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652399,get4 s2652399 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652399 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a2136c475106d 0x204c1f7884f04d2 0x1c0a134c1eb064e 0x1bc3b5427585d6) (w 0x236046843284f3 0x1f7213dc04f06dd 0x12dc00340a98152 0xdd41d8876884fb)) (q (w 0x8241518272853b 0x217c11b427388c2 0x29c0a842b18e2e 0x3540b642b5815a) (w 0x133424885230dc2 0xa8c05a80b909e2 0x111c07c80f50b06 0x15c40e540f58272))) (q (q (w 0xa940e183f9027a 0x86010864a81f3 0x9520e1c4f10de5 0x88a023c049008e) (w 0x6ae14787030356 0x39c03580c701d9 0x1dc3f880870d92 0x19cc2e4406b865e)) (q (w 0xdd41f5838a81cf 0xff417440ed8766 0x9b431d88090822 0x72e41b83b306ea) (w 0x18e2076c12b01d9 0x72e0e5835b0ac2 0x216a07bc0a101ed 0x792111c1df0bfe)))) (q (q (q (w 0x1d5c20a875d023e 0xdd41d987e904ba 0xd0c007882a823f 0xdd4404811f07fa) (w 0xba20f2c0050766 0x79441b828f8822 0xecc1ba880907fa 0xecc1ba82d683cb)) (q (w 0xb2e0f2826c8547 0x3c20c4c5f70311 0x3b40c9837508c6 0x15740a840f1800a) (w 0x624076819101e2 0xecc1ba8809000a 0xfac43240ed83ca 0xb2c1ad80ec81e3))) (q (q (w 0x3b40f282a281db 0x21a4299818881db 0xdd412e814f0e7a 0x3b40e541e58766) (w 0x47e08f873c81db 0x154a125c24b06a9 0x1722151c3b306ea 0x64c23142cb8196)) (q (w 0xa8c19f80f11046 0x1c4c12383b306ea 0x9b41bc839308ea 0xdd41d983a9000a) (w 0x16640c880f08547 0x10f2167c3b306ea 0x3c40c98463067e 0xb3c1d582470aa6))))) (q (q (q (q (w 0xe4c15184750e26 0x9b41d9837506f2 0x3c60e580ed000a 0x9fc2d887d1001d) (w 0xbc18585950a06 0xe1441583d70066 0x116c2e483431016 0x1400086130516)) (q (w 0x10f2017c67906ea 0x41c10e82010682 0xfa423183890716 0x1c042ca84910326) (w 0x1aa019c6790516 0xa9c20b87cb01e6 0x9fc2d8803310ca 0x172438085950a06))) (q (q (w 0x20dc2f786130516 0xdd40788679005e 0x72c00280010766 0x47c0f2402f81da) (w 0xbe0e5802f0f5a 0x10ec2c3834f0311 0x53c12e824f04aa 0x13ca019c3bb0bca)) (q (w 0x1bc2035c3bb08ea 0x1772076c3bb08ea 0x33c31c40f18516 0xa840f3835b09ae) (w 0x190443087470cfa 0x164c29f85950a06 0x1bc422d80010616 0xf6431d83bb08ea)))) (q (q (q (w 0x1ac31e86450c92 0x1ae1dd859f005e 0x163c38d85fd00b5 0x324181411f8f6a) (w 0x183408f863c8313 0x191431d83670c72 0x47e324802f00d6 0x1e120c9c28d09ad)) (q (w 0x4bc3748151018e 0x174c0e5c0d3052a 0x79612d820f009a 0x83c12d804d0395) (w 0xd4c25387da809b 0x1a0434f828b02ce 0x199a0b3c33906b6 0x40b381cb86ce))) (q (q (w 0xbc33a861b03ca 0x37a0b3c11f00d6 0x1940f2c5150696 0x91e2c2828b0cbe) (w 0x19428a834b10ad 0x7ac342866b021e 0x59c123c001048e 0xa8e017811f04b6)) (q (w 0x1854078c0f10c3d 0x1ac01782a3059f 0x47c12d800102ce 0xb5e16e83588547) (w 0x1940e682ab035d 0x1943528352835f 0x6be19c81ae839b 0xa8e151870702cd)))))) (q (q (q (q (q (w 0xb3a155c7af0b25 0xbc12d80010546 0xa8e0b3811f00d6 0x47c035803b01f5) (w 0xb3e01580008077 0xd6c01d81af02cd 0x59c10c82470077 0x3c40b34247805e)) (q (w 0x1ac01782470c2a 0x83c057812c81e3 0x155c02680d0825b 0x4b400580090162) (w 0xa8c01d80f10002 0x2608f806b005e 0x184a005c04d0b91 0x47c00580010b0a))) (q (q (w 0x24336816700d6 0x260048679005e 0x18ec005c17f0b91 0x13605b84f68077) (w 0x13fc33c828b04fd 0x7a403181710992 0x153a031c66d021e 0x12f4102837100fa)) (q (w 0xb441f984590756 0x221c1c9875b00b2 0x43c032816d0262 0x3641ea804c80b3) (w 0x1b43f8800e809b 0x27c27b803d0a6a 0x20c02c82c9009a 0x42c2e481dd01e6)))) (q (q (q (w 0x129c262850d0e9e 0x43c338863b0726 0x43c0ca80650cba 0xa2c1db80630b62) (w 0xec004866d0cf2 0xedc244403b805e 0x1f5c339403d84ba 0xf42b280330b92)) (q (w 0x9740a785ef076e 0x2431d803b0c26 0xf6073863a8077 0x4bc14a80d30b91) (w 0x96c10785ef007a 0xf631d803b0002 0x155c3c280ab07c1 0x401e820f04b6))) (q (q (w 0xd9c01dc63b0076 0x18e41308488807b 0x241db8219007a 0xd9c167404d82c2) (w 0x136017803b009a 0x38202cc4890e91 0xedc02c406387fe 0x1c7a02cc03b0012)) (q (w 0x1ae19c8189103e 0x1ec0fd80690309 0x1c9c194805b0b56 0x116c2e1806b006e) (w 0xa2c01e863906b6 0x183402c825f0002 0xec00483b7009a 0x1d1201ec649005e))))) (q (q (q (q (w 0x166111804d845e 0x132c264853f09fe 0xec03d824a80d7 0x150c02c406d807a) (w 0x16625684af0a02 0x8a403dc36109ed 0x28402c806b00ca 0xeb202cc7a3013e)) (q (w 0x162035c3fd05ba 0x1661458065021e 0x402c817f0b95 0xf401783930056) (w 0xaf2058c03b0796 0xd542ac8083015a 0x1e9403585bf0196 0x12241ad833900da))) (q (q (w 0xedc01780b10bb6 0xb3a041c03d0012 0x20c32f861100b2 0xf2c01d802f0726) (w 0xcc3eb881480b3 0x15942e380c1018e 0x97400483b70bd6 0x974244803d029e)) (q (w 0x16401e8009076e 0x1c7c05385208067 0x1b43d2806b001e 0xedc244835b0672) (w 0x24335802f007a 0x2601d83670066 0xfb2017c14b0d99 0x84c08e40338372)))) (q (q (q (w 0xf6208838a8077 0x73a02cc1230561 0x1c142c481310d7e 0x58a036c45b0e02) (w 0x12dc24140838406 0x34616e805a8163 0x7640fe81330e29 0xa7c05e81eb0cf2)) (q (w 0x184c32e866d0cea 0xecc1db80090ce2 0x36600a817481a7 0xa3a070c8970cb9) (w 0x16ca078c375076e 0xd9c070802b01a2 0xfb40af402b837a 0xe9c02883110322))) (q (q (w 0xe41a3411d87fa 0x10ec21c82350e3e 0x1f2c3be8281023a 0x8e40de802b0cf2) (w 0x208a015c3b70012 0x664109833b08c6 0xff442880510a6a 0x8e430981b10f96)) (q (w 0xe61ba83b70012 0xe440983fd01e1 0xae0de88350056 0x7ac1ec83210acd) (w 0x19d4336867901a6 0x1ad43da40398c26 0x3841b3803880a3 0xddc06c859f01a2))))))) (q (q (q (q (q (q (w 0x6f4057802b04da 0x9a4333402b8002 0x1e7c40d403981c2 0x1674278852f048a) (w 0x2f414f84210b46 0x70c2d140d38012 0x2f414f842101a6 0xe02069c45b0012)) (q (w 0x1acc1208137085e 0x166c28184f10a8e 0x34c210866d0b46 0xa7c22d80bd0ce2) (w 0xfbc29840d38012 0x184c032829f01a6 0xedc004835b0cba 0x214a06cc02b0cea))) (q (q (w 0x17a4091807904ee 0x1661ba829d00b2 0x17bc03cc2950001 0x38405786de81c3) (w 0x41db825f005e 0xc44019841e805f 0xc8c0f883ff0096 0x10ec057823101c2)) (q (w 0x36412f8059005e 0xedc1ad85ef0002 0xbe33c802b0cea 0x101c019c0ed0001) (w 0x7f4389404b805e 0x101c004839308ea 0x12c30981eb0cf2 0x41c42b4059805e)))) (q (q (q (w 0x2bc02c8281046e 0x12c309806503d6 0xd6c32e80bd0002 0x12e01780090056) (w 0x19400480bd10ad 0xfbc069405983d6 0x1ddc24981310752 0x16408382350876)) (q (w 0x7ac032844f0502 0x12c12f8613015e 0xd6c32e80bd005e 0x401586790012) (w 0x97c309806501be 0x197405e802f0096 0xac000800906b6 0x75a025c367005f))) (q (q (w 0x225c1ba8813028a 0x4004823906b6 0x12c1db802f0056 0x41ad803880b3) (w 0x184201cc02f0056 0xac02c803906b6 0x65c031402b8096 0xbc01580010322)) (q (w 0xe405786e68073 0xe6015800104be 0xdd4091803d1025 0xeec00086f1005e) (w 0xaa017c02b0072 0x2015c02f0066 0x1aa4089402f815e 0xce050805f044a))))) (q (q (q (q (w 0x2d4050810f0e99 0xa7c419873f0836 0x6cc14740398406 0xedc41a83751026) (w 0x344007403d86b6 0x14840c485d68097 0xce41ad871f014e 0xf423a40598096)) (q (w 0xf61ad8059106e 0x2402cc28b0ef9 0x9aa01ec02b007a 0x12e2f7835b0096) (w 0x24101828b00d9 0xecc1ba802b0cf2 0x218201ec03d0096 0x116c14f84210daa))) (q (q (w 0x197440983ef0097 0x24015803d0cd6 0x71405c803880c7 0x12c387829f1066) (w 0xac1c982030516 0x18c32f866b0012 0x165c3494039807a 0xe201ec2a507ea)) (q (w 0x13aa025c67906ce 0x18e145883f0ef2 0xe402580090056 0xae12f80008013) (w 0xe619e80c306a5 0x1cea025c29f0bf5 0x1dc4328406d8dba 0x9d404b40a78b4e)))) (q (q (q (w 0x13e0bb804e815f 0x2068c53f0499 0x32c407860d0096 0x3ec05985bf0192) (w 0x1dd4000404b8c3e 0x12e02587928193 0x186c3a083270a75 0xd43e880a681a7)) (q (w 0xb4428e80d30062 0x16c17380b30186 0x242df80fb1072 0xc602582af0586) (w 0x201ac2130001 0x193415b404b825e 0x15fc2b585830a06 0x29e08d800080b7))) (q (q (w 0x2061c2330001 0x96c00040d38462 0x38611a800081b3 0x2076c2370001) (w 0x29400040ab8156 0x3c61168000814b 0x207dc1210001 0x83c000411384b2)) (q (w 0x47610880008237 0x208fc2930001 0x49c00041218246 0x49e09480008247) (w 0x98a094c21904c1 0x864095412d8432 0x4be3b780008257 0x209bc5510001)))))) (q (q (q (q (q (w 0x155c00041458e42 0x57e3cc80008297 0x20b1c7190001 0x1e54000409b8136) (w 0x5b6396800082cf 0x20bac86d0001 0x224c000417f8c86 0x45608a80008313)) (q (w 0x20cac4550001 0x7fc0004005800a 0x6660f98000832f 0x20d8c2b10001) (w 0x2a4000403b8076 0xc2418682f08003 0x5bc37182f08153 0x31c06085268373))) (q (q (w 0x183a063c5c70183 0x2843c641bd8eda 0x4f40f0870a8387 0x17c16381bc839f) (w 0x13b435186e50142 0x80c35686bf0d8e 0x6f61f8836506d2 0x79c0de85370e81)) (q (w 0xa7c1f881cf0f16 0x47c07041bd8406 0xa140c9411f823a 0x1c419280228327) (w 0x12543fe848503de 0xcdc26f851709b6 0x1c614584688047 0x1c42c9853f0099)))) (q (q (q (w 0xa2c22d877b0446 0x15520e7c66300e3 0xe420ebc139053e 0x21da0ecc3e90246) (w 0x2ba042c08500aa 0x140c15985790d66 0x1b5a057c4450b06 0xbfc37282a10f6e)) (q (w 0xd9439c85f10cb6 0x15dc28186bf0cfa 0x185c22d84450b06 0x15ec2d983050c26) (w 0xc430941dd8c3e 0x1842018c1dd0c3a 0x1632018c03101fa 0x6ec1e8407580ea))) (q (q (w 0x10c35e40fd8f6e 0xa2c02740438e62 0x3fc070404f8612 0x120c11140ff8206) (w 0x5fc018410390de 0x2d405c847682ff 0xe543b084aa83bb 0x1943b9848b01ba)) (q (w 0x165c23841e983d6 0x160c281827a83e7 0x160429f85790d66 0x64c3db87be83fb) (w 0xd9426c82f5015e 0x160c281845b0bce 0x160429f85770d7e 0x62c01840af888a))))) (q (q (q (q (w 0x7fe21d80d28317 0x1cda090c1210061 0x1cd401842058d4e 0x61e0c38030841f) (w 0xae414d81e309ad 0x5f60ef817d0566 0x10ac210830f02a5 0xc9c1ec86c08423)) (q (w 0x86600486608427 0x676293819d0575 0x674112c3670a69 0x30606580c0833b) (w 0x3f2114c3f909c5 0xdcc02040fd837e 0x8b61e180308083 0xc20fbc1f70061))) (q (q (w 0xf0401840a7814e 0x8ce1df80308463 0xc211ac3b50061 0x97401842378772) (w 0x7ee0fd8030848f 0xc20f8c1f10061 0x19c018406980d2 0x3ee07d803080cf)) (q (w 0xc2089c1130061 0x51c018417b82f6 0x5260a48030828f 0xc20a7c14f0061) (w 0x5340184125824a 0xae0158030829b 0xc20c1c1830061 0x61401841818302)))) (q (q (q (w 0x5760b0815c8063 0x992095c1610255 0x584094418582c2 0xaf435d87c68253) (w 0x19641198065057e 0xba20b0c151077a 0x111c2bc86b30fda 0x14840b082f70582)) (q (w 0x966090838c8497 0x304153824704a1 0x87439582010a52 0x116c23385950922) (w 0xd2412c85210516 0xe240db83d70b8a 0x92c32c838d020e 0x96e0b0819d0582))) (q (q (w 0x4ac15780f10911 0xe241c681b704b6 0x674160824b0cb2 0x6dc09540f182c2) (w 0xeaa095c389071a 0x8cc12c4161829e 0x4ae1de812a836f 0x122412380590a51)) (q (w 0x92e0a88521045a 0x147c087806504dd 0xabc04e824b0256 0xb040ce81510a42) (w 0x19642de85208257 0xd9c293412b8256 0xaba095c5350256 0x894293819d005e)))))))) (q (q (q (q (q (q (q (w 0x1124112c12b0cb2 0x96e3db88828497 0x91410481c50421 0xbc07642118482) (w 0x61408280f08483 0x89421f812b059e 0x50a078c5350692 0x90c04780070006)) (q (w 0x2cc3e68157003e 0xe1a4820106b2 0x29c0bd83ed0849 0xaf400180e101a6) (w 0x12bc278851901fe 0x15e435986090f56 0xc2418b85830a06 0x6c0fd822f06de))) (q (q (w 0x11142c0853f049a 0xb040db837f0a3e 0x674095853502a2 0xe11285210672) (w 0x15e4359817703f9 0x160429f836f0612 0xbc07880028037 0x8e4222801b0502)) (q (w 0x14d411285210256 0x102400d824a8007 0xce42908697057a 0x11cc001401b8a6a) (w 0x89421f801b0a52 0x16bc15e40038b8a 0x8dc00182c102c2 0xf3c294401b82a2)))) (q (q (q (w 0x149c0a882370036 0x95a00dc2250006 0x178416a80bd08de 0x8ea078c3730dea) (w 0x3c40ad82f1060e 0xb5428484e90cae 0x160c257812b0a32 0x1bd435585790a8e)) (q (w 0x14ac1b985810a26 0x148422385770036 0x6e11280030a4e 0xf7422c80b109a9) (w 0x36c05b81df0cfa 0x140c28c80550ff2 0x1acc2c184cd095e 0xc29384470af2))) (q (q (w 0x194290845b044a 0x1f4a058c3930036 0x14241b6836b0702 0x2c4295837304ce) (w 0x151c28c80650492 0x1bd435585790d66 0x149c29084470aee 0x147c00d82250006)) (q (w 0x10841ee82108163 0x1b44078c45b053e 0x1afc00d80b1017a 0x15e42bb84f10d66) (w 0x148426784470b06 0x147c11280030a4e 0x1fe411380da8037 0x14ac414806500aa))))) (q (q (q (q (w 0x144c2c184af000a 0x6c0db84470b02 0x5440ce82c10256 0x2c611280030a4e) (w 0x10b4295856f0369 0x6c0db80b10a52 0x4ac11280030a4e 0x14840a8819d0582)) (q (w 0x7dc0f8819e8007 0x16dc35c832a8037 0x4ec01481da8163 0x1c94284849302e2) (w 0x20a403282d50a5e 0x21340f640298e36 0x952058c5b70162 0x90207fc14d0d6e))) (q (q (w 0x81c11041058502 0x4943cd412b813e 0x11fa092c23506ea 0x1afc078413b859a) (w 0x15e42bb84f10d66 0x203411240f18b06 0xdc0a241438e46 0x74c0ae40378156)) (q (w 0x85c062835f04a2 0x55e0a3819e82a3 0x56e00481650cdd 0x87a0aec12102d9) (w 0xc341a64161850e 0x5e408682f482db 0x66a086c1f507be 0x5c60f1872f0532)))) (q (q (q (w 0x5ee15083f90da5 0x1240cf80a70315 0xa024c1830292 0x3e00c8015001e) (w 0x560a680670301 0x44c0a680cd032d 0x3363ef82f48033 0x1f320c0c077001d)) (q (w 0x11142c184af0042 0x1b5c3fd858c8043 0x35425981188317 0x13d208cc4b703ba) (w 0x65e2c18503051a 0x66e0f1828d0ad9 0xab2041c28b0105 0x8cc018419d80c2))) (q (q (w 0x4c00140318242 0xf9a006c017001a 0x40a580c301f6 0x600c81130236) (w 0x4e03281730ff1 0x2d424182990315 0x4c0ea877f03c6 0x160c24881c3095e)) (q (w 0x21a009c203088e 0x3a00bc0f30302 0x5e0fd8017065e 0xf341e484210795) (w 0x1dc13c87ba810f 0x3407980cb065e 0xc7c0be82f480ef 0x8540ab40b586ca)))))) (q (q (q (q (q (w 0x55e12882550342 0x5f628184911059 0x54a0c0c077001d 0xd841cd418b837e) (w 0x6d611a838a8343 0x91c0dfc23108a5 0xa5c0ab80968387 0x8541284157801a)) (q (w 0x74e00682a7033e 0x114329809f0219 0x124c06e840f05e6 0x1c943c0856b0ec6) (w 0x13f427f86ef0e36 0xc9c06f84f509f6 0x116032828b03d6 0x54206fc1b30ae9))) (q (q (w 0x7ca008c0090022 0xb6407b410d87e2 0x49400140f785a6 0x6e2092c339107a) (w 0x1a820a8c4c90a22 0x1d0429c86b30ae6 0x8ba0dcc6770d3a 0x192c28087fd0a7e)) (q (w 0x76e14f88330566 0xdba0eec0590d41 0x1acc2808543009e 0x13e25384ad095e) (w 0x5f41b28369113d 0x165439382a10536 0xa2c380845b0e22 0xca40c085b683db)))) (q (q (q (w 0x1a84145845b0e4e 0x77432386770baa 0x340cf41b98372 0x1e60068078833f) (w 0xa9a0eec00d05ed 0x3440e41f3801a 0x226006808883eb 0x6a0a1c00d0285)) (q (w 0x34024401b801a 0x1261f78150801b 0x5ba0a8c35b0371 0x2d209ac13501fa) (w 0xaac3da40b58f06 0x24345868f0cf6 0x7de109863c82df 0x5bc0fec23108a1))) (q (q (w 0xa7c086416f88ea 0x8461e383cd0796 0x18dc12381f70c91 0xd241938211037a) (w 0x1df432241bd88ea 0x1a7c31b828b048e 0x5bc23a81fd037a 0x7d20b7c1510372)) (q (w 0x6f641c80390276 0x35a0fac0ad0275 0x20ec0ee41f783a2 0x1c20fec03903bb) (w 0x5bc0d7869f0d22 0xdf4360416f82a2 0x6be1f883d90f6a 0xe429a82b50275))))) (q (q (q (q (w 0x5bc0a885c91072 0x6bc33c40398372 0x2433786750cda 0xe60dc816f0072) (w 0xa7c14580831061 0x18fc02c868e8107 0xa7c0e886b082a3 0x175c0fe82fa82df)) (q (w 0x27415780590276 0x6f209dc35b02de 0x13c2e181f7013a 0x4ee1ad813b0c92) (w 0x6be33c80590c75 0xef424482470276 0x19405a80dc8277 0x6042eb40b58632))) (q (q (w 0xce40e680710f8a 0xd2411c83cb06b6 0x4ec1de84890252 0xef424481290016) (w 0x4f4036400b8276 0x76c24185ff07f2 0x4fc0b78033013e 0x1a1432486990406)) (q (w 0x1b0a019c00902a2 0xd9423786f501ee 0x18f42c4831f03ee 0x1c9c388804f0796) (w 0xa2c02c845b0e02 0x240a883490066 0x8b424482470067 0x3de1b286e480db)))) (q (q (q (w 0x6ba036c00b00d9 0x1b41168489048e 0x156403b85d680db 0x7343e280b5013a) (w 0xe4019850f00e2 0x2c0dc835b0672 0xce0dc803900da 0x5e4095838109cd)) (q (w 0x43c1b980e50216 0x12442a4866f0cda 0x16542c783cb099a 0x19e414587010106) (w 0x6e4004834900ca 0x6e401c806d0016 0x1bd4270400b8066 0x6d2019c2d507e2))) (q (q (w 0x2cc42b403986ea 0x2c301867680db 0x1de3bc84a680e3 0xa6014858f0e01) (w 0x197a041c00b01d5 0x84c23a86390386 0x24330808302ca 0x2d61b3800b00e2)) (q (w 0x91c01985890e01 0x20c145815b0c76 0x2d4337800b0cba 0x72a019c0710012) (w 0xcc05ac6750016 0x5cc2ca81768067 0xa2c0f581e9008a 0x1984331808300ca))))))) (q (q (q (q (q (q (w 0x11600580710012 0x20c032828b03c9 0xa2022c033008a 0x19bc14581eb0b0a) (w 0x114005865d0012 0x2d403880830066 0x11f43a981568053 0xd9418f84d309b2)) (q (w 0x27c3888727009e 0x116c145836903da 0x19ac02c8639048e 0x1974038800b0cc6) (w 0x2c33581cf0016 0x19e2005c00b0cba 0xce005836700c6 0xce01985610015))) (q (q (w 0x5a022c3670015 0x210406d85b100a6 0x5e14585c900ee 0x13e24181570e21) (w 0xa2c03b80dd00be 0x14c050804e80a7 0x5c05980b70176 0x2c01480450ce2)) (q (w 0xa2c0388033048e 0x11433740178106 0x1362014c0710012 0x1404414822305fa) (w 0x36c25584ad0a22 0xdac16a80650ece 0x1dec081403386da 0xcc03b80b70176)))) (q (q (q (w 0x101420e40338516 0x6440fc83e900de 0xd9c0198678808b 0x19c400580170052) (w 0x1ec4005c00b06ce 0x5c2b9869e802f 0x2c22285790d66 0x1acc2b98678802f)) (q (w 0x5c00584410af2 0xa62de800a802f 0x37402b805f0059 0x722016c491095e) (w 0xa019c0d510f2 0x70440c404f907a 0x4040d583f70dca 0xb5437a836d06d6))) (q (q (w 0x19ba029c00b02c2 0x56202cc00b003a 0x12bc2ec40638652 0x1c600e85b080df) (w 0x1c40fd88550305 0x13c4370810700de 0x2c22485830922 0x1d32037c2370406)) (q (w 0x1c241bf81c70ab6 0x1afc2c184f10a06 0x80c00584490aee 0x4b403780a1013e) (w 0x2c00b843f00b2 0x1ac00740598c92 0x5c3478237029e 0x1afc043866b00b2))))) (q (q (q (q (w 0x38c00584490aee 0x194437807a80b3 0x4ac26680e5095e 0x111c2c18491021e) (w 0x6cc007406b8016 0x1be335868f002e 0x2c34c80130c91 0x8e4035401380b2)) (q (w 0x16403786850026 0x1fe404f81028027 0x160c257850300aa 0x16434c800b088e) (w 0x18a009c0290026 0x84247402980c2 0x1b8441281a90506 0x13c42bf820301f2))) (q (q (w 0x1afc04386f50922 0x2c22085830aee 0x1e7423686d68043 0x137408b81ef06e6) (w 0x123c0c78141096a 0x3f43ec40598016 0x162035c00b00c7 0x195414182070126)) (q (w 0x21c2488579005a 0x12bc06b80210bb2 0x17c02b858302fa 0x1bd435f806b0b22) (w 0x101c00584410aee 0x722010c013002e 0x120c23e82d90082 0xe62016c48f0a0a)))) (q (q (q (w 0x1ef4159404188de 0x80c07c829f0086 0x722021c09f0142 0x15e282848305b2) (w 0xa6c04b819d00e6 0x140c15982b90542 0x15dc37a8583095e 0x16622085810a26)) (q (w 0x17e04f80a10016 0x160c257802d09a9 0x160428985770dea 0x1bd4031802d8882) (w 0x2c22085770d7e 0x21c02f80638506 0x2c22085770d7e 0x10202fc09f0142))) (q (q (w 0x195425e80db0bda 0x1bd42c184af00fa 0x28400584410aee 0xb640d04041813e) (w 0x68c10e842f0082 0x10c25780750572 0x15dc37a86bf010e 0x6342bf84f10922)) (q (w 0x11042c185030512 0x4c010805f0016 0xb2010c017080e 0x5ec2c185030cfa) (w 0xb622085770d7e 0x160c248805301c5 0xb541cb85790d66 0x2c22085770dea)))))) (q (q (q (q (q (w 0x2c03180588083 0x10c401985f48087 0xae40d1821d0a96 0x140c021828905d6) (w 0x160428985830922 0xe5c05086ab0a12 0x11042bb86f505aa 0x8420380410016)) (q (w 0x3d200bc013002e 0x8600581390896 0x10600b87f90015 0x139c26a80e500ad) (w 0x16042898583099a 0x284032800b0882 0xa6c2c64043813e 0x1d3a029c00b0506))) (q (q (w 0x14c021810903c6 0x133401081350796 0x15dc35f86f50b06 0x104032800b0882) (w 0xbd2010c0170026 0xbf4257836b010a 0x1d4418485831052 0xb541cb85810a26)) (q (w 0x2c22085770dea 0x2e00980170042 0x1082009c0ad0005 0x144c0544017872a) (w 0xe5438e40218b02 0x1c240db819d09da 0x80421d855b0522 0x3840e380750d8e)))) (q (q (q (w 0x140c27886bf0a26 0x160c2bb85810502 0x101c34c84410b1a 0x1060058121053e) (w 0xdd40d982fb036d 0xbc02040438016 0x2c33580430d1e 0x3c0aa868e8083)) (q (w 0x4741728003033e 0x7fc0838123024e 0x26c26680ed01a6 0x2742c685830502) (w 0x1043fc8185088e 0x10fc11c829f0bae 0x16e2020c00b0cd6 0x112401485d70302))) (q (q (w 0x19ac19c80410c92 0x741e282908053 0x106005829f0dfe 0x78402080010c91) (w 0x16c35f81eb03ce 0x1a7c22483270aee 0x2c34c866b0052 0xca000c67906ce)) (q (w 0x1fe416a80db004e 0x160c25780651052 0xa622485810a26 0x7c40a480670061) (w 0x29400140318016 0x44c00c815d02ce 0x13a019c00b0236 0x83a027c339059a))))) (q (q (q (q (w 0x1aba029c00b0056 0x14c09c806503a2 0x1a84004868f06b6 0x50a02bc29f0002) (w 0x36401b80598022 0x14c02b86490236 0x2c00086a106b6 0x15e1ad80528003)) (q (w 0x71c138804909fd 0xd140ec4049853e 0x19e400086ea80bf 0x2c01581be8003) (w 0x484424803880c7 0x18bc12d40398016 0xa7c36b80ef015e 0x15e435985830a06))) (q (q (w 0x116c22285770d7e 0xb3403485d080cf 0x1140cf80310006 0xbc04d811f01e6) (w 0xc600582330242 0x1afc04380670001 0x30a022c4450aee 0x11201ac035014a)) (q (w 0xc5c303404586d2 0x108c03085d9005a 0x47c018801b0b62 0x3bc36383ef005e) (w 0x11cc14f84210b92 0x12bc27885030242 0x1afc2bc86b30b06 0x11142c085130aee)))) (q (q (q (w 0x19c41c9800108b6 0x11433a800b0466 0xb61b480668037 0x400d86630cba) (w 0x10c343801c8037 0x1a4400e40458036 0x19d2022c01b008a 0x6c022866f0086)) (q (w 0x198c00e865c808b 0x210a00dc01b008a 0x19e00e8045853e 0x11142bf856b0832) (w 0x1722034c4070002 0x19bc01c803b024a 0x40908069008a 0x197201cc00b080e))) (q (q (w 0x401c866300ce 0xf3c337401b8036 0xd9c33a8233089a 0xe600d84450aee) (w 0x33c26c819310c5 0x82c19a84e502da 0x1f1c00f832d000e 0x140c06b866500fe)) (q (w 0x14fc2c184af09e2 0x15dc35583630b02 0x400580bd088a 0xfa00fc0390036) (w 0x2f422285830a06 0xe400f801b0ce2 0x1ccc01386228037 0x16dc35c83290bb2))))))))) (q (q (q (q (q (q (q (w 0x10c05c85d50062 0x175200fc00b0036 0x7c06d86b90062 0x25200fc01b0086) (w 0x5ec1b2867d01de 0x1acc35f85010a86 0x129c25284ad095e 0xda414f8695003e)) (q (w 0x4021868d08b6 0x8bc3c8401f8036 0x150c0bd83650566 0x12b425786bf0a02) (w 0x7a013c369094a 0x1a7400d867708e6 0x1fcc066401f8036 0x21cc1ef83650b46))) (q (q (w 0x1a54346810d0dee 0xe6193836908b6 0xdd411a804f04b1 0xa7c2ea809b0072) (w 0x6c33b801f0002 0xd9c00d86690016 0xd200dc01b0cee 0x95c386401f8016)) (q (w 0x18bc0108152806b 0x4e4099823d1032 0x1943fc87c70232 0x110c2c184cd0336) (w 0xe600083790016 0x41c0058105108d 0x160c28184cd0e9e 0x61401c844703d6)))) (q (q (q (w 0x9f201cc01b0472 0x1340b8403b8016 0x130c26586ad0a7e 0x9c35780dd0232) (w 0xa7c0328139100e 0x37c34640278016 0x1a540008379004e 0xfe00d80390cee)) (q (w 0x7ac19380650091 0x6c10d868d06ea 0x19dc01f869d0002 0xd9c01c86690072) (w 0xc200dc0390cee 0x1d0432240318086 0x170c05785ab0062 0x18ec320847306d2))) (q (q (w 0x11142c0853f0c72 0x6c2b080010036 0x77c33e80f68063 0x140c320822f0336) (w 0x11142c0853f0b06 0xc422280650042 0x8600d80010c76 0x60c0c38089008d)) (q (w 0xc6005814d0226 0x2c089802f02b9 0x126c25080be8073 0x19f43e3848f0116) (w 0xf2c3fc819b03be 0x19422485830a06 0xe4000803f8016 0x1162021c01b0042))))) (q (q (q (q (w 0xec26081bb0cfa 0x2dc0058687000e 0x1540cd80db0052 0x133425785030ff2) (w 0x1403284430b06 0x6c01c804306f2 0x1e00580010042 0x2c407f80890029)) (q (w 0xb5401882330d3a 0x59c33482810cb2 0x44c019817f003e 0x14346811b0242) (w 0x2c003801b0c8e 0x60407485b6802b 0x5407082810baa 0x1c323811b0cee))) (q (q (w 0x86005802f0036 0x16dc42280d10995 0x8408385d50302 0x6c3238677002a) (w 0x1a740038669000e 0xfc429e4021800e 0x5401081eb064e 0x191c33b80050d1a)) (q (w 0xd9c00580070036 0x3a002c0070cee 0x1e005809b03ba 0x116c01383c903ad) (w 0x5400385cc802b 0x6c00385c88037 0x6c00385c28037 0x7d402b800906f2)))) (q (q (q (w 0x1e000800506b6 0x197200dc0530009 0x19840008379002a 0x18e400d80050012) (w 0x105c0064021800e 0x30c031838b023a 0x11f4180809d02c6 0x14fc363822f0ffa)) (q (w 0xacc27c85010d5a 0x4540018663053e 0x14015801f0462 0xe2a006c00b0242) (w 0xbc00581631092 0x8c40d88281001a 0x197431c81210056 0x2c00380050042))) (q (q (w 0x18e4330865d002a 0x240008379000e 0x19fc01a4007800a 0x2405e829f06ce) (w 0x4840d88281000e 0x1401582310036 0x3600385610016 0xd9c00280090359)) (q (w 0x1a006c00d000e 0x52a003c00d0ac2 0xd9c005802f018e 0x46c0b383bd0912) (w 0x2c002800701b2 0x3423a8194801b 0x560058007000a 0x6e0a5810700d9)))))) (q (q (q (q (q (w 0x7ac0f4809d028a 0x541ad86610cce 0x36400680650012 0x2c0038039000a) (w 0x5d4017801a801b 0x3200ac00b01b2 0x17c0f9400d86ce 0x172433980c90296)) (q (w 0x46c0b383bd0332 0x34003800501b2 0x3433a401b8016 0x31c064401f8036) (w 0x2433086f7052e 0xd6c02c40218016 0x2c06c811b087e 0x7c0f58020804f))) (q (q (w 0x59c01c80270002 0x1400380d90236 0x5a4372401f8016 0x19f418482fd047e) (w 0xdac0bd875105de 0x12b435f85110a02 0x174c0c484a50956 0x1a2c34886fd00ca)) (q (w 0x86005800901b2 0x52014c1310f1d 0x7c01081eb00ca 0x36408d8167004e) (w 0x4002800d0036 0x600580070072 0x382002c00b0185 0x2c07640078016)))) (q (q (q (w 0x56005802e801b 0x2aa00dc00b0149 0x2c051401f8016 0x9e005811a8043) (w 0x322017c00b025d 0x2c09b40318016 0xd600580788067 0x57a01cc00b0095)) (q (w 0x2c10640438016 0x11e0058290808b 0x52a024c00b059d 0x2c0c4404b8016) (w 0x13e00580d8809b 0x3ea015c00b0055 0x2c08940538016 0x16600580a680af))) (q (q (w 0x6202fc00b114d 0x2c01b40198016 0x12c404888268017 0xbd4104828504e6) (w 0x86433440378dca 0xa04083802e80c7 0x1f0c047845e80d3 0x11c2c8822f06e6)) (q (w 0xb4342819d003a 0x1b1c2ad8087034a 0x1bd435f853f0566 0x15dc2c0850309e2) (w 0x12436b84450b06 0x62a035c001053e 0xe0c36b406d86d2 0xf741b480af04b6))))) (q (q (q (q (w 0x140c22d822f0cfa 0x1afc2bc86b30b06 0x11142c0853f0aee 0x18f4320864900df) (w 0x1ae000804900d6 0xca403082c50c45 0x135426d81ef0e8a 0x18622d82290902)) (q (w 0xe1a036c06d0da5 0xb5c0074071845e 0x14fc03884990166 0x1b42d185a109e2) (w 0x19f40d280610d1a 0x1a5419c81c70566 0x3e000829f0d06 0x1c2402f86ed0041))) (q (q (w 0x12cc23e81c501ba 0x12342698037093a 0xda41ee822f09a2 0x14fc36383650da6) (w 0x1afc2a386b30f02 0x13ec27e85010d5a 0x1a0c34a800f09f2 0x1a84000845b053e)) (q (w 0x4024806b0c8e 0x40248022801f 0x117c1b9801c8043 0x69402383690042) (w 0x1b1c36283650172 0x12bc24b80810566 0x160c2bb850309e2 0xa7c01684450dae)))) (q (q (q (w 0x18e4334865f0cc6 0x3e0008049001e 0xb242c880250c31 0x54c1b98381033a) (w 0x206426a830f0906 0x69405c86790cfa 0x1b5c15980810d8a 0x15e42a385030ce2)) (q (w 0x160c278829f0d8e 0x19dc000866d088a 0x175a007c00f0c76 0xf2c02485cb00de) (w 0x1c200ec0010472 0x6c00940218cfa 0xa0400a800c8027 0x74c14b82b300b2))) (q (q (w 0x160c02182510a06 0x32c024844500ae 0x360008027003a 0x1600f80530009) (w 0x131c001801b0095 0x12402b8019000a 0x40078027001a 0x124037866a801b)) (q (w 0xf2c00686690cbe 0x36000800f0472 0xc00d80c50095 0x9c02b8019000a) (w 0xc01f86788007 0x8e400686770cba 0x19c020400d801e 0x3c0108648801f))))))) (q (q (q (q (q (q (w 0x14fc0f381e1010e 0x160402d85030d7e 0x110419385830aee 0x144038400f801a) (w 0x1be401e8285051a 0xc9c350845b07b2 0x191c34a8683053e 0x3e000800d001e)) (q (w 0x15e435987b50cf1 0x3c3368677088a 0xa007c001001a 0x1f8200cc0010092) (w 0x1b5c03282cb052e 0x6600180270032 0x7ac00c80490ced 0x4006800f0006))) (q (q (w 0x1acc3da866a8007 0x19a432f84430af2 0xe000800d0006 0x36274854d045d) (w 0x13ec1f286ad006d 0x64c15986f909f2 0x36006822905ea 0x3e116802b0911)) (q (w 0xda400640198006 0x19ac22d866306ca 0xa7c32f806306e6 0x360018001087e) (w 0x16406081f30061 0x93a00dc02f0072 0x6c01a81470552 0x3431c80270b8e)))) (q (q (q (w 0x36001802b0032 0x4e129814d0025 0x1406080198066 0xac31b401b804e) (w 0xa7c193810c803b 0x10fc03183d908b6 0x7e000865f0cd6 0x7c31c801b0eb1)) (q (w 0x11d4015801d0cce 0x1972006c003001a 0x18da007c003001e 0x3432e800f08ea) (w 0x124006c0030056 0x50a00dc001001f 0x814122400b8016 0xd4c1a880b305a2))) (q (q (w 0x2a00ec29f0272 0x18ec013804f0022 0x10fc19c835b003a 0x6c337866d06e6) (w 0x400680030012 0xc007865c8007 0x2e1b380038002 0x109c078400d8cf2)) (q (w 0x2f414f86cf04ae 0x1afc2c184f10cda 0xc00584450aee 0x19cc00c400f8002) (w 0x9c2e48057000a 0xccc2d240118016 0x11408884b90866 0x1f3200cc5470906))))) (q (q (q (q (w 0x6405b8335011a 0x154266837306da 0x77c24784d5095e 0x116c2bc86b307ba) (w 0x140c33e86710cda 0xc00584450b06 0x2dc0ea40198002 0xec02e80dc8037)) (q (w 0x6422c801b0906 0x440ef805509aa 0xf74007863b0cfa 0x140c25784cd0d66) (w 0x19b422285830af2 0x2c006845b0ce2 0x912007c0010006 0x1ab435f8257002e))) (q (q (w 0x5e14f8003017a 0x1c0427482290e29 0xc33683730ce2 0x19bc00b85450b12) (w 0x3422d800b0012 0x19cc129401b8002 0x1bd43d085c90262 0x9c005866d0006)) (q (w 0x4c025401d8002 0x2c00280e7004e 0x1ca2002c04f004e 0x9c05982530262) (w 0x1da009c6f5009e 0x7406d80390502 0x13c33683730026 0x2c004866f0006)))) (q (q (q (w 0x1342e440138002 0x140328013094a 0x19dc00d863b009e 0x16005800d001e) (w 0x2f41b581a70131 0x1ea42c184f10fee 0x1afc34d85790d66 0x15fc2b583d90aee)) (q (w 0x19b400280030882 0x4006845b0016 0x5ac02a8458801f 0x640cb822b020e) (w 0x9c008800703d6 0x54140800f0c76 0x1afc2b587a90d36 0x15fc25784cd0d66))) (q (q (w 0x11042c185790aee 0xf6422d86710006 0x2c336800d000a 0x16243da40038002) (w 0x19bc336845b002e 0x2c00186770012 0x1e000800d000a 0x1afc3ce802910e5)) (q (w 0x19bc1f8800d0dea 0x9c002866d0012 0x19dc003863b009e 0x3e000800b0006) (w 0x15143d48069102d 0x1c31d800f0b12 0xc33b80090cde 0x19b4006800507b2)))))) (w 0x10016 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h47 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u109 := (R u110 (R u106 (R u78 Z2362 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2368 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2373 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2374 78) 106) 110)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2652399 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1235,Z2851,Z4010⟩,⟨Z401,Z1500,Z3323,Z4144⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1909 37),Z3618,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1036,(R (R Z2565 u52 52) u58 58),Z3863,Z1036⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u58 58),Z2909,Z4034⟩,⟨(R u12 Z473 12),(R u63 (R u32 Z1562 32) 63),Z3425,(R Z4165 u126 126)⟩,⟨Z923,(R u36 Z2023 36),Z3670,Z923⟩,⟨Z1076,Z2630,Z3885,Z1076⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1364 u28 28) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4059⟩,⟨Z550,(R u101 (R u65 Z1704 65) 101),Z3505,Z550⟩,⟨Z957,(R u110 (R u106 Z2148 106) 110),Z3763,Z957⟩,⟨(R u21 Z1140 21),Z2688,(R Z3964 u15 15),(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1441 u76 76) u96 96),(R u63 (R u57 Z3118 57) 63),Z4126⟩,⟨(R u78 Z645 78),Z1810,Z3564,(R u78 Z645 78)⟩,⟨Z989,(R u47 (R u37 Z2290 37) 47),Z3823,Z989⟩,⟨(R u32 Z1191 32),Z2768,Z3985,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),(R (R Z2880 u52 52) u64 64),(R Z4014 u126 126)⟩,⟨Z405,(R u32 Z1511 32),Z3331,Z4149⟩,⟨Z894,(R u47 (R u37 Z1960 37) 47),Z3639,Z894⟩,⟨Z1040,(R Z2588 u122 122),Z3873,Z1040⟩⟩,⟨⟨(R u1 Z45 1),Z1319,(R u57 Z2924 57),Z4042⟩,⟨(R u106 Z495 106),Z1596,Z3434,(R u106 Z495 106)⟩,⟨Z929,(R u36 Z2029 36),Z3703,Z929⟩,⟨(R u21 Z1081 21),(R Z2642 u123 123),Z3901,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1372,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4063 u126 126)⟩,⟨Z556,(R u36 Z1728 36),Z3512,Z556⟩,⟨Z968,Z2170,Z3778,Z968⟩,⟨(R u21 Z1144 21),(R u37 (R u21 Z2716 21) 37),(R (R Z3972 u15 15) u112 112),(R u21 Z1144 21)⟩⟩,⟨⟨Z179,Z1447,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4130⟩,⟨(R u110 (R u78 Z712 78) 110),(R u36 Z1819 36),Z3572,(R u110 (R u78 Z712 78) 110)⟩,⟨(R Z1010 u28 28),(R u63 (R u47 Z2390 47) 63),Z3828,(R Z1010 u28 28)⟩,⟨(R u32 Z1199 32),Z2792,Z3997,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1268 121),Z2887,Z4024⟩,⟨(R u1 Z417 1),(R Z1525 u14 14),Z3339,Z4154⟩,⟨Z899,(R u101 Z1985 101),Z3656,Z899⟩,⟨(R u85 Z1060 85),(R Z2593 u122 122),Z3877,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1337 u122 122),(R u57 Z2928 57),Z4046⟩,⟨(R u106 Z505 106),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3449,(R u106 Z505 106)⟩,⟨Z936,Z2064,Z3721,Z936⟩,⟨(R u85 Z1104 85),Z2674,(R Z3909 u112 112),(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1390 u123 123),(R (R Z3099 u122 122) u123 123),Z4090⟩,⟨(R Z560 u76 76),Z1765,Z3519,(R Z560 u76 76)⟩,⟨Z972,(R (R Z2217 u111 111) u123 123),Z3784,Z972⟩,⟨(R u85 Z1158 85),(R u101 (R u85 Z2742 85) 101),(R Z3976 u15 15),(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u21 Z1462 21),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4135 u112 112)⟩,⟨(R Z776 u111 111),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3579,(R Z776 u111 111)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2488,Z3833,(R (R Z1015 u28 28) u52 52)⟩,⟨Z1215,(R u63 Z2811 63),Z4001,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,Z2903,Z4029⟩,⟨(R u65 Z447 65),(R u32 Z1554 32),Z3412,(R Z4158 u126 126)⟩,⟨Z908,(R u36 Z2016 36),Z3663,Z908⟩,⟨(R u85 Z1066 85),(R (R Z2616 u52 52) u59 59),Z3881,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1341,(R u121 Z2942 121),Z4055⟩,⟨(R u12 Z520 12),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3496,(R u12 Z520 12)⟩,⟨Z945,(R u121 (R u106 Z2093 106) 121),Z3759,Z945⟩,⟨(R u85 Z1111 85),Z2680,(R Z3916 u126 126),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1422,Z3105,Z4098⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1775 36),Z3540,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z983,(R (R Z2222 u111 111) u123 123),Z3792,Z983⟩,⟨(R u85 Z1170 85),Z2764,Z3981,(R u85 Z1170 85)⟩⟩,⟨⟨Z353,(R u85 Z1482 85),Z3318,(R (R Z4139 u112 112) u126 126)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),Z3614,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1026,Z2541,Z3859,Z1026⟩,⟨Z1224,(R u63 Z2824 63),Z4006,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1239 57),(R Z2856 u127 127),Z4011⟩,⟨Z402,(R u32 Z1501 32),Z3325,Z4145⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),Z3619,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1037,(R (R Z2567 u52 52) u58 58),Z3864,Z1037⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1314 u28 28) u58 58),Z2910,Z4037⟩,⟨(R (R Z484 u14 14) u42 42),(R u63 Z1566 63),Z3427,(R (R Z484 u14 14) u42 42)⟩,⟨Z924,Z2025,Z3689,Z924⟩,⟨(R u21 Z1077 21),Z2636,Z3886,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1365 u28 28) u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4060⟩,⟨Z551,Z1712,Z3508,Z551⟩,⟨Z959,(R u110 (R u106 Z2154 106) 110),Z3764,Z959⟩,⟨(R u21 Z1141 21),Z2691,(R Z3965 u15 15),(R u21 Z1141 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1443 u76 76) u96 96),(R (R (R Z3155 u109 109) u126 126) u127 127),Z4127⟩,⟨(R u78 Z647 78),Z1811,Z3566,(R u78 Z647 78)⟩,⟨Z990,(R u47 Z2383 47),Z3825,Z990⟩,⟨(R u32 Z1193 32),Z2770,Z3986,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1251 57),(R (R Z2881 u52 52) u64 64),Z4017⟩,⟨(R u1 Z408 1),(R u32 Z1513 32),Z3333,Z4150⟩,⟨Z896,(R u37 Z1961 37),Z3641,Z896⟩,⟨Z1041,(R Z2589 u122 122),Z3874,Z1041⟩⟩,⟨⟨Z61,Z1325,(R u57 Z2925 57),Z4043⟩,⟨(R u78 Z502 78),(R (R Z1603 u96 96) u127 127),Z3436,(R u78 Z502 78)⟩,⟨Z930,(R u36 Z2030 36),Z3706,Z930⟩,⟨(R u21 Z1083 21),(R Z2644 u123 123),Z3902,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1375,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4084⟩,⟨Z557,(R (R Z1737 u33 33) u42 42),Z3514,Z557⟩,⟨Z969,(R u47 Z2188 47),Z3780,Z969⟩,⟨Z1154,(R u37 (R u21 Z2719 21) 37),(R Z3973 u15 15),Z1154⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1449 21),(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z4131 u126 126)⟩,⟨(R Z772 u111 111),(R u36 Z1822 36),Z3574,(R Z772 u111 111)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u63 (R u47 Z2394 47) 63),Z3829,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u32 Z1200 32),(R (R Z2803 u102 102) u126 126),Z3998,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1271 121),Z2889,(R Z4025 u112 112)⟩,⟨(R u1 Z421 1),(R u78 Z1532 78),Z3341,Z4155⟩,⟨Z903,(R u101 Z1996 101),Z3658,Z903⟩,⟨(R u85 Z1062 85),Z2594,Z3878,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1338 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4047⟩,⟨Z512,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3488,Z512⟩,⟨Z941,(R u57 Z2076 57),Z3722,Z941⟩,⟨(R u85 Z1107 85),Z2675,Z3913,(R u85 Z1107 85)⟩⟩,⟨⟨Z141,(R Z1391 u123 123),(R (R Z3100 u122 122) u123 123),Z4093⟩,⟨(R Z561 u76 76),(R u36 Z1771 36),Z3521,(R Z561 u76 76)⟩,⟨Z980,(R (R Z2219 u111 111) u123 123),Z3786,Z980⟩,⟨(R u85 Z1166 85),(R u101 (R u85 Z2745 85) 101),(R Z3977 u15 15),(R u85 Z1166 85)⟩⟩,⟨⟨Z331,Z1470,(R (R (R (R Z3313 u96 96) u112 112) u126 126) u127 127),(R Z4136 u112 112)⟩,⟨(R u78 Z805 78),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3591,(R u78 Z805 78)⟩,⟨Z1016,(R u57 Z2490 57),Z3835,Z1016⟩,⟨Z1218,(R u63 Z2814 63),Z4002,Z1218⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1305,Z2906,Z4030⟩,⟨Z455,(R u63 (R u32 Z1557 32) 63),Z3415,(R Z4159 u126 126)⟩,⟨Z920,(R u36 Z2017 36),Z3665,Z920⟩,⟨(R u85 Z1068 85),(R (R Z2618 u52 52) u59 59),Z3882,(R u85 Z1068 85)⟩⟩,⟨⟨Z87,Z1352,(R u121 Z2943 121),(R Z4056 u112 112)⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1692 65) 101),Z3498,(R u12 Z521 12)⟩,⟨Z946,(R u121 (R u106 Z2100 106) 121),Z3760,Z946⟩,⟨(R u21 Z1130 21),Z2682,(R Z3961 u15 15),(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z152 12),Z1424,(R u63 (R u57 Z3106 57) 63),(R Z4100 u126 126)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1785,Z3545,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z984,(R u106 Z2252 106),Z3810,Z984⟩,⟨Z1180,Z2765,Z3982,Z1180⟩⟩,⟨⟨Z372,(R u85 Z1488 85),Z3319,Z4141⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u109 109),Z3615,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1030,Z2551,Z3860,Z1030⟩,⟨Z1227,Z2829,Z4007,Z1227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R Z2858 u127 127),Z4012⟩,⟨Z403,(R u32 Z1504 32),Z3327,(R Z4146 u126 126)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1958,Z3620,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1038,Z2583,Z3866,Z1038⟩⟩,⟨⟨(R u1 Z43 1),Z1315,Z2911,Z4040⟩,⟨(R u78 Z491 78),(R u63 Z1571 63),Z3432,(R u78 Z491 78)⟩,⟨Z925,Z2026,Z3697,Z925⟩,⟨(R u21 Z1078 21),Z2639,Z3899,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1366 u28 28) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4061⟩,⟨Z554,(R u36 Z1724 36),Z3509,Z554⟩,⟨Z962,(R u106 Z2158 106),Z3775,Z962⟩,⟨(R u21 Z1142 21),Z2700,(R Z3968 u15 15),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1445 u76 76) u96 96),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4128⟩,⟨(R u110 (R u78 Z701 78) 110),(R Z1813 u100 100),Z3568,(R u110 (R u78 Z701 78) 110)⟩,⟨Z992,(R u63 (R u47 Z2385 47) 63),Z3826,Z992⟩,⟨(R u32 Z1196 32),Z2771,Z3990,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1256,(R (R Z2884 u52 52) u64 64),Z4018⟩,⟨(R u1 Z414 1),(R u32 Z1515 32),Z3334,Z4151⟩,⟨Z897,(R u47 (R u37 Z1969 37) 47),Z3653,Z897⟩,⟨(R u21 Z1044 21),(R Z2591 u122 122),Z3875,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1328,(R u57 Z2926 57),Z4044⟩,⟨(R u106 (R u78 Z503 78) 106),(R u32 Z1608 32),Z3437,(R u106 (R u78 Z503 78) 106)⟩,⟨Z932,Z2035,Z3716,Z932⟩,⟨(R u21 Z1085 21),(R Z2645 u123 123),Z3905,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1384,Z3097,(R Z4086 u112 112)⟩,⟨Z558,(R u106 Z1758 106),Z3515,Z558⟩,⟨Z970,(R (R Z2194 u44 44) u59 59),Z3782,Z970⟩,⟨(R u85 Z1156 85),(R u37 (R u21 Z2720 21) 37),(R Z3974 u15 15),(R u85 Z1156 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1452 21),(R u63 Z3226 63),(R Z4133 u112 112)⟩,⟨(R Z773 u111 111),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3577,(R Z773 u111 111)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u63 (R u47 Z2399 47) 63),Z3830,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u32 Z1202 32),(R (R Z2804 u102 102) u126 126),(R Z3999 u112 112),(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1274 121),Z2894,Z4026⟩,⟨(R u65 Z434 65),(R u78 Z1543 78),Z3385,Z4156⟩,⟨Z904,(R u101 Z1997 101),Z3660,Z904⟩,⟨(R u85 Z1064 85),Z2613,Z3879,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1339 u122 122),(R u121 Z2940 121),(R Z4048 u126 126)⟩,⟨(R u12 Z515 12),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3491,(R u12 Z515 12)⟩,⟨Z943,(R u57 Z2080 57),Z3756,Z943⟩,⟨(R u85 Z1108 85),Z2677,Z3914,(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1392 u123 123),(R (R Z3101 u122 122) u123 123),Z4094⟩,⟨(R u12 Z567 12),(R u36 Z1773 36),Z3524,(R u12 Z567 12)⟩,⟨Z981,(R Z2220 u123 123),Z3787,Z981⟩,⟨(R u85 Z1167 85),(R u101 (R u85 Z2746 85) 101),(R Z3978 u15 15),(R u85 Z1167 85)⟩⟩,⟨⟨Z334,(R u85 Z1475 85),(R (R (R (R Z3314 u96 96) u112 112) u126 126) u127 127),(R Z4137 u112 112)⟩,⟨Z830,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3598,Z830⟩,⟨Z1020,(R u121 Z2516 121),Z3854,Z1020⟩,⟨Z1220,(R u63 Z2815 63),Z4003,Z1220⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1310 u28 28) u58 58),Z2907,Z4031⟩,⟨Z459,(R u32 Z1558 32),Z3417,Z4162⟩,⟨Z921,Z2019,Z3666,Z921⟩,⟨(R u85 Z1069 85),(R (R Z2619 u52 52) u59 59),Z3883,(R u85 Z1069 85)⟩⟩,⟨⟨Z88,Z1358,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4057⟩,⟨(R u12 Z522 12),(R u101 (R u65 Z1698 65) 101),Z3500,(R u12 Z522 12)⟩,⟨Z954,(R u121 Z2106 121),Z3761,Z954⟩,⟨(R u21 Z1131 21),Z2684,(R Z3962 u15 15),(R u21 Z1131 21)⟩⟩,⟨⟨(R u12 Z155 12),Z1429,(R u57 Z3111 57),(R Z4124 u112 112)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1808,Z3546,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z985,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3820,Z985⟩,⟨Z1182,Z2766,Z3983,Z1182⟩⟩,⟨⟨(R Z375 u16 16),(R u85 Z1490 85),Z3321,Z4142⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),Z3616,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1032,(R (R Z2562 u52 52) u58 58),Z3861,Z1032⟩,⟨(R Z1230 u96 96),Z2838,Z4008,(R Z1230 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u57 Z1245 57),Z2859,(R Z4013 u126 126)⟩,⟨Z404,Z1507,Z3328,Z4148⟩,⟨Z883,(R u37 Z1959 37),Z3632,Z883⟩,⟨Z1039,Z2586,Z3868,Z1039⟩⟩,⟨⟨(R u1 Z44 1),Z1316,(R u57 Z2923 57),(R Z4041 u112 112)⟩,⟨(R u106 (R u78 Z492 78) 106),Z1591,Z3433,(R u106 (R u78 Z492 78) 106)⟩,⟨Z927,(R u36 Z2028 36),Z3701,Z927⟩,⟨(R u21 Z1080 21),(R Z2641 u123 123),Z3900,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1369,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4062⟩,⟨Z555,(R u36 Z1725 36),Z3510,Z555⟩,⟨Z967,(R (R u106 Z2167 106) u122 122),Z3776,Z967⟩,⟨(R u21 Z1143 21),(R u37 (R u21 Z2710 21) 37),(R Z3971 u15 15),(R u21 Z1143 21)⟩⟩,⟨⟨Z173,(R (R Z1446 u76 76) u96 96),(R (R Z3180 u58 58) u64 64),Z4129⟩,⟨(R u110 (R u78 Z706 78) 110),(R Z1814 u100 100),Z3570,(R u110 (R u78 Z706 78) 110)⟩,⟨Z1001,(R u63 (R u47 Z2388 47) 63),Z3827,Z1001⟩,⟨(R u32 Z1197 32),Z2777,Z3992,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1265 121),(R (R Z2885 u52 52) u64 64),Z4021⟩,⟨(R u1 Z415 1),Z1518,Z3337,(R Z4152 u126 126)⟩,⟨Z898,(R u47 (R u37 Z1972 37) 47),Z3654,Z898⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2592 u122 122),Z3876,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1336 u122 122),(R u57 Z2927 57),Z4045⟩,⟨(R u106 (R u78 Z504 78) 106),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z3439,(R u106 (R u78 Z504 78) 106)⟩,⟨Z933,Z2047,Z3719,Z933⟩,⟨(R u85 Z1103 85),(R Z2646 u123 123),Z3908,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1389 u123 123),Z3098,Z4088⟩,⟨(R Z559 u76 76),(R (R Z1761 u100 100) u102 102),Z3517,(R Z559 u76 76)⟩,⟨Z971,Z2205,Z3783,Z971⟩,⟨(R u85 Z1157 85),(R u101 (R u85 Z2736 85) 101),(R Z3975 u15 15),(R u85 Z1157 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1456 21),(R u63 (R u47 Z3231 47) 63),(R Z4134 u112 112)⟩,⟨(R Z775 u111 111),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3578,(R Z775 u111 111)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3832,(R (R Z1014 u28 28) u52 52)⟩,⟨Z1205,Z2806,(R Z4000 u112 112),Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),Z2900,Z4028⟩,⟨(R u65 Z441 65),Z1553,Z3399,Z4157⟩,⟨Z906,Z2011,Z3661,Z906⟩,⟨(R u85 Z1065 85),(R (R Z2615 u52 52) u59 59),Z3880,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1340 u122 122),(R u121 Z2941 121),Z4052⟩,⟨(R u12 Z516 12),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3495,(R u12 Z516 12)⟩,⟨Z944,(R (R Z2086 u33 33) u42 42),Z3758,Z944⟩,⟨(R u85 Z1109 85),Z2678,Z3915,(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R Z1393 u123 123),(R (R Z3102 u122 122) u123 123),Z4096⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u36 Z1774 36),Z3525,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z982,(R (R Z2221 u111 111) u123 123),Z3789,Z982⟩,⟨(R u85 Z1168 85),Z2753,(R (R Z3979 u15 15) u126 126),(R u85 Z1168 85)⟩⟩,⟨⟨Z335,(R u85 Z1478 85),Z3317,(R Z4138 u112 112)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3613,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1022,Z2537,Z3858,Z1022⟩,⟨Z1221,(R u63 Z2823 63),Z4004,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1311 u28 28) u58 58),Z2908,(R Z4032 u126 126)⟩,⟨(R u12 Z462 12),(R u63 (R u32 Z1560 32) 63),Z3420,(R Z4163 u126 126)⟩,⟨Z922,(R u36 Z2022 36),Z3668,Z922⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2626,Z3884,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1363 u28 28) u59 59),Z3052,Z4058⟩,⟨(R Z538 u15 15),(R u101 (R u65 Z1703 65) 101),Z3501,(R Z538 u15 15)⟩,⟨Z956,(R u106 Z2145 106),Z3762,Z956⟩,⟨(R u21 Z1133 21),Z2686,(R Z3963 u15 15),(R u21 Z1133 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1435,(R u57 Z3112 57),Z4125⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1809,Z3557,(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z988,(R u47 (R u37 Z2287 37) 47),Z3821,Z988⟩,⟨(R u32 Z1187 32),Z2767,Z3984,(R u32 Z1187 32)⟩⟩,⟨⟨Z400,(R u85 Z1493 85),Z3322,Z4143⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),Z3617,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1033,(R (R Z2563 u52 52) u58 58),Z3862,Z1033⟩,⟨(R Z1232 u96 96),Z2839,Z4009,(R Z1232 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
