import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139647641436176) (lf 548869) (lf 548869)) (lf 35737416622097) (lf 123709085556881) (lf 679987)) (node (node (lf 113809185431687) (lf 12080144436) (lf 113809185431687) (lf 113809185431687)) (lf 94905178124558541550665754) (lf 53332555767885) (lf 3162371)) (node (node (lf 1279072875734867980) (lf 138552827412566) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1441187619047702576) (lf 1062977070778040484) (lf 3473719)) (node (lf 783718705347707014) (lf 1695949) (lf 110016382146554406048989228) (lf 3539297))) (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 106114751766673) (lf 981902380672499858) (lf 17114783959)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35738221977645) (lf 139103053766813) (lf 3178765)) (node (node (lf 87971266216078) (lf 139653278580836) (lf 87971266216078) (lf 87971266216078)) (lf 1728707) (lf 13208364209366475784230) (lf 3522881)) (node (lf 1417379) (lf 7315496973) (lf 1957999) (lf 3178861))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 837768498751226002) (lf 119311441649815) (lf 16846119099)) (node (node (lf 98966516703364) (lf 15301640259) (lf 98966516703364) (lf 98966516703364)) (lf 139101174472885) (lf 12913288357932669026382) (lf 3375389)) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (lf 5839118407) (lf 7584161893) (lf 3342667)) (node (lf 7315234829) (lf 7449747535) (lf 140203773452495) (lf 3391859))) (node (node (node (lf 73733) (lf 12080971828) (lf 73733) (lf 73733)) (lf 170428463464470) (lf 6376087635) (lf 139104060407996)) (node (node (lf 18790662152) (lf 15033172052) (lf 18790662152) (lf 18790662152)) (lf 8523358271) (lf 123709823778976) (lf 3326251)) (node (lf 99517145063557) (lf 5436399625) (lf 893035) (lf 3539287)) (node (lf 4228243471) (lf 7583965263) (lf 111225344864161882050265136) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 62126769446929) (lf 1008921229322190992) (lf 2023635)) (node (node (lf 13892968591) (lf 123157382692916) (lf 13892968591) (lf 13892968591)) (lf 12819325107) (lf 53332555702301) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 15033262176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575613) (lf 1892455) (lf 3391803)) (node (lf 11342766217) (lf 1794255) (lf 132507057823949) (lf 3391845))) (node (node (node (lf 9463472261) (lf 12080021539) (lf 9463472261) (lf 9463472261)) (lf 132504104607913) (lf 186922681647172) (lf 136905708339416)) (node (node (lf 10109185075051814371347) (lf 12885778496) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 68723839311917) (lf 139103053652125) (lf 3457297)) (node (node (lf 104463940632718) (lf 16644882534) (lf 104463940632718) (lf 104463940632718)) (lf 6778626117) (lf 127008828350631) (lf 3342663)) (node (lf 1532079) (lf 15906513101) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 169328817643570) (lf 972895731106496662) (lf 68726792364093)) (node (node (lf 188423) (lf 876611) (lf 188423) (lf 188423)) (lf 103915996946589) (lf 1585320401457348688) (lf 3178789)) (node (node (lf 1351843) (lf 139654889193596) (lf 1351843) (lf 1351843)) (lf 6912794631) (lf 128108608659625) (lf 3342673)) (node (lf 12684992677) (lf 7449862223) (lf 9372026984762366017710) (lf 3252619))) (node (node (node (lf 15944059559941) (lf 1376340) (lf 15944059559941) (lf 15944059559941)) (lf 12953493673) (lf 16846135515) (lf 69826438225983)) (node (node (lf 1270064576834265106) (lf 1925204) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 11732696719620923932718) (lf 6913040483) (lf 3244337)) (node (lf 125905692565637) (lf 7047094281) (lf 1941739) (lf 3342685)) (node (lf 11879702695) (lf 7583965261) (lf 132507192107185) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 10469670940) (lf 1204359) (lf 1204359)) (lf 97318524493969) (lf 6107603027) (lf 1859795)) (node (node (lf 44531361882121) (lf 15772057652) (lf 44531361882121) (lf 44531361882121)) (lf 16845856923) (lf 68725718556701) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 138553498501216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 869299194305052832) (lf 57731273252903) (lf 3309885)) (node (lf 15637815465) (lf 5436448837) (lf 132507057627309) (lf 3539301))) (node (node (node (lf 10000375941) (lf 548899) (lf 10000375941) (lf 10000375941)) (lf 434227) (lf 52232641470535) (lf 8389615675)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 53332690034775) (lf 3424537)) (node (node (lf 12953329809) (lf 16108052592) (lf 12953329809) (lf 12953329809)) (lf 6778560517) (lf 8781695141208057757862) (lf 3457353)) (node (lf 1417261) (lf 13758931085) (lf 69826438094895) (lf 3375473))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 12148170917) (lf 1108003719927611542) (lf 14020088513050138345532)) (node (node (lf 5838659591) (lf 16107724912) (lf 5838659591) (lf 5838659591)) (lf 7084401006900703232156) (lf 193520556818512) (lf 3227943)) (node (lf 1351717) (lf 118211393151111) (lf 136905372803301) (lf 3473749)) (node (lf 8707709976289488437388) (lf 16040730831) (lf 1974385) (lf 3375485))) (node (node (node (lf 86321394720901) (lf 15436415078) (lf 86321394720901) (lf 86321394720901)) (lf 12886376616) (lf 1126020867820241050) (lf 1720444884026638398)) (node (node (lf 120407060603027) (lf 17046683732) (lf 120407060603027) (lf 120407060603027)) (lf 140200686117039) (lf 1876069) (lf 3391797)) (node (lf 8412490009117514285188) (lf 1477237857080344584) (lf 1941613) (lf 3293535)) (node (lf 12819226791) (lf 6510223377) (lf 1085498367919390896) (lf 105562780467216)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 132503030849681) (lf 6107586579) (lf 17114800375)) (node (node (lf 114908697059469) (lf 139650057355316) (lf 114908697059469) (lf 114908697059469)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 3490053)) (node (node (lf 10403111055) (lf 15772450916) (lf 10403111055) (lf 10403111055)) (lf 680003) (lf 13208364209916567371846) (lf 3408193)) (node (lf 483373) (lf 6241755205) (lf 139104127393965) (lf 3457383))) (node (node (node (lf 13221798021) (lf 1335380) (lf 13221798021) (lf 13221798021)) (lf 417811) (lf 1540278906820018198) (lf 16980599003)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 139101174472891) (lf 69825498701903) (lf 3162395)) (node (node (lf 123705863938193) (lf 16913358972) (lf 123705863938193) (lf 123705863938193)) (lf 125358017388738) (lf 1908841) (lf 3195211)) (node (lf 7315267629) (lf 8707854109071898083468) (lf 132507192058031) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228276263) (lf 16644833497) (lf 139105000063196)) (node (node (lf 18790662152) (lf 16913031292) (lf 18790662152) (lf 18790662152)) (lf 1564735) (lf 123709622460577) (lf 3195179)) (node (lf 10773348927599370608674) (lf 1035941177349128326) (lf 1117024664621465828) (lf 3408215)) (node (lf 7449485359) (lf 16040714383) (lf 62129722695729) (lf 3506557))) (node (node (node (lf 112710479093893) (lf 2031784) (lf 112710479093893) (lf 112710479093893)) (lf 4228358203) (lf 53332555816989) (lf 140204511772862)) (node (node (lf 1286173) (lf 14362173526) (lf 1286173) (lf 1286173)) (lf 1144019871287689390) (lf 13134550210374361710628) (lf 3522869)) (node (lf 10847144907794593103878) (lf 647235) (lf 68727060930637) (lf 3440993)) (node (lf 16040583343) (lf 132506252353743) (lf 1007699) (lf 123154966773776))))) (node (node (node (node (node (lf 155655) (lf 10469269532) (lf 155655) (lf 155655)) (lf 62126769446959) (lf 132505178579089) (lf 1666398938913718322)) (node (node (lf 11745239183) (lf 13087703092) (lf 11745239183) (lf 11745239183)) (lf 12819341499) (lf 68725987057749) (lf 3187075)) (node (node (lf 88521223397525) (lf 139652339056726) (lf 88521223397525) (lf 88521223397525)) (lf 175926223028284) (lf 1044961022799544484) (lf 3506487)) (node (lf 1035923583015338118) (lf 1679555) (lf 110016824881924623630434348) (lf 3228003))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 132504104607917) (lf 51132995625029) (lf 16577781975)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738221977629) (lf 139103322218701) (lf 3244301)) (node (node (lf 104464343318678) (lf 15435915366) (lf 104464343318678) (lf 104464343318678)) (lf 1859779) (lf 131407277777095) (lf 3547567)) (node (lf 1532077) (lf 100344827939109294114897932) (lf 69826572574823) (lf 3244397))) (node (node (node (lf 4764803079) (lf 15301640227) (lf 4764803079) (lf 4764803079)) (lf 1482805) (lf 135804250415255) (lf 9372081034554964132026)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 106115557073053) (lf 12913288357382577635406) (lf 3440925)) (node (node (lf 319523) (lf 139654083887216) (lf 319523) (lf 319523)) (lf 6912860231) (lf 1621357445551800420) (lf 3391821)) (node (lf 11879686309) (lf 6375989319) (lf 140203773452463) (lf 3473779))) (node (node (node (lf 139273) (lf 12886278208) (lf 139273) (lf 139273)) (lf 170427658059798) (lf 8255168603) (lf 2089087)) (node (node (lf 2293768) (lf 15301640276) (lf 2293768) (lf 2293768)) (lf 69823350956079) (lf 123709555343520) (lf 3457327)) (node (lf 125906229469349) (lf 7047012361) (lf 909419) (lf 3178845)) (node (lf 7449600047) (lf 62128917192783) (lf 13577312605488510795824) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 11215908654132681342992) (lf 1080978823360118928) (lf 2056419)) (node (node (lf 927837190414786694) (lf 125356405981236) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819325083) (lf 68725987057693) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 15772418144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953575601) (lf 57731273482279) (lf 3440955)) (node (lf 11879653541) (lf 1794243) (lf 132507057823917) (lf 3424613))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (lf 132503030800529) (lf 1531274456545771588) (lf 2056315)) (node (node (lf 10134659219) (lf 15772155968) (lf 10134659219) (lf 10134659219)) (lf 68723839311901) (lf 1135030266232520908) (lf 3522835)) (node (node (lf 10805813393) (lf 138553901154406) (lf 10805813393) (lf 10805813393)) (lf 5167947781) (lf 131407143297191) (lf 3375433)) (node (lf 1925295) (lf 14027432077) (lf 69826572574767) (lf 3285391))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 169328347856932) (lf 1108004270019068054) (lf 1711436586065690716)) (node (node (lf 5838659591) (lf 1925187) (lf 5838659591) (lf 5838659591)) (lf 139100905971885) (lf 1585320401457348688) (lf 3227941)) (node (lf 1368227) (lf 56630687883271) (lf 136905372803303) (lf 3375445)) (node (lf 15906218149) (lf 7449731087) (lf 8855513644349823500462) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 14362673238) (lf 42333143965709) (lf 42333143965709)) (lf 16711688373) (lf 14832853147) (lf 1720444884832075870)) (node (node (lf 10537361555) (lf 16107044948) (lf 10537361555) (lf 10537361555)) (lf 12953575611) (lf 106993846205060452603936802) (lf 3309873)) (node (lf 125906229436549) (lf 1477237857751449668) (lf 1958123) (lf 3211615)) (node (lf 12819243183) (lf 62128917192781) (lf 132507057856721) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 132503030849705) (lf 5704933395) (lf 1859763)) (node (node (lf 44533509398537) (lf 131953475846196) (lf 44533509398537) (lf 44533509398537)) (lf 9224227824150620029082) (lf 68725718491165) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 61029808365607) (lf 3277119)) (node (lf 15637749897) (lf 6241787981) (lf 139104127590605) (lf 3359079))) (node (node (node (lf 13221601413) (lf 1335363) (lf 13221601413) (lf 13221601413)) (lf 3959857203) (lf 52232641372183) (lf 8523833435)) (node (node (lf 12013756563) (lf 139650862661696) (lf 12013756563) (lf 12013756563)) (lf 95509714830349899919622172) (lf 69825498701915) (lf 3473689)) (node (node (lf 15100813457) (lf 2031723) (lf 15100813457) (lf 15100813457)) (lf 55531042086981) (lf 9076843046387410583718) (lf 3490121)) (node (lf 3288703013) (lf 15906611405) (lf 110620845065368920025317422) (lf 3408241))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 12685058213) (lf 136904298930391) (lf 1711436585126035516)) (node (node (lf 14429642899) (lf 2031683) (lf 14429642899) (lf 14429642899)) (lf 9298023808194401697964) (lf 193520556802128) (lf 3309863)) (node (lf 55528894341157) (lf 127007486173319) (lf 132506789388457) (lf 3490133)) (node (lf 1433647) (lf 14027448463) (lf 62129856946225) (lf 3391869))) (node (node (node (lf 95118293082253) (lf 1376363) (lf 95118293082253) (lf 95118293082253)) (lf 16644571316) (lf 1810525) (lf 14093884496544365527102)) (node (node (lf 14698111123) (lf 123159664394326) (lf 14698111123) (lf 14698111123)) (lf 17114341567) (lf 59930430971941) (lf 3424565)) (node (lf 1368103) (lf 1477237857751449608) (lf 68727060930661) (lf 3318163)) (node (lf 11745419407) (lf 7583965201) (lf 1085498367650955440) (lf 9664225296)))) (node (node (node (node (lf 873787397950718084) (lf 10469859356) (lf 873787397950718084) (lf 873787397950718084)) (lf 106114751766697) (lf 14698602707) (lf 16712130791)) (node (node (lf 6493974569610265067656) (lf 12885450816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311931) (lf 105181121517887267174711324) (lf 3514795)) (node (node (lf 12819062935) (lf 131956697071716) (lf 12819062935) (lf 12819062935)) (lf 811075) (lf 13208364209916567371814) (lf 3440961)) (node (lf 483375) (lf 7315497029) (lf 8855504637150434525356) (lf 3506535))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550840499) (lf 1540282755446259734) (lf 16980598971)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (lf 103916399665309) (lf 69825364451415) (lf 3244315)) (node (node (lf 123708011454621) (lf 17046683755) (lf 123708011454621) (lf 123708011454621)) (lf 112163408068740) (lf 62129454243941) (lf 3244363)) (node (lf 4094009381) (lf 1695823) (lf 140203907735759) (lf 3506545))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 3422871575) (lf 1794139) (lf 139105000063164)) (node (node (lf 18790662152) (lf 17046683715) (lf 18790662152) (lf 18790662152)) (lf 4362592315) (lf 123709823844560) (lf 3244331)) (node (lf 10773348923200854310916) (lf 5436399685) (lf 1080992019110461608) (lf 3424599)) (node (lf 4228243495) (lf 1071971074416623758) (lf 62129722499121) (lf 3539325))) (node (node (node (lf 918828892453707908) (lf 16912810108) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094124083) (lf 68725718605909) (lf 140204511707326)) (node (node (lf 1279055281468424204) (lf 15772336214) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 1581121) (lf 13134568226422339960868) (lf 3359031)) (node (lf 127005338443943) (lf 745551) (lf 68727060930605) (lf 3473761)) (node (lf 16040452239) (lf 123709085573265) (lf 1007667) (lf 125353990062096))))) (node (node (node (node (node (lf 548871) (lf 10940022812) (lf 548871) (lf 548871)) (lf 35737416605713) (lf 132506252353681) (lf 2056439)) (node (node (lf 13892722831) (lf 12080283700) (lf 13892722831) (lf 13892722831)) (lf 12685107355) (lf 53332555767837) (lf 3195139)) (node (node (lf 121506572230797) (lf 125359358771296) (lf 121506572230797) (lf 121506572230797)) (lf 175926223028272) (lf 1062975421309026468) (lf 3522871)) (node (lf 11342766245) (lf 1794253) (lf 110016824868412175078228012) (lf 3342691))) (node (node (node (lf 4630814725) (lf 1376291) (lf 4630814725) (lf 4630814725)) (lf 132503030833297) (lf 1531274456545771588) (lf 16712130793)) (node (node (lf 7674638256168252833928) (lf 125357211287616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311925) (lf 123709890863261) (lf 3293453)) (node (node (lf 104464343318670) (lf 15772467302) (lf 104464343318670) (lf 104464343318670)) (lf 1613893) (lf 128108608413863) (lf 3211591)) (node (lf 1925293) (lf 14027432133) (lf 62129856897103) (lf 3309933))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 1387141674136125476) (lf 118211661586583) (lf 2072701)) (node (node (lf 188435) (lf 15435874371) (lf 188435) (lf 188435)) (lf 139101174472877) (lf 1843297) (lf 3490077)) (node (node (lf 417827) (lf 16913465468) (lf 417827) (lf 417827)) (lf 6912925767) (lf 132506789404901) (lf 3359055)) (node (lf 12685025453) (lf 7449731143) (lf 131407143362735) (lf 3506547))) (node (node (node (lf 92918464454791) (lf 1376323) (lf 92918464454791) (lf 92918464454791)) (lf 170428463366166) (lf 6376087579) (lf 69827243663455)) (node (node (lf 1269787) (lf 15435874388) (lf 1269787) (lf 1269787)) (lf 8523341883) (lf 1013430876934635680) (lf 3178801)) (node (lf 125905424130181) (lf 5436383241) (lf 876643) (lf 3277149)) (node (lf 7449468943) (lf 53331750412305) (lf 13577312605488242360368) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (lf 11216124826914795126800) (lf 1728595) (lf 2056403)) (node (node (lf 1187857) (lf 126455917625396) (lf 1187857) (lf 1187857)) (lf 16845889723) (lf 68725718556749) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12953559217) (lf 61029942616135) (lf 3244349)) (node (lf 11342749833) (lf 1053962173398220994) (lf 139104396091597) (lf 3457381))) (node (node (node (lf 11074084997) (lf 12885426211) (lf 11074084997) (lf 11074084997)) (lf 132504104607889) (lf 186923151433796) (lf 8523849851)) (node (node (lf 10403094675) (lf 131954281152576) (lf 10403094675) (lf 10403094675)) (lf 33538661785629) (lf 1008927827197264028) (lf 3375385)) (node (node (lf 12953329821) (lf 139653412798566) (lf 12953329821) (lf 12953329821)) (lf 6778691653) (lf 9076870068535266394310) (lf 3408201)) (node (lf 1532067) (lf 14832738501) (lf 69826438291535) (lf 3309935))) (node (node (node (lf 10134610055) (lf 1335403) (lf 10134610055) (lf 10134610055)) (lf 1387141674136125476) (lf 9076770979996205891734) (lf 1711436586065690684)) (node (node (lf 712727) (lf 1597547) (lf 712727) (lf 712727)) (lf 139100905971869) (lf 193520556818524) (lf 3309861)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 132506789404841) (lf 3391829)) (node (lf 15906349229) (lf 100949364644900102929432590) (lf 9372026984762365821102) (lf 3187075))) (node (node (node (lf 9887797121270329483268) (lf 15033761888) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16711590057) (lf 14698569883) (lf 1720444884832075838)) (node (node (lf 12550643867) (lf 2031700) (lf 12550643867) (lf 12550643867)) (lf 140200686117051) (lf 15504023779) (lf 3326257)) (node (lf 6641602578041397330052) (lf 1477224662940811272) (lf 1925347) (lf 3244383)) (node (lf 11879702671) (lf 53331750395921) (lf 1085498367919587536) (lf 11275468816)))) (node (node (node (node (lf 1597575) (lf 123155772080156) (lf 1597575) (lf 1597575)) (lf 106114751783057) (lf 6107619411) (lf 1728691)) (node (node (lf 10035389090457605750792) (lf 16644472884) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1548349) (lf 105181121531399715726983244) (lf 3449251)) (node (node (lf 10805797015) (lf 126459138850916) (lf 10805797015) (lf 10805797015)) (lf 565315) (lf 56631493189671) (lf 3350935)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 139104127590573) (lf 3408231))) (node (node (node (lf 11074183301) (lf 1597603) (lf 11074183301) (lf 11074183301)) (lf 3557187603) (lf 1540282755446358086) (lf 8523833403)) (node (node (lf 14161240211) (lf 688195) (lf 14161240211) (lf 14161240211)) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3490073)) (node (node (lf 15101075617) (lf 2031851) (lf 15101075617) (lf 15101075617)) (lf 55531042021381) (lf 9076870068535266164902) (lf 3539273)) (node (lf 4094042157) (lf 14832738445) (lf 140203907735783) (lf 3441009))) (node (node (node (lf 13355901063) (lf 2031651) (lf 13355901063) (lf 13355901063)) (lf 12148056213) (lf 15034163414) (lf 139105067180253)) (node (node (lf 14429642887) (lf 2031811) (lf 14429642887) (lf 14429642887)) (lf 9298023808194401697948) (lf 123709890961617) (lf 3326247)) (node (lf 55528894275589) (lf 127008023044231) (lf 136904835899561) (lf 3539285)) (node (lf 3288719399) (lf 16040714439) (lf 62129856913457) (lf 3416479))) (node (node (node (lf 112710479126669) (lf 1925288) (lf 112710479126669) (lf 112710479126669)) (lf 16644473000) (lf 53332555817045) (lf 140204511772910)) (node (node (lf 14698373275) (lf 125358687682646) (lf 14698373275) (lf 14698373275)) (lf 17114325179) (lf 13134568226422340206660) (lf 3473717)) (node (lf 6912598055) (lf 1477237857751433224) (lf 62129722662989) (lf 3375457)) (node (lf 16040452263) (lf 62128917192721) (lf 1085497268139327664) (lf 9664364560)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 97318390276241) (lf 14430134419) (lf 16712130775)) (node (node (lf 7674566190327676371080) (lf 13087801408) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33539064504349) (lf 139103322218715) (lf 3547567)) (node (node (lf 12819062927) (lf 16644866148) (lf 12819062927) (lf 12819062927)) (lf 1614019) (lf 13208337187768711561254) (lf 3473729)) (node (lf 10994736881380318609442) (lf 5167947789) (lf 9298240007368015970476) (lf 3539303))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 12148170899) (lf 12617996332616565440534) (lf 17114816731)) (node (node (lf 98966516703378) (lf 15033172035) (lf 98966516703378) (lf 98966516703378)) (lf 139100906021045) (lf 69825364418639) (lf 3277083)) (node (node (lf 123708011454609) (lf 17047576702) (lf 123708011454609) (lf 123708011454609)) (lf 125357547602052) (lf 7047274597) (lf 3260747)) (node (lf 7315234853) (lf 5436465223) (lf 140203907735727) (lf 3539313))) (node (node (node (lf 73735) (lf 17046683683) (lf 73735) (lf 73735)) (lf 4228177943) (lf 6376104027) (lf 139104999932092)) (node (node (lf 2293782) (lf 17047249022) (lf 2293782) (lf 2293782)) (lf 69823350956091) (lf 1013430876934635680) (lf 3260715)) (node (lf 99517413531813) (lf 7047012421) (lf 1117024664621465768) (lf 3473751)) (node (lf 3154436111) (lf 1712209) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 1216014783430647814) (lf 17047027838) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228341787) (lf 51133398294557) (lf 140204243271870)) (node (node (lf 1279072873654468620) (lf 131955757547606) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 35738356260913) (lf 130307766132963) (lf 3408183)) (node (lf 127004935774343) (lf 745539) (lf 68726792429645) (lf 3490145)) (node (lf 8781505959783715618958) (lf 132505178595473) (lf 811091) (lf 16644177936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275567132) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446957) (lf 1080987069898670284) (lf 2023651)) (node (node (lf 11745222791) (lf 117659824472116) (lf 11745222791) (lf 11745222791)) (lf 16845873339) (lf 68725987057741) (lf 3227907)) (node (node (lf 121508719730843) (lf 126458870415456) (lf 121508719730843) (lf 121508719730843)) (lf 175926223011888) (lf 1062977070777794724) (lf 3359035)) (node (lf 11879653543) (lf 1695939) (lf 139104396091621) (lf 3375461))) (node (node (node (lf 9592613182895642705925) (lf 1376419) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 106114751733905) (lf 186923151433810) (lf 16712016089)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 35738221912093) (lf 139103322218653) (lf 3244303)) (node (node (lf 104464343285902) (lf 131956831289446) (lf 104464343285902) (lf 104464343285902)) (lf 5704884293) (lf 131407143526567) (lf 3227975)) (node (lf 1433763) (lf 14832771277) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 1387141674136125476) (lf 1108004270019068102) (lf 68727732019261)) (node (node (lf 5838659603) (lf 15436636262) (lf 5838659603) (lf 5838659603)) (lf 139101174472861) (lf 53332690051153) (lf 3522845)) (node (node (lf 811043) (lf 17047683198) (lf 811043) (lf 811043)) (lf 5839052807) (lf 136904835916005) (lf 3457359)) (node (lf 15906250925) (lf 5302181903) (lf 140203773255855) (lf 3539315))) (node (node (node (lf 92918464454789) (lf 1597608) (lf 92918464454789) (lf 92918464454789)) (lf 1396149972701069334) (lf 8255135771) (lf 69827243532351)) (node (node (lf 1270064574820999186) (lf 876628) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 8523341871) (lf 1859683) (lf 3211569)) (node (lf 125906229502117) (lf 7046995977) (lf 1007723) (lf 3293533)) (node (lf 91277957943850287122137102) (lf 6510223437) (lf 13577312604388730732592) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 106114751783081) (lf 5839167571) (lf 2056371)) (node (node (lf 26939175854089) (lf 12080472116) (lf 26939175854089) (lf 26939175854089)) (lf 12550824091) (lf 51132995575837) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 16644833376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953559201) (lf 61029942616103) (lf 3277117)) (node (lf 15637749925) (lf 1679437) (lf 139104396091565) (lf 3506533))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 13221568645) (lf 13221568645)) (lf 1466419) (lf 1761367) (lf 8389615707)) (node (node (lf 10403111059) (lf 16644571200) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 1135028616763637916) (lf 3408153)) (node (node (lf 15100813469) (lf 16107044971) (lf 15100813469) (lf 15100813469)) (lf 5704818693) (lf 9076870068535266394278) (lf 3424585)) (node (lf 1053944579064430754) (lf 15906480325) (lf 69826438291503) (lf 3342703))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 169328817643556) (lf 1108004270018969750) (lf 1711436586065559612)) (node (node (lf 5838659603) (lf 16107044931) (lf 5838659603) (lf 5838659603)) (lf 139100905906333) (lf 1585320401457348688) (lf 3211559)) (node (lf 1859747) (lf 127008023109831) (lf 136904835915945) (lf 3424597)) (node (lf 15906218125) (lf 14027448519) (lf 9372022478413690945710) (lf 3219847))) (node (node (node (lf 9887797121271134814221) (lf 15302197348) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 16711688361) (lf 16846119067) (lf 1720444884831944766)) (node (node (lf 14698127515) (lf 16912449620) (lf 14698127515) (lf 14698127515)) (lf 12953575599) (lf 8634112179769926238370) (lf 3375413)) (node (lf 8412526040113757855906) (lf 12101532530699875680264) (lf 2056427) (lf 3277151)) (node (lf 16040468655) (lf 7584096337) (lf 1085498367919587504) (lf 98965710602256)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 132504104607919) (lf 5839151123) (lf 1126035161941164210)) (node (node (lf 88520417992845) (lf 138550545711156) (lf 88520417992845) (lf 88520417992845)) (lf 35738222026805) (lf 105180088500219139439820828) (lf 3482023)) (node (node (lf 12819112087) (lf 15301697636) (lf 12819112087) (lf 12819112087)) (lf 581699) (lf 61029808136231) (lf 3375425)) (node (lf 385069) (lf 5436448781) (lf 130307497500845) (lf 3424615))) (node (node (node (lf 13221666949) (lf 688163) (lf 13221666949) (lf 13221666949)) (lf 483379) (lf 1540282755446358038) (lf 17114833147)) (node (node (lf 7748434236364146507923) (lf 1597524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115557187741) (lf 69825498701911) (lf 3522841)) (node (node (lf 106113677893777) (lf 16912449643) (lf 106113677893777) (lf 106113677893777)) (lf 125907840311429) (lf 9076870067985174806694) (lf 3162443)) (node (lf 3288702989) (lf 15906480269) (lf 132507192058063) (lf 3457393))) (node (node (node (lf 13356032135) (lf 2031779) (lf 13356032135) (lf 13356032135)) (lf 846776247694688404) (lf 16644776150) (lf 139104127525053)) (node (node (lf 117657878806662) (lf 16912449603) (lf 117657878806662) (lf 117657878806662)) (lf 9298023808193998979228) (lf 123709890961569) (lf 3162411)) (node (lf 10773132750418740527108) (lf 963883583311200390) (lf 136905372803241) (lf 3359063)) (node (lf 4228259887) (lf 13893165199) (lf 62129856716849) (lf 3441021))) (node (node (node (lf 112711552868493) (lf 16107503728) (lf 112711552868493) (lf 112711552868493)) (lf 1531963) (lf 68725987057755) (lf 1148555360443678910)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114325167) (lf 13134568226422340206628) (lf 3506485)) (node (lf 6912532487) (lf 745549) (lf 62129722662957) (lf 3408225)) (node (lf 12819226767) (lf 101553901350691461298487312) (lf 1007715) (lf 117657408552976)))) (node (node (node (node (lf 872488965) (lf 16644276252) (lf 872488965) (lf 872488965)) (lf 132503030833321) (lf 14698569875) (lf 17114783975)) (node (node (lf 7674638247921714299016) (lf 12885590080) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 123709890977949) (lf 3383707)) (node (node (lf 12819030159) (lf 138553766936676) (lf 12819030159) (lf 12819030159)) (lf 1630403) (lf 13208364209916567142438) (lf 3506497)) (node (lf 1433773) (lf 7315628109) (lf 9298226494919463764140) (lf 3309929))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 12550824083) (lf 119311441748167) (lf 17114816699)) (node (node (lf 98966046916740) (lf 15033983072) (lf 98966046916740) (lf 98966046916740)) (lf 139100906021021) (lf 12913153249393756520526) (lf 3326235)) (node (node (lf 1335331) (lf 16644964464) (lf 1335331) (lf 1335331)) (lf 1630279) (lf 7584161895) (lf 3293515)) (node (lf 7315365933) (lf 6376005711) (lf 132507191861423) (lf 3359091))) (node (node (node (lf 1140924421) (lf 17046986878) (lf 1140924421) (lf 1140924421)) (lf 170428463464486) (lf 6241869851) (lf 1139548160517701820)) (node (node (lf 18790662152) (lf 14362001492) (lf 18790662152) (lf 18790662152)) (lf 4362592303) (lf 123709823844512) (lf 3309867)) (node (lf 125905692598437) (lf 4765294601) (lf 1925227) (lf 3490135)) (node (lf 7449468967) (lf 6510223439) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (lf 8254873627) (lf 68725718605853) (lf 1148555360443678910)) (node (node (lf 1279072875734867994) (lf 16644751446) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 1441187619047702576) (lf 1062977070778040516) (lf 3424567)) (node (lf 127005338427527) (lf 12175328519692063703106) (lf 68726792429613) (lf 3514795)) (node (lf 1450033) (lf 132506252353741) (lf 811059) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de24a5c3450869 0x19ba4a6c6b10f96 0x103c21b494f8c5a 0x192c2fc842492a3) (w 0x1a5c3eb875112a7 0x13ec3c5878d0d2a 0x25562b9832d0a82 0xbb617682f1035d)) (q (w 0xf6a178c5f90cdd 0x7ac0f7812700aa 0x25663ea878892af 0x179c27d895b8f66) (w 0x257e118824892bb 0x1d5a4b0c621088d 0x259639589638fbe 0x1ab44b3c7df0df5))) (q (q (w 0x8c406e826112d3 0x25b63ea87d292d7 0x1b240ad496f8eee 0x25c600386810d06) (w 0x19b24b9c0cd01b9 0x183433a49758b46 0x258c35649778c12 0x18c070843712f3)) (q (w 0x19bc2fd826092f7 0x1a6c3f1870312fb 0x25fe3ad875f0d2a 0x9824c0c601086d) (w 0x18dc32c49838462 0x261e2078426930b 0xd624c4c6210895 0x262e224844b0c46)))) (q (q (q (w 0x1f444c6c7df0fb9 0x1124304844e931f 0x113e4b687b28893 0x9224c8c5dd0c96) (w 0x265630089938546 0x22624cbc1f10305 0x222a4ccc897130a 0x266e44988970b0e)) (q (w 0x23ac477858711c5 0xbac17781ae933b 0x267e274851885d7 0x1d2a4d0c6370cb9) (w 0x22ba4d1c7570fbe 0x1b0a4d2c90f026a 0x4044d3c6f30f96 0x1efc3014245848a))) (q (q (w 0x1f5438c47bf8d3e 0x26ae3e787389353 0x1f744d6c7df0ee9 0x10a24d8c4d1135f) (w 0xbdc0d749b39346 0x26de3e586f2936b 0x1c7c34d877d09a1 0x26ee17986789373)) (q (w 0x26f63cc87b90eb9 0x13e24dfc9670ddd 0x1f543a649c18bfa 0x22924e2c7771387) (w 0x271e43188af0aaa 0x92a4e4c58709fd 0x1d5a4e5c6930de2 0x1ddc26949ad935a))))) (q (q (q (q (w 0x97a4e7c693139b 0x273c3a649d18df6 0x1a7c3ee8670939f 0x1dfc3be49d38eea) (w 0x1bc24ebc71f13ab 0x276e17f89d99352 0x9fe233827f01d1 0x1d3a233c62d0cd5)) (q (w 0x10ac36189dd8f96 0x1bdc12549df8202 0x19aa4f0c7530d36 0x279621a89e38bf2) (w 0x1dda4e8c69f13a1 0x18b433649e78faa 0x27ae38c830693d3 0x19ba4f6c6370cb5))) (q (q (w 0x27c631689ef85c2 0xc124f9c7df0e2d 0x1f7434f89f58e2e 0x119422f84ce93ef) (w 0x133e4b3871688bf 0x97a10dc21b035d 0x92a0eec1e103ba 0x187448141e18462)) (q (w 0x1f7c3d849f98c32 0x27f62c3866093f7 0x1b124ffc4cf0609 0x1f543d946c58d36) (w 0x1b7c3b9873e9403 0x2792501c19d06fe 0x19721e3c3c70796 0x279623983cb852a)))) (q (q (q (w 0x1b860ce86910dc1 0x19c2502c2cd0cb9 0x1f543784a078b46 0x215c46a801a9413) (w 0x12a42c6866091ab 0x28363bf86f69417 0x27842144a0f8ea6 0x1e343dc875093c3)) (q (w 0x284e27c84291423 0x19c24f9c9f30fb9 0x273c21649f793ee 0x285e3bf8752942b) (w 0x198250cca0f0851 0x1f7c3c94a1b8ae2 0x2876319866e8f27 0xe3250fc63908e1))) (q (q (w 0x18042144a218942 0x1b7e36f819c9447 0x137a4fdc9fb0fb9 0x27ec3364a2588d6) (w 0x28a62538a04944f 0x11c2515c0ef0241 0x10da078c41f01e2 0x122c0804a2d85e2)) (q (w 0x6040d48240945f 0x28c60a5826f04d6 0x98a519c4cf0605 0x1f5a51ac69f0df6) (w 0x28e61248a37936e 0x28ee24582b10c9e 0x193a51ec7cb0fad 0x122c3274a3f946e)))))) (q (q (q (q (q (w 0x290e4ec82489483 0x238a522c0710135 0x259c3e84a478a02 0xb84327825f1493) (w 0x30c4c54a4b8c5a 0x1c5c34f86fb04ca 0x97a4c5c2e1060a 0x28cc12f4a4d85c2)) (q (w 0x26a43e94a3385c2 0x185a528c303149f 0x180412446418c82 0xdfc4d587a894a7) (w 0x1f2c3ad4a558b66 0x10d452bc7e30eb7 0x296e3e5872e94b3 0x18dc33a4a5d8ef2))) (q (q (w 0x1f8c3e586fe94bf 0x2986337825f0dff 0x1b6c531c7c90d0d 0x72c2ce4a65800e) (w 0x6ba533c4ff0a06 0x1cea534c2bd0596 0x298e1bf800714c6 0x185c05b82910c85)) (q (w 0x25bc3274a6b847a 0x13da537c4d314db 0x12dc21a4a718bee 0x1d343ea872c94e7) (w 0x3bc250847094eb 0x29e6170830494ef 0x97a53dc5930a01 0x8c412f4a7d8bfe)))) (q (q (q (w 0xafc16781ae94ff 0x28862548a209503 0xbe2541c9af0cdd 0x2a1609381210516) (w 0x13d2347c6910d1d 0x1e2421286918bfa 0x190a3c4c6930e9a 0x1114518861708de)) (q (w 0x15c0928127015e 0x1f9c4ea84c8950f 0x2a2e3bf875e9513 0x9441384a8d8e06) (w 0x2a461708a7e951f 0x109a549c6390c2d 0x16640d74a95890a 0x197431c863b071a))) (q (q (w 0x2a5e5108a810cc2 0x193a54cc4550c51 0x4b45434a9b8c5a 0x134c4f386f0950f) (w 0x2a764b784d293cf 0xc0a54fc7d10c9d 0x2a8e2668aa193ae 0xd5a552c32d1149)) (q (w 0x9bc4354aa7863e 0x2aae14a83109553 0x193a556c40f0869 0x224c1528aaf94a2) (w 0xc0a558c483115a 0x2ad61248ab393b2 0x229455bc231054a 0xfbc2694ab99116))))) (q (q (q (q (w 0x1a4c55ec7771577 0x2ae2560c7d3157f 0x192c2b885730a02 0xe3255cc4831582) (w 0x17cc2f783cf0b22 0x2ae45584ac1863e 0x9bc0c281871582 0x7c40c081af04da)) (q (w 0x18ac31e863f05b2 0x186c33a867d0ade 0x14ac29280570296 0x29b42664ab18a52) (w 0x15c42b98a4694db 0x1a4c31587d30c9a 0xa9418187190cea 0x9bc0c28885113e))) (q (q (w 0xb640f8818104da 0x291e02b814b0cfa 0x1c5c34f86fb14fd 0x27a561c2a50606) (w 0xaac3f7880900e6 0x1c5c070830300c6 0x99437d869f0d5a 0x21a2562cac3019a)) (q (w 0x14a45234ac784da 0x291e30d85250a56 0x2b044568ac31125 0x18f40d7826d030e) (w 0x52c0c081730ade 0xbcc17a867500ae 0x602564c2d903e2 0x19f2565c1e9030e)))) (q (q (q (w 0x14ac292861b1592 0x6ba523cab1148e 0x293c3264ab18c7e 0x8c41528a329593) (w 0x2b3e5468262959b 0x2032568c57b0c99 0x1cca569c7f30256 0x174c3264ad58efe)) (q (w 0x2b6635680dc95af 0x98c56dc6fb0d3e 0x2214566889e95bb 0x2b7e0b9826d04de) (w 0x38c35bc69d0d6d 0x23c456f886895c3 0xfd42684adf948e 0x2b96196842c95c7))) (q (q (w 0x15c42b985ef1125 0x2ba6196842495cf 0x17cc3bb83dd09a5 0x2ae43e988930d26) (w 0x18b41708ab98c96 0x61c44c887f15ce 0x1494136826f030a 0x2b9e24185290a56)) (q (w 0x140417085711571 0x9bc0c2818710fe 0x149444c888b0c5a 0x2b9c24185290a56) (w 0x2b9e4ee87d69573 0x15c4192864b085a 0x2b92575c5010a06 0x2bb63eb86950e9e))))))) (q (q (q (q (q (q (w 0x17bc4564aef8906 0x2bbc32585710ae6 0x18b45668aeb114a 0x120c294852b02e6) (w 0x17e42134acd8a4a 0x1f5c3a98aef8c9e 0x1bcc37b86950d36 0xa94379c95f0d37)) (q (w 0x2b34578c8b30ea7 0x9bc1368ab90906 0x229255cc187030a 0x1a1c0034acd84de) (w 0xa544af46878d12 0x1a543a784268d13 0x193c12487d70c02 0x29d41b64af38d36))) (q (q (w 0x2ae443e4af5885a 0x29ca57bcadf148e 0x29ce20784271346 0x2be60f881e90621) (w 0x21dc1b583dd0bd9 0x192c2b8857309e6 0x1a4c34a872d0fae 0xcb4216874d0e9e)) (q (w 0x13ce0a88aeb10de 0x6a40f981f1150d 0xac443188070302 0x21d44358af3054a) (w 0xcfc57b862d14e6 0x14a402b814b0c36 0x2b7c55c84830c8a 0x11bc05b474f948e)))) (q (q (q (w 0x185c00d81a90c86 0x94412a816b0302 0x11040a5887510c2 0x2bac3148455087e) (w 0x15c262861b063e 0x120c32285290a4a 0x1d3c5238adf1572 0xea42cf474f8c5a)) (q (w 0x21da2cfc5ef0be6 0x7a42cf886f12aa 0x1d3c0c0819f0356 0x14ac29280570296) (w 0x2b7c55c84830c8a 0x2b7c55c887d148e 0x18b4279474f948e 0x149419f874f10fa))) (q (q (w 0x2ae424185290a56 0x254a279ca4715be 0xf742f9474f864a 0x291e076812292ab) (w 0x222a539c41b0c81 0x30c06e4a87865a 0x1ea43e786849573 0x12e42b185b3000e)) (q (w 0x27bc33681450192 0x2a1a3d4c25f04ca 0x192a56fc3250a06 0x1a743824af78736) (w 0x6ba57ec25f15f7 0x3b40874aff82f6 0x1be634e86f89603 0x21ba532ca650339))))) (q (q (q (q (w 0x2c164528b0384de 0x192a583c26f10c1 0x29742694b098ae2 0x2c3619285029617) (w 0xdaa587c69b0491 0x1b6c0ce4b1187de 0x2c4e57384268db7 0x17dc27a4b158c96)) (q (w 0x2c661368862962f 0x6ba39dc73b06fd 0x194a58dc2c90576 0x17e43274a4f949e) (w 0x1d343e98425163b 0x1ee43db4b1f8d26 0xdaa590c77b0f6f 0x2c962698b2394ba))) (q (q (w 0x2c9e1f7832d0a82 0x2cae43b8b2990de 0x247c596c32d1429 0xcb42a0836a965f) (w 0x2cbc4aa89409663 0x61c52f891f164e 0xcfc33e81f10302 0x17ca4aac0570296)) (q (w 0x21f2597c14b1596 0x2cba599c89904da 0x2c9c596894307ba 0x15c19f89551242) (w 0x2a5c0bd887c92ab 0xc7c4a4893d1046 0x1caa596c4850296 0x3bc23849d193a2)))) (q (q (q (w 0x2b0420d8b358c7a 0xfbc5984b378b3e 0x274459b89411673 0x9b40c388970462) (w 0x24e448f88210302 0x19f452f82d903e2 0x52c30d833f165a 0x14ac292805702e6)) (q (w 0x27462428473069e 0x2cb644b826d10f5 0x149430d89d112a9 0x165c28049558a56) (w 0x6141c681af13a3 0x19d40c0863d0c7e 0x52c18f867d03e2 0x24e44a48b3780ae))) (q (q (w 0x14a429585250c36 0x121450a4b3b869e 0x2cfe1f78a14967b 0x161c19284851286) (w 0x2a5c28085031046 0x24f40a5817b030a 0x1bc43ea86ae9683 0x297c5a0887c9687)) (q (w 0x186c18f89551676 0xd3c294852b0a4a 0x94c0e4816c92ab 0xe419d83ad0cc2) (w 0x6145474b3b89fe 0x2d064ac872c951f 0x25725a2c5931675 0x21dc10483f50a82)))))) (q (q (q (q (q (w 0xb4196809f0fda 0x5c443781f303d2 0x16341db83a9035e 0x5440a585710b32) (w 0x2caa016c63b0ade 0xcfc23983a70bda 0x94c0e4816e82e3 0x2d1401681710cc2)) (q (w 0x185c31c856f071a 0x52c18f82fb151e 0x67c0c0402d830a 0x6140a5826b02de) (w 0x52c59d816f90c6 0x6140b74171830a 0x5b40058a3082df 0x18e430b8251151e))) (q (q (w 0x72c0b78593071a 0xc7c01681710ad2 0x10fc0c280570296 0x14ac292861b0c52) (w 0x92a016c34f0a52 0x4ac052416f9446 0x48c04b803a82e3 0xa2400d80bd0252)) (q (w 0x18e407a8617047e 0x161c19c838d035e 0x17bc1d484090b1e 0x10fc0c38189165e) (w 0x22b43148a970882 0x52c262831f1156 0x11cc32e409780ae 0x20724aec60f09a6)))) (q (q (q (w 0x196c2f98569152e 0x28c6307895d07ba 0x2a5c0d78ac11039 0x185c2b786390c76) (w 0x28c418f8629087e 0x1c5c3ba830503fe 0xa5415186fb0d3e 0xb841188a33149a)) (q (w 0x5cc0a58097063e 0x13cc4aa817b005a 0x14942958529069e 0x2a1c50a40978c36) (w 0x17bc1ee84850b0e 0x2a5c0c38b2f1012 0xc7c04b88911126 0x14ac29280570296))) (q (q (w 0x9bc136817b069e 0xb844ff8a4c812f 0x28c658688a493ff 0x1acc547c7b90e61) (w 0xc942818816961b 0x2cc4269836d090a 0x1ac434a877907de 0x38c35986970e62)) (q (w 0x2ce05982408d2b 0x38a34bc07303a1 0x2ce40ad4731961a 0x1c34086830d92) (w 0x92c2148141062a 0x1a7c377872b0e96 0x31406486fb040e 0x8c44b58a7f13fe))))) (q (q (q (q (w 0x17ec4f74b2b85c2 0x200c40d8a649673 0x80c10382970546 0x27fc51980c50632) (w 0xb84118896b1656 0x2cae59e88089007 0x1844014adf95be 0xfbc56f869500ba)) (q (w 0x2c9c5188a149007 0x200c1f7880b090a 0x8c414a8a329007 0x15bc45588910cb6) (w 0x9b44018a970ad2 0xc7c0bd826f012e 0x14940b9814b067e 0x13cc4aa834f0a52))) (q (q (w 0x4ac3f64097805a 0x27fc0618209024e 0x200e170823112d6 0x95c104822f13fd) (w 0x4a409581030fda 0x1c40894103824e 0x82405d87ed0256 0x1114069898b0036)) (q (w 0x218416681030882 0x2884431831f1006 0x1d342164103863e 0x1ddc19284458d26) (w 0x121459484d30a06 0xc12401c3ef100e 0x3b4149498b8e36 0x7cc0f881028527)))) (q (q (q (w 0xcfc40188750302 0x149402b81730296 0x13cc4aa834f0a52 0x1fb2081c097005a) (w 0x4b434a880380c6 0x7cc0f881270262 0x40c31484410302 0x15c0a5861b067e)) (q (w 0x25c01685290a4a 0x40e4a684d2805b 0x1654280469581c6 0x140c19284289443) (w 0x257434e87809463 0x28cc52682950e0a 0x10fc314469d845e 0x29fc4b480e28e0b))) (q (q (w 0x9ac059812892bb 0x6040f881f30352 0x218a56fc0570296 0x18e430b8adf0d3a) (w 0x17bc1ee858d071a 0xc7c2208877165e 0xd3c29581730c36 0x52c0c081e90356)) (q (w 0x255404b802d00ae 0xb6292852909e6 0x18a204bc5fb0cdd 0x1c14292861b005a) (w 0x29aa016c5250c36 0x6c20e80f3015a 0x7c43d48129003a 0x198c0a581d303e6)))))))) (q (q (q (q (q (q (q (w 0x30c52682390bf6 0x3ce170817304ca 0x10920d5c9c30d5d 0x9b40c041e98902) (w 0x1f7453f889701e6 0x1a0400340f38df6 0x110409046818d06 0x3bc08780990c52)) (q (w 0x11cc24288210256 0xea42698409071a 0xa542f785f307ba 0x1dd4182830303fe) (w 0x24e4262831f0e2e 0x1a7c079409985c2 0x142418f82e10132 0x15c0b9814b0c36))) (q (q (w 0xd3c294852b0a4a 0x25544a088d71272 0x3ce137887a8133 0x26604c86839162) (w 0xa8414b820314c9 0x27fc02e8061018a 0x8c44ae896b1466 0xb8443d826d112e)) (q (w 0x24dc0b980f31162 0x255404c88d710b2 0x109a016c4f3005a 0x1bba04cc6930e9a) (w 0x25e421c469d92c6 0x103c37dc0cd12e6 0x1ea656784388e0b 0x103c4aac0cd0462)))) (q (q (q (w 0x25e62b78ab092bb 0x29ae21381ab01b9 0x92a558c1ab084d 0x2282567c141028a) (w 0x1d5c21c4adf9552 0x1a7e213874b0d3e 0x1ac23abc0ef0719 0x2c9e38d86b18f96)) (q (w 0x2cbe1828b2981ba 0x38c216836509a5 0x2d16136886a9677 0x2b2a5a3c6370ced) (w 0x26a43a64acb8296 0x2d2616c82649353 0x2d2e163812d15f1 0x131430d802d1531))) (q (q (w 0x5ec434802d8a4a 0x2d3e03080e2969b 0x15c5a8c14b0301 0x28cc151881096a7) (w 0x297c1188a9711e2 0x227c22a8885069e 0x52c262831f11d2 0x18a45a6852b02e6)) (q (w 0x149430d826d005a 0x21a254bc02d10d2 0xb454b8b4d84de 0x2d562eb84d0952f) (w 0x3825abc6010871 0x2aba5acc307164e 0x23ba5adc62d05c2 0xb654b802d09e6))))) (q (q (q (q (w 0x193a279c0730141 0x1f4c54bc2490bf6 0x1ae2349c6930de2 0x283412446b98f9a) (w 0x1bc2506c0dd0d6a 0x8c41588249157e 0x10ec4d684d08de3 0x2afe58680e0935b)) (q (w 0x2a5a5aec2f50cfd 0x134a54bc7d90dee 0xfbc4d649d793ae 0x26c1d5840696bf) (w 0xac458743ab8146 0x2b60568120961f 0x192a559cab3048d 0xa3c30b4b618ae6))) (q (q (w 0xabc3264b638522 0x1df42694b658af6 0x1daa3bec77f07e2 0x130c4d5c37f1356) (w 0xb4e14282d296cf 0x10e20f9c1f30115 0x99e1338a8d951a 0xb5616a81a305ad)) (q (w 0xb5e33589fb0bbd 0x52c0c081f10cf9 0x2b0c443418180ae 0x257443f41f1958a) (w 0xb640f888a1113e 0xd5c1e783d70cfa 0x23ba0f8c31f067e 0x225c4808955081e)))) (q (q (q (w 0x5cc31b897903e2 0x7c602b833f0296 0x9921abc9bf0491 0x19d2267c305099e) (w 0x9b402b8acb03e2 0x6040c4826f02f6 0x19320f8c61b0a56 0x15cc11882a51472)) (q (w 0x22244518911120a 0x18a45608453121a 0x18ac31e8979166e 0x297c0a586750ade) (w 0x5ec13781f1069e 0x186c565818104da 0x14ac294852500ae 0x186c3144181805a))) (q (q (w 0x240c4ae88f083e3 0x2ccc19f81f108a6 0xb40c081731226 0xf5c3ab41818a4a) (w 0x149618f81270246 0x140c294c3af0a01 0x255657384248eaf 0x2c3a4aec2ab060d)) (q (w 0x9b44364a398922 0x2b163ef87869587 0x2bce158849115e5 0x2c3e4c38ae70c9d) (w 0x2cde2f983a90bdd 0x177a5b4c34f08a9 0x111c4434a27944e 0x10e42fe851896d7)))))) (q (q (q (q (q (w 0x2dbe248898696db 0x28a5b8c3f306e5 0x168c3354b738106 0x2dde248842696eb) (w 0x17923eecac50fb9 0x1f8a562c66b13f6 0x13b42994b798f96 0xdd25bdc61b0a8e)) (q (w 0x28f43c54b7d8e5a 0x2dfe20d8446947b 0x268e4a889a3084d 0x6ba5c0c77f0f35) (w 0x141215bc2b70586 0x2a942144b83864a 0x2c4e589864e970b 0x1cca5c3c62d0922))) (q (q (w 0x2afc1b94b819702 0x2e2e3ea87949713 0x280a5c6c3d50b99 0xdc25c7c5ad0b5e) (w 0x1f2c3da4b9192ca 0x103c1a2869e9727 0x2e564ad85de8d3f 0x17fc3bf879b0a39)) (q (w 0x17dc28c475f8ebe 0x10e43af8266972f 0x10ac573865084cf 0x1e2e3e5878a8ebf) (w 0x13d25ccc77f0f1d 0x2de43cb4b9b9422 0x2b163168ac496f3 0x1d323ccc7b90f31)))) (q (q (q (w 0x2a1c214474d9716 0xfe42714b8b881e 0x2e7e24f84de973b 0x19d25d0c5730c99) (w 0xd9427d4ba38b42 0x1e363dc878c89f7 0x14ca397cb930e5d 0x4325c9c173067e)) (q (w 0x161c32d4ba581da 0x23ac2d188e4974f 0x239420788f69753 0x2eb61a288fc9757) (w 0xdca5d7c04b0a65 0x179a399c77f0e66 0x140a5d8c64b089e 0x182c33b4bb3805e))) (q (q (w 0x2ede1f98374976b 0x1a03dc3b700f5 0x20c093468f8d1e 0x179439783729773) (w 0x146a5ddc3f30b46 0x28042ef4bbd89d2 0x1c8c39047d38fa6 0x28061f985e68e43)) (q (w 0x196a5dfc4050149 0x2e6435a4bc18c56 0x2f0e5bc86709733 0x6ba3cbc7cb0f2d) (w 0x14b23e5c2c50572 0x103c4d14bc589da 0x2f1e0e385009347 0x19f433c85bd12f1))))) (q (q (q (q (w 0x98416c86789793 0x2f225e5c5fb0c56 0xbd433c49b5936a 0x19f25e6c979035e) (w 0x247a33dc67b0c0a 0x13c0f9467d865a 0x7ce0a68240809f 0x173a120c56f0c85)) (q (w 0x15ac2e545cf8ad6 0x17262b585c88b97 0x13ba1acc31f06b1 0xc7419c44ef8646) (w 0x108619084208673 0xcf219dc31d0675 0x52c0c1433d863a 0x17362b585cc8307))) (q (q (w 0x16722cdc5690b35 0x5240b6459d8ad2 0x190e0a5899682db 0x2e32059c28f0165) (w 0x15842c2428f8ad6 0x160e2b085828b0b 0x5e22c0c5610b01 0xc5c1a641798286)) (q (w 0x55e0a08156869b 0x13aa2d9c5630b65 0x5040ad44eb8aca 0x5660a0815882b7) (w 0x14920d2c1a51581 0x12f41e34525825e 0x265e2b18b8e878f 0x2eea0f6c1ed12ad)))) (q (q (q (w 0x5044b849578a7e 0x1a36346800692e3 0x1a342c685000d 0x1a6401340078d16) (w 0x2a635580a8804f 0x672345c6d70339 0x1b740ce46998db2 0x79e37181e6833b)) (q (w 0xa02355c7070501 0x1c2c14046d78e12 0x1b6639b837e8503 0xdfa36ec73906fd) (w 0x1cfc1bf46e38e7a 0xdfe3a0837e8e0f 0xf321d1c7430745 0x1d1c1e647098e8a))) (q (q (w 0x1c2e3c184ea879b 0x180a275c78509d5 0x1f1c30147378f82 0x1cf63e286028e73) (w 0x1aaa301c7c30c05 0x1f7c38446ab8fbe 0x1b5e3ea86d68e13 0x1cda1d1c7d50745)) (q (w 0x1ee435447378faa 0x79e3dc81e68d53 0x1ad21e6c7b90799 0x1dfc01346b58efe) (w 0x1b1e39186c6804f 0x1a2a054c7230151 0x1f3436c468b8f9a 0x1a163e786848db3))))))) (q (q (q (q (q (q (w 0x1b7234cc7cf0d31 0x1f2436546dd8f9e 0x1b463e486d08d97 0x1c2a391c7c90e4d) (w 0x1eac003470b8f92 0x6763d5819c800f 0x1a92371c7ab0dc5 0x1dcc3b346a58ee6)) (q (w 0x1cfe3b987708e4f 0x1c1a346c7730d19 0x1c5435f47078ee6 0x1b5638a86d48d7f) (w 0x6a376c7150dd9 0xc8400d4387870e 0xc7618e801a8643 0x6a38ac8cd0035))) (q (q (w 0xc7c00d43138626 0xc8e191801a863f 0x6a1c1c3830035 0x219c00d438b8716) (w 0x1d0e461801a8e83 0x6a3a2c8b70035 0x236400d4747913a 0x1dc646e801a8ecf)) (q (w 0x6a3b9c8d10035 0x231c00d477f9176 0x1e1645f801a8f07 0x6a3d5c8830035) (w 0x641c6401b901e 0x1ee641a838c8033 0xe32007c00f0719 0x213c3dc4015802a)))) (q (q (q (w 0x13be0a784ee871b 0x1c52059c14d0165 0x20cc1894715909a 0xc8e0a783228627) (w 0x1c2a275c14709d5 0x209c3a0470b828e 0x1d0e42287428e83 0x1d1a3a2c8390e89)) (q (w 0x216c3b34747905e 0x1dc642f87708ecf 0x1dfa3b9c8530ee5 0x21243c1477f907a) (w 0x1e1642087848f07 0x6a3d5c82b0f55 0xa94410401b900a 0x8cc53247b98546))) (q (q (w 0x6446a47c1846a 0x1f0e49a800f002a 0x1fa43e2cafb04c1 0x18ec10f82d08f8f) (w 0x161c33086590bea 0x73432e47c98aa6 0x15cc50047cd8b36 0xd1444647cf8412)) (q (w 0x15342da85ee8fab 0x105c1a386868fbf 0x2482402c4370876 0xaac404480f865a) (w 0x1f3432c4835854a 0x213e1fc84da8f9b 0x26a433c97f12a1 0x298a441c1eb03ee))))) (q (q (q (q (w 0xdd244ec4130822 0x6ac21648b787de 0x121445fc0e31177 0x231e58583749187) (w 0x28244e18a230491 0x234631b8678919b 0x23661108215035d 0x287246ec0c50d0d)) (q (w 0xfac1bf4a018966 0x29c0734a1d87c6 0x298e2ba85dc81cf 0x177a532c23b0525) (w 0x29da560c5610ac6 0x1ef253bc6390836 0x34c05b4b0b8d6e 0x2e4075823d083a))) (q (q (w 0x1c1c3d28584847b 0x2e3e25c837e971b 0x28045ddc9af0999 0x9825e7c4750966) (w 0x2f4e0628bd18472 0x13325eac4750849 0x2f6623a8bd78966 0x27b25edc62111a1)) (q (w 0x236c27a8bdd8ae2 0x2f7e18a831b1182 0x270c4c682f1084d 0x2f8626687770eea) (w 0x19725f1c60104c1 0x6743874be58c76 0xbcc5ed4be7856a 0x2f5e23c8bd697d3)))) (q (q (q (w 0x2fae3f8812b1015 0xdd25f6c3b30cb9 0x168c28c4bef8e5e 0x1d1a5f9c4e917e3) (w 0x2fd600780150032 0x97a5fbc0710149 0x543b84bf98bf6 0x17725fdc93d001e)) (q (w 0xbcc1884bfd8ae2 0x30061f584d297ff 0x1ab246ec0c911b9 0x26344be4c03931a) (w 0x25f63c0877515f6 0x230446b857309e9 0x134a602c3150636 0x18b45d04c078906))) (q (q (w 0xba40ce87129813 0x159c32542e984f2 0x302e318864e8e27 0x2352606c6210cfd) (w 0x19b2607c0d301aa 0x1092608c1d703b2 0x2ffa609c319062a 0x1e842c14c15825a)) (q (w 0x6e41ca8c178db2 0x158460b4c198ac2 0x304260dc1b9182f 0x2fe60eb81d517f2) (w 0x160a60ec68b0dc9 0x7d45344c1f8372 0xdfa610c14b0ad6 0x158438946ed8dda)))))) (q (q (q (q (q (w 0x308e0da86528e27 0xa6c6054c258afe 0x7640ea8bbc984f 0x10b4199889c9853) (w 0x1462615cc13084e 0x1ba2616c3c30792 0x16d42f946e98d0e 0x30c627484f4985f)) (q (w 0x1972619c3df0e75 0x13d2307c2570c1e 0xa541814c35873e 0x19aa61cc2d9186f) (w 0x30ee25c84d10782 0x193261ec2dd0605 0xe418e4c3f962e 0x310e1f883749883))) (q (q (w 0x3c00c80150e85 0x311e2c0864a988b 0x3102611c1b91845 0x30c2244c418292) (w 0x2fd64558bf49893 0xe561c883950f11 0x2522625c33f0891 0x159427a4c4d9376)) (q (w 0x18d43364c4f8ac2 0x314e2dd8a5e98a3 0xb2c62ac58f13d9 0x48408280a098af) (w 0x35403f801507fa 0x2141fe80a0820b 0x16dc1a783da98b3 0xc4262dc08507fa)))) (q (q (q (w 0xbcc0968bc90446 0x1c1c3d2858098bb 0x31863d785b298bf 0x318e039858f03a1) (w 0x31961a687230e75 0x1dfa61ec29b1879 0x23ec00c800f002a 0x134452e837498cf)) (q (w 0x2ee60958bb894bb 0x1e02634cafb04c9 0x1092635c4d115c2 0x1c6c1814c6d8822) (w 0x2c9c0714c6f8d62 0x12a425087c2964f 0x31ce31d865e98e3 0x98263acc0f0891))) (q (q (w 0x2ce64b3898d1672 0xdd263bc2ed1791 0xdc263cc6b3151e 0x263433743318662) (w 0x31f651e84f498f7 0x31fe11681310621 0x14cc29681f5035d 0x19742c7860b0c76)) (q (w 0x294454d4c818cc2 0x320e31d865a94a3 0x13325ddcbbb129d 0x7e45e64c85877e) (w 0x321e62b8bdb14be 0xc12644c5b90a69 0x163c32d4c8b964e 0x1142646c1af14d2))))) (q (q (q (q (w 0x546204c8f883a 0x19d4305852e9883 0x14b2648c54b0b6a 0x16d401686750c16) (w 0x1e72648c54b1922 0xbdc5e44c9395f6 0x122c1558aae992b 0x2b265648302955f)) (q (w 0x325e25c84b30e0d 0x3266070896904c9 0x326e25c84b30e75 0x2f8264ec473117d) (w 0x11742614c9f890a 0x2f562088bd49943 0x2fee49e801917f5 0x19c2651c61108a1))) (q (q (w 0xb345054ca58fd2 0x15c42398788994f 0x32a631b89ed0cba 0x134a655c4830999) (w 0x1332656c48107da 0x85c0d74caf8916 0x19d449e4cb18446 0x1142659c56b0ade)) (q (w 0x18442994cb5867e 0x15cc3c44cb788a2 0x259c1304cb98906 0x293c1834cbb8e2e) (w 0x95a527c2a90af6 0xb8459c4cbd8476 0x14b40fa8b509673 0x1ac44c54cbf8a66)))) (q (q (q (w 0x13be2b684ee9317 0x27d61708b3913e9 0x330626689c5084d 0x172a661c98d0cd9) (w 0x2f6c52f8cc583f2 0x2fb65f689ec998f 0x19aa664c41d0641 0x6ba665c4cd135e)) (q (w 0x89410c897916ba 0x333636380fe96bb 0x864667c0830141 0x16f417b867699a3) (w 0x335603f809a99a7 0x18a25aecb5d0be5 0xf442e64cd78c32 0x310e0318c4299b3))) (q (q (w 0xf7c1b583c309a1 0x337602e80e099b7 0xc1266fc36101c1 0x15f427a4ce19852) (w 0xc541b54ce38652 0x1741a64ce5862e 0x30b42684ce786d6 0x33ae19f836c99d3)) (q (w 0x254a673cce706e9 0x25b44e1857d0666 0x321664284d299db 0x65260ecc1d0419) (w 0x5d412f46438c86 0x5dc1314cef85be 0x1b7c36d868d11ba 0xf041de851899e3))))))))) (q (q (q (q (q (q (q (q (w 0x282674cce919e7 0xc1a67ac0a30052 0x6f40ab4cf7840a 0x33ee19a842c99f3) (w 0x198c29681810a5d 0xa943264cfd8c32 0x34061ea835899ff 0xfbc2644d038a46)) (q (w 0x341e1f884d09a0b 0x26462d1862d1321 0x48c09081f70115 0x7de39b87e08117) (w 0xb5e2d1862d05ad 0x289e2b9862d144d 0x1f3a684c5870cb1 0x1d7a3e7c3f317de))) (q (q (w 0x19423afc5f70bfa 0x285c2154bef8bf2 0x194427a85f90f1e 0x1f9c33646518ebe) (w 0x340c33a475f9516 0x255e1a289569a17 0x10da024c049175d 0x10da5d7c77512c6)) (q (w 0x2ebc2664d0d8bf2 0x343e4b18950975f 0x112a688c5a50e0d 0x1462689c61d083a) (w 0x134a68ac5a50686 0x194a68bc5e51642 0x1cc0524a9d953a 0x346e16388069a33)))) (q (q (q (w 0x147a68ec5950cbd 0x59c2804d1f8f26 0xb42974d218b16 0x13b42804d238a5a) (w 0x151c27684fe9a4b 0x15c41ee85f09a4f 0x2a0e54184cc9a53 0x186c2a384ed1a45)) (q (w 0x34b62d4866a9a57 0x1c22697c1bd182d 0x258c2d48341078e 0x26f428c43c7931a) (w 0x34c6365873a8e13 0x26f428e4d3382ae 0x34de1c084ac9a6b 0x234269cc9fb0bb9))) (q (q (w 0x18c4ab4d3b8c32 0x2ede0318bb692af 0x2db64b1879316d9 0x19b2687cd0f0d59) (w 0x2e6c2144d3d96f2 0x10a26a0c32d1a7f 0x14ec27b4d438d22 0x10545d74d4589d2)) (q (w 0x194a5d7c4770962 0x121c2bc8abb12de 0x308e61183069a8f 0x11842134d498552) (w 0x33421c4d4b88ba 0x353e27686169a9b 0xa54152865d11ad 0x10a43aa86f912be))))) (q (q (q (q (w 0x11bc18a8319116a 0x9bc432446f88d6 0x11be237889b1aa3 0x22046a9c26d10c9) (w 0x372237c46f1aab 0x35662428d579176 0x3726adc49116b5 0x27146094d5d8d6e)) (q (w 0x304a4e2c4831576 0xc6437d4c138906 0x357e45c86fb862e 0x25fa6b0c4850859) (w 0x21926b1c4b705c2 0x2b5c3364d658aae 0x1c643f087d10602 0x8c415287370f7e))) (q (q (w 0xb84316831b0632 0x359e2d08d2a95af 0x35a618c83171a99 0x9846b5c2311aa9) (w 0x3346a6876115f6 0x35be50782489adb 0x49a6b8c5bd0cf5 0x20326b9c67b03f6)) (q (w 0x4cc26e4d758546 0x35e620284e09aef 0x49a237c46f11a5 0x16d433a4d7b8112) (w 0x1efc54f4d7d8c3e 0xc6c18c8231054a 0x35fe2dd867a953f 0x360600c800f0625)))) (q (q (q (w 0x72c0b64d8387f2 0x360e1ff8d829b0b 0x165431b82c50cb5 0x3626365815a9b0f) (w 0x2f326c5c2f70cf1 0x20cc07b81a30352 0x363e30c8d8d9196 0xc0a6c8c12f09bd)) (q (w 0xc64151842b1352 0x10ae1708d55062a 0x20346c7848511b6 0x14f428c49a99136) (w 0x1b2c0f0817902b6 0x199434c86db0d9e 0x18d426682a117f2 0x1ddc181830514fe))) (q (q (w 0x1be43c9898d0f7e 0x1d2c4e1872115f6 0xc6418b84250eaa 0x1400088c91062) (w 0x8c4170831b062a 0x226c6a988810003 0x1a6410188ce800b 0x1dac18281af0b1e)) (q (w 0x130c16c82f713da 0x234414a82a1052e 0x1ddc4af84cd01da 0x1d544e187210df2) (w 0x354c44084250e0a 0xc5c00288db0c32 0xc641bc88cb1066 0xdf418a88c91062)))))) (q (q (q (q (q (w 0x6ba002c9a91136 0x3b4669829518aa 0x10943aa86f912be 0xc5418c88cb1066) (w 0x1efa1bcc6370c32 0xdf618d83190c56 0x1be44af82950cba 0xc6421487550e96)) (q (w 0x334a261c231062a 0x130c44046658c6e 0x142398d531353 0x1623788d3116a) (w 0x18646c5c6371b15 0xc6450c895e9b27 0x3dc1668881062a 0x10a2142c295050a))) (q (q (w 0x26cc6b44a199386 0x137c22988b91b2b 0xc5418c84a7025e 0x1974239842a9b2f) (w 0x3dc6c7829111b6 0x22f41428d97101a 0x234c23788b5000a 0x1d2c21440059136)) (q (w 0x8c418a831906fa 0x234c6a88004850b 0xdf61fd84e2800b 0x236a215c6f90f21) (w 0x22d445e8a5f0002 0x112c228845307aa 0x130c45a4d8f8c3a 0x226c6aa8d8f08e6)))) (q (q (q (w 0x232c00c80af016a 0x19741d9865a9b1f 0x186433c43b39b1e 0xb6417088db1b1f) (w 0xc6418b8d6c9b2f 0x226c1d988b91b2e 0x1bbc12443b39aa2 0xc6411882a30f7e)) (q (w 0x3ac4068d550636 0x220414288b49adb 0x114c225428584d6 0x35b4142889a9b2f) (w 0x3582142c3b30c56 0xb8418187191386 0x2bc05a844a8767 0x41c4d44d6d8c3a))) (q (q (w 0x33343aa4107859a 0x41c4068d61090a 0x35b422988bd116a 0x357c14a80e5062a) (w 0x234c2378005050a 0x41e66b88da800b 0x1efa142cabb119d 0x19d4440862b0462)) (q (w 0x304c3a5886504da 0xc6c18c845107aa 0x35ac3df49a98c3a 0x35b6609874b199b) (w 0x236c316831b0632 0x18b466649a99352 0x1462666c31b0632 0x170446788c50a7e))))) (q (q (q (q (w 0x236c33d85a10b76 0xc6c18b811b199a 0x26a4609874b0f26 0x1446b88bd11a6) (w 0x18b46b649a9916a 0x32ee65d83029adb 0x1ddc4bb85bb0509 0x36662418c131386)) (q (w 0x26a46cc8d6d11b5 0x22f4469831b0632 0x22e400288d7116a 0x1d2c66688d69353) (w 0xd646488284999b 0x35b630e80b508a2 0x6ba4e2c9c511ad 0x141c305816919a6))) (q (q (w 0xcdc2c4855109fe 0x26d20b4c8cb1066 0x2cda4dac8cb1066 0x146443285a1043e) (w 0x366629e831b062e 0x5a446089b51aca 0x27144678c91118a 0x1e4c30e8d8d01da)) (q (w 0x235c45e8c130e96 0x35b4189800f116a 0x270c3bb84831196 0x22d446b88bd1826) (w 0x366429c8518938b 0x19ec46288c10b42 0xc6c18b8c9102d2 0x233a0b4c61d050a)))) (q (q (q (w 0x18740b48abb136a 0x5a40768d8c82d3 0x2bc08d8313001e 0x232c66688db138a) (w 0x1e4c45c861d0906 0x304c4e187770e96 0x26a445a88d7117a 0x2be00288d308de)) (q (w 0x304c3a589631ad1 0x22d400288d7117a 0x168428c40af815e 0x5a64658d828237) (w 0xa16148828b0cf1 0x233c239816909b5 0xa463168ad7153e 0x33924d4ca8f06e1))) (q (q (w 0x26d628c879b15aa 0x18a24e2c54f10c9 0x1cda54fc61b0a96 0x22e46a687591ad6) (w 0xc6c18c831708a6 0x7c2666c8d70c5a 0x1c841824d6b8a8e 0x226c1488d549adb)) (q (w 0x11bc0578ccd1aa2 0xa46469800511ae 0xc6418b80cd0879 0x11be09d84e0887b) (w 0x41e4698291020d 0x114c45c8d951169 0x2e8a666c3150632 0x1e4c3df85190c56))))))) (q (q (q (q (q (q (w 0x354618d8319062e 0x1e1c602855510c9 0x8c429c86191aa2 0x360e46788c51102) (w 0x360a6c6c6f90495 0x41c432854f0aae 0xa4446d8005199a 0x234c6a988d3015e)) (q (w 0x2be09984e2800b 0x41e22380550895 0x1e3c50b84291169 0x15542ab88cf180a) (w 0x14e418a831910ca 0xc5418b8b108523 0x3541a884489623 0x360e25180151aa7))) (q (q (w 0x360c26d83dd19c9 0x114c083841b1196 0x10a2588cb11117a 0x2f7a672c3150632) (w 0x1464167879512b2 0xe242d081af01ee 0xa14663867503f2 0xc5c46d863717b6)) (q (w 0x187418d88cb1066 0x2b545884bdf918a 0x233c5ef8bf30f36 0x21942aa85571182) (w 0x14e414889c5118a 0x18740028011062e 0x130c23980008523 0x9bc44088bd1136)))) (q (q (q (w 0x1874314826d08a6 0xde429f88ce8003 0x11ac3a580f71aa2 0x8c42618ce508e6) (w 0x236c142826d1102 0x219430e80110002 0xa944af4001916a 0x9bc440889b050b)) (q (w 0x21943aa86f904da 0x354446d43799826 0x114c1bc88bc938b 0x2c4630e862886f3) (w 0x22d400088d706f2 0x2192000c291000a 0x11421bcc53302fa 0x114c3144bdf81aa))) (q (q (w 0x2f7a6a8c61d1827 0x360e30883550c3a 0xde26cac5870a01 0x446283551b06) (w 0x630e80050522 0x1627a895b0bb9 0x1402148c78d1809 0x18c070437984a6)) (q (w 0x19d466286789b07 0x357a6cdc6191b33 0xac412440018002 0x3676306865c9abf) (w 0x41a000c00111a5 0x1cda6cfc6050c1a 0x8c46af4da18462 0x5a600a81689b47))))) (q (q (q (q (w 0x320a6c0c0151b01 0x232c0b44c838b0e 0x232c6c0416987f2 0x36960f585f09b03) (w 0x140a6d3c1cf0b39 0x35bc2144da989da 0x11c26d5c3150632 0xf4433d4dad8c7a)) (q (w 0x2b461548ad09b5f 0x36c6252812f09b9 0x8c44e2cbf31389 0x155444088c51182) (w 0xc5c432826d0a9e 0x36ce29c879311a6 0x186c46d8bf11189 0xc5c29c8db30c32))) (q (q (w 0x2fc63c988d30636 0x8c46d9c2e104c1 0x226c6dbc0cd1b6b 0x2194136826f1102) (w 0x186430e88db1172 0x259c5f886291b73 0x2a2c6b44bf191a6 0x187445c8db90e06)) (q (w 0x35d26b4c8d30c52 0x136c6028249094e 0x1bbc13785551136 0x14e44698bf10f0e) (w 0x355443282311ad2 0xfcc2f24bf191a6 0x354445c4c058412 0x234c18b88b50e0a)))) (q (q (q (w 0x234c5f888cf1aca 0x35560e6859c97e3 0x18a26b2c41b020d 0x1f326b4c8d30aae) (w 0x236c56b88d7093a 0x2b5e46783891b36 0x18ac31c82910c05 0x14e42a7855515ae)) (q (w 0x220444d82310c52 0xc6c18c826d04de 0x21944698d69119e 0x1cac3c989c48523) (w 0x2204118806306de 0x14e418a831704da 0x153c46285551182 0x233c3f9836f8c52))) (q (q (w 0xa446c0816907f6 0x21945f883dd11a6 0xc5c29f89b48523 0x236c395c5a30636) (w 0x230630d88c50c32 0x234c1488bf107ba 0x22043168af2936b 0x9b446b88b5101a)) (q (w 0x5a4238849d093e 0x2fc400089b5119e 0x236c304860510ca 0x646982910c32) (w 0x219446788c106dd 0x1fcc1ff83dd11a6 0x33345f880010802 0x130c46b400191a6)))))) (q (q (q (q (q (w 0x36ac50a82a508e6 0x9bc440889b0462 0x22d41f7886504da 0x5a600088bd062a) (w 0x1462148cafb1949 0x26c4338436f9702 0x230603a80a48c13 0x6ac06f49b58806)) (q (w 0x18dc1668ba6938b 0x3394570875495af 0x4140c14af3916a 0x130c5f68a770cca) (w 0x235c31b8c9115a6 0xa8c15288db101a 0x9bc0b9889b149a 0x257c0a88295032a))) (q (q (w 0x9b4440823103c2 0x16c03187f30456 0x1d5457d86f915e6 0x21942ab88b519ca) (w 0x233c37d88b90c3a 0x445e88cb02d2 0x17d41e885ee8003 0x5a63108664820b)) (q (w 0x130e46488311839 0x17ca37dc5bf0bdd 0xd6422347f38b76 0x600088d29063) (w 0x3422464c41b0895 0xa9418148db8c6e 0x3c00c874495a7 0x2992474c8e9002a)))) (q (q (q (w 0x25e458d8a6585ea 0x2bce1128219035e 0x112422583551991 0x7bc2e64b818c46) (w 0x86e107821a97e3 0x2a042dc82130bdd 0x187c2964c1d8cc2 0x14c43118aa6994b)) (q (w 0x11741bf4cc98a5e 0x187c29a4ccd873e 0xb9c5014ce58b6a 0xe40b64d6985ca) (w 0x140427f81c91aeb 0x161c4fe86590c16 0x120c3168cca9b03 0x345629f8d149b57))) (q (q (w 0x31ce0d78a8118e5 0x2b26dcc483163d 0x106c50f40ad8156 0xa0c0d74dbb893a) (w 0x36f632e8659039a 0x2dfa3e0c7c10491 0xac45204dbf8c42 0x362436d4a418c5a)) (q (w 0x7ec1ec85ca9b13 0xb8425b8a2c9b83 0x371613688249b87 0x13e2637cc6f01b9) (w 0x51c0a08dc7865a 0x278c21b48439086 0x3726066826293c7 0x2f6a6e5c1671441))))) (q (q (q (q (w 0x187c5a34dcd85b2 0x146a6e8c5b51b9f 0x168433d4bc39786 0x375637f866c9ba7) (w 0x35326ebc3af0675 0x50c6e44dd98eb2 0x12dc3354145828a 0x120c4c34dc98c5a)) (q (w 0x183465a85209bb7 0x50c33d86790b42 0x21520a3c621028e 0x162419d4cb59b8a) (w 0x37761f884d29b8b 0x1142644c17b1911 0xf3c6644ddf8186 0xf545534de18a62))) (q (q (w 0x33f26f2c52f1bc7 0x26fc0a24de78b6a 0x32d4414814103c2 0xedc0e7859a8283) (w 0x26fe2408c00828b 0x300665a8acf1051 0x1f2a6f4c4a70cb9 0x8445b94deb8b7a)) (q (w 0x379e2a58de69bdb 0x211c53f82d9028d 0x37442e80c31922 0x259c3c986b51522) (w 0x20fc56786ef0dee 0x20a40a185571aa2 0x50441d861d196a 0x9bc4164147904a)))) (q (q (q (w 0x51e4128147105b 0x20ea423c4830de5 0x210a567c1411622 0x210e41b85390aaa) (w 0x2f6c6c586371b79 0x4fc0a18a9110ba 0x187465a88291096 0x120c42c81411076)) (q (w 0x114c41f8abb08e6 0x21440a0883b159e 0x1bbc4b38837028e 0x209442186f713aa) (w 0x209441686f50f1a 0x173a09fc8551802 0x5062f785f507a2 0x17d20a1c0390675))) (q (q (w 0x282a0a3c58d07fe 0x90430b4825858e 0x20a65b180b301de 0x13aa385c31b0e15) (w 0xedc6d3431b8636 0x13ae30f8c90876f 0x365a416c61b1a45 0x186c6a748378c3a)) (q (w 0x20fe3108d8a9077 0x3222421c5611999 0x14ec5f9484b8a9a 0x176e2ed8c1890a3) (w 0x2fb242ac48d19d9 0x15845c648598c6e 0x2b3e3108cc690bb 0x1f3a527c207149d)))))))) (q (q (q (q (q (q (q (w 0x12f41e347cf8a82 0x2e362a68c1c878f 0x2f605e800b0181 0x30629886070a69) (w 0x36021cac3930729 0xf841e345318aa2 0x14d63108c86878f 0x2fb61d683b1021d)) (q (w 0x2fce23a848106fd 0x92a600c0191881 0x8942fa4c1982aa 0x18e42508a04983b) (w 0x321e1d786609883 0x10e2644c3ad0285 0x32461a28417018e 0x32d6125842b09f1))) (q (q (w 0x372663c45709bd 0x33434f4ccd9a1e 0x193c5738b7699db 0x1ba2687c5fb0c02) (w 0x130e09f820d0986 0x1ba613c827b04bd 0x75c53eca7d0a35 0xd1428c41d783b2)) (q (w 0x31126a7c4e91a47 0xb2c3304c459232 0x31c21b42cb8b1e 0x1b743b584c09b03) (w 0x365e1a284389b17 0x13d24b2c9651a99 0x17f41948da78aea 0x188420d84509bdf)))) (q (q (q (w 0x33c11c82629be3 0x123457b84249be7 0x19fa57bc96d1386 0x129c32f4df58b86) (w 0x37e631084509bef 0x37ee1ff84a509c1 0x37f60ea81df0bc9 0x2172696c5f91a59)) (q (w 0x21762ee85e50372 0x193a4d8c9b116e9 0x12ec3354dff8552 0x12f45014e018c66) (w 0xc02701c13f0976 0x3a702c7db0e42 0x1962703c40107f6 0x1332704c7cd0b2a))) (q (q (w 0x265a705c4d10726 0x4fc3404997827e 0x1e09f80068d03 0x2272342c13f0d09) (w 0x4fc347489d827e 0x1a1e09f86868d1f 0x1b7a346c13f0d19 0x4fc37046df827e)) (q (w 0x1b6e09f86da8dc3 0x1a62345c13f0d15 0x4fc0ce4699827e 0x201609f8804833b) (w 0x280a615c13f1855 0x4fc5f34a03827e 0xba609f82e897cf 0x33c246ec13f11b9))))) (q (q (q (q (w 0x4fc6b44cf1827e 0x1f0609f87c09ad3 0x5e209fc13f1b11 0x1d926c4c68d0da6) (w 0x1a3436f4e0d8dc6 0x38462ff85209c1f 0x384e3f487210605 0x179270ac61914bd)) (q (w 0x3346664e1787de 0x3c00a87849c33 0xdfa70dc90b0032 0x4dc1884e1d8d1e) (w 0xb9c6ea8a7e9c3f 0x17d26eac1750b5e 0xeb46434e218b0e 0x198431c84ac990f))) (q (q (w 0x37ac5a34e238cb6 0x38962be8a029bd7 0x389e0e781cd0225 0x30457fc14b15fd) (w 0x1b643b184969c53 0x2e041ac8448892f 0x7340e383109c57 0x67c0d482d09c5b)) (q (w 0x5f41aa85329c5f 0x12c439d4e318c46 0xc9c70e4e33896a 0x8c406682609c6b) (w 0x38e60a185009c6f 0x14ba71dc29f1405 0x15142974e3d82e6 0x14bc02b852c9c7f)))) (q (q (q (w 0x2f7e1aa8bde9c83 0x25d2721c9c315d1 0x15bc32d4e458c5a 0xc942164e478ad2) (w 0x392e35b80de9c93 0x348a726c57b1405 0x186433b4e4f8bfe 0x9bc49a4e51927a)) (q (w 0x11745014e5390ea 0x395e30f86769cab 0x140272cc0370675 0x35d427f4e5b82a2) (w 0x1c2c39b4d758a02 0x397e0c888749cbb 0x2d423e2c0c30f89 0x1445424b5180a6))) (q (q (w 0x3344fa4e6180aa 0x358c21d49f5896e 0xcfc5984e63896e 0x399e0c3852e9ccb) (w 0x2a9a734cbe31a99 0x153c7334e6b88a6 0x15b42b589350c36 0x6ec34c4e6790ea)) (q (w 0x3344b54e6d8d9e 0x18642b58a5e9cdf 0x15ac2b786749ce3 0x1b82739c9350c32) (w 0x43273ac2970542 0x33c2018c10f0062 0x259c5048e779832 0xa5c15080c502ea)))))) (q (q (q (q (q (w 0x25ac4ff87170e32 0x232c2af8305156a 0x22ac733892503fe 0x224448c82311ca6) (w 0x15a40c5826d0a02 0x24f445582e10ada 0x157e72989351ce6 0x280a2b6c4830ea5)) (q (w 0x157c43a48cb8552 0x246636586da8abf 0x2496317847b0c95 0x280a2afce5f0abd) (w 0x9bc43a4e538b4e 0x17bc55d89309cbf 0x157e2b4856b0abe 0x242c4b98d5111f5))) (q (q (w 0x1c7c35889d50abe 0x391c14a83030e36 0x15bc2b4865908e6 0x24f472f88ab05c2) (w 0x39422afc9391ce2 0x15ac2b782d905c2 0x22441528231156a 0x15a672f88ab04da)) (q (w 0x1c122afc8750abe 0x1e4c691456b868a 0x13444d887750bee 0x12dc2d183ef0a7e) (w 0x26043e386708adf 0x12dc06682e11ac6 0x242e1038a0291f7 0x24c621389c31579)))) (q (q (q (w 0x1fa449ec6f90509 0x2982728c2e11c8a 0x358c73189810a2e 0x33417088fb096e) (w 0x25d2731c62d14c3 0x1f945d085df05fa 0x1e4c3cc896d0f62 0x18b42d185730f2a)) (q (w 0x13d45a0836a9ccf 0x39ce117825e9ce3 0x39e62bb85751405 0xc1a73dcb6d0d59) (w 0x26043e34e7d964e 0x3344f887c792fe 0x2b9c5744e7f85c2 0x2dd2741c64b1d03))) (q (q (w 0x1e5c6914a5994b2 0x2dd452c87e30bfa 0x32ca52cc3450b46 0x2ad22afc55f0c4a) (w 0x32ce17086258462 0x22ac2af826d1122 0x21d472382951cbe 0x157c2b489388abf)) (q (w 0x15a67028ba08abf 0x21d2448c05106b1 0xcb4214455f8abe 0x22ae03088dc90eb) (w 0x37249cc8dd0db5 0x33e427a4d23818a 0x16b43354cf989f2 0xcb44664e058972))))) (q (q (q (q (w 0x34ce2bf8d329c8f 0x31b6196847b18d9 0x134a72fc68b0f41 0x3a161f383750732) (w 0x18402e86850dcd 0xb746284e87841a 0x3a2e0ef86e09d13 0x192a746c48d0c95)) (q (w 0x2872747c62f08ba 0x3a4626684d108ee 0x31e06380cb0d1d 0x3a4e318829f0c99) (w 0xc0274ac62d16e9 0x177274bc2a9040e 0x280a74cc5e50372 0x12042694e9b8902))) (q (q (w 0x3a7e1e48b669d3b 0x1b3a750c4731575 0xe4c2f34ea38d32 0xefc1e1836a9d4b) (w 0x3aa675181789d4f 0x3aae17182dd0dbd 0x168c5cbcb9712e9 0x3abe2078af69d5b)) (q (w 0x992758c4730cb1 0x2f6460b4eb382e6 0x3ade2fb851a9d6b 0x146a75cc2df0609) (w 0x13d275dc1db03c6 0x6fc2f345db8bb6 0x270619689c09d7b 0x24d275fc32d02b5)))) (q (q (q (w 0xefc2f2455f8abe 0x30d421249358792 0x1d9424c4c358666 0x2e405b46e38dc6) (w 0x1d962078874816f 0x2fd22bfc57f0c99 0x19aa760c49f094a 0x1932761c65f0c56)) (q (w 0x17744974ec58c62 0x3b26170866c9d8f 0x10a421c835f01bd 0x1a3a765c40f06bf) (w 0x1c3a766c37f068e 0x1eaa159c2b3033a 0xd041bf470f8032 0x31741618bc89d9f))) (q (q (w 0x18b4757837e9793 0x1c3a62ec4bb097a 0x3b3a387c00f002a 0x93a063c317018e) (w 0x15fa18bc2a102a6 0x4bc663457f8552 0x3b4612d87be9d9f 0x226444588db1125)) (q (w 0xa6c7624ed3912e 0xcbc1a08e1c9d8b 0x159c2b287be9c3b 0xef41e285dc9dab) (w 0x3b5e319837e878b 0x329276cc07f00b1 0x3b6e2a285b509da 0x12643b183410db1))))))) (q (q (q (q (q (q (w 0x11ec39d46d98732 0x129c40b4763891a 0xb1c1884edd920a 0x3b862fd864a9dbf) (w 0x387619383471c39 0x1174371839f1d49 0x117424c4935926a 0x13b42da8e3e9d4b)) (q (w 0x1b407d4e3f8c3e 0x128c629870e81f7 0x22647698893093a 0x13fa387c55f1112) (w 0x170c52f4ed38c16 0x151427f4ee38c3e 0x2f460678bd09dcb 0x22644468e3f1125))) (q (q (w 0x16540b64ee79116 0x3b962768ee482db 0x222c446899b1126 0xbb62af82ec9dd3) (w 0xbaa0d7c55f035d 0x157c2cf42eb8abe 0x2a062af8a808b3f 0x299a58dc55f1635)) (q (w 0x157c15b4a678abe 0x14962af8524856f 0x29a23e5c55f0f95 0x157c5e64a698abe) (w 0x3e2af800e979b 0x5246cc55f11b1 0x157c00c40158abe 0x14d62af85348033)))) (q (q (q (w 0x3232640c55f1901 0x157c63b4c8d8abe 0x32c62af8cb098ef 0x36f25aec55f16b9) (w 0x157c10d4dbd8abe 0x2e362af8b8c8437 0x31ca579c55f15e5 0x157c7034c738abe)) (q (w 0x30062af8c009c0f 0x2bfa714c55f1c51 0x157c6f54aff8abe 0x37ae00787aa8abf) (w 0x362a775c2df0dbd 0x643b34eed9ad2 0x6760ce876e9ddf 0x3c00c80150f05))) (q (q (w 0x4c409687ea8edf 0x153467247eb97d6 0x30542de82b697d7 0x305617982290cf6) (w 0x339600c80151bd5 0x154c0af858b0a01 0x57c2c585069bd7 0x643a04ef18aa6)) (q (w 0x334c5e64ef3801e 0x3bd617b8d7099a7 0x194a77bc2f7035d 0x17ec1234ef9854a) (w 0x3bf6370831a9df7 0x36a277fc3270849 0x547774da98a92 0xa8436f4eef801e))))) (q (q (q (q (w 0xaac4034f01852e 0x3c162c385069e07 0xd1c21c4f078aa6 0x13a427c4f0981a2) (w 0x19ec6e081269e17 0x2f340d7861f05ea 0x35ce17b8d729e1b 0x37d2787c12f09c1)) (q (w 0x3c326fac61f05ee 0x128470d4d739ae6 0x3c4614d8a029e1b 0x6ba789c0830135) (w 0x6ba78ac213043e 0x44c086807301da 0x12845fa4f179502 0x3c6e0e486609e33))) (q (q (w 0x91a78ec5990cbd 0xc4278fc2a102a6 0x3c8615b80ed0436 0x25c2779c0151de5) (w 0x208a791c0250542 0x169c2f24f25890a 0x2a045d281ae9e4f 0x3ca60ed8178974b)) (q (w 0x21d26f9cdf317a2 0xcbc71a4f2b9386 0xdaa796c3151c6b 0x16ac3364f2f8726) (w 0x3cce0de82469e63 0xc0279ac3f909c1 0x4bc4054f379822 0x3cee18d87369e73)))) (q (q (q (w 0x34242a985871da5 0x3cf60dd815a9da7 0x14ca79fc4bd1c69 0x3d062a78de59bca) (w 0x365a7a1c28f0a5d 0x22343ea899f137a 0x3d1659085e4937b 0x1f3a7a3c3990dc5)) (q (w 0x222a3e7c32d00c6 0x153c2aa85a1137a 0x3d266e08124937b 0x22323a6c74d10a1) (w 0x359e5ba866b1ace 0x2e827a5c15f1441 0x18c3fe444f889e 0x286650c86fc9e9b))) (q (q (w 0x16e42974f4f881e 0xfe424f87c29ea3 0x3d4e27184df1bf6 0x1f0a7aac9c50851) (w 0x29927abc3fb0802 0x25ca532c1af12f2 0x103c21481ab8356 0x353466f84d29eb3)) (q (w 0x34d46a64cdf819a 0x3d6e0d58b769a6b 0x3d7e40f8f5d881e 0x25427b0c5bf0be1) (w 0x31ba7b1c4b71ac6 0x2a2c7654f65852a 0x1c0c4e186b51ecf 0x154c2804f698dfa)))))) (q (q (q (q (q (w 0x16540d74f6b8b0e 0x3dbe2428a6a9edb 0x7ac0934f71903e 0x3a06740864e9ee7) (w 0x33f258bcb1716c1 0x29927bac54f0b86 0x1d342144a659636 0x3dde39087bc8e9b)) (q (w 0x3de642c859b13d9 0x3dee33685a10a5d 0x3df65de82591c89 0x3dfe3a589631a99) (w 0x103c19683450852 0x1842d58d889f03 0x263406f8f090cda 0x1d543a586b712c6))) (q (q (w 0x392c3b04f83819a 0x9942fd8f829c97 0x3341708bd304c2 0x375a7c1c75515f6) (w 0xde2818501006e 0x99e1a5817704cd 0x18d411b81f718a1 0x375e6498bbc83ef)) (q (w 0x35327c2c48314d5 0x3347b14f87867e 0x169c0ba851a9f13 0x39362bc8e4c8b4f) (w 0x22343ea8b911b2d 0x127c25280189f17 0x1d643478c5c9f1b 0x3e2c6cb826700c2)))) (q (q (q (w 0x2f44066840f111a 0x99e1708e7f1e9e 0xc125cdcb9b0849 0xbcc6c74bd19eee) (w 0x349c2d08bfc98bb 0x3d8c43f4bfd9a56 0x844e24d8f819a 0x77c33649c58852)) (q (w 0x3e2e1968f589e9f 0x3d7e2178ecf1ebd 0x29aa7c7cdfd1b11 0x3e127c8c40f019a) (w 0x3a9a7c9c0cd081e 0x25966c5834112ca 0x9b42398f5f121d 0x3d6470e87049ebf))) (q (q (w 0x259620789649f2b 0x3e5e06f80230851 0x18c104898b01c1 0x64c0c880a29317) (w 0x3d7e7af8f909f33 0x1adc4b1877719bd 0x337e3aa874b1386 0x3342078f851ebd)) (q (w 0x3da45e98f949ebf 0x38647cac45d019a 0x15ac4944f919f22 0x251c31b86790c3e) (w 0x25147c882d905c2 0x3e6e10183049f23 0x3e427cec5c70cfd 0x9a413688af1ebe))))) (q (q (q (q (w 0xd1c5c84f5f8002 0x1046c44b919e12 0x31e663c80e09f23 0x3e7e7af8f8b1115) (w 0x1d2c5bd89631f0d 0x103c4b2842904ce 0x3e3c7734267912a 0xd9471a84bd185a)) (q (w 0x1e643db80df00ba 0x35343b0875d0d6e 0x103c133832f1c3a 0x38640b984f1019a) (w 0x2f4c13282610bfe 0x11ec24680cd1ed2 0x259619d8a6684cf 0x3b9e6bc84011c0e))) (q (q (w 0x25ec6c583410e09 0x182c31e8ee70fde 0x186433c812f09c2 0x99c16c82e11132) (w 0x1234248847b1012 0x2224066840f0c8a 0x36f2133c473112a 0x34ec4bdca5f03f2)) (q (w 0x2f326c5c6190c6e 0x1864773c5951b26 0x3e5443388991332 0x225c23980cd1056) (w 0x21fc7cf855504ce 0x3d7c44a800104de 0xb8469d88989f0f 0x99c44b8f8705b2)))) (q (q (q (w 0x1554137887f0002 0x99e7af88951f3e 0x1f527c3ca8f06e5 0x35340b9833f16f6) (w 0x1d2c57d896304ca 0x109c7cac0cd0eaa 0x3e7c7af8895081e 0x129c6c84fa184ce)) (q (w 0x3e967ba8bcc9f47 0x1a7c575888d02be 0x182c3158637112e 0xb8444c86190cf2) (w 0x15541338fa105b2 0x21fc066882b1f3e 0x99e7af889504de 0x225c31b8f650cb9))) (q (q (w 0x3d8c44c84730906 0x334137887f04ce 0x18a27b2cf5f112a 0x2ba44458f9f8aaa) (w 0x226430c840f19be 0x18a266fc0cd1ec6 0x225c16c8b47137a 0x115466f84831eca)) (q (w 0x226430c84c5081e 0x9bc43f82671ec6 0x3d7c44a80cd085e 0x26f664a8bcc84cf) (w 0x32562e0861f14bd 0xbaa5cdc32d1735 0x2bfc7a84cdf8b1e 0x182c31d8f5f835e)))))))))) (q (q (q (q (q (q (w 0x1e6472782609ecb 0x365c3b0875d15f6 0x297c16c85a11c9f 0x33927d0c6191a76) (w 0x365a7d3c49d0946 0xcb44d9c40f1366 0xb8450c82609f53 0x295c5564fab8462)) (q (w 0x295e25e834113e2 0x3cda556c40f1f55 0x5543e08f3785c6 0x1d5437c824f062e) (w 0x391c21487190fc2 0x1f5c4ee84289f57 0x3eb6207832d1742 0xcb47d685f71a7d))) (q (q (w 0x9ca7d6c573081e 0x3ebe17d82738486 0x32c66e4fb184ce 0xcb47238fab0d5e) (w 0x16840604fab881e 0x3ed61a288509f67 0x2a9a7dbc5d319fd 0x370433f4fb98b82)) (q (w 0x2f1c0ca4fbb824e 0x365c3854bc782be 0x12ec39b8a8b0e76 0x1bf43818327097a) (w 0x103c1308aad10ce 0x2ab6170862d0462 0x38d27dec6f90491 0x1f6c2148a9b08f6)))) (q (q (q (w 0x33c52b8fbd0eaa 0xa942078aad01a2 0x285c76540cf8462 0x1bbc37b89630d6a) (w 0x37a52bc95f01a3 0x33452b4aad8d5e 0x99c71ac2a514af 0x3ef630385029d97)) (q (w 0x2ef27dfc72d1661 0x1043d44bbd9a7a 0x264a020c3471722 0x108441d4b91941e) (w 0x3f060b982629a7b 0x19b27e1cafb19dd 0x3abc3f38b651ad2 0x2a2c25e84bb0fa2))) (q (q (w 0x29641a28b6d0eb2 0x18b420785a31b2e 0x1b8479d86ae9f8b 0x3cee17382af01be) (w 0x38da7e3c5a91405 0x11ec57d83c71ad2 0xabc3aa874b091a 0x3eb45c28b151f93)) (q (w 0x226c20784f10ae6 0x11ec5014fcb8c5a 0x3f242144fcd891a 0x15cc1968fad162a) (w 0x2ab27d6c62d081e 0x65418d805b0e6e 0x5cc15781510dc2 0x257c0f082e505ce))))) (q (q (q (q (w 0x3442a48e3704c6 0x24a47d6891d1ed2 0x18b4469840f1f8a 0x271218dc2670462) (w 0x1a2c364815b004a 0xba60ed82e8804b 0x16024e2ce3704c6 0x17dc3844aad9cbe)) (q (w 0x1c2652c83451296 0x39f2523c2f5148d 0x207a72fc0630412 0x1d4c23984911d9e) (w 0x22bc4a2842f121e 0x99c457856d04ce 0x187c7a44ecf928a 0x3f261ff84e49e93))) (q (q (w 0x35be5bb82b11add 0x4d41188f53103e 0x3d4e2178457081e 0x192c26485a11a51) (w 0x34a631684b71b92 0x2ffe114868917fd 0x117c06d80c706e5 0x18c1f8806b00d2)) (q (w 0x1ff4158810101fe 0x2ffc0968131103e 0x1d5436386f90d6e 0x34a44a38751151e) (w 0x270c3bb8a170fb2 0x103c213874b131a 0x8a47a9890f0906 0x1a6767894504ce)))) (q (q (q (w 0x257c13080631e75 0x3447b482770ffa 0x3eb47e2821b044e 0x215c469840f0636) (w 0x33413382310c5a 0x3d244dd406b928e 0x36bc3e1863d144a 0x4d426f84e3074e)) (q (w 0x492063c2f30cf6 0x115c06340db9e42 0x3b3c4a2842f00d6 0x24c2035c069127e) (w 0x24fc035890f0906 0x1a64a2840f00d2 0x14ca035cb270605 0x10bc7a88f411cc2))) (q (q (w 0x33a18dc61b0aae 0x18b400082a51f56 0x380c66640cf84ce 0x38dc14f82af05ce) (w 0x12340688f6912be 0x139c0b9831a9263 0x1d2c57d87bf04c6 0x33b421388a70eaa)) (q (w 0x33c06682311262 0x1a43168001081e 0x38d445940cf84ce 0x2712067c267019e) (w 0x33452b82af1ed2 0x198c1338ecb0462 0x2d0c4af40cf819e 0x38d47ad880a8637)))))) (q (q (w 0x99c067840f025e 0x1bf42398098819f 0xc9c1a08e548133 0x1c1470c8a6b05be) (w 0xa8414b896b1eb2 0x33446b840f14ae 0x33e13380cf1162 0x258c1318b931a99)) (q (w 0x1d2c273854f15f6 0x2e1469f88a70eaa 0x8c4207832d1f52 0x22cc30c84f1019a) (w 0x22b403485731f96 0x33e13380cf1d96 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(2,279807698323500494243930701892),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,2150183031687633335066416898154518),(19,15827612679809471152133),(22,1121523314164293729),(24,8117414157133615939717),(27,1044961022799282325),(32,31435281412781740199690247),(36,9076843046387410083975),(39,113260906021007),(52,76171476981948816066011221),(53,35738289143816),(61,1067447680156934276),(69,7600779218981177393286),(75,1720444882952634419),(76,170988889874514),(84,15975249690491451785235),(86,87970930647182),(87,123709555343505),(89,12081062043),(91,63475284052849770200481939),(94,12080873621),(96,1071984270166769830),(99,9408956502255955804353),(103,41875245884805728435943511343537774677),(104,169880385658902),(109,477902285560816616055990624398),(115,1270064574820999191),(120,1126020867819806867),(121,138555176788092),(125,5760867886269935744369493029289988),(129,154487894016080),(130,1085497268139319472),(131,1108004270019068039),(141,13208945174268498165830),(159,32040223829836485148057604),(160,76775681939149551442460846),(161,13691822245),(162,131957302001805),(163,9335137996365679403184),(171,1315079681447600132),(172,1315106070263595045),(173,1315106069726666756),(180,1148557009375387823),(182,76473302878739515617616004),(183,12545173125541533229092),(184,7674638254518985392264),(188,1324114368627269638),(192,1121523314164293758),(193,126455515504774),(206,1580821747216007212),(210,72846562326915467196104877),(213,2793559),(215,102266259734690),(235,108210298305266000442286118),(238,170427658133519),(240,20669964324),(243,128452426897000134244352014),(244,12544222866021097775172),(246,7674777877104563585159),(248,136904768807128),(249,102266662445202),(251,4685968444562810060859),(269,869296994543542434),(286,118209647976595),(288,1144052860663316666),(290,27807507699143586621923340),(307,6235476935654773530676),(313,16644571189),(319,155039394127890),(320,126941712344346214680379418),(322,169333179818037),(327,1144046262788087982),(328,1400689310483333182),(329,9224227824150620029085),(345,307041168638452088749129302044),(347,869298643609600157),(357,1139543211641315501),(361,9298023808193998979227),(362,1135012671898681500),(363,314474553079800153585719427120),(372,38085074315869460290175015),(373,106115691282594),(374,1148524020670759074),(376,1720444882952806462),(393,80273342496835),(395,1387164214929825837),(397,18858082357),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(408,12101532542244747280389),(412,15302492357),(413,13691822212),(414,15302434948),(422,12027736550504854511622),(427,170978085085234),(428,126457663250566),(431,103375702624076647056949270),(439,12138453053641413378118),(444,8707908163813707849909),(446,1013428677307007121),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,986377388634980484),(454,119860593524899),(458,15385052987366054699085),(465,126034501605920164077404172),(469,594278926303732231058777817224),(473,38386973823958132034338845),(475,138554573168781),(482,13577312604388730724423),(483,1860056472676393039),(485,139104999931965),(486,128452427041132916653998094),(528,119861130453138),(533,2924853),(542,188022797295683),(546,229254349103172),(548,118761685827734),(551,13614260143428863828028),(559,1585320401255923739),(563,1720444885033402462),(567,1013430876397641885),(587,2150173130585465956269840052797468),(609,2271773491464582780496249394085892),(615,292768063861080086),(629,1148554810352263265),(631,15436906723),(633,62870636653085369849487502),(637,107598382910851809831845897),(658,8301953676907440742550),(660,8560320698774472663204),(664,76473745654667421699965096),(666,9408979020803177095330),(687,631425893670518123384773517474),(692,309521886228262374873621823536),(693,6912925781),(694,563003285440045109),(695,572019281996030039),(703,14020088513049668362285),(704,13429734148748914294828),(705,13429788193594314162220),(706,13429788191944442740780),(717,1080994217999302828),(718,1135039063399170220),(719,76171219038349435975631020),(723,13208377720715449483311),(729,13503521126143398363182),(740,1144046262788341934),(741,1080995317645164718),(742,1144046262788145326),(743,1144045712428351662),(749,484582695638971730457588180224453869322289),(769,1909593318791725106),(772,4685968444013859700798),(775,9335043396581295685780),(786,35738289143861),(800,9076816018191502762162),(801,574473698510493251341944684678),(808,7707625167042290613445145177653308),(818,1148557009711145135),(829,17114710206),(830,1135032458745126981),(832,1751936540138848260),(833,138555176222784),(834,1769950938648330244),(835,1787965337157812228),(836,20671078453),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,13134568226422340083780),(841,1878069770264739893),(842,53332488617992),(843,71333560125763489279221905),(844,1769972931565568044),(845,1391681010508931132),(846,2810165),(847,463921344993206294),(850,3318029),(852,3481873),(853,124826092160020613624643610),(856,3449113),(858,3514649),(859,3547417),(860,3186971),(863,3350811),(866,3514653),(867,3547421),(869,3252517),(872,3252519),(874,3350823),(875,126035017979635242799349786),(876,20605184107796781495978786224519790620),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(881,2515281263158786803703400460992540),(884,170428396429350),(886,11252991316006586122306),(888,4612194978517769166877),(889,563000536660934709),(892,3547445),(893,8892393620597305114799),(895,3137847),(898,5839167558),(899,14942340130748496445506),(900,314470926191642830307068665938),(901,218259904036963),(903,5132058750629512045026725770035252),(905,208915598762076),(906,80273342496875),(912,3547457),(913,3252551),(915,3318109),(917,572019281995890755),(919,3023177),(920,2695176),(921,1932101420115869704),(923,1878068121400131634),(924,1945622115810689074),(925,14610298737421724516418),(926,1927607717301207090),(927,3318111),(928,92368775725188),(929,1026900988382969956),(930,80273342496852),(931,864771401797632064),(934,314470925933374892579842736196),(935,114860497536637747409420373),(937,563000536660975669),(939,1044961022799618212),(941,3449175),(943,1544804499364626494),(945,119688268305299409180672066),(946,186923755429973),(947,1134987379439861884),(951,1035947774888738918),(952,1143994578694602878),(953,1080944183911415920),(958,235851754471441),(959,963850593599782998),(961,1035908187637710950),(962,1008886589873487968),(964,126034501659974905484714052),(965,3449189),(966,3481957),(969,3383655),(971,3449191),(972,3481959),(980,3210102802481169088534),(981,810728206269186100),(987,3481969),(988,1134992872366907445),(991,1860053722890649650),(992,6247244621162532862840330510188548),(993,136354073264332),(994,238054401359922),(995,14130777969297078075414),(996,5132046386041928847735396098187420),(997,1139516821281816738),(998,9335178533160573698252),(999,4612194980716322758673),(1001,14056927951404959334448),(1002,1035926876180766772),(1006,3137893),(1007,9408924974859943280809),(1013,88514981232656),(1017,9408924972659376775344),(1025,11275468809),(1026,119998505593084561080893444),(1031,1144039658134085701),(1042,1139543210634780829),(1044,628949711360424914528448520347),(1046,9187550532977523703905),(1048,74357424381469331744735366),(1050,810733703222796349),(1051,1121520016703504534),(1053,9224493560170953719986),(1055,140204712845487),(1057,15053034108739421585474),(1059,563003285440004149),(1061,9076883578782177681577),(1063,1085491220020134095),(1064,13208440776058035019846),(1066,1878069770868924493),(1068,140204712763580),(1070,500916249433740747871160036878566971506754),(1075,4685896380921659506710),(1082,186923755413586),(1089,7047444454062500708488),(1096,126457663250575),(1102,262468981064678267941168398340),(1109,218257487486985),(1115,12101573076292473487368),(1117,154487558414404),(1119,50583239688200),(1120,62871706577752443885592712),(1121,436895897662758920),(1123,3837359667078345818120),(1124,1108005919353659542),(1125,20771337592410081520240230993746149422),(1126,1878047778421571637),(1128,140204713099454),(1130,136349240836228),(1132,869296994543485073),(1133,1148557009375502556),(1134,218257487486980),(1140,119860593524820),(1149,572017632325853249),(1157,18777495598732707710884520403124232238),(1164,1319612968828518444),(1170,1711436585126027349),(1178,500916249433730844350698202408922258997276),(1180,32038969451239472898433028),(1182,238052656554037),(1189,1540287703718486098),(1190,2892057),(1191,1720444885033271358),(1192,1540282755446382614),(1193,114860497212369227316109380),(1194,1715922041267961924),(1195,4685981958110806671377),(1196,3416421),(1197,3023205),(1198,1441220604597764125),(1199,20670021685),(1200,1148536666665402566),(1201,3383639),(1202,76171182117838041390874756),(1203,3383607),(1204,2547993),(1205,4161183766),(1206,3416445),(1207,3121505),(1208,30225580658762184805892100),(1209,2293847),(1210,14093884496544566927422),(1211,17114710227),(1212,1148555905367113890),(1213,77078356178969068458991778),(1214,1589840493758890006),(1215,1544804497485185046),(1216,1540282755446104086),(1217,170428463489046),(1218,140204713017564),(1219,186923151450197),(1220,1148536666665402518),(1221,508942496181698577),(1222,3383679),(1223,3137917),(1224,314474553079800153585719410768),(1225,1387144422915194909),(1226,1387154319325175837),(1227,314470321470415540720478142508),(1228,8707854093673433104436),(1229,8744567407048492089396),(1230,1067421288924741716),(1231,13208364209916567396422),(1232,140204712886460),(1233,423388948346871830),(1234,136350247157824),(1235,2531613),(1236,1914087020935282696),(1237,12950091770787864870978),(1238,3579091736498750930966),(1239,3137889),(1240,38387896287281850679541840),(1241,463918596079779862),(1242,72845344589573134576918664),(1243,3449141),(1244,176478126587984),(1245,140204511772865),(1246,1148553161084338338),(1247,1585329197751640141),(1248,13134550210373489418276),(1249,3416405),(1251,128105990357056),(1252,9335137996365948010692),(1253,229251731570724),(1254,228704928890960),(1255,187473242849360),(1256,8560320698774472466596),(1257,1589840494832894014),(1258,3514721),(1259,176478126571600),(1260,2629941),(1261,1391648023146627120),(1262,3449173),(1263,27808430166961558508511244),(1264,3136315825087020679204),(1265,115465033918161135642271766),(1266,139104998891581),(1267,169881056804944),(1268,1720444885033402430),(1269,228702781145136),(1270,140204713017532),(1271,1720444884831944769),(1272,1720444885033271361),(1273,3137857),(1274,572010484829003824),(1275,4685968442362645954608),(1276,136905774579798),(1277,3137905),(1278,1139543212245614780),(1279,571992890159792166),(1280,1720444883154198590),(1281,262470492037476332793191841836),(1282,1139548159443640477),(1283,14093884491596093440062),(1284,3416373),(1285,1139543210634739869),(1286,32988906012694),(1287,2793781),(1288,2924885),(1289,31435797993682746101760036),(1290,436899747094724676),(1291,3514709),(1292,170979763044420),(1293,139102986403949),(1294,123314603042287727034376258),(1295,1139531666702352538),(1296,9335097462319832473764),(1297,186922681532467),(1299,314474553079809160784839688240),(1300,1139548159779184797),(1301,986376289861681294),(1302,115465033918152339079282710),(1303,10478313637150787346444),(1304,102767254987942251570307154),(1305,571992890830897190),(1306,227052506890262),(1307,3121461),(1308,562996686222671901),(1309,4612235510911798231069),(1310,3121509),(1311,1391681012522254396),(1312,14020097521897922011165),(1313,176475643224114),(1314,53198639728292136364343429),(1315,1148520720055378070),(1316,3121463),(1317,38388006873149807557754918),(1318,1396185707835703334),(1319,563012082002829357),(1320,4686035995257544884284),(1321,169330361204789),(1322,2271904730338006202848682145497134),(1323,47834460553269),(1324,38387896287282400838008919),(1325,3449161),(1326,3837359668177857445896),(1327,140204713099502),(1328,4686022490508124414017),(1329,111225344864159682825683021),(1330,9408654724793481052317),(1331,76171182117838041390874820),(1332,1139514621721690274),(1333,50583239802902),(1334,4612235510914550038588),(1335,4612235510914415722556),(1336,13134635782615975370788),(1337,9076816018191838306482),(1338,2793801),(1339,139102919516317),(1340,175930383802416),(1341,9335097462319832735908),(1342,108210298332288151586324518),(1343,170428463489062),(1344,1139514621251829917),(1345,4686022487209388245054),(1346,9371810776241157619854),(1347,1026919676791791668),(1348,1724931989905834064),(1349,3514711),(1350,1400667318371532822),(1351,3481929),(1352,1396185707835727910),(1353,9335160511064878760114),(1354,1531277205324840989),(1355,1927609366165815349),(1356,1121531562716561622),(1357,1711437685778513980),(1358,4612172460519632535612),(1359,136905372786904),(1360,194068164886588),(1361,3579091739246523301948),(1362,1026926273861558336),(1363,117661570228358),(1364,136903560536150),(1365,869299193499615293),(1366,277331515939669825596911108140),(1367,4612235510912603635741),(1368,154487558414418),(1369,2398355985748044693540),(1370,292768064666509362),(1371,68723839320117),(1372,2293911),(1373,193521630584924),(1374,228706002673756),(1375,22078996488),(1376,1657386792460812336),(1377,136904231526496),(1378,314474553079809160784370073648),(1379,16711589972),(1380,4612235516959917588540),(1381,11879637126),(1382,1121521662883037248),(1383,9408979020254428192974),(1384,14020088513050473668653),(1385,1441220604597878837),(1386,3514697),(1387,9408979020804116619421),(1388,3375126),(1389,2547734),(1390,3355754518),(1391,136903559659584),(1392,3547144),(1393,1585329197751713809),(1394,186923755470933),(1395,3121493),(1396,1531279404817883218),(1397,574473397570256365456716431445),(1398,209463743840341),(1399,14021056788618216644668),(1400,76773873662775535761793077),(1401,77077913146324988097437841),(1402,3394583759516047278088),(1403,15385147574503101579341),(1404,869298093920936096),(1405,3547447),(1406,238048428572710),(1407,1040433780048076967),(1408,8117414171977224265868),(1409,136904500060260),(1410,136904499298368),(1411,136902151143476),(1412,1711498158918287452),(1413,3023129),(1414,2695449),(1415,4612235508165301149756),(1416,136904768684247),(1417,4612235508165166907452),(1418,4612235516961729716306),(1419,7708197100478707265419444872773700),(1420,136902084042816),(1421,851279847053607069),(1422,1711436584052219964),(1423,15385147558010427047996),(1424,3023201),(1425,1589827848435712068),(1426,3837359667078345834564),(1428,2629654),(1429,54407417703705208710266932),(1430,138555176222772),(1431,35738289045526),(1432,12101573074642400837702),(1433,139654687866932),(1434,1148538865957093533),(1435,1085498367650930864),(1436,1860056471401144342),(1437,12988039205702968508501),(1438,436895898468384797),(1439,508960090381525060),(1440,2924873),(1441,2531609),(1442,136903560437846),(1443,1148557009711120574),(1444,170437120409622),(1445,1139516820342235293),(1446,16711688276),(1447,2293765),(1448,95668787273879),(1449,109413085282471),(1450,12987016795678822875185),(1451,1540278906014556182),(1452,292766964349321224),(1453,572025878327337020),(1454,631423777865852867689424634001),(1455,4169401061505099153430),(1456,14020088513050473963612),(1457,1108009767241474203),(1458,14020088513050473570349),(1459,311992929939422362203222278210),(1460,1040454673789214919),(1461,74356907845604322249982004),(1462,124825649627337670324174870),(1463,1531292598621872157),(1464,12101573076290661130248),(1465,7674638264415596716168),(1466,14093884496544566927454),(1467,1531292598487629853),(1468,3137895),(1469,1121523316177813670),(1470,1873554624960036872),(1471,1108005919353659590),(1472,8523368657781697724548),(1473,1062975421308764229),(1474,12544812896396356763712),(1475,4686035991410395021341),(1476,468418346409443336),(1477,12544812889799421239348),(1478,626470506366937855769185632413),(1479,1010197459362789713817104908354),(1480,1535763210618421277),(1482,13171484235866900856880),(1483,7748766872050630666602952947974206),(1484,2924825),(1485,32644834507279763912695890),(1486,1085491219751624864),(1487,1013430327178428573),(1488,14020088513050473963580),(1489,140204511772783),(1490,626464157218722869561577939092),(1491,1139548160853319868),(1492,1080990362929848404),(1493,126458199326803),(1494,1080981565830127687),(1495,563003285842878486),(1496,309521886228293921513503588400),(1497,8560320698771720708229),(1498,1148553160883462334),(1499,1477242807164370961),(1500,855780147005145233),(1501,4686035998008270356542),(1502,314473646274736963223181312038),(1503,72846082459336082153635976),(1504,139104060145787),(1505,314470019275912684102266372134),(1506,9076870068535266418886),(1507,70126147164342885991891080),(1508,77078097883990500807295133),(1509,1396256088727183382),(1510,1148553156588044450),(1511,572010485097603134),(1512,202864257908784),(1513,20804255763),(1514,1531277205727518788),(1515,1585336894333083677),(1516,1585336894333083733),(1517,140204712845502),(1518,140204712624237),(1519,1108012516356276359),(1520,4685909895569302265918),(1521,170429872848918),(1522,139102986404027),(1523,307041168527758110209454997532),(1524,140204712845505),(1525,9408924972108949561510),(1526,7564052382712339865754),(1527,14020088505352483135548),(1528,1144046262788145329),(1529,123314344747336099095494722),(1530,981897982156210240),(1531,62870636594536924620849285),(1532,1720545490481061935),(1533,1144034165945630846),(1534,7464543298107294409687738402742352),(1536,981897982156251301),(1537,3137817),(1538,13577312605488242237457),(1539,1585335794821406800),(1540,14020097521898996146236),(1541,1711436584052031547),(1542,1148555359906619582),(1543,136353871487108),(1544,1720444884831576111),(1545,1121531562716569815),(1546,9408924951216282419357),(1547,307042983687519092713074475052),(1548,1387164214124494853),(1549,307042983687519092713074475057),(1550,8892393620597372199057),(1551,13429788193594314162225),(1552,1139542110049312935),(1553,114859759342597481028878381),(1554,14020088501504192159789),(1555,1711436584052072507),(1556,13208337187768912715823),(1557,841831266974935055394060419076),(1558,13208337187768711766095),(1559,9408924972660920287408),(1560,13134568226422474448964),(1561,119687567288490562035482690),(1562,881516070503235683983752314957),(1563,175934544551998),(1564,175934679785537),(1565,14094897809210108289103),(1566,1441221708136063035),(1567,940942028867007175288410374204),(1568,139102919237789),(1569,1477237858892283921),(1570,1026940575633997924),(1571,7708216907519667890909368912805932),(1572,118761685827607),(1573,118761685434439),(1574,9298285048309339897980),(1575,1603340298196131908),(1576,1720444884026376251),(1577,1148557009711145167),(1578,1148557009375166637),(1579,1148557009375109293),(1580,8892262985418631422092),(1581,1085494518219399313),(1582,140204511797441),(1583,2271899778577775274351287710793772),(1584,15053047628335000698926),(1585,626470504595802700874704461969),(1586,2150187984959095415146879673450502),(1587,981902380337037398),(1588,238048428474390),(1589,53332622835720),(1590,1531292599561445461),(1591,35738289143830),(1592,1139547059999326365),(1593,76473265944715673285705885),(1594,1117011469273710724),(1595,9408947495604309033122),(1596,468418346275225608),(1597,1860056473280430142),(1598,14056905430107817787460),(1599,1085473625820594321),(1600,5132058769069541985837987443212450),(1601,1139543212245352635),(1602,193520556802127),(1603,139101979844796),(1604,14832672933),(1605,35738289045512),(1606,76473782548131927001776290),(1607,1108003719121911955),(1608,188023401275411),(1609,2941239),(1610,140204712976591),(1611,122408425186410819356295234),(1612,34087410778120),(1613,119688342092277903713206338),(1614,121501739679752),(1615,4685909895568832315421),(1616,12913288357382778961998),(1617,1108010317332922518),(1618,9408911461862038323398),(1619,1139543210634682525),(1620,1032519071119906817084119228484),(1621,1585335794821480533),(1622,1585320400853245969),(1623,1585335794821480477),(1624,1085473625552068770),(1625,69823350931509),(1626,31435797993673398306619428),(1627,74357498235999620187865238),(1628,1032479775865302696979031826500),(1629,292768064666484758),(1630,846779546430898324),(1631,74357498236005667501834374),(1632,436900847076155474),(1633,1860056473280561214),(1634,1080995317645164735),(1635,1117016417411711136),(1636,71939646596776409689276550),(1637,4686022494356415168604),(1639,7674638264415596716172),(1640,8892267488468502978700),(1641,9408965512754818810018),(1642,6493974569610130817159),(1643,140204444549336),(1644,1144046262788169902),(1645,12987985065750416711748),(1646,18790662151),(1647,9335137999112310874274),(1648,886461786031288140784655122479),(1649,13134644787616005505101),(1650,981897982156111924),(1651,812187197062890234389511913540),(1652,108211847831768195333365839),(1653,1477290084553752584),(1654,56631023558741),(1655,1396172513696170031),(1656,51509735027119074660946957828498800644),(1657,13208337187768711651407),(1658,7674638256168252850309),(1659,1441187618913361937),(1660,881501563393400308432514744324),(1661,1531279404817883141),(1662,9408961004756541432034),(1663,14020088513050138124341),(1664,131407076188294),(1665,131407277514886),(1666,1585329197751713884),(1667,193520556818449),(1668,1139548160853319900),(1669,9408965512754282160262),(1670,1540298698834763798),(1671,4612100396326377119773),(1672,1002765588071216758497387053122),(1673,1121515068900688019),(1674,1612350795918622799),(1675,34156213156237184021954608),(1676,62870636653085369849487496),(1677,1139516821281767452),(1678,9335178527112722612397),(1679,15237506058024617820198),(1680,8892375604550803300525),(1681,2293779),(1682,1062977070912282788),(1683,1121526065091354820),(1685,1121527164602982497),(1686,14093884491595489370191),(1687,307042983687519092713074475045),(1688,10810269458237556883522),(1689,170159296342097310289177305555532859613188),(1690,31435871780660140451610662),(1691,1008927827197288604),(1692,14130714927699797540944),(1693,140204713124030),(1694,619045283798388354345298444434),(1696,3984965149814424248402),(1697,107606942218118060183298116),(1698,13134590746619634556964),(1699,563012082338471996),(1700,14020966716625669070893),(1701,186923352809557),(1702,188022327492678),(1703,13208364209916567396439),(1704,136904768757975),(1705,118761685901447),(1706,1135039063399170237),(1707,50583239688214),(1708,436895897662758934),(1709,4686035991409254170653),(1710,3547158),(1711,1387177408264028189),(1712,1531277205324726301),(1713,12655038445049581412374),(1714,1108005919353659527),(1715,63475687685751986537701670216299954228),(1716,314468809833471633322033012780),(1717,136904701681880),(1718,238048629997616),(1719,4612068869479248314397),(1720,140203907334319),(1721,9408920436071313178774),(1722,71335183677961894102401192),(1723,1013430876934635665),(1724,1085491220019675281),(1725,932349588215693462),(1726,140204511731943),(1727,140203907473598),(1728,1540282755446358035),(1729,18790662161),(1730,1067452079008948356),(1731,1148557008569901229),(1732,30830043577577798159613956),(1733,1148557009912299682),(1734,238047824592932),(1735,58035080741379220653645876),(1736,123709823844509),(1737,140204713124015),(1738,9335137996365948010660),(1739,1540287703248683030),(1740,9408965512754752176334),(1741,9408965514404019617998),(1742,139102986592444),(1743,138003206561927),(1744,1878068121400131637),(1745,169333179719709),(1746,8892402629995650343087),(1747,107598567378292548068548676),(1748,1040457421158686884),(1749,4686036005155297280085),(1750,1148538865957093530),(1751,140201759989950),(1752,1013428677374484637),(1753,1396185707835703318),(1754,1396185707835727894),(1755,1396185709312221237),(1756,15385147560759206117436),(1757,1139534415481462938),(1758,9335178522162974015650),(1759,1148538315999994054),(1760,131957436235919),(1761,115465033918153988346748950),(1762,1085497817693724804),(1763,13134550210374361849892),(1764,14093884498193632993367),(1765,9335097462319832539309),(1766,140204712845375),(1767,1148557009174192318),(1768,1148557009375518910),(1769,17114316911),(1770,572024229797994543),(1771,11474370266987869544486),(1772,228704257720390),(1773,1531292599292977237),(1774,193520556802065),(1775,1108003719927611415),(1776,71939646596776409890603142),(1777,131406002446470),(1778,74357498236005668575559814),(1779,1148554810352263394),(1780,1139548159779242141),(1781,1085493419445690537),(1782,7674633757517434462344),(1783,13134590744420476936269),(1784,1148538315932745878),(1785,11438305440071300571142),(1786,140204511649967),(1787,9335178530961348853917),(1788,1148536116573946006),(1789,1085491219013042333),(1790,13577312602188096593959),(1791,14020088513049064382509),(1792,1720444884026613847),(1793,2576128491667288936085707345477676),(1794,14093884496543895789647),(1795,1013429776952729733),(1796,9335178533160036696237),(1797,193520556818509),(1798,12876304794493026664514),(1799,262463237744553761983627837444),(1800,13208364209364596580390),(1801,210560839303228),(1802,140204713124078),(1803,13577312605488242499632),(1804,6308946005),(1805,1008926177124515936),(1806,262470492369558261266127536146),(1807,7121298999746992775313),(1808,9335137996365947863216),(1809,9335115473968086614172),(1810,20771398479259925572409333558976823340),(1811,8744747577974843482260),(1812,71939646596761015184359593),(1813,65289927286972264288927876),(1814,1067459227310989472),(1815,864795044384989340),(1816,8560329705974398263431),(1817,119687567288493311217205314),(1818,562997787881906229),(1819,170430141284405),(1820,8707908163813707972805),(1821,20771337592410081520240228794185924652),(1822,9076870068535266394151),(1823,1148550411634647206),(1824,9076870068535266394247),(1825,1878056576125411410),(1826,14093884498193834369086),(1827,1878056575655444533),(1828,186930197921877),(1829,23018520584),(1830,2535581007852476998544656895000622),(1831,33249297426088229769560086),(1832,4686036006804967137333),(1833,18777597050402363529304283675741339692),(1835,1148555359906750654),(1836,13691822229),(1837,1062977070778040357),(1838,126045163959114853190877234),(1839,62126769537041),(1841,4686036001307006525505),(1842,12101960390808498249808),(1843,888879336213870784220666568769),(1844,12618969110135272095766),(1845,9187491977934352736390),(1846,10884056418588134064165),(1847,5838979125),(1848,32644834507279763107266628),(1849,170436315299878),(1850,15089914069593136472110),(1851,3457034751262653465548171999537449819902935058),(1852,2292182188181463838263381710028846),(1853,84931097580054907558871062),(1854,35738154827784),(1855,572025878461734977),(1856,37783433323425292444385340),(1857,37783433354955438108090450),(1858,12987985065750416695304),(1859,277318517883936931955645480969),(1860,1720444884026400827),(1861,15089936610131060293671),(1862,14020088513050138288205),(1863,1711436585126060123),(1864,1010265462141191375150966882370),(1865,1711436585125765173),(1866,14093884498193834369118),(1867,11806479219254303899693),(1868,13577312605488242360365),(1869,17614238568165740802326436309092384812),(1870,1585320400853270605),(1871,311994441502547770308997775426),(1872,193528878473313),(1873,1328620168083259436),(1874,105181121531400815439872028),(1875,1477237858758156356),(1876,32040297616812779986280454),(1877,14905541226988472623148),(1878,945894393560867997995703517246),(1879,15385147574503235821645),(1880,139105000063069),(1881,170435509993494),(1882,479138676634410564464328488649847200038956),(1883,13208422760010325221414),(1884,175926222913583),(1885,13208337187768711503919),(1886,111225344837124888237309997),(1887,10773281382950808887300),(1888,8302030241949530955840),(1889,945862663279975253389777682526),(1890,1711436585125814331),(1891,111230030337156604477898832),(1892,1720444884832075841),(1893,51081728042175250964324417),(1894,2150158273491163044394182490865668),(1896,15237560097920201842711),(1897,9335137994716076343465),(1898,227056332455986),(1899,123315119627687931564097602),(1900,7305658333200229924999),(1901,1148550411634647238),(1902,9335079443514820132892),(1903,9334921800490532733085),(1904,1711436585126035507),(1905,140204712976559),(1906,1085497268072390852),(1907,77078356174465469972783266),(1908,59244006547491298290204724),(1909,14905446628856175214636),(1910,2150173131189928839054456693186604),(1911,1135026966690889852),(1912,1085493417432424617),(1913,119860593524904),(1914,17114734767),(1915,1148522920823586978),(1916,14020088505352482988085),(1917,1387176309222187044),(1918,32040297805993102333558828),(1919,1531274456545771597),(1920,14905446628856040955950),(1921,756690507694350397),(1922,9335137996365947764900),(1923,9335137994714465509540),(1924,188022327492615),(1925,13134550211474074664996),(1926,76472823227379098217324640),(1927,123709823778973),(1928,20771337592410081520240230993746051116),(1929,6494042131851214160008),(1930,1085469776657326242),(1931,626464157218677832465591206033),(1932,76472712479359561232523328),(1933,1139540462862180517),(1934,9335178522163913654445),(1935,11363649248705133297709),(1937,2028411816040262799992341643018246),(1938,9371648620262064889941),(1939,111225344837137533896097839),(1940,1324114369768120326),(1941,229254953082962),(1942,32039855016569794759639046),(1943,12101532537847171039300),(1944,14093884496544566591535),(1945,11363685274753373192237),(1946,1085491220020060320),(1947,115464222261428487545389103),(1948,1013415480079679516),(1950,1315106070867517444),(1951,21103644603739338064692769609220243462),(1952,616568497025439369822693802118),(1953,5152341178370962201361576002699430),(1954,13023910283276955811888),(1955,2515281263158786803703399991230492),(1957,9335097462319832473769),(1958,16644177929),(1959,14093884496541143916583),(1960,74357830281905344559308966),(1962,382851052866813960),(1963,1117016417277452433),(1964,5839167556),(1966,68725315903517),(1967,4990069519723467428909853051265186),(1968,8892393607403165581487),(1969,4685909891720541642774),(1970,5132071149981424160061994871103650),(1971,15828837793053568311318),(1972,170979897286678),(1973,9335137994716478775460),(1974,9335119980315284979874),(1975,436895898602283030),(1976,9150287675433826271254),(1977,797233352050655374),(1978,9408961000907847622825),(1979,3023169),(1980,9408979020254293754028),(1981,7748489605220487460358430080843838),(1982,63477898215842393308977721029321072691),(1983,187472571678790),(1984,56631627538517),(1985,844313494356825687612109373505),(1986,563003285440184342),(1987,1914087021606387720),(1988,572010484829167681),(1989,6778708053),(1990,1013431426018943123),(1991,61146779975913701523868611845883478020),(1992,30830043577577798159638532),(1993,68725987008597),(1994,844350370874319839673488752692),(1995,12545047024752906125317),(1996,8597119579990615269518),(1997,1441214007528112175),(1998,9408965512752537256111),(1999,1121531562515169449),(2000,631425893780581545193144729622),(2001,139103322177693),(2002,631424684744653490900058841250),(2003,9335065932723052249140),(2004,463926292795531286),(2007,16643530805),(2008,74959636293042663605313601),(2009,1044962120431878255),(2010,13208440776058035019863),(2011,940872213290266487855325290545),(2012,9408915964910768808070),(2013,631424986976148929154229993622),(2014,1112516666678870180),(2015,15348200031615281922118),(2016,170435509895190),(2017,1950115267862741039),(2019,21103786620225480697436294949256937516),(2020,8892344074404938490016),(2022,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38dc13181db0049 0x3da414f82af03c2 0x3340678a5701a2 0x96133840f0462) (w 0x38643b483991d49 0xb7c3708a6b1eb2 0xa8414b8f691c6e 0x22c40668a570546)) (q (w 0x99c20784c5004a 0x33e15782e8804b 0x2bec54b8e3704c6 0x268c3aa8a17096e) (w 0x8c424180cd084e 0x99c2078ecb1146 0xb7c74d4931804a 0xf0c25882a1052e))) (q (q (w 0x386452b896b14d6 0x22c44e2c0cd0e0a 0x94498891111ae 0x38ca012c267081e) (w 0x186c7a049318da2 0x1a41378024944b 0x1a619f8fb2804b 0x177254bc2090609)) (q (w 0xc9c371472f8e5e 0x10e2593c429084e 0x264c21484270db2 0x1c0c50489c31516) (w 0x8c420782610dfa 0xfd44dc8a968db3 0x924791824a9373 0x127425187c29727)))) (q (q (q (w 0xb6c16f8e0e97ff 0x34a616d8eea999b 0x1b6625d82e10db1 0x34fe2538a811341) (w 0x383e684860b1ed5 0x1bea719c59513d9 0x395615f8a811e2a 0x39546418f150209)) (q (w 0x3e8a082c5530b0e 0x300272ac42f08ae 0x3b4c31c83f907fe 0x30066848e0f0f92) (w 0x243a707c3c31e8d 0x1be44af4e559caa 0x264c5a189729cc3 0x395440f4e9b8462))) (q (q (w 0xa844af4e559d36 0xb6c16f8a090dc2 0x25ac53586af17e6 0x331a752c0dd096a) (w 0x3b2e4878135085e 0x29aa555c2d91555 0x3342078ecb08e6 0x3b3e0dd82b29d97)) (q (w 0x3b2c4574eeb84f2 0x83c06d4f219f62 0xb1c60a83111b82 0x234430f867b025a) (w 0x215c25b894705e6 0x3dbc40f8e1901b7 0x3ec44578f21019a 0x1b6260ac025081e))))) (q (q (q (q (w 0x2a046404f21819a 0xfa43714f239096 0x1c262d187088dc7 0x43228f2104cd) (w 0x3862790ce19004a 0x3c867908f3b896e 0x19723a6c32d0e99 0x6a4292863905a2)) (q (w 0xa3c0fc8055002a 0x2dec2978a2506a6 0x140c2ca8593030a 0x109c19284731a4e) (w 0x186c207842f0852 0x922292c4ed0a9e 0x2c8426849e593ca 0xc947ac4f418bba))) (q (q (w 0x19740a8860b0a06 0x34414a855503c2 0x129c7c58a571242 0x3d1e0668e9b1046) (w 0x3864000840f1d49 0x3d1c4894ea5819a 0x383c6a64f479d4a 0x2a2c21484271a96)) (q (w 0x38dc37e87031386 0x3d1c30c88d105b2 0x470c8e9b1d4a 0x1914133840f1e42) (w 0x3c62012cc15004a 0x3dac4294c158952 0x1be43444e0f8292 0x10dc23987610cba)))) (q (q (q (w 0x25aa78cc40f1346 0x186433c8f2185b2 0x28c27a9c6371e93 0x7844e1860b02a2) (w 0x271c06887590cba 0x3e046cb8473114a 0x295c14a840f19da 0x271e133826f019a)) (q (w 0xb941738e6d02f1 0x1be471b826303c2 0x2e14020875515f6 0x8c420784f1065a) (w 0x2419d4a3194ae 0x36a453d8a251cdb 0x784131815102e6 0x3447b484ed1eb7))) (q (q (w 0x229c2a78a31114a 0x8c4066842f138e 0x36f24e3c26704de 0xb640fc8e370132) (w 0x18dc30c86750cf2 0x20bc4e388b30133 0x271e207826704de 0x48a34fc9e50d3d)) (q (w 0xcfc3d449e585d6 0x28c6297852d02e6 0x27f27b7c3cf09c1 0xbb27d5c29508e6) (w 0x378c65f4d879b0e 0x3eb63db8e169bc7 0x3a8a7d9c26b10c1 0xb94173817902a6)))))) (q (q (q (q (q (w 0x1be471b826303c2 0x10a4020875515f6 0x8c4066840f065a 0x161c72d81e08083) (w 0x10443780d109da 0x3a8e284854b019a 0x3f1619f817316f5 0x2dec29681f519b1)) (q (w 0x10e4239833f09c2 0x1ab44e18963130e 0x198c20780df0d5e 0x6ec09f4fcb89da) (w 0x78403082e505ce 0x3442a38fcb1c6e 0x295c020886f1ed2 0x142443680cd026a))) (q (q (w 0x392c6cb40419d46 0x392e24e8ef2827f 0x104751c56b10e1 0x1064e38f3b1f66) (w 0x3f2e11880d10d3d 0x18144e38871019a 0x271c7d980410c36 0x3d4e0668f528083)) (q (w 0x1044e38fcf90fa 0x3172020c9c71f66 0x2f327d9c87d0c6e 0x234417b8a691c66) (w 0x271c02088629c67 0x271e6a089168083 0x104454826f10e5 0x9bc79d8fce8083)))) (q (q (q (w 0x3506135826f10c2 0x19727e7c53f114d 0x4540884fd18c72 0x3f5658c887e9fa7) (w 0x350479d88b31ea6 0x37c1b18d4c9a83 0x1d543a586b712c6 0x33419684291e77)) (q (w 0x161c1474f53881e 0xc445bd850103de 0xb640b98151026a 0xa5471b826303c2) (w 0x13b47b480d11462 0x21bc11880cd14ae 0x21847a9886d10e2 0x3504137826b081e))) (q (q (w 0x28c633180410a72 0x1d64315850b1b41 0x3446cb869f04c6 0x218411880cd1ed2) (w 0x9bc135840f1462 0x9bc7d94a318082 0x3cec5c24a319462 0x2e1620784f1019a)) (q (w 0x10bc7b480d11eb5 0x3346a0c23109da 0x2294431826d10fe 0x28c40208539170a) (w 0x295c7d58cec9e77 0x218c456826d10fe 0x229479d88a70a7e 0x28c60208a31170a))))) (q (q (q (q (w 0x2e1630d826f10e1 0x14442858da11bb1 0x3da471b82630cce 0x218406682311e32) (w 0x103c135826f10fa 0x1045c286190c0a 0x3f2c43f40419462 0x229c302886304da)) (q (w 0x28c402080cd0c36 0x199e2db85ec8083 0x140a043c087035d 0x24fa0b6c4ff02da) (w 0x14ca518c91d0a82 0x9a443c405380a6 0x37663e58310970b 0x14ba6e7c5c31b9d))) (q (q (w 0x1ddc2644f3b8b86 0x3d0e7a185329ea7 0x3d6e70c84b71d95 0x36e76580db1ee1) (w 0x373a765c0850139 0x373e3e582c505da 0x103c06d80cd1e31 0x3cf44af40db819a)) (q (w 0x3cf63648f1983c2 0x222a7b8cda1111d 0x1047ad4fab94ae 0x320e6418cb09eb7) (w 0x18dc44a80db10f1 0x3d6c0208947170a 0x2e1611585f481b7 0x30c0944f5b87ba)))) (q (q (q (w 0x6bc57f8f3a9f67 0x16342fa4f3b8c3e 0x10406d88ae9f97 0x36e2c781ae8083) (w 0x20625b9c21916e5 0x17b26f4c9071bd2 0x27cc04b45ed8b7e 0x35d40e18500812f)) (q (w 0x1a60b980688387 0x3cfa4f9c2f51ded 0x103c21c84350196 0x199c7d340cb9c3a) (w 0x50a333c65709aa 0x182c27f8501190e 0x321e2a88587174e 0x387602082fb04e1))) (q (q (w 0x3512692c5451a49 0x1cc7654b95972a 0x4ac66c81af0b9a 0x3b2e2d58fc69a8b) (w 0x196277bc63b1ed9 0x34ea79fc5930952 0x246f14f6d85b2 0x3f5e1d487cc9f8f)) (q (w 0x2a0432e8ef70cc1 0x3f6614182d09def 0x196269fcd931a7d 0x18ac1e54d939fae) (w 0x5b619d816c9faf 0x3c6c5104fdb8012 0x8c44c94f1b8b2a 0x3f7e7bb83009fbb))))))) (q (q (q (q (q (q (w 0x394a7f0c2031e01 0x25c55a4e538b4a 0x2d42368420812f 0x11b64ed8248816b) (w 0x37ba4edc23105c2 0x4cc6bc4def8a82 0x383e0a78e0e9fc7 0x399a44ec3191139)) (q (w 0x188c65b4e678a76 0x3ba63228ee8996f 0x225a687c4911a1d 0x1584726470f8e1e) (w 0x39e62b08e789c9b 0x75a729c5631ca5 0xbcc5e441d782ea 0x296629f8a589793))) (q (q (w 0x1c226f9c0031be5 0xb940fb47098a7e 0x2e5629d8b9483ef 0x3c8a49acac11269) (w 0x14f46a74ac18a9a 0x23447718dbc9a9f 0x268442c8e4a9e47 0x17042e1845514d2)) (q (w 0x151c2768d6b19fa 0x21f44138f8b10de 0x2d22725ce1d085e 0x37435688d112ce) (w 0xbd46464b49819a 0x32367258ea285eb 0x2f0c3f485ff15f9 0x349257ec5a3140e)))) (q (q (q (w 0x2f0e2c38c8704a6 0x21ba49ac9350859 0x3aca5e1cf8b1786 0xcfc3568b7b12ce) (w 0x21d4437870512e6 0x21942078f83019a 0x2f0c43b850905c2 0x38746468ea30082)) (q (w 0x8c476a8ea49787 0x24ec7a38898991b 0x32362078c8c9c3b 0x18645a4851104cd) (w 0x323444c888f111a 0x10406e87050d5a 0x210404c4b49819a 0x103c5a488891226))) (q (q (w 0x2d2670e80408133 0x1974330863b01b5 0x141a646ca8101b7 0x159439c4e1d8676) (w 0x38dc36c8afb0ace 0xb8420782311c32 0x1b660668f630002 0x271a725c1631ed5)) (q (w 0x271e01285610aca 0x264751c54f03e1 0x3ace21784c508aa 0x35341b18c4f0049) (w 0x1d2c3a889630f1a 0x103c19688751eaa 0x3b744d04363819a 0x222c7d58e9b052a))))) (q (q (q (q (w 0x26276ec0411242 0x3acc06688891a82 0x1a7c6f440998aaa 0x3a6c6a080d1052a) (w 0x104066823114ae 0x36f469d469f8aaa 0x33f47ba85c11f4e 0x1c3c29f888d09da)) (q (w 0x1914012869f1056 0x2d2431b86190aaa 0xd8c7598edd0132 0x34fc40d469f8082) (w 0x1a7c426888f1d36 0xd8c76e80991692 0x2665e180411d66 0x2e1234fc06301c5))) (q (q (w 0x15544e3470f880a 0x30024e3c40f0a72 0x20ac0f88667171a 0x4fc1b384288ccf) (w 0x321a09fc0cd081e 0x19144cd88930cce 0x174429246679116 0x3e5409f888d0cce)) (q (w 0x223c133888b1112 0x1b641b182e11b1e 0x271c17d840f0c8a 0x2f0c04c86630082) (w 0x21f204ccbc304da 0x3a9472a413f99ae 0x225402080991266 0x182c32f43638132)))) (q (q (q (w 0x199e04c88788a4b 0x251c06682e110cd 0x3d6236cc0990082 0x259c4b18bd30196) (w 0x1b6425d89730d5a 0x10417088d31266 0x1472065c099128e 0xbd46e8451d9926)) (q (w 0x247217ac6371dc6 0x24a4303853d1c96 0x315c31b82f519a6 0x24cc0208fb110ae) (w 0xd8c065893f10f2 0x28d435642f58132 0x3cec15e8cbc8db3 0x58c2768a21006e))) (q (q (w 0x150429f891d1252 0xbd43338fb10a72 0x10404c88571266 0xc0a020c0cb06c6) (w 0x18cc5014097812e 0x34d42ff87a88133 0x275c54b40cb819a 0xbdc7ce42bd87ea)) (q (w 0x151c2e08cfc85eb 0xfec270436389da 0x199e2d589f687eb 0x33ba433cf731509) (w 0xa4617085af0522 0x271e10382030dc1 0x3bca4ebc58d1719 0x69479d4a218b76)))))) (q (q (q (q (q (w 0x2f940d741a59e2a 0x182c32e4a5794d2 0x2e1614b82489693 0x1b7a5e1c0c31b69) (w 0xa5c1508eab0cce 0x93c0aa87c08ccf 0x3f843334317862e 0x1f0675583028ccf)) (q (w 0x13425f2c3fb09b9 0x253406e4c019e8a 0xc0c7f0830498af 0x272669ceab197b) (w 0x27607781191c0e 0x23a208cc085024d 0x6ba69ac49d0946 0x84466741eb83d6))) (q (q (w 0x1aca667ca8100ea 0x18c1f98d3f9f0e 0x81c7554d418d3e 0x374625388109b1f) (w 0x276038812f0139 0x1b7a18bcf01062d 0xc1a6f4c299054e 0x1b7a6c7c3031b1e)) (q (w 0x1cea725c29d055a 0x10dc40284151bde 0x18dc30f8f22900b 0x363c0cb8f009cab) (w 0x804182419799a6 0x259c6da889e8403 0x33402089730d5a 0x23c430d88d099a7)))) (q (q (q (w 0x259c71b82d911da 0x10406680dd0d5a 0x93c0d983069b1f 0x334c6c74e9b8542) (w 0x2bec3f4866e99a7 0x10413788ec9b1f 0x334e020888519a6 0x334e669804110d1)) (q (w 0x3a9606e894d1575 0x3ace150820713b5 0x1814305862b1ef5 0xdcc1948ecc9dbb) (w 0x3ac3a24ecd86ea 0x3b8e086811300e2 0x28b26e1c0cd1b85 0xb846da8d630dfe))) (q (q (w 0x2d3444f4a2d896e 0x3d1635a8d829e47 0x10da7a3ca25104d 0x36027aac4bb082a) (w 0x4ac78b4417882e 0x13445eb8c329b03 0xf6402c4c339c16 0x318202cc3530a6e)) (q (w 0x15c45c143538dc2 0xa8c6e884de8a6f 0x318618d80dc9707 0x3c5e11880cd1419) (w 0x157e16282ed0abd 0x2e9a7b1c5bb1c29 0x34fc0714f6b8c16 0x98c2fe851c9a7f))))) (q (q (q (q (w 0x3f04299451d8f52 0x53c6f388489ee7 0x32c300851c9093 0x1f2c6588f608197) (w 0x1f2c06d451d8572 0x3d861798d7e81b7 0x3d2c78a86fb035d 0x154c2c3860b0c76)) (q (w 0x32e06680ca8df7 0xde21abc3571c6d 0x34244fe85310c16 0xc821bcc5510b0e) (w 0x14fc4384f15871a 0x3f3c4564f7b90ee 0x3e1e3008d969f07 0x134a165c2cb14ad))) (q (q (w 0x35d27cac3e70912 0x27f430582c50582 0x6ba160c5871a12 0x38b42cd42198432) (w 0x29642fc87089c5b 0xc0c1038d288e13 0x383424d4a59860e 0x3e9e15086989f3b)) (q (w 0x78e33581e30b65 0x37a47d5c2df1f35 0xd044024fb194b2 0x1a346778316900b) (w 0x15842b18ec69f83 0x3f3e6f48a589d8f 0x10ce19f84331ee5 0x3dce3838f0114b1)))) (q (q (q (w 0x10c62fe84310a31 0x13fa7f0c08903f9 0x101c7f2c3a9074a 0x18c09987ec9fcf) (w 0xcc603083309fd3 0x1e4c5b6825d0a3d 0x2db4334843a9fd7 0x8cc5c2466992c6)) (q (w 0x1b3c5a78684970b 0x2016402843a8d0b 0x197a7f6cb4f0d19 0x1c244564fef875e) (w 0x1b927f8c4b7114e 0x9827f9c20d0d16 0x10c630084311926 0x3345308d631a19))) (q (q (w 0x3f5c4f74a61896e 0x1dd4390898d0606 0x21f2649c2e10f02 0xcb465c4d0d85c2) (w 0x4e42704cb98a82 0x24bc1f78ec69faf 0x3fd62298cd69d8f 0x10a27fbca111861)) (q (w 0xcb46274ff98826 0x2f162db8bc4989f 0x11427fdc13b09bd 0x294c2134ffd881a) (w 0x1f6c7db866c9fff 0x276c37786f9131a 0x276e31682310492 0x16021d0c3a100d9)))))))) (q (q (q (q (q (q (q (w 0x5d45de439b8736 0x2d4c2964bbd85ce 0x285c7b34b538a5e 0x15c47384f678d6a) (w 0x24a4196853d09d2 0x188c19f891d0cb2 0x102c46484491a12 0x10447f8dbb022a)) (q (w 0x18e41c2838911da 0x137c09984db07ba 0x2e6434f4fb7893a 0x23d4196853d1862) (w 0x17ac58887f711ee 0xe242058a9f1a12 0x127432c8571070a 0x3ddc2f14b998c72))) (q (q (w 0x17ac58888dea003 0xe141c4840b1732 0x17ae31c849d0cb2 0x14f41a280cd1711) (w 0x1fd4031899d11ca 0xe2420585d1153e 0x1041ee8645070a 0x18e47db86590bd6)) (q (w 0x127426f813309b6 0x26ee31089ba8bd7 0xbe25ccc133198d 0x53c30b42f983f2) (w 0xb143304cc7829a 0x10444342c58b1e 0x18c3fa4fb7910a 0x40164ac8c30a007)))) (q (q (q (w 0x30c2803c5930cc1 0xf542f85009865a 0x4036020886aa017 0x198421485710d21) (w 0x21a2348c9c312b2 0x104474500da01a 0x188452f500f98ce 0xf3c00a8358a023)) (q (w 0x40562008ef2a027 0x19c280bc40111d1 0x10b280cc4b90b52 0x1e0435b80e30046) (w 0x3c5a80dc7771386 0xd3c652501d8562 0xd2c065501f8b82 0xa6c701434b82ee))) (q (q (w 0x1ac406e50218552 0x352461386daa047 0x409e22e8b66a04b 0x374071803f1855) (w 0xbc0ca502999f6 0x28a815c1650a06 0x151c296502d827a 0x38fa817c61b09da)) (q (w 0x3d92818cedb00ae 0x11dc1bf4f658a9a 0xfc011889ca067 0x374071842d084e) (w 0x2c7c61388caa06b 0xc8422348cb92da 0x9bc3a04b1f863e 0xb843168568a06f))))) (q (q (q (q (w 0x40e624187448ad3 0x161637087a70b09 0x3ed21f5c3eb14c5 0x31ec38b4a639cce) (w 0x3ed62a3850298f7 0x40ee318862f1c99 0x2db25afc34516bd 0xabc71d4ba39746)) (q (w 0xd5e11883569c77 0x28244b189951b2d 0x40f606e86af0d5a 0x40fe0a5814f0a65) (w 0x13fa820c54f10c1 0x36162a885031b0a 0x1d02821c5031089 0x15543a050458a9e))) (q (q (w 0x41260128740a08f 0x36c2825c5871a49 0x4c6f2504d8802 0x3cba6f2c14f0296) (w 0x26ac25f4f2f8732 0x413e20084dc9357 0x33ce679834306d5 0x1412828c637174d)) (q (w 0x414e0a781490b0e 0x147a82ac3591be1 0x109a82bc1770692 0x1ccc3cd50598826) (w 0x416e1e783588e67 0x1d5e0a781490ead 0x353c42d848716cd 0x117414a87931ef2)))) (q (q (q (w 0x300468b83070f62 0x213441981a11c2e 0x5c3a183ef0ba2 0x30063318013001a) (w 0x3286694873f1941 0x3de442d84871e21 0x11746508303052a 0x27546a78abb09a2)) (q (w 0x6843d887bb0f26 0xfbc2e8884d1066 0x4c00680170e86 0x30e44f64ca18cc6) (w 0x17742b9885b1a76 0x300410382031942 0x5c3c1874307de 0x134261cc013001a))) (q (q (w 0x353c1f58abb204e 0x1c7c3c987b713aa 0xfae61c87170e3a 0xe041dd86630b36) (w 0x1d0c3c185cb0b92 0x5c0d085550a9e 0x20cc0d38013001a 0xfbc41385d1109a)) (q (w 0x215a61cc5a10a72 0xe041dd859b07d6 0x174442688330342 0x1504278866307de) (w 0x385442d43eb8a12 0x81c6504d4f8ae6 0x1c843c98c010b4e 0x353c2ee87bd0f62)))))) (q (q (q (q (q (w 0x13a42a084f107de 0x14242e883eb0b96 0x2cc43a243eb834e 0xd0c68a879b15aa) (w 0x4c006801707d6 0x40621f5c4e907de 0x33c25bccd1516f2 0x314410385fb169e)) (q (w 0x1f941828bd312ea 0x20cc38e87010d66 0x215a600c2e1109a 0x39e442285010aaa) (w 0x53c0a48a0118a2 0x32862b885a31066 0x3dcc6a7c26d1055 0x134442b839f08ba))) (q (q (w 0x1f9c39089d51576 0x1edc2ee8ca10fd2 0xb8442688331802 0x14fc1f785a3104e) (w 0x21365e88e169067 0x12e45bc85f71361 0x168c42682031066 0x20ce29f83ef05c2)) (q (w 0x26c628087570b39 0x4c00b800d11a9 0x22ae45580e296f3 0x14fc7d04bd181ba) (w 0x30e40668de50f06 0x18dc70a8cc7081a 0x10bc25b885f0c32 0x3006009800d002e)))) (q (q (q (w 0x52461c83eb2085 0xe0419d85a1029e 0x174442f8e15159e 0x1e0c42b8c010efe) (w 0x20cc009800d002e 0x4c00b800d0f06 0x5c822852e87d7 0x53c0a58013001a)) (q (w 0x3400b90449067 0x10fc6634c398026 0xa3c650c63719ae 0xfac4198c39207e) (w 0x1744600877f0c3a 0x69c009800d002e 0x328442f43eb90ae 0x30e43388de5207e))) (q (q (w 0x20ce30d88330b42 0x19643a1847315d1 0xe042b8833b0a0a 0x17442d085cb0bba) (w 0x14fc0d3814f0292 0x4c00680170f06 0x331c2068e151072 0x281c42f86190c6e)) (q (w 0x26343db88330f06 0x1ddc3ba877b1386 0x3400b83eb09a2 0xfae42b83ef0026) (w 0x5c419c26d0e81 0x20ac600c013001a 0x215c3c0872115a6 0x2aea569c3eb10b6))))) (q (q (q (q (w 0xfac42d8ad32072 0xfae0098017001a 0x34ec42d856d0e89 0x5c00682e110be) (w 0xfac16c8b790026 0x343a08b791a9e 0x209a1f5c013002e 0xfac4178ad384de)) (q (w 0x6844d843eb90ae 0x3d4a4d8c14f0292 0x82a5bcc4831972 0x26c261cc6990dce) (w 0xfbc5bc49b1a08e 0x32861728c5096f3 0x3932663c7b710b9 0x15e44a94d4f85ce))) (q (q (w 0x34ec42f4f11864e 0x35327a9c2d905c2 0x4d4271469d8d3a 0x14cc66b828e9ef3) (w 0x53c0a585d10a5e 0x2104229861b034e 0xe9c26f41a787d6 0x5c82281a69f43)) (q (w 0x53c7a38013001a 0x177a0a5c0130296 0x14ec2d1862d089e 0x1e2c804414f8ae6) (w 0x1e3480441a78fae 0x1e0c152895f0dea 0x1d14009800d002e 0x52c3c1853b0ae6)))) (q (q (q (w 0x4c0068ad30e8e 0x216c60087ab002e 0x52e009800d002e 0xcec1d883a50149) (w 0x52c4d88844889f 0x4c00680170ba2 0x6c1518ab48297 0x1d1c7a982311f46)) (q (w 0x1043bf845315a6 0x52c1f588411072 0x5c00680130f56 0x4c00680171066) (w 0x52e10189388037 0x2a9a1f5c209060d 0x6c46a48339ede 0x6e00b800d0026))) (q (q (w 0x111a49cca1b09e9 0x23544d8c61d08a6 0x29641548d2895a7 0xc8418f8ad29803) (w 0xa245ed4ad38036 0x1f0c136861703e6 0x188419083230e82 0x6c1c58383070e)) (q (w 0x411c5334f478c6e 0x1ddc65c8c451ea7 0xe1c19187451576 0x40e42e8838b0706) (w 0x386c3b3801b063a 0xe1c3e18f4715a6 0x2b4e00d83830716 0x1eaa7a3c35b09e9))))))) (q (q (q (q (q (q (w 0x1144061896b04da 0x187400d8321063e 0x1d04569877105c2 0x1dc606190228e83) (w 0x3c423a0c74111a9 0x7d42e64ad3891a 0x2fd2788c5330a5a 0x1f0c3a08f6fa06e)) (q (w 0x6c1c1838b070e 0x40de2fc8b60a04f 0x3bea084c0730211 0x3bee5b282af02a6) (w 0xc7419185d11ea5 0xe1c8138c670082 0x3d4e00d838b0706 0x3efe1f78cb91f7d))) (q (q (w 0x409c63387152091 0x6c1c58383070e 0x3d4c3a18f6f0a82 0x6c1c58383070e) (w 0x32927a9c8d50e8a 0x182c31e863f034a 0x6966be85b50a9a 0x2e6a652c5f90871)) (q (w 0x20b25cdc5f90bee 0xeb47f74f6f8c22 0x2e6c3254fef8c16 0xf140218c64a04f) (w 0x11d41f78b31116e 0x264a021c32d0902 0x31964e18a091446 0xdc41ca83491139)))) (q (q (q (w 0x33821cac32d06ea 0x257a670c4e91d76 0x2c4a34ec40f0d3a 0x1a6c12685fb0c02) (w 0x37cc49884168d37 0x25644e08424882f 0x3fb47e749319386 0x121c26949c1818a)) (q (w 0x2f126f9c3e71627 0xf4c04d4bc5869e 0x3f3e09b8ebb814a 0x40e62a8858909fd) (w 0x26b2821c6af01b9 0x3824d6c4b507be 0x1b6602e81770db2 0x21f4822c26f1165))) (q (q (w 0x41260cf85cca08f 0x38282ec3d50891 0x32fa022c05d008a 0xd3c223405380a6) (w 0x27c400505f8c46 0x37866f085f2a0c3 0xb4e08582d30225 0x10a414a85fd1271)) (q (w 0x24e64e18959119a 0x3ed2371c3e10dc5 0x6cc1274fb589da 0xaac6595063836a) (w 0x16242a985f4a0cb 0x41a62aa8860a0cf 0x41ae20083fb19c9 0x22125cdcb9b1d05))))) (q (q (q (q (w 0x16a47e6506d84ce 0x21467338850a0df 0xcec02d80090c85 0x13b419283ad1186) (w 0x21842aa8f4b0a0e 0x3e44428fd9038a 0x225c4f686631332 0x3edc5f488971a76)) (q (w 0x171c70a4643912e 0x3cfc54084a119ca 0x26644f686431012 0x225c31b86631056) (w 0x18644158ee68c87 0x7e40d74999912e 0x72469d8e150506 0x20ac4cc89ed0c86))) (q (q (w 0x155413841c9912e 0x22245ed8ff51b0e 0x225c7db882b0392 0x417408b84e28393) (w 0x155c56783d10c87 0x40447fa82710a9e 0x266644b8fb708a6 0x2a042398ca91579)) (q (w 0x3eda733c6371b7a 0x2caa41fc897107e 0x224c1f785411cce 0x2214543888b1056) (w 0x266444488970392 0x12847b18ce49657 0x14f46e34e678952 0x6c40ab888d09d2)))) (q (q (q (w 0x1a345e686cd09d6 0xfc06280610f1a 0x2b946ac88c30ea2 0x11cc5958e671012) (w 0x2204415883f1b7a 0x2a1c44586370c32 0x222444b81c9110a 0x1e3a0e4cb071332)) (q (w 0x7245ed483f93aa 0x21fa0e4c8971f6e 0x334c446826f14c2 0x72444c889710c2) (w 0x29862ab8b109333 0x724595c2e11131 0x1adc45590229ccf 0x1b7c62887e90fc6))) (q (q (w 0x14fc42682070406 0x18242408c971936 0x223c44083ef0b46 0x22140e488991cce) (w 0x17e477f8a029157 0x270c4c6897518a2 0x81c10187770eea 0x2f3c29f8d1709a6)) (q (w 0xfbc2d186090972 0x223c44088ab1dcf 0x399c44281c91132 0x2cdc1fe8ce49157) (w 0x100c6684b378be6 0x4ac2df8ce500ea 0x173c0428a8499a3 0x8ac0958b3719a2)))))) (q (q (q (q (q (w 0x2a1c29e88c6950b 0x11cc6438eff9116 0x22144158c8d1502 0x41477f4f3f912e) (w 0x20ac23984a919ca 0x15c428787889dff 0x31443748f2d1116 0x2f9c0648c870cc2)) (q (w 0x2f4c0708205052a 0x263425c83050606 0x324c3908afb0d6e 0x134c3c087770eea) (w 0x22644428bcf111e 0xfc403188970392 0x1e2635b869e840b 0xfc403183750e6a))) (q (q (w 0xc947698a869927 0x17d41d28ce49fb3 0x222c4cd81051da6 0x3bfc7ec8c930a7a) (w 0x18c1f88f3f0426 0x20ac53b8a850fde 0x72417d88850a12 0x225c45588930aae)) (q (w 0x1fba542c999110e 0xf741f885f319a2 0x225c4cc888714ee 0x33466688b369e7f) (w 0x14443598a8f06d9 0x18c6498c9901c2 0x84c79f8cd10fde 0x20ac2398c8d1fb2)))) (q (q (q (w 0x2a140618a770aae 0x221444b88ab1126 0xdb67338999110e 0x326477f81750409) (w 0x29dc07c806307e2 0x22ac4498a850186 0x26644438885112e 0x173a102c36d1cce)) (q (w 0x1c459b8cd118b2 0x8143f7822b0256 0x2a1406980d50f56 0x224c2ab850914ee) (w 0x266444388971156 0x14f47fb42058392 0x3f6444585711ac2 0xff425687c90bea))) (q (q (w 0x202444284c50702 0x100c7e5436d8456 0x1f241b68ce48f93 0x3fdc572436d8456) (w 0x161c4cd8a870a7a 0x266e44988970ae2 0x388c2f78e2f0b9d 0x8ac3e4836d0712)) (q (w 0x1a7a1b6c509098a 0x1fbc081c3f10206 0x2024242899b06da 0x22ac4498557040a) (w 0x22140e4889705f6 0x814137887e840b 0x1dd42d08cc2840b 0x182c3158abb105a))))) (q (q (q (q (w 0xdb6330865b08e6 0x275476e8eb109a5 0x2bfc38b871f131a 0xa5416782bf0606) (w 0xdb62a783ef06da 0x34ac0608e651115 0x178a455c88507de 0x22ac2d08c511216)) (q (w 0x1edc4ea9019137e 0x1c7438f898d14b6 0x2bfc0e987170e36 0x73454082bf0606) (w 0x223c440882b052a 0x15c44428bcf07de 0x21fc2a782e106da 0x2264102888d04de))) (q (q (w 0x34e2455c8970392 0x19744458edd0a82 0x171467284a90b26 0x2d22485c5710b42) (w 0x34ac416859b0952 0x2dec1c0859a9337 0x225c485828f0b9a 0x242e44981c91132)) (q (w 0xcec019809f0fdd 0x166c2398da9057a 0x18ec1c083d90cba 0x61457f8f1119b2) (w 0xb40bd8189030e 0x18744cd890b0a4e 0xb841b68a7707de 0x21fc4cc88870a9e)))) (q (q (q (w 0x2264102888d04de 0x224c45588970392 0x351464987ee8a4f 0x166e0d1819f1056) (w 0x13d40618c690f21 0x20b430884e708a2 0x18740b981890b36 0x222c2a08a870ae2)) (q (w 0x1664672834f0b2a 0x29dc449836d0a4e 0x9bc43f82e1110a 0x225c0e488990a9e) (w 0x26644438205111a 0x16c0618c788313 0xd3c0c48195196e 0x222c5438ce50a82))) (q (q (w 0x72c2ca8599038e 0xfbc53b836d0a4e 0x21fc17088851126 0x22342a7889704de) (w 0x22644cc8887040a 0x32479641898392 0x2f4c06e8d612032 0x2bec35b89c3131a)) (q (w 0x2aec3c087770eea 0x2f3c0c48809090a 0x2264447888505c2 0x224c137887f0392) (w 0x72e1b38bfc8313 0x2e0406a80d3163d 0x316c3e48ce486db 0x3f646758ac08a4f))))))))) (q (q (q (q (q (q (q (q (w 0x18c1f884d308e6 0x16663c087351056 0x1662293c22b0a4d 0x29dc29387ef0f12) (w 0x3ba2293c88d112e 0x12146b08ae5064a 0x2fe464b8de88b33 0xc141818f95099a)) (q (w 0x1c8457d898d0eee 0x16643aa874b1386 0xb842938809090a 0x21fc0c485d1110a) (w 0x814446826f0a9e 0x226444b888f1102 0x2664443861d0392 0x2bec3cb8a7c8313))) (q (q (w 0x6260c48860840b 0x149e1fc83ff19c9 0x262c3f7906b015d 0x1d32057c2e10186) (w 0x20dc224840d067e 0x21fc44280af08a6 0x17ac530826f1126 0x624444889708a6)) (q (w 0x3edc43081c91132 0x3edc44b40af912e 0x26c482d84e28393 0x1666229861d020e) (w 0x114c2cdd0690c51 0x2bc44581c90c3a 0x7c2057c1891112 0x334c44384532082)))) (q (q (q (w 0x62444480af111a 0x129467240af912e 0x4e426f849f06fa 0x124457686508313) (w 0x1fbc0c48809106a 0x15cc4428a870f9e 0x166c43f80af1116 0x155c6a841898c3a)) (q (w 0x62444982710393 0x367c68189b08313 0xd241b8459b8c1a 0x114c83688868e9b) (w 0x3d1c4cf4789911e 0x1f443eb87930f16 0x26346b3483789d2 0x2de4264888b0eea))) (q (q (w 0xfbc057862d0906 0x242e25b89a29157 0x15cc4ccc53b1861 0x268e58388949337) (w 0x298630c8bb51059 0x2d8a53ec2b70621 0x32e455e4a85816a 0x1fa410287e2957b)) (q (w 0x12dc5b542058cda 0x22ae45588849583 0x167a0d3c1a7204d 0x167e15b82c30b72) (w 0x4923e3c7c7129d 0x17f463e4aed81de 0x15cc2a08ae916c2 0x119a583c88b150e))))) (q (q (q (q (w 0x15c4194b1f8b42 0x151c276902f0a5e 0x15c56548338c36 0x320a02bc52d0a5e) (w 0x2f1210bc2170f96 0x315c2694b378c46 0x2de66b2835896d7 0x1743434bb59b7e)) (q (w 0x40c45534bc580c2 0x25dc4b04bfd9db6 0x15042b98bb092c3 0x255c4468d6b1116) (w 0x41ac44987ef0412 0x135423983dd0a4e 0x2bc4d1887f0c5a 0x20d45874957912a))) (q (q (w 0x11cc4ab849f110a 0x2bc4d1887f0c5a 0x14e40c44957912a 0x221c30e86290313) (w 0x13544d1889512ae 0x103c7bf842692af 0x15042b98650961f 0x2a7c4458a871126)) (q (w 0x1f6458787d51ad6 0x20d42078427142e 0x2bc239849f110a 0x222426a89a310fe) (w 0x3344c54b0f912a 0x36bc44987ef05b2 0x2c3c672852720d6 0x22644d1887f074e)))) (q (q (q (w 0x2582293c88912ae 0x335a587c3d1079e 0x36fc5d8c6751a06 0x2c3c67284691aca) (w 0x226430c8527110e 0xe9c44484d512ae 0x15446cd4527912a 0x255e30c8d6b0c52)) (q (w 0x1ddc4e189871109 0xcfc55c8df098d3 0x33bc0ea8e109573 0x408c06484c298fb) (w 0x268c43f8bd318fa 0x2344468ab90ba2 0x221c203840909d6 0x19d42d0901b18d2))) (q (q (w 0x2bec1d384c50712 0x1de43ba87930d6e 0x25b46a48c27060a 0x19e416c88850eee) (w 0x1e0439084690c32 0x149c1ee847309a6 0x268c43f8895015e 0x130e2d08ec888d3)) (q (w 0x18b42ab822b0bde 0x15c443080af1132 0x1dd44b6898d0c96 0x134c20384090eee) (w 0x13141d3847307ba 0x11a444c862d0712 0x268c43f8527015e 0x12dc73f4409912a)))))) (q (q (q (q (q (w 0x131420484aa88d3 0x2bc32283a70a4e 0x4ac0924409912a 0x134c3b887788a4f) (w 0x265c3008af68ee3 0x18b41708ec904c2 0x1e4c4c68b969573 0x17e47644af78b46)) (q (w 0x1eae06987aa972f 0x23463108d8711a1 0x31a6268847516cd 0x17f4223833f0a31) (w 0x1e41dc4c7d881a 0xee61168e1e80f3 0x7a2641c5bb2021 0x151459b41e9864e))) (q (q (w 0x78e0f1866e966f 0x132625c83df0991 0x38c2337c06717ed 0x137a5fbc4ed0a92) (w 0x31da649c4e30812 0x157c62a4cb98c42 0x280a2afc6211972 0x40143d94cc39942)) (q (w 0x1eae06a87aa99a3 0x282619cc9b1865 0xadc5804cd980fe 0x366210ac21511b2) (w 0x336c6994b018c7a 0x1e0461884f90662 0x1acc35b8959151e 0x34ce274853d0d5e)))) (q (q (q (w 0x25ee31b897b0cf1 0x3516115812b0cdd 0x2a520c4c1891fe9 0x1e0437c8d6794a6) (w 0x30fa6c3c7771386 0x17326d4c95912da 0x33442ef4e1183f2 0x3012668c5a30a76)) (q (w 0x15247a54e1f8a82 0xec419d4e2f89da 0x15cc6a140338066 0xec64ac89c3065a) (w 0x12f4755839f0e0d 0x119c336864d0c9e 0x1be44c687db1c02 0x7aa6a1c62d0dde))) (q (q (w 0x37a0e2c283038a 0x17f465a41eb9006 0x107e20f86409c03 0x95a12ac255006d) (w 0x7360b38501039a 0x52400d904b10a5 0x1dce7a987728c83 0x2a4a429c01b10a5)) (q (w 0x151c43c4a938836 0x2ec3b94e318a92 0x343c51c4e678172 0x251451c881e9a1f) (w 0x23fa51cc8ed112a 0x902758c8ed0082 0xdf2120c28f0352 0x3224825413d827a))))) (q (q (q (q (w 0x3f5a644c5871dca 0x74c36d4edb880a 0x3ca41314ee591ba 0x104c43a4ee984c2) (w 0x17403086c90d02 0x40941018f269dff 0x17dc08d867e9e4f 0x6e4326411b8c56)) (q (w 0x992794c2a90602 0x2a3620780cd151a 0x214a00dc01b1c1d 0x414c42948499092) (w 0x7060e083a09c1f 0x41208cc1330231 0x6c37d41058036 0xe861fd90168037))) (q (q (w 0x3d922c2c5610b09 0x188c1b646fb8c0a 0x343e1588d0e86db 0x35ca1a9c56306a5) (w 0xd044d64d7390a6 0x24c61968930935b 0x3b8a10ac1370429 0x14f441b4ee38256)) (q (w 0x320681f8c80906f 0x2e4a36cc0c90db1 0x1c4c8124b93862a 0x10f621e88048e27) (w 0x20162b385651ee1 0x389e1db8e2705a5 0x3c3a79fc63d1af9 0xaa467b4f0f893e)))) (q (q (q (w 0x540288a2a99ef 0x3c3b94a2b954e 0x3d2e07780eb1e8f 0x1ebc1bf84bb03c5) (w 0x117432741e39dae 0x10447147af8c5e 0x3ca46234ed791ea 0x1fa439084830c5a)) (q (w 0x38a623c7e112da 0x3a727a9cc9b178a 0x2f4439d4e9d87ce 0x3d96240847517a3) (w 0x18402e8d230d1d 0x6cc27b4f7181c6 0x13de3168b608367 0x9ee13d827904c1))) (q (q (w 0xadc7bfc073021d 0x3b227dbc2ef05d6 0x3542709c2e11c26 0xf0c7764fcb8aa2) (w 0x258c6a68e37086e 0x353221bc0cd12ce 0x1446288850f0ebe 0xe823afcfa109c5)) (q (w 0x4e425384e5173e 0x13962c285dc8743 0x1b6a6a5cd4b1355 0x1044724eed978a) (w 0x114c7d14fa191ee 0x26c27eccfa11faf 0x20c27fbcd9f06b2 0x183430283811b3e))))))) (q (q (q (q (q (q (w 0xcb449c86ae9063 0x3f667ec8928a00b 0x40ac2808dc50a05 0x19ec08b8598a02f) (w 0x26244d881071a06 0x3fd42a784530c32 0x391c06190428b33 0x25dc6cd88ef20ba)) (q (w 0x155448f85990c1a 0x3fd413885570a9e 0x25aa2ccc4530486 0x172c82e90258186) (w 0x7e413885570a9e 0x25dc33c8ff505b2 0x114c30c82430c1a 0xf54790867a8b97))) (q (q (w 0x2e7c2528eee92ef 0x35043ff813909be 0x35ac4a0891f0a82 0x1ee44bb8359153e) (w 0x30c30c81070b32 0x26c419f84531312 0x138a2ccc2fb0b96 0x4ec77785cb961e)) (q (w 0x114c7fd849f094a 0x25de3068ff68f73 0x232420d81151b59 0x136c587861d1dde) (w 0x45c33c4dad88a6 0x187422489b10c1a 0x155c43d49b188a6 0xe047fa85231b36)))) (q (q (q (w 0x148e4d8861d0cea 0x262468181170cf5 0x148c3068d9f1fea 0x2cb2291c4531362) (w 0x1ee42ccc8b10b32 0x187462647b9895e 0x1ee431e85990cc6 0x16646d684de8b33)) (q (w 0x148c3af459988a6 0x1d32291c4530b32 0x33cc39d889d178a 0x2eda2ccc4110826) (w 0x22c23a6c063157e 0xb844b547b984de 0x2afe0a881e09363 0x1adc4d9836701bd))) (q (q (w 0x23bc2078d970ec2 0xb842188e4e989b 0x340e44e88748863 0xdc42ba83e100ba) (w 0x2b5480483311662 0x1e543cd89c312b2 0x118c73c4331933e 0x169c7648a072012)) (q (w 0x1d443c9898d0f1a 0x168c0fb88750e96 0x1fa2231c2e109d2 0x1034764844d0f8a) (w 0x118c17086010bf2 0x19f4198833f0686 0x14fc2d188d7126e 0xcc630e88ef09e2))))) (q (q (q (q (w 0x1bbc3a58b930851 0x1124206833f15ee 0x30c06280c90896 0x8c429f83311362) (w 0xcc644b82e10c3a 0x3bbc02b83b50149 0xd3c26e8ded0b9a 0x112c2248e070c22)) (q (w 0xdb403381331192 0x24ac2a7902510b6 0x18742e888ef0662 0xb84136889708a6) (w 0x9bc45885231292 0x824645433190f6 0x250419887ff00c6 0x148c4a482e10392))) (q (q (w 0xcc643d826f1162 0x24021dac20914f1 0x1c0c35a833112e6 0x240413688971b6e) (w 0x21ec13788b10662 0x1cf41508efc889b 0x2f2c4af82db05be 0x150438186f71c6e)) (q (w 0x103c0128c4d1ece 0x8c413788b1126e 0x2404066826d112e 0x252430c887b0662) (w 0x2522226c8ef089a 0x24ac3818db7034a 0x23bc0128c4d1ece 0x2404066844d1282)))) (q (q (q (w 0x9b445888970662 0x216c49b887b04de 0xcc62e18978804b 0x1136077849f08e1) (w 0x2592231c0251289 0x3c4465f83810012 0x16d4530452389da 0x169e31e86788aeb)) (q (w 0x1404019815f05a5 0x1e6e2768e271a4e 0x3da438284331c31 0x24dc20789c48867) (w 0x1ee4231891111ae 0x2ba231c87b128a 0x251443d846304da 0x30402881fc8f8b))) (q (q (w 0x3cb244bc54502fe 0x10b421384110826 0x1b8e20886e2933f 0x1c844d8c2db0605) (w 0x21fc14d8c270fb6 0x287458949c59346 0x3a4425a84b106fe 0x2c4e701846694c3)) (q (w 0x3b22626c4831109 0x22646d6c5a10c5a 0x10e419f8beb0182 0x21fc05787590fc2) (w 0x2e2c4424beb9346 0x3340b98beb1386 0xa6c11b8cba9717 0x3341018b2e97d7)))))) (q (q (q (q (q (w 0x2ca60668b289bdb 0x3a5c3708c5714c1 0x21fc6f680cd17d6 0x223c44080af1346) (w 0x11c5ab4a619652 0x259c4b1826504c2 0x2ca606689730d5a 0x5e43eac5090fa9)) (q (w 0x80c21c86db0da2 0x98474b83050c02 0x259c4b1871f04ca 0x2fac44786ad0d6a) (w 0x2d5e05789a310fe 0x37b64b389631cd1 0x3345948b5701b9 0x21fc66b8b2a9653))) (q (q (w 0x2d5e2aa8b2b9346 0x2e82703c53f0f11 0x41b26aecd5d0fb6 0x381c5ab888b0a76) (w 0x2d5e447888d1652 0x2d5c2a78b2b1651 0x33940af89d09657 0x3dd41b18bcd0b4e)) (q (w 0x222c17084ed1132 0x153c59587890a82 0x21fc4158b570c36 0x218459482d91346) (w 0x14343f48ec88f13 0x14441328a8d15f6 0x144617080cd081e 0x9940b98b7b1715)))) (q (q (q (w 0x224c2ab833f1ed2 0x223417080cd081e 0x99c057862d0a22 0x2ca64d1887f111e) (w 0x78c76482371d15 0x3abc3f38f2904c2 0x2a2c38b87d115f6 0x37b454687610eb2)) (q (w 0x12f42888b290872 0x22043168e7f05c2 0x99c20780af0f12 0x268c43f888f110a) (w 0x20ac0d241e3819a 0x78c44c87891126 0x1b6c7cb86868a23 0x8e411b82591e52))) (q (q (w 0x5dc0ba850b0e6e 0x148211cc96d1386 0x98c16c85ff1ba6 0x2f2c11c450b84ca) (w 0x1e64288888d0a16 0x1d743908afb0d6e 0x22046a687610eb2 0x2214133840f015e)) (q (w 0x3344d1887f111e 0x8e60f188990c32 0x20ac3ea81a51119 0x226411c87891126) (w 0x89410c41e383c6 0x78e0f188608433 0x78c44381c910c1 0x222c0a788988473))))) (q (q (q (q (w 0x153c2aa8189111a 0x20d43f782090c52 0x2bc649812f0266 0x114c30e89a310fe) (w 0x8e444981e3110e 0x2b9c27b414f90c2 0x626445862d160e 0x2ae20f1c3a90a0d)) (q (w 0x1ddc3ba8afb131a 0xd646df42398f02 0x1fba133c389153e 0x1dc41ee83f11a8a) (w 0x120c2258aaf1012 0x226431682e1110a 0x1874057800904ce 0x22244d1887f0836))) (q (q (w 0x1eac4644267829e 0x2212133c2670c3a 0xcfc4ab888b1f7e 0x22240578dbf0c7a) (w 0x2232285c389029e 0x120c0c48ee71ad6 0x142c44c82e1110a 0x220444782671126)) (q (w 0x22244d1887f015e 0x3e7c0c44267829e 0x53c44480af0906 0x1fbc3be871e8313) (w 0x22240ff822b060a 0x142e4d1887f029e 0xa42258fd305a5 0x405c0ca86110056)))) (q (q (q (w 0x3b94132402982ca 0x1f6c0b9818315f6 0x15c42c5864b0052 0xa600e80090c8a) (w 0x44c08881150895 0x14040198e590c22 0x223c25580290a0e 0x59413386451102)) (q (w 0xa544e28aaf1012 0x142c3168a510552 0x18740c488930aae 0x222405788850906) (w 0x268c43f82e1029e 0x162419b85068053 0x224c2ab81650052 0xa630e88850312))) (q (q (w 0xaa450189971779 0x2a0c52889c50972 0x18b4440888f179e 0x120c4d1887f05c2) (w 0x22140a78889015e 0x21544e6402b8a7a 0xa4445802b07ce 0x2bc4428483111a)) (q (w 0x2b02014c14f1112 0x22241a785b71ede 0x3dc208ac61d029e 0x2ba43aa82d38d6e) (w 0x2bc2418881081a 0x355a255c14f1112 0x2a1c255844b0186 0x2bc241861d1116)))))))) (q (q (q (q (q (q (q (w 0x223c1bf814f1112 0xcdc69344ab9102 0x3c1c784ab0b12 0x2f3c54184b9022a) (w 0x624449855704ce 0xb8444284830c3a 0x53c44480af0c5a 0xa601489a310fe)) (q (w 0x2624224860d1761 0x335a08ac0090c3a 0x3a9444981898aae 0x53c44481150186) (w 0x2ba014c0291132 0x4560a78889189a 0x14fc79340298052 0x30c46e8b81111a))) (q (q (w 0x1c844b687b71d4a 0x1e043bb877b2036 0x223c41583ef1576 0x222401481151102) (w 0x22144d1887f029e 0x317c58a44ab815e 0xd4400a838f0056 0x12e4446840d0642)) (q (w 0x112c68984490552 0x2d6c5418bcf1702 0x226431682e10f56 0x221425588930312) (w 0x2bc440888f1056 0x99c01481150c3a 0x268c43f814f1112 0x265c2088cc08053)))) (q (q (q (w 0x29b46d5829b0552 0x33cc1ca402b8c5a 0xa601488608313 0x1c1a133c0cd2045) (w 0x1de46008abb090e 0x26b45d782670e36 0x22044478a61019a 0x22244d1887f015e)) (q (w 0x224c0148887029e 0x335c234889884cf 0x22244d1887f015e 0x155c0148887029e) (w 0x2ff2014c86104ce 0x2cc30b426786c6 0x2c7c41640b5816a 0x224c3ba854b131a))) (q (q (w 0x53c44488ab1956 0x3a721a8c0af110a 0x21545e843958eee 0x3b243f487e10d6e) (w 0x268c43f8881111e 0x11a62d080af0c5a 0x2af4449854b105a 0x12cc25c80af110a)) (q (w 0x53c444811506a2 0x25b46ff8eaa8957 0x1e9431687e1188e 0x2f4c74e8f528a23) (w 0x1f9c57d86b713aa 0x223c1708ec90fd2 0x18b44d1887f1102 0x185e0a78889015e))))) (q (q (q (q (w 0x12ac4458d2b0b42 0x53c444889906a2 0x3eac36d4351910a 0x293c80d8ea511ba) (w 0x25b461387810e42 0x224c255cabb0eee 0x45444283511bce 0x22240578881111e)) (q (w 0xd464d1887f029e 0x2bc08a8abd1109 0x222c3b8c14f1112 0x22223bec35109da) (w 0x18b408a814f1506 0x30441824789815e 0x1c8442a88cb131a 0x223c3c087770eea))) (q (q (w 0x4544d1887f1102 0x1eae057862d110a 0x268c2f9850b04e1 0xf7423482d9022a) (w 0x12e425987ab180e 0x53c44482d90f12 0x35f444c88850a96 0x182c05784ed1116)) (q (w 0x86423485f28a17 0x301c1ee83f10fde 0x12e425987ab0526 0x29443c48295106a) (w 0x21fc0a788891056 0x4542a586131346 0x222c6be8899110a 0xb8430580af09da)))) (q (q (q (w 0x22644d1887f0a16 0x2214543860b1afa 0xd44276877d1126 0xd4642a83948433) (w 0x310c6038f5b0fdd 0x3a0c54787770ae2 0x31b420887511386 0x2bc0a788890c5e)) (q (w 0x2c921cac0290c4e 0x2182234c3df0686 0x28521cac53d072a 0x3dc2285c8bf06c2) (w 0xe541bf850b1a66 0x224c543835108d2 0x223c08a8771110a 0x2bc0a788891102))) (q (q (w 0x864446888b0a7a 0x301c2228776872b 0x1dc62178454888b 0x265a014c14f0052) (w 0x2f3c5f582391d3a 0xc9c57a423985c2 0x265c36d8bc507ce 0x16bc11c80c50536)) (q (w 0x2f3c54182a90c2e 0x226431682e116b6 0x53c4448881111e 0x86444689a310fe) (w 0x8e60578885022a 0xe948098b3505a9 0x17d422881d10812 0x3bc410f86110066)))))) (q (q (q (q (q (w 0x2f342c58deb02be 0x191441580c31dea 0x224c1ca85550432 0x221c08a88850956) (w 0x21fc0a788890052 0x223c44080af1346 0x3bc41928d568053 0xa44158ef5179a)) (q (w 0x220444784ab1126 0x268c43f814f1112 0xe540578885022a 0x142a014c8610472) (w 0x1604492423986b6 0x267a16ac7a706fe 0x301c3bb83959386 0x22141a183490472))) (q (q (w 0x2bc0a78889022a 0x8644468029111e 0x223473188868053 0x186430d861d1132) (w 0x268c43f80af0052 0x13ea014c14f1112 0x15dc18385e70376 0x17f467c40af840e)) (q (w 0x38c43a80611dfe 0x53e24584d2822b 0x147a10cc03303a1 0x157211cc1d503b2) (w 0x102627f850502ca 0x3d9227dc2df0d15 0xcfc7fe450599b6 0x1ee0e7807a8a17)))) (q (q (q (w 0x33720e7c06106e9 0x3bfc0ab451f8192 0x15761c48b0082af 0x17742f281b91871) (w 0xa601488948c2f 0x196a3bec3d71121 0x9a4014451d8a3a 0x8c4151846c84d3)) (q (w 0x12742518c6688db 0x13b42a28d208f13 0x1eae30f85a68a8b 0x18d411b82e50dad) (w 0xadc10a8f128daf 0x12dc4c08cba842b 0x5440e847d59ac6 0xf242e98c5e8fdf))) (q (q (w 0x253c336830119fe 0x1be44c687190fb6 0x267a2e9c6ef1412 0x2a8455d48098992) (w 0x20d617782b69057 0xbc61788d2d1ad1 0x21ec1f785730bc1 0x23ba2f0c87710de)) (q (w 0x30aa42ac9010f8a 0x120c213486199f6 0x98c76a82e890ff 0x33471b82af1216) (w 0x103c241823112be 0x1d2c3aa86f915f6 0x162c0a042e99bb6 0x50618582eb05de))))) (q (q (q (q (w 0x70a2cfc30d0b3d 0x2d0c07148818bd2 0x237464d48859abe 0x22264a68c06910f) (w 0x3e1435786011395 0x265c1a9488b81ba 0x5d40eb81e6911b 0x223e17381dd0b5e)) (q (w 0x16bc0ba8bf903cd 0x2f8a0eec2e703ba 0x321481441e795f6 0x224e7498a029123) (w 0x342244ac1f31525 0x226671786fb1912 0x17ca455cc8906f1 0x136626c805780ae))) (q (q (w 0xcec280816b1ae9 0x2a9c1c08a670b3a 0x14bc296819f02fe 0x49a0bfc4ed16a6) (w 0x400418348cb80aa 0x253653a842c9217 0xe041d285f50b99 0x35d401c819f0676)) (q (w 0x6201cc4ff0386 0x15b4475441f883e 0x270c0b749579282 0x26063de87b30df2) (w 0x17aa4d1c45310d9 0xcdc00749c588a6 0x272e0128910866f 0x409a527ca3719fd)))) (q (q (q (w 0x15045cd4a6195ce 0x120c2078a678ae6 0x2a1e64b819694eb 0x299c19f840d088d) (w 0x2b22553c4831f7e 0xd3c4b04aaf8c5a 0x129c33049618b82 0x1abc23986909573)) (q (w 0x299a348c0e3117e 0x34e46e44ac18906 0x1e343ec8c3e9593 0x1b82573c751142e) (w 0x293c1244ae98552 0x293e15286010bf2 0x15041968ae710e9 0x15cc1528a4f0ae6))) (q (q (w 0x12445308ae4949f 0x1044094a618ae6 0x124445f4ae79022 0x2af62418abc95eb) (w 0x379c2da860b1cad 0x2c1e0318c6a9603 0x2c7e25084a911d1 0x2c962db834f0181)) (q (w 0x4112174c56d05d1 0x3d9c37b895f054a 0xa402087c5019a 0x1f12594c90304da) (w 0x21f2595c0411bb6 0x2c44a4b299652 0x32fc1c08fda912b 0x2cd6276828f0b9a))))))) (q (q (q (w 0x2ca45abc45303e1 0x41125c5c87d0a9e 0x2e6e43e89490ada 0x14125d8cb8b1226) (w 0x1eec35b8a5b13aa 0x141600087bd0f6a 0x38c16f80c51dd9 0x1c8435b830501ba)) (q (w 0x242c3de82970542 0x178e1f780010bc6 0x1ad40fd869f20c1 0x2dec37b83a5051e) (w 0x6140c681e10676 0xcc0a881650316 0x153c2768d270a02 0x14142f2428f90fa))) (q (q (w 0x24844078541142a 0xfbc49d85a1051e 0xa3e5c589130ba2 0x197c14a8e4713d5) (w 0x203c3058a1508e6 0xa3c695882d1242 0x2e2c48983ef0a9e 0x21f45d8826f1166)) (q (w 0x285428285e6851f 0x34ac490880f0a82 0xa3c2b885e30b42 0x244c1f7826f1166) (w 0xa3e43e893b1716 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(2,279807698323500494243930701892),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,9335183037310023884969),(18,138555177050236),(19,15827612679809471152133),(20,1474612),(21,21104029989330963953467185632526221377),(22,1121523314164293729),(24,8117414157133615939717),(25,1613965),(27,1044961022799282325),(28,5152323846001486377415897710395557),(32,16979255381),(33,33618195134648902717280185206584251149664301785154),(34,18790801415),(36,9076843046387410083975),(39,113260906021007),(41,74357498236005667501834391),(43,74357830308927492415307984),(44,609136323133350497794323972231),(52,1044962114592628775),(53,35738289143816),(60,71334740861516989099909253),(61,130302598029444),(67,837764099563708551),(69,7600779218981177393286),(75,4685896368825488080949),(76,2576170584952838601561957374214188),(78,68007870329103000978653317),(84,15975249690491451785235),(86,87970930647182),(87,7464808244170020908529199931039753),(89,12081062043),(90,9224480046622285660315),(91,63475284052849770200481939),(94,12080873621),(96,1071984270166769830),(99,9408956502255955804353),(101,468430991934406694),(103,311998672742776795077575876647),(104,169880385658902),(109,9335137989766461898914),(115,1270064574820999191),(120,1126020867819806867),(121,138555176788092),(125,5760867886269935744369493029289988),(129,6510313489),(130,9335137994715203707037),(131,1108004270019068039),(132,56825896815999337094086801),(138,7221379702755353480213822851006516),(140,1013423728363749521),(141,886442146225986545258905526342),(158,1013428677307277457),(159,1121523865060966526),(160,628946386297930165079093272738),(161,13691822245),(162,131957302001805),(163,9335137996365679403184),(165,2292174748450641620131001009364996),(167,1585335794821365789),(171,6896269354821612462197567045836804),(172,1315106070263595045),(173,1315106069726666756),(180,1148557009375387823),(182,626467786025566779028117192836),(183,12545173125541533229092),(184,7674638254518985392264),(188,1324114368627269638),(191,5111776359163880225948916434780328),(192,1121523314164293758),(193,126455515504774),(196,38094378702795274068066930002361793037100629688324),(203,122113314269304002955452469),(206,1580821747216007212),(210,1148550411634155682),(211,37782916828108075846828117),(213,2793559),(215,102266259734690),(217,107598382910851810972803117),(224,1207024624592855044),(225,71335183677961894102442152),(226,105016045478050),(228,1121528813467656361),(229,61149538698094955804161949145833709577),(230,70126147164347284642439316),(231,1477237857751433221),(235,13209264929842041069615),(238,128462463042712374295805999),(240,20669964324),(241,8560320689428623818916),(243,238049837957142),(244,1531277205324841037),(245,153942903357462),(246,7674777877104563585159),(248,136904768807128),(249,102266662445202),(251,572017632392921147),(256,1441187619047596049),(258,38387896273771601955635238),(266,4462608014786254092587878518456456),(267,9335137994714264248482),(268,8707750515283405938852),(269,869296994543542434),(284,13208337187766832341039),(286,118209647976595),(288,76776087835077566113988807),(290,27807507699143586621923340),(298,1044961022799421589),(307,9408961006405741748438),(308,12953395252),(313,16644571189),(317,170428396429334),(319,155039394127890),(320,126941712344346214680379418),(322,169333179818037),(327,628948804112207468049853751344),(328,4685936917165254262831),(329,9224227824150620029085),(345,307041168638452088749129302044),(347,869298643609600157),(350,4169401060404111065105),(352,76473450466229845700911272),(354,1139543211641413805),(357,9335137989765656592546),(361,29061488706),(362,555403963680349886941672969790262272868396),(363,314474553079800153585719427120),(372,563003285574426677),(373,106115691282594),(374,1148524020670759074),(376,63473212944555885574409613688323981356),(378,1148555360443424943),(380,1144045709878091962),(393,80273342496835),(395,8194856082979735404887902930714630),(397,18858082357),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(408,9408970012505484394658),(411,1031444175261311109),(412,15302492357),(413,13691822212),(414,15302434948),(421,57181517570055),(422,12027736550504854511622),(424,563005485268770893),(425,33854018585804027250196524),(427,47832917049397),(428,126457663250566),(431,103375702624076647056949270),(433,1148554809681158351),(438,1040450275608117380),(439,12138453053641413378118),(444,9335174030110769250472),(446,1013428677307007121),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,986377388634980484),(454,119860593524899),(458,15385061989617507090438),(461,13429734148748914237484),(464,9335065929970984558676),(465,126034501605920164077404172),(469,594278926303732231058777817224),(472,15385147569556574478421),(473,38386973823958132034338845),(474,1441221707330756625),(475,138554573168781),(476,8892199942722308776081),(482,13577312604388730724423),(483,1860056472676393039),(485,139104999931965),(486,128452427041132916653998094),(501,1441214007528095761),(506,1013430876330262673),(516,614090803742624650714901151877),(523,6937351639313526013236104986640403),(527,74357276762474696936931475),(528,119861130453138),(533,2924853),(536,314470019275912682452529192982),(537,609136625549358367146561126422),(539,68623545455525960599561125613449682988),(542,7221384604042931439805398318759940),(546,4612122918174482628676),(548,118761685827734),(550,1126023616599310493),(551,7268809886546642665604),(559,1585320401255923739),(561,1134975281657454645),(563,1720444885033402462),(564,3837386691425694507076),(566,292768064196706333),(567,1013430876397641885),(587,2150173130585465956269840052797468),(597,309519165886895825372486058049),(609,1720506457818873921),(612,1585336894333091919),(615,292768063861080086),(620,4990069521536893074359936158998689),(626,500916249433740747871159991840370332123180),(629,1148554810352263265),(631,15436906723),(633,62870636653085369849487502),(635,14020097521898996146268),(637,14352044306644888666156),(642,111527318037620861593886788),(645,1108003715900137543),(648,4505271863793338763932845946055168721007771713),(654,626473226634521940825541714082),(655,2293767),(657,5152356035465117507758348326977704),(658,1139540463332327612),(659,855770251199127694),(660,8560320698774472663204),(664,76473745654667421699965096),(666,9408979020803177095330),(667,1031448570488528965),(674,1085494519158710445),(686,1148553161017704667),(687,9408979020803177193634),(692,38388006967745191277461552),(693,6912925781),(694,563003285440045109),(695,572019281996030039),(698,77078208564476386293039201),(703,14020088513049668362285),(704,13429734148748914294828),(705,13429788193594314162220),(706,37480722248663321169739820),(716,3992279858616762383393142519677769382013452292),(717,75869282735855107216965847),(718,1135039063399170220),(719,5111763977345377460464585245212829),(723,140204243116222),(729,13503521126143398363182),(740,1144046262788341934),(741,9408852906269715587232),(742,1144046262788145326),(743,1144045712428351662),(745,231232853102056453242602584041569488541095096066940972),(749,484582695638971730457588180224453869322289),(752,7464550728467576196511717187657776),(753,279807698323509499241947373616),(757,139103322202328),(758,8892393620597372477615),(769,1909593318791725106),(772,4685968444013859700798),(775,9335043396581295685780),(779,61146779990770191806619569453269368848),(786,35738289143861),(800,139103724937379),(801,72241619729702993459273919),(808,7707625167042290613445145177653308),(818,1148557009711145135),(819,1000293939306801620495058313269),(820,1022576859681883557469633372182),(823,62870636635070971340005509),(829,17114710206),(830,1135032458745126981),(832,1751936540138848260),(833,138555176222784),(834,1328715826131517446),(835,1787965337157812228),(836,20671078453),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,76471494534826902380118024),(841,1878069770264739893),(842,53332488617992),(843,71333560125763489279221905),(844,1769972931565568044),(845,4612100396326377136164),(846,391859901523525685),(847,2293777),(850,3318029),(852,3481873),(853,124826092160020613624643610),(856,3449113),(858,3514649),(859,3547417),(860,3186971),(863,3350811),(866,3514653),(867,3547421),(869,3252517),(872,3252519),(874,3350823),(875,1878070867628875802),(876,6912622599),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(881,20605326109423714648415534166019948572),(884,170428396429350),(886,11252991316006586122306),(888,4612194978517769166877),(889,563000536660934709),(892,3547445),(893,76473819441644812828483746),(895,3137847),(898,5839167558),(899,14942340130748496445506),(900,572019281996005463),(901,218259904036963),(903,8892393620598513016977),(905,119697677108564913964982318),(906,80273342496875),(912,3547457),(913,3252551),(915,3318109),(917,572019281995890755),(919,12138466567739165966416),(920,2695176),(921,1616849446199934984),(923,1878068121400131634),(924,1945622115810689074),(925,14610298737421724516418),(926,1927607717301207090),(927,3318111),(928,7932757550916841644097),(929,1026900988382969956),(930,80273342496852),(931,864771401797632064),(934,508963937061093393),(935,114860497536637747409420373),(937,563000536660975669),(939,127558718431395),(941,3449175),(943,123709555318944),(945,119688268305299409180672066),(946,186923755429973),(947,1134987379439861884),(951,1035947774888738918),(952,15034163287),(953,131951194325124),(958,15436669071),(959,963850593599782998),(961,1035908187637710950),(962,1008886589873487968),(964,9335065932723589333078),(965,3449189),(966,3481957),(969,3383655),(971,3449191),(972,3481959),(973,23021427557448562566071506276893247187314365669524),(980,3210102802481169088534),(981,140203236483262),(983,1711436584253612092),(987,3481969),(988,1135044006637436992),(991,1860053722890649650),(992,122113314269300151913250860),(993,136354073264332),(994,138546787311701),(995,4686035996358532907030),(996,9335137996364336988305),(997,1139516821281816738),(998,9335178533160573698252),(999,4612194980716322758673),(1001,14056927951404959334448),(1002,38386973832963681820311574),(1006,3137893),(1007,9408924974859943280809),(1013,88514981232656),(1015,8707709976289488240677),(1017,9408924972659376775344),(1025,11275468809),(1026,229260254863442),(1028,871612551037525386624049520646),(1031,1144039658134085701),(1042,1139543210634780829),(1044,628949711360424914528448520347),(1045,4169401060404111065148),(1046,9187550532977523703905),(1048,1130529964804464845),(1049,616566079173813657413963399328),(1050,869299744127860893),(1051,14056914439506230026321),(1053,9224493560170953719986),(1055,2924897),(1057,15053034108739421585474),(1059,563003285440004149),(1060,140204443983974),(1061,9076883578782177681577),(1062,34156213156237182209867824),(1063,1085491220020134095),(1064,38388006967746293205090369),(1065,1966243),(1066,16913186940),(1068,140204712763580),(1070,500916249433740747871160036878566971506754),(1072,102762605831901251879157766),(1075,9371810777890425061518),(1082,186923755413586),(1087,1531292599292960850),(1088,596759340813595965367361347752),(1089,7047444454062500708488),(1090,562979093835128840),(1091,314468810091802611547631706116),(1092,1265580221278101584),(1093,4612122914324044087318),(1094,21103766337811040899765554716277588012),(1095,1052357243690982083009507115055),(1096,871612556682229075378531172437),(1097,517249969098023311461261407400700556984364),(1098,626472017155223446638296465541),(1099,596759038545247553771170816135),(1100,9335137995816191729826),(1102,32039670540121858879045636),(1109,9335174030110903541928),(1115,12101573076292473487368),(1117,154487558414404),(1119,50583239688200),(1120,62871706577752443885592712),(1121,436895897662758920),(1123,3837359667078345818120),(1124,1108005919353659542),(1125,896320790189949063),(1126,1878047778421571637),(1128,9408979014206107426978),(1130,136349240836228),(1132,869296994543485073),(1133,1148557009375502556),(1134,218257487486980),(1140,119860593524820),(1149,572017632325853249),(1157,34156213174242234870497328),(1164,1319612968828518444),(1170,1711436585126027349),(1176,15385052987366524493860),(1178,4103799921153973238824836916694386835785646108),(1180,1032518465439133596885661024309),(1182,238052656554037),(1189,1540287703718486098),(1190,180875837481028),(1191,1720444885033271358),(1192,1540282755446382614),(1193,114860497212369227316109380),(1194,1715922041267961924),(1195,9298239938639344181301),(1196,3416421),(1197,3023205),(1198,1441220604597764125),(1199,20670021685),(1200,1148544913069760719),(1201,3383639),(1202,76171182117838041390874756),(1203,3383607),(1204,2547993),(1205,4161183766),(1206,3416445),(1207,3121505),(1208,30225580658762184805892100),(1209,2293847),(1210,14093884496544566927422),(1211,75869282695318311920132302),(1212,1148555905367113890),(1213,1148557009710973090),(1214,1589840493758890006),(1215,1544804497485185046),(1216,1661874996307730468),(1217,170428463489046),(1218,140204713017564),(1219,186923151450197),(1220,1148536666665402518),(1221,508942496181698577),(1222,3383679),(1223,3137917),(1224,314474553079800153585719410768),(1225,1387144422915194909),(1226,1387154319325175837),(1227,314470321470415540720478142508),(1228,13134590746619634556996),(1229,13134644792563942072388),(1230,1067421288924741716),(1231,12544263402266236141574),(1232,140204712886460),(1233,1121515618656649312),(1234,136350247157824),(1235,2531613),(1236,1914087020935282696),(1237,262472306053458114634320543810),(1238,53332153065494),(1239,3137889),(1240,175926223011899),(1241,463918596079779862),(1242,72845344589573134576918664),(1243,3449141),(1244,4169401061503622692881),(1245,140204511518913),(1246,1148553161084338338),(1247,1585329197751640141),(1248,53174799185892145231849694438059335686),(1249,3416405),(1250,1139547610023682263),(1251,15089945617330784911409),(1252,9335137996365948010692),(1253,138555176222816),(1254,228704928890960),(1255,187473242849360),(1256,8560320698774472466596),(1257,1589840494832894014),(1258,3514721),(1259,626470506182420867189851832477),(1260,2629941),(1261,38388006967725399866834997),(1262,3449173),(1263,27808430166961558508511244),(1264,3136315825087020679204),(1265,115465033918161135642271766),(1266,7121217920658975178902),(1267,169881056804944),(1268,1720444885033402430),(1270,140204713017532),(1271,1720444884831944769),(1272,1720444885033271361),(1273,140200551743650),(1274,572010484829003824),(1275,4685968442362645954608),(1276,136905774579798),(1277,3137905),(1278,1139543212245614780),(1279,571992890159792166),(1280,1720444883154198590),(1281,262470492037476332793191841836),(1282,1139548159443640477),(1283,14093884491596093440062),(1284,3416373),(1285,1139543210634739869),(1286,32988906012694),(1287,2793781),(1288,2924885),(1289,31435797993682746101760036),(1290,436899747094724676),(1291,3514709),(1292,170979763044420),(1293,139102986403949),(1294,123314603042287727034376258),(1295,1139531666702352538),(1296,9408924976508338536616),(1297,186922681532467),(1298,75264155684703894810968198),(1299,314474553079809160784839688240),(1300,1139548159779184797),(1301,64685132326784765311295638),(1302,4685909891719199367190),(1303,10478313637150787346444),(1304,136355549839465),(1305,571992890830897190),(1306,227052506890262),(1307,3121461),(1308,1135043457620082738),(1309,4612235510911798231069),(1310,3121509),(1311,1391681012522254396),(1312,14020097521897922011165),(1313,176475643224114),(1314,53198639728292136364343429),(1315,1148520720055378070),(1316,3121463),(1317,38388006873149807557754918),(1318,1396185707835703334),(1319,4612194980716322758709),(1320,4686035995257544884284),(1321,169330361204789),(1322,2271904730338006202848682145497134),(1323,9335043392732535292066),(1324,14906410425567597305916),(1325,3449161),(1326,3837359668177857445896),(1327,140204713099502),(1328,4612194982366664106013),(1329,38388006967746293205229633),(1330,9408654724793481052317),(1331,4612194980716792684626),(1332,1139514621721690274),(1333,50583239802902),(1334,4612235510914550038588),(1335,4612235510914415722556),(1336,13134635782615975370788),(1337,9076816018191838306482),(1338,4612194980717128245333),(1339,139102919516317),(1340,175930383802416),(1341,9335097462319832735908),(1342,58337681351883070110957725),(1343,170428463489062),(1344,1139514621251829917),(1345,4686022487209388245054),(1346,1108009767509909659),(1347,53171695977222787670108087562583679029),(1348,1724931989905834064),(1349,3514711),(1350,391859901523542054),(1351,3481929),(1352,1396185707835727910),(1353,9335160511064878801074),(1354,1531277205324840989),(1355,1441214007528112145),(1356,1121531562716561622),(1357,1711437685778513980),(1358,4612172460519632535612),(1359,136905372786904),(1360,194068164886588),(1361,3579091739246523301948),(1362,1026926273861558336),(1363,609131789255329249003517517909),(1364,136903560536150),(1365,869291495843684413),(1366,277331515939669825596911108140),(1367,4686036004053637906492),(1368,154487558414418),(1369,2398355985748044693540),(1370,292768064666509362),(1371,68723839320117),(1372,1139540463197847709),(1373,193521630584924),(1374,563012082607071317),(1375,20670881845),(1376,4612194980717128228946),(1377,136904231526496),(1378,314474553079809160784370073648),(1379,16711589972),(1380,2576175538829796663165456852115536),(1381,11879637126),(1382,1121521662883037248),(1383,9408979020254428192974),(1384,14020088513050473668653),(1385,14021056788619625930829),(1386,3514697),(1387,9408979020804116619421),(1388,3375126),(1389,2547734),(1390,3355754518),(1391,136903559659584),(1392,3547144),(1393,1585329197751713809),(1394,186923755470933),(1395,139102583488540),(1396,123617277219031559224901678),(1397,574473397570256365456716431445),(1398,986392782737481870),(1399,14021056788618216644668),(1400,76773873662775535761793077),(1401,77077913146324988097437841),(1402,562996687229132808),(1403,124826276857169123924820030),(1404,869298093920936096),(1405,3547447),(1406,38387564205356127059689510),(1407,1040433780048076967),(1408,1148554810352263358),(1409,136904500060260),(1410,136904499298368),(1411,53332622835729),(1412,1711498158918287452),(1413,3023129),(1414,2695449),(1415,1148536666665394383),(1416,136904768684247),(1417,519972560685200637016364630313066043916332),(1418,4612235516961729716306),(1419,7708197100478707265419444872773700),(1420,136902084042816),(1421,851279847053607069),(1422,1711436584052219964),(1423,1139532215585316948),(1424,3023201),(1425,1589827848435712068),(1426,8892375605649576943782),(1427,56494705102122083274512523221138948124),(1428,1144051208912093269),(1429,186923486994517),(1430,138555176222772),(1431,35738289045526),(1432,12101573074642400837702),(1433,139654687866932),(1434,345768926617107222802315142553647770353832),(1435,1085494519158989007),(1436,1860056471401144342),(1437,12988039205702968508501),(1438,436895898468384797),(1439,508960090381525060),(1440,2924873),(1441,2531609),(1442,136903560437846),(1443,1148557009711120574),(1444,139103456428220),(1445,1139516820342235293),(1446,16711688276),(1447,2293765),(1448,95668787273879),(1449,74357719601440902301991080),(1450,12987016795678822875185),(1451,1121523866068066519),(1452,292766964349321224),(1453,572025878327337020),(1454,631423777865852867689424634001),(1455,4169428084752600719382),(1456,14020088513050473963612),(1457,1108009767241474203),(1458,14020088513050473570349),(1459,311992929939422362203222278210),(1460,1040454673789214919),(1461,53332488618006),(1462,124825649627337670324174870),(1463,1531292598621872157),(1464,12101573076290661130248),(1465,8892267488468502978696),(1466,14093884496544566927454),(1467,1531292598487629853),(1468,74357424394980680718205127),(1469,1121523316177813670),(1470,1873554624960036872),(1471,1108005919353659590),(1472,8523368657781697724548),(1473,626465669925469803956790599733),(1474,169329153237045),(1475,4686035991410395021341),(1476,468418346409443336),(1478,626470506366937855769185632413),(1479,1010197459362789713817104908354),(1480,1535763210618421277),(1481,762601289891228060355339108358),(1482,34156213174254881670037540),(1483,1720444884026548289),(1484,1117016417411711121),(1485,76776087826007685165916213),(1486,1085491219751624864),(1487,1013430327178428573),(1488,14020088513050473963580),(1489,8377266591295115421459993787416598),(1490,626464157218722869561577939092),(1491,1139548160853319868),(1492,1080990362929848404),(1493,126458199326803),(1494,1080981565830127687),(1495,563003285842878486),(1497,8560320698771720708229),(1498,77078097834465200302645454),(1499,1477242807164370961),(1500,855780147005145233),(1501,4686035998008270356542),(1502,38387896273771601955954735),(1503,72846082459336082153635976),(1504,139104060145787),(1505,1396198906136109109),(1506,218257487446025),(1507,70126147164342885991891080),(1508,9408947495604308951197),(1510,1148553156588044450),(1511,572010485097603134),(1512,10330654112321108541506),(1513,20804255763),(1514,1531277205727518788),(1515,1585336894333083677),(1516,1585336894333083733),(1517,140204712845502),(1518,140204712624237),(1519,1108012516356276359),(1520,4685909895569302265918),(1522,8302025743848468381841),(1523,307041168527758110209454997532),(1524,140204712845505),(1525,562985691710447638),(1526,7564052382712339865754),(1527,14020088505352483135548),(1528,1144046262788145329),(1529,123314344747336099095494722),(1530,981897982156210240),(1531,1040457422433755271),(1532,1720545490481061935),(1533,1144034165945630846),(1535,1139547060267884750),(1537,3137817),(1538,13577312605488242237457),(1539,1585335794821406800),(1540,14020097521898996146236),(1541,1711436584052031547),(1542,1148555359906619582),(1543,136353871487108),(1544,1720444884831576111),(1545,1121531562716569815),(1546,9335047910077265846336),(1547,307042983687519092713074475052),(1548,1387164214124494853),(1549,307042983687519092713074475057),(1550,8892393620597372199057),(1551,13429788193594314162225),(1552,1139542110049312935),(1553,114859759342597481028878381),(1554,14020088501504192159789),(1555,1711436584052072507),(1556,13208337187768912715823),(1557,841831266974935055394060419076),(1558,13208337187768711766095),(1559,9408924972660920287408),(1560,13134568226422474448964),(1561,980554901272097694701622673437),(1562,881516070503235683983752314957),(1563,175934544551998),(1565,14094897809210108289103),(1566,1441221708136063035),(1568,139102919237789),(1569,1477237858892283921),(1570,1026940575633997924),(1572,118761685827607),(1573,118761685434439),(1575,1603340298196131925),(1576,1720444884026376251),(1577,1148557009711145167),(1578,1148557009375166637),(1579,2891798),(1580,8892262985418631422092),(1581,1085494518219399313),(1582,140204511797441),(1584,4026966038),(1585,626470504595802700874704461969),(1586,15384967400829850394653),(1587,981902380337037398),(1588,479138510115790575446826639807628505088066),(1589,53332622835720),(1590,1531292599561445461),(1591,35738289143830),(1592,1139547059999326365),(1593,76473265944715673285705885),(1594,1117011469273710724),(1595,9408947495604309033122),(1596,468418346275225608),(1597,1445725307562344510),(1598,886439425036200350764548022355),(1599,1085473625820594321),(1600,626472017708684324443113701564),(1601,1148557009375387855),(1603,1139547611097505980),(1604,1139543212379906269),(1605,35738289045512),(1606,9335137989765186732189),(1607,1108003719121911955),(1608,188023401275411),(1610,140204712976591),(1611,122408425186410819356295234),(1612,34087410778120),(1613,119688342092277903713206338),(1614,121501739679752),(1615,4685909895568832315421),(1616,210015244632123),(1617,1108010317332922518),(1618,1540298698364862486),(1619,1139543210634682525),(1620,1032519071119906817084119228484),(1621,1585335794821480533),(1622,1585320400853245969),(1623,1585335794821480477),(1624,1085473625552068770),(1625,69823350931509),(1626,31435797993673398306619428),(1627,8560329699925943435414),(1628,9408924963312521019554),(1629,292768064666484758),(1630,122113314206249757130080309),(1631,74357498236005667501834374),(1632,436900847076155474),(1633,63473212937128245191069332404762427436),(1634,1080995317645164735),(1635,578500629091714717540809447373010123718722),(1636,71939646596776409689276550),(1637,4686022494356415168604),(1638,262463238002884740209226858500),(1639,5131964674744637221160028231409809),(1640,38387564223370526038982704),(1641,139103724535895),(1642,6493974569610130817159),(1643,140204444549336),(1644,7674638256168252833927),(1645,12987985065750416711748),(1646,18790662151),(1647,9335137999112310874274),(1648,108210667240147478123126831),(1649,13134644787616005505101),(1651,812187197062890234389511913540),(1652,108211847831768195333365839),(1653,1477290084553752584),(1654,56631023558741),(1655,1396172513696170031),(1656,51509735027119074660946957828498800644),(1657,108210962388052657274740804),(1658,7674638256168252850309),(1659,1441220604597739537),(1660,881501563393400308432514744324),(1661,1531279404817883141),(1662,9408961004756541432034),(1663,14020088513050138124341),(1664,131407076188294),(1665,841831266974903526348243910660),(1666,1585329197751713884),(1667,193520556818449),(1668,1139548160853319900),(1669,9408965512754282160262),(1670,139649251549247),(1671,68725181423645),(1672,1002765588071216758497387053122),(1674,1612350795918622799),(1675,34156213156237184021954608),(1676,62870636653085369849487496),(1677,1139516821281767452),(1678,9335178527112722612397),(1679,15237506058024617820198),(1681,2293779),(1682,1085497268072390820),(1683,1121526065091354820),(1684,1819512527936544812),(1685,1121527164602982497),(1686,14093884491595489370191),(1687,307042983687519092713074475045),(1688,10810269458237556883522),(1690,1139534415615606868),(1691,1008927827197288604),(1692,14130714927699797540944),(1693,140204713124030),(1694,619045283798388354345298444434),(1695,57179973926920),(1696,62129386864657),(1697,51344007512730298545539453113579569196),(1699,563012082338471996),(1700,14020966716625669070893),(1701,6896281737547621384241751492493378),(1702,188022327492678),(1703,2576175538829759688598220408610874),(1704,136904768757975),(1705,118761685901447),(1706,1135039063399170237),(1707,50583239688214),(1708,436895897662758934),(1709,4686035991409254170653),(1710,4612235519711112560662),(1711,1387177408264028189),(1712,1531277205324726301),(1714,1108005919353659527),(1715,102770058298488782059905053),(1716,314468809833471633322033012780),(1717,136904701681880),(1718,238048629997616),(1719,4612068869479248314397),(1720,140203907334319),(1721,1148549857918845078),(1722,71335183677961894102401192),(1723,1013430876934635665),(1724,1085491220019675281),(1725,932349588215693462),(1726,140204511731943),(1727,140203907473598),(1728,76472675441733133644497041),(1729,18790662161),(1730,616566985794377865346520776836),(1731,13023838211936069525533),(1732,30830043577577798159613956),(1733,1148557009912299682),(1734,238047824592932),(1735,1400689311288639550),(1736,123709823844509),(1737,9335178533160573698257),(1738,9335137996365948010660),(1739,1540287703248683030),(1740,9408965512754752176334),(1741,9408965514404019617998),(1742,139102986592444),(1743,138003206561927),(1744,1878068121400131637),(1745,169333179719709),(1746,8892402629995650343087),(1747,107598567378292548068548676),(1748,126035128867289459990233148),(1749,4686036005155297280085),(1750,1720506457818898497),(1751,140201759989950),(1752,1013428677374484637),(1753,1396185707835703318),(1754,1396185707835727894),(1755,1396185709312221237),(1756,15385147560759206117436),(1757,1139534415481462938),(1758,9335178522162974015650),(1759,1148538315999994054),(1760,131957436235919),(1761,14094852773212156780609),(1762,1085497817693724804),(1763,13134550210374361849892),(1765,9335097462319832539309),(1766,140204712845375),(1767,9408979015304142626978),(1768,1139534415614607388),(1769,17114316911),(1770,572024229797994543),(1771,11474370266987869544486),(1772,76471679389618445088997536),(1774,193520556802065),(1775,1108003719927611415),(1776,596759038582150068909053886598),(1777,609138741206458775317888958598),(1778,1108013067185864867),(1779,1148554810352263394),(1780,14905446628856040898589),(1781,1085493419445690537),(1782,1860034479557951510),(1783,1603343596529541197),(1784,1148538315932745878),(1785,193522435891277),(1786,140204511649967),(1787,9335178530961348853917),(1788,1148536116573946006),(1789,1085491219013042333),(1790,13577312602188096593959),(1792,31435797926119403896061988),(1793,2576128491667288936085707345477676),(1794,14093884496543895789647),(1796,9335178533160036696237),(1797,193520556818509),(1798,12876304794493026664514),(1799,139103590449315),(1800,1144046262788145343),(1801,572024230267854908),(1802,140204713124078),(1803,13577312605488242499632),(1805,1008926177124515936),(1806,8707908163812231250052),(1807,13577312605488040910865),(1808,9335137996365947863216),(1809,9335115473968086614172),(1810,20771398479259925572409333558976823340),(1812,71939646596761015184359593),(1813,65289927286972264288927876),(1814,72544293960501566989910176),(1815,1139537714687090857),(1816,15638257893),(1817,9408979023552895688866),(1818,562997787881906229),(1819,170430141284405),(1820,8707908163813707972805),(1821,2535563670948496279326199803977774),(1822,9076870068535266394151),(1823,1148550411634647206),(1824,9076870068535266394247),(1825,1878056576125411410),(1826,14093884498193834369086),(1827,1878056575655444533),(1828,186930197921877),(1829,14905446626656480772125),(1830,309519165997544756919495245870),(1831,33249297426088229769560086),(1832,4686036006804967137333),(1833,279808000370424893023302664236),(1834,1148557008704340130),(1836,13691822229),(1837,1062977070778040357),(1838,126045163959114853190877234),(1839,62126769537041),(1840,29058629685),(1842,12101960390808498249808),(1843,1080963426908545158),(1845,9187491977934352736390),(1846,13691822215),(1847,5838979125),(1848,32644834507279763107266628),(1849,170436315299878),(1850,15089914069593136472110),(1851,3457034751262653465548171999537449819902935058),(1853,84931097580054907558871062),(1854,35738154827784),(1855,572025878461734977),(1856,37783433323425292444385340),(1858,12987985065750416695304),(1859,277318517883936931955645480969),(1860,1720444884026400827),(1862,14020088513050138288205),(1863,1711436585126060123),(1866,14093884498193834369118),(1867,11806479219254303899693),(1868,13577312605488242360365),(1869,1441321209911746605),(1870,193520556744781),(1871,311994441502547770308997775426),(1872,193528878473313),(1873,136904701575337),(1874,62128917282838),(1875,1477237858758156356),(1876,32040297616812779986280454),(1878,945894393560867997995703517246),(1879,15385147574503235821645),(1880,16980574422),(1881,572019279445532717),(1882,479138676634410564464328488649847200038956),(1883,13208422760010325221414),(1884,175926222913583),(1885,7637744768020833730696),(1886,111225344837124888237309997),(1887,10773281382950808887300),(1888,8302030241949530955840),(1889,945862663279975253389777682526),(1890,1711436585125814331),(1891,1657456611449176161),(1892,1720444884832075841),(1893,2576145827664243249198766473297964),(1894,3657466509564609364549745593785629328673931268),(1895,307041168638452088749129244700),(1896,15237560097920201842711),(1897,9335137994716076343465),(1899,139103523487844),(1900,7305658333200229924999),(1901,1085491220019650705),(1902,115461677083684206663426110),(1903,9334921800490532733085),(1904,1711436585126035507),(1905,66497856761722834489753684),(1907,21103786607845173868544266300253806654),(1908,11438305440068817567750),(1909,307041168638461097597651427356),(1910,32038969451239472898392073),(1911,1135026966690889852),(1913,119860593524904),(1914,17114734767),(1915,9335083946569658286237),(1916,14020088505352482988085),(1917,114859316620751259287593005),(1920,14905446628856040955950),(1921,756690507694350397),(1922,9335137996365947764900),(1923,9335137994714465509540),(1924,188022327492615),(1925,13134550211474074664996),(1926,76472823227379098217324640),(1927,123709756670109),(1928,628947897750361596845895565510),(1929,6494042131851214160008),(1930,65894242622850078675615876),(1931,5838962741),(1932,1387269220639088644),(1933,9335097462319832858797),(1934,9335178522163913654445),(1935,11363649248705133297709),(1937,16710795328),(1938,9371648620262064889941),(1940,114859759342613973703311405),(1941,229254953082962),(1942,32039855016569794759639046),(1943,1477237858623922246),(1944,14093884496544566591535),(1945,11363685274753373192237),(1946,1085491220020060320),(1947,115464222261428487545389103),(1948,1013415480079679516),(1949,631419546256495266526410383522),(1950,1747565986921750532),(1951,140203907670235),(1952,34156213174255431157792848),(1953,628947897750361596845895303334),(1954,28789882897),(1955,8855419053362740609158),(1956,1148555360643489814),(1957,8855365009064546492550),(1958,16644177929),(1959,14093884496541143916583),(1960,74357830281905344559308966),(1961,693284809305732363441989500946),(1962,1540300897656692758),(1963,1117016417277452433),(1964,5839167556),(1966,68725315903517),(1967,4990069519723467428909853051265186),(1968,140203907473601),(1969,1148557009912471759),(1970,84628718519667965504897090),(1971,235851083325462),(1972,170979897286678),(1973,1139543212245672124),(1974,140204713123903),(1975,9187550532977523581025),(1976,27449819202),(1977,53171412006152339592386521244270764078),(1978,9408961000907847622825),(1979,3023169),(1980,123709555343553),(1981,131956831748201),(1982,63477898215842393308977721029321072691),(1983,66497856833787026402918545),(1984,56631627538517),(1985,1080990367291875392),(1987,1540287703248429078),(1988,572010484829167681),(1989,6778708053),(1990,1013431426018943123),(1991,61146779975913701523868611845883478020),(1992,30830043577577798159638532),(1993,68725987008597),(1994,193520556679197),(1996,8597119579990615269518),(1997,1441214007528112175),(1998,2515281262251981731506388558430236),(2000,139103657705574),(2001,139103322177693),(2002,631424684744653490900058841250),(2003,118780872779648457616302126),(2004,463926292795531286),(2006,15680241429891131383856),(2007,16643530805),(2008,14906410425567597305885),(2009,104463940567063),(2010,1121523316177797284),(2011,544751955003749634081444544657),(2012,9408915964910768808070),(2013,631424986976148929154229993622),(2014,1112516666678870180),(2016,3457034751262653465548172257791866849957298180),(2017,1950115267862741039),(2018,1121523316176773159),(2019,609138741206458775317888958597),(2020,8892344074404938490016),(2021,1121528813736173783),(2022,2535563671855448907461402672087084),(2023,62569032400989367489888392),(2024,139102986657980),(2026,136902083084340),(2027,1139547610023649437),(2028,1139537164662710374),(2030,169329153187869),(2031,1661864000788856880),(2032,8781582528674029494438),(2033,132506252443793),(2034,1044961022799651021),(2035,72544109497576526230200526),(2036,123706333732873),(2037,124825649627337670324174911),(2038,1824111785142272006),(2039,1139535514053419196),(2040,72544035543912610829885504),(2041,33853833920188962826453008),(2042,1148554809748234455),(2044,186922681532435),(2047,12545173129390964834357),(2049,9664364553),(2050,84936373871278095961071669),(2051,1139536614571745468),(2052,13134568226422474448981),(2053,8892393607403165769904),(2054,16980295848),(2055,1139530566855147724),(2056,140204713033943),(2057,1035947775090065607),(2058,8302016732800855900305),(2060,14093884491595690663998),(2061,194069977014277),(2062,68725315641373),(2063,9408884439714182652111),(2064,21104029996757999467943174895263260718),(2065,3448854),(2068,102769025321361849212117070),(2069,70126147164344535259332741),(2070,68009752068149049088393352),(2073,1010196854899879905402200621122),(2074,102769025321356900939972684),(2075,14020088508101866258515),(2076,9187564042126802657476),(2077,37783470270965980770877486),(2078,3800421128089433776150),(2081,3407894),(2082,1144051205892194368),(2083,139654687866944),(2084,1144046262788145325),(2086,1013428677172764817),(2087,8302025743848334164113),(2088,1148557009375502524),(2090,77077507489113046001041542),(2091,1612349146718330887),(2092,186923151433747),(2093,126457864577158),(2094,1076479072627450006),(2095,1040450275608510671),(2097,169328347848749),(2098,572025876515299357),(2099,8892362082205639770281),(2103,172884213875458018691234231915361341915180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14143c78ad50085 0x139c2a08a1509ea 0x34ac4168921101e 0x10bc49d80010a12) (w 0xfbc43e854f1652 0x285428285dc8087 0x27ae1f7832d0a82 0xeec7088bb90b99)) (q (w 0x1ad406e8f650186 0x1214411893b0002 0x604815833a9717 0x5447888fb514f6) (w 0x1bdc7b981e10776 0x120423a8b8b0e3e 0x21f42a780010c36 0x200410181ff0ba2))) (q (q (w 0x15b44a4828f0412 0x16844f5892109da 0x3ed20c0c93b0086 0x1e0419286f9157e) (w 0x60455d8abf942a 0x10c2d089eb1242 0x203a021c3ef1276 0x31e20c0c3251a4e)) (q (w 0x306446e819500b6 0x17342c286db02f6 0x9241dd8151052e 0x1c7c37b8f7303c2) (w 0x8c449d80011716 0x11d4240856d0ba2 0x39925c5c3ef142a 0xb3c7238e290e5a)))) (q (q (q (w 0x182c32f8295057e 0x2e2c695882d1242 0x285459e84731046 0x10c2b885d90302) (w 0x21f42a7856d1292 0x2004103820303fe 0x10e1f7828f0412 0x2ca40218b571225)) (q (w 0x21f4822887d0a9e 0x29dc62d8bfa8087 0x60645f80631002 0x2d24147c17b1ea1) (w 0x6042398c8d057f 0xa5415188231416 0x29dc5fd418190be 0x208c11587c90776))) (q (q (w 0x2b946b0880117e6 0x1abc50b869f1ee2 0x6044af8e470dee 0x252444c8921101e) (w 0x217c000861b0ada 0x22cc2a78b291276 0x21f4021894304de 0x6040e489128303)) (q (w 0x2ca443e80431286 0x9b401440439666 0x3c046948f9a8303 0x2c5a2ecc68d14b2) (w 0x197e2b9895912da 0x23c258bc26b0051 0x1be46af40438086 0x2a3c20b8ecc9653))))) (q (q (q (q (w 0x1acc194896712c6 0x2ebc0708c790d5a 0x105e0668001135a 0x1b4c06e89691dd1) (w 0x26b411880010e0e 0x1152369c05d019a 0x2cce21789ad898a 0x38dc13180cf0491)) (q (w 0x8c406687030dee 0x2ccc2a78cd6819f 0x1c7c6114b338086 0xaa435786b512da) (w 0x2e2e16d8bea96af 0x14ba5d8c1db1f21 0x1f440b9898d0986 0x130e3168a9b1496))) (q (q (w 0x276a449cb651125 0xa8476549db85c2 0x2a6e4c68ec89497 0x142ee85f70f62) (w 0x2a4c1448d3a9773 0x18ec11f883a9797 0x1fa45cb842497c7 0x2a4437e8afb1386)) (q (w 0x2fae2a083b0972f 0x36843858763133d 0x20ca385c0011386 0x13b430d805709aa) (w 0x2d4a02bcd6b0a8e 0x364c26d4bfb8b9a 0xd3c306800f0946 0x2e065c084490896)))) (q (q (q (w 0x403a5fec993102d 0x3c00a80190e82 0x119435547418946 0xd4e1e4835314aa) (w 0x1e2c27a85fd14cd 0x171459a46ab8fae 0x1e2e2a3861b06c6 0x32345a4802d1ea1)) (q (w 0x152c30d82c71902 0x29562758042805b 0x3ed20e1c1c70385 0x29c467f41c78a52) (w 0x36fc6b28d0a8a53 0x35d4298904894e3 0x2cd619688688a63 0x4925aac97d16a9))) (q (q (w 0x422600c08305ee 0x3ac6008a651636 0x3ac09441098172 0x30e61558e129847) (w 0x21ea61fc00f1e29 0x30e44504c479e06 0x218a61cc62d1026 0x547a34c47988e)) (q (w 0x21ec5538876989b 0x21b462fc86910de 0x32162a3826d0c36 0xb3429c8a1b1771) (w 0x2f4c5e283749437 0x1ab43598967151e 0x286c2d48f650e76 0x120423a83ef100e)))))) (q (q (q (q (q (w 0x21dc686832d090a 0x21cc431886910de 0x9b4000847310da 0x321433185470a72) (w 0x1edc05781569437 0x1c844e189591262 0x1ddc3bd901b118e 0x2cd455d83ef0f02)) (q (w 0x21b4431886910ee 0x21bc29c8a1b0002 0x2be014826d0a8e 0x201c77982cd10b1) (w 0x18dc59e896114e2 0x21dc59a8c5f07de 0x2bc021886d10d2 0xa4136861b10de))) (q (q (w 0x29d443d40af8a8e 0x21a44378877201a 0x9b4057886b10da 0x25ea057c5470052) (w 0x31320abc9c50e82 0x1d062528f8d093e 0x413a498c0191899 0xdf44984a1b8272)) (q (w 0x286e09c8a1b173e 0x1aae2b986ab09ed 0x180e27a878d0c05 0x15c46868c370cc1) (w 0x417c27a871f02ae 0x11cc20685fd0d6a 0x10b421481151396 0x186c4e189590762)))) (q (q (q (w 0x131429c88530002 0x2cd443b8863015e 0x9b4434854710de 0xf141b541578052) (w 0xf163d9872d07c2 0xdfc23d841114cd 0x15cc1e28ce707d2 0x286a27ac7290e5a)) (q (w 0x23245c04a67894e 0x37427a80c31396 0x14240ab86af1ee2 0x14e442980010c36) (w 0x21a443980af098a 0x151c4378b3510ee 0x2be217802904da 0x2cd40578f5910d5))) (q (q (w 0x9b42a3886910de 0x3f1c4b240af8052 0x12aa0abc4ed02fe 0xcdc7da44ab8906) (w 0x1c4205416b82d6 0x42e0048f4b0216 0x13d643b854110dd 0x1cec53ac5a90c11)) (q (w 0xf7c3044b819936 0x47b88f5306fe 0x2bc0f84bb9979e 0x2be54f802904d6) (w 0x1d6c1328fc51a99 0x3b243f487e315f6 0x432626c0cd05c2 0x43607c8ec11e72))))) (q (q (q (q (w 0x3b2462681e70fd1 0x33408681e785c2 0x79a086c62d10d6 0x43461c8863019a) (w 0x16dc2dc81af150a 0x151430d8de50b42 0x379c021862d04da 0x151c057845504aa)) (q (w 0x15a086c02909da 0x151c276861b09b2 0x14046e28fb483cf 0x378c086800904a6) (w 0x9b445589cb03ce 0x151c27680290c36 0x71a086c0af08aa 0x148a0e3c54709da))) (q (q (w 0x94441d83310482 0xe1421081c702ce 0x378c0088de502ae 0x186c2a384ed04da) (w 0x128c129866082af 0x403a0f3ca7b0b26 0x295c32e85c50c72 0x127432a8d3c8483)) (q (w 0x349c12882530482 0x372c0f3833b1f6a 0x378c008800902ae 0x151c30d8de509da) (w 0x104450415784da 0x40340bf41e7913e 0xa430d826d02ae 0x43405784550a8e)))) (q (q (q (w 0x4342298ac2821b 0x2ba086c0af0052 0x55e014826d1346 0x5cc3088ddf1931) (w 0x2d820bfc0c10a5a 0x906246833312aa 0x9460148f8b1689 0x434128818110dd)) (q (w 0x2c04021410d82ae 0x2b1a0abc2d905c2 0x2282086c029021a 0x297a128c8a308a6) (w 0x9ac08642558b82 0x1504355410d8052 0xcc6241826d865a 0x120c6d585a92069))) (q (q (w 0x12e4259837e89b3 0x25b47b88ad309b2 0x1e043bb86b71386 0x13661f78001180e) (w 0x2ba355c0cd15b1 0x1dc608684c50ee2 0x11541aa805308a1 0x186c08684c5015e)) (q (w 0xa4a029c4ed0a96 0x8ec58d80530c1a 0x16e40148545035e 0x2da029c10d1a56) (w 0x10fc220831f16c6 0x29cc0b58053197e 0x152c30d81af0476 0x2cdc014854509da))))))) (q (q (q (q (q (q (w 0x16e426280af08aa 0x3ed2029c10d1a56 0x340a487570676 0x29e2029c54b00a6) (w 0x1ad44c6871f1822 0x280c1bf8f710d5a 0x2a0c154829b0972 0x18b41a88bcf14a2)) (q (w 0x21ec43482e10906 0x14c437886310e6 0x14e58b810d0002 0x259c21286011499) (w 0x2de35786ad1386 0x6dc5fc86e917cd 0xe8c4c68a790606 0x1ddc3ba872115f6))) (q (q (w 0xdfc74e83e70f02 0x196c2b880b71ee2 0x14b40b984730c16 0x2da42db8b251902) (w 0x21cc5e78b350776 0xb8443788691de6 0x22ac1668ca71882 0x115402986451632)) (q (w 0xa4000861b0a96 0x3e408684c5015e 0x32845f34053962e 0x339c10182070baa) (w 0xc9c3908a5b14f2 0x1ca41bf87810ef2 0x3d947b88abb1056 0x40641f78bcf0002)))) (q (q (q (w 0x3240bc40b785c2 0x280c36a827b0dd2 0x3a74101820706fe 0x1c7c3c08a790606) (w 0x406405b86b50d6e 0x2f3c0008967131a 0x2e3c26840b785c2 0x1ab43ba8f711d3a)) (q (w 0x21dc5e783ef016e 0xb84000887310d2 0x218c05bc10d0a12 0x52658b80f90c8a) (w 0x21ec43b84d910d1 0x434029814910e6 0x425540538ee2 0x310442c8ef28293))) (q (q (w 0x52443d8255059a 0x186c439887710d2 0x10c0b5c10d0052 0x9ee58b886300a6) (w 0x10c13d854b0ae9 0x14e0c0810d00a6 0x5ac0a480b70085 0x218c439887710d2)) (q (w 0x13140578455085e 0x2c5c0c080f9021a 0x2dc275810c816f 0x9ee58b8fd482d7) (w 0x30fa149c41b08a9 0x38a1d1c41f002a 0x40e45f6812b1006 0x13b441d82930746))))) (q (q (q (q (w 0x43426280af0c36 0xa411d8181016e 0x14c145828d0506 0x21a41a88bb88507) (w 0x2f4c141886f10e6 0x3b243f48afb0d6e 0xb642d085b705f2 0x2c5c0298181016e)) (q (w 0x10c316810d04f6 0x22ec7b8427b82d6 0xd4454184b906fe 0x2cd44348bcf0906) (w 0x9ec695886f10e6 0x60416c80010c5a 0x4340b5804300a6 0x200c0bf416b965a))) (q (q (w 0x3bcc5b485b718b6 0x5ac6538c4108aa 0x131405780290c36 0x2dc2a582d9021a) (w 0x384a029c0530302 0x21ec62380430c5a 0x34ac4558de70b42 0x2952057c86309da)) (q (w 0x23743bb873b17b2 0x270c1f383df00c2 0x2b9459e88c31ab2 0x4057886f166a) (w 0x201c2428873162e 0x2be434810d00a6 0x10b443783250395 0x270c3db80e315ca)))) (q (q (q (w 0x1e043bb877b0d6e 0x2bc43b83ef1576 0x14c403810d090a 0x326c266405390d2) (w 0x1e343bb8bc5189e 0x270c06283e706d2 0x355c45f8a150ea2 0x2be196800115ca)) (q (w 0x3fb2029c18100a5 0x48118de90192 0x43624280ae816f 0x39320b5c54114c1) (w 0x353c336417f8b52 0x43ec87e70c96 0x263450b8ca10c5a 0x170c02141cb8e96))) (q (q (w 0x168413b8ca1035e 0x80c2eb8cc284f7 0x134c53c9019040e 0x41708bd9137e) (w 0xa0e3f087770e32 0x24c2145c9d30999 0x1284498428d90b2 0xa54151885915ce)) (q (w 0x34ec4bd82d9156a 0x212402982310c36 0x228470a85c10a12 0x1744029824319a6) (w 0xda6651882c85f3 0x5b21d1c00b03e5 0x121444844ab912a 0x98c16c8fb289b3)))))) (q (q (q (q (q (w 0x3aa22a2c23114fe 0xa5c53c82a117f2 0x8c41708a4d0606 0x90c6698aa88b83) (w 0xa8c31245d580a6 0x5543db8f8e8baf 0x18961818ab30e3a 0x1b560ea81df1099)) (q (w 0x19746c98ccf0f99 0x1f841da8edd0fee 0x129c09789390e32 0x23f42a085d715ce) (w 0x237c196900d107a 0xb841218cd311ea 0x1abc34281788dd3 0x42368c6503aa))) (q (q (w 0x1634515884a88db 0x4bc5c68c8d1e6a 0x1ba42368ae7094e 0x2f4c06180c902e6) (w 0x9441708db5149a 0x4034196854f04de 0x14244d688f311be 0x23d441e82310c36)) (q (w 0x1a16029824319a6 0x150447e828f1919 0x11cc5a48ae71272 0x10b414a8251132a) (w 0x391c2a7826f10ea 0x186c46f900d065a 0x90c66988f5107a 0xa3e4e18a0900a6)))) (q (q (q (w 0x152c64682bf04e1 0xafe02982430c36 0xa3a374c39919cd 0xa3e34286fd135a) (w 0x115464a87891ca9 0x334c41e828f0086 0x25ea147c0530486 0x38440944685907a)) (q (w 0x39ac02a8e4100a2 0x18e468480b51e22 0x1a142a384ed201e 0x90c669828f08aa) (w 0x1512028c61b00a6 0x1561eb83d51c7a 0x14b40b983d90a89 0x1bbc4b3805516f6))) (q (q (w 0x2d432e829512be 0x90c2a384ed0c36 0x4d413843d580a6 0x1714297883302f6) (w 0x1441ea863b035e 0x151c2768f1b107a 0x90c669828f08aa 0x3b72028c61b00a6)) (q (w 0x228446682e10fc2 0x9bc0c28325052a 0x35d469386610cb2 0x10c0288593038e) (w 0x13b430d8f1b0d0a 0x90c66988df0a8e 0x349a028c28f00a6 0xf562a384ed1c72))))) (q (q (q (q (w 0x2dec29681850f15 0x784377896700aa 0x151c276861b02a2 0x48a02ac0530486) (w 0x35c41d81f30512 0xcec00580090842 0x195405a80551f6a 0x135c644878907aa)) (q (w 0x1154028849d0946 0x14c1218cd30c36 0x287a005c28f09da 0x14c12180b30c2a) (w 0x38440fd812880a3 0x24c42c989850b9a 0x2cc0f980b100a2 0x14669580530486))) (q (q (w 0x8c47648d8d0fd1 0x3ac59e880a80ab 0x15444f88ad07de 0x1dcc41d862b0252) (w 0x2fdc0fd843f0882 0x17347088f1104de 0x54419283370086 0x71c69389850a62)) (q (w 0x14454989310b26 0x168402982430c36 0x2c2a384ed1a56 0xab414e891880a3) (w 0x406c6c386f91e32 0x22b44058abb0f02 0x11cc4548c15113e 0x20741ca828280ab)))) (q (q (q (w 0x12a449840b19036 0x32405840b58942 0x2c6170896b0bae 0x23ac40882a31055) (w 0xb8414584b90162 0x6bc02181d300aa 0x13c41378e2f1e76 0x1684320854709da)) (q (w 0x14405a84731a56 0x90c138405580a6 0x20ea094c0530163 0x164c32a816d0746) (w 0x3c440cf843f1aea 0x14c121861b0b9a 0x23442a384ed0016 0x2c02880550252))) (q (q (w 0x22aa028cd2b0c82 0x205202ac6411132 0x11042eb87731846 0x3c440fd82e12056) (w 0x33240218bf11c22 0x3cec57f88a3035e 0x186c1378e2f17ee 0x144320854709da)) (q (w 0x14c005845300aa 0x4a6255893080a3 0xeb40cf898517f5 0x4a42c98d271aea) (w 0x14c121861b00a2 0x1542a384ed0016 0x17345e5893080a3 0x186c6ba8b530b26)))))))) (q (q (q (q (q (q (q (w 0x151c27680530486 0x2052094c1a90346 0x228c05a82e10bae 0x10c2e68d2b08e2) (w 0x186c20d8bcb16c6 0x6a4276845300a6 0x144094826f0c76 0x2f8a0b6c00b00aa)) (q (w 0x349c0b2831d083a 0x5b44988593038e 0x2c028812917ee 0x2a42028c0550c82) (w 0x4a647088a31432 0x18ec11883cb1465 0x165432081f5035e 0x2dec0b9838107aa))) (q (q (w 0x114c5b4852d0086 0x2c2a384ed0c36 0x5b6028836300a6 0x202c54080ed0221) (w 0x227c45683ef167a 0x19040fa81af02da 0xdc1c083d50b2a 0x3ed419281290066)) (q (w 0x2fdc20e877302ca 0x10c5bd8173081a 0x2da4296878b04de 0x151c276861b08a6) (w 0xd8c02982430016 0x22b20b6c05500a2 0x1fd20c2c89f167e 0x2e5c4ff88eb0412)))) (q (q (q (w 0x11cc565809f030a 0xcc017812902da 0x1dcc0b28fb5064a 0x10c118840d083a) (w 0x16845bd817306c6 0x2fdc13783d907a2 0x114c5b4852d0f16 0x1542a384ed0c36)) (q (w 0x2c02880530486 0x11440618adc80ab 0x2da45bd817300aa 0x14c118861b00a2) (w 0x1ba2028c00b08a6 0x134454390190e52 0x1c5c3f486e11576 0xa841018a8f13aa))) (q (q (w 0x1c0c4b38afb052e 0x2a4451989ff0e02 0xb841f782310002 0xc0c14b8ea880ab) (w 0x1ad438b8f1f008a 0x1bf438189671412 0x1b3c14b8fa6808b 0x2f4c06481790c4a)) (q (w 0x15436a80451b6a 0x1424137889f05c2 0x90c66982310002 0x15041f788e700a6) (w 0x114c470805111c6 0x11647588690016 0x2c7c6ee8c5b0fe9 0xa5440882bf08e6))))) (q (q (q (q (w 0x20e41188a330bae 0x2754170845311c2 0x9bc44f8a910e06 0x14c005804510d2) (w 0x163453b88e880ab 0x175c4088b1f171a 0x90c138889f05c2 0x5cc59280531072)) (q (w 0x2c022854b00aa 0x337c63f4045969a 0x257c3e482951c46 0x1d5440186f9045a) (w 0xcb457288271186 0x156437848501f2 0x3dbc5a58b5108a1 0x31145b48b250b6e))) (q (q (w 0x186c40b882514ee 0x152c028800b08a6 0x200c45f409f84de 0x3bcc2398c5b0253) (w 0x201c53b8825005a 0x15404f832d104e 0x114028800b08a6 0x21b4137854b00a6)) (q (w 0xb6005845304de 0x1fe464680631939 0x21045b48c5b1096 0x27e25489d680ab) (w 0x210453b80551c36 0x3242368a4c80ab 0x31944b586fd018a 0x228c1708055102a)))) (q (q (q (w 0x43402ac2310a12 0xb41218271065a 0x14c0058453008a 0x16dc1b4410d8c36) (w 0x114c30d8bf516d2 0x3d14381416d8a96 0x30c0b987f104c6 0x2fd40b68b2518b6)) (q (w 0x20bc4058a77013e 0x9c42a5800b0462 0x1bea0b6c0530486 0x163c2c68b69071a) (w 0x19743308c810c72 0x2bc55a8473052a 0x5b20bcc23105c2 0xcb402a8179021a))) (q (q (w 0x11400584530c36 0x90c01682710a96 0x40c3fd405580a6 0xafc622847318b6) (w 0xa5440b8a77013e 0x22941708ab50bae 0x9c402a8845120a 0x114c1188243005a)) (q (w 0xb602980510016 0x1560718b431831 0x3140648687178a 0x44b58b81013f) (w 0x11d424083ef0462 0x18402a410d815e 0x54c4c085dc80ab 0x1cec36d85a90aee)))))) (q (q (q (q (q (w 0x1743818ee882db 0x237406e8c790d6a 0xb9c02a816d0da2 0x120423a810d05ca) (w 0xfbc1188001015e 0x3cac37e410d8a82 0x23743438ee90826 0x27820b6c0010da2)) (q (w 0x43445641799c02 0x61645488a5154a 0x6a61ef85b10c11 0x7d664d873b0db6) (w 0x1504763895b189d 0x120446e81f5125e 0x25ac00080af00aa 0x2ad41508297179e))) (q (q (w 0x2a1a141c23105c2 0x38c63586b50e3e 0xb8400081f5178a 0x2852144c3ef018a) (w 0xfbc1448481064e 0xa8414189171236 0x2ad44b58bcf052e 0x6160c2823105c2)) (q (w 0x432145c15502f1 0x21cc43b886f166a 0xb4086c18504de 0x14240298051008a) (w 0x270c3db8934830b 0x199c10187190e3a 0x237434686db032e 0x25ac14b80c50192)))) (q (q (q (w 0x175c1188001156a 0x1ad406f428f85c2 0x5b46da805d0e06 0x5b6118800111ba) (w 0x5e40aa8153051d 0xa3e19685410462 0x228a15fc0c91b11 0x2434436826f051e)) (q (w 0xb40c289051212 0x114c3228053008a 0x29fa016c0510016 0x21d42098261057e) (w 0x257c37e86f7142e 0x414b82db1c8e 0x3c3440a40458462 0xa5415188590cba))) (q (q (w 0x11cc4bd41858c6e 0x1bdc50b842d051f 0x9bc451818512be 0x114c482832d10da) (w 0x954284884900a2 0x186c005802d0086 0xa3c572418580a6 0xa3e4af86f7142e)) (q (w 0x142442482bf8c36 0xda6029802d0086 0x2aec27580b51039 0x11cc57289c30eee) (w 0xda414a82a30cba 0xb402182550c6e 0xda60c280530c36 0x339c59883c30995))))) (q (q (q (q (w 0x3dc41f785410e52 0x14245f484eb115a 0x10c1218cd30002 0xda4196800b005a) (w 0x1d4454787550d6e 0x11cc57289c30eee 0x18dc32e8053030a 0xafa1b4c02d0086)) (q (w 0x10c4248369052a 0xafe0298509005a 0x246c437822b0fbd 0x275434f8abb0ff6) (w 0x195c4af86f70d6a 0x22921b4c473052a 0x34ec16c8be90bae 0x216462284a1102e))) (q (q (w 0x61415f897b06d2 0x1424424805100a6 0x2c016804304aa 0x2aec47540518c36) (w 0x92437b89d509d6 0x21a4137889f0546 0x8c42398b1f1022 0x186c016804304aa)) (q (w 0x2c028845311c2 0x10c424897b00a6 0x2e30d8509005a 0x90c0f8854f04e1) (w 0x2ad2016c00b00a6 0xb842eb4051852e 0x7c65a6802c830b 0x5cc75481d31e85)))) (q (q (q (w 0x2c6b542bf8a12 0x263438c85c086d3 0x23d414181f08747 0x14c1218cd306d2) (w 0xbe4021800b153e 0x334c47e85d51142 0x2c54f80530486 0x14c284810c85f3)) (q (w 0xda40f8800b153e 0x373c146410d8086 0x18dc12a802d14e2 0x186c17c810d19ae) (w 0x4360058a9f10a6 0x11cc12acab103d5 0x11243e680c3051b 0xd3c09e860d081a))) (q (q (w 0xbe62f5893120be 0xbe41b4c1350ebd 0x9bc6b585d510da 0x4340f8800b153e) (w 0x8fc20f400b805a 0x15b446f402d9ebe 0x21a434e886a821b 0x1af413f8a3a83e3)) (q (w 0x314064801f000e 0x38c06e8a2f01fe 0x122c37b86b50d8a 0x8c40008d5f0562) (w 0x275459d423f80a6 0x3ca17cc6b5142e 0x1bdc4c988b10016 0x8fc477848505f2))))))) (q (q (q (q (q (q (w 0x3ce029800b0462 0x2c07988851395 0x29fa11fc0530462 0x3a40cd827d1b12) (w 0x32446e80ff0d76 0x1bbc4b382b10002 0x8c46af86f70d8a 0x98c5d8898284fb)) (q (w 0x1044209802304fa 0x14242488d6f085a 0x285c37789670002 0x14c1188d5f0dee) (w 0x419466b804284fb 0x21a42a7826f113e 0x9f447088df08a6 0x2c07989cb047e))) (q (q (w 0x16a46b440f380a6 0xa5c15081f4847f 0x2bc55a8bcf0902 0x21ea057c2e102da) (w 0x2ba13ec00b1d46 0x2be11880550002 0x182c021861b0ce9 0x2bc43d854f105a)) (q (w 0x14c0058937123e 0x270c7fc42f98a12 0x37463c86af178a 0x80c02286db11ba) (w 0x285428285771c2e 0x25041f7854113d6 0x10c17c85a10b6a 0x142445880af00aa)))) (q (q (q (w 0x14c49b82310002 0x9bc005867d123e 0x11600588ef10f6 0x110470888290245) (w 0x13b42918b69087e 0x70e0e18310815f 0x170c1798bcd056e 0x186c096826f015e)) (q (w 0x2c42d80530486 0x13142e8854709da 0x2be0228d2b04fa 0xbac2c580391a49) (w 0xadc440812d0622 0x25046f385b904de 0x216c0298243015e 0x34ac2a384ed0016))) (q (q (w 0x259c1d140af808a 0x114217cc6ef1412 0x17a4149902b0a56 0x71c280833b1dde) (w 0xbe40f081511f6a 0x25ac06180c910f6 0x379c2db804305c2 0x24dc262861b0a12)) (q (w 0x13b413e80530016 0x2e5a13ecd2b0a8e 0xafc1448f2d0902 0x31406482970972) (w 0x25ac5e78ab50c12 0x186c02182e11d66 0xa261f780530462 0x1404149c15f1799))))) (q (q (q (q (w 0x13b47ba85470c36 0x6bc2cb8964857f 0x1ffc0958a470cde 0x15c42f181ff0412) (w 0x3dd442d80c3057e 0xa241b18fe710f6 0x34ac2d0894100a6 0x9f4276893711de)) (q (w 0x151c00580af1162 0x44215fc4c5008a 0x3ed40e380331e96 0x54414a8473006e) (w 0x1e040f0895f1576 0x37435786b71412 0x2fdc1448363057e 0x22c413e894110f6))) (q (q (w 0x151c69585a1015e 0x2084477804509da 0x1160058053126e 0x301a057cc57180d) (w 0x14c24183ef157e 0x11841938d688223 0x19b443f842d0992 0x263450b89d508ce)) (q (w 0x54412586ef0dee 0x379c021862d15d6 0x211c1578111115a 0x13b42a38d2b0b42) (w 0x22a424182310002 0x3892088c0530ada 0x19b432584b305ce 0x10c31684c908ce)))) (q (q (q (w 0x44168de70b42 0x35a446e898284fb 0x1cf42be84110e76 0x431684c90c96) (w 0x1f644e1877715f6 0x54c1188c19142e 0x2b943aa86f903c2 0x139c52a82898906)) (q (w 0x1d2c4c688a904fa 0x285c3ec89c30eee 0x257c14f81e102a6 0x15b457287550df2) (w 0xafe2a780530906 0xafc45690371581 0x218c5728a170fb2 0x120c2b68111114a))) (q (q (w 0x227c088c04500a6 0x11cc77187f4857f 0xfbc4858a9d0412 0x15c42d088eb1aaa) (w 0x55c557804285f3 0x14042b882f91bce 0x2c0b28037038e 0x151c2768053054a)) (q (w 0x162401642f99a56 0xb62768b371bd6 0x8240c681710fe9 0x242c0e383a903fe) (w 0x23ac4b283b707de 0x2c30d8571005a 0x34ac2d0854709da 0xb65fb87451072)))))) (q (q (q (q (q (w 0x2acc1708fa50085 0xb4280815102be 0x2fdc41c881105f2 0xa9408882310c36) (w 0x13b40228053057e 0x14c12182710a8e 0x1f6c294402d81e6 0x91c37a86f90f1a)) (q (w 0x33747744171854a 0x17743de8afb0d6e 0x3574315867f0b42 0x54c36d86d111ba) (w 0xfbc2a0857302e2 0xb7c021857511d6 0x142416c82db05c2 0x15415280010c36))) (q (q (w 0x5c602988e70462 0x5c20e3cab700a5 0x238c43481c70a9e 0x11408882bf005a) (w 0x2a7c43b402d81e6 0x186c4378869154e 0x21ba088c26f008a 0x5c643488770662)) (q (w 0x1ddc3ec84e704f9 0x270c50b8289131a 0x120c57288730e96 0x14c423829f055e) (w 0x189c0b8886910de 0x444022804304de 0x38c03187ea8223 0x16842f0417185f6)))) (q (q (q (w 0xc4433d84f503fe 0x9bc00582f31602 0x1edc4af829502e2 0x1d543a886b70df2) (w 0x114029848315ca 0x4465a68b030222 0xbcc15b81c312f1 0x14c12185c318ba)) (q (w 0x5c6096854709da 0x14c12180390a01 0x1f6a01cc54709da 0x2bac32581511b1a) (w 0x10c01c862d0ae2 0x34ac2a384ed0462 0x201a01cc48300a6 0x444695826f02e2))) (q (q (w 0x9bc01c417190a6 0x2d34088804502e2 0x9bc01c886882e3 0x13b402281711bce) (w 0xb6079802d0222 0x4f426f840d0519 0x3bcc1a78c4920be 0x114c09d8b9f0ebe)) (q (w 0xe6137886d100e 0x2d32022c4531ad5 0xd4c76440398072 0x27c42468f370afe) (w 0x293c54f881c8223 0x14c40588171022 0x114c54f417188a6 0x123423d8bd08387))))) (q (q (q (q (w 0x2fac13683c50d5e 0x22b455285410ae6 0x445488a5113e 0x9c61708ab6838f) (w 0x2c4e581c3038e 0x36420e1c03900a6 0x10c4b08a9f0e82 0xe40b884530386)) (q (w 0x276a0b8c00b1396 0x293c47041c3854a 0x2c4e58053121a 0x1f6c08841c79146) (w 0x1be437987190fc2 0x23844af8e470dde 0x18b417081c70ba2 0x8c400085090086))) (q (q (w 0x228c15289051212 0x44600589cb00a6 0x71e6f3860b1af9 0x14c4828a4f121a) (w 0x444470800b1396 0x44601c81711146 0x90c3cd8165006d 0x151c276800b00a6)) (q (w 0x1e6c149803682e3 0x1fe4239812b10da 0x170c4708e5f0de6 0x186c6f38cfd121a) (w 0x4442a384ed0486 0x228c15288151082 0x2c4e580530072 0x1c643ed8f2884fb)))) (q (q (q (w 0x11ec50486f90ba6 0xa94000895f091a 0x2384146c2e10c5a 0xa9413e80430986) (w 0x8c430d89091146 0xe4029800b1396 0x4442a384ed09e2 0x3cc0168111008a)) (q (w 0x35ca01ccaa9005b 0xdc05f80ab02be 0xa340b8879b0086 0x23e4121875308e6) (w 0x1ad434f87f70272 0x2404152895f0dee 0x3cc40980530016 0x13b4435854709e2))) (q (q (w 0xb401c88a111be 0x15c6d68042808b 0x1bbc4c6804504ce 0x1ad434f87f70272) (w 0x2404152895f0dee 0xe445080530016 0x116079802d1026 0x30bc2d0866d0085)) (q (w 0x8ac20281570be6 0x21ac47e85f90a9e 0x11447a8a4f10ea 0x1ad450b869f0fee) (w 0x257c37786f7131a 0xe445082a511be 0x2c016890100a6 0x2c08689008073))))))))) (q (q (q (q (q (q (q (q (w 0xb401c88f300a6 0x116016886a8073 0xb401c826f1141 0x28dc4af402d808a) (w 0x34e479840398c9a 0x28d2022c2e70b56 0x3845c486ad008e 0x257a023c0c900ba)) (q (w 0x1b4c20b4057853e 0x3345d7823100aa 0x21cc5648b328157 0x1dda079c02d0ac6) (w 0x121c1948abb0cbe 0x3cc05541118a82 0x15cc01680530a12 0x2ae08883ef0a82))) (q (q (w 0x14c152826f1151 0x14c2b388730072 0x17e4317843681e7 0x36a477d8ba10652) (w 0x1abc3568a0912da 0x3742a085730002 0x76c7544111819a 0x374356896704c6)) (q (w 0xe118800312d6 0x32946f783e11125 0x36241a38f09008e 0x98c21e81db1d1e) (w 0x25b44b389631c6e 0x435786ad12b2 0x1542a08573019a 0xa7c00180dd0462)))) (q (q (q (w 0x2ac0798111055e 0x14c01680cd0a12 0x10cc43440038ae6 0x186c43784ed0a8e) (w 0xb406680530462 0x9ec1578698808f 0x1ab4504898d12be 0x2f1c36780dd0d5e)) (q (w 0x14bc01e80491dd2 0x98c0b981db144a 0x8c430d85091c6e 0xb4066842f00a6) (w 0x33456d84ed0a9e 0x11c01685d110a6 0x1584079403d8006 0x33463080528093))) (q (q (w 0xa9456640ab805a 0x11c024803d0156 0x33a001c00300a6 0xac401c403d9ece) (w 0x2ccc51687b8808f 0x334029804990f6 0x2c00189cb005a 0x14c02489ca8007)) (q (w 0x2e01680cd0016 0x126456826f10ed 0x2ae1578f330c99 0x1adc3ac8a1706bd) (w 0x103c39c87370e7a 0x334118856511ce 0xb2079c02d00a6 0x12f4385411192e6))))) (q (q (q (q (w 0x103c43a89511e12 0x259c4b18db71e46 0x44435786ad1386 0x3cc06680530a12) (w 0xb400580430c5a 0x9bc4564043838e 0x21dc37b895f054a 0x33402188eb1ece)) (q (w 0x14c0058003005a 0x19e42cd867a8007 0x190a005c4530c32 0xb65679011161e) (w 0x177c2f383931ca5 0x15dc0a98b948087 0x375c5484053840e 0x44616d84fa81e7))) (q (q (w 0x21aa0abc61d16fd 0x1e7475641718e12 0x415c40441c78fd2 0x1eec4e1879313aa) (w 0xfbc2ee87b30f62 0x21cc43b8f7b0b46 0x14d4014426790e2 0x27b414a895f04f7)) (q (w 0x309c776427d904e 0x37407180c519c2 0x18343138988851b 0x201a149c0c318ba) (w 0x218c1498d591792 0x6f413e887b051a 0x1f646188dc70ae2 0x1adc37c87930f1a)))) (q (q (q (w 0x1d2c3a88a170e42 0x21cc432842d0eaa 0x13a429c861d104e 0x21bc196800310e2) (w 0x3564436427d8aa2 0x2c4348b35100e 0x187441382f31792 0x201a146c55110de)) (q (w 0x2b943aa8bc91652 0xa4e2418231104e 0x162c81c83a50be9 0x18fc63b8ef31962) (w 0x3d8417985a70c16 0x21bc30c882718ba 0x186413580290526 0x209c2af429390d2))) (q (q (w 0xafc149887a857f 0x3cf2149cff510da 0x2cd419786f70d16 0x1ea44d98f6702ea) (w 0x103c231829f055e 0x21cc434900d03e2 0x21ac1a280cd0462 0x34ec067887a83e3)) (q (w 0x25cc4b586b505b2 0xbec439826b0052 0x33e43580cd0cc6 0x317430686270895) (w 0x33c149828d0186 0x18d436d40cf8c32 0x2bec3c987bf111e 0x1d543a5875111ba)))))) (q (q (q (q (q (w 0x284c43a815302aa 0x2194274853d166a 0xa36434823110e6 0x1e4c547818910e9) (w 0x1abc35686b31386 0x22720c4c53d09d2 0xdc41ba834307ce 0x120c24085828527)) (q (w 0x270c4ac8ae52012 0x23743d182930e5a 0x62406f828d0192 0x5540a9887310ca) (w 0x2cd42748231196a 0x21ea0c4c53d10d2 0x11cc2b886490cc2 0x391c2169009052a))) (q (q (w 0xa3629e89c312b2 0x28ea149c48b14dd 0x18b413580290462 0x201c43680cf10fa) (w 0x3fb44478e4a857f 0xa4062823112be 0x1adc37c879304d6 0x1d543a5875115f6)) (q (w 0x230c5728d5900ba 0x21944348b35090a 0x14f4067887d10e6 0xbaa17cc00310e2) (w 0x5441168c7f18c6 0x8c40c481791006 0x21f4413826b0052 0xc438853d019e)))) (q (q (q (w 0xb1c2e88869166a 0x21ec43682f9100e 0x7ec18781248313 0x173c2358c8703f2) (w 0x17bc1d383d11de6 0xde42c382170bea 0x21ec0c4886f0aa2 0x6260678003104e)) (q (w 0x200c1f8888901c5 0xa540a083b90fda 0x120c13580290de6 0x21b40678003104e) (w 0x21a42a88189057e 0xa2401441fb90de 0x7ec274886904d6 0x21c4439886d0312))) (q (q (w 0x33e067887d0006 0xdd20c4cb9d1de5 0x3de41ee84051006 0x14f4196828d0e5a) (w 0x7c42298fcb10de 0xa4067800310e2 0xa2067c86904d6 0x21c4217826b03e2)) (q (w 0x4f412a41fb8006 0x111c77980c3081a 0x187422981570892 0x404c6b2905a827b) (w 0x137c2398869027a 0x18742298f7906d2 0x4d400181fb10d6 0xc30c855c826b))))) (q (q (q (q (w 0x9565448e94827b 0xfbc3f389d5180d 0xa246b48e448513 0x15e412a84b90966) (w 0x21a424189910af6 0x21cc432853f07de 0x4d4436800310e2 0x345a144c0cf10ee)) (q (w 0x19b413c86df1822 0x1d446088fac857f 0xc9c59e842d0566 0x9e41f782bf0e0e) (w 0x6fc13342798cda 0xbec439886504f2 0x2dd42598e050a7e 0x21c42d1813510da))) (q (q (w 0x99e06788770006 0x7fc70b8e610f79 0x21b4163812d0622 0x33c43b853f026a) (w 0x2aea13cc00310e2 0x99c13c88071b0e 0x21b433682d910f6 0xc43885a3026a)) (q (w 0xa2458b80cf10ee 0x273c213426790d2 0x21a41f782670bf2 0x33c43b813510da) (w 0x9e616987bc84cf 0x15c470285dd17e6 0xb1c32e86610c56 0x99c2398485100e)))) (q (q (q (w 0x21ec2d1887310ca 0x21a41f7853f0512 0xc438813510da 0x1982133c0cf10ee) (w 0x134c23984851a36 0x1edc4ea85dd0ae2 0x21a413387e50fce 0x21c42d1853f07de)) (q (w 0x21dc09a886d0006 0x99e144887b019e 0x21ac1338be910f9 0x1b3478c41fb83f6) (w 0x31437c82678d1a 0x1b6405787812036 0x8c41f78c07157a 0xa40fd887b0906))) (q (q (w 0x21c4432886904d6 0x21b406788770006 0x2bec53f40cf826a 0xcd40aa8cb4826b) (w 0x268414a8f1683f7 0xa262fc8cca84d7 0x8b609b822d1181 0x992159c0cf10f1)) (q (w 0x12c82d42bf82ea 0x1df403984f30136 0x8dc7e68cec8097 0x3a5c72782610b4a) (w 0x1d8457d80cb02ea 0x3341a2840f0872 0x3940548bc485f3 0x370436d812501be))))))) (q (q (q (q (q (q (w 0x186408d867b15a2 0xb6416d8d0d04b2 0x1d7409c879905f2 0x10e440381750ec2) (w 0x103c5b780cb0fda 0x3dec43483451b06 0x1d2c43c800310e2 0x219438b87d10d5a)) (q (w 0x2a6066887710e6 0x21c408dc00310f1 0x201c6238d5a84b3 0x3f2217cc64510c6) (w 0xca65ce8ef30946 0x37ec0398c591de5 0x3bd45328af31e1e 0x1fb440384050272))) (q (q (w 0x1adc4e18d8316ee 0x353401487610eb2 0xd1441381f1019a 0x21a4207800310e2) (w 0x369433b41f190d6 0x15b443143478b7a 0x18a21a9c869019e 0x21a4241861d04fa)) (q (w 0x33ec6988cf884fb 0xd7e4e1895918da 0x1e3414a87ef1b8d 0x8942c887511d02) (w 0x2f54317841100ee 0x32ac5b38ef5179a 0xfc43f6835f0eee 0x14f42748469088a)))) (q (q (q (w 0x209c4398865166a 0x1874217800310e2 0x21a41a984830cc6 0x30745e64077871e) (w 0x301c3f683dd1dea 0x120c41387771bba 0x16043a78506844b 0x1e9c4de81b102ce)) (q (w 0x174441388651ee2 0x25b44e1886f0906 0x3ae4370435f844a 0xefc2fa82d503fe) (w 0x1e046038cab07ba 0x1ad435b8b570e3e 0x8944b68c2706be 0x1dc43785510b12))) (q (q (w 0x21a424183530052 0x33c431887310ca 0x1de2e8861d071e 0xa6c35689971535) (w 0xdfc5ad8f710552 0x120c01584b30972 0x21c4439886510d2 0x33c431862d0006)) (q (w 0x1de03b887d071e 0x1adc4e189d51121 0x1fa43f087e70a22 0xaa414d89970cda) (w 0x3434241862d14a2 0xae01584b3192e 0x52203bc07710f5 0x21dc067886310e6))))) (q (q (q (q (w 0x1de434887b00ee 0x21ac4348f9310f5 0x6ac595407780ee 0x28520d5c86910d6) (w 0x120c193822587ce 0xe6c212435390f6 0x75c3008ee10a7a 0xc1446e871319de)) (q (w 0x120c80d814918ae 0x25b44e18afb0e42 0x1e9c3ba87930eee 0x75e3c086b71ee2) (w 0xd7e6bf85a71de5 0x1fb45ae845b1441 0x37741ee83df16ce 0xb640eb8c071956))) (q (q (w 0x189c4de81b106be 0x209c432866304fa 0x1874217800310e2 0x21cc0a488770906) (w 0x75e067886310d2 0x120c432802b10f9 0x21cc0a4800310e2 0x21ec0eb80cf10c6)) (q (w 0xae434807706a6 0x2c8a03bc3891769 0x11dc53641d787de 0xa9478b427d8c5e) (w 0x6ae01581aa86a7 0x49c826807f1e95 0x3eda08cc1190246 0xbac11084f3023a)))) (q (q (q (w 0x31400f868c823b 0x37407181010192 0x1c8435b86c714b2 0x1d543ed8aee8443) (w 0x886155822086bf 0x12441af86c70201 0xb26164802886c7 0x7ca0aec15d0051)) (q (w 0x95c01441f38486 0x2fe12180be84af 0xa205dc0bb0051 0x58401440b98172) (w 0xb4612182d082c3 0xa211dc23b0051 0x58c01442bb8576 0x59e0b3802882c7))) (q (q (w 0xa213ac24304e9 0xb34014425384a6 0xe8e5028028859b 0xa2059c2430165) (w 0x8f401443b794d2 0xee66538028847b 0xa21dfc60f0051 0x28a401443cb9842)) (q (w 0xf5e56b802887ab 0xa21eccaf30051 0x90c05e440d9882 0x104e5328028817b) (w 0x334a20bce330051 0xb2c014441f8486 0x10861218d848597 0x2012219c2431471)))))) (q (q (q (q (q (w 0x73401442438486 0x10de7338028839b 0x3062014c1090051 0x5ba084c3351446) (w 0x23920b7c0230042 0x26aa21cc8ed0006 0x19b44a7843d8792 0x1cc445b443f8c5a)) (q (w 0x17d41d285068883 0x284457243a58b12 0x19742b884732012 0x18b451d44458cb6) (w 0x118e80d8cf08897 0x27fa235c0c50d19 0x33c2236c1750406 0x1bf43f08bd31942))) (q (q (w 0x7ec47984a71272 0x22e447c8283065a 0x3cc0ba84e90462 0x237c17085d71026) (w 0x168c29f85d100a6 0x2c9a029ce511202 0x1bdc3c98a171a2a 0x197414a895f0dde)) (q (w 0x18ac2fb85f90c66 0x10a4371837481e7 0x2e4c6788021085a 0x296c5e981e1170a) (w 0x5dc57d86f91386 0x8143f487e10fc6 0x3bdc0e980f312ea 0x175c7598813094e)))) (q (q (q (w 0x23e402988f511be 0x14fc11888b9107a 0x394448082e10b46 0x1102079c8f31142) (w 0x33c450180610656 0x259c4c68bd31942 0x12cc25c82310a7e 0xa0e2d183ef0c12)) (q (w 0x2aec2ee8e751085 0x1c5c3ba87b10606 0x182410384b90506 0x168c29f846d109a) (w 0xa0e11883ef05c2 0xaee11d82bb04ad 0x3b6a195c29b15d1 0x28f43284441893e))) (q (q (w 0x33475244719862 0x130e0978dfa8957 0x19d20d9c1b90365 0x1f12275c6210c7a) (w 0x285c21644f58082 0x14161a1899e89f7 0x144650489c31ffd 0x285c3ed8bef084d)) (q (w 0x2402291c6f70df2 0xa8c15288131572 0x314404c4529852a 0xf841f4898d12ea) (w 0x143c38203040e 0x13a4196900919a2 0x3ada295c5a30a7a 0x168c38082050f32))))) (q (q (q (q (w 0x69a298c2e11522 0x3b9a0d3c53f0ae6 0xbd4540453585c2 0x18dc32c865b016a) (w 0x1516104884c85eb 0x17ba2a3c78d1e15 0x23fa0e2cb47038a 0x122c349454b9552)) (q (w 0x59c283454f8562 0x17b41db455f8b16 0xb0676982c08acb 0x15d64b1898d13c5) (w 0x21e22bbc3dd16d5 0xf746bb45978356 0x59c12b459b8fda 0x16d61f384d282cf))) (q (q (w 0x2d922dbc3ef0c11 0x18b437c8d430fb6 0x5c622981708b83 0x198c2d18d0d0ce1) (w 0x177c0df83008b9b 0x168c2db45cf840e 0x201c05b83028ba7 0x174443981711436)) (q (w 0x2bec5e986b70fc6 0x2bf40ba83b50fda 0x1c8443c86631a1a 0xacc43185cd0fd2) (w 0x2dc2e9886c816f 0xacc43186631a1a 0x2de28485d11ef6 0xae7e5802b10d9)))) (q (q (q (w 0xac435840f1295 0x21a43ad887906f2 0x253a0b8c0b710ee 0x21a443584f51a1a) (w 0xac43c45d38cc6 0x21dc0b887e30ba6 0x9241664171816e 0x19ac76185fb052a)) (q (w 0x5c41bc88788ba7 0x218a05bc0b710ee 0x2de05b81718566 0x175643c8d8b0355) (w 0x175e05b887d104e 0x40342efc62112f5 0x20c477945e1904e 0x157426d8b0f1b32))) (q (q (w 0x178e3108fcb08a6 0x2dc43e850910f2 0x2a22f3c5d710da 0xd1421a896303e2) (w 0x179c435840f10f2 0x175c43685e110f6 0x2dc43e82b310c6 0x106c22640a990d2)) (q (w 0x2ec08940b78c7a 0x2a412c41f180e2 0x175e1f085dc8153 0x21cc3708bf30a69) (w 0x33c431886910ca 0x6fc7ef8e168a6b 0x168c29f8535040e 0xc120dfc0cf10c6)))))))) (q (q (q (q (w 0x17e40f48a03040e 0x1c844e1898d1d92 0x17743de87b30f62 0x33c4318d0d037e) (w 0x21a4432887310f2 0x21c42d1853f0cc6 0x12cc25c81bf87de 0x114c5bc81568a6b)) (q (w 0x343457b41578c3a 0x4cc82745e18cc6 0x17843d88c050fda 0xeec1e181571de6) (w 0x114c43885a30a7e 0x40522f0c0cf10c6 0x4cc22d84dd17ca 0x1dac436842f097e))) (q (q (w 0x17743f681b90d32 0x114c4398c050bca 0x6e6067886310da 0x21ec3158c370cb9) (w 0x218c2d18e450cda 0x26343de8721019e 0x218c3318d0d0f62 0x166c0dc445b819e)) (q (w 0x218c2f0845b180a 0x21b443c80cf08a6 0x168c29f80a90a6a 0x3bca0dcc11b10e2) (w 0x136c20083fb02ae 0x114c4318c050fda 0x1f943db8879019e 0x21c42d1853f18a2)))) (q (q (w 0x14d416e81708a6b 0x275474e885c8a6b 0x3a243f287e70f6e 0x33c0d588630c8a) (w 0xfbc25984b910f2 0x21a4432853510da 0x14d643885a30a7e 0x218c17182031099)) (q (w 0x17862d1853f019e 0x21e22f3cdfd1d6d 0x17922f4c8710bc2 0x116c1018c050b36) (w 0x21e4067845310c6 0x21b443885a30a7e 0x13c429a81b90bd2 0x54c0a90236))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,2040039),(2,279807698323500494243930701892),(3,1805979735667294212),(5,9408961002007292469438),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,9335183037310023884969),(18,138555177050236),(19,15827612679809471152133),(20,77074998466174753690492980),(21,9298280541963350106280),(22,631425893449107672498288910527),(24,8117414157133615939717),(25,1613965),(27,1044961022799282325),(28,563017030878855221),(30,311998672742880389963834630166),(32,16979255381),(33,500914421643819640010615308132436888911916),(34,38387896287284599928258607),(35,563017030878797853),(36,136905304703040),(37,69520577224711166858862737),(39,113260906021007),(40,292768064599400498),(41,529876724378343609084209012789),(42,55528894382085),(43,169333179768885),(44,609136323133350497794323972231),(52,1044962114592628775),(53,35738289143816),(59,9408947489558740271319),(60,71334740861516989099909253),(61,130302598029444),(67,837764099563708551),(69,7600779218981177393286),(75,4685896368825488080949),(76,2576170584952838601561957374214188),(78,68007870329103000978653317),(79,14647169694375189299223),(84,8449599695885771464817),(85,114859316620756203868667949),(86,87970930647182),(87,563003285440167958),(88,12886278197),(89,12013756469),(90,1139542661952815261),(91,1148541614736203933),(92,86321663205428),(93,86321663090740),(94,10470203445),(95,81923415244853),(96,1071984270166769830),(99,9408956502255955804353),(101,468430991934406694),(103,16711688360),(104,169880385658902),(109,9335137989766461898914),(115,1270064574820999191),(120,1126020867819806867),(121,529896369939466217968622026805),(125,5760867886269935744369493029289988),(129,6510313489),(130,9335137994715203707037),(131,1108004270019068039),(132,12545173134338767101957),(133,4868323061667661521313334088073349),(134,7895769466833195245621),(136,1751958533525987372),(138,7221379702755353480213822851006516),(140,594279228904185066585851084945),(141,1892520),(142,544756488549490770724594622609),(148,756683908410155076),(154,238048428597286),(158,140204444614875),(159,1121523865060966526),(160,628946386297930165079093272738),(161,13691822245),(162,131957302001805),(163,9335137996365679403184),(164,4612194983465907298369),(165,2292174748450641620131001009364996),(167,1585335794821365789),(171,9187514500331408646350),(172,1315106070263595045),(173,1315106069726666756),(174,95119098552372),(176,92919806599220),(177,125905424130100),(179,8449455560357066211380),(180,1148557009375387823),(181,563012082606972957),(182,982962778350955404078921195524),(183,12545173125540526235653),(184,1376320),(188,31435797935126603150802980),(191,2576175538829833561149505236582446),(192,16711491636),(193,126455515504774),(194,69823350874141),(196,72846082648518056788426912),(203,122113314269304002955452469),(206,1580821747216007212),(210,1148550411634155682),(211,4612194981816908349525),(212,4685909895568429662255),(213,138555176583265),(215,102266259734690),(217,13134550210374361554989),(223,4665370195080648259104015670263854),(224,1207024624592855044),(225,572025879736623157),(226,5172640920948884669455339540160674),(227,130568674500338612504674366),(228,1121528813467656361),(229,844313494799597097622094692430),(230,70126147164345635039248436),(231,1477237857751433221),(235,13023910279977951084612),(238,128462463042712374295805999),(240,20669964324),(241,8560320689428623818916),(243,139102583783488),(244,1531277205324841037),(245,153942903357462),(246,7674777877104563585159),(248,66497856775238581174181940),(249,102266595065909),(250,65799361919845607571264806948335730732),(251,572017632392921147),(253,31435797993682744155455493),(256,1441187619047596049),(258,38387896273771601955635238),(266,4462608014786254092587878518456456),(267,9335137994714264248482),(268,8707750515283405938852),(269,869296994543542434),(272,1072093857122443868025175679005),(274,436899747094700100),(278,72845455400660107969831048),(284,13208337187766832341039),(285,12550823988),(286,118208037281844),(287,2576145827664243249198766473338924),(288,37783433377473435775156301),(289,229255355711541),(290,27807507699143586621923340),(296,9187455935386055524416),(297,12684927028),(298,314474553079777631738687881296),(299,846774597487591476),(300,1376358),(307,93090977756407902035296260),(308,12953395252),(309,1148557007965052981),(310,4686036006804833140821),(312,69827377504309),(313,16644571189),(314,16644374581),(316,27450548290),(317,9408979020803176939572),(318,563003286044237884),(319,155039394127890),(320,126941712344346214680379418),(321,314470926044064370817350770741),(322,169333179818037),(324,4685968444013859799123),(325,31435797935126603150802949),(326,126036715264760150533636149),(327,631425893670162288429628882997),(328,4685936917165254262831),(329,4612235510913610252317),(345,1581224),(347,869298643609600157),(349,842263300809064500),(350,4169401060404111065105),(351,1396172513494818838),(352,76473450466229845700935873),(354,1139543211641413805),(356,103915459944500),(357,9335137989765186732084),(358,139100905775156),(360,7084401006900166230069),(361,29061488706),(362,555403963680349886941672969790262272868396),(363,314474553079800153585719427120),(372,563003285574426677),(373,106115691282594),(374,1148524020670759074),(376,63473212944555885574409613688323981356),(378,77078356160951372488130717),(380,7084306414812296880213),(393,80273342496835),(395,8194856082979735404887902930714630),(397,18858082357),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(404,76473450434698600726724768),(405,15089999660526313381934),(408,4686036006804833181781),(411,1031444175261311109),(412,15302492357),(413,13691822212),(414,15302434948),(419,77078245480487479987011759),(421,57181517570055),(422,12027736550504854511622),(424,563005485268770893),(425,68725315739701),(427,47832917049397),(428,126457663250566),(431,1945623764675502140),(433,562996686692261900),(436,123709555318977),(438,1040450275608117380),(439,12138453053641413378118),(444,9335174030110769250472),(446,1013428677307007121),(447,15053020595190753755202),(449,923326993851793540),(451,932334193106534532),(453,986377388634980484),(454,119860593524899),(458,15385061989617507090438),(461,13429734148748914237484),(464,9335065929970984558676),(465,1139548159443443764),(466,8892375604549393973412),(469,594278926303732231058777817224),(472,15385147569556574478421),(473,38386973823958132034338845),(474,1441221707330756625),(475,1139514621251829812),(476,1139543210634485812),(479,9335043396580154703924),(482,15348200035464847679556),(483,1860056472676393039),(485,1139542110049198132),(486,128452427041132916653998094),(490,1139548159778988084),(491,9408979020804116422708),(492,77077913128302342915104820),(501,1441214007528095761),(506,1013430876330262673),(516,614090803742624650714901151877),(518,139102919041076),(521,9408623198495906701364),(523,9408979023552895533108),(527,139103723774005),(528,616566985794377865345715175477),(533,2924853),(536,314470019275912682452529192982),(537,1135043456008626226),(539,1080950232232017972),(540,835668),(542,274854728797776962301364633666),(543,63473212974266446591045718230008610878),(544,1085491219952541841),(546,76473782309396061539311701),(548,118761685827734),(549,4686035998005518549021),(550,1126023616599310493),(551,7268809886546642665604),(559,1585320401255923739),(561,3936503495289997208321719635072996764312502290),(563,1720444885033402462),(564,3837386691425694507076),(565,1823994134512320516),(566,4685981958109330292783),(567,1013430876397641885),(568,2535568626940816239306472935686204),(587,2150173130585465956269840052797468),(597,62128917282903),(609,132506252320925),(612,1585336894333091919),(615,292768063861080086),(620,871612556682229075378531115037),(626,500916249433740747871159991840370332123180),(629,140203706245335),(631,15436906723),(633,62870636653085369849487502),(634,8322211925),(635,14020097521898996146268),(637,235851418869828),(642,102762605840908451133841414),(645,1108003715900137543),(648,1878051627853119541),(654,626473226634521940825541714082),(655,2293767),(657,11400650846885726822460),(658,1139540463332327612),(659,855770251199127694),(660,71334925355913894225748021),(661,21103786612797840941451959652892287038),(664,38387564205356125113458726),(667,1031448570488528965),(674,34156213156237182209867793),(675,15680200893645992788004),(677,14362878038),(679,1878069770600226845),(686,1148553161017704667),(687,8892375604548789968948),(690,5132046388157991753927013124292660),(692,38388006967745191277461552),(693,6912925781),(694,563003285440045109),(695,572019281996030039),(698,15237582622516214161430),(699,114905475416086),(703,14020088513049668362285),(704,13429734148748914294828),(705,13429788193594314162220),(706,37480722248663321169739820),(715,16912810081),(716,3992279858616762383393142519677769382013452292),(718,1135039063399170220),(719,5111763977345377460464585245212829),(723,140204243116222),(729,13503521126143398363182),(730,193520556802125),(731,4685981961959768834110),(736,420610109544294034534921802653665629536309),(740,1144046262788341934),(741,9408852906269715587232),(742,115458614451225134589788225),(743,911220587149068666456068571181),(745,7748643116132403840903512268324958),(746,1148538862534148193),(747,13577312605488510992463),(748,53171412006145085557749892663562256388),(749,484582695638971730457588180224453869322289),(751,1148557007966101666),(752,75261830949038714530832431),(753,631424684154348672795564236968),(755,7464813136390581461053062255345711),(757,139103322202328),(769,302090014420140066838627778610),(772,4685968444013859700798),(779,61146779990770191806619569453269368848),(818,1148557009711145135),(820,1022576859681883557469633372182),(829,17114710206),(830,1135032458745126981),(832,1751936540138848260),(833,138555176222784),(835,1787965337157812228),(836,20671078453),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,76471494534826902380118024),(841,1878069770264739893),(842,53332488617992),(843,71333560125763489279221905),(844,1769972931565568044),(845,4612100396326377136164),(846,391859901523525685),(847,2293777),(850,3318029),(852,3481873),(853,3375191),(856,3449113),(858,3514649),(859,3547417),(860,3186971),(863,3350811),(866,3514653),(867,3547421),(869,3252517),(875,1878070867628875802),(876,6912622599),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(886,11252991316006586122306),(888,4612194978517769166877),(889,563000536660934709),(892,3547445),(895,3137847),(898,5839167558),(899,14942340130748496445506),(900,572019281996005463),(903,8892393620598513016977),(906,80273342496875),(912,3547457),(913,3252551),(915,3318109),(917,572019281995890755),(919,12138466567739165966416),(921,1616849446199934984),(923,1878068121400131634),(924,1945622115810689074),(925,14610298737421724516418),(927,3318111),(928,1080987620459790493),(929,1026900988382969956),(930,80273342496852),(931,864771401797632064),(934,508963937061093393),(937,563000536660975669),(939,127558718431395),(941,3449175),(943,123709555318944),(945,119688268305299409180672066),(946,186923755429973),(947,1134987379439861884),(951,1035947774888738918),(953,131951194325124),(958,15436669071),(959,963850593599782998),(961,1035908187637710950),(962,1008886589873487968),(966,3481957),(969,3383655),(971,3449191),(980,3210102802481169088534),(981,140203236483262),(983,1711436584253612092),(987,3481969),(991,1860053722890649650),(992,122113314269300151913250860),(993,136354073264332),(995,4686035996358532907030),(996,9335137996364336988305),(997,1139516821281816738),(998,9335178533160573698252),(999,4612194980716322758673),(1001,14056927951404959334448),(1002,38386973832963681820311574),(1006,3137893),(1017,9408924972659376775344),(1031,1144039658134085701),(1042,1139543210634780829),(1045,4169401060404111065148),(1048,1130529964804464845),(1050,869299744127860893),(1051,14056914439506230026321),(1055,2924897),(1059,563003285440004149),(1062,34156213156237182209867824),(1063,1085491220020134095),(1064,38388006967746293205090369),(1065,1966243),(1066,16913186940),(1068,140204712763580),(1070,500916249433740747871160036878566971506754),(1072,102762605831901251879157766),(1075,9371810777890425061518),(1082,186923755413586),(1087,1531292599292960850),(1089,7047444454062500708488),(1091,314468810091802611547631706116),(1093,4612122914324044087318),(1094,21103766337811040899765554716277588012),(1095,1052357243690982083009507115055),(1097,4237311749177297981555786200275051154778791982),(1099,596759038545247553771170816135),(1102,32039670540121858879045636),(1119,50583239688200),(1121,436895897662758920),(1123,3837359667078345818120),(1124,1108005919353659542),(1125,896320790189949063),(1126,1878047778421571637),(1128,9408979014206107426978),(1130,136349240836228),(1132,869296994543485073),(1133,1148557009375502556),(1134,218257487486980),(1149,572017632325853249),(1170,1711436585126027349),(1176,131956026753228),(1180,1032518465439133596885661024309),(1182,238052656554037),(1190,180875837481028),(1191,1720444885033271358),(1193,114860497212369227316109380),(1195,9298239938639344181301),(1196,3416421),(1198,1441220604597764125),(1199,20670021685),(1201,3383639),(1202,76171182117838041390874756),(1203,3383607),(1204,2547993),(1205,4161183766),(1206,3416445),(1207,3121505),(1208,30225580658762184805892100),(1209,2293847),(1210,14093884496544566927422),(1211,75869282695318311920132302),(1213,1148557009710973090),(1214,1589840493758890006),(1215,1544804497485185046),(1217,170428463489046),(1218,140204713017564),(1219,186923151450197),(1221,508942496181698577),(1222,3383679),(1223,3137917),(1224,314474553079800153585719410768),(1227,314470321470415540720478142508),(1228,13134590746619634556996),(1229,13134644792563942072388),(1230,1067421288924741716),(1231,12544263402266236141574),(1232,140204712886460),(1234,136350247157824),(1235,2531613),(1236,1914087020935282696),(1237,262472306053458114634320543810),(1239,3137889),(1240,175926223011899),(1242,72845344589573134576918664),(1243,3449141),(1244,4169401061503622692881),(1245,140204511518913),(1246,1148553161084338338),(1248,53174799185892145231849694438059335686),(1249,3416405),(1250,1139547610023682263),(1251,15089945617330784911409),(1252,9335137996365948010692),(1253,138555176222816),(1254,228704928890960),(1256,8560320698774472466596),(1258,3514721),(1260,2629941),(1262,3449173),(1263,27808430166961558508511244),(1266,7121217920658975178902),(1267,169881056804944),(1268,1720444885033402430),(1270,140204713017532),(1271,1720444884831944769),(1272,1720444885033271361),(1273,140200551743650),(1274,572010484829003824),(1275,4685968442362645954608),(1276,136905774579798),(1277,3137905),(1278,1139543212245614780),(1280,1720444883154198590),(1281,262470492037476332793191841836),(1283,14093884491596093440062),(1284,3416373),(1285,1139543210634739869),(1286,32988906012694),(1287,2793781),(1290,436899747094724676),(1291,3514709),(1294,123314603042287727034376258),(1299,314474553079809160784839688240),(1304,136355549839465),(1310,3121509),(1311,1391681012522254396),(1312,14020097521897922011165),(1313,176475643224114),(1314,53198639728292136364343429),(1316,3121463),(1317,172882219992887137873398128228162129575989),(1318,1396185707835703334),(1319,4612194980716322758709),(1321,169330361204789),(1324,14906410425567597305916),(1325,3449161),(1326,3837359668177857445896),(1329,38388006967746293205229633),(1331,9335133488917156962449),(1333,50583239802902),(1334,4612235510914550038588),(1335,4612235510914415722556),(1337,9076816018191838306482),(1338,38387564173825980926386238),(1339,139102919516317),(1340,175930383802416),(1341,9335097462319832735908),(1342,58337681351883070110957725),(1343,170428463489062),(1344,1139514621251829917),(1345,4686022487209388245054),(1347,53171695977222787670108087562583679029),(1349,3514711),(1350,391859901523542054),(1351,3481929),(1352,1396185707835727910),(1353,9335160511064878801074),(1354,1531277205324840989),(1355,1441214007528112145),(1356,1121531562716561622),(1358,4612172460519632535612),(1360,194068164886588),(1361,3579091739246523301948),(1362,1026926273861558336),(1365,869291495843684413),(1366,277331515939669825596911108140),(1370,292768064666509362),(1371,68723839320117),(1373,193521630584924),(1374,563012082607071317),(1378,314474553079809160784370073648),(1381,11879637126),(1383,9408979020254428192974),(1384,14020088513050473668653),(1385,14021056788619625930829),(1386,3514697),(1391,136903559659584),(1392,3547144),(1393,1585329197751713809),(1394,186923755470933),(1395,139102583488540),(1398,986392782737481870),(1400,76773873662775535761793077),(1402,562996687229132808),(1403,124826276857169123924820030),(1404,869298093920936096),(1405,3547447),(1410,136904499298368),(1411,53332622835729),(1412,1711498158918287452),(1413,3023129),(1414,2695449),(1415,1148536666665394383),(1416,136904768684247),(1417,519972560685200637016364630313066043916332),(1418,4612235516961729716306),(1422,1711436584052219964),(1424,3023201),(1426,8892375605649576943782),(1427,56494705102122083274512523221138948124),(1431,35738289045526),(1432,12101573074642400837702),(1434,11275116613),(1435,1085494519158989007),(1436,1860056471401144342),(1437,12988039205702968508501),(1438,436895898468384797),(1439,508960090381525060),(1440,2924873),(1441,2531609),(1447,2293765),(1450,314470926228504788307146055702),(1452,292766964349321224),(1453,572025878327337020),(1455,4169428084752600719382),(1458,14020088513050473570349),(1459,311992929939422362203222278210),(1461,53332488618006),(1462,124825649627337670324174870),(1464,12101573076290661130248),(1465,8892267488468502978696),(1466,14093884496544566927454),(1470,1873554624960036872),(1472,65799361937179488462671738836804452414),(1473,626465669925469803956790599733),(1474,169329153237045),(1475,4686035991410395021341),(1476,468418346409443336),(1477,68723839295510),(1480,1535763210618421277),(1484,1117016417411711121),(1485,76776087826007685165916213),(1489,8377266591295115421459993787416598),(1490,626464157218722869561577939092),(1491,1139548160853319868),(1492,1080990362929848404),(1493,126458199326803),(1494,1080981565830127687),(1497,8560320698771720708229),(1499,1477242807164370961),(1501,4686035998008270356542),(1502,38387896273771601955954735),(1503,72846082459336082153635976),(1504,139104060145787),(1505,1396198906136109109),(1506,218257487446025),(1508,9408947495604308951197),(1510,1148553156588044450),(1511,572010485097603134),(1512,10330654112321108541506),(1513,20804255763),(1514,1531277205727518788),(1515,1585336894333083677),(1516,1585336894333083733),(1517,140204712845502),(1518,140204712624237),(1519,1108012516356276359),(1520,4685909895569302265918),(1524,140204712845505),(1525,1878069771674361941),(1529,123314344747336099095494722),(1531,1040457422433755271),(1532,1720545490481061935),(1534,93095700528240579821609010),(1535,1139547060267884750),(1536,1148514122985586833),(1537,3137817),(1538,13577312605488242237457),(1539,1585335794821406800),(1540,14020097521898996146236),(1541,1711436584052031547),(1542,1148555359906619582),(1543,136353871487108),(1544,1720444884831576111),(1545,1121531562716569815),(1546,9335047910077265846336),(1547,307042983687519092713074475052),(1548,1387164214124494853),(1549,307042983687519092713074475057),(1551,13429788193594314162225),(1554,14020088501504192159789),(1556,13208337187768912715823),(1557,841831266974935055394060419076),(1558,13208337187768711766095),(1560,13134568226422474448964),(1561,980554901272097694701622673437),(1562,881516070503235683983752314957),(1565,14094897809210108289103),(1566,1441221708136063035),(1569,1477237858892283921),(1571,1135012670489198653),(1573,118761685434439),(1575,1603340298196131925),(1577,1148557009711145167),(1578,1148557009375166637),(1581,1085494518219399313),(1584,4026966038),(1587,981902380337037398),(1588,479138510115790575446826639807628505088066),(1589,53332622835720),(1591,35738289143830),(1592,1139547059999326365),(1593,76473265944715673285705885),(1594,1117011469273710724),(1596,468418346275225608),(1597,1445725307562344510),(1598,886439425036200350764548022355),(1601,1148557009375387855),(1603,1139547611097505980),(1605,35738289045512),(1606,9335137989765186732189),(1607,1108003719121911955),(1608,188023401275411),(1610,140204712976591),(1611,122408425186410819356295234),(1613,119688342092277903713206338),(1615,4685909895568832315421),(1616,210015244632123),(1620,1032519071119906817084119228484),(1622,1585320400853245969),(1623,1585335794821480477),(1625,69823350931509),(1626,31435797993673398306619428),(1627,8560329699925943435414),(1628,9408924963312521019554),(1629,292768064666484758),(1630,122113314206249757130080309),(1632,436900847076155474),(1634,1080995317645164735),(1635,578500629091714717540809447373010123718722),(1638,262463238002884740209226858500),(1640,38387564223370526038982704),(1642,6493974569610130817159),(1643,140204444549336),(1644,7674638256168252833927),(1645,12987985065750416711748),(1649,13134644787616005505101),(1651,812187197062890234389511913540),(1652,108211847831768195333365839),(1653,1477290084553752584),(1654,56631023558741),(1655,1396172513696170031),(1656,51509735027119074660946957828498800644),(1657,108210962388052657274740804),(1658,7674638256168252850309),(1659,1441220604597739537),(1660,881501563393400308432514744324),(1661,1531279404817883141),(1663,14020088513050138124341),(1664,131407076188294),(1665,841831266974903526348243910660),(1666,1585329197751713884),(1667,193520556818449),(1668,1139548160853319900),(1670,139649251549247),(1671,68725181423645),(1672,1002765588071216758497387053122),(1674,1612350795918622799),(1676,62870636653085369849487496),(1678,9335178527112722612397),(1679,15237506058024617820198),(1681,2293779),(1682,1085497268072390820),(1684,1819512527936544812),(1686,14093884491595489370191),(1687,307042983687519092713074475045),(1690,1139534415615606868),(1691,1008927827197288604),(1692,14130714927699797540944),(1693,140204713124030),(1695,57179973926920),(1696,62129386864657),(1699,563012082338471996),(1700,14020966716625669070893),(1701,6896281737547621384241751492493378),(1702,188022327492678),(1704,136904768757975),(1705,118761685901447),(1706,1135039063399170237),(1707,50583239688214),(1708,436895897662758934),(1709,4686035991409254170653),(1711,1387177408264028189),(1712,1531277205324726301),(1715,102770058298488782059905053),(1716,314468809833471633322033012780),(1718,238048629997616),(1720,140203907334319),(1724,1085491220019675281),(1725,932349588215693462),(1727,140203907473598),(1728,76472675441733133644497041),(1729,18790662161),(1731,13023838211936069525533),(1733,1148557009912299682),(1735,1400689311288639550),(1736,123709823844509),(1737,9335178533160573698257),(1738,9335137996365948010660),(1739,1540287703248683030),(1740,9408965512754752176334),(1741,9408965514404019617998),(1742,139102986592444),(1743,138003206561927),(1745,169333179719709),(1747,107598567378292548068548676),(1751,140201759989950),(1752,1013428677374484637),(1753,1396185707835703318),(1755,1396185709312221237),(1756,15385147560759206117436),(1757,1139534415481462938),(1758,9335178522162974015650),(1761,14094852773212156780609),(1763,13134550210374361849892),(1766,140204712845375),(1768,1139534415614607388),(1769,17114316911),(1770,572024229797994543),(1772,76471679389618445088997536),(1774,193520556802065),(1775,1108003719927611415),(1776,596759038582150068909053886598),(1780,14905446628856040898589),(1781,1085493419445690537),(1782,1860034479557951510),(1783,1603343596529541197),(1784,1148538315932745878),(1785,193522435891277),(1786,140204511649967),(1787,9335178530961348853917),(1788,1148536116573946006),(1789,1085491219013042333),(1793,2576128491667288936085707345477676),(1794,14093884496543895789647),(1796,9335178533160036696237),(1797,193520556818509),(1798,12876304794493026664514),(1799,139103590449315),(1801,572024230267854908),(1802,140204713124078),(1803,13577312605488242499632),(1806,8707908163812231250052),(1807,13577312605488040910865),(1808,9335137996365947863216),(1809,9335115473968086614172),(1813,65289927286972264288927876),(1814,72544293960501566989910176),(1815,1139537714687090857),(1816,15638257893),(1818,562997787881906229),(1819,170430141284405),(1821,2535563670948496279326199803977774),(1823,1148550411634647206),(1825,1878056576125411410),(1826,14093884498193834369086),(1827,1878056575655444533),(1828,186930197921877),(1829,14905446626656480772125),(1830,309519165997544756919495245870),(1831,33249297426088229769560086),(1832,4686036006804967137333),(1833,279808000370424893023302664236),(1836,13691822229),(1837,1062977070778040357),(1838,126045163959114853190877234),(1839,62126769537041),(1846,13691822215),(1847,5838979125),(1848,32644834507279763107266628),(1849,170436315299878),(1850,15089914069593136472110),(1851,3457034751262653465548171999537449819902935058),(1853,84931097580054907558871062),(1854,35738154827784),(1855,572025878461734977),(1858,12987985065750416695304),(1859,277318517883936931955645480969),(1860,1720444884026400827),(1862,14020088513050138288205),(1866,14093884498193834369118),(1867,11806479219254303899693),(1868,13577312605488242360365),(1869,1441321209911746605),(1870,193520556744781),(1871,311994441502547770308997775426),(1872,193528878473313),(1875,1477237858758156356),(1879,15385147574503235821645),(1880,16980574422),(1881,572019279445532717),(1882,479138676634410564464328488649847200038956),(1885,7637744768020833730696),(1886,111225344837124888237309997),(1887,10773281382950808887300),(1890,1711436585125814331),(1891,1657456611449176161),(1892,1720444884832075841),(1895,307041168638452088749129244700),(1896,15237560097920201842711),(1899,139103523487844),(1900,7305658333200229924999),(1901,1085491220019650705),(1903,9334921800490532733085),(1909,307041168638461097597651427356),(1913,119860593524904),(1914,17114734767),(1915,9335083946569658286237),(1916,14020088505352482988085),(1920,14905446628856040955950),(1922,9335137996365947764900),(1923,9335137994714465509540),(1925,13134550211474074664996),(1928,628947897750361596845895565510),(1929,6494042131851214160008),(1931,5838962741),(1932,1387269220639088644),(1934,9335178522163913654445),(1935,11363649248705133297709),(1938,9371648620262064889941),(1940,114859759342613973703311405),(1942,32039855016569794759639046),(1943,1477237858623922246),(1946,1085491220020060320),(1950,1747565986921750532),(1951,140203907670235),(1952,34156213174255431157792848),(1953,628947897750361596845895303334),(1956,1148555360643489814),(1957,8855365009064546492550),(1958,16644177929),(1959,14093884496541143916583),(1960,74357830281905344559308966),(1962,1540300897656692758),(1963,1117016417277452433),(1966,68725315903517),(1969,1148557009912471759),(1971,235851083325462),(1972,170979897286678),(1973,1139543212245672124),(1974,140204713123903),(1976,27449819202),(1979,3023169),(1981,131956831748201),(1982,63477898215842393308977721029321072691),(1983,66497856833787026402918545),(1984,56631627538517),(1985,1080990367291875392),(1987,1540287703248429078),(1988,572010484829167681),(1994,193520556679197),(1996,8597119579990615269518),(1998,2515281262251981731506388558430236),(2000,139103657705574),(2001,139103322177693),(2004,463926292795531286),(2007,16643530805),(2008,14906410425567597305885),(2012,9408915964910768808070),(2013,631424986976148929154229993622),(2014,1112516666678870180),(2016,3457034751262653465548172257791866849957298180),(2017,1950115267862741039),(2021,1121528813736173783),(2022,2535563671855448907461402672087084),(2023,62569032400989367489888392),(2024,139102986657980),(2027,1139547610023649437),(2028,1139537164662710374),(2030,169329153187869),(2032,8781582528674029494438),(2033,132506252443793),(2034,1044961022799651021),(2036,123706333732873),(2037,124825649627337670324174911),(2038,1824111785142272006),(2039,1139535514053419196),(2040,72544035543912610829885504),(2041,33853833920188962826453008),(2042,1148554809748234455),(2049,9664364553),(2050,84936373871278095961071669),(2051,1139536614571745468),(2052,13134568226422474448981),(2053,8892393607403165769904),(2054,16980295848),(2055,1139530566855147724),(2056,140204713033943),(2057,1035947775090065607),(2061,194069977014277),(2062,68725315641373),(2063,9408884439714182652111),(2064,21104029996757999467943174895263260718),(2068,102769025321361849212117070),(2070,68009752068149049088393352),(2073,1010196854899879905402200621122),(2074,102769025321356900939972684),(2077,37783470270965980770877486),(2078,3800421128089433776150),(2081,3407894),(2083,139654687866944),(2086,1013428677172764817),(2088,1148557009375502524),(2090,77077507489113046001041542),(2091,1612349146718330887),(2092,186923151433747),(2094,1076479072627450006),(2097,169328347848749),(2098,572025876515299357),(2099,8892362082205639770281),(2103,172884213875458018691234231915361341915180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa0dcc2030bc9 0x20c4809402b86f2 0xde6306844709b6 0x2a443b802b10f1) (w 0xac2ea887c8057 0x46c2f140a9904e 0x2a4436802b10fa 0x1c14434402b90f2)) (q (w 0xc438886b068a 0x3bca015c02b10f2 0xc2ae875f0b96 0x3012054c61d08a6) (w 0x30c3f681eb1616 0x404c779844906fa 0x168c7bd80cf10c6 0xc43880a910fa))) (q (q (w 0x114c3af84e310ee 0xc1c481568237 0xd7a08dc11b02af 0x13d462381eb8442) (w 0x21dc08d886b201a 0x218c403886510e6 0x21aa08dc869019e 0x21a408d8fcb0ad6)) (q (w 0xc438802b08e6 0x88600189768237 0x8846cd82f910f9 0x21a432284af0702) (w 0x8860ab8003019e 0x18c6028b0b01c5 0x168c09987ed05f3 0x33c431800310e2)))) (q (q (q (w 0x21f4016800a86fb 0x18a4110887b06fa 0x3dec43b84d70c3a 0x33b4435400b8006) (w 0x11cc434800b005b 0x2e1a005c00310e2 0x4fc27a840f188e 0x3f2c2a8886b201a)) (q (w 0x33c08d84d70016 0x21e4403802b10d2 0xc01688708017 0x21a4015847310f2) (w 0x1f840bb8394805b 0x18b42d18e45040a 0x21a4439887d1a1a 0x46c09780a88237))) (q (q (w 0x3dec43b800310e2 0x21e4001802d1f96 0xeec253887b08e6 0x2c252849f1de6) (w 0x165a005c1710056 0xb6005886d0c8a 0x16842ee8b211575 0x27b470a8f7b0ae2)) (q (w 0x21dc1f788790006 0xac23983d7059a 0xb443d800b10da 0x12b41c08ace8153) (w 0xc31085d10aba 0xedc2de81c48237 0x21dc2a88ba70b0e 0x2c01588270236))))) (q (q (q (q (w 0x21ac310887b0c6e 0x2a4434802d09ea 0x373418140a990f2 0x21a415185110e32) (w 0x2f7208dc2b310c6 0x16840fc85dd1502 0xc69d8e151ef6 0x3a843bd87b710f2)) (q (w 0x3bcc641887707de 0x46c40384a10952 0xac23988270152 0x21ac43d800b10da) (w 0x2a6434802d09ea 0x12cc74485e1037d 0x21c443185cd0b46 0x263443c8003019e))) (q (q (w 0x33c058413f8eea 0xb84181417190f2 0x263425c85cc837f 0x2aec09fc775027e) (w 0x21f4015847310ee 0x218c00188710152 0x2c4368879019e 0xecc16688068057)) (q (w 0xa541298507064a 0xac2c38551190e 0x5c443c80cf10c6 0xb443d80a910fa) (w 0x2e434800b10da 0xae21683912069 0xb635b89c32069 0x280a054c5a318f9)))) (q (q (q (w 0x5c625c84c70372 0x268465484731399 0x2aec23986608373 0x168c0028571027e) (w 0x6ac16681b910fa 0x218c2a08b3507de 0x21bc43884e9019e 0x21a443c800b0006)) (q (w 0x6e6609886c827f 0xc2ad861d027e 0x2c443c800b0ba2 0x3152058c879019e) (w 0x18840b489bd1502 0x21dc41381ab027f 0x16620b4c8790162 0x3a745e842219d3a))) (q (q (w 0x27546798bd504a7 0x1e3c35b8793142e 0x21cc27c87910f0e 0x13a44348b3510ca) (w 0x21c4005886f0a7a 0x94a159c8790006 0x1e443c786b713aa 0x305c239822484a7)) (q (w 0x40242b881bd0cc2 0xeec6868bcf04a6 0xee4166840d1de6 0x21a459a886510e6) (w 0x165c05888770c8a 0x21bc29e80cf10c6 0x21e400188710016 0x305a112c16910fa)))))) (q (q (q (q (q (w 0x1e546748bd91d3a 0x21a4432828d0eee 0x2c437853d09d2 0x21f400188710c8a) (w 0x2754110842884a7 0x1e1c3c78793142e 0x5540a982532012 0x219443982b3044a)) (q (w 0x2c42cb8869166a 0x2c437853d09d2 0x5a443c800310e2 0x3c2c146822482ab) (w 0x14f40aa872d12b2 0x21a443c800310e2 0x556005886f166a 0x9620b4c5eb0651))) (q (q (w 0x886005886f0a7a 0x21dc09784c30311 0x21b422981570162 0x10b2058c87902aa) (w 0x3e0443841558c92 0x21ac43488790006 0x2c6005886f0162 0x21a40c4cf5d09e9)) (q (w 0x362a112c0b1100e 0xc2ae8acf1a6e 0x121459f42538c3a 0x2cd42ad81b904b3) (w 0x21a4005886f10ee 0x21ac30e80b1100e 0x7020dcc003044a 0x18c03088dd0d46)))) (q (q (q (w 0x11c457a8d5706c6 0x21a4432887b188e 0xc43880b1100e 0x2c4378b35019e) (w 0x4cc09441c18442 0x2cd443481c102d2 0x21ac229800b10de 0xc1a094c1b9044a)) (q (w 0x1c7c8048cf31836 0x1ad44ac8793151e 0xa5435786ad0d66 0x3fa4274869101c6) (w 0x1744067886310ca 0x884005886f166a 0x21ec0b4848f08fa 0x201c43481290922))) (q (q (w 0x21ac22981b90162 0x33e0018871044a 0x2f5c43e811b04f5 0x40246e381bd182e) (w 0x270c1f3878d0eee 0x11a45728a150ea2 0x21b40d584850c8a 0x209c59a8221019e)) (q (w 0x2c4403886910ca 0x21c4274822510d6 0x1744005886f0006 0x24c2005c8790372) (w 0x128c24e899f0776 0x9bc00540b188e6 0x1ce208dceb1019f 0x108c32e85150c56))))) (q (q (q (q (w 0x2c41b98bb7052a 0x270c547895f133e 0x1abc35986b71412 0xfcc0bb853f0462) (w 0xeec3fe8f4d01c6 0x4a649f88ed1266 0x634253807b0a0d 0x13847cc8cf50066)) (q (w 0x21411380a1205a 0x2694094807b87f6 0x28613a82fb098a 0x1b6435789c30161) (w 0x2c649982310d3e 0x6ec1cc847d1ad1 0x7844cf825f176e 0x270c4b38a8f12be))) (q (q (w 0x1abc35686b31412 0x8c4000869f0db2 0xbbc0fe41298a7e 0xb1c77b8af9041e) (w 0xf4c1e88129103e 0x24fc05080b109c2 0x1ff449988570776 0xbec26289a500f6)) (q (w 0x147203dc27511da 0x1ec1fc85870036 0x215c13a88d1128e 0x247200dc11b019e) (w 0x376200dc01b019e 0x14cc17585c51596 0x2fdc2a48e2f0a5a 0x188c1a789a50016)))) (q (q (q (w 0x215c48e892909da 0x131400d80cf1d62 0x30c3a6401b85f6 0x24fc3fe8cb70a82) (w 0x8a41138191030e 0x15043a687fc80f7 0x47c49f83d119ea 0x2c9406080c3181e)) (q (w 0x24fa050c34f196e 0x11cc44e8f351bde 0x42421684290a3e 0x28244e189590d6a) (w 0x24cc1dd86fd0e06 0x2f401d4109865a 0x16446a8145094e 0x184420e865b1b7a))) (q (q (w 0x15340c9818f0c1a 0x5cc06180a108a2 0xc4416c825f1306 0x13c419c82310f96) (w 0x13144d281090702 0xd3c03d862305f6 0x23b4196800b10ae 0x3f8201dc01b1d62)) (q (w 0xec2e2817b05de 0xcb4758834f00f6 0xee00d88ed0016 0x35ec09280d301ed) (w 0x3b7c15c87cb0112 0x198202cc3890622 0xc3471687fd0162 0xe0402c8229044e))))))) (q (q (q (q (q (q (w 0x13144d28eb109e2 0x23b4005885705f6 0x16601d89290036 0x2c41ed80850ff9) (w 0x2d044cc407b89aa 0x19841ee857106ea 0x65402d807b09c2 0x13c449f85590b92)) (q (w 0xcb42748cb502a2 0xc2401d89290a7a 0x5cc177800b0616 0x30c224823104be) (w 0x2fa402c82d91306 0xbec26289a50212 0x1ee758801b11da 0x16843a5898d1941))) (q (q (w 0x163c23985f1133e 0x2261dd83f91e6a 0xcfc02d836f06e1 0x156403d85a3032a) (w 0x5dc6788089127e 0x97c5e9817302ea 0x16416c82eb0616 0x32d40fd815102a6)) (q (w 0xec49484e90a7a 0x26945f489470212 0x8c417d84c50002 0x3ac4499885709e2) (w 0x6c476800b065a 0xc3c270401b819e 0x128c7f285930cc2 0x2cc549403b89da)))) (q (q (q (w 0xc3b740599b76 0x3d34071407b8f86 0xc3c7238d790d5e 0x55c31c865d052a) (w 0x14f421c807b093a 0x14e411481470036 0x2866a8891c8113 0x14e405080890015)) (q (w 0x51c19b833a8113 0x196410b82c10c72 0x3f2c2c3885717fe 0x22600d85390112) (w 0x13b402c803b0f85 0x24fc29f89290c46 0xee044801b0a72 0x286001826f1ef5))) (q (q (w 0x24fc01d85411239 0xee08d80890142 0x22642b82ed1ae1 0xd5c12486690ddd) (w 0x26941758311052a 0x36c1a28089128e 0x33413788571252 0xec11882fb098a)) (q (w 0x34d4162800b0452 0x152c20f801b0082 0x22618d869e8077 0xc443fe80a1852a) (w 0xb1442b82eb1fc6 0x9d2058c01b17fe 0x13144d280b10452 0x72400540b185f6))))) (q (q (q (q (w 0xee01d80b10167 0x156a058cc4f122d 0x9bc314830f200e 0x114c25180030c3a) (w 0xec17d84c5134a 0x24c40ab89a4817b 0x6c17d84c5017a 0xda449840bd8076)) (q (w 0x65207bc453138a 0x19c02c817309fa 0x303c221826302ca 0x1bbc09389670186) (w 0xbac4af808304ea 0x382432c82950f96 0x18e426f82310cba 0x2ffc270840b11b2))) (q (q (w 0x36ec07a80bd01ee 0xec429801b1262 0x2ffc49886390f9a 0x16600d803b01ee) (w 0xea43fe80a10cc1 0x2ffc27080590802 0xec00d80bd01ee 0x9a4005401b8236)) (q (w 0x1aaa00dc01b0077 0x23c202cc0cd1bda 0x16416c82e11a76 0x111202cc041068a) (w 0x3ac2050c53d0c6e 0x123c2cc40bd8302 0x38c572887500c2 0x1adc3c98ad5142e)))) (q (q (q (w 0x14f43c887870f1e 0xa3a07ac32d09d2 0x240c4fc80a1052a 0x3e8446f88fd00a6) (w 0x1644298eb10006 0x14e75880031f42 0x1abc34f8fe30fed 0x28629e832d1272)) (q (w 0x129c2168b911025 0x237c19680a108e6 0xc7d0805300b2 0x6c0f38ed71d62) (w 0x2c029c0bd0462 0x168c218870880b3 0x18844de40a1819a 0x14f42a38750817b))) (q (q (w 0x29fa07bcae5065a 0xb9c4b3898d1e9e 0x19c03288d48213 0x7fc04d811b8016) (w 0xe241c2840a8253 0x5a60af800a828b 0x63e2768deb0015 0x2a0c8c5530015)) (q (w 0x14f480441a5834a 0x31406486808357 0x6ee37c8fdc8373 0x6f647880411205) (w 0x7062978fb90a65 0x3cf20f3c9571159 0x2bc3c081b90df2 0x254a057c00109a6)))))) (q (q (q (q (q (w 0x29aa107c9c312da 0x182c32d42178c02 0x8862c385510a02 0x1fda112c55100b1) (w 0x1bdc35a869f0e1e 0x161c0c0852912be 0x894450800b00a6 0x237461940538036)) (q (w 0x38c06e8f9500c2 0x2a112c6b513aa 0x181454c425f8302 0x155c029865d04d3) (w 0x77473b42758016 0x1d4457d86f9131a 0x9ee11887550e96 0x25ac06480c510c2))) (q (q (w 0xeec7b1890305c2 0x204c25484a118ce 0x23e415182970542 0x237c00188f71172) (w 0x60414a827508e6 0x321c47a428d8016 0x9a2146c295051a 0x62c83342698aae)) (q (w 0xa3e1d683a71e0e 0x27e427f83250765 0x237c4798a990c0e 0x4142508c668567) (w 0x342414782b31026 0x155c029858704d2 0x40a2082c28d0016 0x144437b86af142e)))) (q (q (q (w 0x319c1dd818112be 0x2c47c84a90942 0x41447a828d11be 0xcd4443426988e6) (w 0x2f84147cc6f0666 0xbfa159c2e10766 0x115466b42b99a52 0x204c15989030583)) (q (w 0x22e447c847304d2 0x14c479800b0aae 0x237c08288f5051a 0xacc6c5890284d3) (w 0x20f445c88f9090a 0xa3402988f311be 0x14e134810511ea 0x323448189f90cc9))) (q (q (w 0x9a40298813107a 0x14c40982cd1966 0x2b7c146826904ea 0x4161448cc080a7) (w 0x257c19284fb0ded 0x237c29482698a0e 0x1642aa859502be 0x36f423989f30016)) (q (w 0x18dc69d883d05ee 0x2f4c677846282bf 0x1e0414b8afb11be 0x57c4798abb1056) (w 0x36f40d8823108e6 0x23e469d82f713e6 0xc47b883d1172 0x3db431b805311fa))))) (q (q (q (q (w 0x57e005818115be 0xa0a13acd390cd9 0xc47b88b911f2 0x57c481805311fa) (w 0x3ca144cadf04be 0x240c14488f30036 0x23dc02988fd02be 0x23fc029c25f0006)) (q (w 0x57e2a6800a81e7 0x15720b0c1610015 0xa263108cb90f56 0x2a0aec15d0015) (w 0x5f4005428d8aaa 0x58e0b1800a82fb 0x3a7a0bdc17b0015 0xaf44dc84750902))) (q (q (w 0x346420942b38a8a 0x2a15ecb7307b2 0x153c3bb421b8436 0x88e11181d0858b) (w 0xc262bc84871321 0x24a2185cd8f1305 0x263421f430d8a7e 0xc6e1bb84be861f)) (q (w 0x2a194c5531391 0x9bc46a4195832a 0xcea19cc00b04df 0x215c3b985510eae) (w 0x9f218ec33d063a 0x155c005427d8f5e 0x2b921b4cb11067b 0x237413d81f50902)))) (q (q (q (w 0x2f3c4b58297018a 0x20bc02a82e11966 0xcb4118817902a6 0x12a416841f58a7a) (w 0xe342c688590cb2 0x7d442f86371906 0x2a4c0c087850e8a 0xc30e81c90f06)) (q (w 0xc8c38a877310ae 0x6b40a681a10626 0x1d9c18e8e0f0e86 0x10441c414d8016) (w 0x9bc3b3814d0efe 0xcb449c414d8016 0x1abc23989388303 0x377c19680dd1aae))) (q (q (w 0x1ec190831f0a7a 0xe2c80787c30c3a 0x5341c383830ece 0xca421041a18e8a) (w 0x7260678746835b 0x1f0c0d681a10e85 0xe2c18e83230ee6 0x5341c383830ece)) (q (w 0x5c0a641a184be 0x6b6310855c829b 0x8b203bc62100ed 0x4cc1fa41f58806) (w 0x9be0018d9a845b 0x225a13dceaf09e9 0x158455642d18b72 0xc762d78bbc8627)))))))) (q (q (q (q (q (q (q (w 0xa218fc2e10fa9 0x16ac0bf4029802e 0x70630f81c082ff 0x852144c2ed0511) (w 0x214c17a42158262 0xbd632b856485db 0xbc2190c60506f1 0x87400542f18632)) (q (w 0x87e10f800a843b 0x2a113c2270015 0x8ac00542298452 0x84e109800a8457) (w 0x2a108c2110015 0x19c0054187830e 0x196032800a80cf 0x2a0c9c1930015))) (q (q (w 0x62c005416582ca 0x2e0c6800a8317 0x23520c6c53d0889 0x58c28141a18342) (w 0x391a191c1910633 0x270c19681ab02aa 0x15b40e4415592b2 0x35443c241c98342)) (q (w 0x23543b9833d0392 0xca61528b5a8393 0x1f020e4c1c90e89 0xce43a3436f99ee) (w 0x7243bf81a106a6 0x3fca0d0c8d504be 0x4e45df43399822 0x6521bcc0710456)))) (q (q (q (w 0x7aa1bec21f02d2 0x170c33d41eb8556 0x416434642f785ee 0xe1616f8c8a8707) (w 0x1af4074836508bd 0x1e053803f000e 0x66426583e500d9 0xe7444e80071936)) (q (w 0x1bdc50b8d61152a 0x1a04343895f0d42 0x144435780e3007e 0x257a003c0a71b0e) (w 0x1e0038101134e 0x7c122860113bd 0x359a00fc0210046 0x3fc36189dd136e))) (q (q (w 0x1abc071801f000e 0x12e433940078a22 0x29fc78c81df2052 0x259c4c689dd136e) (w 0x7e17386c10d86 0xab44ee8ae512e1 0x326c2d88672807f 0x4066b0839d206a)) (q (w 0x5d40ca815f1251 0x2bec53f822902e6 0xfc3f181010eaa 0x1a1c071805b02a2) (w 0x22bc3468e4b05ce 0x285c080403f8546 0x66637786f7131a 0x287459e839d1701))))) (q (q (q (q (w 0x92c347803f127e 0x1a3472582e70332 0x1fa4080403f8d0e 0x40637e8afb1386) (w 0x66600180cf114d 0x5d40cc8bcf007d 0x8c4151810114fe 0xa7415686db05ce)) (q (w 0x29fc0ef8672807f 0x1d543a58afb131a 0xdec1bb8465206a 0x7c01f80fd01d2) (w 0xab436d82e70d76 0x244265401f853a 0xfe3518c9b00da 0x3f401f839709a5))) (q (q (w 0x1d544e186c70eee 0x7c2fc827f084e 0x7e35d82ad01c6 0x17e40ef8c9b0ce5) (w 0x2a5453f89710666 0x259c4c6824b1ac2 0x1abc3568a091386 0x1b6c36482e7003e)) (q (w 0x32411888dd0372 0x7e156829d018a 0xfe49980031245 0x8c460c8a0f19f5) (w 0x7e00f800680db 0x17e44c687811875 0x1ab435b82ad1ad2 0x28344b58a6b0666)))) (q (q (q (w 0x1b400f8d5701ba 0x20c29340918462 0x134425c8bf281d3 0x84c0d740fd89a6) (w 0x290c52c4101843e 0x916229884e83bf 0x9fe3fe8f4d16e1 0x1efa14ec5a50bad)) (q (w 0xf0c726823108c2 0x2dd428d851903b6 0x26343c985a31c8a 0x9320edc647053e) (w 0x15c42768e311cb6 0x18b4604864d123a 0x29ec0b48c72849b 0x2a43df42ad8b26))) (q (q (w 0x312c57b40a98f26 0xdde1558d5a86cb 0x371a1bdcf771c3d 0x91c274853d0856) (w 0x5a41528231120a 0x6820aec15102ba 0x49c07580ed010e 0x54411040878246)) (q (w 0x9241258911052a 0x3352110c231050a 0x16bc4f4424780ca 0x32445e242e385c6) (w 0xe2e1e7900a8713 0xd1a1c6c6211791 0x216432c83b7074e 0x5321a3c6370b1a)))))) (q (q (q (q (q (w 0x11220a6c00d0026 0x33cc697439188b2 0xe5627481ab1e16 0xe5e0af817b1ea1) (w 0x3c00a80190341 0x56251849d001f 0x13fc6ca81470285 0x3424143860b0202)) (q (w 0x161c322814d13fa 0x6c44f40198322 0x51e08085f08287 0x3652143c177133d) (w 0x58c17a839d9ed6 0x536322814d0322 0x6442c5821f0be9 0x6440b18506875b))) (q (q (w 0x6bc0b489d08773 0x19ec31f89310b86 0x13b442986790f56 0xf5e09d8dfa87a7) (w 0x3a1ecc13b14f9 0xb446f043db87f2 0x13b40af85b902f6 0x742168c22907b2)) (q (w 0xf660b48073043a 0xfd62ca81690a01 0xdfa206c9c706fd 0x6d475e441d9cea) (w 0x8bc0b082568843 0x35413084370342 0x111a0b0c23d0186 0x19ec3068d9f1a02)))) (q (q (q (w 0x682211c6210cf2 0xb3c05e442b9b3e 0x157c05e44319416 0x20449844378322) (w 0x20666c80a300ea 0x20420083fb1261 0x18343be8df88887 0x11163108fbb024e)) (q (w 0x52223c5fd1a29 0x3a22ac97b18a6 0x3a22dca770b1a 0xfe43f9445f810a) (w 0x6440b183a5001e 0x118e00a897a88c3 0x3faa22ac62108a9 0x108a232c2d91ba6))) (q (q (w 0x18fc10d442385e6 0x86e17986790622 0x24c2238c58b1c39 0x16541ec449d816e) (w 0x127e1998da687b3 0x10e23d86490085 0xf52250ce490a0d 0x2c7443f43d58c6e)) (q (w 0x128e24189c312da 0x3aec0e883a9080d 0x2fa0e8c073014a 0x44c033863d01e2) (w 0x1004039809b1262 0xbcc1e9409b8e82 0x3c62768e31203e 0x320c1a384eb001d))))) (q (q (q (q (w 0x1cc10e80a4868f 0xc9410743d38256 0x83e28083190ae2 0x5f403280d51db1) (w 0x61c230417d86aa 0x6ba0c3cf3f1c7e 0x394c272440783a2 0x12a62e58ace894b)) (q (w 0x41e3b98459020d 0x29ca0b3c2c902cd 0x417423142c98476 0x194a257c6212022) (w 0x120c4b68db90736 0x132e14a86968737 0x192a26ac29f1815 0x16f41db44d78626))) (q (q (w 0xd1e3109051068e 0x13960008d230d19 0x13ca275c0631d0d 0x2141e889f3043a) (w 0x214c6cc86790cea 0x194033877289e7 0x58c0c8819489f3 0x3400981a089f7)) (q (w 0x232c1ac400d802e 0x270406e40138efa 0xd661dd800e802f 0x23c20d2c00d0349) (w 0x117c05144fd9e4a 0x3a22fc12b136a 0x8ac4da845f07fa 0x159c2b18ec888bf)))) (q (q (q (w 0x88c01985068a2b 0x3652019c58b02d2 0x3bac12542238a4a 0x8cc02845198492) (w 0x12e42d485b680a3 0x147639588c48a37 0x8e2292c4b914e9 0x1adc3cb80e306c2)) (q (w 0xf7c3f487e31406 0x265c30489f70ce2 0x8e602880970542 0x18244fb83e30819) (w 0x25e02880971496 0x1b6c1a18bc51a7d 0x25ac101840d018a 0x24ec4968e53109a))) (q (q (w 0x14414a82a11342 0xc11883ef156a 0x139474d8d2886c3 0x18439086b70df2) (w 0x1344635878100ba 0x1bbc12e8d1e8a4f 0x976118895f141a 0x2fc35b801d09c9)) (q (w 0x43c70b80eb0f7a 0xa5417e8f010226 0x4ac498807504ba 0x24b440086d914ee) (w 0x362c1dd83c91a82 0x10bc2938b670786 0xb7c001823107de 0x24ea12ec00d06c2))))))) (q (q (q (q (q (q (w 0xd8416c825d17b6 0x1adc2728cbc84bb 0x1e0402e80610e42 0xd861f784d118d6) (w 0x4a401a8083080d 0x3ac07681a109f2 0x7fc089810f048e 0xf243e1884d00ea)) (q (w 0x4ac1b08b670776 0xa5415987fd14ee 0x8c4262842f156a 0x1204000825d1266) (w 0x44e006847308ea 0x30c46e801d1c55 0xbf412386db141a 0xb7c11881ff040e))) (q (q (w 0x1392094c00d05b6 0x147c0718f0100c2 0x1ef439086b7060e 0x1d409581291c2e) (w 0xf246a087c30ffa 0x2d9c1e18a770776 0x116408982df0a4e 0x11cc217825d1266)) (q (w 0x42408475098a 0x346c5411387de 0x1cc4f980868253 0x2132043c00d00e2) (w 0x81e2068a030b56 0x97676389fb0a29 0x146c0288eb3040d 0x44c12e82e10002)))) (q (q (q (w 0x33ba089c48108ea 0x3c04103cf7112d2 0x32cc25c8c9717e6 0x8c424084750472) (w 0x4a44a1823985c2 0x24bc49f8003124e 0x44e00084730226 0x237450489c302dd)) (q (w 0x32f459783850e32 0x1c1c39d840d1406 0xa84028848108ea 0x237212ec231156a) (w 0x270c07180dd02de 0x1ef43d986b70df2 0xa8417e86db0bca 0x16120b7c2db05be))) (q (q (w 0x38c011802102f2 0x1ad43468e990bba 0x1bdc06280c90f6e 0x257c50681df0dea) (w 0xb6c16f823102de 0x1be44c685d28043 0x3d043c087750ae2 0x168c25c83e309a2)) (q (w 0x97425c80968047 0x25e170848108ea 0xa444fb83e51fe5 0x5be17084b90c12) (w 0x976641845b1309 0xa8450583591405 0x1be474d42b3852a 0x4ac22f42fd8e42))))) (q (q (q (q (w 0x2c21acc05b060f 0x18e415985150fba 0x14414a8c870cba 0x3464681d3156a) (w 0xace7e882b28163 0x74c0288cb3052a 0xd8600682e1191a 0x74c14a82970565)) (q (w 0x2c2159c00d191a 0x2002058c23105c2 0x1ad434f80e306b2 0xacc12486f714ee) (w 0x8c4058893b0567 0x31aa058c00104ba 0x1b6c64b83df178a 0xe161508f011406))) (q (q (w 0x2f14359834d1351 0x1cec7968f710e4a 0x120423a8bf30dba 0xd3425c81a8869b) (w 0x120423a8239070a 0x3140288231156a 0x6a6170896b0192 0x4d211cc3350515)) (q (w 0x19c44fb87e903aa 0x4d617084b90b62 0x234c499842f0351 0x11d424081130162) (w 0x10c43e1428b88e6 0xa2c4a38c8314ee 0x11d424081130162 0x1ff2058c00d08e6)))) (q (q (q (w 0x44e34f80e306b2 0xc940a881911e09 0x391c466824f123a 0xf7c07e424f9412) (w 0x1e0474d8a030dc2 0x1ad435b8a090e3e 0xb7453b81130d5e 0x1c6207ec8d31266)) (q (w 0x35b2089c303049e 0x13440318781041a 0x325c1ef86e718d6 0xa847808a030d32) (w 0x174407e80510226 0x182207ec8d31266 0x44e25c83df0b5a 0x97449d82310565))) (q (q (w 0x1e341ca424f8002 0x233437a872d0f2a 0x24a2145c32d0492 0x14f454081c50b72) (w 0x24743e1858d1416 0x188446d8c8314ee 0x31ca0e2c00d0a72 0x18ac48e8d1d0b0e)) (q (w 0x74c5408dd50a7a 0x1542a142b3801a 0x2fcc383868f0f3e 0x31406481350566) (w 0x251c170896b01fa 0x120423a8231038a 0x2c42e888d31266 0xab43e140fd88e6)))))) (q (q (q (q (q (w 0x407c31b8a771bea 0x11cc4a3800d09da 0x2c41868a310a72 0x32ca0e2c0fd127e) (w 0x24cc2928bf31cea 0xb8449f83ef11a6 0x3bda0e2c0fd038a 0x74c0e242ad801a)) (q (w 0x2c42398a31055a 0x306446e40fd81fa 0x8c435b86f901ba 0x14f46438916838b) (w 0xd84659803f052a 0x16fc7f2800e855b 0xace2fa85ef0c16 0x93e00082ad049d))) (q (q (w 0x24b2156c1291285 0xc15681290a7e 0x2fcc1038a02855b 0x249c4cb816f040f) (w 0xc2408475125e 0x14fc491809682df 0xa8414b816f0006 0x11cc11882ad1966)) (q (w 0x2c407e824f0002 0x2c623984750902 0x3a1207ec00d0bbd 0x33bc5e98f1f09d6) (w 0x1be456a89d5060a 0x1e443c7872115f6 0x2a820b7c2311862 0x4d43b484d11cea)))) (q (q (q (w 0x3e7424d84b907be 0xa5c7f9413585c2 0xc0c1828d070542 0x1fa43f3872113aa) (w 0x31aa127c4b31402 0xab63fe8f4d07e2 0x17bc4ce853d02dd 0xe7c53b800f0b7e)) (q (w 0x93c09a838f0732 0x10e447888e705c2 0x74c109800104ba 0x11cc2e8833d191a) (w 0x3ebc05880f90c8a 0x362c4784135801a 0xa0a127c00d02df 0x23ac21c88b511ce))) (q (q (w 0x3ebc09a8473049e 0x75c26840b18162 0x89438f413587de 0x234c49981bf837e) (w 0x207c07e89470546 0x2f142068e7c81fb 0x75e39d82350466 0x3fb435280a701f5)) (q (w 0x1b1c17e819701ba 0x17403087210d6e 0x397c2688c6b0f02 0x3f2053c3ef0546) (w 0x205a07dc0b108e6 0x6a414a853d190e 0x206409484fd1966 0x11cc21784851036))))) (q (q (q (q (w 0x6fc47840fd8006 0x204447382a30252 0x3f6239800101fa 0x203440d80971039) (w 0x3f409484fd090a 0x3a640b8409788e6 0x1c744c687b71d12 0xfbc0538a870e2e)) (q (w 0x23ac29f84790912 0x204421c88e7116a 0x4a427e80971752 0xc058847301fa) (w 0xa3427f409781f6 0x13a4192857111c6 0x30b466d829d09ce 0x1e743de84d116ce))) (q (q (w 0x22d447387350f02 0x10bc49e853f07de 0x23ac21c8477090e 0x10e47288faf0906) (w 0x77a053c48311d6 0x2c61188a0d08d6 0x84426814b12d5 0x54c05882971ca6)) (q (w 0x247c33e805502f2 0x14fc1f7893711ae 0x82058c2310db2 0xfbc55a81df1a22) (w 0x2b8207dc2310a7e 0x129436d87bd178a 0x21344b58203018a 0xa8414b8e530042)))) (q (q (q (w 0x235c05884f101f6 0x24ac29f83ef126e 0x120423a89410006 0x25c7d780a711de) (w 0x238c04f8b888043 0x17d42018fe52006 0x182c1ef83430b22 0x19e450186db001e)) (q (w 0xb7c16d8d7f0b4e 0x8c445a88e705b2 0x3f94471409f8362 0x164404f85f50a7a) (w 0x169c33c800f0c16 0x87c55b82d91afe 0x121c19e861d017a 0x3424188f108ee))) (q (q (w 0x120c7d780210872 0x14f4738409f84e2 0x3f9448f867d09d2 0xd0c2c185910bea) (w 0x1e84305800f07be 0x35fc33c85a71406 0x174416c82df0222 0xc495893711ae)) (q (w 0xd0c73840a78362 0x1e8c39d858307be 0x19f4274805511ba 0x8c449b88d7123e) (w 0x5a410c85068163 0x25aa07dc21f0b16 0x247c29e80b1014e 0x174414a829701f6))))))))) (q (q (q (q (q (q (q (q (w 0x23bc001892b067a 0xae2053c21f0362 0x38c03084eb0d1a 0x259c35a871919de) (w 0x1bbc37b8a09018a 0x6c4053895f141a 0x187411886d9017a 0xc495893711ae)) (q (w 0x23bc24084751292 0x81a053c00d0ba2 0x32cc08980510542 0x11d4240823105c2) (w 0x24ac49b88d711de 0x8404f80a70006 0x682010c0971f5e 0x3f64483405181d6))) (q (q (w 0xcf46a888e0812f 0x2ea41bd83b4813f 0xa34471816f11d6 0x114c1d086290fea) (w 0x3430e800311c2 0x27e0108473013e 0x55c00783ff1b61 0x29e4708453048a)) (q (w 0x136c587832104dd 0x394447880b1827a 0x10e447588e108a6 0x27c4e580a70006) (w 0x1fe204fc02108e6 0x282c3e482950112 0x1a7c29e90048113 0xff42c387f9120a)))) (q (q (q (w 0x3c2df85f30bde 0xcf41098a770112 0x340018097191a 0x2f0c1b240898166) (w 0xf62053c2e112ce 0x3b640e440fd859e 0xeac0518071079e 0x49c07584f91106)) (q (w 0x20c108812b0242 0x4f60b281948223 0x34c06a84f90342 0x52e14682110222) (w 0x21403880ad017d 0x164c076800f021e 0x2a045d28c73035e 0x5cc53b812b0296))) (q (q (w 0xbe43fc80fd0a62 0x24342d189050a7e 0xc04b84730112 0x2f4c34640ad801a) (w 0x1bbc3f4831715f6 0x7ec1488a0702ee 0x8c41708531014e 0x126205fc53b09d2)) (q (w 0x1e1c18b849f0e4e 0x29c0bb81750dde 0x3b629d84e90a62 0x13e40d0803503a1) (w 0x3604087824701d6 0x874167819f0256 0x68201ac00d00e6 0x34c06a84f9148a))))) (q (q (q (q (w 0x31cc10880830222 0x14c429581730ae2 0x1fe4095803505c2 0x168c056853b05f2) (w 0x22f44848003012e 0x342398089121a 0xd40948912806b 0x3f5c010809f08e6)) (q (w 0xb8418786ee806b 0x22f4484842f050a 0x272c246847b1396 0x7240618c8e8113) (w 0x65402d806701be 0x241c30e804b02ba 0xa1437b86b50006 0x4ac03982470306))) (q (q (w 0x12e10f833d0006 0x1ad4025869f0ff1 0x2f477a82850dee 0x24340448913001a) (w 0xf84726404b9396 0x1ce2d182d7158a 0xc4838e511395 0x2c0c5844e8113)) (q (w 0x15c428084ff02ca 0x13cc305862b0072 0x2e146812b0006 0x1fe430e8a4f120a) (w 0xa14504871907d6 0xa942e880891226 0x27c01a804b1396 0x31ec18140358042)))) (q (q (q (w 0xfec200800e8097 0x27e2298d908113 0x2b622980030161 0xd6239809f0069) (w 0x4a447881851021 0x4194478409f9396 0x3c1ff84da8163 0x114c088c24502ae)) (q (w 0x52c05680b08297 0x27e04f88e11022 0x272c0948cb31225 0x11cc40a84910546) (w 0x114c08880ac8163 0xa8c118828a815b 0x207448d847d091e 0x3b20a5c001124e))) (q (q (w 0x206c40b80bf08ba 0x52c0c280011032 0x2374679873a817f 0x7ec506872d0f2a) (w 0xa8c11884e90302 0x2484407847d091e 0x2fc411892d1276 0xda429c828d0002)) (q (w 0x187400189cb0c52 0x11cc05880ad08a6 0x2cc728881c817f 0x2fc24888191046) (w 0x11cc04f80b1015a 0x8601a80030042 0x4bc2618f35001d 0x5945d98194806b)))))) (q (q (q (q (q (w 0x1a7c5868bb6813f 0x2fe03881a08163 0x13e409c8ebb0886 0x29403a800e81db) (w 0x13e409c8f5701da 0x860108fae80eb 0x22c2076c3f1160d 0x52e44f88a30906)) (q (w 0x161c159415d819e 0x1adc28f416f9a12 0x6ac3018791113a 0x18d400785710776) (w 0xa547678a0b0cc2 0x13a411c828b02f2 0x5bc55288a50a7a 0xcf4109823114ee))) (q (q (w 0x12144058c8d03a6 0x226c45384750902 0x11cc451889f1152 0x342e886450006) (w 0x840ae8021019e 0x2fcc13c885c82e3 0x11d432284730046 0x14fc1f785a30902)) (q (w 0x226c45484f10047 0x202c00188a7115a 0x340a0bcc8a3090a 0xd2403087771386) (w 0x4d452e84d10686 0x340a09ac53f07de 0x71411c86d90eaa 0x4d425c8c9b0462)))) (q (q (q (w 0x14fc240889b1152 0x2a944528003114e 0x227c45188ad02f2 0x5e61088f12826b) (w 0x840b880cf0269 0x5c62d18274826b 0x4d406780210295 0xb9c37c8518826b)) (q (w 0x8c426886090f02 0x82c04783728297 0x1b941f08343079a 0x168c039868b1406) (w 0x3a543f18a5b0fca 0x418c3e940738a7e 0x1ca047c57b16ca 0x1fa437c808f00ae))) (q (q (w 0x14fc31685a31d2a 0x22ca02bc62d1baa 0x11cc067800d1b16 0x4d4010815d0042) (w 0x23e06788a280e7 0x4d609682ef0621 0x747b88b431e31 0x325c1b68bf30d9a)) (q (w 0x57600684810972 0x16a43c082d317e5 0x24a40ae814b09a2 0x234c49980210046) (w 0x13c4242881f0c8a 0x23b422c893f07de 0x339a011c073121e 0xcb45988d030692))))) (q (q (q (q (w 0x24fc4998a3100aa 0x71439a8755123a 0x131c25c8c9b0e46 0x12044698933085e) (w 0x1cea0aec231123a 0x13442d48781038a 0x24cc0ae83ef0296 0x120423a864511a6)) (q (w 0x243c49f8021090a 0x1cc01188ed123a 0xb1c09a80da8047 0x11cc0118229001a) (w 0x243c4768485103e 0x8e0108073115e 0x8c06dcbe9128d 0x8e0398021115e))) (q (q (w 0x253a09ac48311d9 0x26345b28467047e 0x18b43bb877512da 0x8c09a894482bb) (w 0x35a2011c073121e 0x1ce630896b055e 0x8c402a813591ba 0x4dc7bf41818e76)) (q (w 0x188c5ef41378586 0x16c0fa8f4c8317 0x207c24888ec8353 0x84457801b128a) (w 0x2a3c13f41c58046 0x257c07481c98dea 0xc414a82b7106a 0x1b2c78c40e9801a)))) (q (q (q (w 0x1ef436d86f903a3 0xe42ee829f055e 0x3d5c0e441d38c5a 0x15c4324807912be) (w 0x3bc7a5833703a6 0x26ac1dd834301d2 0x11cc2d18dd500ae 0x18b44698933098a)) (q (w 0x123423d813b127e 0x13c4457801b128a 0x1d8a03cc01d0012 0x123423d83bb026a) (w 0xabc83781d2826b 0x15c401c8045053e 0x3a407783370a0e 0x38c409a8f11067e))) (q (q (w 0x1e4494862309da 0x11cc217801d02ca 0x24fc31688d31266 0x22bc09d801b128a) (w 0x251c27888ed0042 0x4843be84508073 0x106c22680ef0c0a 0xcbc52d8ea6808b)) (q (w 0x1e62ee81d30f6a 0x328413f808d0c2d 0x1bd44c68a8f0f6e 0x1e4324895f0dde) (w 0x375402b89ab0686 0x18b446989330b46 0x2592074c48d08f6 0x22a0e4c4ed0702))))))) (q (q (q (q (q (q (w 0x68407589e5026e 0x3ae0e48f1106aa 0x24a431184ed1c62 0x10bc01c8c0f01d2) (w 0x6c4a284c508e6 0x84457813b127e 0x344a384f111da 0x48c00e80508073)) (q (w 0x1cc0be80c311ba 0x26ac08e80571252 0xfcc1f087fd0ec6 0x11cc217803907ba) (w 0x24fc4698933098a 0x23b4246847b0276 0x22bc00d8945128e 0x78a01cc00d0042))) (q (q (w 0x1460a2840b066e 0x19c0778215021d 0x4ec0288f5700e2 0x4d4237800d02ca) (w 0x23b44a288d31266 0x22bc00d8539128e 0x7401c84730042 0x14460780ea80a3)) (q (w 0x11cc186862309da 0x22bc09d893f0036 0x71401c85390042 0x60201cc00d0046) (w 0x28c41968beb078a 0x15cc47688d31266 0x123423d893f123a 0x22bc00d894511da)))) (q (q (q (w 0x8c4a380390042 0x14619781ce8073 0x102c19b83a90811 0x26ec179860b1b5e) (w 0x303c2224073835a 0x6b47ab82f300e6 0x1ce310813b01e2 0xa2408f82c30135)) (q (w 0xfec0d687ab1be2 0x1ff419f82271eae 0xec43968bb706d6 0x1cc48e8a31065a) (w 0x4ec23783dd11da 0x25142398039038a 0x8c01088af0036 0x12fa01cc00d127e))) (q (q (w 0x16ac83740738686 0x303c027809e8137 0x1140a081250c16 0x4ec11480ef089a) (w 0x6441eb87c30836 0xcc1754045801a 0x64402282d1106a 0x5545be4045801a)) (q (w 0x303a027c32d0a7a 0x62c2cf808b0062 0x2474027892902be 0x1f0c20d80ef008a) (w 0xf741fc8f4d11da 0x4ec1eb846f1db6 0x6c4a28473038a 0xe401088af0046))))) (q (q (q (q (w 0xe340e24031801a 0xe401088af0062 0xe60678031801a 0xa3426d83211b25) (w 0x12444e589c50c52 0xc262880b113e 0x11623984530c3a 0x114c2628fa31395)) (q (w 0x8c0188039008a 0x2a4377404f8042 0x19247f2824909ce 0xeec1f08079001e) (w 0x375409789ab09ba 0x13c4146823100ae 0x114c30e84c5085e 0x229c2d1889b1152))) (q (q (w 0x2b4459862d0006 0x11cc44f848d08f6 0x30a441b889280af 0x33441e280050f2a) (w 0x2a94274857317d6 0x55c7c18057114a 0x22b42d1889b1152 0x22cc3168003114e)) (q (w 0x227c246847b015a 0xe4022804f08e6 0x44401180310042 0x11cc011803108a6) (w 0x1adc00f80dc800b 0x29aa010c7812036 0x1b4048801f0822 0x23b40108aba803f)))) (q (q (q (w 0x234c499800501b6 0x8e487881f127e 0x1401186f11289 0x8e40f890f127e) (w 0x345472985e71405 0x18c42bd87930f6e 0x1dd43bd85f70c5e 0x2aec6a38a6f153a)) (q (w 0xc6469893307de 0x303c03880671f9d 0x89c0968085024e 0x270c6158f3c8073) (w 0x12e406481b90df2 0x2dac3c087772036 0xb2022c4d30296 0x1e043bb85a9064e))) (q (q (w 0xb655d8045142a 0x23b449f83ef11a6 0xbec01180f90c8a 0x36c0028933121e) (w 0x39144c784d48047 0x406c05740459406 0x23b41f78abd1576 0x8c4a2893f000a)) (q (w 0x6447104023921e 0x7c269891d07ba 0x1449988d30042 0xcbc03088c2803f) (w 0x8a400f88ec8043 0x3d3200fc0db103e 0xbcc07281230262 0x1ad436280e301fe)))))) (q (q (q (q (q (w 0x28344a386f70186 0x2514158844b1abe 0x8c440f8005003e 0xe4200fc023121e) (w 0x25ac2c780c30716 0xc443e182d905d6 0xb1c114812d14ee 0x3400f8023104a)) (q (w 0x15e51f895e809f 0x325c46e901b1be5 0x1b7c36d8be112d6 0x18b402b829f055e) (w 0x3d341f8869480db 0x3afc6ab40798ffa 0x31d4061801d1116 0x1401c80130892))) (q (q (w 0x1b403c82d9025a 0x1b6c47686cb11a6 0xa7c4948dd5055e 0x24cc002862d00ae) (w 0x1164006838d128e 0x25144878023003e 0x15dc0524013809e 0x232403880670186)) (q (w 0x34311800f06da 0x25b408484d68073 0x22fc35786ad065a 0xe41c781a901c6) (w 0x8a42e888ed08b2 0x15c157829f025a 0x251c03c8c5b0c5a 0x13c4a2801f071a)))) (q (q (q (w 0x4c0118005121e 0xabc36d4013801a 0xf9c64d401f853e 0x7c5368a6f0047) (w 0x8c46ea86d90d0e 0x1842ec40398c5a 0xbf4071851f018a 0x1adc39083ef16d6)) (q (w 0x9ca027cabb0f02 0xf9c20e40138026 0x29e426984c903aa 0x1e045488a010606) (w 0x1adc4b3898d0e3e 0x1b617086ad0d6a 0x1c7c64d89d50b69 0x32ec1818aa311ba))) (q (q (w 0x1c821407985c2 0x18b402b40078a22 0x343c40f408b928e 0x23b4009801b128a) (w 0x7c19781d08123 0x28244e18109085a 0x18b402b86af0d5a 0xcbc4a68050813f)) (q (w 0x10b4197838280a3 0x1bdc0848a170dbe 0x2d3c13340a58dde 0x147c05280dd018a) (w 0xabc136809f015b 0x25143168057053e 0x234c00988af0036 0x2be47680051266))))) (q (q (q (q (w 0x109c32585fd03b5 0x1abc35689c312da 0x36e35b835f0c5a 0x2be49f80af128d) (w 0x188437982950435 0x251400288ed015e 0x22bc048813b0036 0x6ba048c00d0026)) (q (w 0x3417540af801a 0x3a60068a8081cb 0xeda075c00d056d 0x345e640f1801a) (w 0x43e006838681ff 0x105a088c00d0825 0x34165411d801a 0x48e00689f2823f))) (q (q (w 0xbd205ec00d0179 0x341294125801a 0x4c6006813e824f 0xe3209ac00d0579) (w 0x3422a4137801a 0x4060068100827f 0x51a0a0c00d086d 0x342314145801a)) (q (w 0x52e00684ae828f 0x10ca006c00d068d 0x8c400988af0036 0x3064343801e82cb) (w 0x1be40848bd30a3e 0x1d543a58afb0d6e 0x1bcc118832d085a 0xcc07241098c5a)))) (q (q (q (w 0x24cc084891d0322 0x23b4379829511a6 0x4dc4a3403385b2 0x1bcc14a83110066) (w 0x140b2813b11da 0x8a4009801b128a 0x4e7d788af0122 0x30c2019c1bb0ea9)) (q (w 0x1e343bb83e71d6a 0x1d444e18a1508d2 0x2b94196853d02a6 0x26bc264409181ee) (w 0x44c14340e59c0a 0x331a084c2e11522 0xc9c3bd84b90966 0x2cf42698105065a))) (q (q (w 0x22b440583ef0b46 0x227c4598f83114e 0x10bc067889b04a2 0xb2082c6450006) (w 0x226c07c864507de 0x33c44f88ad1152 0x411c229808f020a 0x40d45438d2c805b)) (q (w 0x270c4c68515084e 0x1ddc3ba87210d6e 0x285426983270f02 0x23aa082c3ef0a3a) (w 0x239445a88e70506 0x41209bc0130006 0x270c08441058006 0x134c3c0877715f6)))))))) (q (q (q (q (q (w 0x3dc45e7837e8213 0xf7c09dc2e100da 0x24bc0b2c10907ce 0x4dc0828927119e) (w 0x4de0098003000a 0x1be45e98b8519e1 0x71a0c5c23115f6 0x5d40c587550a0a)) (q (w 0xb842988eb302ee 0x14fc4708909117a 0x6a62298003120e 0x8c475981dd0131) (w 0x1be44c68b851d92 0x1d543a5875115f6 0x14421683e907c2 0x242445e81a9065e))) (q (q (w 0xc48385a30a7e 0x4dc486845311c2 0x2660098453000a 0xc9c21384472069) (w 0x285435b89c30f26 0xfbc3c087770eea 0x24ec4a188f11576 0xb404c892d1226)) (q (w 0x4c2298003000a 0x2661588292805b 0x12cc6b48dd50089 0x264412a80e50af6) (w 0x14fc1f7862d0612 0x22d447388eb11de 0x147c052404591ca 0x1a6c14f81379e32)))) (q (q (q (w 0x15ec64b86cd02b6 0xc244c880db0ac2 0x1a0c0d3862d04aa 0xfbc0cc853f00a2) (w 0xc02283ef0a3a 0x11600980050092 0xfbc152862d14dd 0x1144ab810511de)) (q (w 0x1160168013000a 0x4dc6ea86cb003d 0x23a028c29f0c5a 0x11447089110ea6) (w 0xb40098453000a 0x244c5cd88f0808b 0x4c229802d008a 0x33c027889e805b))) (q (q (w 0x23ac022c8e7116a 0x1b340ad824a820b 0x109c1c184210c02 0x1be44e185110f6e) (w 0x1ddc3bd805d06ce 0xc54196832f0f02 0xfbc50a8abb0d2a 0x56e3c681aa826f)) (q (w 0x4c00281370209 0x1d440ad891a8353 0xbb44cf85710b2a 0x48c66281270776) (w 0x8c436c8bdb2022 0x24bc00189270c3a 0x41600281a9020a 0x56e016801308a6))))) (q (q (q (w 0x56c0d480cf03cd 0x1654176415b8026 0x18745ed8123024e 0x15c434489ec8353) (w 0x1d4437c878d0356 0x2414196842d0eaa 0x238400189070352 0x1d4c12841a988a6)) (q (w 0x23840d48911019e 0x114c002842f02b6 0x4a016c02d0026 0x2314027415b819e) (w 0x229c0018923124e 0x14022404f8006 0x11600281370026 0x24bc456816511d5))) (q (q (w 0x13c0228943119e 0x13e002801302b6 0x4a09bc28d0c51 0x41602784c5020a) (w 0x24520adc0030845 0x79a0d4c53f0a82 0x13c082804502b6 0x1dda022c013005a)) (q (w 0x13e15284d30d26 0x4da082cd53021d 0x61440c410f8c3a 0x229c4838fd9125a) (w 0xadc0cf0006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,2040039),(2,14429167669),(3,2576128492271936353866155808956445),(5,42374193294774546041644316536311611445),(6,9408979020804116897844),(7,14631420108),(9,16644759605),(10,139103322218702),(11,6491064353746599759747277153083398),(12,1139543212245655772),(13,16980385985),(15,14610384314609596538926),(16,53332018438149),(17,119688342092277903713247298),(18,138555177050236),(19,15827612679809471152133),(20,9408560139853779574836),(21,102769025321356900939997262),(22,131955959717941),(24,614056042586844165162639523900),(25,187471095046173),(26,1085491220020150429),(27,1044961022799282325),(28,21104029996760417688589343221035974660),(29,1581108),(30,311998672742880389963834630166),(31,876646),(32,16979255381),(33,4103507276490550193378779082299520044358828076),(34,131955824533557),(35,563017030878797853),(36,136905304703040),(37,4686022485558174400572),(39,4612122918174146961461),(40,25577694920769705583883158950057769796029687103492),(41,139104932773974),(42,55528894382085),(43,563017029805113397),(44,139103523578070),(50,9731907719),(51,9731907717),(52,1044962114592628775),(53,35738289143816),(54,695760689384303122341849210933),(57,105784809677957034024812615),(58,614090803336742208756073513105),(59,1148544363515281623),(60,2576128492271936268297213133078532),(61,119860593524838),(64,4868318109604165922084120947654791),(67,9408560139853980901517),(68,123709689569425),(69,9372062950877691346997),(71,136904230830144),(72,21104009729206094655939967456186482741),(75,1139537160098857056),(76,4612235510913610194973),(77,21104030014093996422269803700605632556),(78,68007870329103000978653317),(79,695760690085319933939250012213),(80,4685981958661636546625),(82,420610109483429469122475749961057173864454),(83,8377170021389559955613950979612725),(84,562187348295793554798136455917598445158450),(85,114859316620756203868667949),(86,381137354920600609778834274718053646639148),(87,12483674284),(88,62129386848273),(89,136905372737751),(90,1139542661952815261),(91,1148541614736203933),(92,86321663205428),(93,86321663090740),(94,140203907539116),(95,707145415577936006),(96,1071984270166769830),(99,9408956502255955804353),(101,468430991934406694),(103,2040001),(104,169880385658902),(109,46691709527483999611025934968672501813),(114,4686022490508124454991),(115,1270064574820999191),(116,139100905914525),(117,106115557081245),(118,6510329873),(120,139100905914420),(121,16980295766),(122,107900540574275572928626717),(123,463926293131075620),(125,1085495068914581677),(126,1139536611417235601),(127,140204242747564),(128,16174760113),(129,6510313489),(130,972895730904744068),(131,614092617278900995952919855236),(132,2576128494085509582264480760864821),(133,4868323061667661521313334088073349),(134,7895769466833195245621),(135,136904567357655),(136,1148513574035103796),(137,572013784035090494),(138,7221379702755353480213822851006516),(140,594279228904185066585851084945),(141,136349240926345),(142,1148557009711046708),(143,1139543211641258036),(145,17114325164),(146,626470506219318860588716105780),(147,77078356174462170565370012),(148,140204713124060),(152,1148557009375387805),(154,631422265490741918531276832820),(155,136905708314840),(157,21103644608691702610925600379465375797),(158,8560320671284064223365),(159,1148557009375469783),(160,9408924971010579005492),(161,139103321096256),(162,1085498367919390906),(163,1148557009711014094),(164,4612194983465907298369),(165,9408979012007151460502),(166,76473450452714647967096884),(167,1585335794821365789),(170,15385147564058814881845),(171,136904298946775),(172,1315106070263595045),(173,9372085537046220505141),(174,58654761489548242540906641309271867445),(175,16175145191),(176,767595367839059362934788964404),(177,15369281588),(178,2576128494085509582264479821340725),(179,8449410521610939695156),(180,15369347237),(181,563012082606972957),(182,982962778350955404078921195524),(183,626470506219354895983542927535),(184,314473646385435442613838282814),(188,788217905451991176),(189,15503581351),(190,127008022601863),(191,314474553079813667132507963450),(192,2576175536713844356367440671162421),(193,126455515504774),(194,69823350874141),(195,9408924972111030394932),(196,5839167517),(197,71946615462312156465151455456196395012),(198,9335178504564881793109),(199,132506655170733),(200,16175145189),(201,1908873),(202,1044931881714614408),(203,122113314269304002955452469),(204,16710942784),(206,1580821747216007212),(208,9798992004),(210,17114734823),(211,4612194981816908349525),(212,126459138941033),(213,1603340847884836949),(217,13134550210374361554989),(220,213859440975876),(222,139654957023358),(223,38387305919393554823086109),(224,77077581330138584218648710),(225,572025879736623157),(229,844313494799597097622094692430),(230,70126147164345635039248436),(235,18777495598732707710884520403258482739),(240,20669964324),(244,1531277205324841037),(245,309519165886873303524783431709),(246,7674777877104563585159),(248,66497856775238581174181940),(249,102266595065909),(251,572017632392921147),(256,1441187619047596049),(258,38387896273771601955635238),(263,8458339278120316823151458489376820),(265,16174686383),(267,50583239548950),(271,16174686381),(272,762646328724427350998402998325),(273,626470506366942364320038092964),(274,15827878430676097712157),(275,12953460881),(276,16174817457),(277,16174686353),(278,123709823770769),(284,3837377677626752516101),(285,12550823988),(286,118208037281844),(288,37783433377473435775156301),(289,229255355711541),(294,63144577396029508315088779103598714930),(296,9187455935386055524416),(299,846774597487591476),(300,508960089911623709),(303,2039860),(308,584377824689584564925622616117),(309,1148557007965052981),(310,4686036006804833140821),(312,69827377504309),(317,1878068120661958733),(318,1711436584387829820),(319,12102181084233475096646),(320,126941712344346214680379418),(322,169333179818037),(326,16712016101),(327,172881056715544448626274825735525833883708),(334,13577312604388730921039),(342,136349106315358),(349,842263300809064500),(351,1396172513494818838),(352,1148554809748226262),(354,1589839394448515101),(356,9076816018191838306356),(358,139100905775156),(362,555403963680349886941672969790262272868396),(369,14093884498193162969135),(372,563003285574426677),(376,7748194939520982125782423545937964),(379,17114652847),(387,1085487367500996744),(389,4686022485557973000214),(390,136354877808745),(391,68623971457932995598547970588594946110),(393,33853944789819433645621292),(396,1044961022799544372),(397,12913153249393488019533),(398,4686022491058282995759),(399,4685909891719199424534),(401,1085493419445878836),(404,572025878327337013),(405,15089999660526313381934),(408,4686036006804833181781),(412,7748194942241286634869824764084240),(413,13691822212),(414,16712081641),(421,57181517570055),(424,563005485268770893),(425,68725315739701),(427,47832917049397),(428,1085487367500996617),(433,562996686692261900),(436,136905372664023),(439,1000352270494192435406595129361),(443,572025877857574941),(444,8892344039765556920453),(446,8892375604547246407816),(447,15053020595190753755202),(452,14648255082228632535049),(459,1108018014988288175),(461,8458666062854410707669097753575468),(462,9335137996365947699364),(465,1139548159443443764),(466,8892375604549393973412),(469,594278926303732231058777817224),(470,132506520780973),(472,15385147569556574478421),(473,38386973823958132034338845),(474,1441221707330756625),(476,1085497267937902644),(479,9335043396580154703924),(483,1860056472676393039),(485,1139542110049198132),(489,936843840786145416),(490,1148557008301170740),(493,1085491219885859020),(506,1139538264443338925),(518,2292174755704676234238833057022001),(527,139103723774005),(528,13577312602188096708653),(533,1130522268155396228),(540,835668),(542,274854728797776962301364633666),(543,63473212974266446591045718230008610878),(544,1085491219952541841),(545,4868335443787030466444542472159367),(546,77077876473534115019489430),(560,77077913362524162248540212),(562,124830999183119046094143551),(563,1720444885033402462),(566,4685981958109330292783),(568,72846340952468085473050756),(587,2150173130585465956269840052797468),(590,77077876451016117956739229),(591,107598567378292548068614221),(592,102767402575407289396330581),(593,1878069770600489020),(596,631425893449107672498288910496),(597,62128917282903),(609,132506252320925),(613,71333117390389973095686205),(615,292768063861080086),(620,871612556682229075378531115037),(629,33852358140129020014116873),(631,15436906723),(634,8322211925),(635,14020097521898996146268),(636,131951194415241),(637,8892362064610836152372),(645,1108003715900137543),(648,1878051627853119541),(655,2293767),(657,11400650846885726822460),(658,4685981954811802279998),(661,21103786612797840941451959652892287038),(667,1031448570488528965),(692,38388006967745191277461552),(693,6912925781),(694,563003285440045109),(695,572019281996030039),(698,15237582622516214161430),(703,14020088513049668362285),(704,13429734148748914294828),(718,1135039063399170220),(729,13503521126143398363182),(736,420610109544294034534921802653665629536309),(743,911220587149068666456068571181),(749,484582695638971730457588180224453869322289),(830,1135032458745126981),(833,138555176222784),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,76471494534826902380118024),(841,1878069770264739893),(842,53332488617992),(846,391859901523525685),(847,2293777),(850,3318029),(852,3481873),(856,3449113),(858,3514649),(859,3547417),(860,3186971),(863,3350811),(869,3252517),(875,1878070867628875802),(876,6912622599),(877,1783483730447679532),(878,14499618272979467206722),(879,1819512527466643500),(880,1842030525603495980),(886,11252991316006586122306),(892,3547445),(895,3137847),(899,14942340130748496445506),(900,572019281996005463),(912,3547457),(919,12138466567739165966416),(921,1616849446199934984),(923,1878068121400131634),(927,3318111),(928,1080987620459790493),(937,563000536660975669),(941,3449175),(946,186923755429973),(966,3481957),(969,3383655),(971,3449191),(980,3210102802481169088534),(987,3481969),(991,1860053722890649650),(993,136354073264332),(995,4686035996358532907030),(996,9335137996364336988305),(999,4612194980716322758673),(1031,1144039658134085701),(1051,14056914439506230026321),(1055,2924897),(1059,563003285440004149),(1064,38388006967746293205090369),(1066,16913186940),(1075,9371810777890425061518),(1082,186923755413586),(1094,21103766337811040899765554716277588012),(1095,1052357243690982083009507115055),(1102,32039670540121858879045636),(1119,50583239688200),(1123,3837359667078345818120),(1134,218257487486980),(1149,572017632325853249),(1170,1711436585126027349),(1196,3416421),(1198,1441220604597764125),(1199,20670021685),(1201,3383639),(1203,3383607),(1206,3416445),(1207,3121505),(1209,2293847),(1210,14093884496544566927422),(1214,1589840493758890006),(1215,1544804497485185046),(1219,186923151450197),(1221,508942496181698577),(1222,3383679),(1224,314474553079800153585719410768),(1229,13134644792563942072388),(1231,12544263402266236141574),(1234,136350247157824),(1237,262472306053458114634320543810),(1240,175926223011899),(1249,3416405),(1253,138555176222816),(1258,3514721),(1260,2629941),(1262,3449173),(1267,169881056804944),(1268,1720444885033402430),(1271,1720444884831944769),(1272,1720444885033271361),(1274,572010484829003824),(1276,136905774579798),(1281,262470492037476332793191841836),(1283,14093884491596093440062),(1284,3416373),(1287,2793781),(1290,436899747094724676),(1291,3514709),(1299,314474553079809160784839688240),(1304,136355549839465),(1310,3121509),(1312,14020097521897922011165),(1316,3121463),(1318,1396185707835703334),(1319,4612194980716322758709),(1321,169330361204789),(1324,14906410425567597305916),(1325,3449161),(1329,38388006967746293205229633),(1331,9335133488917156962449),(1339,139102919516317),(1340,175930383802416),(1345,4686022487209388245054),(1349,3514711),(1350,391859901523542054),(1351,3481929),(1353,9335160511064878801074),(1355,1441214007528112145),(1362,1026926273861558336),(1365,869291495843684413),(1370,292768064666509362),(1373,193521630584924),(1374,563012082607071317),(1383,9408979020254428192974),(1384,14020088513050473668653),(1385,14021056788619625930829),(1391,136903559659584),(1393,1585329197751713809),(1394,186923755470933),(1395,139102583488540),(1398,986392782737481870),(1400,76773873662775535761793077),(1403,124826276857169123924820030),(1405,3547447),(1410,136904499298368),(1412,1711498158918287452),(1417,519972560685200637016364630313066043916332),(1418,4612235516961729716306),(1427,56494705102122083274512523221138948124),(1435,1085494519158989007),(1436,1860056471401144342),(1437,12988039205702968508501),(1450,314470926228504788307146055702),(1452,292766964349321224),(1453,572025878327337020),(1455,4169428084752600719382),(1459,311992929939422362203222278210),(1461,53332488618006),(1462,124825649627337670324174870),(1473,626465669925469803956790599733),(1476,468418346409443336),(1477,68723839295510),(1484,1117016417411711121),(1489,8377266591295115421459993787416598),(1493,126458199326803),(1494,1080981565830127687),(1501,4686035998008270356542),(1504,139104060145787),(1511,572010485097603134),(1512,10330654112321108541506),(1513,20804255763),(1514,1531277205727518788),(1516,1585336894333083733),(1517,140204712845502),(1520,4685909895569302265918),(1529,123314344747336099095494722),(1532,1720545490481061935),(1534,93095700528240579821609010),(1536,1148514122985586833),(1537,3137817),(1538,13577312605488242237457),(1539,1585335794821406800),(1540,14020097521898996146236),(1542,1148555359906619582),(1543,136353871487108),(1544,1720444884831576111),(1546,9335047910077265846336),(1551,13429788193594314162225),(1554,14020088501504192159789),(1558,13208337187768711766095),(1562,881516070503235683983752314957),(1566,1441221708136063035),(1569,1477237858892283921),(1584,4026966038),(1588,479138510115790575446826639807628505088066),(1592,1139547059999326365),(1596,468418346275225608),(1601,1148557009375387855),(1603,1139547611097505980),(1610,140204712976591),(1611,122408425186410819356295234),(1615,4685909895568832315421),(1616,210015244632123),(1622,1585320400853245969),(1623,1585335794821480477),(1625,69823350931509),(1626,31435797993673398306619428),(1638,262463238002884740209226858500),(1643,140204444549336),(1649,13134644787616005505101),(1652,108211847831768195333365839),(1653,1477290084553752584),(1654,56631023558741),(1655,1396172513696170031),(1656,51509735027119074660946957828498800644),(1659,1441220604597739537),(1660,881501563393400308432514744324),(1663,14020088513050138124341),(1666,1585329197751713884),(1668,1139548160853319900),(1674,1612350795918622799),(1682,1085497268072390820),(1684,1819512527936544812),(1690,1139534415615606868),(1700,14020966716625669070893),(1701,6896281737547621384241751492493378),(1702,188022327492678),(1704,136904768757975),(1705,118761685901447),(1706,1135039063399170237),(1707,50583239688214),(1708,436895897662758934),(1711,1387177408264028189),(1716,314468809833471633322033012780),(1729,18790662161),(1738,9335137996365948010660),(1739,1540287703248683030),(1742,139102986592444),(1745,169333179719709),(1753,1396185707835703318),(1755,1396185709312221237),(1761,14094852773212156780609),(1768,1139534415614607388),(1770,572024229797994543),(1774,193520556802065),(1780,14905446628856040898589),(1782,1860034479557951510),(1783,1603343596529541197),(1785,193522435891277),(1787,9335178530961348853917),(1793,2576128491667288936085707345477676),(1797,193520556818509),(1798,12876304794493026664514),(1801,572024230267854908),(1806,8707908163812231250052),(1809,9335115473968086614172),(1816,15638257893),(1818,562997787881906229),(1819,170430141284405),(1821,2535563670948496279326199803977774),(1825,1878056576125411410),(1826,14093884498193834369086),(1828,186930197921877),(1830,309519165997544756919495245870),(1831,33249297426088229769560086),(1832,4686036006804967137333),(1836,13691822229),(1838,126045163959114853190877234),(1839,62126769537041),(1846,13691822215),(1847,5838979125),(1849,170436315299878),(1853,84931097580054907558871062),(1855,572025878461734977),(1862,14020088513050138288205),(1867,11806479219254303899693),(1870,193520556744781),(1872,193528878473313),(1875,1477237858758156356),(1880,16980574422),(1885,7637744768020833730696),(1890,1711436585125814331),(1892,1720444884832075841),(1896,15237560097920201842711),(1914,17114734767),(1916,14020088505352482988085),(1931,5838962741),(1934,9335178522163913654445),(1940,114859759342613973703311405),(1942,32039855016569794759639046),(1943,1477237858623922246),(1953,628947897750361596845895303334),(1956,1148555360643489814),(1958,16644177929),(1962,1540300897656692758),(1971,235851083325462),(1972,170979897286678),(1976,27449819202),(1982,63477898215842393308977721029321072691),(1985,1080990367291875392),(1987,1540287703248429078),(1988,572010484829167681),(2000,139103657705574),(2001,139103322177693),(2004,463926292795531286),(2007,16643530805),(2008,14906410425567597305885),(2014,1112516666678870180),(2016,3457034751262653465548172257791866849957298180),(2017,1950115267862741039),(2021,1121528813736173783),(2022,2535563671855448907461402672087084),(2033,132506252443793),(2037,124825649627337670324174911),(2038,1824111785142272006),(2039,1139535514053419196),(2040,72544035543912610829885504),(2041,33853833920188962826453008),(2042,1148554809748234455),(2056,140204713033943),(2061,194069977014277),(2062,68725315641373),(2063,9408884439714182652111),(2064,21104029996757999467943174895263260718),(2073,1010196854899879905402200621122),(2077,37783470270965980770877486),(2078,3800421128089433776150),(2086,1013428677172764817),(2090,77077507489113046001041542),(2091,1612349146718330887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa542b88bc10f7d 0x345424f81ab113a 0x1e4c3c6851f12be 0x1d2c3a886b70df2) (w 0x13a421682390eaa 0x227c45488a5154a 0x6b611880030352 0x24145fe8a670ff5)) (q (w 0x6ee57288e0835f 0x1fd440881391705 0x6ec1248ae50546 0x1bbc3a583b5035e) (w 0xc0d480a70e2e 0x22427140a78462 0x203c05888010266 0x29c48988f102ae))) (q (q (w 0x33c00181a9035a 0x114002810f02b6 0x2072053c013005a 0xcb47d1842d0066) (w 0x23ac314828d1236 0x1874067890d115a 0x2b3c1e883d28067 0x404409187f9024e)) (q (w 0x241419680b117b6 0x52a058c00311c2 0x2c42548bdb022e 0x335c09b85390326) (w 0xc0028033014e 0x11401680130c3a 0x345481d8ef88067 0x1bf43ca87db19de)))) (q (q (q (w 0x15c34986f90bee 0x29e1528231050a 0x15cc27b88371321 0x229445988a70b46) (w 0x9b447240b18352 0x2482087c92d122a 0x239208bc8f1034e 0x2b2093c8a70ea6)) (q (w 0x36c02b829f055e 0x18b4728889f1152 0x2bc447840ad8a7e 0x13c40008127015a) (w 0x394408b40ad8006 0x33c05680b1021e 0xcc00289cb0006 0x22b2056c013008a))) (q (q (w 0x2b447580cf0ea6 0x11401989cb000a 0xa3466b40ad8026 0x227c0d388a48163) (w 0x33c0008127014e 0xa1206dc0030162 0x22b4216810f941e 0x2c448d80cf065a)) (q (w 0x272c05680db11d6 0xb400980050066 0x9c4495402d808a 0x15b44784033925a) (w 0xeec60a40459292 0x285c109899f02de 0x1bdc0748a770a3e 0x1444124880b0d5e))))) (q (q (q (q (w 0x227c6438295000e 0x33c454889b067a 0x15c470e40078462 0x1f6416a864b071e) (w 0x267c0f08a1702a2 0x147c370801d014a 0x27c14f82af00a2 0x226c278889f108e)) (q (w 0x18b40728dd51152 0xcf42e880071162 0x22cc00180cf114e 0x3f2c06788a3019e) (w 0x388c1fe8c14800f 0x198411587c90bea 0x6ac14a87f10ae2 0x2a3c3c6895f1886))) (q (q (w 0x2b943aa87510df2 0x229429e889f154a 0x146262833d019e 0x27e00381990d06) (w 0x1abc0c084190e6d 0x23745b580dd07ce 0x411880550072 0x15c00f80e509d2)) (q (w 0x22a4459862d1baa 0x4c0cc8005019e 0x14003809f160a 0x202a003c013005a) (w 0xda201cc5710996 0x1c21780cf04a2 0x3922003c013005a 0x5a437b8507142e)))) (q (q (q (w 0x161c14a80bd12be 0x22c444f8051190e 0x14619e8199019e 0x162c0b4829504d1) (w 0xe43f8409f81f6 0x310c6d1895f0356 0x54439686f90f1a 0x3dc0aa87550ea2)) (q (w 0x2294552853d15ca 0x227c05e821f013e 0xc02880cf114e 0x94466b4039867a) (w 0xcf40038039019e 0xb40098005085e 0x24ac14a8c86800f 0xc49683291966))) (q (q (w 0x1e4030806a8073 0x447388f105c2 0x1ddc50b8b3a80a3 0x257c28886f70d5e) (w 0x592028c23100a2 0x44778949126e 0xa5464382a500d7 0x3b2201cc03900a2)) (q (w 0x109c4cf85f90b5a 0x263435a8a170a3e 0x242411086ef0dee 0x23840018fcb120e) (w 0xe67e580391226 0x28540b6802317c1 0x2454472832d00aa 0x1fd2011c2e10462)))))) (q (q (q (q (q (w 0x29dc08180e306b2 0x1b6151806d1022 0x1b408483e70275 0xb8401180510226) (w 0x239c04889168047 0x174400180231246 0x8e01c80010c8a 0x23743aa8fc30db5)) (q (w 0xa5c02a8ae51aae 0x144118880f0542 0x24b449d88f11242 0xe400180010046) (w 0xca403580328047 0x8e01180450006 0x1e4c44781530315 0x1d4411c8cb515f6))) (q (q (w 0x8c417087550e96 0x6ec274853d065a 0x241c45e890911c2 0xda422989051226) (w 0x1401180390006 0x8e003802d0026 0xce472856d1255 0xa541ee89e70491)) (q (w 0x2f411880fb075a 0x34c82a4039867a 0x12b454981f30022 0x87c2c785f5074e) (w 0x320c05e81310346 0x2bec37c8fc08023 0x4a2022c755018a 0xcf4262861d0022)))) (q (q (q (w 0x3332028c00309de 0x8c46308ab5018a 0x238c4778055054a 0x1ae11886d911ce) (w 0x2b9402a80451aad 0x15b448f89370cfa 0x2f2022c2310db2 0x4022806b0362)) (q (w 0xc01c80510066 0x4c01680070046 0x27c05e4033800a 0xe67e588e10aa2) (w 0xc094813f0021 0x6ea008c33d0c3a 0x272c7fa8905021e 0xe4277833d0022))) (q (q (w 0x1c00280330006 0x16009802d0046 0x15d43e886ef0499 0x5ec04181fd0b42) (w 0x89c188829501d6 0xb64571812d0ffa 0x8c406687c702ba 0x24a425b893311a6)) (q (w 0x24fc00288ff0ade 0x11dc243848b103e 0x15bc494841f128a 0x1447f8947127e) (w 0x15ec1e38d68800f 0x357c02383570dde 0x8c4316847f0926 0x26c58940118562))))) (q (q (q (q (w 0x1f643f386f70156 0x123417382e51ece 0x24cc46988ed1cde 0x6c4a2862d127e) (w 0x3341188947121e 0x22bc003800511fe 0x24a42b7890e800f 0x1447f841f0036)) (q (w 0xe4c3978f2e8027 0x1bfc4f44023873e 0x383424a402d9c6e 0x1c24011845d097a) (w 0x24cc469856f068a 0xc342d188ff09ea 0x23fc4a2841f1252 0x357a011c947000a))) (q (q (w 0x65a019c2a503ae 0x1c1c24b803313b2 0x1f6c57d8db68067 0x12dc019839f19fe) (w 0x24fc49988d308ba 0x1447f89470c5a 0xcc73f89468067 0x1c011800511fe)) (q (w 0x2e643fe4033927e 0xcc2b68e5f121e 0x8c00282a508e6 0x10d2019c93f000e) (w 0x1447f834114a6 0x170423387e30eb6 0xa9401985a9097a 0x24cc46980070046)))) (q (q (q (w 0x1447f8947127e 0x251400988ae800f 0x282009c947127e 0x107c4948013061a) (w 0x23fc49f8947128a 0x1c0458013800a 0x35a42d5802c8047 0xabc14f84bd1c06)) (q (w 0x5fc1e381ca805b 0x103c4c38b150e96 0x234c011829f11da 0x24fc003800511fe) (w 0x8e4a380130c5a 0x1f444b180cd1ea9 0x7a019c00511fe 0x3d5417387591cba))) (q (q (w 0x18b411880cd0616 0x13dc32784150976 0x24fc00389330066 0x8c4a380130c5a) (w 0x2db200fc00511fe 0x18b432787d1019a 0xd14284830d0b46 0x2642011c00511fe)) (q (w 0x37540168e4d07d2 0xa7c25e84bb0c5a 0x234c384830d0046 0x142400288ff1266) (w 0x251c0098007003e 0x11cc1354007927e 0x243c255800511fe 0x24fc47f89450036))))))) (q (q (q (q (q (q (w 0x4e00288af000e 0x24cc066803d11d9 0x14003866311fe 0x38ec78b40078026) (w 0x4e25a84b1090e 0x7e29f848b0061 0x7fc10480750ff9 0x3441424023927e)) (q (w 0x33400288ff09ea 0x1447f88ed000e 0x257c1148aaa800f 0x1c0c37b89a51c6e) (w 0x22bc0038f6705d2 0x23b400288ff09ea 0x1e00288ff019a 0x3d32016c0cd2079))) (q (q (w 0xc1a018c05b060e 0x3ebc00340338236 0x258c7c38248800f 0x37c35786ad1412) (w 0x29044b78d048073 0x64409e403d8916 0x30245248db2808b 0x60c7368506808f)) (q (w 0x6441be81690b16 0x1561d2847080a3 0x1ae4a2801b115d 0x2504495856f1291) (w 0x208a036c0031202 0x1d640e88190ade 0x204a03cc0cf000d 0xf647e8903007a)))) (q (q (q (w 0x22ca045c1851fe1 0x1d4045892d005a 0x24629f80a08117 0x243448988a3120e) (w 0xc00280530116 0xfbc04c408b800e 0x12dc31688fd1026 0xf64818901007a)) (q (w 0x22e00380cf0115 0x168c4b980cd1cf5 0x1b204cc3450a7e 0x22c01e8075203a) (w 0xf60038003000a 0x1b60018099120d 0x18b4158801100ad 0x244c03688f28023))) (q (q (w 0x1c002803d121a 0x14c0668f48807b 0xf40028637000e 0x1dd47508128807b) (w 0xd1431b86191746 0x40f404740578a7e 0x20540018907019a 0xfbc162814e80db)) (q (w 0x1d600288fd1202 0x22c2045d01d1255 0x33c80e80cd207a 0x1d400380030116) (w 0x33c4054075807a 0x20345af8013009e 0x5d406683ef1036 0x206429f83450196))))) (q (q (q (q (w 0x1c00288130006 0xf403a8821103a 0x1403688f28027 0x2b7a009c013000e) (w 0x50a01ec007000a 0x13144e5803d09ea 0x1302027c0070026 0x10ec3b684150b4a)) (q (w 0xe246cb8feb0022 0x229c45483450072 0x258c1ab80cd1f06 0x33c158895f0dde) (w 0x12400084c50006 0x4c01e8007009e 0x29c24888de8023 0x1402988f71396))) (q (q (w 0x426280070006 0x4415180131e2e 0x249c01688fc8073 0x1c00180050072) (w 0xa7450140118022 0xa7c15781750f76 0x3d9c246847b0c92 0x334676869d0f52)) (q (w 0x14fc1a2840f0462 0x131457389ca805b 0x440098007000a 0xd5c23286ee8027) (w 0x3944411803992be 0x206429f8345054a 0x202c00288130006 0x2074009800700f2)))) (q (q (q (w 0x14c48040118022 0x15bc02b81bc8027 0x13d447780031f42 0x33400280070026) (w 0x1c00984f511c2 0x13d4475404f800a 0x1c02780050026 0x28409481bc809f)) (q (w 0x129c47581430a7e 0x4400184c5012e 0x4c27a804f004a 0x23ca027c005000e) (w 0x1e444f4053821a 0x1d64121802c80af 0xd142078d4d0002 0x15c01e80070332))) (q (q (w 0x27e4005402d809e 0x4400381c31206 0x397c3fb8a4f11ea 0x237c027802d054a) (w 0xe4478400b800a 0xd1429f82a50386 0xb4003800311ca 0xb471a800b009e)) (q (w 0x1a72005c00b009e 0xa940018927175a 0x1447e88eb0092 0x2e003800b009e) (w 0x1400982710079 0x1446f4011800e 0x11cc2b88522805b 0x87c2028fe30bea)))))) (q (q (q (q (q (w 0x1a7c77a80ff0fee 0xcf414286f70d6a 0x4c01e8053054a 0x14481802d0016) (w 0x46003801113f2 0x1c001856b114d 0xb602b80790022 0x2a2c3f48dc311c1)) (q (w 0xb46db870315f6 0x182c6ca40398022 0xb04478403d9a12 0xe4005833d000a) (w 0x40f46e84039800e 0x1402c8fa10032 0xb4003800b0006 0x272a002c011019a))) (q (q (w 0x1c016800506a6 0x160088039098a 0xb40028e3509e9 0x18cc03940058022) (w 0x26341708ec915ee 0x29dc01a40078b46 0x460c8839c8017 0x40ca00cc3ff07b5)) (q (w 0x11ec21f402d890e 0x1263f48039891a 0x352a027c0850029 0x1416440538792) (w 0xea036c0af00af 0x1412f4073800a 0x58c0c8803c80eb 0xf74675403d800a)))) (q (q (q (w 0x1cc45040798182 0x22e01d88ae810b 0x16c7a6822b09f5 0x3fbc72c408f800a) (w 0x2ec083409784ae 0xe8c6ce83bf0c0a 0x266002823d059a 0x88a04fcbd917a1)) (q (w 0x120c4a28587059a 0x6440b188ed08e6 0x2c2425040a1800a 0x2232052c9c312da) (w 0x3b245fc833907da 0x1ddc3f08a79180e 0x12e405287190dfa 0xa6c1548bbb179e))) (q (q (w 0x18b40b18b5b05c2 0x24cc476808b000a 0x1449f80a10322 0x140958134814f) (w 0x4ac014811a8157 0xf746ee87fd0156 0x24fc05088ed180e 0x2ae00280a7128e)) (q (w 0x48c7de85bd0cfd 0x17e421283250222 0xa5405280fb0c56 0x35247b887a70736) (w 0x1c8435b89c312da 0x13c405587810eee 0x24fc050819102c6 0x14053894711da))))) (q (q (q (q (w 0xee430980968143 0x25142c382cd1b2a 0x64403988af0142 0x4002893f02c6) (w 0x237410b8db2812f 0xa6453c8bf90db6 0x1c7c38187e7054e 0x24cc0108225037e)) (q (w 0x23fa050c8ed090a 0x23b427a8945001a 0x314275400d800a 0x37407182df036e) (w 0x1c64357830312ba 0x3415584a306c6 0x24fc47680a1128e 0x28603988ae801b))) (q (q (w 0x404b881f001a 0x120c04c8944801b 0x3e2447f84c508e6 0x303204bc8ed115e) (w 0x48c088800f0b8e 0x266002863714ee 0x262053c005041d 0x19844a385950b26)) (q (w 0x13d447f8473012e 0x144a282cd11da 0xeac0388104812f 0x7fc057808302f2) (w 0x34a415a830504ee 0x4ac3868a590842 0x31446e868d01fa 0x10b43fe805b06ce)))) (q (q (q (w 0x40c34a80dd0a3e 0x131422c85d11266 0x8f407c894507de 0x23b480d84f511fe) (w 0x270c3c086b70e42 0x2aec3bd87b70eee 0x17440008097000a 0x144578163001a)) (q (w 0x1a343908fb080e3 0x2aec02e80c50f02 0x1214010869516d6 0x44578071103e) (w 0x341f7893311da 0x22a010c0050076 0x1447689330292 0x3603a800d0042))) (q (q (w 0x29c12b86fd1ce5 0x19d2010c037000a 0x3a7404f403b8b76 0x1c6c38f86b113aa) (w 0x4e27a801280bb 0xad2038c00504ad 0x1411d4083800a 0x25e00281588117)) (q (w 0xe8a04cc0050599 0x14078409f800a 0x2ae002823c814f 0x442056c0050795) (w 0x1408e40b1800a 0x316002811e8183 0x732068c00519f1 0x1405c40d3800a)))))))) (q (q (q (q (q (q (q (w 0xa600280288173 0x7c205dc0050175 0x1415d40db800a 0x396002812481bb) (w 0x58a074c0050631 0x1408a40eb800a 0x3de002846081e3 0x50207dc00502c1)) (q (w 0x1419140fd800a 0x41600283b881ff 0x59a083c0050299 0x140c34109800a) (w 0x1600283d4821b 0x34087c075121d 0x34d41fc81068223 0x392083c8ef007a))) (q (q (w 0xf4008801507f2 0x3f2c4a2819101d6 0x25b479440118222 0xc0421f820d0fc2) (w 0xdfc373832b06de 0x16bc2d686dd0e0e 0x1e8200ac62d05c2 0xf62c080e70d72)) (q (w 0x25b414d8ec50dae 0x1bc04b802681cb 0x1a9434f86cb065e 0x39436f86db19e2) (w 0x5d41708bd304b6 0x13c40b9808f01be 0x10a2013c8ed1266 0x17fc300852106ba)))) (q (q (q (w 0x3ca40138a4d040a 0x1adc4e1896d0f2e 0x1f843f187e715f6 0x11ec00a89e90fd2) (w 0x18b40068001091a 0xb8447680f91266 0x4447e5842f0022 0x9e31680a4802b)) (q (w 0xfdc3e88ed11b05 0x22742b88749124a 0xc9c79681050d1e 0xdc41b98325065e) (w 0x143c28b8513011e 0x34000817302ee 0xc6a037c8ed1266 0x192c36f83130e7e))) (q (q (w 0x27744cf408f9e52 0x32411b808f0fae 0x16b40378265149a 0x13c44f882e313d2) (w 0x1abc499862d001a 0x9c37e8bd30e5a 0x4447e5842f11da 0xb8407581910022)) (q (w 0x23b400a80270fc2 0x3f2c07581910022 0xe401340158222 0x5438b8719131a) (w 0x23b4170800d0002 0x3ac0c880111266 0x560888fcb085e 0x54013c377103d))))) (q (q (q (q (w 0x440888fcb11da 0x98401e82808023 0x5611b829b1d8a 0x14201ac0b70069) (w 0x87c02a83a5005e 0x3ac05e80fd1dea 0x142400889470322 0x1ea008c1111f96)) (q (w 0x3494057858900ae 0x63c59b8623072e 0x44075892909da 0x682008c1111f96) (w 0x10408340398176 0x380a01ec85501e6 0x2bec13d8f29002a 0x1d6c0ba87170fa2))) (q (q (w 0x2a346f687610eb2 0x18b417083451b2e 0x12ec0c4840f019a 0x5ec02240159cfe) (w 0xcec08080af005e 0x3fc01b858901ba 0x24a4276818f1a4a 0x24cc47f8027002a)) (q (w 0x3ac0c8807511da 0x4401e800109e2 0x3bd405840158222 0x8ac22080f6807b) (w 0x1d8435b8d830ffa 0x624494881f1b2e 0x251c066840f021a 0x5403a88ed11fe)))) (q (q (q (w 0x22ba008c1110022 0x44039801580ea 0x27bc0298ec88023 0xe3c2c98df70c56) (w 0x11604c800d0002 0x44028c075127d 0x14e03383788023 0x1143e183bb164d)) (q (w 0x24cc217881f14ee 0xb844ba86330bf2 0x24a44a2801b115e 0x4006801111da) (w 0x5a022c11100ea 0xd0c57b87170d5a 0x11b436c848f1356 0x24cc2178045084e))) (q (q (w 0x18cc2fc85fb140e 0x6c45782e112ea 0x23b4494830d128a 0x34008811100ea) (w 0x173c0ce40458002 0x1e4c00387b7111e 0x1d2c3a8872115f6 0x281c2fd80450eaa)) (q (w 0x10bc0068ca112ea 0xc3449485a31266 0x6c45782e10022 0x1e0888075128a) (w 0x110c022c07f10cd 0x36c07d84f90342 0x129c04c8a770156 0x3ec202ac1330036)))))) (q (q (q (q (q (w 0x1ff402a881f1fda 0x1e5c1da8bd320ae 0x1f8c3908afb0d6e 0x22bc17080070fd2) (w 0x174400089450036 0x24a42d189330cc6 0x44403a8011061a 0x1afc0738db2800f)) (q (w 0xdfc11b829b0dae 0x139c29b40559406 0xd0c68a829d06d6 0x1f8c3cb8a5b07c2) (w 0x267a02bc7e50f6e 0x2b4c02b805508f6 0x270c4b687b70b9e 0x5d40bb872115f6))) (q (q (w 0x3e43f487e10fca 0xb840138975040a 0x18b42d189330002 0x1c05088ed0022) (w 0x3ac0088929061a 0x22c038400780ea 0x1b403d4055815e 0x14b4297834f02f6)) (q (w 0x15202bc6230a12 0x65202ac0ad02f6 0x15c02a8f4303de 0x188c03a894507ea) (w 0xebc19d802f006e 0x174433180eb0a02 0x13b471880e90022 0x2bec024402f800e)))) (q (q (q (w 0x22bc1708a4d0042 0x8bc0b988ed1266 0x35540cf80d31e86 0xebc01786450b3a) (w 0xdc039850101d2 0x1c27686231c62 0x3400080eb00ea 0x10bc33180110ba2)) (q (w 0x864e58944800f 0xbe44f80cf11d9 0x12645380cf1251 0xcbc1b8850b0851) (w 0x21540098eb080ab 0x1ff41fd87408027 0x262c09784e309be 0x115c2e882e1004e))) (q (q (w 0x23b47588855019a 0x44050805791fe 0x1e03a80070222 0x1b7c346805f01b1) (w 0x9845e985fb15a2 0x5dc4b3896d0d62 0x1c5c38c871b02ea 0x2e2c1048305099e)) (q (w 0xf4c0bc80b080bf 0x4bc27c8089010e 0x794353807c80cf 0x25460288dd0686) (w 0x1aa43db805504fe 0x1c6c38e89c314b6 0x1ff41f983050e32 0x30c06480671e9a))))) (q (q (q (q (w 0x2ac05b80230c42 0x27460040558ba2 0x19c1e98c0f0162 0x4bc05584f90112) (w 0x15402f4067816e 0xc3449480670ffa 0x109a02ac5d11266 0x270c3db8043113a)) (q (w 0xaa419383430692 0x2e2400e86af0d66 0x303c0708b5918f2 0xb6416d84450186) (w 0x3d343fe83f300aa 0x4bc05b802300ce 0x174418689290156 0xebc24e401d9266))) (q (q (w 0x38c42808503203e 0x1744000801d09da 0x23fc47680eb0022 0x243c4a380050042) (w 0x8e050800d000e 0x304010849103d5 0x24cc008800d0002 0x1c476881f128e)) (q (w 0x251c31080230142 0x267a011c00711fe 0x9842d282371f9a 0xd2c27a8e4f1d2e) (w 0x1c841a280cb02ea 0x1d644e1876115f6 0x10e066840f1b2e 0x3c1e981ed0161)))) (q (q (q (w 0x13457680890886 0x10c16c811901ae 0x9fc01484f9209a 0x365c3ae812f151e) (w 0x41868929068a 0x24cc207842f0ba2 0x3da41314029819a 0x4240e0822f02e6)) (q (w 0xebc19d859d0012 0x38c428080370a06 0x62440f802909da 0x10407580110ba2) (w 0x10bc22b8947121e 0x3400388ed019a 0x31c45740098046 0x243c4a384570012))) (q (q (w 0x17440068023085e 0x1e03a80070022 0x68406a80450101 0x264253808901b6) (w 0x4cc05584f914ee 0x1dd401584d28013 0xc1a006c6ad0e96 0x1fc032812101de)) (q (w 0x390a008c12b01aa 0x2a0c26687770bf2 0xc1404980e08047 0x25f438b86ad09a2) (w 0x1ff2014c2e11672 0x29dc076802b8066 0x6ac2d940338156 0x25644c6819b1942))))))) (q (q (q (q (q (q (w 0x6d435786ad0106 0xc141818f71183e 0x2fcc38887a50f5a 0xcc25c8c9700ba) (w 0x24cc2418481128a 0x24fc07c82e1123a 0x300c6084033800e 0x30f41bf8a031ee2)) (q (w 0xc140da862d06a2 0xde170805d0606 0x251453b8031117d 0xcc01184b9006e) (w 0x2f3c4998001127e 0x1c48e832d05c2 0x27c06d842a8047 0x2fc75d40338132))) (q (q (w 0x4ac0198c711aa6 0x2a5c0ff87fd0236 0x149402e80ab060a 0x8c19883ef128a) (w 0x2474499800108b2 0x8e003890f05c2 0x280c346901b1959 0xce24282991bd2)) (q (w 0xb8464f828f0765 0x3241998d58806f 0xa9c14c80331406 0x1ac44ea84d88067) (w 0x1c6438d871f1386 0x1b9412c820c8083 0x280c34580330666 0xa9c020830517f2)))) (q (q (q (w 0x26345e980370532 0x327c25c800d12ce 0x2f3c011881f090a 0x24cc48e890f05c2) (w 0x22bc003800111da 0xe2006c07311fe 0x37bc0f440238172 0x338c41f8df28067)) (q (w 0x3603a800c806f 0x382c7aa83c10dd9 0x25f44bf84d1041a 0xc7c01481b503b2) (w 0x22bc4fa88fb05c2 0x33400084b71266 0xa60398075001a 0x3344fa8b5511f5))) (q (q (w 0xb84014800d096e 0x43c0398075115e 0x1c03a891c801b 0x2e253800a8053) (w 0xe63258a3d0355 0x4602980110341 0x4cc7f1804f0145 0x16c7a684050456)) (q (w 0xef42ed404180ea 0x21d41ba83710bfa 0x2564547871f05fe 0x1ad414a847d1386) (w 0x1a4445f86af0d66 0x23b4196804101c6 0x8403a800b103e 0xa41708001098a))))) (q (q (q (q (w 0x8400d8015001a 0x23fa005c00d098a 0x1e42f9401580ea 0x31410985b902f6) (w 0x22fc3598473151e 0x104476832d01c6 0x1314010853d1252 0x2c00685391aa2)) (q (w 0x1ab2005c029002a 0x38c23d848d061e 0x400684c5117e 0xcb44998f4d05c2) (w 0x2ac008401b91da 0x23b2008c00d0036 0x2c0148011004e 0xcb445f400b8142))) (q (q (w 0x34059800a8023 0x23b424880108017 0x15f47464011903e 0x124c23f843c8037) (w 0xb845ad8e130096 0x18b400684c50556 0x9e40f88d31266 0x2e028800b0029)) (q (w 0x27a200ac00700b1 0x26346f6826500d2 0x145c4f4404192ce 0x259c4c68ded04ca) (w 0x1bac1b7820c8087 0x30d481087070602 0x1f443a587870afe 0x13a418e80430e2e)))) (q (q (q (w 0x18b417080cd0052 0x39fc25d84bd081e 0x1d2c3b240458016 0x114494815f0082) (w 0x334469893311da 0x544a2802905c2 0x22bc006800b085e 0x1434546404580e6)) (q (w 0x2bec15f404b8a1e 0x3b240fb87e91c06 0x1f442bf801b0096 0xb8406684e90086) (w 0x39fc20780290c5a 0x6c5e840438016 0x24a402087d10d5a 0x39fc25e84bb0086))) (q (q (w 0x18b4022853911da 0x3341708015128a 0xa40068073115e 0x234c499800b085e) (w 0x54012400b80ea 0x1d4005893e8037 0xd6c4ac899a8017 0x214472281710fc2)) (q (w 0x26ac5478ea6804b 0x123c23e86b305e2 0x131457280f10852 0xcb4153800b001a) (w 0x5e28f80168053 0x270c4ac898d0051 0x80c00b86af0d5a 0x207c476830314f2)))))) (q (q (q (q (q (w 0x198c1da87fd0012 0x400582fb0ba2 0x13140108933123a 0x2600382e1001a) (w 0x1ac4476832d01e1 0x1c6438d89c312b2 0x1c48e80010012 0x1c48e800b0a82)) (q (w 0x684200810a8013 0x2ac11684e10046 0x9b4494847302fa 0xed43fe81390a56) (w 0x24742b989330ba2 0x3447682e10016 0x3b1404d4017800e 0x25b44f48ad109ee))) (q (q (w 0x18b438b8719131a 0x23b400b800b0ae6 0x247449982e1004e 0x1d400380010012) (w 0x3400a89008013 0x2447f40158012 0x23dc29d8024802f 0x18b42b980170006)) (q (w 0x2447a800b002a 0x1ac004c00705c2 0x247200ac075001a 0x2a200bc007160a) (w 0x1e1c3c9898d1efa 0x168c274802f0356 0x94430e80491f06 0x174426288af0006)))) (q (q (q (w 0x2400b85730c5a 0x54039800b001a 0x540048084802b 0x24531800a8013) (w 0x10bc02b800c802b 0x3200bc00b0012 0x36004842f0036 0xc00580911229)) (q (w 0x289a00dc0070012 0x408420685ab0a82 0xfc170800b0536 0x39fc25d84bd002a) (w 0x8dc20640218012 0x12ec0108569008e 0x2eac73f8241097a 0x6c00a803f11ca))) (q (q (w 0x2c004842f019a 0x34000862d0006 0xe03a80a1002e 0x31a2004c0071239) (w 0xc1f78abb1d3a 0xcc5ea837e8017 0x1adc4e189591ee2 0xcb400587810eee)) (q (w 0x7e4053818c8017 0x23fc4768bdb2022 0x25144a386370012 0x10bc758400d8006) (w 0x26c2006c945001a 0xb7c10040158536 0xd0c3998c2c802f 0x40c499802d055a))))) (q (q (q (q (w 0xfc467b80170dc2 0x5e00a8933011a 0xc446383f10055 0xcb424180770156) (w 0x142449f88ed08b2 0x2429e88ff128e 0x6e001800d098a 0x23b200bc063002d)) (q (w 0x24cc006801b0292 0x6cc51e8c248037 0x5400b82df1fe6 0x13a4000830312ba) (w 0xaac00f853d1266 0x6c40f848b0012 0x33a45b34015801a 0x25b44ea827d195e))) (q (q (w 0x1c5c38c871f0f26 0x207c00a80030556 0x13a400080370036 0x2429e8933001a) (w 0x18ac2b88038802b 0x11cc2dd803b028a 0xd400c800f0346 0x2405b84c3007a)) (q (w 0x3400e893f0c42 0x4476850911fe 0xc00a890f128e 0x3440dc86c8802b) (w 0x3d424880611aae 0xcb400a881f0022 0x4499853d11da 0x36004800d09d2)))) (q (q (q (w 0x340668fa911d9 0x6944a340098012 0x3600180091252 0x2c400780b51e39) (w 0x2c17b8a770776 0x2af44a286370132 0x251c48e89330002 0x3449f88ff1252)) (q (w 0xc00380090872 0x1f3c03387fc8003 0x44878005128a 0x244a3891d0872) (w 0x1c006893f11fe 0x32540a340018006 0x10e41968259121e 0x24a430f891d128a))) (q (q (w 0x3449f89470012 0x1c0018001103e 0xc0b584388007 0x3449f8001103e) (w 0x60038009123a 0x28c44b983b10d5d 0x2421c842f0026 0x3449f8001123a)) (q (w 0x1d40508075000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h106 h111 h122 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3917,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1190,Z2052,(R u57 Z2928 57)⟩,⟨⟨Z333,Z4036,Z333,Z333⟩,Z1470,Z2340,Z3317⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4131,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R (R Z1628 u28 28) u64 64),(R Z2589 u122 122),Z3577⟩,⟨(R Z983 u91 91),(R u101 Z1889 101),Z2776,Z3764⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1222,(R Z2112 u106 106),(R u121 Z3037 121)⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,Z1511,Z2365,Z3372⟩,⟨⟨(R (R u79 Z772 79) u111 111),Z4147,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2620 u59 59),Z3619⟩,⟨(R u85 Z1061 85),(R u37 Z1915 37),Z2806,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1282 u91 91),Z2205,(R u121 Z3150 121)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4087,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1539,(R Z2406 u15 15),Z3451⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4163,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u36 Z1770 36),(R u36 Z2659 36),Z3670⟩,⟨(R u21 Z1086 21),(R u37 Z1961 37),Z2849,Z3835⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R Z4017 u20 20),(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2287 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4115 u106 106),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,(R u27 Z1560 27),(R (R Z2485 u111 111) u128 128),Z3525⟩,⟨Z923,(R u36 Z1825 36),(R u37 (R u21 Z2710 21) 37),Z3724⟩,⟨(R u21 Z1143 21),(R u36 Z2017 36),Z2882,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1202,(R Z2059 u100 100),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z346 79),Z4041,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1484 85),Z2344,Z3322⟩,⟨⟨Z718,Z4135,Z718,Z718⟩,(R u92 Z1633 92),Z2594,Z3591⟩,⟨(R u92 Z1023 92),(R u101 Z1895 101),Z2791,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3983,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1226,(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R Z429 u10 10),Z4073,(R Z429 u10 10),(R Z429 u10 10)⟩,Z1515,Z2375,Z3395⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R Z4151 u60 60),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,(R u36 Z1724 36),Z2636,Z3651⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),Z2814,Z3820⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2218 u111 111),Z3178⟩,⟨⟨(R u27 (R u12 Z520 12) 27),Z4091,(R u27 (R u12 Z520 12) 27),(R u27 (R u12 Z520 12) 27)⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3488⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4167,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u36 Z1775 36),Z2677,Z3696⟩,⟨(R u85 Z1107 85),(R u37 Z1972 37),Z2854,Z3854⟩⟩,⟨⟨⟨Z258,(R (R Z4023 u20 20) u106 106),Z258,Z258⟩,(R u92 Z1431 92),(R u101 Z2310 101),Z3231⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4119 u106 106),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R Z1577 u15 15),(R u57 Z2490 57),Z3547⟩,⟨Z928,(R u36 Z1837 36),(R u101 (R u85 Z2736 85) 101),Z3749⟩,⟨(R u85 Z1156 85),(R u36 Z2023 36),Z2889,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3950 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1214,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z366,Z4045,Z366,Z366⟩,(R u85 Z1493 85),Z2348,Z3328⟩,⟨⟨Z722,Z4139,Z722,Z722⟩,(R Z1656 u128 128),Z2604,Z3603⟩,⟨(R u92 Z1033 92),(R u37 Z1906 37),Z2795,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3989,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2181,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1519,Z2383,Z3434⟩,⟨⟨(R u79 Z811 79),Z4155,(R u79 Z811 79),(R u79 Z811 79)⟩,(R u36 Z1728 36),Z2643,Z3656⟩,⟨Z1076,(R u101 Z1938 101),Z2826,Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1316 92),(R Z2222 u111 111),(R Z3183 u58 58)⟩,⟨⟨(R u27 Z532 27),Z4096,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1547,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3501⟩,⟨Z883,Z1809,Z2684,Z3712⟩,⟨Z1128,(R u101 Z1987 101),Z2859,Z3873⟩⟩,⟨⟨⟨Z284,(R Z4027 u20 20),Z284,Z284⟩,(R u92 (R (R Z1441 u76 76) u91 91) 92),(R Z2325 u111 111),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z651,(R Z4123 u106 106),Z651,Z651⟩,Z1588,Z2541,Z3564⟩,⟨Z932,(R (R u36 Z1842 36) u44 44),Z2753,Z3755⟩,⟨(R u85 Z1166 85),(R u36 Z2029 36),(R Z2909 u128 128),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3954,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1218,(R u57 Z2083 57),(R u121 Z3026 121)⟩,⟨⟨Z383,Z4049,Z383,Z383⟩,Z1503,Z2353,Z3336⟩,⟨⟨(R u79 Z761 79),Z4143,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3615⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),Z2799,Z3789⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2194 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z491,Z4083,Z491,Z491⟩,Z1530,Z2390,Z3441⟩,⟨⟨Z818,Z4159,Z818,Z818⟩,(R (R Z1759 u100 100) u106 106),Z2647,Z3663⟩,⟨(R u21 Z1080 21),Z1957,Z2839,Z3830⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,(R u27 Z1352 27),(R (R (R Z2275 u76 76) u100 100) u106 106),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),Z4100,(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,Z1553,Z2479,Z3519⟩,⟨(R Z905 u20 20),(R Z1814 u100 100),(R Z2694 u100 100),Z3718⟩,⟨(R u21 Z1133 21),(R u101 Z2000 101),Z2872,Z3878⟩⟩,⟨⟨⟨Z291,(R (R Z4031 u20 20) u60 60),Z291,Z291⟩,(R u21 Z1449 21),Z2333,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z671,Z4127,Z671,Z671⟩,(R Z1601 u91 91),(R Z2565 u58 58),Z3570⟩,⟨(R Z959 u20 20),(R u37 Z1878 37),Z2767,Z3760⟩,⟨(R u85 Z1170 85),Z2045,(R u57 Z2924 57),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3941,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1191,Z2053,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4037,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1475 85),Z2341,Z3318⟩,⟨⟨Z698,Z4132,Z698,Z698⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2591 u122 122),Z3578⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),Z2777,Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1223,Z2122,(R u121 Z3039 121)⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,Z1512,Z2369,Z3375⟩,⟨⟨(R (R u79 Z773 79) u111 111),Z4148,(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,(R u101 (R u65 Z1704 65) 101),Z2626,Z3620⟩,⟨(R u85 Z1062 85),Z1931,Z2811,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1288,Z2206,Z3155⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,Z1540,(R Z2408 u15 15),Z3454⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4164,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u36 Z1771 36),(R (R Z2669 u20 20) u60 60),Z3672⟩,⟨(R u85 Z1103 85),(R u37 Z1969 37),Z2850,Z3839⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4019 u20 20),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2290 37),Z3211⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R Z4116 u106 106),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1562,(R (R Z2486 u111 111) u128 128),Z3540⟩,⟨Z924,(R u36 Z1828 36),(R u37 (R u21 Z2716 21) 37),Z3742⟩,⟨(R u21 Z1144 21),Z2019,(R Z2883 u64 64),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1203 u20 20),(R Z2060 u100 100),(R u121 Z2939 121)⟩,⟨⟨(R Z349 u69 69),Z4042,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1487 85),Z2345,Z3323⟩,⟨⟨Z719,Z4136,Z719,Z719⟩,(R u92 Z1637 92),Z2598,Z3593⟩,⟨(R u92 Z1026 92),(R u101 Z1898 101),Z2792,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1227,(R (R Z2142 u10 10) u58 58),Z3105⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1516,(R Z2376 u106 106),Z3410⟩,⟨⟨(R u79 Z805 79),Z4152,(R u79 Z805 79),(R u79 Z805 79)⟩,(R u36 Z1725 36),Z2639,Z3652⟩,⟨(R u85 Z1068 85),(R u101 Z1935 101),Z2815,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2219 u111 111),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u12 Z521 12),Z4092,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1544,(R (R Z2457 u16 16) u44 44),Z3491⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2678,Z3707⟩,⟨(R u85 Z1109 85),(R u37 Z1974 37),Z2855,Z3861⟩⟩,⟨⟨⟨Z262,(R Z4024 u20 20),Z262,Z262⟩,(R u92 Z1433 92),(R u101 Z2311 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z645 79),(R Z4120 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u79 Z1582 79),Z2511,Z3550⟩,⟨Z929,(R (R u36 Z1839 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3752⟩,⟨(R u85 Z1157 85),Z2025,Z2897,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1215,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨Z372,Z4046,Z372,Z372⟩,Z1496,Z2349,Z3331⟩,⟨⟨Z723,Z4140,Z723,Z723⟩,Z1659,Z2607,Z3610⟩,⟨(R u92 Z1035 92),(R u37 Z1907 37),Z2796,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3991,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1242 57),Z2188,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z449 65),Z4078,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1524,Z2385,Z3436⟩,⟨⟨(R u79 Z812 79),(R Z4156 u60 60),(R u79 Z812 79),(R u79 Z812 79)⟩,Z1729,Z2644,Z3658⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),Z2829,Z3827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1325 92),Z2255,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z551 79),(R Z4097 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1548,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3505⟩,⟨Z901,Z1810,Z2686,Z3713⟩,⟨Z1129,(R u101 Z1988 101),Z2863,Z3874⟩⟩,⟨⟨⟨Z287,(R Z4028 u20 20),Z287,Z287⟩,(R u92 (R (R Z1443 u76 76) u91 91) 92),Z2329,(R Z3237 u59 59)⟩,⟨⟨(R u79 Z657 79),Z4124,(R u79 Z657 79),(R u79 Z657 79)⟩,(R u79 Z1589 79),Z2554,Z3566⟩,⟨Z936,(R (R u36 Z1843 36) u44 44),Z2764,Z3756⟩,⟨(R u85 Z1167 85),(R u36 Z2030 36),(R Z2910 u128 128),Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1219,(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨⟨Z400,Z4065,Z400,Z400⟩,Z1504,Z2354,Z3337⟩,⟨⟨(R u79 Z762 79),Z4144,(R u79 Z762 79),(R u79 Z762 79)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),Z3616⟩,⟨(R u21 Z1050 21),(R u37 Z1911 37),Z2802,Z3791⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z502,Z4084,Z502,Z502⟩,Z1532,Z2394,Z3445⟩,⟨⟨Z819,Z4160,Z819,Z819⟩,(R (R Z1760 u100 100) u106 106),Z2648,Z3665⟩,⟨(R u21 Z1081 21),Z1958,Z2840,Z3831⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,(R u27 Z1355 27),Z2276,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4101,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,(R u27 Z1554 27),(R (R Z2482 u111 111) u128 128),Z3521⟩,⟨(R Z906 u20 20),(R u36 Z1819 36),(R Z2696 u100 100),Z3719⟩,⟨(R u21 Z1140 21),(R Z2009 u111 111),Z2875,Z3879⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4032 u20 20),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1452 21),Z2335,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4128,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,Z1606,(R Z2567 u58 58),Z3572⟩,⟨Z969,(R u37 Z1879 37),Z2768,Z3761⟩,⟨(R u85 Z1171 85),Z2046,(R u57 Z2925 57),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3942,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1196,Z2057,(R u121 Z2935 121)⟩,⟨⟨(R u79 Z335 79),(R Z4039 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1481 85),Z2342,Z3319⟩,⟨⟨Z706,Z4133,Z706,Z706⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3579⟩,⟨(R u92 Z1017 92),(R u101 Z1891 101),Z2778,Z3774⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3981 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1224,(R (R Z2138 u44 44) u58 58),(R u92 Z3087 92)⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,Z1513,Z2370,Z3378⟩,⟨⟨(R (R u79 Z774 79) u111 111),Z4149,(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,Z1712,Z2630,Z3644⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),Z2812,Z3816⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1309 u10 10) u28 28),Z2211,Z3158⟩,⟨⟨(R u27 (R u12 Z515 12) 27),Z4089,(R u27 (R u12 Z515 12) 27),(R u27 (R u12 Z515 12) 27)⟩,Z1541,Z2435,Z3456⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u36 Z1773 36),Z2674,Z3680⟩,⟨(R u85 Z1104 85),(R u37 Z1970 37),Z2851,Z3840⟩⟩,⟨⟨⟨Z173,(R Z4020 u20 20),Z173,Z173⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u37 Z2291 37),Z3225⟩,⟨⟨Z618,(R Z4117 u106 106),Z618,Z618⟩,(R u27 Z1566 27),(R Z2487 u128 128),Z3545⟩,⟨Z925,(R u36 Z1831 36),(R u37 (R u21 Z2719 21) 37),Z3746⟩,⟨(R u21 Z1145 21),Z2020,(R Z2884 u64 64),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1205 u20 20),Z2064,(R u121 Z2940 121)⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,(R u85 Z1488 85),Z2346,Z3325⟩,⟨⟨Z720,Z4137,Z720,Z720⟩,(R u92 Z1643 92),Z2600,Z3601⟩,⟨(R u92 Z1029 92),(R u101 (R Z1904 u69 69) 101),Z2793,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3987,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1228,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z437 65),Z4075,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1517,(R Z2377 u106 106),Z3432⟩,⟨⟨(R u79 Z806 79),Z4153,(R u79 Z806 79),(R u79 Z806 79)⟩,(R u36 Z1726 36),Z2641,Z3653⟩,⟨(R u85 Z1069 85),(R u101 Z1936 101),Z2823,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1313 u10 10) u58 58),Z2220,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u27 (R u12 Z522 12) 27),Z4093,(R u27 (R u12 Z522 12) 27),(R u27 (R u12 Z522 12) 27)⟩,Z1545,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,Z2680,Z3708⟩,⟨(R u85 Z1111 85),Z1983,Z2856,Z3866⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4025 u20 20),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 Z1435 92),(R u101 Z2320 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z647 79),(R (R Z4121 u60 60) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,Z1583,(R u121 Z2516 121),Z3551⟩,⟨Z930,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3753⟩,⟨(R u85 Z1158 85),Z2026,(R Z2906 u128 128),(R Z3900 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3952,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1216,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨⟨(R Z378 u16 16),(R Z4047 u60 60),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1500,Z2350,Z3333⟩,⟨⟨(R u79 Z751 79),Z4141,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2610,Z3613⟩,⟨Z1038,(R u37 Z1908 37),Z2797,Z3786⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z450 65),(R Z4081 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1525,Z2387,Z3437⟩,⟨⟨(R u79 Z813 79),(R Z4157 u60 60),(R u79 Z813 79),(R u79 Z813 79)⟩,Z1732,Z2645,Z3660⟩,⟨(R u21 Z1078 21),(R u101 Z1940 101),Z2837,Z3828⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1328 92),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3192⟩,⟨⟨(R u79 Z556 79),(R Z4098 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1549,Z2472,Z3506⟩,⟨Z903,Z1811,Z2688,Z3715⟩,⟨(R u21 Z1130 21),(R u101 Z1996 101),Z2866,Z3875⟩⟩,⟨⟨⟨Z288,(R Z4029 u20 20),Z288,Z288⟩,(R u92 (R (R Z1444 u76 76) u91 91) 92),Z2330,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u79 Z660 79),Z4125,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u79 Z1595 79),(R Z2562 u58 58),Z3568⟩,⟨(R u27 Z954 27),(R (R u36 Z1844 36) u44 44),Z2765,Z3758⟩,⟨(R u85 Z1168 85),Z2031,(R Z2911 u128 128),(R Z3907 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3957,Z35,Z35⟩,Z1220,(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨⟨Z401,Z4066,Z401,Z401⟩,Z1506,Z2358,Z3339⟩,⟨⟨(R u79 Z764 79),(R Z4145 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3617⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1912 37),Z2803,Z3792⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u121 Z1271 121),(R Z2196 u59 59),(R u121 Z3143 121)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4085,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1533,Z2399,Z3446⟩,⟨⟨Z823,Z4161,Z823,Z823⟩,(R (R Z1762 u100 100) u106 106),(R u36 Z2650 36),Z3666⟩,⟨(R u21 Z1083 21),(R u37 Z1959 37),Z2841,Z3832⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4015,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u27 Z1358 27),(R u37 Z2278 37),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4102,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1557,(R Z2483 u111 111),Z3522⟩,⟨Z920,(R u36 Z1821 36),(R Z2698 u100 100),Z3721⟩,⟨(R u21 Z1141 21),Z2011,(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R Z4033 u20 20),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1461 21),Z2336,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4129,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,Z1608,Z2568,Z3574⟩,⟨Z972,(R u37 Z1882 37),Z2770,Z3762⟩,⟨Z1180,Z2047,(R u57 Z2926 57),(R Z3915 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3943 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1197,(R Z2058 u100 100),(R u121 Z2936 121)⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1482 85),Z2343,Z3321⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2593 u122 122),Z3589⟩,⟨(R u92 Z1020 92),(R u101 Z1894 101),Z2790,Z3775⟩⟩,⟨⟨⟨(R Z61 u10 10),(R Z3982 u20 20),(R Z61 u10 10),(R Z61 u10 10)⟩,Z1225,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u92 Z3098 92)⟩,⟨⟨(R u1 Z417 1),Z4072,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1514,Z2371,Z3385⟩,⟨⟨(R (R u79 Z775 79) u111 111),Z4150,(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,(R u36 Z1723 36),Z2633,Z3645⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),Z2813,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1310 u28 28) u58 58),(R Z2217 u111 111),Z3167⟩,⟨⟨(R u12 Z516 12),Z4090,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1542,Z2437,Z3458⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u36 Z1774 36),Z2675,Z3684⟩,⟨(R u85 Z1106 85),(R u37 Z1971 37),Z2852,Z3841⟩⟩,⟨⟨⟨Z179,(R Z4021 u20 20),Z179,Z179⟩,(R (R u27 Z1367 27) u59 59),(R u37 Z2296 37),Z3227⟩,⟨⟨(R (R Z640 u5 5) u15 15),(R Z4118 u106 106),(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u27 Z1571 27),Z2488,Z3546⟩,⟨Z927,(R u36 Z1834 36),(R u37 (R u21 Z2720 21) 37),Z3747⟩,⟨Z1154,(R u36 Z2022 36),(R Z2885 u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1213,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨⟨Z359,Z4044,Z359,Z359⟩,(R u85 Z1490 85),Z2347,Z3327⟩,⟨⟨Z721,(R Z4138 u60 60),Z721,Z721⟩,(R u92 Z1644 92),Z2601,Z3602⟩,⟨(R u92 Z1030 92),Z1905,Z2794,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3988,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1235,Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z443 65),(R Z4076 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1518,(R Z2380 u106 106),Z3433⟩,⟨⟨(R u79 Z807 79),Z4154,(R u79 Z807 79),(R u79 Z807 79)⟩,(R u36 Z1727 36),Z2642,Z3654⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),Z2824,Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R Z2221 u111 111),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4095,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1546,(R (R Z2459 u16 16) u64 64),Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2682,Z3710⟩,⟨(R u85 Z1112 85),(R u101 Z1985 101),Z2858,Z3868⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4026 u20 20),(R Z271 u5 5),(R Z271 u5 5)⟩,(R u92 Z1438 92),(R u101 Z2322 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z648 79),(R Z4122 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u79 Z1587 79),Z2537,Z3563⟩,⟨Z931,(R u36 Z1841 36),(R u101 (R u85 Z2746 85) 101),Z3754⟩,⟨(R u85 Z1159 85),(R u36 Z2028 36),(R Z2907 u128 128),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3953,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1217,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z381,Z4048,Z381,Z381⟩,Z1501,Z2351,Z3335⟩,⟨⟨(R u79 Z756 79),Z4142,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3614⟩,⟨(R u21 Z1044 21),(R u37 Z1909 37),Z2798,Z3787⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3995 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2193 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z455,(R Z4082 u106 106),Z455,Z455⟩,Z1529,Z2388,Z3439⟩,⟨⟨Z817,Z4158,Z817,Z817⟩,Z1757,Z2646,Z3661⟩,⟨(R u21 Z1079 21),(R u101 Z1941 101),Z2838,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1339 u122 122),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3204⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z4099,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,Z1552,Z2474,Z3517⟩,⟨(R Z904 u20 20),(R Z1813 u100 100),Z2691,Z3716⟩,⟨(R u21 Z1131 21),(R u101 Z1997 101),Z2869,Z3876⟩⟩,⟨⟨⟨Z289,(R Z4030 u20 20),Z289,Z289⟩,Z1447,Z2332,(R Z3259 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u79 Z1599 79),(R Z2563 u58 58),Z3569⟩,⟨(R u27 Z956 27),(R u37 Z1875 37),Z2766,Z3759⟩,⟨(R u85 Z1169 85),Z2035,(R u57 Z2923 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3958 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1221,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨⟨Z402,(R Z4068 u106 106),Z402,Z402⟩,Z1507,Z2359,Z3341⟩,⟨⟨(R u79 Z767 79),Z4146,(R u79 Z767 79),(R u79 Z767 79)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2619 u59 59),Z3618⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),Z2804,Z3799⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u121 Z1280 121),Z2198,(R u121 Z3144 121)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4086,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1536,(R Z2404 u15 15),Z3449⟩,⟨⟨Z830,(R Z4162 u60 60),Z830,Z830⟩,Z1765,(R u36 Z2653 36),Z3668⟩,⟨(R u21 Z1085 21),(R u37 Z1960 37),Z2842,Z3833⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4016,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2285 37),(R Z3209 u122 122)⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R Z4114 u106 106),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,(R u27 Z1558 27),(R (R Z2484 u111 111) u128 128),Z3524⟩,⟨Z922,(R u36 Z1822 36),Z2700,Z3722⟩,⟨(R u21 Z1142 21),(R u36 Z2016 36),(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4035,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1467 21),Z2339,(R Z3263 u111 111)⟩,⟨⟨(R (R Z694 u10 10) u16 16),(R Z4130 u60 60),(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,(R (R Z1627 u16 16) u28 28),(R Z2588 u122 122),Z3575⟩,⟨Z981,(R u37 (R Z1888 u5 5) 37),Z2771,Z3763⟩,⟨Z1182,Z2051,(R u57 Z2927 57),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
