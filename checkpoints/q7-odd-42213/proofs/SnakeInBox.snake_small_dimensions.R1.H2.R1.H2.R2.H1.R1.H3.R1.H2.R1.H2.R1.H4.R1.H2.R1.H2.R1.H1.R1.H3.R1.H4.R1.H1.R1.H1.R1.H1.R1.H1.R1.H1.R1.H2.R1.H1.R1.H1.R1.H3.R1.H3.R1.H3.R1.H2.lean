import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436374118) (lf 57349) (lf 57349)) (lf 11879686309) (lf 1925327) (lf 1859763)) (node (node (lf 112710479093893) (lf 15033983072) (lf 112710479093893) (lf 112710479093893)) (lf 1482805) (lf 120960776290500) (lf 3293455)) (node (lf 990895282853224602) (lf 68723839311925) (lf 69825364451415) (lf 3293509)) (node (lf 30239724216359) (lf 106115691389089) (lf 130857387475110) (lf 3187075))) (node (node (node (lf 303109) (lf 117659019165736) (lf 303109) (lf 303109)) (lf 7449468967) (lf 15906480325) (lf 16980598971)) (node (node (lf 10035244958226898321416) (lf 126458199326806) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 170428463505446) (lf 16711885015) (lf 3227943)) (node (lf 999903581216882830) (lf 139101174472885) (lf 17114587355) (lf 3178833)) (node (lf 100617059360903) (lf 1728707) (lf 68726792429613) (lf 92368640737296))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 16040714439) (lf 139104999932092)) (node (node (lf 434195) (lf 16644866148) (lf 434195) (lf 434195)) (lf 136901614297257) (lf 68725987057755) (lf 3178801)) (node (lf 811043) (lf 69823350956079) (lf 1013431976714698912) (lf 3408225)) (node (lf 101716705222823) (lf 5839052807) (lf 69826438291503) (lf 98966515908636))) (node (node (node (lf 2751602697) (lf 138550679928886) (lf 2751602697) (lf 2751602697)) (lf 12953460905) (lf 14027432081) (lf 3162371)) (node (node (lf 14698127515) (lf 139654889193596) (lf 14698127515) (lf 14698127515)) (lf 12685107379) (lf 16980386013) (lf 3440955)) (node (lf 99517413531813) (lf 140200551866551) (lf 125909249589412) (lf 3506535)) (node (lf 1532077) (lf 7047094281) (lf 15973843120) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 1925283) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 5436448837) (lf 2039992)) (node (node (lf 1171471) (lf 15436636262) (lf 1171471) (lf 1171471)) (lf 103915996995749) (lf 14765719748) (lf 3375385)) (node (lf 12819112091) (lf 68723570810925) (lf 12913288357382577635406) (lf 3408201)) (node (lf 56627600613383) (lf 869299194305118384) (lf 7047274537) (lf 3416479))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 8707854109071898083468) (lf 9372081034554964132026)) (node (node (lf 6493974569610265067656) (lf 138552827412566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107859607) (lf 1794139) (lf 3408169)) (node (lf 12953329809) (lf 103915996946589) (lf 17114587343) (lf 3424599)) (node (lf 6715398561535624495238) (lf 6778560517) (lf 16980484325) (lf 9664225296))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 16040714383) (lf 69826438225983)) (node (node (lf 1243022086335774724) (lf 15772467302) (lf 1243022086335774724) (lf 1243022086335774724)) (lf 136902151184553) (lf 53332555702301) (lf 3375413)) (node (lf 1859747) (lf 11732696719620923932718) (lf 6913040483) (lf 3514795)) (node (lf 6789194545579406164104) (lf 56630687883271) (lf 17114718439) (lf 13087506460))) (node (node (node (lf 79174032212100) (lf 117660629778496) (lf 79174032212100) (lf 79174032212100)) (lf 1466419) (lf 6107619411) (lf 3252619)) (node (lf 14698111123) (lf 16845889723) (lf 139103322218653) (lf 3277119)) (node (lf 125906229469349) (lf 17114325175) (lf 57731273252903) (lf 3342701)) (node (lf 1925295) (lf 1477237857751449608) (lf 15839396016) (lf 12885426211)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 6241755205) (lf 2056315)) (node (node (lf 11745239183) (lf 2031683) (lf 11745239183) (lf 11745239183)) (lf 101167217918116) (lf 188022327492678) (lf 3490073)) (node (lf 14966546583) (lf 106115557187765) (lf 123710025162959) (lf 3539273)) (node (lf 88859811084653856798556166) (lf 869298094524989600) (lf 876643) (lf 3359103))) (node (node (node (lf 13221798021) (lf 139649252048936) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 7449747535) (lf 1711436586065690684)) (node (node (lf 7674638256168252850312) (lf 15033262176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 828762948696850582) (lf 14967087323) (lf 3522857)) (node (lf 123705863938193) (lf 7084401006900703232156) (lf 1585320401457348688) (lf 3178845)) (node (lf 1384489) (lf 125907840311429) (lf 16980484269) (lf 125353990062096))) (node (node (node (lf 1140924423) (lf 13087719478) (lf 1140924423) (lf 1140924423)) (lf 12953460911) (lf 6510223437) (lf 1720444884026638398)) (node (node (lf 12282159239) (lf 2031723) (lf 12282159239) (lf 12282159239)) (lf 1116998273120780456) (lf 12839492372788972978204) (lf 3506485)) (node (lf 55528357437477) (lf 140200686117051) (lf 13134568226422340206660) (lf 3424613)) (node (lf 828759099802173576) (lf 127007486173319) (lf 17114718383) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 12885778496) (lf 1155085) (lf 1155085)) (lf 3959873587) (lf 1794259) (lf 3350935)) (node (lf 6241624093) (lf 1548349) (lf 139103053652125) (lf 3408193)) (node (lf 125905692565637) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3309935)) (node (lf 1417261) (lf 745551) (lf 811091) (lf 1597603)))) (node (node (node (node (lf 873787397950718084) (lf 100066832859176) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 14027432133) (lf 8523833435)) (node (node (lf 13892968591) (lf 17046683715) (lf 13892968591) (lf 13892968591)) (lf 34638307680295) (lf 999917878962176150) (lf 3178789)) (node (lf 999887088542466190) (lf 139100906021045) (lf 15101321423) (lf 3260747)) (node (lf 127005338443943) (lf 680003) (lf 1925347) (lf 3506559))) (node (node (node (lf 4764803079) (lf 13087703092) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 14027448519) (lf 139105067180221)) (node (node (lf 12013756563) (lf 139653010145376) (lf 12013756563) (lf 12013756563)) (lf 101717107974313) (lf 14698569883) (lf 3260715)) (node (lf 1335331) (lf 35738356244535) (lf 193520556802128) (lf 3211615)) (node (lf 10920940888539839889416) (lf 5839118407) (lf 130307497500845) (lf 139647641436176))) (node (node (node (lf 2751537157) (lf 126456051843126) (lf 2751537157) (lf 2751537157)) (lf 11879686313) (lf 12396644407632502292496) (lf 140204511707326)) (node (node (lf 2293768) (lf 17046683755) (lf 2293768) (lf 2293768)) (lf 4094124083) (lf 16980353243) (lf 3424567)) (node (lf 55528357404677) (lf 12953575599) (lf 125909316706469) (lf 3359079)) (node (lf 876589) (lf 1035941177349128326) (lf 140203773255855) (lf 138548935098396))) (node (node (node (lf 112709673787525) (lf 139650862661696) (lf 112709673787525) (lf 112709673787525)) (lf 12148170899) (lf 14698569875) (lf 3514795)) (node (lf 121506572230797) (lf 68723570860085) (lf 69825498701915) (lf 3522881)) (node (lf 8412490009117514285188) (lf 175926223011888) (lf 131407143297191) (lf 3391859)) (node (lf 4094009381) (lf 1794253) (lf 2056419) (lf 15033720928))))) (node (node (node (node (node (lf 155655) (lf 876579) (lf 155655) (lf 155655)) (lf 12685025453) (lf 1794243) (lf 1728691)) (node (node (lf 112711552966797) (lf 15301640259) (lf 112711552966797) (lf 112711552966797)) (lf 4094074917) (lf 14765719762) (lf 3457297)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 69825364418639) (lf 3342661)) (node (lf 56628003282983) (lf 106115557171377) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 565253) (lf 123156577386536) (lf 565253) (lf 565253)) (lf 4228243471) (lf 13758931085) (lf 17114816731)) (node (node (lf 10035389090457605750796) (lf 14362173526) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1396149973036711974) (lf 136904298930391) (lf 3309863)) (node (lf 10805813393) (lf 106115557073053) (lf 140202699579599) (lf 3342675)) (node (lf 127005875364007) (lf 1859779) (lf 68726792233005) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 13893165199) (lf 1139548160517701820)) (node (node (lf 237573) (lf 138553766936676) (lf 237573) (lf 237573)) (lf 106115288703145) (lf 53332555816989) (lf 3211569)) (node (lf 1351843) (lf 69823216705591) (lf 1013431976446263456) (lf 3440993)) (node (lf 101716168335497) (lf 6912794631) (lf 69826438094895) (lf 100066027552796))) (node (node (node (lf 335881) (lf 139650191573046) (lf 335881) (lf 335881)) (lf 11879653521) (lf 15101206673) (lf 3187075)) (node (lf 120407060603027) (lf 12685107355) (lf 15101304989) (lf 3277117)) (node (lf 95119098552453) (lf 17114325179) (lf 1062975421309026468) (lf 3539303)) (node (lf 1925293) (lf 1477237857751449668) (lf 130857723101360) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 2031651) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 6241787981) (lf 16711876792)) (node (node (lf 1216014783430647814) (lf 876611) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103916265447589) (lf 1761367) (lf 3408153)) (node (lf 14966595739) (lf 68723570810909) (lf 123710025195735) (lf 3424585)) (node (lf 56628540203047) (lf 869299194305118368) (lf 7047258153) (lf 3441021))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 1695823) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 139652339056726) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015642742935) (lf 6376104027) (lf 3424553)) (node (lf 15100813457) (lf 139100905971885) (lf 1843297) (lf 3473751)) (node (lf 8486322024707362447522) (lf 11953940561512599404548) (lf 15906676941) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 8781650092566125265038) (lf 1720444884832075870)) (node (node (lf 12282159251) (lf 16644882534) (lf 12282159251) (lf 12282159251)) (lf 864792845495992488) (lf 68725987057693) (lf 3391797)) (node (lf 1351717) (lf 11732696719070832541742) (lf 15504023779) (lf 3539297)) (node (lf 828759099802173604) (lf 98531217821735768159698950) (lf 16040911055) (lf 117658213859356))) (node (node (node (lf 92368171745412) (lf 123158187999296) (lf 92368171745412) (lf 92368171745412)) (lf 3691421747) (lf 5839151123) (lf 3260675)) (node (lf 14698373275) (lf 12550824091) (lf 16980353229) (lf 3309887)) (node (lf 125905424130181) (lf 17114325167) (lf 61029808365607) (lf 3211631)) (node (lf 1532067) (lf 1477237857751433224) (lf 1007715) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 17046683683) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 7315497029) (lf 8523849851)) (node (node (lf 13892722831) (lf 2031811) (lf 13892722831) (lf 13892722831)) (lf 103366241173668) (lf 188022797295686) (lf 3522841)) (node (lf 14966546575) (lf 106115557187741) (lf 140202833862871) (lf 3162443)) (node (lf 88859811120685952352403462) (lf 1597507) (lf 1007723) (lf 3383707))) (node (node (node (lf 882795696314450053) (lf 100067638165556) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040452239) (lf 6375989319) (lf 1711436586065559612)) (node (node (lf 7674638256168252833928) (lf 15772418144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855785096552431766) (lf 16846135515) (lf 3162411)) (node (lf 123708011454621) (lf 9298023808194401697964) (lf 193520556818524) (lf 3277149)) (node (lf 26940786663461) (lf 15369543813) (lf 15906480301) (lf 126453501706256))) (node (node (node (lf 2751537159) (lf 117659958689846) (lf 2751537159) (lf 2751537159)) (lf 11879702673) (lf 5436448785) (lf 140204578824415)) (node (node (lf 14429642887) (lf 2031851) (lf 14429642887) (lf 14429642887)) (lf 1116998273120764072) (lf 15101305051) (lf 3522869)) (node (lf 55528894308389) (lf 106115691372719) (lf 13134568226422340206628) (lf 3457381)) (node (lf 828759099802157192) (lf 127008023044231) (lf 16040714415) (lf 10469859356))) (node (node (node (lf 24740957921293) (lf 15772155968) (lf 24740957921293) (lf 24740957921293)) (lf 3691405331) (lf 1728659) (lf 3416479)) (node (lf 10478164998020038606860) (lf 35738222026805) (lf 9298167940976811278492) (lf 3440961)) (node (lf 125906229436549) (lf 1441187619047702576) (lf 13208337187768711561254) (lf 3342703)) (node (lf 3288703013) (lf 12175328519692063703106) (lf 811059) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 105564391079976) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 14832771277) (lf 8523833403)) (node (node (lf 927837190414786694) (lf 17047249022) (lf 927837190414786694) (lf 927837190414786694)) (lf 1396149973036711974) (lf 972895731106496662) (lf 3309861)) (node (lf 999903581619568790) (lf 139100906021021) (lf 17114603743) (lf 3293515)) (node (lf 100616656707719) (lf 811075) (lf 2056427) (lf 3539327))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 14966989007) (lf 139105067049149)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 16846119067) (lf 3309867)) (node (lf 303139) (lf 69823350956091) (lf 123710025179345) (lf 3293535)) (node (lf 10920940892388331929608) (lf 6912860231) (lf 9298226494919463764140) (lf 10469269532))) (node (node (node (lf 73733) (lf 12214689846) (lf 73733) (lf 73733)) (lf 106114751766673) (lf 15101206735) (lf 140204511576254)) (node (node (lf 1270064574820999186) (lf 17047576702) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 4228341787) (lf 14832853149) (lf 3473719)) (node (lf 55528894275589) (lf 140200686117039) (lf 130307497435301) (lf 3408231)) (node (lf 483375) (lf 1035945575395639430) (lf 9372022478413690945710) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 12550856883) (lf 14832836819) (lf 3547567)) (node (lf 121508719730843) (lf 68723570860061) (lf 53332690001999) (lf 3547567)) (node (lf 8412526037914533249156) (lf 106115691421873) (lf 130857387704518) (lf 3506547)) (node (lf 7315234853) (lf 1925325) (lf 2056403) (lf 15301640227))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925155) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 1053962173398220994) (lf 137454121795762)) (node (node (lf 918828891648401540) (lf 15302418532) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136125476) (lf 14497235140) (lf 3522833)) (node (lf 990895282651873420) (lf 68723839311917) (lf 12913153249393756520526) (lf 3227975)) (node (lf 30239321546759) (lf 106115557105825) (lf 7047274597) (lf 3375485))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 15906611405) (lf 17114816699)) (node (node (lf 10035389090457605750792) (lf 15772336214) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101717107957927) (lf 16711950553) (lf 3326247)) (node (lf 12953329821) (lf 139101174472877) (lf 14967038159) (lf 3359063)) (node (lf 127005338427527) (lf 1613893) (lf 13429720636300764741676) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 11215841098488869093392) (lf 16040845519) (lf 139104060407996)) (node (node (lf 434205) (lf 139653278580836) (lf 434205) (lf 434205)) (lf 136902151184565) (lf 68725718605853) (lf 3309873)) (node (lf 1368227) (lf 69823216672815) (lf 1013430876934635680) (lf 3473761)) (node (lf 101716705222821) (lf 56630687948871) (lf 13503516619794991923246) (lf 105563585773596))) (node (node (node (lf 92918464454791) (lf 12885450816) (lf 92918464454791) (lf 92918464454791)) (lf 12953460881) (lf 1008921229322190992) (lf 3195139)) (node (lf 120409073885339) (lf 16845873339) (lf 139103322218701) (lf 3162431)) (node (lf 125905692598437) (lf 12819292335) (lf 129757741613220) (lf 3178861)) (node (lf 1433763) (lf 1477224662940811272) (lf 130857723101360) (lf 12214255651)))) (node (node (node (node (lf 1597573) (lf 2031779) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 7315529805) (lf 16711876792)) (node (node (lf 9731956871) (lf 1925187) (lf 9731956871) (lf 9731956871)) (lf 846777897163571364) (lf 1540282755446358086) (lf 3424537)) (node (lf 12819112087) (lf 68723570745373) (lf 140202833862875) (lf 3457353)) (node (lf 56628540137479) (lf 869299194305052832) (lf 893035) (lf 3506557))) (node (node (node (lf 11074117765) (lf 16644374568) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 5436465223) (lf 68727732019293)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 855785096552530086) (lf 6241869907) (lf 3457321)) (node (lf 15101075617) (lf 139100905971869) (lf 53332690051153) (lf 3490135)) (node (lf 8486285992611741450374) (lf 15369609413) (lf 15906676909) (lf 117657408552976))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702697) (lf 1712209) (lf 1720444884832075838)) (node (node (lf 14429642899) (lf 138553901154406) (lf 14429642899) (lf 14429642899)) (lf 1116998273120780468) (lf 68725718491165) (lf 3424565)) (node (lf 29140078370853) (lf 106115691405495) (lf 8634112179769926238370) (lf 3375461)) (node (lf 792726454291169416) (lf 127008023109831) (lf 16040911023) (lf 123155772080156))) (node (node (node (lf 92368641532038) (lf 125357211287616) (lf 92368641532038) (lf 92368641532038)) (lf 3959857203) (lf 12470404365078690807826) (lf 3293443)) (node (lf 981886983818403986) (lf 16845856923) (lf 14832738461) (lf 3350935)) (node (lf 99517413499013) (lf 9371810785588751548590) (lf 61029808136231) (lf 3244399)) (node (lf 1925307) (lf 745549) (lf 1007699) (lf 548899)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 7315628109) (lf 8389615707)) (node (node (lf 11745222791) (lf 16912449603) (lf 11745222791) (lf 11745222791)) (lf 103366442524836) (lf 122610110881991) (lf 3244315)) (node (lf 14966841499) (lf 139101174472891) (lf 15101321431) (lf 3195211)) (node (lf 100617059377319) (lf 565315) (lf 1941739) (lf 3408255))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 7449731143) (lf 14020088513050138345532)) (node (node (lf 417811) (lf 16644833376) (lf 417811) (lf 417811)) (lf 855784546461073558) (lf 14832853147) (lf 3195179)) (node (lf 123708011454609) (lf 9298023808194401632412) (lf 1585320401457348688) (lf 3293533)) (node (lf 10920688686960707141640) (lf 1026932878448541828) (lf 139104127590605) (lf 16644177936))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 53331750395921) (lf 140204578693311)) (node (node (lf 14429905047) (lf 16912449643) (lf 14429905047) (lf 14429905047)) (lf 1531963) (lf 139103322218715) (lf 3359031)) (node (lf 55528088969221) (lf 12953575607) (lf 13134550210374361710628) (lf 3506533)) (node (lf 385069) (lf 1035945575865442498) (lf 140203773452495) (lf 15771861020))) (node (node (node (lf 42333143965709) (lf 16644571200) (lf 42333143965709) (lf 42333143965709)) (lf 12282405043) (lf 14698602707) (lf 3449251)) (node (lf 121506840682651) (lf 35738222026781) (lf 1826911) (lf 3473729)) (node (lf 6641602578041397330052) (lf 175926223028284) (lf 13208364209366475784230) (lf 3482023)) (node (lf 4094042157) (lf 1695949) (lf 679987) (lf 14362632278)))) (node (node (node (node (lf 73733) (lf 11274838056) (lf 73733) (lf 73733)) (lf 7449485359) (lf 15906513101) (lf 17114833147)) (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 170428463505458) (lf 999917328870719638) (lf 3326245)) (node (lf 999903581619568782) (lf 106115557138605) (lf 140202699612375) (lf 3342667)) (node (lf 127005875314855) (lf 1614019) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 35737416605737) (lf 16040730831) (lf 139105000063196)) (node (node (lf 945853788618670227) (lf 15301697636) (lf 945853788618670227) (lf 945853788618670227)) (lf 106115288719529) (lf 9224371956933029675162) (lf 3326251)) (node (lf 319523) (lf 35738356211759) (lf 1013431976714764496) (lf 3318163)) (node (lf 10920940892388331913224) (lf 5302181895) (lf 1957999) (lf 10940022812))) (node (node (node (lf 2751602697) (lf 15772074038) (lf 2751602697) (lf 2751602697)) (lf 12953460909) (lf 14027448465) (lf 140203706269886)) (node (node (lf 10537361555) (lf 16913465468) (lf 10537361555) (lf 10537361555)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 3506487)) (node (lf 88253503491431971867082756) (lf 17114341567) (lf 129757741859012) (lf 3424615)) (node (lf 10994736881380318609442) (lf 4765294601) (lf 16040960177) (lf 11274616867))) (node (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 12282388627) (lf 14564352197) (lf 3383707)) (node (lf 846764701413228684) (lf 35738221977645) (lf 69825498701911) (lf 3178821)) (node (lf 8412526040113556504708) (lf 106115691421857) (lf 130857387704486) (lf 3252619)) (node (lf 7315365933) (lf 1695939) (lf 2056371) (lf 15302156388))))) (node (node (node (node (node (lf 1106053) (lf 1335403) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1679437) (lf 2040024)) (node (node (lf 918828892453707908) (lf 15435874371) (lf 918828892453707908) (lf 918828892453707908)) (lf 103916265447603) (lf 14765670596) (lf 3277077)) (node (lf 990895282853224588) (lf 68723839311901) (lf 12913288357932669026382) (lf 3375433)) (node (lf 56628540153895) (lf 7121298999747529801888) (lf 57731273498665) (lf 3391869))) (node (node (node (lf 9463472261) (lf 126455112319016) (lf 9463472261) (lf 9463472261)) (lf 11879702695) (lf 15906480269) (lf 16846119099)) (node (node (lf 10035389090457605734408) (lf 16644751446) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 105015777091751) (lf 136354476007638) (lf 3375401)) (node (lf 15100813469) (lf 139101174472861) (lf 17114587351) (lf 3408215)) (node (lf 127005875298439) (lf 6778626117) (lf 13429788191944845393964) (lf 105562780467216))) (node (node (node (lf 11208417415) (lf 16644472884) (lf 11208417415) (lf 11208417415)) (lf 11215908654132681342992) (lf 14966972559) (lf 2089087)) (node (node (lf 434181) (lf 15435915366) (lf 434181) (lf 434181)) (lf 136901614280873) (lf 68725987057741) (lf 3326257)) (node (lf 1466531) (lf 11732417495893935570990) (lf 1859683) (lf 3490145)) (node (lf 101716168319113) (lf 47834057990151) (lf 13503584176538449985582) (lf 10469531676))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 7084346957107568115856) (lf 1728595) (lf 3227907)) (node (lf 12550627475) (lf 12819325083) (lf 123709890863261) (lf 3211583)) (node (lf 99517145063557) (lf 140200551833775) (lf 1892455) (lf 3309933)) (node (lf 1532079) (lf 1477237857080344584) (lf 15973613744) (lf 12215148598)))) (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 5436448781) (lf 16711876792)) (node (node (lf 96216999387271) (lf 1597547) (lf 96216999387271) (lf 96216999387271)) (lf 103366442524850) (lf 188022797295698) (lf 3473689)) (node (lf 14966595735) (lf 95509714816837451367415836) (lf 15101321435) (lf 3490121)) (node (lf 88858040197222780681601030) (lf 869299194036617376) (lf 909419) (lf 3539325))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 6376005711) (lf 1711436586065690716)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 855785096552530070) (lf 6376087635) (lf 3506473)) (node (lf 106113677893777) (lf 139100905906333) (lf 1585320401457348688) (lf 3539287)) (node (lf 8486322024707295297670) (lf 13758931077) (lf 16980484301) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 6510223439) (lf 1720444884831944766)) (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 1116994424628740264) (lf 12839366271999406604316) (lf 3473717)) (node (lf 24741763391493) (lf 12953575611) (lf 1876069) (lf 3391845)) (node (lf 828755251310133384) (lf 118211393151111) (lf 17114718415) (lf 125354795368476))) (node (node (node (lf 92368641532036) (lf 126456722931776) (lf 92368641532036) (lf 92368641532036)) (lf 3557187603) (lf 1761491) (lf 3326211)) (node (lf 1286173) (lf 9224227824150620029082) (lf 16980353181) (lf 3375425)) (node (lf 125906229502117) (lf 1581121) (lf 13208364209916567371846) (lf 3285391)) (node (lf 1053944579064430754) (lf 647235) (lf 1007667) (lf 1335363)))) (node (node (node (node (lf 1597587) (lf 98967321215016) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 100344827939109294114897932) (lf 8389615675)) (node (node (lf 113811198697607) (lf 16913031292) (lf 113811198697607) (lf 113811198697607)) (lf 1499191) (lf 999917878962176198) (lf 3522845)) (node (lf 855771900466610318) (lf 103916399665309) (lf 140202833862863) (lf 3244363)) (node (lf 96218610196615) (lf 581699) (lf 1958123) (lf 3441023))) (node (node (node (lf 2617319431) (lf 12080144436) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 7449862223) (lf 1711436585126035516)) (node (node (lf 10403111059) (lf 138553498501216) (lf 10403111059) (lf 10403111059)) (lf 106115288719541) (lf 14967070875) (lf 3244331)) (node (lf 1008911880453062800) (lf 1564735) (lf 193520556818512) (lf 3342685)) (node (lf 10920940892388331929636) (lf 1630279) (lf 139104127590573) (lf 138548129792016))) (node (node (node (lf 2751537159) (lf 125356540198966) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 6510223377) (lf 140204511707358)) (node (node (lf 118209782145159) (lf 16913358972) (lf 118209782145159) (lf 118209782145159)) (lf 4228358203) (lf 123709890977949) (lf 3408183)) (node (lf 55528894341157) (lf 140200686117047) (lf 13134568226422339960868) (lf 3539301)) (node (lf 368675) (lf 963883583311200390) (lf 140203773452463) (lf 16644276252))) (node (node (node (lf 86321394720901) (lf 138551351017536) (lf 86321394720901) (lf 86321394720901)) (lf 12550840499) (lf 14430134419) (lf 3482023)) (node (lf 103914386186381) (lf 68723839311931) (lf 53332690034775) (lf 3506497)) (node (lf 8412526040113757855906) (lf 175926223028272) (lf 127008828350631) (lf 3359091)) (node (lf 7315267629) (lf 1679555) (lf 1666398938913718322) (lf 15033172003)))) (node (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 14832738501) (lf 16980599003)) (node (node (lf 44533509398537) (lf 125358687682646) (lf 44533509398537) (lf 44533509398537)) (lf 170427993702438) (lf 15101272279) (lf 3211559)) (node (lf 999903581619536014) (lf 106115557138589) (lf 14967070935) (lf 3391821)) (node (lf 127004935774343) (lf 1630403) (lf 68726792429645) (lf 10939924496))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 14966972615) (lf 139105000063164)) (node (node (lf 237587) (lf 15772450916) (lf 237587) (lf 237587)) (lf 136902151184567) (lf 1810525) (lf 3391789)) (node (lf 417827) (lf 69823350956087) (lf 1013431976714764448) (lf 3375457)) (node (lf 101716168335525) (lf 6912925767) (lf 69826438291535) (lf 92369446043676))) (node (node (node (lf 139273) (lf 16644489270) (lf 139273) (lf 139273)) (lf 11879686289) (lf 15101206733) (lf 1148555359906676926)) (node (node (lf 12550643867) (lf 17047683198) (lf 12550643867) (lf 12550643867)) (lf 12819341499) (lf 15101305037) (lf 3522871)) (node (lf 88255274378863047984037892) (lf 12819325111) (lf 129757741858980) (lf 3457383)) (node (lf 1433773) (lf 5436399625) (lf 15973843152) (lf 11275624488))) (node (node (node (lf 95118293049477) (lf 15033172035) (lf 95118293049477) (lf 95118293049477)) (lf 6863008549520194945170) (lf 14832836805) (lf 3211535)) (node (lf 990879889489084556) (lf 35738221977629) (lf 69825498701903) (lf 3260741)) (node (lf 1368103) (lf 106115691389105) (lf 127008761233574) (lf 3449251)) (node (lf 90673421238059478307602444) (lf 1794255) (lf 1859795) (lf 15435874339))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f5a471c3bf0919 0xbc417f864309de 0x1a343bf874291cb 0x5b4194829491cf) (w 0x23ae13a82ae91d3 0x193a476c1670529 0x82c07e48ef8c26 0xd6c0f748f18412)) (q (w 0x17b4327435186a2 0x1d3e3c4874e86b7 0x19f4479c7250925 0x23de06c868911eb) (w 0x1c9247cc4230109 0x23f638388fb8f26 0xefc2c483e70926 0x15cc2f9829e91ff))) (q (q (w 0x19dc33c875f0dba 0x61c249872b0e5a 0x1b5233bc3bf0b12 0x240e34489018f26) (w 0x1d04482c7890f0d 0x14cc484c62f120f 0x24362cf84c71217 0x243e211841f0209)) (q (w 0x244602980590009 0x15f2489c2330135 0x17ec32b49158c02 0x24662388482922f) (w 0x36424788fb0d11 0x17bc14e491b80be 0x1e5c36e891d8c9e 0x1ca439686750cf2)))) (q (q (q (w 0x24862fa848e923f 0x248e31e85fb0905 0x18f2492c26b0539 0x1e4c3c849278c3a) (w 0x7ba495c7851253 0x15ba496c34f06b2 0x1874320492f8a92 0x22d409688749263)) (q (w 0x24d63c486f09267 0x1c5249bc5d10469 0x1e4c39f49398f06 0x14dc49ec7911277) (w 0x19f43bb85f6927f 0x25061b581ee8eef 0x183a366c77f0d99 0xd7432d4943858e))) (q (q (w 0x1caa4a3c527128b 0xaca4a4c75f0eea 0xda4157494b86d2 0x24ee49d8724929b) (w 0x1bdc4a7c7490e8d 0x254e49a86ca92a3 0x253c29a495586e2 0x255e2f6864a8a6b)) (q (w 0x193a4acc61d0c7d 0x1e4c377495b867e 0x257e48086ee92bb 0x7ba4b0c16103dd) (w 0x9841c8496384aa 0x259e36a829a92cb 0x17bc136864b0695 0x25ae2d4864492d3))))) (q (q (q (q (w 0xdda4b6c5fd0c7d 0x5a40e9496f92be 0x1aec39e871a92e3 0xa3a4b9c1dd07e6) (w 0x17442f0497584f2 0xc8432049778b52 0x77433886bc92f3 0x25ee23784828d7b)) (q (w 0x15524bec35b0919 0xcb4320497f8be6 0x260e31081ee9303 0xdda4c2c4ef0905) (w 0x7ba4c3c53712a2 0x1e2436549898402 0x203444980189317 0x13c42d786449127))) (q (q (w 0x263e0ca82b2931b 0x1e421b0c36103dd 0xb1c304479192ba 0x264e2ce86449323) (w 0x1d624cac20703dd 0x26663a689978f26 0x177a4cdc6190c9d 0x187c25e499d8b52)) (q (w 0x2686272853c933f 0x24c235dc6bb03b9 0xd6c24749a389c2 0x51c15887e6934b) (w 0x8342f049a7828a 0x26ae4af83749353 0x26b633e86d5053d 0x1e2a4d7c6cd0f15)))) (q (q (q (w 0x26bc31949b18efe 0x26d626586329367 0xa6a4dbc23706f1 0x1bbc1ba49b9867e) (w 0xcfc4d5829a9377 0x24d649a8786937b 0x1e2435449bf86ea 0x1dfc37949c18d96)) (q (w 0x189c30249c38d56 0x132c4d98284938b 0xa9c09049b38616 0xfcc49c876a938f) (w 0x272e1a089c98b8a 0x19e43cb872d12f9 0xa6c36c86dd0cea 0x1ca233ac33f09fa))) (q (q (w 0x12343cb86798efe 0x17bc2fa895b0e53 0x1c2a33ac4fd0cea 0x25f63a1870b8efe) (w 0x273e29b89cd87d2 0x1b624e8c61d0cad 0xa6c36cc7970efe 0x89c2f349d38c9e)) (q (w 0x1adc3be866693ab 0xcac0f749d7800a 0x1aae3bf86aa93b3 0x18c24ecc31913b1) (w 0xbb431449db8b3a 0x277e483863293bb 0x258414849e18a72 0x278e135828492c3)))))) (q (q (q (q (q (w 0x154a3c3c7870c61 0x9d414849e58bd6 0x27a627e848c93cf 0x12f24f5c06703a5) (w 0x7ba4f6c0e109ba 0xcfc1bb49ef84ee 0x27ce135829a93e3 0x27d618d832f03dd)) (q (w 0x193a4fbc1530aa9 0x19c433749f9927a 0x19c613c80bc8cdf 0xa3c1af820903dd) (w 0x27ee13a88eb0522 0x1cb24fec27b0c09 0x27fe36e872d8e92 0x14ca500c27b03dd))) (q (q (w 0x1c9433e8a038e7e 0x179a503c48d140b 0x184c3194a09889a 0x241e48385389417) (w 0x28360a9858b0aa9 0xdd2507c34d0715 0x284e2998a1192a2 0x18ca50ac5ab0ab9)) (q (w 0x254c1ba49bf937e 0x10e42d9840492a7 0x285e1cf85e70bc2 0x277c2994a198382) (w 0x179c10385de93bf 0x181a50ec1ef1437 0x1ec0564a1f8942 0x177c50d85ba9443)))) (q (q (q (w 0x7bc50c86089447 0x5140d4859b0c46 0x10fc1eb4a198096 0xd8c50c8657144b) (w 0x122c025839f0456 0x89c0e081a89433 0x2896512865c944f 0x122c025839f1432)) (q (w 0x28961cf8a249433 0x286451282a70c11 0x28662bc804b0916 0x89c512c62503dd) (w 0x10fc2f38a1b0cae 0x287c45283d70872 0x12c0a2839f1432 0x24d43184a198af2))) (q (q (w 0x28ae18083791453 0xafc15d88691076 0x8dc0e0859d0352 0x28b60a285e70bbe) (w 0x28be13583011379 0x10e44ea86131459 0x12c1cf88ab07ae 0x27fc14f49d58af2)) (q (w 0x28c61358493145b 0x10e42f34a3389fa 0x89c51bc3d7146b 0x5141cf82bf0352) (w 0xe7c51b4a398096 0x5140d48227146f 0x3143e24a3b8096 0x7bc09080df147b))))) (q (q (q (q (w 0x110c21c843f1436 0xe7c439883507ae 0x1ea409187c6947f 0x287606f8a1c9483) (w 0x1f0418089b70bcd 0x1cfc29984cb143a 0x277430249b78dde 0x19f4392848d08ce)) (q (w 0x10e421f8121136e 0xe7c1eb83ff0802 0x1e1a4dbc62b076e 0x110c4db46738ce6) (w 0xa9415d8a3f07ae 0x28ec0d182a70552 0x12c0a2839f09fa 0x15e44ea8a390aee))) (q (q (w 0x1f6c062884a8f0f 0x7bc0d480df0576 0x5142f38a1b044e 0x1d2438749b791b6) (w 0x271a4eec6af13ab 0x26dc11381a90552 0x110c21c843f0bce 0x5141cf878707ae)) (q (w 0x28da3c3c5790096 0x15e402587870382 0x1a4e33d86928f0f 0x1e1e50c8a1f0f0d) (w 0xe441c783231259 0x1e1c30449b7824a 0x19a433380048f0f 0x259e33e8966938f)))) (q (q (q (w 0xaba50ec4650bbd 0xafc3044a3986aa 0x290e25d80bc947f 0x17842f3841d0b75) (w 0x291e2c583e6948b 0x362524c0df0235 0x11d44e24a4b80ba 0x291e0318a46949b)) (q (w 0xa32527c6bd0ee5 0x19ec3584a5184ea 0x1b7e33d86de8d63 0x294e29c897d07c9) (w 0xa3c47682790031 0x295e0cc81ee94ab 0x1b4a081c0df0205 0x275c0ee467b8cf6))) (q (q (w 0x275e15d89e68da7 0x294a52cc97d0a71 0x1adc0ee4a5388ae 0x296e2f9829a8d6f) (w 0xf9a52ec5eb0aa1 0x1c5c1f94a5f80c6 0x298618881ee8e2f 0x298e194831703dd)) (q (w 0x2582532c2c714aa 0x25862cd85fd05ca 0x299e29c897d07c5 0x7bc0d4862113f9) (w 0x179c50d82270382 0x38425e49fd828a 0x29ae311852114d3 0x1a2a536c5a90abd))))))) (q (q (q (q (q (q (w 0x1c22365c6cb0f12 0x48c0594a6f8e9e 0x29ce3a786a894e3 0xa3a53ac02900d5) (w 0xb243044a778412 0x1c363ba870c94f3 0x17bc4ad4a7b8d1e 0x29fe134829294fb)) (q (w 0xdda540c2bb14a1 0x17c3d04a838de6 0x199c4884a8580c6 0xaec4754a878cd2) (w 0x2a2e2db855e9513 0x362546c5ef0c9d 0x19840024a8f9206 0xaec30446618cc6))) (q (q (w 0x2a4634480d88cc7 0x1a3c356c7750d59 0x28b651684909527 0xda432f4a9584d6) (w 0x28962cd8a24952f 0x2a6631185210cbd 0x6a254dc30706e9 0x362532c14514ca)) (q (w 0x199e33486671222 0x1bcc334c77f0d19 0x13f450289e88d1b 0x2a7630e86589223) (w 0x214a513c145144d 0x28ea54fc869057e 0xe7c1eb4a3b8942 0x28d4551ca1f1543)))) (q (q (q (w 0x6640d18a3a946b 0xcc251dc6070af2 0x18f44fa82e30422 0x2a96302847b0c82) (w 0x8942e2833b149d 0x28da527c64b0c9e 0x2a940904a378916 0xaa44fec9fd0bf6)) (q (w 0x5140d482a7054a 0x10042218439087e 0x12c245839f07ae 0xde44ae8724954b) (w 0x181c2bb8aa492bb 0x51451d81a90576 0x2a962bc86090096 0x110c21c843f13f9))) (q (q (w 0x2a940e08a3693fb 0x28de30485790096 0x15e402581c11469 0x22944fe4aa58c12) (w 0xa9c15284a11542 0x2a940d482bb0552 0x12c0a28a3b146e 0x182430385770af2)) (q (w 0xafc5138a3493fb 0x15e4025860913fa 0x23ce27e88f293fb 0x120a078c0f10a65) (w 0x48c0834a35897e 0x121c0158018946f 0xa440e9860304f2 0x2a9652a81610406))))) (q (q (q (q (w 0x18140b384730031 0x13cc55289ef0522 0xfd41ff840114ca 0x18344b084a107ae) (w 0x6740cc82c714aa 0xe7c0a2804b0aee 0x12442fa829e92c3 0x25843c3882e93df)) (q (w 0x158252ac52b13fa 0x1c944f74a658766 0x156c2f147258daa 0x2a9e34680d8954b) (w 0x21a40318aa986f2 0x18c4e181b49557 0x362556c87906f2 0x2ac63448aaf80c6))) (q (q (w 0x2aac55688f30cfa 0x5cc2dd85e3046e 0x197c30284730032 0x7bc18882e505be) (w 0xfd42008439087e 0x82425082f107ae 0x275c306828f0296 0x28ec0d482bb04ea)) (q (w 0xedc1cf896114aa 0x12c0bf81450a56 0xf5e4fe85770af2 0x15de309833f137d) (w 0x19f60a9858b0371 0x2182479c9ab13e5 0x4024b0c8a91466 0x1ec0574a3381ba)))) (q (q (q (w 0x29562f786329477 0x14da555c07f020d 0x362556c4931276 0x97c0574a7b94f6) (w 0x2ad61d984889567 0x20c255bc0630cf9 0x181255cc82109fa 0x2f255dc47304fa)) (q (w 0xd8c32f4abd81ba 0x17c51087b6957f 0x70c06280d90fb2 0x1e4c0f781a90d12) (w 0x197439286250456 0x218451388e10cae 0x22a40a2817f12c2 0x48c06287d88387))) (q (q (w 0x179c50d8267023e 0x68c15f82a70552 0x182442481c30582 0x10e422183cd0f0e) (w 0x12c1db8401087e 0x2a8c1eb89fd0af2 0x254429c41c38096 0x1c963c986a687af)) (q (w 0x38408046d58daa 0x1e4e4a982848f0f 0x18124a9c46f0931 0x14e2176c2ed05d6) (w 0x1d1e3a484570e8e 0x24e61f989390e71 0xb8c19949618a12 0x28863128abe93fb)))))) (q (q (q (q (q (w 0xde204dc22d0135 0x27fc2484abf8486 0xc7453042a38546 0x2b06104833494c3) (w 0x257e1bb895f0541 0x22e4561c4a50c0d 0x28660e18a19158b 0x1212563c3a50911)) (q (w 0xc1c1bc4ac988de 0x179c20e85e09597 0x2b3e250860c959b 0x15ba568c0630375) (w 0x2982569c4910be2 0x2b561c7838b049e 0xe2c1c8825b06a1 0x2b66128838e95af))) (q (q (w 0x1e5a56dc0910161 0x12943054add8efe 0x2b862a5857e95bf 0x18c44d8c9b10ea1) (w 0x2b96288849695c7 0x125a573c275051d 0x224a574c4750a16 0xc8c0f74aeb819e)) (q (w 0x146c32d4aed8626 0x2bc612e81ee95df 0xac2579c25d0721 0xf9a57ac0490096) (w 0x17044b94af794de 0x17c42b94af98b7e 0x23f647e83e695f7 0x2bb257ec54b0af9)))) (q (q (q (w 0x2bfe1c7839106a6 0x9440f78aed141d 0x2982507caff04ba 0xc745794aff84a2) (w 0x1d463bf875095e7 0x1d72580c59d0c7d 0x9744964add95ba 0x1d7a581c38b0722)) (q (w 0x116c2a1475f8eea 0x2c1e28a8542960b 0x2c2622d85110a85 0x160a392c7250eb1) (w 0x1dd43a94759876e 0xa3c16f8ac08ea7 0x89c1c74ac18522 0xc74530892d1617))) (q (q (w 0xe4412d892c961b 0x24411a4b0f8716 0x2c34496824f1623 0x2c36587831d14c2) (w 0x2c4e32085fd051d 0xe441a6835315e1 0xedc2bf4af18716 0x68c1564b1582fe)) (q (w 0x2c661a681ee962f 0xab258dc0df05dd 0x127c4a94b1d86ae 0x2c7e1d2855492a7) (w 0x18fa590c0df0201 0x8a44c44b238b52 0x2c96020857e9313 0xa3c14a82771311))))) (q (q (q (q (w 0x1c3c1f44b278722 0x17e432c470f8e92 0x2cae1a88ad89653 0xa42596c5c90cad) (w 0x19bc0024b2f8c02 0x2cc603083ea8cdf 0x2c2e1a98b0b0559 0xe441c7835314c1)) (q (w 0x2cd6048811e9667 0x6b259bc08d0161 0x196415685d10b92 0xd861b383609673) (w 0xa4259dc1e70669 0x8bc1564b3d82e6 0x18741b38659167f 0x23ac11582b09683))) (q (q (w 0x15242b84b4384ea 0x29de53b8290968b 0x158a5a3c5130931 0x1bec37c4b498b52) (w 0x2d2e23180b28df3 0x15ca5a6c02d020d 0x27ea5a7c3bf0a92 0x90c3da49fb9686)) (q (w 0x23ae1ab88ea9687 0x27625a8c0930895 0x19625a9c2751682 0x10c0544b55944a) (w 0x24b41c74b57807e 0x11c1564b59825a 0x1d763bf875c96b7 0x2b623bfc4e10905)))) (q (q (q (w 0xc9418a81ef06a6 0xc9418a81ee95b3 0x2d7e2a5857a96bb 0x1f0a5b0c6130c99) (w 0x28925b1c861060e 0x2d9632e865b0ba2 0x2d9e46683070fa1 0xa745b4c3370cb5)) (q (w 0x2d925b5c5ef0c22 0x25062e48a211282 0x2bfe5998aff15e1 0x196a599c5f90ac5) (w 0x2db651281ef06c6 0x2c9c2fe85950c7d 0x2c9e190838b051e 0x2dbe016820b02f1))) (q (q (w 0x23e2489c4491225 0x10c04d48f9805e 0x2dbe0a18b6e8137 0x9fa0d5c1450355) (w 0x166c314427f828e 0x176e2cb85da8c53 0xf621eac39f07a9 0xe8c2a643d9873e)) (q (w 0xed61ce83b48a9b 0x6ba0d4c1450351 0x5140d641af828a 0xf6e1cf83da835b) (w 0x5e22ddc5950b75 0x50c0ba41798286 0x5ee0a1817a82eb 0x5da0bec14302f9)))))))) (q (q (q (q (q (q (q (w 0xadc47541778286 0x26260a1898891d7 0x16922d3c58d0b4d 0x4f40c745a58b1a) (w 0x64e09e8192831f 0x11b20c8c13d0321 0xe541d5446d8732 0xf2e1cb83ca8757)) (q (w 0x171a0aec13b02b9 0x163c2e245c78b1e 0x57e09d815e8b8b 0x2d3a5b8c2bb15cd) (w 0xb043064b4f8b0a 0x285e0f18a1696e7 0x2be2587c129161d 0x4a45864af98b1e))) (q (q (w 0x25a61358968961b 0x12336c66d0009 0x19ac00246658cca 0x19ae35981dc800b) (w 0x772359c6b503b9 0x1afc0ff41dd8d72 0xb7637082dc83ff 0xfca35ac71307e5)) (q (w 0x1c641f946b98e2a 0x1b8638d83f28d7f 0x105a1f9c71d07e5 0x1c8c23644178e3e) (w 0x1c4e3bc85f688db 0x7fa2fbc77b0bed 0x1e2420b41ff8f12 0x1c4e3c48712882f)))) (q (q (q (w 0x1a42341c7750d05 0x1bec34b46918e92 0x1a1637d86848d2f 0x19aa372c7810dc9) (w 0x1e0435a466b8f02 0x19963c186648d6b 0x1ae2359c7830d65 0x1df435046b98f06)) (q (w 0x1bee3be87048d43 0x1237fc76f0dfd 0x1dbc0ee40058ede 0x1afe3b786be83bb) (w 0x1c02340c73d0d01 0x1cf439a47018e7a 0x1c5639e873a8e0b 0x1b82336c73d0cd9))) (q (q (w 0x1bb434e46e18e7a 0x1a9637686a48d3b 0x62363c6ed0d8d 0xe8400c43fd87fa) (w 0xe761ce80188743 0x62376c88f0031 0xe7c00c43938726 0xe8e1d18018873f)) (q (w 0x621fbc3f70031 0x207c00c44038806 0x1c6e44280188e33 0x6238ec8670031) (w 0x226c00c471f912e 0x1cd643e80188e47 0x6239dc8510031 0x220400c473d9112))))) (q (q (q (q (w 0x1dbe41c80188e93 0x623bac7ab0031 0x5c20240198f92 0x1de63f88404802f) (w 0x1012006c00d0809 0x20243bc40138026 0x15360a4854c880b 0xe4a376c8070dd9)) (q (w 0x5241d143938fde 0x1c663ef87188747 0x1c7238dc7fd0e35 0x204438f471d8fd6) (w 0x1c8e40a87228e3f 0x1cea39ac7f50e69 0x200439e473b8fce 0x1d263fc87488e7b))) (q (q (w 0x1dd23b7c7e30edd 0x1ef400c47758f3e 0x4c00683a08033 0x1de623989170b9e) (w 0xa123bdc1530aad 0x262c3a7815312fe 0x4c00b88928efb 0x154a3c0c8d3001a)) (q (w 0x6742bf47838e9e 0x1e6c36f829c8f13 0x1eae10886408f3f 0x189453b8335051d) (w 0x9e414847c98bfa 0x104c4b947f182d2 0x154c2aa858d03ee 0x201e1df88408827)))) (q (q (q (w 0x124c23583c1138d 0x114c20b4809891e 0x167c26683a700ea 0xc0418387c0882f) (w 0x20e622d853c903f 0x2c62428c4ef0c89 0xe441c5824f04b6 0x21f61a9838e90cf)) (q (w 0x1932440c3a5090d 0xbc41bc48858b7a 0x223e5b781069113 0x260a44bca5907d5) (w 0x81e3228641040e 0x1b4e0c181890da5 0xa3a44dc61d0cb5 0x93c0f7491784ee))) (q (q (w 0x13e44cd425b84b6 0x266e0c38b449307 0x195a52cc2771635 0x6da58cc5bd09ea) (w 0x27b25bac13d0276 0x27b630f851f08ea 0x2dde23b80cd0179 0x3625bcc0dd04f2)) (q (w 0x4bc3e14b7b8d26 0x14c3374b7d8f4a 0x24f4299405980b2 0x1af4138829c96ff) (w 0x6f40dd81510302 0x2e0e139829c9703 0x1665c180591701 0x9d415b80d51471)))))) (q (q (q (q (q (w 0x13e42994a3990be 0xd541ae88629703 0x2e1e28e8780970b 0x2e2654e889b088a) (w 0xa4a5c5c5f50539 0x18843204b8d8296 0xc3c0ee86e2971f 0x1aac5c681bc861f)) (q (w 0x1600286868dc7 0x21a5c0c4c31701 0x48c3e24b8d8846 0x2a1c35b4b918f4e) (w 0xddc19c833d16f6 0x2dd437c83790606 0x15ca543c0bf0d62 0x1641f94b75830e))) (q (q (w 0x1b7c35880589727 0x2e5e0318b7a972b 0x2e245ccc4250c81 0x1e025c4c61d12b2) (w 0x19b25cdc5250a3e 0x5c38e4b9d817e 0xa6a5cfc00d0026 0x4c3914ba18bde)) (q (w 0xe325d1c8db001a 0x154c3fd4ba586ba 0x24725d3c13b0282 0x1d2c39f86df1252) (w 0x164c31888d4923b 0x5b410a4ba98b1a 0xd240ee86e882db 0xed25d5c2d70693)))) (q (q (q (w 0x41c2438423005e 0x2ebe2c9862e975b 0x2ec6319861512c1 0x224a5d9c6170c65) (w 0x2baa5dac0cd01a6 0x8743264aeb81ae 0x8743284bb78436 0x18444424bb98436)) (q (w 0xa4c13a82d0910b 0x14c06c4bbb852a 0x2efe0928ba4977b 0x86c10c8ba1176d) (w 0x2f062e2864a9743 0x2f0e123866b0d81 0x1792011c0230aad 0x1c822abc63f110a))) (q (q (w 0xadc14747218d6a 0xd94588488584ea 0x2f161b4889a9623 0x2f1e1cb8395148d) (w 0x2d922c8c5910aa5 0xadc1ab8389063a 0x2f2e36383f29793 0x2f3610d82190541)) (q (w 0x2eba5e7c21b0535 0x7d431b4baf8b1a 0x2eca5e9c5a117a3 0x29743174bd585ee) (w 0x3225ebc59f0812 0x52c5dd4005800a 0x10cc21b856e97b3 0x2f76190888497b7))))) (q (q (q (q (w 0x15425efc5c90bcd 0x18c0dc4be18a92 0x8e0aa802297c7 0x13425f2c44f0e2d) (w 0x1afc4e38733017e 0x35415a4be78e2e 0x2fae2d8892c97d3 0x2fb614985fd0c81)) (q (w 0x2fbe2c9858f0c95 0x2fc619d861b0c9d 0x121a5f9c4150aa1 0x151c2a94bf588de) (w 0x2fe603183e897ef 0x14dc5fdc4310c95 0x16342c84bfd89fe 0x16840fa86308b23))) (q (q (w 0x300619d837497ff 0xfa252eca5d0c61 0xc41ce4c03889e 0x301e22b83ea980b) (w 0x30262d089e517fd 0x11bc19681231759 0x2f42606c4ef1817 0x172432f4bd183ee)) (q (w 0x30461d28bf4981f 0x2cda609c5c90b01 0x17ac5fe4b378252 0x2f665ec81bc982b) (w 0x2eea60bc125020d 0x50c602488f911e 0x6c43588bd8980b 0x2e7e4398b9e97b3)))) (q (q (q (w 0x193a3b6c76d0b89 0x186c3264c1989fe 0x121420f84f29837 0x307e2e789d0983b) (w 0x308619585b112b1 0x94c611c91703dd 0x3e40574c2584be 0x4c292845d0232)) (q (w 0x2ba613c0d3011a 0x112a614c09308ba 0x24c22e85cb079a 0x13bc3db4c2b8a4a) (w 0x9741c64c2d8f3a 0x30be1ae812516ca 0x30c637087670b49 0x362619c7730b89))) (q (q (w 0x30de2998c3591ce 0x2fae1c68beb0bd1 0x274461cc5d113b1 0xbdc6004c3b9262) (w 0x8e411e86ba9803 0xc141a08972987b 0x68c2be4c3f86ee 0xc7c5df4c418b9a)) (q (w 0x2f2412e8b649887 0x4c39a4bc986ae 0x31164528017001a 0x311e15b83550711) (w 0xfac22b81230f69 0x6c44478c4994f6 0x1f5c0318bf5074a 0x312e45384bf0996))))))) (q (q (q (q (q (q (w 0x25f629b897d07d5 0x149c06a81231669 0x237c1b382430f6a 0x132c3eb885f10ea) (w 0x1be46004c4d914e 0xfac4b98711189f 0x1304263852d09fe 0x1bbc494864e98a3)) (q (w 0x25cc19d8c0118a7 0x184c628897d089e 0x85c554823d189a 0x18c62582f114c6) (w 0x13043eb8bf5074a 0x203425f84cb098e 0x224446988d11016 0x1d2a625c875114e))) (q (q (w 0x314629c8c4d972e 0x2dbc0598b5714e9 0x1ec2d9821498ab 0x24c62a81ef0f02) (w 0xad408f80df0122 0x3541b481230236 0x6c422889610952 0x224446988d1101a)) (q (w 0x13d446f8275114e 0x113412187b5046e 0x1c5461e4c55885e 0xdd407982db0a12) (w 0x18dc3c786f90d2e 0x10bc1f6859f081e 0x2dec3c740f3860e 0x1854319806305b7)))) (q (q (q (w 0x1f5c18380f312c2 0x202c628842f18aa 0x217c460889111a2 0xd2e374834a81e7) (w 0x1dc2d9825f02d9 0x37c449878103de 0x46c04680910126 0xda409184a9023e)) (q (w 0x20344b08b7901aa 0x229c44888d311a2 0x314421784f511be 0x1b8c379416d90be) (w 0x5b43eb830706f2 0x18c22884570f6a 0x217c13a80f318a2 0x5b616d863281e7))) (q (q (w 0x18c22889610c2a 0x10bc178889111a2 0x14ca079c0f318a2 0x3ce079840f989a) (w 0xe9c37c8c0112e5 0x13fc29c88970e96 0x24d4600450989f2 0x1144284469797aa)) (q (w 0x8e411e897300c6 0x1a5c44888d11016 0x6ea284c4f909fe 0x282a374c3771386) (w 0x1bcc48286e305e2 0x30fc1bc46e38de2 0x18c62884510dc6 0x202c27f84f90a12))))) (q (q (q (q (w 0x217c13a889111a2 0x312c079840f0d2e 0xfaa079c8751182 0xe94031850994f6) (w 0x1b8e25f852d17ea 0x1c5661e80c30cd9 0x24145de80bf17aa 0x30fe3a587410d26)) (q (w 0x309c5b78a750165 0x48c4478bbb09da 0xbc418387d71777 0x2584254861502da) (w 0x3144226842f08a2 0x8dc12187b500c6 0x6c444888d311a2 0x309e45388750dc6))) (q (q (w 0x1d3c4828bd71761 0x2ec621783790de2 0x312e0c0833d0dd1 0x25842548c251775) (w 0x1ed417883070fae 0x10bc22884571762 0x1b8c6138c51089a 0x224446988d1101a)) (q (w 0xb4443a88c1114e 0x1b8e0d880f3052e 0xce45d8caa706e9 0xc1435d4bbb85ee) (w 0x2eec61e8c4b1552 0x18c4be844f0dc2 0x131c2608bf5074a 0x2244468880b097e)))) (q (q (q (w 0x21d445386e3081e 0x30f45ca46e381e6 0xfcc1f587111776 0xcfc27f852d0dc2) (w 0x2eee03184c1098e 0x2dee4ad8b7b0f35 0x2fd41d280631776 0x2244468880b097e)) (q (w 0x8c4e34c258c26 0x1a4c3a88b83177a 0x18bc3c7878b0dbe 0x8f435b89730b3e) (w 0x167c1f940238472 0x2414355862f00b2 0x1bbc37886f31202 0x13fc27c802306ee))) (q (q (w 0x8e34b833f0c26 0x30940118b7f12b5 0x202c07986e30c26 0x229c460889111a2) (w 0x17e432f40f390ea 0x1b8e18387d68d2f 0x3ce460858b01e5 0x187461083610cb5)) (q (w 0x309637c83748ea3 0x25cc388833b05ea 0x1f5c1db84c907d2 0x202c2378c0b093a) (w 0x302e25f889111a2 0x1f5c1968123111d 0x8f460587b4911f 0x162c43a82430472)))))) (q (q (q (q (q (w 0x2f62605c0631182 0x1272444c6f91112 0xfa41db8bd988de 0x14b460588890e22) (w 0x13d403188c10b16 0x302e27c84ff10ea 0x2ec24e6c9cd0a71 0x30343eb8bb185ea)) (q (w 0x11444b9833b184f 0x11bc24e83b7139a 0x162c44888d11016 0x8f411c80631182) (w 0x1aea62ac2430f6a 0xde419d83410606 0x1f5c553caa706ee 0x11443da86e1181a))) (q (q (w 0x302c62a8c5108ae 0x237c27f84f901aa 0x202c40684f50ea2 0x21d444888d311a2) (w 0x217c03180f311ba 0x30e45c44751914e 0x20346108361153a 0xdd2605c8dd11a6)) (q (w 0x314e17a8c3998a6 0x1cc419d861b09a2 0x1f5a62ac6b512e6 0x3154606c4c3181a) (w 0x25f262bc40b089e 0x202c62b8c119822 0x162c46e889111a2 0x90c3da84bf1182)))) (q (q (q (w 0x302c46f8239047a 0x193a62bc87500c6 0x2a9c2684c598f36 0x18c35a86e10e62) (w 0x23444058c0d154f 0x113c3da88dd1122 0x1d2c29b840b08ae 0x23042c58c571112)) (q (w 0x21d460588df00c6 0x2fc65f889729817 0x217c3a88c0b081d 0x308a207c0f3114e) (w 0x106c31e475193b2 0x8a43c085af0bca 0x274432c851d0a46 0x187461087510ba2))) (q (q (w 0x1d4646e88d3101a 0x223c2648bb112e5 0x90c11c823d0f6a 0x2244468880b0362) (w 0x223e25f806310ea 0x1c441f58411154d 0x202c296888f1112 0x162c46e889111a2)) (q (w 0x21d419f80631182 0x199a447c4f909fe 0x1b7c34987171706 0x14e444b874b074e) (w 0x25ca333c0630b16 0x8e411e87b5184e 0x2344031880b0486 0x1aac02c4bb19122))))) (q (q (q (q (w 0xddc37786f31202 0x199c22883f31762 0x202c27f84f9111e 0x162c46e889111a2) (w 0x223e43a833f1182 0x303411e823918a9 0x234440582430f6a 0x1d4446f88dd1122)) (q (w 0x24043558b929763 0x1e6c37786f31306 0x113c5d8888906ee 0x202c25f8c110816) (w 0x23042c5889111a2 0x223c43a833f00c6 0xa5c168875111be 0x1c541874b938362))) (q (q (w 0x8e411e895b0c36 0x24a41ba8b83177a 0x1be436f86931112 0x2e4c299874b0e7e) (w 0x1d4446f833f111e 0x18c207829705a2 0x202c0d882810b16 0x229c460889111a2)) (q (w 0x1942079c0f310ea 0x1e44328440f9252 0x13743c0471586ee 0x188432144f189e2) (w 0x24a453e829c8ea3 0xe1456648899202 0x2ce43c0865315ce 0x2bfc06b851d0a46)))) (q (q (q (w 0xadc1ab88eb1792 0xe16469880d04ea 0x223e2658c430fad 0x1d84226894f0a71) (w 0x232c2d9899b0bd2 0x173c2e486230f02 0x197432d8b650b7a 0x13d42c5880d06ba)) (q (w 0x217c44782371182 0x8dc0d888df070a 0x2b9e1a88b6494fb 0x266c59cc7250375) (w 0x16f42e488cb030e 0x2ec61ae865c9727 0x23042c58a7d1726 0x6c41c2885f00c6))) (q (q (w 0x3cc46f88a709ea 0x29f461088dc94fb 0x234c40684f515ce 0xfaa53ec0f311be) (w 0x36422b868f0e1a 0x154c2f586349817 0x1d3c0fb81f303ea 0x14d43b04635920a)) (q (w 0x4a43da899b08ae 0x16f42e4838d1196 0xd74573865d063a 0x203411b888f0a4e) (w 0x217c460858b11a6 0x2d5229ac1b1070a 0x223e12e825106a2 0x14d45c985271761))))))))) (q (q (q (q (q (q (q (q (w 0x217c03188c10b16 0x2e221c2c1b1070a 0x23741908c2106a2 0x203446f8a7d070a) (w 0xe1607988a711a6 0x11bc18f81251759 0x14d625f84cb0fae 0xd141f986350d79)) (q (w 0x199c1d387410686 0x18c2c588970a72 0x2d561d483e694fb 0x18d44808bcd048d) (w 0x18d606c868b0d12 0x61c2aa8a730371 0x1b1c31a4a738a92 0x29f422b845107e6))) (q (q (w 0x1af231ac0630b16 0x1642d08343068a 0x241448086ad0c5e 0x184c34586890d1e) (w 0x314422883f301b2 0x13e451c85350c6a 0x2244468880b09fe 0x162c079836f114e)) (q (w 0x1661c280631182 0x1ed229ac31f1109 0xc7c5d68457025e 0x132c3eb846f1822) (w 0x229c02c8c37097e 0x18c460858b01e6 0xa7c138897280b3 0x240435681bb047e)))) (q (q (q (w 0x132406c86890d1e 0x4a40bf87d70f6a 0x174c1c68235024a 0x1e0410b82510132) (w 0x188430f892d03de 0x191432085af0b62 0x2344405880d097e 0x18c2c5889111a6)) (q (w 0x1bec5de83ca8c6b 0x1c5c34989971336 0xe9c3a5873f0c92 0x273444b85390cce) (w 0x13e427f80630b16 0x18d444888d11016 0xe1427f84f91472 0x3cc02c88dd0642))) (q (q (w 0x2faa333c8c1114e 0x115c3da86c78252 0x203411b8667089a 0x16446e832111a6) (w 0x1e6c2ab466781e6 0xcdc4968b950b62 0xfcc1328129071a 0x113422b84510f6a)) (q (w 0x28e431a866718a2 0x202c40684ff09f2 0x229c44888d311a2 0xc841c288c10b16) (w 0xe16079805911ba 0xe3426181250fad 0x1e04215892d0c6a 0x7bc128861f0b5e))))) (q (q (q (q (w 0x190431086450b62 0x155e40688d3097e 0x14c231ac1870371 0x9943634531989a) (w 0x14c422684570f6a 0xe145ee885f0aae 0x203402c88dd0642 0x16607988c111a6)) (q (w 0xe32079ca8f0541 0x154a1c2c2650252 0x16f4325453183ee 0x15ec11781ee8aaf) (w 0x16c42fc86210afe 0xed2333c6450c82 0x1b1e2418485083e 0x48c05548858012))) (q (q (w 0xffc049845d09e6 0x2a3e310863e94fb 0x2db25bfcb7f11dd 0x308444d89d10462) (w 0x240e4818b829713 0x16025c9ca1f00b1 0x2a4c0dc4bb18b9a 0x27642d8863e97d7)) (q (w 0x184c4ef4c0d83de 0x309e0098c049847 0x120a61bc00d0769 0x310e2428c37083e) (w 0x172432b85f90af9 0x195c2fc857a98ab 0x31542e481c318af 0x316e36f876298ab)))) (q (q (q (w 0x9a45a28c5d8536 0x317e32b86050b7a 0x298c630c36b16c9 0xc1c4df4c638652) (w 0x28a41ba49bf8996 0x13fc27c86e09453 0x162c5dd802298cb 0x2eee11c8c4a8047)) (q (w 0x312e27f84f90e2d 0x362633c33f01e5 0x12481c9c71206 0x253c1ba8b8301e2) (w 0x1e6c3cc86f90dbe 0x10d422789ce81e3 0x3c44c186510e2e 0xea41d389031896))) (q (q (w 0x30f2078c33f0b16 0x1c1c5ca89291836 0x17141e58a470e22 0x312c1f987710df6) (w 0x13fc19f858b18ca 0x114428443cb89f2 0x61c2c58bbb0796 0xf2e633818501e2)) (q (w 0x253c4b98b81061d 0x19440f7879905aa 0x179c2d885bd0b9a 0xddc0fa82370bd2) (w 0x5c5d146fb86ea 0xf342c0490391b6 0x103c39f4b958b96 0x2e8e2508484881f)))))) (q (q (q (q (q (w 0x12842414c1b88de 0x31ae25f8c6988de 0x15ca636c9510a65 0x161c2a481871672) (w 0x31be06a894c9673 0x6ec549ca9301b1 0x31ce25f853298e3 0x298263ac4410cbd)) (q (w 0x2c3c5868ad50462 0x115429c4b0d8252 0x31de265853288ab 0x31e612e825103dd) (w 0x31ee0a381430519 0x182263ecc2106a1 0x94c0574c7f858a 0x1bbc480829c9903))) (q (q (w 0x26fc1ba85ef1907 0x24d41bc4c85860e 0x222619f8888926b 0x15fc2bd822f0351) (w 0x2a0e3348a82990f 0xdda644c5990a99 0x322e19f88890dde 0x2c025cccb9912b1)) (q (w 0x12cc3144b0185e2 0x323634987628967 0x24f6299893d0c95 0x182a647c6130c95) (w 0xd8c32c4c91858a 0x97c1298a2503de 0x18c61a85369927 0x1eb464ac457186b)))) (q (q (q (w 0x14846228acd1926 0x31542e484f50a52 0x288a64bc7f5114a 0x311422e8c998b9e) (w 0x326e45284ed09b6 0x181432982531489 0xa1c6318a630652 0x41a143c123175a)) (q (w 0x318c3bc865380fa 0x19623bcc4710246 0x3fc53181150ba2 0x14a4622807d020e) (w 0xa1c2fd84710ef2 0x1fd445281231936 0xa1e5b48c5e822b 0x1de63a58c3f150d))) (q (q (w 0x14e4227845112c1 0x5b430a87790a66 0x162c03183070996 0x1de6260896082db) (w 0x30d462883bb098e 0x1eb422b82431672 0x22a40b687cb022a 0x18c451887b0fe6)) (q (w 0x198c42986090c8e 0x4565c9889f00b2 0x1874143847b1875 0x16bc275892682db) (w 0x14a42908c45050f 0x32240c3811502da 0x198c4298c971142 0x162c43487f5114a))))) (q (q (q (q (w 0x181c5c98059113e 0x244057411580b2 0xdac32c416d84a6 0x2d4c5b84a878ba2) (w 0xd9458b4b398576 0x2d4e531828e962f 0xc1c26582db1415 0x3640bf8bea85b7)) (q (w 0x275c1b2814b055a 0xaec16d87cb16a6 0x1fd4452805904ea 0x22ac2c5806310d2) (w 0xb6e5c9889f022a 0x184c031802316f5 0x319c0c280f08047 0xa0416d88530046))) (q (q (w 0x18c451887b0fe6 0x21a408a88ab113e 0x8f455340239726 0x253c4c18bf10a66) (w 0x1bec37786f71252 0x25f4226844f08a2 0x61c0c288a101e2 0x1fd445283cb18ce)) (q (w 0x22a4451887b0fe6 0x227c2c580631776 0x8c3318853067e 0x45445580590502) (w 0x2a2011cb9310d2 0x324c2f340f1811a 0xb6e0bc8292822b 0x8e02c8c7f0045)))) (q (q (q (w 0x154202cc05f180d 0xed21e5c3a70b3e 0x2f6c29b46fb8842 0x2a9e2e3856e92fb) (w 0x2da619e818b0535 0x19b45bdc18d053d 0x10b42b74bbb8d76 0x171a4bec97d0862)) (q (w 0x9c0574beb8ed6 0x9041bc4c078162 0x30fe0fd815c9877 0x15ec50cca190af9) (w 0xc043184c5f8c8e 0x325e3b285a49927 0x21a64dc4570a6d 0x9e05780b1004e))) (q (q (w 0x18f264ec4e10911 0x328630f8c9f8b52 0x2a8256ccad915e1 0x17244474af18872) (w 0x2c9601f8b24911f 0x123a651c5ed091d 0x256249dc5331276 0x17445ae83890bba)) (q (w 0x16c43224ca5953a 0x32a62f689de994f 0xf62655c091022d 0x11dc24d8499087e) (w 0x2bcc1a8838a88ef 0x277c2f6893a995b 0x241e4838636995f 0x238a658c471090d))))))) (q (q (q (q (q (q (w 0x5bc2af4afb95f6 0x70c2be4cb38b5a 0x152c2af4cb58af6 0x32e62a5855c996f) (w 0x1c6259fc231167d 0x126a65dc0cb01a2 0x69c5704cbd88de 0x9d45ad8a88997f)) (q (w 0x2d6e1df84929513 0x24c2660c0470359 0x27e42994cc389de 0x33162a58cb493f3) (w 0x15ba663c8090e2d 0x15ca664c4931292 0x127c4bd4ccb9292 0x23ec4cb8ad292f7))) (q (q (w 0x26261a6898895a7 0x2942666c2270359 0x138432249899312 0x2b7656e864c999f) (w 0x3fa65ec0d71979 0x24ea668c10f0222 0x130427b8cd388d2 0x2f465e8837899ab)) (q (w 0x17c3d44cd7860a 0x2596161896499b3 0x1f1a66dc54b0c09 0x337e0708cdd818a) (w 0xa5414782791809 0x243f883b499c3 0x1fc460281d28fe3 0x1fbc67089d90496)))) (q (q (q (w 0x20dc16383f9111a 0x20743d4848719be 0x364027806300be 0x1cbc34984b50972) (w 0x92e1cb83990922 0xcdc309865b1131 0x9ac670c29d0e26 0x1c9c25b84bb0736)) (q (w 0xe64248872f0dbe 0x18c40e4ce3872e 0x3382672c2c701b2 0x1fc4602829104d2) (w 0xe6c06c8063103a 0x1a4c67286df0e4e 0xe5c1cc84910e5e 0x22546718837090e))) (q (q (w 0x12e425d83f90496 0x92e43d84b5096e 0x12d627e833f123d 0x92e4278a1f0495) (w 0x12e61cc83970921 0x15023f8c5d10cb9 0x92c4484ce188c6 0x338e04c811e8497)) (q (w 0x339e13b827901d9 0x1972674c3b3186d 0x33b62e78ceb8a2e 0x33be00b800d0725) (w 0x1912678c20d02e9 0x3743e34cf3864e 0xe6c1cb8b7499eb 0x9e40b3839296eb))))) (q (q (q (q (w 0xe4a67bc28f052a 0xa54147817304f2 0x33ee1d9848699f3 0x1972671c51919c5) (w 0x14a432e4cfd8a36 0x13bc3214cff8b9e 0x1874192863e9a03 0x14a40064d038b6e)) (q (w 0x79c1718b6d1732 0x22343f780ed03c2 0x2a1c4fa4b998c3a 0x2e64682c4ef0c82) (w 0xe4c44687ef0c3a 0x27a427e891e9733 0x1212683c399072e 0x125c1e6854d0766))) (q (q (w 0x3b400682ed0a4a 0x11bc24184ef09d6 0x2234683887b0942 0x2e6444c833f0726) (w 0x146420e8ce88a9b 0x49c29f8545193a 0x190431e82e301da 0x129427084830bf6)) (q (w 0x21fa5ccc393111a 0x27da2a6cb990a9a 0x2a1a5ccc39b072a 0x341e44c8ce98c3a) (w 0x2244125854d109d 0x17c529454d90ca 0xa3a529c395072e 0xbc2434d09858a)))) (q (q (q (w 0x19042fd8125020e 0x153427783270726 0x343606288369a17 0x3b417582e31a12) (w 0x92c2a68d0b0f8e 0x8a44ca40ed9122 0x22343f7838b0722 0x20dc07a8cdc85c7)) (q (w 0x126207ac28f05c6 0x31467a42e38942 0x39c07a82c5106e 0x3d605c86410c7e) (w 0x2dc05d852505c5 0x18fa175c88d002e 0xbae1758641084a 0x21fc4ac89111131))) (q (q (w 0xe5c25f84e5084a 0x196a212c6410732 0xcfc44c854d8a52 0x33941474911866e) (w 0x1b7c14e826b106e 0xe5c248872f0d26 0x109400b89110732 0xbac43d888d0172)) (q (w 0x1dfa07ac0f510ca 0x109605d82eb894a 0x1ea42da84610bd1 0xb1c40e82431726) (w 0xbfc11b8837051e 0x1e6c37c837506ee 0x13d4292864f002e 0x21ec171887b111a)))))) (q (q (q (q (q (w 0x1ca432745b5867e 0x3743e385b509fa 0xe5c19f842510fe 0x2e405b80bb0732) (w 0xb1468640b99132 0x31a22dac609084b 0x16d43e3472989d6 0x184430e80b910ca)) (q (w 0x6f205cc0f501ba 0x1ca400b40f58d52 0x223424c849b087e 0x2de25080b70176) (w 0x2ee1ba833f1a0d 0x31405d89d9106d 0xbc444687ef0df2 0xe5c3e384910e5e))) (q (q (w 0x2dc43d80dd0732 0xc8468687c6816f 0x2e405b8865064e 0x2244125884f01da) (w 0x2e620f8484816f 0x11bc63484a11839 0x2e605c84828177 0x20743d4826303a1)) (q (w 0x13c672806300be 0x307424140ed81b2 0x1a4c0bf80ec883f 0xe5c1cc84910e5e) (w 0x31441b80bb10f6 0x295451640ed8f8e 0x1244393890501da 0x2ec43d83970732)))) (q (q (q (w 0x22543e3887f0996 0x21946738d088177 0x20dc05d82f1060e 0x2ee3e38895018a) (w 0x3401580f914f9 0x294c3d4888d0172 0x2ec2428483097e 0x2244427824b016e)) (q (w 0x732076c87f0726 0xde40bf814b046e 0x9ac1808a95050a 0x207467288370937) (w 0x19ec37c80630c1a 0x1cbc34980d9009e 0x21ec1cb83990922 0x2dc44a80ed08de))) (q (q (w 0x1532076c84f1122 0x184c14e8899066e 0x1cbc39387130dbe 0x3441b849104d6) (w 0x3ec276887b1a12 0x12242fd860308de 0xe644468397090a 0xb2440e454d8736)) (q (w 0x1cac3868bc70c1a 0xe5c237887b0922 0x5fc54a45b58732 0xb2467b81cf106e) (w 0x1cac3868bc7103a 0x1ca61cc83970922 0x2e62488c2c90c15 0x291c41b87090e9e))))) (q (q (q (q (w 0x244440e80230b16 0x220c1ca83970e52 0x220c2da848301f6 0x15341d9802b180a) (w 0xe4c44a80ed10ca 0x92c44880b70176 0x2072076c87f109e 0x1cac3868bc714f2)) (q (w 0x21ec1cb83990922 0x61c570888681f7 0xb24222881d1542 0x226432d86090cb2) (w 0x5fc19b86110c26 0x9ac54a829d0e26 0x1cbc36f87270736 0x21ec1cb83990922))) (q (q (w 0x20dc1628cf88a9b 0x3ee07d88830a9a 0x55c30986170691 0xa1414e87131106) (w 0x20dc10b826b0a9a 0x3ec178831f15da 0x1fb444687ef06de 0x1b7c393839b1116)) (q (w 0xe64248872f0cf6 0x126a07dc87b072e 0x364027867b0df2 0xe64248872f0d26) (w 0x89c5314349872e 0x59c47681cf03a6 0x126e44687ef19ca 0x126c1a4c349106d)))) (q (q (q (w 0x3640278063103a 0x1cbc34980fb10ca 0x3b4250887b0922 0x22541cc83970726) (w 0x92c44880b70176 0x213c05d80dd109e 0x2de05b88910496 0xdd205dc58916e9)) (q (w 0x96456640ed9906 0x92e309895a81f7 0x17da24dc1330a81 0x184c1cd839904d6) (w 0x129430388908a9b 0x2de44880b70b6b 0x2d1a2fbc4a30c0d 0x12424c472981a6))) (q (q (w 0x11bc250888b892e 0x2446069849c91db 0x16024adc45f0a89 0x49c29f49958b7a) (w 0xc9c4b5888294a7 0x20743e38a0d09de 0xcfc43282c9084a 0x9ac2a6829d112a)) (q (w 0x1a4c3a78ce5106e 0x1c9c39686090dbe 0x129443f89e90e5e 0xe6c1ca8399072e) (w 0x3394304442590f6 0xe5c248872f0d26 0x317a2a6c87b0732 0x17246624a0d8b92)))))))) (q (q (q (q (q (q (q (w 0x19642fc8c5e968f 0xa7419b8b758b92 0x9ac248872f0dbe 0x109444c854d106e) (w 0x181c43d8399072e 0x21fa2a6c84f143e 0xa2c2af4b93894a 0x307602f80d89733)) (q (w 0x181a66ec72d0971 0x61c54a4b939726 0xb141648837103a 0x19d2673c399072e) (w 0x33743b04675830e 0x98c2f34cdd8176 0x113422b85bd0f52 0xe541cb83e30ade))) (q (q (w 0xf8406c4cf58736 0x1d7c67a872f0d26 0x33de25c872b0e1a 0x339c163834910c9) (w 0x15d444a817f03a2 0x179c2f485bd0b52 0x33621a4c39b072e 0x33944b8439b84c6)) (q (w 0x11740098cdf106e 0xd2402f87a908c2 0x33dc1f2804f0736 0x1d7c67a85851106) (w 0x1cbc39586930e1a 0xe5c66e881d0972 0x21ec05b8395111a 0x1534443884f143e)))) (q (q (q (w 0xf3c24e40b79726 0x2de05b88908693 0xe6e099831f0201 0x25922a6c51b0a81) (w 0x4c67749658642 0x2a3e2d48a8e92e3 0x25c266cc5c90bbd 0x14642a1488d911a)) (q (w 0x337611485e492e3 0x267a66fc54b0ac1 0x17ec31e499f8a16 0x106420e848119cb) (w 0x33be19f829c99cf 0x224267ac2c910ca 0xc0414245b58b6a 0x33e649f865099ef))) (q (q (w 0x2ca683c61d1645 0x34362308d0b80fa 0x2d942948521111a 0x290413181cd11e2) (w 0x13c02f87c70f52 0x33d444c80d9018a 0xa740bf83370c12 0x264441b826b152a)) (q (w 0x2dc1cc87ef072e 0x12e439786930dbe 0x109444c40b7909e 0x220c66286070b92) (w 0x207405d8bc7110e 0x1cac386875f016e 0x21fc427848b0972 0x287c43d40b78b6a))))) (q (q (q (q (w 0x10f42f040b7816e 0x2dc44840bb8bd2 0x10962e985e0816f 0x126225cc3d9092d) (w 0x33c42ae449988ea 0x6740e745b58ac2 0x1ea62d68564839f 0x12023e3c61d193d)) (q (w 0x67415847ef89c2 0x223628b8c1e909f 0x5d2478c6a10325 0x16b42af4a418416) (w 0x2f1e1b482b4952b 0x326260fc30106e9 0xa7a64cc3f508b6 0xd8c52c4cf19242))) (q (q (w 0x7bc5128a6314b3 0x258a67ac25f04a6 0x9342f049638492 0x343e32289f50b9a) (w 0x34460cc824d03a1 0x344e20a84ab07e5 0x34561a1834512e5 0x82468bc03102e9)) (q (w 0x17e42af8d198aba 0x346e2d4896b0c7a 0x15bc2b98221031d 0x7bc4fa87509a3b) (w 0x347e23986708ea3 0x267e26a8475133d 0xa72690c3611539 0x348e47d89011242)))) (q (q (q (w 0x18f410882df03dd 0xc2c4da4d258c82 0xc2431949b58c26 0x34a62dc85629a4f) (w 0xc2414281fb0c6d 0x2692695c9051316 0x33da696c33f09fa 0x124a67bc13b027e)) (q (w 0x25261df8b4f1292 0x34be265830713bd 0x2f8a698c3550559 0x202a5f1c13b027a) (w 0xd941594d338cc6 0x2bf269bc1951a6b 0x16742a94afd8346 0x255e4ab848e9a73))) (q (q (w 0x32da69dc5af12b1 0x180c1484d3d8b52 0x1fce50f87f29a7f 0x350636e8691155d) (w 0x4fc09e8d43853e 0x26443ee8d330fca 0x35162e48a9c9a67 0x1932699cd331015)) (q (w 0x352619f8d478db2 0x352e32f85fb0939 0x353609f813d053d 0x353e30984fd0c95) (w 0x2ec26a8c4570a71 0x17245224bb18332 0x2bcc5958a609aa7 0x11045504b2b995a)))))) (q (q (q (q (q (w 0x283a6aac57d195b 0x1eec4028139024a 0x355e69987e1018a 0x35666998cf70fc1) (w 0x262c6ac8d570fd1 0x356e15f880a9aaf 0x262c6ac87e91aae 0x98409283909aaf)) (q (w 0x1f726aec80b0592 0x1eec3488d5d155e 0xa7c06282f10dba 0x1fa46ab87e5050a) (w 0x4ec09f813d1ab2 0x355e4c58d330fc2 0x16243fd8b470ffd 0x2f8c56187f70b16))) (q (q (w 0x35663548be2968f 0xee42818bfb07c9 0x1d9465c86b5074a 0x16243fd85a50ffe) (w 0x1fb40eb80630b16 0x10546ac859d1006 0x282c3bb8631095a 0x4fc5a388130c26)) (q (w 0x1e5438486a90282 0x19ec3c786c90602 0x1f846ab880b19ee 0x202c16087dd1a66) (w 0x1f920a0cd5b0fd2 0x4fc09e8141053e 0x202c3048d570dae 0x75e16086088283)))) (q (q (q (w 0x264a3bbc54b1419 0x1eea3f6cba705e2 0x1fec0628d1b09de 0x1b6c3568be30b16) (w 0xb243f287dd1a9a 0x203c69987e1057e 0xa12401c6090282 0x204c30e864105e2)) (q (w 0x3143dd84ef1a5a 0x1b7c4c5872d0f36 0x4fc6a686d70dba 0x203c69987e10276) (w 0x34143dd49938282 0x1f844028139018a 0x504407861d1a66 0x1eee23f8cb88273))) (q (q (w 0x1ffc402cd1b0b52 0x2f8c33e85890ff6 0x18c69987e1027a 0x1fb4142413d8fba) (w 0x12fc68d87fb0b16 0x262c3a7894f0a66 0x13f409e86a90d5e 0xb043ee81391026)) (q (w 0x182430389930fca 0x34cc3f0813b027e 0x2b0c3fb8141101e 0x121a09cc8030fd2) (w 0x102c268413b8bf6 0x4e609c880a827b 0x2ff421685ed13d1 0x50613d8b1a827f))))) (q (q (q (q (w 0x1fca3eec44d0a6d 0x10f42ed41398272 0x17a23f0c5e10bd2 0x1dfa3f2c5af08be) (w 0x26323bfc46f093e 0x4e440547e9864e 0x1fb615d8a888273 0x339a171c46f05c5)) (q (w 0x163468947f38836 0x1fee26c89188fef 0x11da3e4c61d0f91 0x100464c4477801e) (w 0x200e15b8afe8fff 0x3022405c58714e5 0xfd453e480f83e6 0x1b4003806e9027))) (q (q (w 0x1be2c3899a80db 0x2f5a442c4731109 0x15244fb49198816 0xbe41848bc29327) (w 0x30c5ce499b8272 0x5c61349f78272 0x121c01886fa94e7 0x26045f686450bf6)) (q (w 0xa7a53ec4ef065a 0x2a260c3826b0dbe 0x61c13589ad0d4d 0x1d5c1ee855495ff) (w 0x2bfc1eec1b91512 0x15240c385870ae6 0xf742b94a8982a6 0xf762a481870b0e)))) (q (q (q (w 0x2d1e0c480530371 0x2e762d8825f0bd1 0x13d427e8b8910f1 0x32d25c4c8730fd6) (w 0x13744c04ba78b96 0x25ac53e49818c3e 0x17e42af4a7d865a 0x18125ebc5a91646)) (q (w 0x13bc53e4be39912 0x183615d860c94fb 0x199c27584d9173d 0x16042e685cb13b2) (w 0x240447d8cf102fe 0x36443783b70d12 0x1fac031867711ee 0x2b0c4358b8910e6))) (q (q (w 0x198c4268a1f10d2 0x240447d8cf09713 0x2e265c4881a97f7 0x2e22504c5bd1411) (w 0x11ac2484b899322 0xb6414d4c09877e 0x296c2b8429b85ae 0x15be1df856e94b7)) (q (w 0xcac3224c278a92 0x1ce42834c998b62 0xefc24845078d72 0x2d3c62d829e8e73) (w 0x33c6139829e99cf 0x8cc2e983d50099 0x34162eb865e99ef 0x344e22f84e70a81))))))) (q (q (q (q (q (q (w 0x12b625684af0a5d 0xdca3f7c49f0fdd 0x320e19f826b1906 0x4e4280850312e5) (w 0x35362ff84869a67 0x355e29b840b0a65 0x2be2527c139149d 0x4e43694af98272)) (q (w 0x104e09c84128da7 0x1992330c1390cc1 0x4e433746658272 0x271e09c89c68cdf) (w 0x1aea336c1390cd9 0x4e435e46bb8272 0x1ade09c86b68d7b 0x1aca335c1390cd5))) (q (q (w 0x4e40ee46b38272 0x202609c880883bb 0x25ca5f8c13917e1 0x4e461e49738272) (w 0x2f0e09c8bc2987b 0x2f9a187c139061d 0x4e40024be78272 0x2eae09c8baa800b)) (q (w 0x331a5ddc1391775 0x4e468a4cc78272 0x345622685e88273 0xfca6acc44f12e5) (w 0x1a8c0c84d5b9aae 0x1afc3994d5d8cda 0x1aea09ec13d1abf 0x54c4104d618cda)))) (q (q (q (w 0x176c2f14d63913e 0x3096612879a9acb 0x359e10682010bc5 0x57e0af866d0d35) (w 0x5c00680130e91 0x19bc1f94d699166 0xde419c8c3c9ad7 0x4bc1c64d6d86ea)) (q (w 0xd146a389f29adf 0x41a6a3c18b0b82 0x72a085c1050216 0x18f26b8c1d10052) (w 0x8440834d738bfa 0x51452b4d758426 0x15426bbc58114af 0x1cc42674af795ee))) (q (q (w 0x840af4d798d6a 0x7741a5415f850a 0x67c1e9857e83bb 0x13ec27b87168697) (w 0xabc0ca8a009af7 0x197a500c2c10566 0x5fc3ac4d7d86c2 0x35fe0208aa08eb3)) (q (w 0x15ea6c0c1530379 0x165c6c1c57d0096 0xf4c4884d858b32 0x165c1328a1c9223) (w 0x12942ca840107f6 0x157c68b82c50c1e 0x16642ca81e30aba 0x9fc30243fb91a6))))) (q (q (q (q (w 0x23b423784b8943b 0xfee1fd88be9b0f 0x6da6c4c5f30add 0x2bfe0c3815315fe) (w 0xafc162885d108a 0x20ac1fd8587046e 0x1a9c4cb8a8887f7 0xab466082ae9513)) (q (w 0x362e30488d29983 0x9846c583fb11a5 0x183c15f8a2687f7 0x6f44e082849b1b) (w 0x36324e0c15304d6 0x32d455088b30946 0x165c2be857b1b0a 0xfec46485990802))) (q (q (w 0x30ce35e8c3287f7 0x1f526c6c3b70925 0x234a3eac8d71a02 0x345c2ae43fb87f6) (w 0x16540f18d8f8abe 0x11ac3894d918b32 0x365623185de9b27 0x16542cb8cb51166)) (q (w 0x13f46454d978b32 0x13f425a84929917 0x99c6cb88d29b33 0x365e0f483fb03c6) (w 0x234a6cdc4e30a81 0x16642cb88b3196a 0x367e5c584909b3b 0x70430784a31541)))) (q (q (q (w 0x234c2be8d850af6 0x365c2cc84010b2e 0x11bc3f744019b3a 0x1fbe58f84868b33) (w 0xbc417f83010fa9 0x25ca3eac5950b36 0x840ae4b1f867a 0x7e40fe855282bb)) (q (w 0x2644277833083f3 0x166c0f189590c7a 0x7b61fd859503da 0x24040eb892510b9) (w 0xcdc18083730dde 0x166c4c88659108a 0xfec43982370b2e 0x25ca0f6c1ed11ae))) (q (q (w 0x7b446941fd844a 0x235e25288d283db 0x361617982fd0d79 0x211424987d512b9) (w 0x21cc11b82ad04ea 0xd6c471495d87f6 0x1bbc6cbc8fb1252 0xb044ae833706ee)) (q (w 0x13f41df8c8b10ba 0x235c45984a1114a 0x23241fd8873046e 0x7b446d88d30802) (w 0x21143ea8c82914b 0xfec439885d046e 0x236c4528b731286 0x2bfa0f6c8d303da)))))) (q (q (q (q (q (w 0x9bc36947d58b0e 0x2a4c0de48a584da 0x364403188bf02a6 0x162411b82bb108a) (w 0x211641584011192 0xcfc45fc0630dd1 0x1624422885d030e 0x10044648873046e)) (q (w 0x1824415c3fb1056 0xc144b9484583da 0x170435b485d85ee 0x211642288d29193) (w 0x235e2ca85971b29 0x261a4a1c3bf15f5 0x177c19b84f5089a 0x235c45986590cae))) (q (q (w 0x7b4133884511b6 0x7a42cb859b03c6 0xfec43982370b2a 0x7b61b48aee83c7) (w 0x327a133c33719f9 0x18c0de43fb89c2 0x23ec4cb8942908b 0xa0e141837890e7)) (q (w 0x22ce0f181c11b15 0xa9c415865911b5 0x6ac2cb859b0c12 0x10040f181e91166) (w 0x26ac49241e391a6 0x16542cb85e083d3 0x1e7c32841e383c6 0x13f419f84b51242)))) (q (q (q (w 0x100647d8738854f 0x165668e866d0d45 0x3664490856d13a5 0xcfc15384fd096a) (w 0x166e38787608b2f 0x1d7447185f10add 0x13f46a787970cf2 0x1c3e27e852e8adf)) (q (w 0x20ae2a88a6f07c5 0x1e7a459cc6d06f1 0x92c3cfc91f1242 0x54c14248d3867e) (w 0x236e4e181bc91af 0x1141ec494386f2 0x261e27e849292bb 0x15462aa8c3f0aa1))) (q (q (w 0xa124d5c0c11ad5 0x266c5e18a6f84da 0x13fc2df864a9337 0x11a4280848c95df) (w 0x19ac3b24afb877e 0x54411e81bc8ecb 0x1166390845895ff 0x11cc13e80cb1579)) (q (w 0xfac20885388e43 0x2fcc29c4abd88a2 0x1b0a5b9c451074e 0x91402d80550cca) (w 0x30fe03183ea97e7 0x31b635b8185138d 0x271a68ec46b138d 0xdc4f74d8b8782))))) (q (q (q (q (w 0xcec35d4d918072 0xbc0834d958682 0x36860f982849b3b 0x18da6d1c5eb0ae1) (w 0x131c22a4da5881a 0xdcc0d989f288ab 0x87c11285709b4f 0x123421a8c8e8ae3)) (q (w 0x146c6704da98a06 0x146c1b4865c9b57 0x16843184dad8b92 0x6f410c81929b5f) (w 0xec0dc4db18372 0x36d619f864c9b67 0x164c6dbcc9310e1 0xc8c5b245938b1a))) (q (q (w 0xc146d74c2f985e 0x175c1b58a9c9b5f 0x36e613886ba8baf 0xad2478c8f10d6d) (w 0x69c2bf4dbb8c02 0xd4c0a281ee9b7b 0x78c15782b1069a 0x370634f8db09b7f)) (q (w 0x1326e1c61907e5 0xb5c3274dc5811a 0x17245af4dc78c36 0x1f0c193884c9b93) (w 0x29be17c8a6e9b97 0x22a6e6c3270719 0x1f1c424408b8446 0x373e1ae8d448447)))) (q (q (q (w 0x36ce24880391b65 0xab2520c02d1481 0x19626e8c147028a 0x17242be4dd38b92) (w 0xf9a6ebc54b1bab 0x6f202bc3c100ae 0x17e42ae4dd983f6 0xd460f183509bb7)) (q (w 0x24b20f7c1e303dd 0x78c4fd492d83c6 0x26de0f189b693f7 0x27d2522c1e31489) (w 0x78c53149f583c6 0x29860f18a6094c7 0x288a576c1e315d9 0x78c5814a2383c6))) (q (q (w 0x25060f189409607 0xd82401c1e31005 0x78c587436183c6 0x2d660f18b58961f) (w 0x27625aec1e316b9 0x78c5b649d983c6 0x2b560f18ad496db 0x219a006c1e30019)) (q (w 0x78c56b486783c6 0x81e0f1820695af 0x4a12dc1e304b5 0x78c00b401383c6) (w 0x199e0f18666802f 0x310a606c1e31819 0x78c5734c4383c6 0x318e0f18c6295cf)))))))))) (q (q (q (q (q (w 0x2d4a61bc1e3186d 0x78c6524b5383c6 0x2c360f18b0c994b 0x45263cc1e318f1) (w 0x78c59c411583c6 0x2cae0f18b2a9673 0x223a63ec1e318f9 0x78c56c488f83c6)) (q (w 0x283e0f18a0e95b3 0x34924c4c1e31311 0x78c6904d2583c6 0x258e0f189629a43) (w 0x33d2687c1e31a1d 0x78c3a84cf583c6 0x29ce0f18a728ea3 0x28026a9c1e31aa5))) (q (q (w 0x78c6be4a0183c6 0x35de0f18d769afb 0x20020f1c1e314ad 0x5143fe88151bae) (w 0x3776006876e94af 0x1aea6efc0d10565 0x4e42834de1867a 0x3400b873a8a0f)) (q (w 0x37960958ce09bc7 0x1cf26f3c0170e3d 0x37a600680170026 0x2e4409481250f39) (w 0x37b61b482ac9bd7 0x1f326f7c31d06a1 0x37726f8c125025a 0x2a526eec0170026)))) (q (q (q (w 0x5943d44a9582ca 0x3400b87188f53 0xe2c1a689629be7 0x258c43e4df58722) (w 0x21f66fa831516ba 0x1fc26faca8716d9 0x37e64ec8df786d6 0x7ba6fdc5490aa5)) (q (w 0x1dc0194dfd86d6 0x38062f782849bff 0x379e00680131bcd 0x380e17982fd0d75) (w 0x18ca702c3070f7d 0x17444ec4e019c02 0x51c0a182909c0f 0x382e2a485549c13))) (q (q (w 0x24c2682c36b1a09 0x2440544df99bf2 0x383e02880d89c1b 0x3846126825903dd) (w 0x40403d80df03dd 0x7ba709c9f5020e 0x2e7a70ac36506be 0x6270bc5210a52)) (q (w 0x386600680170026 0x386e29085291ad1 0xa1270ec51b1bf1 0x37ca70fc2fd02ae) (w 0x4c6f14df38026 0xd361a681ee9bc7 0x2e0c0c8c21f0321 0x4b442a4cf199e2))))) (w 0x21545ee88b69c43 0x389612a892c9c47 0xc9418a896316b1 0x12c7)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2435204420304654876676),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1026920227353051177),(19,515044718053547161499015979150),(43,12101532534548031938567),(44,1477237858892283921),(54,11275468937),(55,13208364209366676987945),(69,1216014784571498502),(77,113260906021007),(91,1491011),(92,14497235149),(93,15839387824),(118,292768064666525746),(120,6493974569610130817159),(121,34088551759880),(122,15348159470078624301064),(125,130855642439849),(129,8117414171977224265868),(133,1004423675800428684),(138,1148548760823152785),(156,2576128490155799620174094440783916),(157,16846127300),(158,2515281262251981717995589676318748),(159,945892588104301574292467490895),(160,9224227824150620070045),(174,1315079681447624741),(175,51177306242105847302383458256748167174),(182,936844940499099788),(186,810742502202318980),(187,1026919682631073957),(188,1026915284316102788),(189,1026919682362613892),(190,1026919682631049348),(199,10846928735012546469894),(200,10847144917140509089798),(201,10847144912193109417990),(212,819750800968704134),(213,1035927981531660455),(214,1035923583082487942),(215,1035927981531652230),(225,1121523314164293729),(231,8523224525001905701000),(235,16711606441),(238,38085074311363111413989420),(241,1040433780048076967),(244,292768064666525749),(246,140204511600823),(247,102266259734690),(252,13134550210374361653293),(254,2251609936497372893390938420232236),(255,126034501461787381667758092),(259,9335043396581027332258),(273,9408870922864898834484),(293,14093884498192558989367),(301,869296994543485073),(307,140203706294335),(319,837769598330101906),(321,1441187618443624485),(323,17114833101),(333,1396149423549374502),(337,26297162157932335384117286),(339,4685968444013389815863),(365,68915708509054978382692484),(366,126941712344346214680379418),(369,136904097587350),(373,139104932864210),(374,124258908332187),(391,307041168527758110209454997532),(420,8191322758109539254407),(421,1040455773166313607),(422,7121303500597706981538),(424,1148524020670759074),(429,1720444882952806462),(432,1148522920622260386),(450,106115624304785),(457,80273342496835),(461,8302025731202339807386),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1459221259950268420),(474,125358017388676),(485,13134644787616005505101),(490,126458200178887),(491,176478126571600),(492,126457663250566),(493,126458200121478),(494,886454532439467932373360123940),(505,15053020595190753755202),(507,923326993851793540),(509,139105000005857),(510,932334193106534532),(512,227056064061522),(513,986377388634980484),(514,119860593524899),(519,1589840494832894014),(521,484579372508127609298420768501293839138852),(523,15385147562957692182545),(527,9298167939327409668252),(530,129756265054383),(554,1585335794821341201),(556,262472305868950137102397882384),(566,1837518131762454546),(571,1035946675980648595),(588,999919528296767638),(589,8302034753246813757597),(598,1585320401255948368),(601,1144052860663341242),(602,12655038445049581412407),(604,69521425955105635693084806),(632,1139547059999326365),(643,17614218290707897049534109230584750124),(644,57179973910536),(664,107598235323386769858469924),(666,106115154485405),(678,1148541614803255456),(680,7221260807318735326679160785797124),(683,1720506457818873950),(695,38388006954236044213231703),(696,13208337187768711503919),(699,4686035995257544867895),(712,1603340298196131876),(713,1711473419906539573),(714,487301631484059930168359232224634370834436),(715,38387896242242555199627319),(716,139103322169540),(717,1616849446199934984),(722,1639370194458083372),(723,1639378441399271468),(730,8449626707038980866180),(733,1135037413527748780),(738,1648378493358686254),(739,1648386740299874350),(747,140204712976559),(749,1144045712428351662),(763,16711950551),(774,136903694672053),(788,1144052860663316666),(794,89464348038150891455676424),(809,8117490733720645378193),(816,1751936540138848260),(817,16711606453),(818,1769950938648330244),(819,9335092953770523852962),(820,3449113),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,945855437886111891),(825,1878069772278399036),(826,314467903397401868480129982505),(827,463922444504588329),(828,3449175),(829,3547445),(830,10920927384338228887560),(832,3318031),(833,3481873),(834,3547409),(838,2629913),(840,3514649),(841,3547417),(843,1148548762098712766),(846,3350821),(848,3252519),(850,3350823),(853,3449129),(854,3481897),(856,3547433),(857,1769972931565568044),(858,14352044320389790793794),(859,1783483730447679532),(860,14499618272979467206722),(861,1819512527466643500),(862,1842030525603495980),(863,14794766178158820032578),(867,125358822801540),(869,2531609),(870,3449141),(873,2150190453584585897409895756611588),(874,2548009),(876,3137847),(879,3547447),(880,14942340130748496445506),(881,1116978477883990077),(882,3187007),(884,31434469665959508711882760),(886,80273342496875),(892,3547457),(893,130307430326404),(895,3285317),(896,3318085),(898,3318109),(901,3449161),(902,3481929),(903,12987079838376689066064),(905,1878068121400131634),(906,4685968442362645954608),(907,14610298737421724516418),(908,756685010740740136),(909,1026900988382969956),(910,864771401797632064),(911,1134987379439861884),(912,12282208403),(913,1143994578694602878),(914,2941225),(916,9408852906269715611783),(918,3514711),(922,963850593599782998),(924,188023401275474),(925,819735405523927094),(926,1035908187637710950),(931,235851754471441),(932,1008886589873487968),(935,3416421),(936,76473265944715673285705885),(937,3481957),(940,1071983720074371111),(942,3449191),(943,3481959),(946,1643872141999194156),(950,1783486482179801134),(951,810728206269186100),(954,657604719426961424),(955,140204444541157),(956,20937876497285489741964483696322510914),(957,107598382910851808959569961),(958,126034354072493372836585513),(959,16980386007),(960,136354073264332),(961,15385071003414905503780),(963,990912327162527901),(964,1040455772025577641),(968,3137857),(969,2398355985748044693540),(975,14130777969297078075447),(980,125907236135081),(981,1139548160584810669),(989,1062976521022185689),(995,140204712960220),(996,9408969986663807099036),(1002,3800484172986658979881),(1006,193528073035870),(1008,1144044063160664238),(1010,139103322087600),(1012,139101979811997),(1014,1121500773102297223),(1015,107602515458907531882807332),(1016,140202632265903),(1017,139102718140621),(1019,15053034108739421585474),(1021,16980336856),(1023,1148556458747240655),(1025,869295345544478880),(1026,9335092958719601180840),(1027,1035926876180766772),(1028,14648255077280830210052),(1029,31133566403654604560826376),(1031,114861087508177387602190381),(1033,76170591772475986719899784),(1039,810733703222796349),(1045,32644834507279763107266628),(1052,1013431976714764495),(1058,1333122667527872548),(1063,8523224525002509721750),(1064,139104060145821),(1070,2535563670948496279326200072478766),(1075,58337607600940520094040209),(1081,15237479035876493942822),(1086,76471679362600695279927456),(1088,14765670469),(1090,15302590611),(1092,1860056471401144375),(1093,999917878962176135),(1094,140204712927439),(1095,1148544911525945506),(1097,136349240836228),(1099,3837359667078345818120),(1101,140204712902846),(1106,2150190453584401461496005454520324),(1113,3579091739246523285552),(1119,3837215535395447840806),(1124,119688342114800850189107244),(1129,4686035996358532931639),(1131,11363649245956354228265),(1133,11843278096073809494024),(1137,1540287703718486098),(1138,76473782579684604398510133),(1139,2892057),(1140,828761848849604741),(1141,1148524020133961878),(1142,136904097587335),(1143,1720444885033271358),(1144,262474118076966323544475885574),(1145,2398355985748178935846),(1146,227055460081734),(1147,51682885550088),(1148,108313439240333),(1149,3383639),(1150,1544791851490902024),(1151,3800452665382460006408),(1152,3383607),(1153,1144034165945630846),(1154,3416445),(1155,4612172460519632535612),(1156,1589839396126687324),(1157,4612235516962065334364),(1158,4612235513113774637133),(1159,923346238124040346),(1160,1040453574143393927),(1161,131401304367238),(1162,130857387319462),(1163,103366643876021),(1164,114861087508177387602452557),(1165,51682885648401),(1166,1589840493758890039),(1167,1544804497485185079),(1168,188022797295667),(1169,139104060408024),(1170,170428463505461),(1171,140204713017564),(1172,3383679),(1173,3137917),(1174,106115691282594),(1175,13208364209916567396422),(1176,140204712886460),(1177,136350247157824),(1178,209461327659056),(1179,9408695258289840373902),(1180,12950091770787864870978),(1181,436900847076171858),(1182,4686022494356415168604),(1183,210562987049040),(1184,1148544913472061602),(1185,31434469656952309457125384),(1186,140204511576257),(1187,140204511518913),(1188,463926293265309734),(1189,1148519072331514006),(1190,1148519072331612310),(1191,3514721),(1192,2892097),(1193,123709958054038),(1194,1391648023146627120),(1195,14094852773213029253207),(1196,140204713017532),(1197,1013430876934611104),(1198,126457663250575),(1199,292768064330924070),(1200,311992929939422362203222278210),(1201,76472859994757108879138978),(1202,1139516820744904864),(1203,1860020734655873062),(1204,945882303675396962261567692846),(1205,139103590645948),(1206,139104060145843),(1207,170978420703280),(1208,1013428677374501024),(1209,262470492037476332793191841836),(1210,103366442524819),(1211,1148557008569761967),(1212,1139548159443738805),(1213,15101296855),(1214,108211847831768195333365839),(1215,13134550210372348305444),(1216,139102919237789),(1217,1720444883154198590),(1218,139102718148765),(1219,1540300898059345990),(1220,58337718299419912026103985),(1221,3416373),(1222,139101979771037),(1223,7010591510958125162646),(1224,16711590057),(1225,107598235332395619655786537),(1226,127006881923183),(1227,3383655),(1228,2941285),(1229,51177813401382350662789591059287801872),(1230,139104194699472),(1231,1139534415481462938),(1232,9335065933273479381197),(1233,140204712927420),(1234,14094852773211955454014),(1235,101166009729078),(1236,130853696282789),(1237,262470492037476332792855969796),(1238,227052842532902),(1239,3121461),(1240,3121509),(1241,37783433305389451108974621),(1242,14020097521897922011165),(1243,869295894964748445),(1244,11437553318590417354790),(1245,226503757905980),(1246,4685765761687045423142),(1247,4612235510912603635741),(1248,257522055762161382530610438152),(1249,2629929),(1250,1017933926403367090),(1251,1787965337157812228),(1252,274854729019115366590001463342),(1253,21103746043025664075431042373938323519),(1254,3837359667078345834504),(1255,3837359668177857462280),(1256,140204713033950),(1257,38387896201690914952200230),(1258,3514697),(1259,136901480063140),(1260,1139514621721690274),(1261,1711498158918287420),(1262,2695465),(1263,4612235510914550038588),(1264,4612235510914415722556),(1265,1387141674270367780),(1266,13134635782615975370788),(1267,101167352160420),(1268,12618144956902162448454),(1269,6789194545579271790725),(1270,139102919516317),(1271,12618969110135272038438),(1272,1441221704109449264),(1273,1396149973036736550),(1274,1139514621251829917),(1275,222655534047238),(1276,4686022487209388245054),(1277,828762948898144406),(1278,9298023808193998979227),(1279,2810167),(1280,75262642858011976906588310),(1281,226505905651804),(1282,188572754493532),(1283,3579091739247999860806),(1284,11812069457),(1285,1711437685778513980),(1286,140204444541154),(1287,7121271975399509983389),(1288,194068164886588),(1289,3579091739246523301948),(1290,125909249663172),(1291,1071976571437711533),(1292,9187550532427432124542),(1293,15973613741),(1294,75566202600093828680941714),(1295,2040023),(1296,140203706269883),(1297,1135037963283595468),(1298,1148555905367113890),(1299,833265998501306502),(1300,4612235516959917588540),(1301,4612235516959917514800),(1302,3210102802481504731174),(1303,4686035980413466746918),(1304,3468379737511575330854),(1305,990895282853224595),(1306,14497235037),(1307,990895282651799692),(1308,1117010918041362486),(1309,62870636653085369849487502),(1310,105563585773621),(1311,16711688375),(1312,98967322140813),(1313,9261251928781256573075),(1314,1135037963283333292),(1315,1477236207812902953),(1316,8191210155471317213334),(1317,18790817809),(1318,1017933926738911410),(1319,7748194942241065255946334895611948),(1320,846777897297813668),(1321,1013431976714764445),(1322,1711436584052031539),(1323,89618654216292),(1324,9408965480865357799581),(1325,886458763938104537795170590758),(1326,940942028867007175288410374204),(1327,1477237857080344617),(1328,869298644079460514),(1329,851279847053607069),(1330,125909249327237),(1331,3837359667078345834564),(1332,9224371956933029675165),(1333,1148538865957093533),(1334,139103590695076),(1335,1387177408666705956),(1336,7674638254518985392264),(1337,981897982156251301),(1338,92370050818182),(1339,101167217918125),(1340,16711688361),(1341,2695176),(1342,16980025501),(1343,103366241058867),(1344,1121499673590669476),(1345,154485746286640),(1346,11275468809),(1347,17114808495),(1348,10957829906074121445417),(1349,1139536614974136484),(1350,1720444882952634419),(1351,139103590383803),(1352,3375112),(1353,2433032),(1354,125909249401001),(1355,1148555359906676919),(1356,140203706245310),(1357,1441220604597878813),(1358,140204713033918),(1359,9187442420738211446838),(1360,117661570228358),(1361,136903023714438),(1362,8781681617762845589669),(1363,7424248318089640411994315257593902),(1364,35738154827784),(1365,8117414164280642871429),(1366,436900846740570182),(1367,2293801),(1368,3375145),(1369,7674624745369370738828),(1370,125908847100037),(1371,1333121018595975206),(1372,9371909852130196578344),(1373,137454121574547),(1374,12987985065750416695304),(1375,1441187618913329169),(1376,76169411045734638519992476),(1377,2040033),(1378,139654687866976),(1379,14765719621),(1380,14497276100),(1381,1441220604597764125),(1382,15973589168),(1383,16711868600),(1384,1333122667527872550),(1385,15237506058024617959494),(1386,58337681387915715420618897),(1387,77076142290422957662797969),(1388,9334921797192467628192),(1389,7674638264415596716168),(1390,1616862093402554430),(1391,16711950520),(1392,127008962560166),(1393,1607853794636169276),(1394,8302007728900404797638),(1395,1148539963723579554),(1396,1013430327178879174),(1397,1117010917370028164),(1398,869298643609600157),(1399,14093884496543895789647),(1400,117661771554950),(1401,869295895300382880),(1402,896317493198864519),(1403,32644834507279762436161544),(1404,314470321470415540720478142508),(1405,1540300898462031959),(1406,1071983720276615343),(1407,89464348029149190027550728),(1408,139104999022653),(1409,869298094524874912),(1410,1013431976446255264),(1411,1013428677844271264),(1412,1013428677844263072),(1413,7121271975400583848096),(1414,869295895300292753),(1415,869298094524874897),(1416,8781474434586324025489),(1417,1139531664621764789),(1418,127008760193063),(1419,1040432681274720431),(1420,140204510666847),(1421,9224227824150620029085),(1422,9408708773487305965734),(1423,17614096554156082120668585983862038572),(1424,990895284665188509),(1425,139105000005820),(1426,127008760733831),(1427,9334921797192333410464),(1428,140203706310846),(1429,9408708773487171616928),(1430,140204511650014),(1431,124806919266468),(1432,12101532530699741241361),(1433,1130533264211607716),(1434,8191210148874247389329),(1435,7674714826158011121799),(1436,9408979025199076122786),(1437,9298023808193663434908),(1438,1031425481885761669),(1439,1076461478293684399),(1440,9408978989464948195503),(1441,1116971876787560489),(1442,13208364209916567396390),(1443,10920940922624901677063),(1444,1139536614974324900),(1445,8301827554674377588872),(1446,8117414159882596360325),(1447,1612345298226176038),(1448,8781650092566125265041),(1449,6789217068525882196125),(1450,12101532542244747280389),(1451,6494006103054195196039),(1452,8301904129064263057570),(1453,188023401332823),(1454,1139516821281816738),(1455,130857387729094),(1456,1720444885033402430),(1457,9297978754048064987190),(1458,1148539963522252962),(1459,9298194926832661831741),(1460,11437445232199360462895),(1461,1396256087116570679),(1462,1148539962448511138),(1463,125355601207437),(1464,136901815623861),(1465,107607384921959781234384973),(1466,140204444541118),(1467,118209446625427),(1468,118209647976595),(1469,1396172513025081351),(1470,7121262956098378498064),(1471,4686035998008270356542),(1472,1585336894333083677),(1473,170428463505427),(1474,106115690905654),(1475,9408956492909435797708),(1476,1139547607808778304),(1477,170429872848951),(1478,887303695062114436),(1479,139102986404027),(1480,864779643436367888),(1481,16710893635),(1482,127008023109798),(1483,3547177),(1484,8707894651363075236021),(1485,136354408882380),(1486,139102180974737),(1487,981897982156210240),(1488,14094708658021262041135),(1489,136903627784388),(1490,1148524020469465248),(1491,1121523315976560737),(1492,208924121587772),(1493,38085074315869460290191404),(1494,8412706204990915739805),(1495,208915598762076),(1496,127006881996969),(1497,1711436584052031547),(1498,136353871487108),(1499,1720444884831576111),(1500,1720444882952527919),(1501,421967749342159459622661963987299036446724),(1502,18790817799),(1503,1148524020469465245),(1504,945896811412547758550583722030),(1505,32038895664264827462058000),(1506,140204712902839),(1507,1148518522240155798),(1508,9408839382824302059682),(1509,11252991316006586122306),(1510,170427993694255),(1511,11437229051170506792998),(1512,114859759342597481028878381),(1513,14020088501504192159789),(1514,1711436584052072507),(1515,139103590383780),(1516,122060220711062),(1517,13208337187768711766095),(1518,139101174423733),(1519,140203236393136),(1520,13134568226422474448964),(1521,1126026365982359730),(1522,119687567288490562035482690),(1523,2515281262251981704483690610999300),(1524,968378385771675814),(1525,1765480330611507246),(1526,1139531664621740196),(1527,210015244607582),(1528,519972560299795235629690440237428496515116),(1529,163422896224259110650398244873),(1530,14765711556),(1531,13135104156977221902372),(1532,1477237857751449641),(1533,1860038328989442086),(1534,14094897809210108289103),(1535,14020088513049668231213),(1536,1441221708136063035),(1537,12101532540046328512520),(1538,108312969494662),(1539,7674638256168252850309),(1540,188023401275411),(1541,468427692124020744),(1542,9335178503470605254818),(1543,1148555359436914878),(1544,66498852647183993585401864),(1545,140203236311206),(1546,14094897809208564785231),(1547,990898033511342220),(1548,14093884496543492988990),(1549,16711868612),(1550,2293777),(1551,1441220604597878837),(1552,140204712566957),(1553,4686035998008270356540),(1554,210560839303228),(1555,13208364209916567396439),(1556,932341890627543180),(1557,127008023109777),(1558,995374690807808016),(1559,9408839382824771666077),(1560,269902968788186869195566759980),(1561,33551602663459632861003820),(1562,53332622835753),(1563,1026940575633998021),(1564,4686022485558174400572),(1565,1441187618913361937),(1566,14905446628855839596585),(1567,1477237857751433257),(1568,127008761110703),(1569,1026940576305135822),(1570,981902380337037398),(1571,869298094457921712),(1572,74959341374821065919332360),(1573,119688342092277903713206338),(1574,2891817),(1575,1950128466028929083),(1576,53332488618025),(1577,38387896201692564689477661),(1578,1148554809681100897),(1579,1148548762367148230),(1580,1945624866200469566),(1581,2941239),(1582,1616826354777866278),(1583,1148554810150936802),(1584,1148539962515620002),(1585,9408839380625144430749),(1586,122408425186410819356295234),(1587,571992890495254536),(1588,16711909591),(1589,16711868509),(1590,17613609726801645310645872814238875652),(1591,1148536114828992690),(1592,468400752277372936),(1593,193528878342238),(1594,9408965499558397796542),(1595,1585335794821480477),(1596,106115355779234),(1597,103366442524835),(1598,9408978994413287415970),(1599,16711688373),(1600,7674633752568625479820),(1601,4685765761687045447728),(1602,4612122903329531944989),(1603,8523413684433464918150),(1604,15436906723),(1605,4685909891719199383600),(1606,2941209),(1607,1720444885033402462),(1608,136903694753973),(1609,14020088513050138124341),(1610,53332622516241),(1611,1747456585514975276),(1612,139102986346669),(1613,193520556818449),(1614,139103322177732),(1615,139105000005852),(1616,139103590645979),(1617,188024743510103),(1618,9408978994413220331682),(1619,139102986404013),(1620,4612122919274464043068),(1621,7010550965915685666961),(1622,131406002446470),(1623,4612122919274464075836),(1624,14765744324),(1625,125909249466541),(1626,1121527164602957921),(1627,129757876101284),(1628,129757876101316),(1629,824251100920053800),(1630,972895730301067399),(1631,1040457421293019271),(1632,69520245219352135872135336),(1633,140204712624285),(1634,1121527164602982497),(1635,6936846556150277352341345514569732),(1636,33249297426094277889024070),(1637,12654934865557425012774),(1638,1035925232349929606),(1639,139104060448956),(1640,1004423673720004748),(1641,436900847076204631),(1642,68725987041367),(1643,14020966716625669070893),(1644,140203572125904),(1645,1126026915805282482),(1646,1071986467646464175),(1647,127008962543780),(1648,1013431976714305681),(1649,8301967182757513920662),(1650,139104060408019),(1651,3800484190578979258406),(1652,17114833071),(1653,1148548761964372158),(1654,140202833731774),(1655,1396185707835744306),(1656,93702598165046503502143494),(1657,1139540462862344349),(1658,9408654726442077364369),(1659,591804859909034297331337461895),(1660,4685968444013859700798),(1661,125908847050885),(1662,140203706294462),(1663,17114456254),(1664,1139548160517439645),(1665,1148557008569901229),(1666,1148555359436914863),(1667,140204712960188),(1668,1121502422705283250),(1669,62871706577752443885592712),(1670,7563957791726800871560),(1671,76473265994280557752893597),(1672,1040432680737775752),(1673,1013431975707672733),(1674,15839133777),(1675,887308094182588581),(1676,71335072983966311997833381),(1677,1139536614571540648),(1678,14647106653327127003140),(1679,99516138307731),(1680,9408979019151762096290),(1681,1860038328989499447),(1682,9335178522162974015650),(1683,14020088513049064284205),(1684,8449626711987856973988),(1685,15385147558008279416877),(1686,115465033918153988346748983),(1687,4612235510914549817373),(1688,869295895434641574),(1689,2576128491667288936085707345477676),(1690,828762948495523990),(1691,828762948495548566),(1692,13135149190774271000612),(1693,140204712763580),(1694,139103724937380),(1695,116010826244260),(1696,2547753),(1697,30239925542950),(1698,140204712976574),(1699,4686022490505305563183),(1700,11474446838077608960055),(1701,77077802650529023699435670),(1702,15235514564),(1703,14093884498193632993367),(1704,193520556802065),(1705,9408974511706863960236),(1706,8523413693230698774662),(1707,193520556818509),(1708,2150175605558518084890695901233196),(1709,1010265461440143036158426333250),(1710,252559716987521837668862312452),(1711,12876304794493026664514),(1712,262463237744553761983627837444),(1713,8412679160296561352741),(1714,76775497444674020832575662),(1715,130855843766437),(1716,1008926177124515936),(1717,262470492037476332790507159556),(1718,122113314174702019414515753),(1719,7121298999746992775313),(1720,828759099802173573),(1721,139104060407987),(1722,1067474069577007261),(1723,8781690619463803961513),(1724,262472305979671133941301526556),(1725,119687567288493311217205314),(1726,77078245444448234050519202),(1727,117661570228361),(1728,89464348029142593159110664),(1729,130857387704455),(1730,15089914069593136472110),(1731,9187514498681939878094),(1732,13208364209916567281715),(1733,14647106646730057334788),(1734,188029843783767),(1735,8707894651362471149736),(1736,12618969110134265028615),(1737,15385134050510213890067),(1738,14905541226988472623148),(1739,15237582618667923464254),(1740,4685909891719535009847),(1741,1013431975908999325),(1742,8117454704923626414213),(1743,12618969110135272095799),(1744,11363464594523140005933),(1745,13208422760010325221414),(1746,14020088496555651866684),(1747,6491138615640223706682639711019045),(1748,115465033918169381509677135),(1749,1148541614802862225),(1750,140203236532407),(1751,14020088513049668362285),(1752,6004321182859828938078344638955526),(1753,846840451219166216171825692679),(1754,14093884496544365289527),(1755,114855036976131106944147509),(1756,14905446623357811671084),(1757,1022421581300023446),(1758,1040455772025577607),(1759,7121271975400583823510),(1760,7951437456570546440298380358909958),(1761,123315119627687931564097602),(1762,7305658333200229924999),(1763,1720444882952626235),(1764,140203236565190),(1765,9334903781686459678748),(1766,9334921800490532733085),(1767,140204712976577),(1768,104465954168995),(1769,140204511649982),(1770,140203236540582),(1771,140203236565158),(1772,89464532510091380156342280),(1773,138004548853956),(1774,981897982156111924),(1775,855785096552431751),(1776,122105418783589787358388268),(1777,981897982156128310),(1778,123709958094993),(1779,1135026966690889852),(1780,1035947774888738918),(1781,88514981232656),(1782,1148519072331612326),(1783,9408708777335999340706),(1784,106113677393948),(1785,981897982156013608),(1786,1148555358832525474),(1787,17114579119),(1788,9408979010358152175778),(1789,13134568226422474448932),(1790,1148522920823586978),(1791,7231862353554427674757),(1792,114859316620739711664037924),(1793,14905446628856040955950),(1794,6198808639032118452264),(1795,9408979019701920637090),(1796,12349513891),(1797,13134550211474074664996),(1798,6494042131851214160008),(1799,18790621191),(1800,102266461036706),(1801,76472675441733133845897361),(1802,105015642783906),(1803,1148540514217754688),(1804,981897982155915292),(1805,1148541065248735328),(1806,9408979012007419617442),(1807,11363649248705133297709),(1808,869294794445946934),(1809,8265010639264086229046),(1810,869299743322611874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bda1a6c3530699 0x3443a443538b3a 0x8942e24af78196 0x7ee0fd82849c4f) (w 0x7ba714c45b0a81 0xdca524ce151492 0x49c3e24e2b976e 0x283e0938a0e9c5b)) (q (w 0x200247ec8fd0919 0x23f2427c147109e 0x16a46ed48fd877e 0xe32717cc9f1bb7) (w 0x32c4494e3198f2 0x35542bf4e3381a2 0x38d630488469aab 0x7bc12c8d7f03a1))) (q (q (w 0x24543c482310882 0xac413d86010566 0x2a2e0b28a8a8f13 0xae616082b9108d) (w 0x296271bc5cd0af9 0x124252cc1ef144a 0x14643c04ccb9996 0x38ee28c8e289c73)) (q (w 0x224a71ec5210f01 0x13d447e4e3f807e 0x39064e38d7a91fb 0xa5413b816103dd) (w 0x34ca721ca63051e 0x8843264e458b42 0x2a0e54180d89c8f 0x33822ecc5d90cbd)))) (q (q (q (w 0x8c46924ce18262 0x392630e889b13a2 0x218a630cc6116d9 0x1e0c3454e4b83ae) (w 0x143428b87808f07 0x38f62948e3c9c9b 0x2912727c5b11259 0x394657683230ba2)) (q (w 0x78e0f781e31c6d 0xa72729c5f90c42 0x1cac36f875f1b12 0x37d26c4c7390e5e) (w 0x16f46c44e5589ea 0x362644d89d1066e 0x1e22715c3411c55 0xf146644e57833a))) (q (q (w 0xf046b54e598a06 0x39760ce8d549cb7 0xde2500ce151401 0x2d124a8c53912a2) (w 0x2bd41cf4add95ba 0x2d160bf829e95eb 0x87e14f821f1755 0x1e023b2c7650b49)) (q (w 0xd9415a4bab88b6 0x39760688e5c9cbf 0x294a72bc2c11cae 0x38407f4a538a36) (w 0x50c0a281ca9cc3 0xf241e28d6a9cc7 0x26561db89949ccb 0x139626a84e50f01))))) (q (q (q (q (w 0x3582733c43d0f01 0x33ba734c339067a 0x2a842c14e6b84d6 0x39b62d881ee8b07) (w 0xce46f04e6f8c8a 0x327c2fc8a6c9bc3 0x27d470884249ce3 0x384405d431b8636)) (q (w 0x2ee2d4831b151e 0x9ec18dce3703dd 0x39ce70a82b50c02 0x13d427e8bc511bd) (w 0x2ec44fa86669ceb 0x14842948de29cef 0x39e64fa86409bc7 0x29b273dc1230151))) (q (q (w 0x38941c54e7d8286 0x155e2ab8cb49c4b 0x4b44b18e250721 0x258e0eb88548723) (w 0xf72712c1d70fcd 0xf045164e7f932e 0x115c5984e81830a 0x1d343588e7e9663)) (q (w 0x15240a985530eae 0xd4668183509cff 0x173c681c52913a1 0x1964222889a9d07) (w 0x2e2441a4e858c3a 0x32b66568c869d0f 0x3a261db817f15c1 0x219c1c7831504b5)))) (q (q (q (w 0xaca433c3550252 0x28fc4314e8b845e 0xb1415f88329d1b 0x3a462fc86409d1f) (w 0xe2258dcb1b03dd 0x7ba727c63f1c9e 0x12c43c04e93812a 0x3a5e5ae838c9d2b)) (q (w 0x20c274cc3251259 0xab24bbc82512ee 0x68c58d4e9b869a 0x24b47184b1b856a) (w 0x3a7e2d78df29d3b 0x31e2750c3551ba1 0x16bc2f44ea3951e 0x3a9e16586089d4b))) (q (q (w 0x2e9a46dc24311b5 0x10140f74ba78bf2 0x188465a85cd0b96 0x16bc2d885f90c3e) (w 0x3aae2de893c9d53 0x3ab62e485cb1205 0x39ba58dce151635 0x19042fc86211882)) (q (w 0x3abe1b181ee9cdf 0x1782758cea90c81 0x2b6a759c5b10406 0x89c2f04adb84a6) (w 0x3ade2e88d209d6b 0x37ea75cc9f5065e 0x8bc75a4dfb8b0e 0xdd43c88a8c9d6b)))))) (q (q (q (q (q (w 0x196a546c33f137a 0x34841b085cf1d2a 0x256432085b10b5e 0x2f124acc61d101a) (w 0x8042f44bc59c7a 0x157a74acd8f0abe 0x265275dcd8f0402 0x3ab465a499582fe)) (q (w 0x37f61b18dfc9d7b 0x7ba33ac3bf0ce9 0x3afe2fc86211882 0x155a760ce15023d) (w 0x15122abc5f90c22 0x146429e4545824e 0x3b1610b89729d87 0x37a2763c5d713e9))) (q (q (w 0x3b1c3204ec98a42 0xcc616f83309d8f 0xa1272fc1a31cbd 0x8cc2c14ecb829a) (w 0x2e32119c099012a 0x161c4c94583805e 0x2e360958daa9327 0x26226d5c1491cf9)) (q (w 0x12846c3437b86f6 0x29665318a589313 0x21f26c3ce091c85 0x38244fd487d857a) (w 0x390e1cb8e6493f7 0x33da119c22d0465 0xd746174cf78b9a 0xe0018cf0985f)))) (q (q (q (w 0xf72678c5871cfd 0x2fbc52743dd82a6 0x399600386fa949f 0x309a1bdc2b706f5) (w 0x8bc67b4c278b0a 0x33de1938e50845f 0xaec5a083691981 0x378c6fa4b4184ea)) (q (w 0x30361b18c0c9983 0x39b26fac4390af5 0x394632086450c42 0x75c4194e6d93ea) (w 0x265c35683dc9cfb 0x3b362fe82b49cff 0x39b271cc50f1c71 0x2cd45244ecf9bee))) (q (q (w 0x316c2b94b359c2a 0x25647038d208ae7 0x35124accc21101a 0x303630e85d7181a) (w 0x28b262dc9ad0d11 0x2a0a665cccb0be6 0x30f40da4a8380ba 0x17442028b6c836b)) (q (w 0x13d4690c9d10b9e 0x3b4618c89169c0f 0x1766294836b0bb1 0x3b4e6a2822b1bad) (w 0x317e2a585d518bd 0x3b560938e390a81 0x3b5e1bb8d230ddd 0x23ec3348d9101b1))))) (q (q (q (q (w 0x364637786f31202 0x32da76cc601055d 0x123a68cc54b1a32 0x343a76dc4fd11f6) (w 0x3b766d585a909d2 0x7ba606c7e71819 0x20525c7c9d9171e 0x37560a281491baa)) (q (w 0x17346888d7f1aed 0x341d14d1183ce 0x2c6a6bbc013002e 0x20fa58dc63f0b62) (w 0x272a6bfc8170b16 0x2fbc1ad864b17fa 0x17b43a5879b1aae 0x2b0c46f49cb8732))) (q (q (w 0x293a770c8b91dbf 0x36541ba4a4f97fa 0x230456188ac9dc7 0x3b9e56188229dcb) (w 0x18747634ee9905a 0x201640286069d8f 0x3bae2d48d1912d5 0x3bb626c84eb1be5)) (q (w 0x21aa777c4731309 0x18245618855057e 0x3bce15f8ade9de3 0x81a77ac4ef19e5) (w 0x249a103c38d049e 0x1ef23d5c61d0f56 0x5141584ef789de 0x10d40fe4ef9828e)))) (q (q (q (w 0x3bee03b810683fb 0x159c160884f0f11 0x8340be4789833a 0x272a0bec1cb1ae2) (w 0x213e27e848f08d2 0x272e26c84eb0f01 0x16026b8c22903dd 0x13ac70c4efd9542)) (q (w 0x3bfe2778e1989b2 0x192c2de8d8d0b01 0x23ec27e8edb0bda 0xc0c35d4d8d9252) (w 0xea44bf4edb85ea 0x3c0611d837692ff 0x261c5fd899512ad 0x3b1e2778ec69e07))) (q (q (w 0x13f447d89291e05 0x316636f8c589e07 0x39e2782c31518f1 0x39b43e14e7989de) (w 0x3c1e0a2819d0332 0x39cc2f380d115e1 0x39b4197824d0b9a 0x13bc0ce8e6f1cee)) (q (w 0x187c61b848695e3 0x90c0de4e6f8bf6 0x4c00b839c9e13 0x3c2e1d983ad080a) (w 0x30dc00b83a1090d 0x30de2028013001a 0x3632786c1a31cd9 0x9340be4f0f833a))))))) (q (q (q (q (q (q (w 0x39b478385a902fb 0x1f0c16684ef1a1e 0x2bc43eb4f118fce 0x3142458f11101a) (w 0x3c360a28f0c95e3 0x39b42e68915162d 0x20343eb84ef1e1a 0x31457882d310be)) (q (w 0xfa41d38e5a95e3 0xe642464b1787d6 0x10d43b6448d872e 0x10d624989571012) (w 0x1db602a83c111ed 0x81a6e0c6651b81 0x41c6ba88f9069a 0x4cc2534207864e))) (q (q (w 0x17ec2438985040e 0xc9c2778ef50c82 0x122c42f880d0fae 0x1d2a103caf1018a) (w 0x8941ad48f98d0a 0xd6e21a8957091e 0x29a2103c207108d 0x10d6277861f08e2)) (q (w 0x39b4687819902f9 0x2eac76a417d9dba 0x19044c6861f15e3 0x23040a9828505e2) (w 0x22d40be882d1dd6 0x262c396879b1a5a 0x39ac36b86dd0dbe 0x20343eb887509de)))) (q (q (q (w 0xb34423826b018a 0x36720bec207052e 0x120c25386fb0266 0x25ac32085fb090e) (w 0x1f5c19384ef1dea 0x211c0be848b018a 0x1f0c78787cc82fb 0x280e27e8a02840f)) (q (w 0x12fc27787cd040e 0xed40038aa2840f 0x16a42f38d4d0872 0x2a8e1268e370b5e) (w 0x39b46878e770b9a 0x75c78387e70f86 0x5f40628ac3040e 0xa0e14181bc840f))) (q (q (w 0x18f41db83a506a5 0x3afc2c085471a9a 0x173462083538b16 0x39b47728f0d03be) (w 0x1fe4402806309de 0x12941658ee90f9a 0x3140be86070c12 0xe644f44bab840e)) (q (w 0x23ec494835b072e 0xe6627e80c70ace 0x186410b87991781 0x2f9c736872d0ed6) (w 0x1f7c3df84930cca 0x1db4227881d1052 0x314315806307be 0x12fc27e80c1018e))))) (q (q (q (q (w 0x14cc29b8d5701b2 0x1cfc5e0c4fd0ace 0x81c5d583990d12 0xe667588cf2840f) (w 0x3bc43e18dcb09de 0x81c1b78609057e 0x2c6a103c0c502fa 0x68c15282a913ea)) (q (w 0x18244948d8d0aae 0x26922abc4fd02fa 0xcfc73584b50db2 0x24a41ad46d989fa) (w 0x664551435b91f6 0x39b42e68d0f1cee 0x10e473749a589de 0x94432086670bce))) (q (q (w 0xb2c40287e9064e 0x13bc73685cd134a 0x129430487cd0ff2 0x26943e247e98c0e) (w 0xe62551ca790fd6 0x2f021ccc4ef064e 0x3c0c344873f1546 0x3140be87e90db2)) (q (w 0x291a103c207052e 0x16046a683b7074a 0x1734620883f0e0e 0x201416585570346) (w 0xe644d28e6d102e 0x2b0c41e87e309de 0x155e103817d0c12 0x30f23f4c35b1521)))) (q (q (q (w 0x2a8e1bc83750676 0x75c40b80630fd1 0x159c27e88371066 0x20f42ab87c10186) (w 0x2c6e103817d1586 0x355c5c0844f17cd 0x1db439f85370a66 0x1f040618b1b1e06)) (q (w 0x20dc421862b0aae 0x5f4561883d09fa 0x3ae44c6417d840e 0x237c76387d6840f) (w 0x155e062817d101a 0x3534018802b039d 0x32c72e80d10e46 0xa0a0e7c2c10f12))) (q (q (w 0x2312141c6f90d62 0x77c2e68e3706a6 0x18c7368f0d100a 0x13bc24581cf1062) (w 0x155c40a80c50fb6 0x269416541cf82fa 0x1f6c0e786090732 0x3140be88b9102a)) (q (w 0x340a0e7c5571586 0x3b1c70c43538baa 0xd4c6a28dd51a4a 0x73c30e80c50bae) (w 0x13ac6ee41cf82fa 0x3494290852906a7 0x1f8c6a28b2d150e 0x73c0be884b0c3a)))))) (q (q (q (q (q (w 0xd4e26c835282fb 0xed4017802b0155 0x1e2667284868aaf 0x1404402c469091d) (w 0x2c6e235848e934b 0x2f925d5c1231c25 0x2f066ab85371702 0x2f961a2818113e5)) (q (w 0x1df25f3c08d0155 0x2b1c3be48819102 0x18842d88e9c958f 0x235a672c6410c8a) (w 0x9ac46b495592aa 0x136423884809a07 0x24de04889369a1f 0x1f5a6bac0c50f85))) (q (q (w 0x372e1938d9d818a 0x384e277812519c9 0x1fba72dc6030559 0x36723f7c4670be2) (w 0x33fa72ec80d1c26 0x17c3da4e6f86c6 0x272c73781ee9cef 0x308471e8df91bee)) (q (w 0x18124e5c80d050e 0x5242028df988e2 0xb843024e6f828e 0x3ac606287be9d3b) (w 0x4c0f783a11d39 0x32242028017001a 0x226c6a28cff0a42 0x348274ecce90c3a)))) (q (q (q (w 0x349473783ff0a52 0x1f1c3d586411d3a 0x1eae67482870c3a 0x3a0c27780c51c31) (w 0xdac6924d218f56 0x17d44f4436b8c3a 0xab40bf89489d3b 0x1d4c2ce8bf69d8f)) (q (w 0x173436785e1196a 0xbc45ae8383050a 0x1d7c1ee4bf78c12 0x1f3c1eec6db1512) (w 0x9ac0c380c5053e 0x3b9606287d09dbb 0x32d452585470f05 0x38641c285cb185a))) (q (q (w 0x3aa42d88641125a 0x162c3de862b0b3a 0x18fc5d38e188f07 0x162c5fb87830c8a) (w 0x1e0e0a980c50f7a 0x1e0c3dec0c50f9d 0x9ac7588edd1dca 0x1ff467888008f07)) (q (w 0x33cc672859d0fbe 0x13bc1cc8125064e 0x28fc40c43998f06 0x31451f87c28f07) (w 0xafc7504ba78732 0x4941938ce50fce 0xe661cc8ba709de 0x17a42f0843d0019))))) (q (q (q (q (w 0x2c8c192838302ea 0x11fc2ae85650bf2 0x182426c84eb0c0e 0xe661cc8d1b0b52) (w 0x9ac6788b0111ad 0x2d3c392867c9603 0x2e9e23f855c8e4b 0x3c2a53dca7b07d1)) (q (w 0x2fde64f8e2f0c3e 0x328478540bb8176 0x331465c85cb08fe 0x15ca616c6070b52) (w 0x15ce516829f0be2 0x1ee2516cb450afd 0x17d46c44b4580be 0x19dc2c4857309ea))) (q (q (w 0xb6a33bc3bf030e 0x8ac4ec81a9000e 0x9a46fc8df285b7 0xcdc2e3829d0856) (w 0x27dc36f8a9d0ee2 0x252439785bd0442 0x18743b684931992 0x32241df8297016e)) (q (w 0x20942a485850ace 0x32863ef8e549293 0x2764742822912ed 0x153c3e38b231dda) (w 0x1f7c3df8ca11292 0x3084143861d0cee 0x3994243422994fa 0x10fc7768aa1124e)))) (q (q (q (w 0x18042ff82db1826 0x209c62a8a0d1a8a 0xb6e14b8c210916 0x226c6a28e851d91) (w 0x31542388be28cef 0xa7427a8e0704d2 0x240433b83371a46 0xb6c03180d90d12)) (q (w 0xb6e61082870c3a 0x181c145847f0ac9 0x18743e385a91646 0x52450688008517) (w 0x182216dc2db0cef 0x8a416d428b8516 0x1f9c66042298516 0x308430e85671682))) (q (q (w 0x2ce460688588517 0xa1c114828b0cee 0x332c2fa85728453 0x34242fe8e4e8517) (w 0xb1463d8ed118f2 0x1dea2b9cb890642 0x17ec2ce8487074a 0x17cc69c863c8ef7)) (q (w 0x138444088d70bf6 0x1902440c1530e9e 0x22041788ccf0ef6 0x2fe23bdc74f09c2) (w 0x1792440cc271412 0x252622d8e29088a 0x1dea286c50d1659 0x61c5a7477b9316)))))))) (q (q (q (q (q (q (q (w 0x28262948df692ef 0x20341b7893319c9 0x39bc75b8b8e9683 0x18742708c99111a) (w 0x6cc209488d850e 0x14041b885f304e2 0x348c37b829d0a06 0x1a24348874f1202)) (q (w 0x18c06c80f30d16 0x2e2619f88910b16 0x162c0aa83a90aa9 0x2f8e5ae8e508aab) (w 0x23d2606c3271c25 0xd7467f48f5877e 0x13642758d689943 0x384421281ee9983))) (q (q (w 0x16a42fc86211516 0x248c2d78c36884b 0xf6c2254a8b8ff6 0x327c2128bf69997) (w 0x61c14544259b56 0x61c1df828a99cb 0x362606287cc99e7 0xafc1a68389064e)) (q (w 0x1fe45f1825103be 0x381e09c829c9b57 0x18ee147863b0c09 0x25ac68d85f91731) (w 0x2e662d48c9f0c12 0x116c1d288fd0a79 0xbac5458c9d08ce 0x3b0a175c4a509c2)))) (q (q (q (w 0x138454588fd88b6 0x384e20283a09517 0x367a4b8c45b12e1 0x160448088fb076e) (w 0x3cc06c817f0d12 0x38be64c8b8e9c33 0x47a727c58919e5 0x28247574e51808a)) (q (w 0x14a47644e5599fe 0x77c12980269ccb 0x35b410b8eda9d43 0x130c3708c99171e) (w 0x14cc6ab844f097e 0x3b6c6b64b8f8a6e 0x114426485389d53 0x3ac611c83769d5f))) (q (q (w 0x3aa67548eb7867a 0x13ec27b8eaf0dc2 0x236440a87db171e 0x3b0e0308f08971f) (w 0x3ac2764c59d1bf5 0x83c0134eb18682 0x94c0f74027815e 0x31ee63d87e29da3)) (q (w 0x14da6afcd5f09a1 0x4fe49488fb027e 0x27a2750c0911d41 0x2ff421687970cf2) (w 0xc0c11e8378885b 0x3ba603b83b49dbb 0x1bf2713ce270c95 0x11441f946618cc2))))) (q (q (q (q (w 0x3bc601b89c69dd7 0x3bd62c78c27118d 0x2d3c35c822117d5 0x17a235ccef5184e) (w 0x7c1d54beb846e 0x28b200fc3e907c6 0x3043374a2d876e 0xf7c2494ef5818e)) (q (w 0x271c7578d7b0a6e 0x121efc01d017e 0x7401c83df08d6 0x123406c848f0926) (w 0xf7e063866c8073 0x179a783c4d91bb9 0x10642ae4f098fba 0x36841bc441d883a))) (q (q (w 0x1a242c780389b43 0x3c0c153891d123e 0x297a01cc4fd067e 0x4b440d4a5f877e) (w 0x3c3e4fb8eda9e1b 0xad2535c47114d5 0x2e2c39c4f1181a2 0x37845bd866c9e27)) (q (w 0x2d5602d8b5496f7 0x165278ac3c90925 0xcc22cac3bf1812 0x1a8a198c5cf1d66) (w 0x12c55046a393ee 0x3c42759c57b0afa 0x79c7174f17834e 0xecc2b141eb83d6)))) (q (q (q (w 0x1874580456382e6 0x19d43b188df0cf6 0x20b4465884712ee 0x2f1233ac8b51182) (w 0xe6440d4977850e 0x21ba580c823105a 0x2f1646588af0732 0x205a78ccb011c9e)) (q (w 0x3c6678c88411c9e 0x21d46e5cdcb1cb9 0x1d3c76487889cbb 0x124c47f8727074a) (w 0x18c27e8a3d09de 0xe64436887902a6 0x34845808e5d077e 0x36ac2778d888733))) (q (q (w 0xe6445a886b10aa 0x273a1cccbc51e32 0x1e8c425845709fa 0x3a3c1aa8867194a) (w 0x201c419858900c6 0x20f43f18817106a 0x3c641cc88471082 0xdbc14b8ea68733)) (q (w 0x165233ac3990cea 0x16c39f88fb132e 0xefc4e7853700aa 0x91433586c08b2b) (w 0x55c19d834110cf 0xbc42a9837506f2 0x23fe31e86410b3a 0x179c2f485d31d3d)))))) (q (q (q (q (q (w 0x1f7c5ce81ef04a6 0x12fc47f86210c3e 0x1bbc39f874d0a66 0x113422b88f50f42) (w 0x20c42a485850b2a 0x20a4412881d1572 0x248a47fc48b104e 0xefc47b4b0189de)) (q (w 0x114453d4b9d80c6 0x226446c89c70e2e 0x2e7427e84fb09ee 0x1c9406080c70312) (w 0x2f160318589077e 0x2314652c4fd11ed 0xefc0318bc51b13 0x18c06387e8978b))) (q (q (w 0x221c46784fd1b57 0x1ce247fc8ff178a 0x1a243a788fb0fde 0x54c2c480d90d16) (w 0x18c06287cd09de 0x23fc45788ad1046 0xe6633a83991a42 0x14e02983c911ed)) (q (w 0xa1c3d58e831e0d 0x19d4652884a8ceb 0x20f4403881700c6 0x18407a43998732) (w 0x1ed40a9877b0486 0x2b0c41640f59182 0x1d6c12888808ceb 0x21d43bd8be30e12)))) (q (q (q (w 0xefc270880d1182 0x16f458847ab8b12 0x6f46138e6d046e 0x1aa43ad87d702fe) (w 0x1dec062872501ea 0x230442f87ab02a6 0x18c6798ac3101a 0xe6427086750b12)) (q (w 0x3d456188ca81eb 0x18c17540f58732 0x210441f88170b0e 0x3d61cc80f5108e) (w 0x3b1c47a83371375 0x217c73a88f685d7 0x20b42c3806319ca 0xe661df88b51182))) (q (q (w 0x2c4a3bdc2291061 0xbac178873f18e6 0x206415d827511ea 0x20943bd84fd1b32) (w 0xbae2b983bf1046 0x5fc06c8c8d169d 0x9d464c8e15055a 0x1eac23d863a8f57)) (q (w 0x11ee15d860d04ea 0x18c1148863102a 0x32941df858919ca 0x18c07a83bf1912) (w 0x1fe423d88548c1b 0x33940318c890c1a 0xe6417583bf0b12 0x2ce46c4447b81ea))))) (q (q (q (q (w 0x11ec45687fd10ae 0xbac2c4806319ca 0xbae1df80f50732 0x1a2425a89291a59) (w 0x232c16d80d9119e 0xe6606187e885b7 0x216459c88cf09fa 0x2004443857305b6)) (q (w 0x18c53e87d1115e 0xbac07a88271196 0x8a6323822885b7 0x13f42cb84b51945) (w 0x11ee19d897285d7 0x265c1bb8649184d 0x183638887070df2 0xe9c3708edb1551))) (q (q (w 0x1ed4121860d14be 0x13d428185011bca 0x2f7446f8875173a 0x18c679885f12b2) (w 0xb6c2708e2f042e 0x1f5c40688d11122 0x23042c380f514fa 0x2a2a07ac8cb105a)) (q (w 0x3d616d80f5094a 0x18c1cc42db82fa 0x159c6e788df09fa 0x29f43eb882d1122) (w 0x1a4c47d884e8733 0x183603180d90d12 0xe6443a89cb11be 0x3d416d882d0ace)))) (q (q (q (w 0x9b43c94399916a 0x9b611e8c3d1b2a 0x2062306c5670c19 0x198c30682810072) (w 0x38ba01cc0f502fa 0x38642e585cd1982 0x208c42a8063067e 0x5f433180390ff2)) (q (w 0x386201cc39901ea 0x17246a28063066e 0x198c4118ee110aa 0x1d2c5c7460d82fa) (w 0x36434886930dee 0x8a43bd886300c6 0x198c05b80390c1a 0x3d41cc817d14fa))) (q (q (w 0xe42b9817c8073 0x2b0c01cc0f50732 0xde46f28b428453 0x1a443f486f709ea) (w 0x397c71980d90036 0x18c448856704ea 0xe645c4885e8733 0x38bc10b882d1182)) (q (w 0x237c43a84e1101a 0xb421ccc17d1396 0xbc458986411d7e 0x3d40be8c990732) (w 0xe42708229101a 0xe641908b408733 0x138429580f502fa 0x193a114c2290072))))))) (q (q (q (q (q (q (w 0x7ba1ccc61b0686 0x1894620857b142e 0x223c32c85f90c46 0x324a1abc3570b92) (w 0x127c24b4573920a 0x36dc421449788de 0x18ee2e58b5e8c1b 0x254a324c92b1925)) (q (w 0x287c468477b81aa 0x24bc4cc85908f57 0x16462c7858702a6 0x277a3d5c7ab1145) (w 0x31b23f4c4cb0616 0x31c14f87fd8302 0x2b72400c26b0182 0x6a2427c3450316))) (q (q (w 0x22062be857b0096 0x2c0c5ac831118f1 0x8c41b648f595e6 0x51c0a4860486db) (w 0x24ae02582b491ff 0x3a5a4acc325194d 0xad24ccc09104b6 0x266404d8913122a)) (q (w 0x47c24e804507b2 0xffc075835501aa 0x2034285899f08ea 0x26e09687fb0946) (w 0x2b6404d82bf114d 0x26e096809b0fea 0x25e40be8c9f01e9 0x6c404d861f09aa)))) (q (q (q (w 0x203443e882c8137 0x26e096809b1de6 0x3ae16d82b7164d 0x3c2a07ac3fb10fa) (w 0x2c2c24383831292 0x17f404d8b5d0c72 0x13844b585fb09c2 0x26e43e80eb01ea)) (q (w 0x26a075cef31019 0x229a04dc0eb025a 0x6f2075cef30efe 0x54c031867d0432) (w 0x26e04d80ea81eb 0x363a075c4410bc9 0xf6216dc55f0416 0x3aba1fdc4390026))) (q (q (w 0x136c53544d5989a 0x17541e6857a8c73 0x7600e80d890fb 0x244e0c683c90515) (w 0x250a0acc1590aa5 0x34ca4a1c23d060a 0x14da4a4c30505ee 0x1a2439f80d9013e)) (q (w 0x3bc406c49999a46 0x1a4c5c182a1003a 0xfcc22a874b0dbe 0x1adc35e899909f6) (w 0xddc18282f70476 0x35aa4ccccd506ea 0x7406c8455006e 0x253c5c182a109f6))))) (q (q (q (q (w 0x1bdc4808d230cd2 0x33544cc86ef0de6 0x335c5ea86b688ab 0x37240258dd69333) (w 0x272e1848eca933f 0x29ae0b98b2f14c9 0xfca073c0e70669 0x132c50943358982)) (q (w 0x2b6622b89ce9517 0x124a56ec5bd1991 0x2bce47d8ad31632 0xf2c39c84af0d71) (w 0x10bc3a788fb132e 0x36453d868b0d12 0x16142a4856711ee 0x10646b244af877e))) (q (q (w 0x16ec2f14b0b87ea 0x2c4e01188209623 0x2c660a281490afd 0x3552593c2611cc5) (w 0x2cbe0a481450022 0x141259cc4151af1 0x188c73745059272 0x5240a1855e9273)) (q (w 0x5240a18b489683 0x2d0e2df85048293 0x352a219c43312e5 0x112608f84430892) (w 0x31ea5a4c43907b1 0x124a5acc7e30642 0xa4c3f14b898772 0xffc1fc8938978b)))) (q (q (q (w 0x1b2473f86ce9273 0x25be4b7829c97c7 0x254a626c0c11ac1 0x106c29f4c6d8a26) (w 0x31ee70487e298e7 0x51c17883011789 0x134c29f41438286 0x2f1606a8bc6828f)) (q (w 0x2cd24bdc4e312f5 0x13d43ee4bc781aa 0x9ac18080ec8fbb 0x9d45308d08991b) (w 0x130427d89729947 0x12fc2434cc1898e 0x222e285888a99cb 0x18c2679c5ed0921))) (q (q (w 0x3486186823f1bb2 0xc1461e8de106ed 0x1a4437b8d6d05ee 0x21e4431806301b2) (w 0x264463f86631062 0x23ac0238b1c9a8b 0x199258ec275056e 0x24940024d4b8182)) (q (w 0x355614b80b71706 0x358637889050c6d 0x235a6b2c9051c01 0x29564c5890514aa) (w 0x33026b2c98b1ac9 0x14e429b821b0672 0x123a660c37906ea 0x1242247c9c71af6)))))) (q (q (q (q (q (w 0x35e61df874d11f6 0x362646f89911095 0x1b826dbc611137d 0x35b426a8cd509f6) (w 0x2e3c470830718ee 0x1a4434986f70e96 0xaec43c886301b2 0x18c44c88d9058a)) (q (w 0x129445c860901de 0x135641884a11156 0x2e3e27d83b911ed 0x373e22884c70a71) (w 0x33543a58b8f0dc2 0x238406c8d450d26 0x22e444c88d914fa 0x1f6c25088ab094a))) (q (q (w 0x1356418806309aa 0x33126a2c3cd0c75 0x8343f04dd99d5a 0x181a700c1df0402) (w 0x237c6c4884b09aa 0x3626727886289ab 0x1812704c0c50fb5 0xc046b244b38966)) (q (w 0x3143ed84ef11c2 0x181c46f4e5f897e 0x83465c8e009cdf 0x32d40708eac9ceb) (w 0x15641d681051c02 0x8241058e7508fe 0x2b0c45c828102ea 0x2afa2acc0c50fb6)))) (q (q (q (w 0x117405548db91b6 0x236c3dc81230126 0x3475e88cf0b12 0x3534238855d0b56) (w 0x2ae1d98063090e 0x3455f88130f71 0x397c26d84ed0de2 0x22e431583010156)) (q (w 0x346a055c0c50fb6 0xb405588e109de 0x2b0c14085590052 0x52c43c80c50fb6) (w 0x204c00640ab9062 0x28dc2acc4db09da 0xa418088db0f72 0x5ec2c588e10412))) (q (q (w 0x23145b7803902ee 0x21e406287db0156 0x22ac56182810296 0xe641880630942) (w 0x8047008ead0bc1 0x382426d84ed041a 0x362055c28102ee 0x3a32365c9e30d96)) (q (w 0x236e6ec88cf1c9e 0x3143ed84db09da 0x22ac56188b90156 0x2ae01c88310942) (w 0x20c4243847111b5 0x305a46dc4a11156 0x236c68b82090416 0x353450a48db9172))))) (q (q (q (q (w 0x236c704c3ad1bb3 0x5dc1048c1691b7 0x3143ed88db16de 0x2ac01c8ac30502) (w 0x1e4a01cc8df1cde 0xf5c55f40ab8602 0x9046f043d788ae 0x253c4be85c68f27)) (q (w 0x1b24368899715a6 0x19b4701877113c6 0x152467389130316 0x1b461df826b0b0a) (w 0x236e56986c913c5 0x2dbe27d844f1559 0x238402a83010d95 0x17843b585a90cca))) (q (q (w 0x199644c85bd0b8e 0x1540c68c5b01b1 0x131c05d88e0982f 0x278a05dc815097e) (w 0x2ec29c874b0cf6 0x1b2c1f08aad1af6 0x23143328e0311b6 0xefc5b788d90da2)) (q (w 0x9ac60b89c70cda 0x8742ba40bb9132 0x1b6c4b785f10ebe 0x62c5b4833d0546) (w 0x9ac1df80bb0547 0x1b246ae89ac8177 0x1b2c4f1833d00aa 0x5f447083010156)))) (q (q (q (w 0x22ac43c80bb119e 0x287c45c82c9038a 0x31c3ed8ac30c12 0x392c13580c1018a) (w 0x6c4140814b1132 0x11bc0188ba28177 0xe405d88de8aeb 0x9ec0f7403989aa)) (q (w 0x18c31a40bb9b7e 0x18d602a80d889ab 0x19960318a930cf9 0x1b4627684db0019) (w 0x256a1e6c3cd15c9 0x11cc24248db89be 0x25be17c87fc92b7 0x912549c9f71d51))) (q (q (w 0x1acc33686c31c1e 0xde41ba821b0d76 0x2e8e10d81dc95cb 0x27f607f89fd020d) (w 0x31e210fc21f0539 0x10241d54917922e 0x1266285849898b7 0x19b2673c51f1e15)) (q (w 0x136c2414e0f8182 0x9ac5f188d69c97 0x152c50c8b5e9cbf 0xfd41ff84f29433) (w 0x308e27e8c2296bf 0x23ec5fd8b150925 0x15242c28cc8962b 0x16f40be8841100e))))))))) (q (q (q (q (q (q (q (q (w 0x212444d8a9d09ea 0x332641f8a1f1076 0xd4a1b5c7e306d5 0x3324424836b1d06) (w 0x2c8a111c22306d7 0xd4c74283510662 0x18743f1822309de 0x7ba111c36b1092)) (q (w 0x39f440b43318462 0xd4e4a7875486a3 0xdae16482eb1069 0x2e72664c17d1081) (w 0x88c4258b9d89fa 0x33264248cc9102e 0x5f4419836b1081 0x21243048cc90582))) (q (q (w 0x20ea111c2231096 0x5b2111c223143e 0x1c341f2436b88c2 0x30a42ed48498d1e) (w 0x33262308ea48bb7 0x39be250846f1309 0x1d7636f875d14b5 0x20f252dc4a11075)) (q (w 0x88e1118e759586 0x17a42f382110661 0x4a41c7433185be 0x2ca65948cb49cfb) (w 0x30ba73fcaed0719 0x287c4234e858a4e 0x3a5e30388469d1b 0x172470c83371651)))) (q (q (q (w 0x205c0318e4f1082 0x3a3441d82c91d1e 0x182442384a5107a 0x3a364238607108e) (w 0x19343cd875d0f2d 0x3a7e53c88468ebb 0x2bb419185cd1489 0x1e7e3cf88ee9d4b)) (q (w 0x2ac2753c5cd1989 0x3a3c72788411e06 0x212c250883b1c6a 0x205c4238e971d1a) (w 0x9445764e359d3e 0x3a364db81251606 0x289a747c4fd0f3d 0x289e2bd857d0096))) (q (q (w 0x38d64238e351ce9 0x39d61288b5d1d45 0x32e207ec0df01f9 0x127274bcf0b0b56) (w 0x1544e34e9f81aa 0x49408d4ea380b6 0x267c5504ebd81aa 0x2440134ec99b92)) (q (w 0x35ba013c24f0252 0x148c4e84d6f84ca 0x389c3274ecb8b9e 0x2f1e0918bc69c4f) (w 0x3b8627f844f0a5d 0x3bc613e80cf0561 0x16fc4718d1d0e2d 0xc141a34d1d89fa))))) (q (q (q (q (w 0x323c1128dc712e6 0x1b8437586130c9e 0x1bae26d8a688c9f 0x2f02534c4db1cc1) (w 0x3a45bb4dc79896 0x2be04680ae81d3 0x1b841828edb0279 0x96c576810296ef)) (q (w 0xecc5fa4103849e 0x39867518716849f 0x297224ac4950cbd 0x352a52ec74f120a) (w 0x13f409f4d4b818e 0xb7c1018d70827f 0x35c606287ca8407 0x159c35c4ef39076))) (q (q (w 0xfd421c8b108d73 0x2d4c1268bb11a22 0xb1c5678cb50c02 0x2a8421f8c749623) (w 0xebc03c8428887f 0x11e623c89c480f3 0x9d414782a90ce1 0x11040678aa08553)) (q (w 0x3c2bf857d056a 0x9d4239860505d2 0xbb417282a90a96 0x9d42a584730c0a) (w 0x68c65981ee8553 0xb9615480150a96 0x5bc2af82110525 0x5415482e50636)))) (q (q (q (w 0x224a108c2750a96 0x198c40642a98cc6 0x3c2c50a801285cb 0xad4174860508e2) (w 0x9d42bc8aa10092 0x152c6208cb303de 0x224a18dc5cb165e 0xe72338c1a702e6)) (q (w 0x19c24e2c56114ca 0x15fc0d389c50cc6 0x2cbc2a582110636 0xe7c0b989c48637) (w 0x152c2be857b034e 0xc6e18d8b2f0422 0x8444e281730551 0x36f2108c2e50a96))) (q (q (w 0xc6c10882a987a6 0x270c42242118a96 0x5bc195829285cb 0x19c60b78d288637) (w 0x2b2a4e2cf0b0ab9 0x10344b94bb18486 0xde41ba86370436 0x271a63accd717aa)) (q (w 0x3562688c0c3177a 0x355c29985370982 0xa740c8829e9a53 0xdcc0fb86308323) (w 0x8946474373860a 0x137c3c04d5991de 0x146c70d4dbd89a6 0x1dee28a877a9c37)))))) (q (q (q (q (q (w 0x1baa445c4751115 0x14a422446eb88e2 0x297e2c48a5e8893 0x3af2198c2030661) (w 0x163c6194ebd86aa 0x39662df8e589867 0x2c2a59ac1231669 0xee45b74b0b8842)) (q (w 0x13562c484d496df 0x2022081c12f0205 0x90c541448d891a 0x4f6205813c9013) (w 0x2662205cb190ccd 0x2fbc3274667975e 0x26665d78c748c9f 0x29044fe8209020d))) (q (q (w 0x14ac6f885409507 0x18362c6860c8a83 0x2d92286c6230a19 0xc1461d4b1986c2) (w 0x2894113857c975f 0x14047134c3b8bf2 0x31d66e1877307e6 0x18ca59dc1df1675)) (q (w 0x154a6e1c6150956 0xadc74d4f0783e6 0x6de5e781b69d37 0xb6616c82d70539) (w 0x285400983d10c75 0x1294529463b8a96 0x2f8c4f14a5389c6 0xcfc6128db4979f)))) (q (q (q (w 0xa641b987fc97c7 0x9ce13982710bde 0xdce28a8c73160d 0x37a2583c4631901) (w 0x12943f987fb08b6 0x129427485451196 0x144441c45459196 0xa7413982a09073)) (q (w 0x9ce14b80b7067e 0x263c54aca9503dd 0x9ec54a498f9db2 0x27d46804a958c02) (w 0xabc13d898e984b 0xfa462d83e6931f 0x51e287814698b7 0x2a42639c58b1b01))) (q (q (w 0xcfc0318c819a46 0x37a6271853e9b03 0x88a62fcc5f1d91 0x198462d4c919922) (w 0x38426b84bc8cc3 0x1b7c37c8da689af 0x1a4c3a5813e9b4f 0x2b0c46e4ed98d12)) (q (w 0x321e5508c869e33 0x2ca2298c1510a61 0x148432d4b298b92 0x3c6445b4f1b8c46) (w 0x3c762778bf49e33 0xc142d08d6106f1 0x109c2dd4d61847a 0x13f46ac42138426))))) (q (q (q (q (w 0x16ee75d85e0884f 0x31d41f68919162d 0xee460143ed8cde 0x300e27e88d29233) (w 0x3c7e17b827101d9 0x367e48088fb1b3d 0x36d2790c3af0911 0x97c7684f238f36)) (q (w 0x145628a853c9da3 0x24ea29ec7470ded 0x36a45f84f2589fa 0x23ec4948eb11b5e) (w 0x1d0439f86f9120a 0x1e6a6d4c6130e96 0x313e5f88973189e 0x10b627e842d0a6d))) (q (q (w 0xc1411e89351b5d 0x3c9e3c88eb0926b 0x1b846ca8c4f11de 0x3c942608da9085a) (w 0x13f448688371086 0x2b0c41e8613126a 0x3ca61118e35106a 0x3cae7588791084d)) (q (w 0x1bbc37b894f027d 0x34740a789429e5b 0x16244e7845112e6 0x27a423484fd1e2a) (w 0xc1c2658950829f 0x16b42fc85ba92a3 0x14a45048b6d0cae 0x113450d45bb8b9e)))) (q (q (q (w 0x840c981b49413 0x1a946018f2b1802 0x395c40b40018002 0x1c5c6638ea30002) (w 0x14dc22783f30dc2 0x1ac433c894f1636 0x1e6426084c70df2 0x353c49e879b0f2e)) (q (w 0x13f44198cb50b7a 0x283442586131806 0x20dc42187e31076 0x20d4561883d0446) (w 0x8650f85671c6a 0x64e22783b9139d 0x243423481b5989e 0x13f47948f2b126a))) (q (q (w 0x88c41b88430c26 0x38d441a8ac3107a 0x282461a46a580c6 0x172459484f506c2) (w 0x35fc352884b18aa 0x20f43f181d7102e 0x282641d883f1586 0x348c11b873f1e11)) (q (w 0x2ca427a83371dae 0x300c4258c550b92 0x88c41d8a091066 0x38d441a8ac3107a) (w 0x181c010854b0942 0x300c35283508043 0x20f471a88350446 0x16143038a5b1586))))))) (q (q (q (q (q (q (w 0xd460108841107e 0x1a9622783bb14cd 0x282638389970d71 0x3a8c2a8846b1af1) (w 0x282452f83e716aa 0x152441b88430e2e 0x2b0c41e85850d4a 0x11442cf882a8aa3)) (q (w 0x13dc2348a0694cf 0xfcc34e85509a3b 0x20dc42186a514ce 0x88c68e85850a92) (w 0x1ae22a8cac3107a 0x12ba34ec72b0ebe 0x1c5c34e8c091d46 0x34742a883a716de))) (q (q (w 0x20f411188371086 0x14b453d45519586 0x1a963378ea30eda 0x1614352869d1811) (w 0x210c26383f30e2e 0x20f42a884c1106e 0x2d5234ec2231586 0x161441b869d1412)) (q (w 0x88c2a884c70982 0x201c5b78ac3107a 0x2b0c41e8a1f1076 0xd440108841107e) (w 0x28542fc8af286a3 0x2abc7858ddd0d12 0x205c2dd8f1b0b12 0x15463f181d706d2)))) (q (q (q (w 0x13d40e28d151559 0x1ea42d58b650aca 0x33fc78d8f0b1bba 0x1824561883d0fc6) (w 0x207c31c8f0a838b 0x1bbc2f083750b9e 0x367c70885ad0f52 0x71419b83631bfa)) (q (w 0x1f8c2a888330596 0x182471a88350446 0x365c19d814e838b 0x15bc2278ab111f6) (w 0x18c2c48f2b139e 0x88c41b8843102e 0x20f427e8e35106a 0x1c843e0414f9586))) (q (q (w 0x27e40cd84cb0ede 0x1ea419b82b10766 0x34dc500898f152a 0x184c561883d0fc6) (w 0x27aa1b1c2c10446 0x115c0b587a304c6 0x3440658aad0ede 0x2b0c41e84fd06c6)) (q (w 0x165c419814f0582 0x201c0e2884b0c26 0x20d4561883d0446 0xd4401088411c6a) (w 0x3152010c60714b6 0x1ec559414f89ea 0x88e2658538838b 0xd4624e85790cbd))))) (q (q (q (q (w 0x14e21b1c44f0a6d 0x154626583071332 0x15e6249801d1c85 0x131c297840d0c5d) (w 0x860108846881b 0x3b22297c33d0cd5 0x13044e445979942 0x197e01f81ae8b77)) (q (w 0xbba34ec44312b9 0xc8448b42ef8c4e 0x1e8e30989b28edf 0x60436f86b1036d) (w 0x145e28b8e28836f 0x179a3d4ca610041 0x38c4622823108b6 0x7ac2d7861f04a2))) (q (q (w 0x138466789791c5e 0x7fa0f5c3210fea 0x7e40a8823f00e6 0x82039c74f0b42) (w 0x152c65941518642 0x47407b816c83f3 0x383208ec0910246 0x121a0ffcaed0206)) (q (w 0x24840764231876a 0x1e1a11fc4b509fa 0x32ac576432189b6 0x278a07bc12301ee) (w 0x2bb225ac67b1b4e 0x16bc214478786b2 0x1a14388442988c2 0x148e2918b868d0b)))) (q (q (q (w 0x823e0ce97173d 0x15b44c347c98f92 0x17602e8bc28fc7 0x292c0de89cb1335) (w 0x201e34986b10cf6 0x172369c0c10da5 0x16340fb8be50536 0x2a241ee8e5f0372)) (q (w 0x54c2c38cf10faa 0x16b43f0405d830e 0xa6e1bf892d06b2 0x3aea1c1c3831d49) (w 0x172450c43dd8bba 0x1f5650f88208bbb 0x1f864e589af1a4d 0x13f449d85ed13f1))) (q (q (w 0x207e63f8020902f 0x37a226bc50f09ad 0x1b7c5c548338266 0x6b46668e0c906b) (w 0x20ee2928e9e906f 0x111e08d8447022d 0x364a15bc2b70041 0x200c010426f84de)) (q (w 0x20f65e480209007 0x8d229ac5350041 0xd1a047c1a1011e 0x2bb459043478dce) (w 0x1b9e092825118f2 0xd1a41fcd571abd 0x129442a43478d66 0x21063038c2d0d67)))))) (q (q (q (q (q (w 0x26aa359c6b30c0d 0x19246a74843818e 0x167450688630c26 0x19260108861109a) (w 0x19ec33c8e9d0509 0x211e6a7879b0f2e 0x211c425c5dd10c5 0x52c0df8ae1076e)) (q (w 0x8418086490abe 0x29e442686091322 0x218430384a110a6 0x1acc65a85bd1082) (w 0x48c54141bf8a96 0x41c64d8b7c8c93 0x157c6c782db0412 0x18cc31884bf0b3a))) (q (q (w 0x167474a42098f86 0x184c387862f089a 0x1e544828799129e 0x18be43185bd1a9e) (w 0x40403d82e703dd 0x1e945be8d6f020e 0x18bc25f85cd1936 0x6fc3f3820905e2)) (q (w 0x1e644a784fd0c26 0x1e5448289b50f86 0x152c65a85bd1a9e 0x1acc3bb88630042) (w 0x1824165884110c2 0x10642f44209837e 0x1c3e25088528c5f 0x24f2104c6070412)))) (q (q (q (w 0x16f4506886309fa 0x214c2a586b3196a 0x184c4254917943e 0x212e4208861122e) (w 0x14370800107e5 0x34244268537089e 0x298c0f7803504ee 0x172c2e68cb3190e)) (q (w 0x1ac433c894f1636 0x1e6c3cb87990df2 0x1ddc4318d4f09fa 0x1f0c250885300c6) (w 0x212c26584c1098e 0x216c3f380b70ace 0x16f442088610c0e 0x20642a586b3196a))) (q (q (w 0x61048281037e 0x6fe7588e031545 0x24a44a78d5718e9 0x6fc37786f71e5a) (w 0x31c060866d0cde 0x128445484fd0eda 0x20bc104c8d5112a 0x842b381d70c0e)) (q (w 0x152c50688e10422 0x11f45218aba8eef 0x301420c80cb14e6 0xf742e5855f0bd2) (w 0x152c65a821103ae 0x11e623c80169083 0x7bc23c83b30739 0x310442085ad0b56))))) (q (q (q (q (w 0x21062a58cb50b96 0xe408288470f95 0x157c68c82db0296 0x12ec51489bf0b3a) (w 0x11f47858cdb0c22 0xad41db833708fe 0x69c1548cbf0092 0x172c50685bd1082)) (q (w 0x152c65a81d70602 0x37e225dc2110042 0x16b400681ef0c4e 0x12ec65c85b5142a) (w 0x32d40eb85cb1882 0x1f2a25dc2110a96 0x211c3d180a90246 0x11941548b25008a))) (q (q (w 0x30140a580390832 0x15742af85e905b6 0x7bc57085ad076e 0x9a413e827b054a) (w 0x16f429586090976 0xc042e58c41141a 0x152c65a81d707ba 0x2cba022c2110042)) (q (w 0x181c3bb80450942 0xa96060815e808b 0x1160008c2d0089 0x40403d82ed03dd) (w 0x276c68c42a9820e 0x1e9c5c882a905e2 0x253c3e28c9b09b6 0x1e543cc87e9120a)))) (q (q (q (w 0x12844348d4f09fa 0x1f0423887eb0b7a 0x184c0108cb50b96 0x283443c8c2d10ee) (w 0x84462086070a96 0x28fc022854b03ae 0x2b0c45b40458002 0x181c5d38b988553)) (q (w 0x1f3216dc54b0b52 0x172c23280c50c92 0x3aec2f0855f1d2a 0xe7225dc0210a96) (w 0x9ec17681a7017a 0x2f662081ef1ce6 0x2bdc05e85ad0975 0xeb423f847d0766))) (q (q (w 0x28fc16d854b0ff2 0x27f205ec4a50422 0x2afc3d781230ab2 0x3143c787cd0df2) (w 0x16b452080291926 0x32e466f85b50b3a 0x22e41808613017a 0x84252882310d6)) (q (w 0x152c5068a3f0422 0x430382db0552 0x600081d7008a 0x1a92022ca050925) (w 0x2f606380c11b16 0x1c4213dcb1b1a21 0xa0e0308b310506 0x13d427e894510c5)))))))) (q (q (q (q (q (q (q (w 0x12ee18286bc85b7 0x156656384bf14a9 0x742f68d2f0009 0x2c6c3a586931276) (w 0x16d6299873f11f6 0x3cac48684c10369 0x192627e86131846 0x113c38b80bd07e5)) (q (w 0x14cc29b8d570982 0x2ef455e80c71c82 0x156434587090e82 0x2f6060858b00c6) (w 0x3d442285f30825 0x29bc46b84c11232 0x1d3c52a870b0d56 0x54c37886f31316))) (q (q (w 0x2dbc38b441380c6 0x822acc0c11d46 0xd546ef40238046 0xaa41808abe8d4b) (w 0x1ab437a81b10452 0x54c1218061037a 0x1a7a3bbc8ad0b16 0x159c02b8db11a96)) (q (w 0x1e8e2c5815300c6 0x2a843688d4d0afd 0xd43a480771852 0xe941d480c11b82) (w 0x5fc09187210f46 0x1c2442281b9046e 0x21fc42a85670d52 0x18c44e858b02a6)))) (q (q (q (w 0x97c0498a3a8373 0x1dc03c89fd1ad2 0x81405840798246 0x2345928be71ce6) (w 0x1e43a48af7034e 0x11cc238859d0246 0x17bc6a684871926 0x1df446b84bf074a)) (q (w 0x6e44c589051aca 0xdbc0a982810ff2 0xc043bb87af0b16 0x215445682290552) (w 0x6c40008a1f113a 0xe946588d6880f3 0x1df422e8461097e 0x1f340dc80791aca))) (q (q (w 0x8a41548301018a 0x22742c587770f5e 0x22b40a981b1143e 0x28fc43540798002) (w 0x208a03cc85500f2 0x8203cc07912c6 0x215403c81b98cc6 0x139c0408cd080f3)) (q (w 0x135c093800d1a26 0x1e65618078840b 0x18245948b850595 0x1e414081b110c6) (w 0x27542aa83ec89af 0x1d3c482826f1252 0x19f435486a70d5e 0xee41e0858102fe))))) (q (q (q (q (w 0x184c2c58567076e 0x14c45e143ed80c6 0x3d44228a6f1936 0x1ac433d874f0e7e) (w 0x27a4397872711f6 0x2dc65a854707da 0x215c0a9858b10b6 0x1e426b84fd0002)) (q (w 0x36cc5ff88f087db 0x3d4422867d14de 0x1ac433d89050cf2 0x162c3cd87950f2e) (w 0x1922273c06302a6 0x16f41f683011286 0x159c03184e71a9e 0x54c2c5885b016e))) (q (q (w 0x184c03c800110ae 0x287c42943ed89ae 0x10b21f6c3ed09cf 0x1304627842d9b52) (w 0x3c947958935121a 0x2962298c61309fa 0x273c2268a871436 0x26a452247778fce)) (q (w 0x22fc53182370526 0xedc2c0817f0456 0x215c2c587e70eee 0x1dde19b85c900c6) (w 0x1ddc3e18b631515 0x13d432a8601066e 0x218c62a8a0d1652 0x215c42d80b70a62)))) (q (q (q (w 0x213400080230c56 0x1e41f6802118fe 0x3cac48681b487db 0x6d649a858b09fa) (w 0x180469787770f85 0x283459484f50caa 0x18c0da886318aa 0x8c63f8469109a)) (q (w 0x216c05b80790042 0x17b400088570c56 0x31c6b541b587da 0x162c486876d0326) (w 0x11ac23484fd00c6 0x216c05b807909ae 0x442b83ed0bda 0x20620dac4e7036a))) (q (q (w 0x307a1f6c1b514f2 0x19b41f98d951e5a 0x243406380c10cde 0x130427e876d0c26) (w 0x16ea235c3011846 0x109c09f8533121a 0x24a430984fd1a9e 0x4fe3c6894f0f0a)) (q (w 0x2c4226bc9910041 0x4fc6d745318b9a 0x113466c413f88d6 0x1bdc2ce894f0a6e) (w 0x13d419b8c1f1452 0x4fc4318c551652 0x215c42d80b70ace 0x8418080790002)))))) (q (q (q (q (q (w 0x6d440c8609058e 0x331a235c3ed109a 0x56c47d894f06c6 0x2ac37786f7098e) (w 0x13d419b8c1f1426 0x18544318c551652 0x2dc23585ef0c26 0x1e4000885710b6)) (q (w 0x182416380210602 0xfb442681b51032 0xb1c0be415b89ce 0x218430480010452) (w 0x704566415b82b6 0x56c38741b58b02 0x7060eb815b8c0e 0xfb66948abd18c9))) (q (q (w 0x18c4a181bf1d62 0x154c5cb875688d7 0x3afc2a3863d0b3a 0x13bc73681df1882) (w 0x358c2c580c50f96 0x40be8821113e 0x56c0e086630042 0x842b3820889cf)) (q (w 0x139c43b81c1105e 0x287c3038b2f0cc6 0x1e40ad8609057e 0x16ee1b48b288413) (w 0x2cbc273820911c2 0x8260ad8079143e 0x3d460f846b03b9 0x1c3437b874b14de)))) (q (q (q (w 0x1a44349898b0d5a 0x18c4a1868b0d1e 0x18d46e044e78b16 0x2e8a32ac0630b16) (w 0x29bc60f837908d6 0x262c4ea894f0dea 0x195435486af0d5a 0x250c06080c709ce)) (q (w 0x2a7c180858b00c6 0x208444f887b1ac6 0x70403c80010ace 0x198c01082090c12) (w 0x181c25087ab02b6 0x56c2dd807888d7 0x1d043ca8a4e8e1f 0x31c1e3866c8eef))) (q (q (w 0x29bc30686bb12e6 0x13043bb898b120a 0x277c49a8f2b121a 0x13f430983010182) (w 0xe5e1cb802102a6 0x30cc2fa83ef0859 0x1ddc4c58a6f11ae 0x211c49a890d0b1e)) (q (w 0x13047958153072e 0x84309830113be 0x1e446a7439789fa 0x3cac37089c9037e) (w 0xf7e1ef81be878f 0x131c2608b8f078d 0xe5c4ef8883117a 0x13f430980210602))))) (q (q (q (q (w 0x6c1ad439780c6 0x159c6c681a70e3a 0x2f0a0d3c86509fa 0x21145378c9b17fe) (w 0x1a9c364873f01ea 0x162c39081a70f0a 0x21b443887c502a6 0x1fa40008567072e)) (q (w 0x824235861309fa 0x198c0108609057e 0x206a07ac07902b6 0x20a440e8825027e) (w 0x184c0e080010ace 0x182415f820908d6 0x1e40ad86630042 0x16ec43c40f581ea))) (q (q (w 0x29ba09fc15b00f2 0x77435481a79316 0x307c1bc86550436 0x139c4a18413018e) (w 0x54c06080630b16 0x20c4462889911b2 0x11ac0e080010ace 0x82433180210602)) (q (w 0x182415f80f5027e 0x6387807902b6 0x38da03cc44d1559 0xa4a07ace910332) (w 0x2d14554413f84f2 0x56e180823704c6 0x3040e0c1f315c9 0x1bbc142801d06f2)))) (q (q (q (w 0x1b74480898b0d22 0xce414b80b70dae 0x776135830101da 0x1d2c4b984511981) (w 0x1a4434981f30dee 0x13c06c8aa90d96 0x77414f817f039a 0x3b419e833902b6)) (q (w 0x9ac470830119aa 0x2dbc4c8802102fa 0x236414b80b71062 0x21e40adc0010072) (w 0x77645c8c691156 0x2aa448081b3053d 0x36418086890d96 0x9ac0be806311c2))) (q (q (w 0x22ac43c80010042 0x29fa0d9c1dd18d2 0x291c6b68a2d05e2 0x3c2c20388c50dc2) (w 0x236414b80b71d5a 0x1a3c3868901074a 0x36434486910dee 0x336a104c5cb00c6)) (q (w 0x7e40f782770c4e 0x1c10483f90462 0xa5c65a8cad0b9a 0x18c5c781b1102a) (w 0x31a445580010072 0x1b82003c60708fa 0xbc42c58d6d157a 0x18042a58293118a))))))) (q (q (q (q (w 0x236414b80b7000e 0x1bdc347870d171e 0x364349874b0d22 0x31a4455803900c6) (w 0x13dc40240078002 0x1a2447d80070413 0x7740d9806301b2 0x21e445c8c691156)) (q (w 0x331452240079586 0x201a0d9c1df0b9a 0x123a0dbc26b036e 0x15c1f587ef08a2) (w 0x6dc388872f0eae 0x162c0a980c1018e 0x15e0318297016e 0x12f427a8b151561))) (q (q (w 0x6cc0f7862705da 0x16b475683dd0002 0x152c50c855f075a 0x11f44188057118a) (w 0x181c53c88e11172 0x31fc010817d1586 0xe446c88150002 0x1e003836f074a)) (q (w 0x1e0038a1f1155 0x1c0bec47f0c0d 0x11bc2508480800f 0xe9c740848e83bb) (w 0xa5c05b80570fde 0x1cbc06380c104d6 0x54c2c581b70eae 0x11a448d405780c6)))) (q (q (q (w 0x117458b87b909ee 0x240c7568a23089a 0x246402b84db09da 0x30406381b70e22) (w 0x8a406288e10fb6 0x22ac45c806302a6 0x31fc50f8ac30042 0xdbc53c88310b16)) (q (w 0x23640008297016e 0xe40038cdf118a 0x30f40c088be80af 0x2af437089731bc2) (w 0x1d2c6b08cd517aa 0x1a4c47089050e1a 0x2abc114868b0d1e 0x2dc0d8858b00c6))) (q (q (w 0x2dbc46288d9052e 0x2b0c0ad88b8836f 0x287c455805710f2 0xbdc61e837682b7) (w 0x2bfc3708d6d1bc2 0x1ab437b8cd5098e 0x8a4347869111c2 0x162c0318aaf036e)) (q (w 0x22e45b7815b0362 0x2dc50f8ac31156 0x231446c8001052e 0x21e401c800719be) (w 0x780ae 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999542),(1,11438305440069153259539),(2,2435204420304654876676),(3,139654688727166),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,2293765),(15,99143871166988698312605766),(16,1474612),(17,1026874047126208553),(19,62871669760841434258440337),(28,17047003262),(34,436900847076171846),(41,463922444504473607),(44,1477237858892283921),(46,38387195256942410892484649),(54,11275468937),(55,13208364209366676987945),(57,8458074321168365905515481684746257),(60,941305654743326790),(69,1216014784571498502),(71,71938096854073946101915783),(77,139103321989303),(85,4611978786491584626724),(87,7674638256168252833927),(91,1491011),(92,14497235149),(93,58337460022479383659036822),(94,35891691449867002311711871454400651305),(115,76169411036720840517574803),(116,120410953105555),(117,1062963875161890992),(118,292768064666525746),(120,6493974569610130817159),(121,34088551759880),(122,9335092953769852657833),(123,477902286114187410320435323021),(125,130855642439849),(126,846779545021554828),(129,66498041319243261519470732),(133,1004423675800428684),(138,1148548760823152785),(142,67103057689934427164221585),(156,2576128490155799620174094440783916),(157,16846127300),(158,307041169708493862060008423452),(159,103366241058963),(160,9224227824150620070045),(161,89618586804285),(163,123709756735648),(164,139103590449315),(167,1148554809680076895),(168,139101174472756),(172,107598382910851810972770309),(174,1315079681447624741),(175,51177306242105847302383458256748167174),(182,936844940499099788),(186,810742502202318980),(187,1026919682631073957),(188,1026915284316102788),(189,1026919682362613892),(190,16711917765),(199,10846928735012546469894),(200,93702598165046504173404166),(201,3837359668178327298056),(211,1878069768050090020),(212,819750800968704134),(213,1035927981531660455),(214,1035923583082487942),(215,1035927981531652230),(217,9298280536462234869857),(218,8781690623312900071593),(220,16711606324),(223,122113314269300151913193513),(224,3568500365629460897859111363844151587924754436),(225,1121523314164293729),(226,7674624745370176069774),(231,1139537711398051893),(235,16711606441),(238,136903963369668),(241,8523413677835724071074),(244,292768064666525749),(245,76472860089334899875774550),(246,140204511600823),(247,102266259734690),(252,127008962420909),(253,11363685274753373192237),(254,2251609936497299083896645445173292),(255,4462608014786254092587878518456456),(257,105016045478050),(258,75566165706616674700157061),(259,9408979001009820156061),(260,188022998655063),(264,127008962437301),(265,138554371768461),(271,767560909431251638797832962092),(273,1585335794821365789),(276,139103523110999),(279,8818507533770757832839),(280,1026941675414061188),(281,1040455773099253903),(287,38386973832963681820311607),(293,14093884498192558989367),(295,125908847091845),(301,869296994543485073),(307,140203706294335),(310,8194407948684185904626887257563172),(311,15385134050510213914643),(313,63144820938417884861338469123190235140),(317,983027764680769056539849072669),(319,837769598330101906),(321,257520847131534709077062262801),(323,17114833101),(325,3837386685926659776550),(333,76775276079233289346818210),(337,31133049903833238445899823),(338,6247229765882061438279230744231942),(339,4685968444013389815863),(340,138555176222816),(347,106115288719412),(348,101717107875892),(364,170428396429367),(365,75564984988835240177492022),(366,126941712344346214680379418),(369,136904097587350),(370,1445712658212134948),(373,4685936918815998222391),(374,124258908332187),(375,8080529691580627828890),(391,307041168527758110209454997532),(397,1139536611954278573),(400,120409141018781),(408,114362028630178),(410,1010196854899879905402200621122),(419,32038895686787773938122796),(420,8191322758109539254407),(421,1040455773166313607),(422,869299743725289634),(424,5172633488774476053746941877870742),(425,2924897),(427,1148544911525994658),(429,124826276807624029391831044),(432,1148522920622260386),(433,193520556818511),(437,923334141616988300),(438,9372022455321329352886),(441,1013428677844246688),(445,869299743725363377),(449,623991603678498999639901225117),(450,106115624304785),(456,9335065917328412975266),(457,80273342496835),(460,1720444882952609847),(461,8302025731202339807386),(462,887298196832829572),(463,896305396087570564),(464,950348591616016516),(465,124804368744580),(469,1459221259950268420),(474,125358017388676),(485,13134644787616005505101),(486,8523409190731657134287),(490,126458200178887),(491,3579082717203525869585),(492,126457663250566),(493,126458200121478),(494,8818575115804728500392),(495,6490685541977482505021463168434182),(502,36998185572564990936971707398414312146035240435720),(505,15053020595190753755202),(507,923326993851793540),(509,1035947775090065607),(510,932334193106534532),(512,227056064061522),(513,986377388634980484),(514,119860593524899),(517,1139537714083315900),(518,114860939934234693262360653),(519,1589840494832894014),(521,53337808889592262986432818020983676969),(523,15385147562957692182545),(526,125909249695949),(527,9298167939327409668252),(530,139103590645929),(531,14093884498192760496175),(532,9335043405928150999180),(537,2150170653798176453410861072367660),(538,139103120875677),(543,9408965495159814340742),(547,932349587209011350),(548,9408807865323961450646),(554,2535563673064448460008581669249041),(556,262472305868950137102397882384),(566,1837518131762454546),(571,1035946675980648595),(572,8338856175002692501651),(573,21103644591356310488466182758950354988),(582,1788117074863382532),(586,77078245444445487419154622),(587,123709958054086),(588,1013430327178879126),(589,8302034753246813757597),(598,1585320401255948368),(599,38085775467805539186524168),(601,76776087722477128122843314),(602,130868618329269356340879401),(604,69521425955105635693084806),(605,123617277219031559224901678),(618,1333122118241820708),(619,16711491636),(626,1139547060267884750),(627,382498151756754483437246281128715907047460),(632,1139547059999326365),(642,262472306053458114634320543810),(643,17614218290707897049534109230584750124),(644,57179973910536),(646,140203236532443),(650,1013430876934693072),(651,1148541614803247264),(657,1148554259388358860),(663,117571946960034927953240108),(664,343046002763475950489426209322966642303073),(666,106115154288692),(670,176478126571537),(672,8302034753246813757468),(674,1139537164662710374),(678,1148541614803255456),(680,63145470000283397004500115044417675293),(682,1603336999258103813),(683,68916446482411162749247630),(684,262472608100432061257272958985),(689,1062975421308903557),(695,38388006954236044213231703),(696,13208337187768711503919),(697,15385147574504644943925),(698,136903627415685),(699,4686035995257544867895),(700,6937277362911205770398609581899794),(705,108313439338637),(712,3948067158065498464297),(713,1711473419906539573),(714,17282053276058650089243089998113587240),(715,1148544913942167745),(716,139103322169540),(717,1616849446199934984),(722,1639370194458083372),(723,1639378441399271468),(730,2535541389237231520469540831395846),(738,1648378493358686254),(739,1648386740299874350),(747,140204712976559),(748,140204511453359),(749,628945781760990156851004973196),(750,1148554809681158270),(763,16711950551),(788,1144052860663316666),(791,129756131008688),(794,2293767),(796,17114554525),(797,1040457422635303047),(804,11602063187185955664374763389908036228847556173832),(807,63473212974262819592171896764212158518),(809,8117490733720645378193),(815,1035927981531652233),(816,6652887871751647589935397692555268),(818,55528894308390),(819,119697677108564913964982318),(820,3449113),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,8449626711987857039533),(825,1878069772278399036),(826,15100870696),(827,140204443983974),(828,3449175),(829,3547445),(830,10920927384338228887560),(832,3318031),(833,3481873),(834,2695441),(838,2629913),(840,3514649),(841,3547417),(843,1148548762098712766),(846,15436669071),(848,3252519),(849,162182394519558),(850,869295895434543239),(853,3449129),(854,3481897),(856,3547433),(857,136901412257846),(858,14352044320389790793794),(859,1783483730447679532),(860,7261414630130764430353781572075586),(861,1819512527466643500),(862,1842030525603495980),(863,14794766178158820032578),(867,125358822801540),(869,270246217769058312),(870,3449141),(872,121509860581509),(873,2150190453584585937943941804777476),(874,2548009),(876,4685909891719199383605),(879,3547447),(880,14942340130748496445506),(881,1116978477883990077),(882,3187007),(883,990898032773185693),(884,31434469665959508711882760),(885,137453853434013),(886,80273342496875),(892,3547457),(893,130307430326404),(895,3285317),(896,3318085),(898,3318109),(901,3449161),(902,3481929),(905,1878068121400131634),(906,4685968442362645954608),(907,14610298737421724516418),(908,756685010740740136),(909,1026900988382969956),(910,864771401797632064),(911,1134987379439861884),(912,12282208403),(913,1143994578694602878),(914,31133566489221897969254408),(916,9408852906269715611783),(918,3514711),(922,963850593599782998),(924,188023401275474),(925,819735405523927094),(926,1035908187637710950),(931,235851754471441),(932,1008886589873487968),(935,3416421),(936,76473265944715673285705885),(937,3481957),(940,1071983720074371111),(942,314473646274736963220564008998),(943,3481959),(946,32947139744644019507281964),(950,6308945927),(951,9334921797192333533346),(954,657604719426961424),(956,20937876497285489741964483696322510914),(957,15101255863),(959,16980386007),(960,136354073264332),(961,1121502421362065448),(963,869299744127860893),(964,139104060408004),(969,122105418783589787157012497),(975,4686035996358532907063),(980,869298643609600052),(989,1062976521022185689),(990,125354795368501),(995,140204712960220),(996,9408969986663806894132),(1002,136900472651816),(1006,193529013477473),(1008,37783433282871452972195881),(1009,103367843550001706660716583),(1010,139103322087600),(1012,4612235510914549719069),(1014,1121500773102297223),(1016,140202632265903),(1017,139102718140621),(1019,15053034108739421585474),(1021,16980336856),(1022,2150098843603716459575852614696964),(1023,1148556458747240655),(1024,767554863326387014858761928745),(1025,869295344269393972),(1028,35738288988177),(1029,31133566403654604560826376),(1031,114861087508177387602190381),(1033,76170591772475986719899784),(1035,572010485164728382),(1039,16711688244),(1045,32644834507279763107266628),(1049,1013431976446140573),(1050,238049837957175),(1051,569503199117631917162293690502),(1052,1013430876934693071),(1053,968389382498730167),(1054,9408839382824301903924),(1055,58488547095799759462933123253595029532),(1057,32039854985043497655377926),(1060,1265555480454397960),(1063,314473646274736963223181254703),(1064,139104060145821),(1070,2535563670948496279326200072478766),(1075,32038674262801896899411984),(1081,15237479035876493942822),(1086,1148544913740849359),(1088,8781690634856698331304),(1090,15302590611),(1092,1860056471401144375),(1093,1013430327178879111),(1094,1148557008301383861),(1095,1148544911525945506),(1097,136349240836228),(1099,3837359667078345818120),(1101,140204712902846),(1106,2150190453584401461496005454520324),(1113,3579091739246523285552),(1124,119688342114800850189107244),(1129,4686035996358532931639),(1131,11363649245956354228265),(1133,123709555318944),(1137,1540287703718486098),(1138,76473782579684604398510133),(1139,2892057),(1140,828761848849604741),(1141,1148524020133961878),(1142,136904097587335),(1143,1720444885033271358),(1145,2398355985748178935846),(1146,8301904129064598519968),(1147,51682885550088),(1148,2892049),(1149,3383639),(1150,123709823844559),(1151,16778936483),(1152,3383607),(1154,3416445),(1155,4612172460519632535612),(1156,1589839396126687324),(1157,4612235516962065334364),(1158,4612235513113774637133),(1159,923346238124040346),(1160,1040453574143393927),(1161,468430991934283783),(1162,130857387319462),(1164,12101532540046865457160),(1165,51682885648401),(1166,1589840493758890039),(1167,1544804497485185079),(1168,188022797295667),(1169,139104060408024),(1170,170428463505461),(1171,140204713017564),(1172,3383679),(1173,7342659925882862485639),(1174,106115691282594),(1175,13208364209916567396422),(1176,140204712886460),(1177,136350247157824),(1178,4612235513111626752041),(1179,9408695258289840373905),(1180,17114554531),(1182,4686022494356415168604),(1183,210562987049040),(1184,1148544913472061602),(1185,37782769078483210838769672),(1187,140204511518913),(1188,21104029996757999467943174895263260718),(1189,1148519072331514006),(1190,1148519072331612310),(1191,3514721),(1192,4612122911576070422557),(1193,123709958054038),(1194,250083535267882063511752671273),(1195,14094852773213029253207),(1196,139102986444973),(1197,14497120403),(1199,292768064330924070),(1200,311992929939422362203222278210),(1202,1139516820744904864),(1203,1860020734655873062),(1204,945882303675396962261567692846),(1205,139103590645948),(1206,139104060145843),(1207,170158797070203461017491916287379673071620),(1208,123709555335328),(1209,262470492037476332793191841836),(1210,103366442524819),(1211,140204713115831),(1213,15101255837),(1214,108211847831768195333365839),(1215,13134550210371207331845),(1216,139102919237789),(1217,1720444883154198590),(1218,139102718148765),(1219,1540300898059345990),(1220,1121522765952377038),(1221,3416373),(1222,139101979771037),(1225,13134545706772720951337),(1226,127001042673703),(1227,3383655),(1228,63144820480369490933441471402446692412),(1230,139104194699472),(1231,140203236565127),(1232,9335065933273479381197),(1233,140204712927420),(1234,188025011920983),(1235,101166009729078),(1238,227052842532902),(1240,3121509),(1243,869295894964748445),(1244,11437553318590417354790),(1245,226503757905980),(1246,4685765761687045423142),(1247,4612235510912603635741),(1248,257522055762161382530610438152),(1249,2629929),(1250,1062975421309206734),(1251,1787965337157812228),(1252,274854729019115366590001463342),(1253,11363757328498919055401),(1254,3837359667078345834504),(1255,3837359668177857462280),(1256,140204713033950),(1257,38387896201690914952200230),(1258,3514697),(1259,136901480063140),(1260,1139514621721690274),(1262,2695465),(1263,4612235510914550038588),(1264,4612235510914415722556),(1265,1387141674270367780),(1266,13134635782615975370788),(1267,101167352160420),(1270,139102919516317),(1271,12618969110135272038438),(1272,1441221704109449264),(1273,1396149973036736550),(1274,1139514621251829917),(1275,222655534047238),(1276,4686022487209388245054),(1277,101167352160406),(1278,623988277804270929959900651660),(1279,2810167),(1281,1855552871975321687),(1283,3579091739247999860806),(1285,1711437685778513980),(1286,140204444541154),(1287,8301904129064732737693),(1288,194068164886588),(1289,3579091739246523301948),(1290,125909249663172),(1291,1071976571437711533),(1293,15973613741),(1294,75566202600093828680941714),(1295,2040023),(1296,140203706269883),(1298,1148555905367113890),(1299,8781690634856899723441),(1300,4612235516959917588540),(1301,4612235516959917514800),(1303,4686035980413466746918),(1304,3468379737511575330854),(1305,990895282853224595),(1306,14497235037),(1307,990895282651799692),(1308,1117010918041362486),(1309,62870636653085369849487502),(1310,105563585773621),(1311,16711688375),(1314,1135037963283333292),(1316,549700692219197857197966205078),(1317,18790817809),(1318,1017933926738911410),(1320,846777897297813668),(1321,140204444491933),(1323,89618654216292),(1324,9408654724793481052317),(1326,126035128867289459990233148),(1327,1477237308465381417),(1329,851279847053607069),(1330,125909249327237),(1332,120407261945996),(1333,125906430894213),(1334,139103590695076),(1335,1387177408666705956),(1336,7674638254518985392264),(1338,92370050818182),(1339,101167217918125),(1340,16711688361),(1341,57179973926920),(1342,16980025501),(1344,1121499673590669476),(1346,11275468809),(1347,17114808495),(1350,4685896368825353822246),(1351,139103590383803),(1352,3375112),(1353,792313664112126145553330577414),(1355,1148555359906676919),(1356,140203706245310),(1357,1441220604597878813),(1358,140204713033918),(1359,9187442420738211446838),(1362,8781681617762845589669),(1363,7424248318089640411994315257593902),(1364,35738154827784),(1365,8117414164280642871429),(1366,436900846740570182),(1367,2293801),(1370,125908847100037),(1371,1333121018595975206),(1372,9371909852130196578344),(1373,137454121574547),(1374,12987985065750416695304),(1375,1441187618913329169),(1376,76169411045734638519992476),(1377,2040033),(1378,139654687866976),(1380,14497276100),(1381,1441220604597764125),(1382,15973589168),(1383,16711868600),(1384,1333122667527872550),(1385,15237506058024617959494),(1386,58337681387915715420618897),(1387,77076142290422957662797969),(1388,3837359668177185939464),(1389,936844940499099784),(1390,72237155108666068773298246),(1391,16711950520),(1393,1607853794636169276),(1394,435607954788752551008192305154008006410244),(1395,1148539963723579554),(1396,1013430327178879174),(1397,1117010917370028164),(1398,869298643609600157),(1399,14093884496543895789647),(1400,9150598491437006422173),(1402,60150848751903525773131908),(1403,1008906931979452512),(1404,314470321470415540720478142508),(1405,1540300898462031959),(1406,1071983720276615343),(1407,89464348029149190027550728),(1408,139104060375197),(1409,869298094524874912),(1410,1013431976446255264),(1411,8301823051074750234764),(1412,1013428677844263072),(1413,9371981930071911170222),(1414,869295895300292753),(1415,869298094524874897),(1417,8412679167448890220630),(1418,15238051060649135104055),(1420,1148539963052490914),(1421,188022797295635),(1422,1148524020133961863),(1423,17614096554156082120668585983862038572),(1425,139105000005820),(1427,106115221495971),(1428,1148554809680838753),(1429,9408708773487171616928),(1430,140204511650014),(1431,15503900835),(1433,1130533264211607716),(1434,67102135271651103778979985),(1435,7674714826158011121799),(1436,269902968640626434001976442908),(1437,1135012671898640540),(1438,1031425481885761669),(1439,1076461478293684399),(1440,15839568035),(1441,21103746043025966528323443807335579714),(1443,10920940922624901677063),(1444,126457864577158),(1445,8301827554674377588872),(1446,8117414159882596360325),(1447,1612345298226176038),(1448,8781650092566125265041),(1449,6789217068525882196125),(1450,1477237859160735749),(1451,6494006103054195196039),(1452,1139516820946182196),(1453,188023401332823),(1454,1139516821281816738),(1455,1135030266232430748),(1456,1720444885033402430),(1458,1148539963522252962),(1459,9298194926832661831741),(1460,11437445232199360462895),(1461,1396256087116570679),(1462,1148539962448511138),(1463,6510272591),(1464,136901815623861),(1465,107607384921959781234384973),(1466,140204444541118),(1467,144295177675546342347365594925718141517869),(1468,118209647976595),(1469,421967749342159461738577318738276605116420),(1471,4686035998008270356542),(1472,1585336894333083677),(1473,170428463505427),(1474,106115690905654),(1476,188022797295695),(1478,140202833838225),(1479,53332153065480),(1481,16710893635),(1482,127008023109798),(1483,3547177),(1484,1139547610292125864),(1485,136354408882380),(1486,572013784035156009),(1488,14094708658021262041135),(1489,38085074311363111414013996),(1490,1148524020469465248),(1492,208924121587772),(1493,9335043388883439165585),(1494,8412706204990915739805),(1495,1441220604597739537),(1496,11806479192864413949969),(1497,1711436584052031547),(1498,136353871487108),(1499,1720444884831576111),(1500,1720444882952527919),(1501,421967749342159459622661963987299036446724),(1502,18790817799),(1503,1148524020469465245),(1504,980554901272097694702830632989),(1506,1148536114761842854),(1507,67103315912816914985099409),(1509,11252991316006586122306),(1510,170427993694255),(1511,31133566367625808347209764),(1512,114859759342597481028878381),(1513,14020088501504192159789),(1515,139103590383780),(1516,122060220711062),(1517,13208337187768711766095),(1518,139101174423733),(1519,140203236393136),(1520,13134568226422474448964),(1521,4686022494354267406391),(1522,11437553313092724973609),(1524,968378385771675814),(1525,15839395889),(1526,1139531664621740196),(1527,210015244607582),(1528,519972560299795235629690440237428496515116),(1529,163422896224259110650398244873),(1530,14765711556),(1531,139103590645966),(1532,1477237857751449641),(1533,1860038328989442086),(1534,14094897809210108289103),(1536,1441221708136063035),(1537,4686035998007800373303),(1538,108312969494662),(1539,7674638256168252850309),(1540,188023401275411),(1541,468427692124020744),(1542,139101174251677),(1543,1148555359436914878),(1544,66498852647183993585401864),(1545,140203236311206),(1546,14094897809208564785231),(1547,56628540227591),(1548,14093884496543492988990),(1549,16711868612),(1550,2293777),(1551,1441220604597878837),(1552,140204712566957),(1553,4686035998008136097852),(1554,9335178530957926088861),(1555,1612349146651205719),(1556,932341890627543180),(1557,127008023109777),(1558,1139547610426417249),(1559,1148539963723497629),(1560,269902968788186869195566759980),(1561,4095636594410358423596),(1562,53332622835753),(1563,1026941675950948556),(1564,4686022485558174400572),(1565,77078282337941328869294242),(1566,14905446628855839596585),(1567,1477237857751433257),(1569,1026940576305135822),(1570,981902380337037398),(1571,869298094457921712),(1572,74959341374821065919332360),(1573,119688342092277903713206338),(1574,262463237744585288282275889156),(1576,53332488618025),(1577,38387896201692564689477661),(1578,1148554809681100897),(1579,1148548762367148230),(1580,1400689311288639550),(1581,99143871166988697640960004),(1582,1616826354777866278),(1583,1148554809681158358),(1584,140202632118434),(1585,9408839380625144430749),(1586,122408425186410819356295234),(1587,571992890495254536),(1588,16711909591),(1589,16711868509),(1590,140202833797270),(1591,1148536114828992690),(1592,468400752277372936),(1593,10920927384338698674184),(1594,8276168942867201505423600160178242),(1595,1585335794821480477),(1596,106115355779234),(1597,12349366324),(1598,9408978994413287415970),(1599,16711688373),(1600,423386197889835016),(1601,4685765761687045447728),(1602,4612122903329531944989),(1604,15436906723),(1605,4685909891719199383600),(1606,562985691710414901),(1607,1720444885033402462),(1608,1121515067424079924),(1609,14020088513050138124341),(1610,53332622516241),(1611,1747456585514975276),(1612,139102986346669),(1613,193520556818449),(1614,139103322177732),(1615,139105000005852),(1616,17114456257),(1617,9187347844052901281954),(1618,572010484829044744),(1619,139102986404013),(1620,4612122919274464043068),(1622,72241841135667322746634374),(1623,4612122919274464075836),(1624,14765744324),(1625,125909249466541),(1627,129757876101284),(1628,129757876101316),(1629,824251100920053800),(1630,972895730301067399),(1633,140204712624285),(1634,1121527164602982497),(1635,6936846556150277352341345514569732),(1636,139101979672721),(1637,589328980125787105439928926342),(1639,139104060448956),(1640,1004423673720004748),(1641,436900847076204631),(1642,68725987041367),(1643,14020966716625669070893),(1645,1126026915805282482),(1646,1071986467646464175),(1648,1013431976714281105),(1649,8301967182757513920662),(1650,14094467165),(1651,1031446924644434117),(1652,17114833071),(1653,1148548761964372158),(1654,140202833731774),(1655,1396185707835744306),(1657,188024743452742),(1658,9408654726442077364369),(1659,77077433585028865186873501),(1660,4685968444013859700798),(1661,125908847050885),(1662,140203706294462),(1663,17114456254),(1664,1139548160517439645),(1665,11363649245956488470569),(1666,1148555359436914863),(1667,140204712960188),(1669,62871706577752443885592712),(1670,7563957791726800871560),(1671,139102919524548),(1672,14647975838707683139602),(1673,1013431975707672733),(1674,15839133777),(1675,887308094182588581),(1677,1139536614571540648),(1678,436899747497435206),(1679,99516138307731),(1680,63144333702548070753345090521059696648),(1681,1860038328989499447),(1682,9335178522162974015650),(1684,7139717697535322645810782765695020),(1685,15385147558008279416877),(1686,115465033918153988346748983),(1687,4612235510914549817373),(1688,869295895434641574),(1689,2576128491667288936085707345477676),(1690,828762948495523990),(1692,13135149190774271000612),(1693,140204712763580),(1694,139103724937380),(1695,116010826244260),(1696,2547753),(1697,30239925542950),(1698,127008962699471),(1699,4686022490505305563183),(1700,11474446838077608960055),(1701,216058464477190),(1702,15235514564),(1703,14093884498193632993367),(1704,193520556802065),(1705,9408974511706863960236),(1706,11437260579115267833860),(1707,193520556818509),(1708,1720444885033271343),(1709,1010265461440143036158426333250),(1710,252559716987521837668862312452),(1711,307041169708493860410606764060),(1713,8412679160296561352741),(1714,15385147558008749203492),(1715,130855843766437),(1719,869299194304897169),(1720,117658213859381),(1721,139104060407987),(1722,100066027552821),(1723,124809201172684),(1725,119687567288493311217205314),(1726,77078245444448234050519202),(1728,4685896380920317272105),(1729,130857387704455),(1730,15089914069593136472110),(1731,828761848916811933),(1732,9371765713852779126825),(1736,176477455179783),(1738,14905541226988472623148),(1739,15237582618667923464254),(1740,4685909891719535009847),(1741,1013431975908999325),(1742,16644276277),(1743,1860034479557951543),(1744,96725429056286703745384493),(1745,13208422760010325221414),(1746,14020088496555651866684),(1749,38387158331941711203704873),(1750,140203236532407),(1751,14020088513049668362285),(1752,6004321182859828938078344638955526),(1754,14093884496544365289527),(1755,9260828528286292754461),(1756,14905446623357811671084),(1757,1022421581300023446),(1758,136354543149262),(1759,7121271975400583823510),(1760,402911604467305548626650698080924291088388),(1761,1711436584253612092),(1762,7305658333200229924999),(1763,980554901272097694701622673437),(1764,140203236565190),(1765,139104865493045),(1766,9334921800490532733085),(1767,193522435891277),(1768,104465954168995),(1769,140204511649982),(1770,15503483006),(1771,140203236565158),(1772,125908847009988),(1773,139105067114692),(1775,855785096552431751),(1776,14905446628856175190060),(1777,1148540514217672758),(1778,123709958094993),(1779,1135026966690889852),(1781,88514981232656),(1782,1148519072331612326),(1783,9408708777335999340706),(1784,106113677393948),(1785,981897982156013608),(1786,1071983720075501775),(1787,17114579119),(1789,13134568225872583925796),(1790,140200551743650),(1791,7231862353554427674757),(1792,139653413183653),(1793,14905446628856040955950),(1794,6198808639032118452264),(1795,51510160965155645874642697679767224364),(1796,15369732301),(1797,13134550211474074664996),(1799,1823994136525586436),(1801,65894242622850078675615876),(1802,105015642783906),(1803,1148540514217754688),(1804,8781690558432586162184),(1805,140202699489376),(1806,9408979012007419617442),(1807,11363649248705133297709),(1808,869294794445946934),(1809,8265010639264086229046),(1810,136900540391478),(1811,115465919361883271307444302),(1813,115464222261428487545389103),(1814,1013415480079679516),(1815,1139531664151920802),(1817,136351724003460),(1819,127008761045158),(1820,136354543165644),(1821,123709823770784),(1822,140204377366732),(1823,1116984526607818884),(1826,172884213794315999365151217887529065201710),(1827,14093884496541143916583),(1828,1148557008100360354),(1829,120411020476573),(1830,1148554259522642124),(1831,56630687752233),(1832,8191250689517230932103),(1833,9335183031808640229538),(1834,140201625485474),(1836,4685941425714898853967),(1837,950363987329343654),(1838,139104864436277),(1839,3800484175735572308009),(1840,32039854985043497655091209),(1841,101166882300067),(1842,1148544363783618662),(1843,1117024113858846924),(1844,2150098845719631841347876782391300),(1845,1396185707835744309),(1846,1139531663682060445),(1847,139104932782237),(1848,139103590645924),(1849,8523220015354763034774),(1850,1139536612759576738),(1851,16644177929),(1852,1139548156356477085),(1853,6493961058811382956168),(1854,869299194036617361),(1855,58337681351883070110957725),(1857,17114833103),(1858,1148536115432800413),(1859,1139547607807819828),(1860,127008961519655),(1861,8818399452329718177942),(1862,106115221438621),(1863,4686035998007800348727),(1864,139103456428220),(1865,837764099563708551),(1867,1040457422635385037),(1868,1139516821416157346),(1869,58337423119986236008480930),(1871,999917328870719671),(1872,7674764365205163180177),(1873,218257487446025),(1875,1121523316177625185),(1876,122113314174702019078856733),(1877,8818115691462561349724),(1879,193520556679197),(1880,1441221704109383721),(1881,1071983720075542734),(1882,15839125671),(1883,1441187618577834025),(1884,9408978992213727133853),(1886,8191322748762079862938),(1888,67102135271651103980306574),(1889,10920940901734180749329),(1890,433311053604868139712348897324),(1891,470472832268456805746699124823),(1892,1148544913942167758),(1893,140204712845519),(1894,1130507972356915350),(1895,9408979010358152020125),(1896,102266460979345),(1897,1148557008704413871),(1898,9150598491436335333533),(1900,1265581320789745743),(1901,14905446628856040898589),(1902,1441187617906696221),(1903,17047494782),(1904,1585336894333091919),(1905,122113314269300151913250860),(1906,126454307012661),(1907,136900472733736),(1908,8412634140247971733645),(1909,123314344747334449559617602),(1910,1139532215585407016),(1911,139102717714579),(1912,968375087236694163),(1913,117659825045590),(1914,224854557499398),(1915,139103053307932),(1916,101167352012950),(1917,8117414157133615865989),(1918,8781690628261239111814),(1919,139103053660188),(1920,1441187619047596049),(1921,15238051006223510855735),(1922,1139516821281841314),(1923,107598382910851810972803117),(1925,125908712800453),(1926,1013402285940146216),(1927,32038969482772916761501702),(1928,855784546461073543),(1929,12618969118932505968695),(1931,1040435979809603719),(1932,16912449632),(1933,17114554558),(1934,139102650925213),(1935,562985691710447671),(1936,120960776249477),(1937,15938558903915320451127),(1939,1724948480633724969),(1942,1445725305884565583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31541318acd1c2d 0x2e2466340578b92 0x1e9c02b800682b7 0x1d2c0a7853680af) (w 0x15c60e84570d26 0x1b447904057800e 0x7041bc41b7801a 0x1a4437782851752)) (q (w 0x1b74480898b120a 0xc0406380c10dae 0x324c3fb86328383 0x23ec5d48cf30d7a) (w 0x1a240f984fb120a 0x1b2c55488f70d16 0x357401b803b01b2 0xcf419c81c1053e))) (q (q (w 0xa5c05b830103d2 0xde06380c104d6 0x15c0f483371651 0x41201dc001000e) (w 0x13b404181070212 0x379c2948c54820b 0x18e45948dfd020a 0xec17885670cee)) (q (w 0x1c02b80370fb2 0x3142b380010362 0x2f4201bc281039e 0x1a2c34889050dee) (w 0x1a3460e403b860a 0xce478f4057975e 0x29e401b84d68213 0x7060b48294806f)))) (q (q (q (w 0x47a10dc9291b69 0xf7451343978252 0x175467543c78a96 0x8e44aa85a487bb) (w 0x1b844e4876703aa 0x19342558415086e 0x282c5d486310496 0x184c25a878f0f36)) (q (w 0xc041358297016e 0x22040ef8a4483ab 0xc244b743eb944e 0x2b521f7c297016e) (w 0x38da216cad71bde 0x102c7368e910386 0x11c472541c3864e 0x75619f81d4864f))) (q (q (w 0x2aa205c52118a9 0x1a235c26b02a6 0x2794649448f9652 0x75631581d48b77) (w 0x11c466d82890c85 0x2f8a144c61f09b2 0x3470945d5860e 0x1cd46cc8dd48beb)) (q (w 0xedc1cf871d0e92 0x183619f8816873f 0x280a32ace05105d 0x2c7c22a46639e06) (w 0x1e840848b6f19aa 0x2dc414881b105e 0x3c2c31d46cb852e 0x1754434463b8b96))))) (q (q (q (q (w 0x206a2eac6130f96 0xc1c3e546558caa 0x2c4c44e470f90d2 0x1df644486888eef) (w 0x19e41508e890921 0x36d43cd87970dbe 0x1e6a3c8c001067e 0xcfc6da8791106a)) (q (w 0x1a3c8c6130002 0x419b833f16ea 0x1c2de8f228f2f 0xa7450683eb0dbe) (w 0xa5c2f985eb0a8e 0x38621f5c7970002 0x208c3cb80630b92 0x443584a1113a))) (q (q (w 0x38623d1c607094a 0x2274411879700c6 0x1294000886b0942 0x155413947ab8c0e) (w 0x1be436f874f120a 0x22b41f5879b0f2a 0x1eac2de87911b6a 0x18243d180070c26)) (q (w 0x128444e886b1162 0x1294411862b0002 0xb8414842738c0e 0x7e40e0816903c6) (w 0x135c13941c18a96 0x16a43dd8b9883c7 0xaa430482c70452 0x128444e802103c6)))) (q (q (q (w 0x8463f8607094a 0x20bc601848e83c7 0x78c3448aaf1036 0x1a139c001103e) (w 0x9cc170cb291e06 0x840f1800114fa 0x64e27d819284e7 0x2cbc0ef81c10a61)) (q (w 0x122c53e82c71b0e 0x706139802103c6 0x11c413b82ed05dd 0x173431d8a6303de) (w 0x152c0fc8cc5195a 0xa5c25087f51626 0x78c30380210002 0x2c6a0e0c4d70382))) (q (q (w 0x355400286dd0e5a 0x2dc70c876d00b6 0x149c3bb4005852e 0x3bc2958021000a) (w 0x426b81c1066e 0x13d42e486470bba 0x2852002c1e318aa 0x4c2fa4273921e)) (q (w 0x11c4139847905df 0x8413b854b19b6 0x70417382e905be 0xb7e250877684e7) (w 0x842e5836d04e6 0x414b852b0c0e 0x78c40f81c109ae 0x331416f4273800a)))))) (q (q (q (q (q (w 0x14ac303802104e6 0x20ba139c1e309ae 0x348c53e8689155e 0x1c13984fd1d1e) (w 0x70419b84d7000a 0x160f180210002 0x348c2e484fd000d 0x7060f180011c32)) (q (w 0x18c0e0833705c1 0x40f18aaf0d12 0x3a8c3cb81c084e7 0x2dc2b389010006) (w 0x207c40d8001052e 0x2fc75140038d42 0xc34481c181b2 0x414b80b70e2e))) (q (q (w 0xe00287bf1052 0xb7e27b84c319a5 0x1a8c0c8814f1241 0x1a4c47d80d900aa) (w 0x1d2c39f80070dbe 0xc2648eaf0c1a 0x206c3df8b6f05be 0xa5c05b856704e6)) (q (w 0x78c40f80050002 0x1c2ea88a88007 0x33142de8c5f185a 0x8400080031626) (w 0x1284002881f03c6 0x14ca001c4d70c0e 0x30343e54005881e 0x1fd47358869018a)))) (q (q (q (w 0xc14081cf0002 0x73c252889c829f 0xb2a0c8c0030502 0xa5c3048e6d01ea) (w 0x13bc00182810002 0x3141ba87cb05e2 0x73c3fa8869067e 0x3d600080030502)) (q (w 0x3d477984ef0385 0x53c48086ef0322 0xc14081cf0fea 0x13ac7418c4481eb) (w 0x3494594414f89b2 0x18743fa85d7029e 0x129444e80f5000e 0x3d60018281039e))) (q (q (w 0x3d20a7c5c319f1 0x61433240f58942 0x70e1d387168323 0x3d430341e3938e) (w 0x184c6a48e6a81eb 0xb86062800284e7 0x64406089431cd1 0x18c2c5815308d6)) (q (w 0xb9e0638297016e 0x19ec3a9878f0b75 0xa1618082850d9e 0xba606c80c11d45) (w 0x36a1b6c4ad12e5 0x1b3416e89291306 0xbe453783430d92 0x30ca06dc61304d6))))) (q (q (q (q (w 0x2f9460c864d101e 0x24a43a9878f066e 0x1b3c33d838d1202 0x270468182370d92) (w 0x1b545f242dd8c26 0xc241f786b70cfa 0x54c34a80db05ba 0x6444e340db8b16)) (q (w 0x18c06080c701b6 0x9cc62f800681b7 0x3d44548cc50b7a 0x2b0c44e80010006) (w 0x29e443442dd943e 0x18ea1f5ca1f05ba 0x32b42e68aed0642 0x414b812507d6))) (q (q (w 0x152c17087cb0fea 0x21a4561889d198a 0x35da16eca1f05ba 0x14a46fe82cb01f6) (w 0x3154594840b06ba 0xa5c50686090b92 0x1fd400182810002 0x3ee50f8ac3113a)) (q (w 0xc041f5c33f01d9 0x36c410440b84d6 0x49474683830592 0x3ec003840b10d2) (w 0xc14b80b70ace 0x1fd407a88a90002 0x227417087cb1146 0x287c16e889f1586)))) (q (q (q (w 0x3ee75180d881b7 0x240414b80b71001 0xdc1ae82ca85bb 0xa5c32386091652) (w 0xde00080030502 0x103e07a82a901b6 0x160419085cb1bcd 0x56c1db8383080e)) (q (w 0x8244c3854b02fe 0x2dc47d8b1517f6 0x13f446a8811052e 0x30a46f3415b824a) (w 0xc84496810500f6 0x9940d98aed070a 0x56c3448a4b0f6e 0x31c06287d9024a))) (q (q (w 0x21dc53c8609105e 0x204420780070db2 0x36c07a80030552 0x31cc3d841058002) (w 0xe141c68237078e 0x2bb20adc1b10502 0xa5c0ad83831d4e 0x18c07a80010006)) (q (w 0x36c2458609165e 0x20044ff848c82b7 0x31c14b80b70d6e 0x6cc0ad87d28367) (w 0x36c0018a4b05c2 0x21c40d9415b8002 0x292c4e58deb02b6 0x9ac34486a70d92))))))) (q (q (q (q (q (q (w 0x36c17080010006 0x13f46018f03020a 0x3a3c1a28343066e 0x56e000810501b6) (w 0x5fc2de842b1df9 0x28c46a78c750367 0x1cb401a83c10f32 0x1af435b848d138e)) (q (w 0x122c14b80b70ace 0x103474783450686 0x1cfc27e86130f0a 0xb8606380c11e06) (w 0x7ee18481fb0c61 0x3c0c3c286c905c2 0x21c4170c26b0c26 0x20a4170440f9806))) (q (q (w 0xc0ad840f14f2 0x56e08280db0002 0xb72170cac31161 0x282a16ec26b1396) (w 0x24144e48c93082a 0x1b5c2808503043a 0x320c73588d304e6 0xa5c05b886b0602)) (q (w 0x350441142738c26 0xb84561827314f2 0x400180db020a 0x103e003815b0ace) (w 0xa5c05b89cb1001 0x38dc73f446b84d6 0x27021e3c54b078e 0xe3406083ef046e)))) (q (q (q (w 0x22b41c1858b018e 0xa7c19b817f078e 0x1f346f8840f124a 0x18244118063018a) (w 0x159c561827314f2 0xc1358281052e 0x56c170800101ea 0x122c5978105000e)) (q (w 0x36c01b800781b6 0xdc0da8e1a806f 0x124c1db85c90c12 0xcdc49286dd0e5a) (w 0x2cb427a800316ea 0x36c0008a0d0bf2 0x84c5ab4037800e 0x178429d843b08ca))) (q (q (w 0x223c1c085e7159a 0x8ac01b82cb0352 0x1cb424983b71826 0xcdc27a89250dba) (w 0x17242fc8b75165a 0x317c50686070c12 0x3d40018281052e 0x1c33b80010916)) (q (w 0x82000c0db0ace 0x184c5154003858e 0xde19c852e800f 0x29d403b88370559) (w 0x29dc0688cbb1c2a 0x43ef89d713f6 0x301a06dc12304ea 0x2a1460540f59da2))))) (q (q (q (q (w 0xc7c01041058f42 0x6d624587d482b7 0x1f7c24984f5185d 0x35bc49b8aec84e7) (w 0x249414f833702fe 0x10b2163c26504d6 0x4bc1638021058a 0x1b7c3498c1d0f42)) (q (w 0xefc3ef82730e5e 0x9ce4108001104e 0x1efc63f80c50041 0xb14595427384e6) (w 0x6d41398782858f 0x9ce1628020836b 0x115c18fc4cb13c1 0x99418987a10f7e))) (q (q (w 0xbc430987df18f2 0x112189c1b51062 0x1f5455c8381877e 0x6d40008827143e) (w 0xf1e3df88230996 0x12843df80c51921 0x20bc11488211cde 0x10f477643ef8a9e)) (q (w 0x16a473a85e90bc2 0x20bc1f788251732 0xbc415243ef8fbe 0x28c40fd8385031a) (w 0x307401087a104d6 0x1a4c33d8905058a 0x1cbc3938e8d0536 0x1f5427e83bf130e)))) (q (q (q (w 0x20744128a3f1032 0x184c00088270fbe 0xf1c41181b51062 0x16f42b7418d87de) (w 0x44138a450faa 0x161418983230c56 0x40c6854f104e 0xf1c0da88311046)) (q (w 0x9fc259429b87de 0x208423780cd18d2 0x18ac19b834f1d1e 0xdb2189c8311032) (w 0x2414389874b03f6 0x1a4c1d383bb1316 0x142416a8a7b0d16 0x2a1463c8457183a))) (q (q (w 0xc4c6b7838d0f42 0x15243ef8829103a 0x6342a78c890b0a 0x44138d4704d6) (w 0xb1401081250c26 0x20c441182bf1032 0xa6c1f783c7036a 0x29447c8c9a85ab)) (q (w 0x46c22b808909ea 0x37c3d08a85022e 0x8dc63c826506fe 0x2872044c1250fbe) (w 0xb8c28f84770c52 0x3a3c410846f0942 0x2241c68337069e 0x2064092829b05aa)))))) (q (q (q (q (q (w 0x20c431582bf058a 0xfbc1e38823036a 0x40c6854f1912 0xfbc1e387df1d1a) (w 0x236c4b88df28113 0x12941b78f0d028e 0x3c2c24040898112 0x5bc18e828c814b)) (q (w 0x63636f89f2822f 0x6d609782651a15 0x1212147c28f0041 0x3c141c5429b8bf6) (w 0x4e432742c5871e 0xc8c04242d591de 0xfe4092832114d2 0x2c4603806a8627))) (q (q (w 0x2a40208b48869f 0x2a634e807b1476 0xd3e34e8b49069d 0xdb677d8a330e31) (w 0x12405887dd023d 0x30da1bfc08d0082 0x2fd412783af14d2 0xf1e09186d100ee)) (q (w 0xde21f7cdc31331 0xfe6694824505ee 0x8dc091837f069d 0x2ddc1ba8379066e) (w 0x4044881b07f2 0x115c3d084cb0f7e 0x207422786e10d8a 0xd3e2608829098e)))) (q (q (q (w 0x32e21bfc45f1341 0x19621fcc5a91e16 0x3182207c5d119ba 0x11bc05c442d8a4e) (w 0x33d453840b98942 0xbac41888f7009e 0x8400088270fbe 0x11963df80891036)) (q (w 0x206423bc2bb01b5 0x326c3d0807d08ca 0x14dc3df844d077e 0x84000882718ee) (w 0x2c6c2bc44659042 0x1d2c39f869311f6 0x101c66a882908ca 0x11964108001104e))) (q (q (w 0x7c40418a370d95 0x1f7c6fb8c6314b2 0x22405c8821080e 0x119455c84f509da) (w 0x20bc30482bb1032 0x2d92041c0b90042 0xdd419b8de103e2 0xaec40c80830caa)) (q (w 0x2ae427d86e10c12 0x207466a846509ea 0x22440d87df1052 0x101c05c80211042) (w 0x30247304083905e 0x19a466a80d916de 0x20c37786f311f6 0x101c4178829103a))))) (q (q (q (q (w 0x441380b91042 0x29ec2c288248107 0x3a8c243852d075a 0x33cc38b84670c66) (w 0x20745b787390926 0x30241df84071052 0x13b4044881b0602 0x3472232c001104e)) (q (w 0x13ec1b144798982 0x121607d87168903 0x1e34349894f0902 0x207460484650f1e) (w 0xefc23c84071052 0x362232c001104e 0x119439786930ab2 0x20a440e83bf08f2))) (q (q (w 0x1efc0008827080e 0x20844178083018a 0x29dc58c40838172 0x37ca05cc2bb04ea) (w 0x37ca232ccff1e36 0x412240c4b10a4a 0xbc40988250b0a 0x33438c83b30056)) (q (w 0x120417188ed1312 0x20c2958001104e 0x4166348c1b074a 0x82171cc231061) (w 0x32a4503427984f2 0x41c088268903 0x41441084bf0703 0xcdc232448f89ea)))) (q (q (q (w 0x20641758d551062 0x206c00088270576 0x132256c0210112 0xdb41a781110226) (w 0x6ac5318b690202 0x48c06d8adb1032 0x206c00088270fbe 0x132c3df84f50112)) (q (w 0x1b7c39f84ad089a 0x1cbc47d80b50df2 0x13c02d8ea3150a 0x2ab447b84930e2e) (w 0x1db45b784cb098e 0x8466a8381077e 0x44138829103a 0x156447b405b89ea))) (q (q (w 0x11e405ac481098e 0x44618080db877e 0x209c414881d01b5 0x206c18084f50002) (w 0x13044ef40db8112 0x36c02d41138c2a 0x2084041882f091e 0xf242da405b820a)) (q (w 0x323440c40db808a 0x19740d5c33706d2 0x206c31c8df30b9e 0xd3e26587bf0112) (w 0x4421b6cd971375 0x20a440e834f1572 0x441380891036 0x11dc54241119042)))))))) (q (q (q (q (q (q (q (w 0x2ae446988f71032 0xefc044881b1062 0xd3e4108001104e 0x1f7c2e7845d0229) (w 0x1b2c05c8818822b 0x20bc3ef87a100ae 0x208402d80891036 0x18e46f98115020a)) (q (w 0x20c0888021069e 0x1efc263810500b6 0xe0202bc82f0996 0x37cc41086391572) (w 0x45619b8cfe8223 0xc04611883103d2 0x20c08880891036 0x20bc02b81051042))) (q (q (w 0x20641b48cfe869f 0xc046118831069e 0x20c08880891036 0x414410882f00ae) (w 0x82c0918c28869f 0x115414987a10402 0xcdc6fe88190bfa 0x33fc05c865718c6)) (q (w 0x1f7c414881d0b9e 0x36a100c0891036 0xd3c01082011572 0x22440d881d0222) (w 0x16c00088270106 0x15c41781051042 0x195c19b8db681b7 0x32bc55c85cf19fe)))) (q (q (q (w 0x44641080891036 0x8061ba8d9f0ddd 0x196c40c8337077e 0x209c3ef86230172) (w 0xb8c044881b0002 0x8441081111be6 0x206c0d584648173 0x208405c82e30112)) (q (w 0x15c06d86550f7e 0x20bc041810500b6 0x2dc401040578112 0x20e1b48f1a80b7) (w 0x8205cc3290041 0xa0413f40db82c2 0x4461468020820b 0x820b0c2910041))) (q (q (w 0xaec01041ab91d2 0xa36188802084ff 0x82148c31d0041 0xa5401042938526) (w 0xaee1618020852b 0x820b3c1670041 0x9dc010427584ea 0xb0e18b802084ef)) (q (w 0x82171c3190041 0x5bc010416982d2 0x5ce0b9802082df 0xb3a169c28105a5) (w 0xa0416542cf8502 0xb3614082cc8597 0x5ea0bac28102e9 0xa040bb417b8502))))) (q (q (q (q (w 0xc46140833282ef 0x8218bc32d0041 0x294401043198656 0xca65408020863b) (w 0x82195c9fb0041 0x275c010432d94c6 0xd3e47580208667 0x821c0ca770041)) (q (w 0x276401044559582 0x11de59e802088cb 0x82240ca390041 0x2f74010448f96f2) (w 0x12ce6108020895b 0x82297cc470041 0x2d4c010453197da 0x155658680208a77))) (q (q (w 0x822acc7ed0041 0x31f401045799656 0xe6e1cd80208b6b 0x346a1bdc37b0041) (w 0x347c01045bb8502 0x175e4f380208bab 0x822eeccf50041 0x260401045f59932)) (q (w 0x185653e80208c1b 0x82314c2811a2d 0x2964010463b9c46 0x19564ba80208c9f) (w 0x82332c9650041 0x223401046779c3a 0x73e14081ce8d2b 0x822b1c5630041)))) (q (q (q (w 0x29ac01046a39c5e 0x1b3647a80208d97 0x82140c28113f9 0x2c7401046cf9946) (w 0x84610880208dab 0x82338c6710041 0xc6c01046d79966 0x1c6674d80208637)) (q (w 0x8239ccd3f0041 0x1dbc010413f827e 0x7ae0f580208ea7 0x820fcc1f90041) (w 0xb1c01042898512 0x8608b8020858f 0x1b2208bcddb1645 0x350a3b7c26b135a))) (q (q (w 0xdbc54f818704d6 0x208413980011142 0x3a346b847778592 0x18123c1c7770fea) (w 0xa4a312c62504ee 0x292161c2770586 0x1ea2052c49f08de 0xbdc25d4027804e)) (q (w 0x12c420d87808977 0x23ec334827a8963 0x365213dc6ef0de6 0x1c5c13d83751dba) (w 0x132426184fd0dc2 0x36545de89f68f23 0x3cb476c83751dba 0x355c5f847918f22)))))) (q (q (q (q (q (w 0x3b64494874b1702 0x3ac476e86890d26 0x6c43e382288f2b 0x31dc46e8533097e) (w 0x1a4c3ca874b11be 0x2244468827b1a22 0x17b4697427b817e 0x133425585048bdb)) (q (w 0x13162628b428a0b 0x3c1a3cac1271a25 0x147432b479783ee 0x130461846578c46) (w 0x18cc3188aef098e 0xb6418747a18c26 0x1be436f83751cd6 0xbfc07642d9867e))) (q (q (w 0x17bc5f147a384d6 0x316a3d5c33f01da 0x19b41e18b4713ba 0x1c0603185890e02) (w 0x1c040df826d05c9 0x9b62c480c70182 0x1bc449489050f41 0x10542d242e58dde)) (q (w 0x169618086331926 0xfb2380cc651a51 0x1e2c3c6870b129e 0x300435e87690b4a) (w 0x5341728eb1037e 0xc04309806304da 0x61c517426d8b12 0xfb65fe897285cb)))) (q (q (q (w 0x16964508001114d 0xb161628e991605 0x1da60c3833f0eb9 0x23ca3c5c4730d8d) (w 0x80c2f047a18602 0x3b7423d47b1953a 0x182223dc3751d62 0x21a445387778eee)) (q (w 0x1eee3c188a68f73 0x2712366c12d0d99 0x1f062798d770b52 0xbbe239847105dd) (w 0x1592024c0491255 0x38da238c5ad02de 0x2fc68841a5834a 0x3bd23eec6690fab))) (q (q (w 0x1ab45a347ed977a 0x1fbe3f6866f0d1e 0x24a447d84fd12ad 0x20060b782928ff3) (w 0x20162ee80771851 0x20b2329c4ed0ca5 0x173c7764807943e 0x15c3ef89d11c92)) (q (w 0x1f7e41686751046 0xbac40c80c50371 0x206c4108001104e 0x1f7c418882d0112) (w 0x22633a8823100e 0x201c4108b990451 0x15c04487bf09de 0x22641686751046))))) (q (q (q (q (w 0x3bb421d84450bbd 0x20b404485a91732 0x22640388210452 0x20b404480571dcd) (w 0x2ba444583d880af 0x8646d140898946 0xffc04445df976e 0xc041f740898002)) (q (w 0x138471d43ef885e 0x203460643ff825a 0x19d65ad88a6885f 0xe423dfc5f71181) (w 0xe4613082c91cc6 0x1eec2708bf70451 0xe446e547bb87fe 0x142c3c043918f76))) (q (q (w 0x24b46e68d9c8f77 0xffc2728959101a 0xb1413082ce87ff 0x14ac14b893307fe) (w 0xe442fb880d06de 0xe4621e8df4858b 0x1dfc4b5822903d5 0xb140a8812d0cca)) (q (w 0x2ed424e41eb89c2 0x154c0a58530858b 0x3c3a1ffc29d0be6 0xdd44f88bb700aa) (w 0x1a44377879b01b2 0x2dc36e89010dbe 0x3c3a02ac33f052e 0xdd44f886351742)))) (q (q (q (w 0x1d3437c86931252 0xcfc14b80b70eae 0x232c2fa8e52887b 0x15421e83ff0b0a) (w 0x230446f87d7067e 0x185440688d110ea 0x268c2ce86410c22 0x135c0f584e1199e)) (q (w 0xffe0018ade80ab 0xffc406867711bd 0x10f61ba833f09c2 0x139640684e10ced) (w 0x1eac78985030b89 0x139446f833f1112 0xffc4068465042e 0x1dc447d890105e2))) (q (q (w 0x10f43778d9113ee 0x10f61788297016e 0xc5c21e83ff0fad 0xffc43a405580aa) (w 0x229a02ac1eb00aa 0x21d202ac05507fe 0x39346fb43ff9586 0x13d46f2443d850e)) (q (w 0x1cb460e84930f6a 0x39ac6cf86dd0d12 0x39b421e88df067e 0x232c06283bf0fae) (w 0x1384561880d039e 0x10f456188a6887b 0x1560f583ff00aa 0xa5c05b8c0916f5))))))) (q (q (q (q (q (q (w 0x108447e8c4487ff 0x12943fd8c9d1246 0x1542708229114e 0x162c1a5805680ab) (w 0x24a472389f28697 0x224a210c3451202 0x10f602b806700ca 0x1d5c35886d30cf9)) (q (w 0x18c428859d0aa6 0x161c2a4887b1146 0xbc40a980011142 0xbfc3e582fd05e6) (w 0x45c700862889cb 0x45e0008d0717ae 0x45c44f80c709c9 0x35c2272c1b105e2))) (q (q (w 0x2d1c707453189de 0x1d5c37c86b1037e 0x1914455859d0aa6 0x161c06385311262) (w 0x45c44f8d630a92 0x4450887b1146 0x2d1c1ef41178362 0x1e221efc6f90d62)) (q (w 0x264c6fd83a50b3a 0x3ae445583df0eae 0x227c6b18bcf10a6 0x35c427785890b76) (w 0x1fd443d88a30182 0x13940d880011142 0x5f42b24117822e 0x22740118b990b52)))) (q (q (q (w 0x5f608b81b11586 0x2ef42778a930f95 0x1abc35686910dea 0x214c0be814b09aa) (w 0x45c01181b91732 0x228443d88a30362 0x45e561889d0002 0x135a0bec4d700ad)) (q (w 0x139608b80570a62 0x174c11a833701d9 0xe841778197012e 0x1fd4126848708e6) (w 0x135c0eb885304d6 0x45c02b86fb0b5e 0x35c204bc4e50c7a 0x15c26b87f513ea))) (q (q (w 0x14c62728641022e 0x39242ddc3eb1155 0xbbc2e985e70876 0x25c00481050c0a) (w 0x16bc29881e7049a 0x464487f50c7a 0x135c0eb885304d6 0x2608b805709ca)) (q (w 0x9ac004861d0b75 0x15c0eb885309ae 0x383c7014009822e 0xbfc3e58e6d042e) (w 0x305c2128009018e 0x228c27284d704d6 0x445087f510f6 0x45c02b81d710a6))))) (q (q (q (q (w 0x243bb88688013 0x25e12d8e7c8013 0x15a082c009114d 0x98402b411783a6) (w 0x5a60b4805683a7 0x257a12dc27902c1 0x17bc33942618302 0xbfe1ba80ed0de2)) (q (w 0x109639d8e5f0e35 0x27ba272c0011169 0x15ec2be83b702fe 0xcec11e86bc8a63) (w 0x3ac46c2837506f2 0x17d662c89248b77 0x181629486d119a1 0x38e2314c25f0429))) (q (q (w 0x4740488b0700fa 0xe74561880c823b 0x1536096854c8c83 0x191659382c91125) (w 0x2032332cdc30225 0xe7439a8673943e 0x264c13f8c7a8cef 0x393c38487e70e9e)) (q (w 0xe94000873d14be 0x224c33b871b073a 0x98c02f87748cfb 0x514602804f039a) (w 0x5161ce867d00ae 0x1bec49384af0e3d 0xe4c40a860708fe 0x439e86770e36)))) (q (q (q (w 0x11fe0a2839d101a 0x1c343ba87451935 0xefc58583e704c6 0x15c0f283a5076a) (w 0x2034000873d0cfa 0x13f43238145073a 0x11fc33b86410e92 0x42c2873c828b)) (q (w 0x51644981450e36 0x28a20f2c2c9164d 0x38941f3c613067e 0x15c0f287eb0286) (w 0x2034000873d0b12 0x1c7c1ce8b410b3a 0xe8c602814514da 0x50c08a8a2888ff))) (q (q (w 0x184402b81e50fd6 0x11f478588ff0b12 0x181c2af859d1272 0x11fc40a8a57101a) (w 0x30141d18a6d0e3e 0x4560a2854f073a 0xcdc78d8cff1e15 0x16741f381e9102a)) (q (w 0x7943f581430abe 0x514536871f073a 0xe7471283a3180a 0x18442b987088287) (w 0x11f439a88ff14be 0x28fc3f58607143e 0x1c7c000873d074a 0xe8c2af859d14da)))))) (q (q (q (q (q (w 0x15c0a2839d180a 0x287c39a41458286 0x15c0a2873b1c9e 0x50e000873d0286) (w 0x1cec145818700ad 0x45463d81b90006 0x1cf450f8735077e 0x224c0a1839d0002)) (q (w 0x3bdc0ee8892822b 0x16643a48023018a 0x15c08a81490916 0x52411487348287) (w 0x1c7c0a1c143022a 0x24e47418404828b 0x2b0c3a44149850e 0x1cec0a4872305d6))) (q (q (w 0x203400081d70e7a 0x1fac0a286730e6a 0x13e46af41458e3e 0x326c5b9897d0a72) (w 0x5262a480c508ae 0x224a0a2c6450289 0x1cd40ebc1151836 0x1c7c0a2814283bb)) (q (w 0x8a43e08b988287 0x1e0430a84a509ae 0x50c1fb83fd0806 0xfdc3c086070e3e) (w 0x5160a183fd0806 0x5140628eff090d 0x50c1fe83a1022a 0x15a0a1c1dd0e3e)))) (q (q (q (w 0x10ec258414594f2 0x8a6000898883cb 0x3a5a1cecb590ea5 0x11840da43a187ea) (w 0xf9e13a8718836b 0x3d205dcef90175 0x16343b240f58016 0x100e2e0884e87fb)) (q (w 0x30c2202c58f1391 0xcfc11f443b8b1a 0x3de3c380f6847f 0x9a23ec21d0bbd) (w 0x184c715402782b6 0x7fe09481fe88ff 0x30c2258c00b1009 0x90c14144d783ee))) (q (q (w 0x95612a80568507 0x15a12bc25700ad 0x58c02b425984b2 0x36e06d805682c7) (w 0x15a124c24900ad 0xb2402b42c18582 0xaf615e80568593 0x15a15dc2bb00ad)) (q (w 0x93402b426384c6 0x19e0338056849b 0x15a032c06500ad 0xae402b416782ce) (w 0x6560ca80568573 0x15a0cbc19700ad 0x67c02b41998332 0x6760ce8056833f))))) (q (q (q (q (w 0x15a0b2c16500ad 0x71c02b416b82d6 0x66e0cd8056838f 0x15a001c00300ad) (w 0x72402b41cb8396 0x7460e880568393 0x6a202bc1cd00ad 0x6c40d641a98362)) (q (w 0x5e60d88178835b 0x5ea0bac1b102e9 0x6c40bb417b8362 0x1b60d8806c82ef) (w 0x1aa0e6c1b105a1 0x6c4169406b8362 0xb3e0d882ce85a3 0xb520d8c1b10595))) (q (q (w 0x162c32442cb97de 0xb562938bd885a7 0x5d22b9c1690ac1 0x15862ae8561041a) (w 0x15da2c6c22b0351 0x65457645998602 0xd544d382b3070e 0x177e14b82bd01aa)) (q (w 0x3b8a320c6071125 0x12944494645975e 0x2d6c39e46418c82 0x1092324c4fd0002) (w 0xbc416482bf0ac2 0x9940978d6f071e 0x326c4778775066e 0x23ec396873f0f32)))) (q (q (q (w 0x13f43f480190c92 0xe8c08a81430c26 0x75c39a80010e7a 0x3a3427982308033) (w 0x5fc6e88e5b07ee 0x2e1439282bf0106 0x18c727871b0e76 0x6439181450ac2)) (q (w 0x1c7444980010e7a 0x50c31583a3022a 0x19043a481d70e6a 0x22942cf82848033) (w 0x250c392819307e6 0x1fbc1df806308f2 0x54c06385870182 0x131c2d18906825f))) (q (q (w 0x19b41f98de108a2 0x30460b8b6f0cde 0x3b466a8231818e 0xe4c160873b04d6) (w 0x1d2400c83010dda 0x439e81430c82 0x3b630481d70e6a 0x3b42b0812f0e35)) (q (w 0x1bb41c980010e7a 0x75c39a83a3022a 0x50c32087490032 0xb0430440199126) (w 0x4be00c817c81db 0x4ba0a1c0190371 0x4be000873d1c9e 0x1cea0ebc0030c1d))))))))) (q (q (q (q (q (q (q (q (w 0x774449812f0286 0x50e36f8b6a825f 0x4ea0eec2130bc9 0x4c45a5402f805e) (w 0xafe03b828584c6 0x12f21c9c19d00ad 0x446343a38c4e 0xaec1c443f791a2)) (q (w 0x10962df892e8713 0x12f612c824d03dd 0x121a279c5110f75 0x13c4320c46f075e) (w 0x3409744f187ea 0x20e2006c0170026 0xeb42b240138946 0x74c2f440178b56))) (q (q (w 0x192626f8e088acb 0x159622f85ab0ac9 0x1982057c103015d 0x2b440de8189004a) (w 0xefc33c86ab1812 0x40e3858a5f00c6 0x22d20dec739090d 0xeb424446618c0e)) (q (w 0x5ac532467389da 0x9cc305416b8a96 0x19de1d98ac88c17 0x19e657a8cbd025d) (w 0x6b22bac5750665 0x33c77882af0456 0x3a4c097422b84fa 0x46c08f80dd01be)))) (q (q (q (w 0xabe0b485d684fb 0xffa2ebc19d03a1 0x17ac31842998532 0x3c603280f087ff) (w 0x17061a085c116c1 0x10ca33ecc091d45 0x19344978c8f0ae2 0x10ce309854915f2)) (q (w 0x2b8c2d081570aa5 0x3aa0abc3090b42 0x6541f340eb8872 0x103a1f3c2910f52) (w 0x34ec31e84650836 0x45a207c61d0b5e 0x65c01f81ef01b6 0x3c2c2768bf48837))) (q (q (w 0x54415d82948ae3 0x19360cc8e368c7b 0x2c6231fc1510c7d 0xc40ba46ab994e) (w 0x144c39484b882eb 0x2f7c50d8c3a8973 0xec459946d18b92 0x21820b8c5b902e2)) (q (w 0x12e21d8c8cd1c9e 0x127c24b865d0882 0x344a220c51308de 0x4cc73f45b98266) (w 0x1b4e0cb80688cbb 0x62376c41b0395 0x1bee00a800b0022 0xdcc0a38b090019))))) (q (q (q (q (w 0x1c6624f812d06e7 0x331a1b9c49f06e5 0x1c6e4718469018e 0x1c760a385190019) (w 0x81415a471f91b6 0x17e430085ff0032 0x8d41198099012a 0x1c8432e85cd0346)) (q (w 0x157a0d1c3550df6 0xc720b2c5b702ca 0x81615c831901b6 0x10b2119c0a91bf9) (w 0x3c6c006431988e2 0x322dbcced0abf 0x4409745ff8126 0x3b32005c0150016))) (q (q (w 0x137435540118336 0x81c75c800d0a3a 0x80c0e440159d96 0x24545e241c98556) (w 0x117c0064203833a 0x2cb42fc86d110fa 0x32103c50d0a26 0xaae765840f0cae)) (q (w 0x48c03d82570165 0x19342fc8d0484af 0xae40ce8dec881f 0x34c6e244dd84ea) (w 0x14761e9819f00ca 0x250462b84bd142d 0x14342e4851b1442 0xd9c7458d7c8a1b)))) (q (q (q (w 0x8b40d6465783be 0x252c30183508cbb 0xd4663780d50bfa 0xa4a312c62503dd) (w 0x2e440046ab969a 0x1b4613b8a4c8173 0x2182021c0430cb9 0x267c2c6465d86d2)) (q (w 0x9ac4e5458d9bae 0x196c311800c8df7 0x2eca289c51319da 0x1744232472385f2) (w 0x25f239ccd070556 0xffe4b983fd07fe 0xce433d86df08d5 0x99e2de826688d7))) (q (q (w 0x1c6a25ac3010969 0x33f238dc0631232 0x34c1a4473b86ba 0x1cf602f8bf28693) (w 0x6226cc4d90019 0x19403380ff01ba 0x98c68684ed00fa 0x4bc03e80f08033)) (q (w 0xc62078c3c7001a 0x5a402b43198766 0x1274023803d00af 0x48c0784047879e) (w 0x1a5c3268a2481e3 0xf3e00585c9181e 0x152c0fc81990c49 0x11020ccc00b1bae)))))) (q (q (q (q (q (w 0x4361b98c6d021a 0x434103c00b040d 0x110623584b4821b 0x6b2054c0a91d3d) (w 0x17f4025865706a2 0x35474f8c6f1296 0x19c4312435186d2 0x244785800d0a96)) (q (w 0x127408f84490d3a 0xf1a224c00b08de 0x1122235c1230962 0x2444069849d0466) (w 0x1774091846b025e 0x2c31c848f08de 0x11267858bf48467 0x48c68685ff0161))) (q (q (w 0x2c422e800c8163 0x2ea235c2631a1a 0x2ee12a824901aa 0x24c0e285251d81) (w 0x2c09180d508ba 0x11442dd83f28963 0x8941a344b589f2 0x1ec6fe827c8b77)) (q (w 0x11aa2eec00b00ee 0x8640c6446b8246 0x170c32887150f36 0x33e20c6c33f09fe) (w 0x86627f844f0b7e 0x1d8c3cd8c1512f9 0x17e40b245c38e96 0x23042d486430ea2)))) (q (q (q (w 0x320b2c00b13ea 0x17842fc85d3083a 0xa1c291441d8bd2 0x17d22fec00b1c92) (w 0x17fe19f84f90c32 0x2e0c70f873d1579 0x27544a7837716d2 0x1d5437c86df0cf6)) (q (w 0x18661358be10eae 0x1174284ce770a11 0x27b43c085d30bc6 0x23042d48165049a) (w 0x101c20884150c32 0x8642ff8d5f027a 0x2344077862b1196 0x17f446f833f1122))) (q (q (w 0x3614508413d897e 0x113c0c687370a6e 0xcfc6af84d109fe 0x1e046158508831b) (w 0x1044228841593da 0x4f42ff818d080e 0x224446880ef0c56 0x4f625f85fd11be)) (q (w 0x7e1dd8425003d 0x365406a81f11ce5 0x142600588d106ea 0xbf46c28d95029d) (w 0x53e465819d0a12 0x1be44cb870b003e 0x1bfc3a5873f0e86 0x1ccc39b87050a6e))))) (q (q (q (q (w 0x357c26884ff089e 0x219a00fc89111a2 0xddc64d82fd05e6 0x1e6437c894f06ea) (w 0x142627c89830f36 0x1c8413184b101e1 0x39dc22b8c1081e3 0x13e407886198f6a)) (q (w 0x18962fe88df0952 0x1d1412781491181 0x1c1c386874f132e 0xd2402c812f0e12) (w 0x3c45cd87810f6a 0x234431589ed0e42 0x17f446f846f1122 0x52610e8c3280b3))) (q (q (w 0x114402c84151195 0x189400f84070822 0x3bc315813d10be 0x7e25f85fd11be) (w 0x36544b48d851b41 0x1be410c85bf0682 0x1cfc494874b0cf6 0x53c22784ff0a6e)) (q (w 0x14dc372874b0df2 0x113c39887370e0a 0x357c268885f09fe 0x16644888d1031a) (w 0x15a4379870b07c9 0x4f619f89bd06ea 0x29b42ae80311769 0x4f447285f9093a)))) (q (q (q (w 0x178c22e83fb1cee 0x5942d4824d0ba6 0x11bc46585851182 0x2e6c13585fd11be) (w 0x3ca09ec9ed0f02 0x30ac5ca8e7702fe 0xcfc4f68781027a 0x178a09ec5fd11be)) (q (w 0x1e0424e85d30872 0x9344f680d51736 0x161446081650b52 0x27b43c0414f88de) (w 0x53c465819d172a 0x1044228813d10be 0x4f625f801f080e 0x18044e283f5029d))) (q (q (w 0x654284833717d2 0x23040b285a9042e 0x17f446f88d10b0a 0x17e4612414f8952) (w 0x39cc09781df0696 0xe8457588c10e42 0x2e543c085af09e2 0x217c0a788cb033a)) (q (w 0x4f402c84a90bfe 0x12fc2fe88df003e 0x287c00580ef0c56 0x1c2200fca1f1b3a) (w 0x20ac1f1862d0e26 0x112446085490b0a 0xe94215844f0776 0x19bc5fa871708da))))))) (q (q (q (q (q (q (w 0x18e406080c7138e 0x122c42f826b182e 0x1304263889111a2 0x237426588cb0fae) (w 0x307202cc4bf003e 0xf94388813d8d26 0x39dc22b8bf5074a 0x1a7408f81230f6a)) (q (w 0xda406a8e9f076e 0x16446f846f0a4e 0x237426588df0fae 0x1e8202cc4bf003e) (w 0x2ac0a581cb02fe 0x212406c40ab84d6 0x3a8c22783bd074a 0x1adc4b9866d0276))) (q (q (w 0xcf419c8de1181e 0x31c06080ab066e 0x23441b7885f059a 0x7c410188dd1122) (w 0x288420784bd03de 0x237c02c85c90a4e 0x237426084c7097e 0x230202cc00b003e)) (q (w 0x3c430c85850892 0x232c27a85250a3e 0x19a431a89c68157 0x31c06086f30e2e) (w 0x53e19b8c1f0432 0x271c075803507b1 0x31c06087170b3a 0x184c18082191452)))) (q (q (q (w 0x1d145d783ec831b 0x1c1c38686f91252 0x2fd41d283e50e22 0x115c0c6833b0682) (w 0x48c25e87b51cee 0x53c090811f01be 0x2ac24e83b70d3a 0x232c205885f01aa)) (q (w 0x184c237889111a2 0x10645fa40ab8016 0x4865cd85b30bd2 0x58c1c9802b17e9) (w 0x9640908911025e 0x67439080d51ce6 0x11bc055840b10be 0x12fc02c802b8016))) (q (q (w 0x132c3eb84c1098e 0x7e50f801f11ba 0xfa41f285850755 0x2c293835080b3) (w 0x35141d087808157 0xffc0a689428243 0xce43a587630f1e 0x61c3d08441067a)) (q (w 0x230409088cb0b12 0x18e4055885f05ce 0xb44031846f0602 0x2ae468889106de) (w 0x1c020a7c669155d 0xde40df8eb1047a 0x53c37987431802 0x234418080ab11be))))) (q (q (q (q (w 0x1822055c7d71122 0x139c55741638362 0x130463480aa831b 0x12fc00f84cb098e) (w 0x80e2928ce68157 0x1f4230816d1755 0x23042c586190246 0xb3600589ed0242)) (q (w 0xb9e2c581211181 0x232c3eb82cd1735 0x7c05588dd09ea 0x2c724434b897e) (w 0x30ac166800c86a3 0xb364f682e70c32 0x357c20384110829 0xb3427c852d09fe))) (q (q (w 0x27b4173835111be 0x7c25f88cb0696 0x2ac46e889111a2 0x5ec31442cd8fae) (w 0x5b410189f50ea2 0x1f42d784610852 0x14945cd8123078e 0x237425f84f50c32)) (q (w 0x7c2c487d70156 0x39220bdc00b059a 0x2c05588dd097e 0x112c020806a85cf) (w 0x26422e85d30162 0x2eac224824f04a6 0x217a020c00b13da 0x23045e381531016)))) (q (q (q (w 0x2eac02083a503be 0x1864020c00b17ea 0x18c3eb88dd097e 0x2ac166817b0b12) (w 0x1043da4099803e 0x13fc6af84110506 0xb9c46f809909f2 0x12fc031858902f6)) (q (w 0x237444888d1003e 0x31416687d70156 0x29b40ba855c803f 0x1062d48c9f0bf2) (w 0x22ba00fca1f003d 0x3c11540998a8a 0x2a45e3400f8002 0x2c09184750a3e))) (q (q (w 0x3422f85148153 0x28d2009c0130112 0x7c45a849f08de 0x194097401f98d6) (w 0x145c3ca800c8113 0x20e400640ab824e 0x183a0bac37f0ff6 0x16a420e417b8592)) (q (w 0x61c3b7422b993e 0xeec1e188428507 0xb9e2508660859b 0x367400f842f10e9) (w 0x187c115434b943e 0x941d5422b993e 0x28cc3c3811a804b 0x2c09280cd01ba)))))) (q (q (q (q (q (w 0xe34555892c819b 0x2c0928e8d0706 0x24040fd8e068237 0x1a2c344898b120a) (w 0x184c0608ea301b2 0x177c42f837f84d6 0x21d427f8c4b024a 0x131c44888d1003e)) (q (w 0xe4e26587d70982 0xef6227893f15dd 0x1ada1bfc37f0e2d 0x7ec1cc80c101f6) (w 0x19ec48289290842 0x1d2c3a0873f0d26 0x184c1bf844f0a6e 0x19c0ff43c384d6))) (q (q (w 0x2c0928efb00ee 0x28cc07b80fe83ff 0xf8e005812501ba 0xf0e44888d10785) (w 0x2b621f6c1250bbd 0x217a1fdc7b51cee 0x237445a83c307da 0x21d40e9839303a6)) (q (w 0x1f5c26084c7003e 0xe4e45a88dd0996 0x93c09780351de9 0x334468889107e6) (w 0x3a7c1db8a7a8787 0x18c2c5837f10be 0x2304237889111a2 0x13d429684ff0786)))) (q (q (q (w 0x131c00f8875097e 0xf0e26587d70982 0x1bec06383431899 0x61c1418d4713a6) (w 0x2442141c26b0c26 0xffe23781210a3e 0x2ba208ce511d3d 0x2c092846100fa)) (q (w 0x10445cd8619015f 0x1624141885f06aa 0x234401a83ff1196 0x2ed4092846f1122) (w 0x80c5fa4283849e 0x93c141812f019a 0xdfc2278c34849f 0x1e02141c89111a2))) (q (q (w 0x47c07084430c82 0xd5406a8e9f1d7a 0x494237828310be 0x217c1aa84108507) (w 0x4bc48888cb00ba 0x4942378283176a 0x1f5c1e1824f1182 0x21d426384c10996)) (q (w 0x1b202ec4bf003e 0xc8c0bb803306d6 0x2041d7810b15da 0x1ed2019c00b024a) (w 0xcc09780af192a 0xf0c127805d1736 0x237426587d70726 0x22d400f88750696))))) (q (q (q (q (w 0x121a019ca1f097e 0x33407f8b9b0846 0x12fc092803301ba 0x132c3eb801f10ea) (w 0x22d41a588dd08de 0x6d473b4033943e 0x3a143eb405d809e 0x22d41a588dd0996)) (q (w 0x7c43a803311be 0x217a019c00b143e 0x292040c1eb0136 0xca04dc50b0a22) (w 0x7e00f88750e32 0x29600582bd141d 0xcc00f84a30025 0x2ec1f64013897e))) (q (q (w 0xf8c097401f857a 0x2ee0ff8033976a 0x33627684db0019 0xc2435b40bb8176) (w 0x114462540dd85f2 0x271c06e89df13c2 0x184c1358d47182e 0x14e409e874a81bb)) (q (w 0x147405d40ff88ae 0x232c07f87b51856 0x2244468801301ba 0x3040058e8511be) (w 0x372c46e88b5018e 0x7c42f40bb9b3a 0x2eaa00fcd9d0176 0x1ed427c84511d8a)))) (q (q (q (w 0x354429985391dc2 0x2ee005889111a2 0x2ec3a586df1cd5 0x13bc1f582fd05e6) (w 0x9ac009859911ba 0x42e27785fc8177 0x1d2c29983ef0a71 0x1a4434989050dee)) (q (w 0x1774614413d8d16 0x64033800d176a 0x98c31c81230162 0x14e43da84f5089a) (w 0x5de0098d510a66 0x2eec2938c0f1195 0x18cc19b833d0c22 0x24146958c1f0e46))) (q (q (w 0x1d2c3a086f90dbe 0xc0406380c102ee 0x2ec46f810b11ba 0x21d444888d10026) (w 0x3c205dc26b116a 0x3fc3da41b593da 0x3c20dac85f036a 0x115c01587b509b6)) (q (w 0x277c4f084f908a2 0x6d446e83010c26 0x217c45a88750026 0x335c5d1402b8176) (w 0x241460f83790e46 0x5dc3a587410df2 0x237418088d10026 0x2c42f88df002a)))))))) (q (q (q (q (q (q (w 0x2ec45a88750056 0x2ba00ac01f1b3a 0x4bc2088b9b09da 0x12c406a8355078e) (w 0x7e092846f0e42 0xffc1e384db0065 0x1a9a015cc2b0242 0x1ff435b8ab70842)) (q (w 0x2702019c0c1018e 0xcc0ed82f9048e 0x6446a589c70d86 0x232c01588c10b16) (w 0x3fc06e87e10f6a 0x2244468801304d6 0x184c03180c1018e 0x3a1446f8c0d11ba))) (q (q (w 0x3142015c00b10ea 0x7c3da40338026 0xac42f803308ae 0x12d200fc8b510ea) (w 0x1d0c29985391dc2 0x42c46f814f0de6 0xae44888d10026 0x2aba019c5710019)) (q (w 0xac46e80af827a 0x367400f88910026 0xad2009c015116a 0x1a7474f86030086) (w 0x7e00581ee802b 0x26da015c00b1259 0x2c51240438016 0x37600589f48177)))) (q (q (q (w 0x1ea2078c00b0659 0x2c576410b8016 0x5de0058802829f 0x2c3a0c8c00b06c1) (w 0x2c5ae41b58016 0x7ae005846483b7 0x2d920f7c00b16d9 0x2c41e424f8016)) (q (w 0xad60058ae68507 0x15e2179c00b0a75 0x2c2da42f98016 0xcb6005888e85fb) (w 0xd321a5c00b185d 0x2c70a434d8016 0xdae005864e86c3 0x33da1bfc00b1491))) (q (q (w 0x2c73643938016 0xf0e0058b34875f 0x39e21e3c00b1d71 0x2c5d543e38016) (w 0xfb60058c0c87d7 0xd5a1f7c00b0d45 0x2c19843578016 0xffe00586ce8663)) (q (w 0x39d2208c00b1bf9 0x2c58c44158016 0x10760058c3a8833 0x3a32210c00b1da1) (w 0x2c37344238016 0x3de00580f68853 0x10b21c1c00b0705 0x2c163442d8016))))) (q (q (q (q (w 0x10be0058554858f 0x1ec221cc00b0d99 0x2c01344418016 0x110e0058ece804f) (w 0x395204bc00b012d 0x2c13e444b8016 0x1196005867884fb 0x12f20e4c00b0391)) (q (w 0x2c376446d8016 0xf9e00583e688eb 0xaaa20dc00b0835 0x2c28642ab8016) (w 0x12a600587388947 0x21d2005c00b0631 0x108c6ce43198e32 0x26c0ba42cf859e))) (q (q (w 0x4a0bac49f09c2 0x47a009cd9d12f6 0xac1c544b5802a 0x956021812504aa) (w 0x12d2185c30b063d 0x11f40dd44b581aa 0x137c006447d8306 0x21ba04dc5110136)) (q (w 0x4a25ec001028a 0x197c08b4013943e 0x97c1e144d18396 0x3b92054c51f0152) (w 0x75446640998132 0x37c00f41d590b2 0x23bc6ac834689b7 0x15821a3c5011252)))) (q (q (q (w 0x210a05dc0bb02e2 0x2eea0b8c76d16de 0x7ec063856b04de 0x184c135829f0732) (w 0x136a137cc8f120a 0x38cc4498447011e 0x117404981c5180e 0x38cc07b8a68811f)) (q (w 0x640ff83870f02 0x12241d28a5f057a 0x217c390808f019a 0x16f419b826504de) (w 0x109c64788ef0f6a 0x1cfc3cc81251936 0x1f5c36f867b0e1a 0x1c9c39588fb0e5a))) (q (q (w 0x129c33a87e90e5e 0x2344448852b09fa 0x397446e861310ea 0x23e00988a71196) (w 0x3de1fa845b1da9 0x161436f81571775 0x230439783430a92 0x13d42b286750bea)) (q (w 0x2344448849b1daa 0x393c3098d4704d6 0x3040638013114e 0x29a401786ea82af) (w 0x117c71c87810626 0x138c07b8157005f 0x7fc231815683ff 0x23744658d9d09c6)))))) (q (q (q (q (q (w 0x152456e415791be 0x13d432488c1148a 0x138c1df85411daa 0x7fe46585890fae) (w 0x10a41c68323005e 0x138c07b8013114e 0xc8c0ff402f8fae 0xbc1328463070a)) (q (w 0xd5406287d7014a 0x22d4499815710be 0x229c72e8875011e 0x23da017c8df0026) (w 0x1746fb808f89ea 0x18e45df8781029e 0x393c0e980c50fae 0x328400988a7077e))) (q (q (w 0x16cc68a830a814b 0x196c20c861104ba 0xefc265804509ea 0x1e041ae8013114e) (w 0x15320abcca10106 0x7fe6508dbd08be 0x1f5c1a5805d011d 0x1e040ff88b502ae)) (q (w 0x3284052885f0106 0xefc72e88dd005e 0x4c43a88a71196 0x30744738c9a805f) (w 0x389c0d98c8e80bb 0xd41e087991462 0x12344e387730e5a 0x1b240fd86b70d7a)))) (q (q (q (w 0x31c060835b0f0a 0x13f474783450686 0x23e13585670c26 0x165c1968393177d) (w 0x3143eb808f11be 0x2374468889110be 0x23e00988a7039e 0x175c3528067025d)) (q (w 0x2abc13282bd033a 0x1ed4063835b0d12 0x1fa43eb872100ba 0x224446f861309fa) (w 0x229c0e788dd0ace 0x21d4017808f0026 0xbc43a808f06ae 0x74c0b5811a811f))) (q (q (w 0x33841898780814b 0x46e27180f70b72 0xe0c2f48213020d 0x38e428783a108be) (w 0x108c27180a50236 0x229c0e780c50fae 0x29616781d30026 0x4c0d184e30851)) (q (w 0x22d449980a51b3a 0xbe43a802f011e 0x1c343a5840d0e35 0x1a3c349890511f6) (w 0x23e2c4868b0d12 0x24a43fc84270809 0x399a052c6891db2 0x1fec2f085e90fe6))))) (q (q (q (w 0x55e6e78d7a8237 0x8bc0e38dbb14d9 0x65404a82350566 0x594719812f06ca) (w 0x13bc777854f156a 0x34347748d0e82cb 0x113421e80b10166 0x15241fd85950246)) (q (w 0x22440b288c10b0a 0x217c77788a7077e 0x18841af81408167 0x2cc126846d01ba) (w 0x229c17584fd10be 0xa1c71e84428167 0x237427780b311be 0x1db426388428167))) (q (q (w 0x184c27e8c23077a 0x8c464640dd8602 0xefc23c830104d6 0x234400988a70283) (w 0x596465802f1122 0xecc08a8e330021 0x1e042e78a970536 0x1c841b486390ce6)) (q (w 0x13c2358e768023 0x230427a8010822b 0xefc44884af11ee 0x237c31c8115114e) (w 0xbc00984a70166 0x4645a80c50fae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,136901613223976),(2,4685968444013859799102),(3,4686036004053637832752),(4,139104932773974),(5,1148543813490352180),(6,14631420108),(7,9187446923794593243177),(8,74961665781680038664904744),(9,1761333),(10,569519521387219274612482367529),(11,15369609380),(12,7563885732482689441832),(14,2293765),(15,12483674284),(16,8449478081654073696308),(17,1026874047126208553),(18,1459221259950268453),(19,7674764375102713897012),(21,12953575596),(23,16643522613),(25,1031444175865364637),(27,14352044306644888641580),(28,17047003262),(29,1265580220942393389),(32,9335083946569523175465),(33,106115221553309),(34,436900847076171846),(35,4645221509601186605065140856848424),(36,896320791733747847),(41,463922444504473607),(42,1139536065151549495),(43,8449401510561984184360),(44,812186592562987854237473505284),(45,136901815623732),(46,6510329873),(50,79723788034088),(51,79723788017704),(53,75325540171817),(54,9664798761),(55,13208364209366676987945),(57,8458074321168365905515481684746257),(60,941305654743326790),(64,139104865755329),(65,17114554551),(68,657605269384101928),(69,1216014784571498502),(71,382498152081285418310598419891666681241641),(75,869299194170900625),(76,1139537156407820341),(77,1031448024693031127),(82,5699671573178793311365848164302914),(84,69521315270119998065131665),(85,9408852909568586104989),(87,37782510945674915326894121),(88,8043717261627418091656),(89,5030572436485909734942465539448872),(90,20771337609746078290117425764189569077),(91,1491011),(92,1031422182813835316),(93,5172635964050239243609072835403817),(94,35891691449867002311711871454400651305),(102,14832746653),(109,95118829191208),(110,21104029996760417688580347567526125621),(115,76169411036720840517574803),(116,120410953105555),(117,129756265242800),(118,16711606312),(120,103915527053364),(121,34088551759880),(122,7674683292164526555269),(123,1117016417411653789),(125,218271849136146),(126,846779545021554828),(127,6510313489),(129,1042376948950079858803695026217),(130,16980295766),(132,68723839295543),(133,106115557081140),(134,17114603735),(136,846777896962129972),(137,563003286044237884),(138,1117012564891729929),(139,828759099466383400),(141,1139547061006041264),(142,5030594717594445920247897218326673),(144,1117019716550607063),(151,9798992004),(156,2576128490155799620174094440783916),(157,16846127300),(158,84931650950845872730546229),(159,103365100068916),(160,2535563674878206218888141754261557),(161,1950198841283141687),(162,16711688232),(163,123709756735648),(164,4095636594410358448172),(167,106115557081245),(168,139101174472756),(171,980554901198310718408059707458),(172,107598382910851810972770309),(173,106115556941876),(174,1315079681447624741),(175,51177306242105847302383458256748167174),(176,101167016476724),(177,1121501872545767465),(178,9150620957200219562037),(179,90718635196456),(180,125905154768936),(181,127008962027560),(182,936844940499099788),(183,125905692565556),(184,262472608248019530693816631349),(185,125905155432500),(186,139103590686935),(187,106115154313268),(188,1026915284114505769),(189,136903694753832),(190,16710533160),(198,20771337619650504413222375408437370916),(199,10846928735012546469894),(200,140200551833772),(201,468427693399597064),(202,100617059360808),(203,96218475716648),(204,9408879935013968576552),(205,100616522227752),(206,127005875298344),(207,127004801294376),(210,127008761045127),(211,1878069768050090020),(212,819750800901324841),(213,828757449729155124),(214,1035923583015108649),(215,1035927981531652230),(216,864792845494951977),(218,106115490054289),(219,981903479848280197),(220,16711606324),(222,990899682510405684),(223,122113314269300151913193513),(224,218271849136157),(225,119687567306504960343580738),(226,7674624745370176069774),(228,472950223541218124266982146088),(229,828759099600830504),(230,1116998273120780329),(231,139103723774005),(232,828759099600601128),(233,12953460776),(234,623991299749646355789112582185),(235,136903693598760),(237,139101174472878),(238,9298230995219213844621),(241,2150185509078721655943252760641540),(242,136354408931537),(244,292768064666525749),(245,139100905914420),(246,140204511600823),(247,140202632134828),(252,127008962355252),(254,2251609936497299083896645445173292),(256,3210048756537667059767),(257,125909048418501),(258,1139511322648936488),(259,140203236532439),(260,188022998655063),(264,127008962437172),(265,138554371768461),(268,572013784035090494),(269,15237582629114357489719),(271,767560909431251638797832962092),(273,1585335794821365789),(276,136904097587406),(277,1139536614571507887),(281,77077470609135694175674420),(287,4685909891719199424567),(292,106114751782952),(293,14093884498192558989367),(294,11879702568),(295,140202632265900),(298,869298094524833832),(299,7674624743720103247912),(300,11879686184),(301,101166076813364),(304,2398355982998930055209),(305,11879456808),(307,140202832945215),(310,21104029996760417799292325662235729961),(311,312071342385323126707654819385079178748927259684806702),(313,136902151184436),(314,12282388532),(315,12550823988),(316,12013690932),(317,982999348172499781776480477213),(318,67102393526067036201074820),(319,136901614297140),(320,623988277804234894565610455093),(321,1148539963723669556),(322,8301741978034784763944),(323,17114833101),(324,76473265994285508910686260),(325,3837386685926659776550),(326,106115557187636),(327,103366442500148),(328,106115557072948),(329,103366039732276),(330,103366442385460),(332,465557787682870943439676275870065471315972),(333,16846094532),(337,31133049903833238445899823),(338,6247229765882061438279230744231942),(339,4685968444013389815863),(340,138555176222816),(341,1148557009174061108),(343,1031425482018947112),(346,140202632290476),(347,106115288719412),(348,101717106917416),(349,106115287646248),(351,8301741978034516303912),(352,136901614297128),(353,102815344336948),(354,9150584977888808321156),(355,1148554807130456116),(356,136902151184424),(357,63473212974262819592171896764212158508),(358,32040334654432609967816757),(360,1116998273119723561),(361,1416267478904474746426018125508525269551751176),(362,140202162569366),(364,8782597832631763190720330461446172),(365,75564984988835240177492022),(366,1022631564349997865390546788393),(367,53332421566493),(368,16710983776),(369,139100906020916),(370,38388006922689403123310633),(371,136904231805024),(372,218271849136181),(373,4685936918815998222391),(374,124258908332187),(375,14161658060),(377,828760199649271860),(380,1148524020200898612),(382,1148557006153965620),(383,4612172442925433061431),(391,307041168527758110209454997532),(392,9298023808194401632309),(395,139100905775156),(396,136354543099968),(397,1139536611752910900),(398,846777897297674292),(399,4612235510913610252317),(400,120409141018781),(403,14698610845),(404,1121499673590530100),(405,101167351906356),(408,13960208573),(409,136901479923764),(410,1010196854899879905402200621122),(419,68623971457932995414067006956781355052),(420,999917328870793351),(422,106115691372716),(423,1148524020133707828),(424,140204712902876),(425,2924897),(432,12819292332),(433,193520556818511),(437,1148513574035103796),(438,38387195225429858555772988),(441,15101255840),(445,869299743725330484),(447,67102135280663800793243798),(448,101167016550452),(450,106115624304785),(452,7121298999746991915048),(456,127008761323727),(459,8191223667918795579534),(460,1720444882952609847),(461,8302025731200729169972),(462,1139516820946296884),(463,4685791280266009736590368900677687),(464,127008962724045),(465,8191345281055680061594),(469,1459221259950268420),(471,139102986289309),(472,9298194941127789568041),(474,125358017388676),(478,4686022490508124471375),(481,8191178622027387027601),(483,1148557005885464733),(485,13134644787616005505101),(486,8523409190731657134287),(487,9408879931164336685096),(490,126458200178887),(491,3579082717203525869585),(492,126457663250566),(493,126458200121478),(494,1148544913673674942),(495,589390163151691444905570710102038645342226),(497,139104999555229),(499,869298644212678696),(501,1139531663682019473),(502,16980123805),(503,139102986289204),(505,15053020595190753755202),(507,876646),(508,1139537714687459534),(510,4021840609816753848364),(511,1121502422369681460),(512,227056064061522),(513,38387896246749454301323311),(514,33551455035463848864268334),(517,572025876515315765),(519,1148544913472086056),(520,17114325164),(521,53337808889592262986432818020983676969),(522,139103590424753),(523,15385147562957692182545),(524,140202632208556),(525,56221839806624734437081128),(526,9408970011955728621740),(527,9298167939327409668252),(528,12483698833),(529,12953518237),(530,108203546796935026236317766),(532,120959232516253),(534,17114521772),(535,106115221299252),(537,34897343597550057887119129673395410492580658888748),(538,139103120875677),(540,123708011642932),(541,32946918338680239438708780),(542,1116972981668618280),(543,9408965495159814340742),(544,1148557009174233277),(547,932349587209011350),(548,1031445275578392782),(549,17114456236),(554,76169411045734638318485556),(556,262472305868950137102397882384),(562,65289927187904619238015108),(565,981871040161447976),(566,12483698728),(568,125907236134964),(570,56221839806623085169639464),(571,1031425481684066356),(572,563003285842878534),(573,435582533303392589543607963695422059651101),(574,7748766923128263027132948168384520),(575,115464222261430136812830767),(576,1117010918040322100),(578,84628718488134521172017170),(583,118208037281844),(586,77078245444445487419154622),(587,123709958054086),(588,1013430327178879126),(593,140203236532264),(596,1148557008570081332),(598,139101174423604),(599,38085775467805539186524168),(600,968387731620339857),(601,140204712501300),(602,69521425950588290358050857),(604,77077507516135194125549774),(605,15089999660526313381934),(606,136896043286568),(610,1416267479735343670697610428981491993435193373),(616,69520023849412203543560232),(618,1333122118241820708),(619,269902968788186869195566759985),(620,139103053660364),(622,1148544910853832744),(626,15503982688),(627,382498151756754483437246281128715907047460),(633,1117016417613045964),(642,2535563672762512274618839613325341),(643,17614218290707897049534109230584750124),(649,1148541614467678398),(657,1148554259388358860),(663,869298094457880628),(664,103374595630360214433882167),(666,106115154288692),(670,176478126571537),(680,63145470000283397004500115044417675293),(683,68916446482411162749247630),(684,1121500773101920308),(687,140201558638782),(689,1062975421308510260),(695,38388006954236044213231703),(697,1031448572635545640),(698,1121514516997251124),(699,4686035995257544867895),(705,108313439338637),(710,9408879935012694573097),(712,3948067158065498464297),(713,1711473419906539573),(715,1148544913942167745),(717,1616849446199934984),(722,14362132566),(723,1639378441399271468),(731,140202833707198),(733,33551602492314600683782188),(736,14093884498193162969135),(737,15938558894019246301263),(738,1648378493358686254),(739,1648386740299874350),(746,84672462872628),(748,140204511453359),(749,628945781760990156851004973196),(758,4612122919273859915805),(763,16711950551),(770,9408843866630572310661),(773,136903694753844),(774,139102919041076),(778,16979828788),(780,74961518351852532736467038),(791,129756131008688),(796,17114554525),(797,8265010607926125445172),(798,1139516819603095592),(799,1139548160517480500),(802,1000352270494192435406595129361),(804,15369773261),(806,127008761045032),(809,923341288442667153),(810,103366442246196),(814,1148556456263385142),(817,8522967772538977574967),(818,1711436584387829820),(819,119697677108564913964982318),(820,3449113),(821,1751958533056086060),(822,1823994134176776196),(823,1842008532686258180),(824,8449626711987856973876),(825,125908578574493),(827,125908578656389),(829,3547445),(830,14648255082228632535049),(832,3318031),(833,3481873),(834,2695441),(838,2629913),(840,3514649),(841,3547417),(842,1148557008301383732),(843,1148548762098712766),(848,3252519),(853,66497856856305024539598900),(854,3481897),(856,3547433),(857,136901412257846),(858,14352044320389790793794),(859,1783483730447679532),(860,7261414630130764430353781572075586),(861,1819512527466643500),(862,1842030525603495980),(863,14794766178158820032578),(867,125358822801540),(869,125906430500916),(872,1017933926738911284),(873,6457112606110146134056),(874,1148524020133584948),(875,125909249400884),(876,4685909891719199383605),(879,3547447),(880,14942340130748496445506),(881,1116978477883990077),(884,31434469665959508711882760),(885,137453853434013),(892,3547457),(893,11363757329598632009769),(896,551315923019910383822771350907974771392556),(901,3449161),(902,3481929),(903,7896071240446439505981),(906,4685968442362645954608),(907,14610298737421724516418),(910,1013432526202044576),(911,123710025171104),(912,12282208403),(914,31133566489221897969254408),(916,9408852906269715611783),(918,3514711),(922,963850593599782998),(925,140203706294465),(926,19949084011750379718066185),(931,235851754471441),(935,3416421),(940,1071983720074371111),(942,314473646274736963220564008998),(943,3481959),(948,314473646274736963220765335593),(950,6308945927),(956,20937876497285489741964483696322510914),(957,15101255863),(958,1265581320588238903),(959,16980386007),(960,136354073264332),(961,1121513967912140853),(965,125358822285444),(968,21103644608692004916113431088352010269),(969,122105418783589787157012497),(970,123709957972125),(971,13134550210374361554989),(975,4686035996358532907063),(977,292768064330965021),(988,14362001472),(990,125354795368501),(991,125359426822244),(995,140204712960220),(996,9408969986663806894132),(1002,1788082988123496477),(1006,1896233700610613277),(1009,103367843550001706660716583),(1010,139103322087600),(1014,1842126183652040745),(1016,140202632265903),(1019,15053034108739421585474),(1020,1860056472475148375),(1023,1148556458747240655),(1028,35738288988177),(1039,16711688244),(1049,1013431976446140573),(1053,968389382498730167),(1055,58488547095799759462933123253595029532),(1057,32039854985043497655377926),(1064,139104060145821),(1070,2535563670948496279326200072478766),(1075,32038674262801896899411984),(1081,15237479035876493942822),(1086,1148544913740849359),(1090,15302590611),(1092,1860056471401144375),(1097,136349240836228),(1099,3837359667078345818120),(1101,140204712902846),(1106,2150190453584401461496005454520324),(1113,3579091739246523285552),(1124,119688342114800850189107244),(1129,4686035996358532931639),(1131,11363649245956354228265),(1133,123709555318944),(1143,1720444885033271358),(1147,51682885550088),(1149,3383639),(1152,3383607),(1154,3416445),(1156,1589839396126687324),(1157,4612235516962065334364),(1158,4612235513113774637133),(1160,1040453574143393927),(1161,468430991934283783),(1164,12101532540046865457160),(1165,51682885648401),(1166,1589840493758890039),(1167,1544804497485185079),(1170,170428463505461),(1172,3383679),(1176,140204712886460),(1178,4612235513111626752041),(1182,4686022494356415168604),(1187,140204511518913),(1188,21104029996757999467943174895263260718),(1190,1148519072331612310),(1191,3514721),(1192,4612122911576070422557),(1193,123709958054038),(1197,14497120403),(1200,311992929939422362203222278210),(1203,1860020734655873062),(1205,139103590645948),(1206,139104060145843),(1209,262470492037476332793191841836),(1211,140204713115831),(1213,15101255837),(1214,108211847831768195333365839),(1215,13134550210371207331845),(1217,1720444883154198590),(1218,139102718148765),(1219,1540300898059345990),(1221,3416373),(1222,139101979771037),(1226,127001042673703),(1227,3383655),(1230,139104194699472),(1231,140203236565127),(1234,188025011920983),(1240,3121509),(1244,11437553318590417354790),(1247,4612235510912603635741),(1249,2629929),(1251,1787965337157812228),(1254,3837359667078345834504),(1255,3837359668177857462280),(1256,140204713033950),(1263,4612235510914550038588),(1264,4612235510914415722556),(1265,1387141674270367780),(1270,139102919516317),(1272,1441221704109449264),(1275,222655534047238),(1276,4686022487209388245054),(1279,2810167),(1283,3579091739247999860806),(1285,1711437685778513980),(1289,3579091739246523301948),(1290,125909249663172),(1293,15973613741),(1295,2040023),(1296,140203706269883),(1300,4612235516959917588540),(1304,3468379737511575330854),(1305,990895282853224595),(1306,14497235037),(1310,105563585773621),(1311,16711688375),(1314,1135037963283333292),(1317,18790817809),(1321,140204444491933),(1326,126035128867289459990233148),(1327,1477237308465381417),(1330,125909249327237),(1332,120407261945996),(1334,139103590695076),(1335,1387177408666705956),(1341,57179973926920),(1347,17114808495),(1350,4685896368825353822246),(1351,139103590383803),(1352,3375112),(1356,140203706245310),(1357,1441220604597878813),(1362,8781681617762845589669),(1363,7424248318089640411994315257593902),(1364,35738154827784),(1366,436900846740570182),(1367,2293801),(1373,137454121574547),(1374,12987985065750416695304),(1375,1441187618913329169),(1377,2040033),(1378,139654687866976),(1381,1441220604597764125),(1383,16711868600),(1384,1333122667527872550),(1385,15237506058024617959494),(1389,936844940499099784),(1390,72237155108666068773298246),(1391,16711950520),(1394,435607954788752551008192305154008006410244),(1397,1117010917370028164),(1400,9150598491437006422173),(1403,1008906931979452512),(1404,314470321470415540720478142508),(1405,1540300898462031959),(1406,1071983720276615343),(1407,89464348029149190027550728),(1408,139104060375197),(1410,1013431976446255264),(1430,140204511650014),(1433,1130533264211607716),(1435,7674714826158011121799),(1436,269902968640626434001976442908),(1437,1135012671898640540),(1439,1076461478293684399),(1444,126457864577158),(1447,1612345298226176038),(1448,8781650092566125265041),(1450,1477237859160735749),(1455,1135030266232430748),(1456,1720444885033402430),(1459,9298194926832661831741),(1463,6510272591),(1471,4686035998008270356542),(1472,1585336894333083677),(1473,170428463505427),(1474,106115690905654),(1478,140202833838225),(1479,53332153065480),(1481,16710893635),(1483,3547177),(1485,136354408882380),(1486,572013784035156009),(1488,14094708658021262041135),(1490,1148524020469465248),(1494,8412706204990915739805),(1495,1441220604597739537),(1496,11806479192864413949969),(1498,136353871487108),(1499,1720444884831576111),(1500,1720444882952527919),(1502,18790817799),(1504,980554901272097694702830632989),(1506,1148536114761842854),(1509,11252991316006586122306),(1510,170427993694255),(1513,14020088501504192159789),(1517,13208337187768711766095),(1521,4686022494354267406391),(1524,968378385771675814),(1525,15839395889),(1530,14765711556),(1532,1477237857751449641),(1533,1860038328989442086),(1536,1441221708136063035),(1537,4686035998007800373303),(1538,108312969494662),(1539,7674638256168252850309),(1540,188023401275411),(1543,1148555359436914878),(1547,56628540227591),(1548,14093884496543492988990),(1550,2293777),(1551,1441220604597878837),(1553,4686035998008136097852),(1555,1612349146651205719),(1556,932341890627543180),(1561,4095636594410358423596),(1562,53332622835753),(1564,4686022485558174400572),(1566,14905446628855839596585),(1567,1477237857751433257),(1569,1026940576305135822),(1570,981902380337037398),(1572,74959341374821065919332360),(1573,119688342092277903713206338),(1577,38387896201692564689477661),(1582,1616826354777866278),(1586,122408425186410819356295234),(1587,571992890495254536),(1588,16711909591),(1590,140202833797270),(1592,468400752277372936),(1595,1585335794821480477),(1600,423386197889835016),(1602,4612122903329531944989),(1604,15436906723),(1605,4685909891719199383600),(1606,562985691710414901),(1607,1720444885033402462),(1611,1747456585514975276),(1613,193520556818449),(1615,139105000005852),(1616,17114456257),(1618,572010484829044744),(1623,4612122919274464075836),(1624,14765744324),(1627,129757876101284),(1633,140204712624285),(1636,139101979672721),(1637,589328980125787105439928926342),(1642,68725987041367),(1648,1013431976714281105),(1649,8301967182757513920662),(1650,14094467165),(1652,17114833071),(1654,140202833731774),(1655,1396185707835744306),(1661,125908847050885),(1662,140203706294462),(1663,17114456254),(1664,1139548160517439645),(1665,11363649245956488470569),(1667,140204712960188),(1670,7563957791726800871560),(1672,14647975838707683139602),(1680,63144333702548070753345090521059696648),(1681,1860038328989499447),(1686,115465033918153988346748983),(1687,4612235510914549817373),(1688,869295895434641574),(1689,2576128491667288936085707345477676),(1690,828762948495523990),(1692,13135149190774271000612),(1694,139103724937380),(1698,127008962699471),(1699,4686022490505305563183),(1701,216058464477190),(1702,15235514564),(1704,193520556802065),(1705,9408974511706863960236),(1706,11437260579115267833860),(1707,193520556818509),(1708,1720444885033271343),(1709,1010265461440143036158426333250),(1714,15385147558008749203492),(1715,130855843766437),(1720,117658213859381),(1721,139104060407987),(1722,100066027552821),(1728,4685896380920317272105),(1729,130857387704455),(1732,9371765713852779126825),(1738,14905541226988472623148),(1739,15237582618667923464254),(1741,1013431975908999325),(1742,16644276277),(1743,1860034479557951543),(1745,13208422760010325221414),(1746,14020088496555651866684),(1749,38387158331941711203704873),(1750,140203236532407),(1751,14020088513049668362285),(1752,6004321182859828938078344638955526),(1754,14093884496544365289527),(1756,14905446623357811671084),(1758,136354543149262),(1759,7121271975400583823510),(1760,402911604467305548626650698080924291088388),(1763,980554901272097694701622673437),(1764,140203236565190),(1767,193522435891277),(1769,140204511649982),(1772,125908847009988),(1775,855785096552431751),(1776,14905446628856175190060),(1777,1148540514217672758),(1778,123709958094993),(1784,106113677393948),(1787,17114579119),(1791,7231862353554427674757),(1793,14905446628856040955950),(1797,13134550211474074664996),(1804,8781690558432586162184),(1807,11363649248705133297709),(1808,869294794445946934),(1814,1013415480079679516),(1817,136351724003460),(1819,127008761045158),(1820,136354543165644),(1821,123709823770784),(1823,1116984526607818884),(1826,172884213794315999365151217887529065201710),(1830,1148554259522642124),(1831,56630687752233),(1836,4685941425714898853967),(1842,1148544363783618662),(1845,1396185707835744309),(1848,139103590645924),(1851,16644177929),(1853,6493961058811382956168),(1857,17114833103),(1859,1139547607807819828),(1863,4686035998007800348727),(1871,999917328870719671),(1872,7674764365205163180177),(1873,218257487446025),(1876,122113314174702019078856733),(1877,8818115691462561349724),(1879,193520556679197),(1880,1441221704109383721),(1881,1071983720075542734),(1882,15839125671),(1883,1441187618577834025),(1889,10920940901734180749329),(1891,470472832268456805746699124823),(1892,1148544913942167758),(1897,1148557008704413871),(1900,1265581320789745743),(1901,14905446628856040898589),(1902,1441187617906696221),(1903,17047494782),(1909,123314344747334449559617602),(1914,224854557499398),(1919,139103053660188),(1920,1441187619047596049),(1925,125908712800453),(1927,32038969482772916761501702),(1928,855784546461073543),(1931,1040435979809603719),(1932,16912449632),(1933,17114554558),(1934,139102650925213),(1939,1724948480633724969),(1942,1445725305884565583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217a0d1c43d08d5 0x11e406e81650022 0x224406287d70166 0xbc45a84a711a2) (w 0x4c45388cb077e 0x2ce26381708023 0x224427e8c230226 0x73c46e830111a2)) (q (w 0x5960178013114e 0x36437084c70279 0x224442f8c8d1bc2 0x15f20d9c02f11a2) (w 0x6cc0ce83690d2e 0x103c510801f03e2 0x237427a84f709f6 0x172400988a7039e))) (q (q (w 0x22440598cae833b 0xc0408988a711a2 0x674059c013005e 0x59446f8639022a) (w 0x4c45381cf11ba 0x22d400880c50fae 0x59622888428023 0x24c20cec3bf1949)) (q (w 0x2e7446f81c7878e 0x217c06287d709de 0x23740e788cb1c9e 0x4445a8013114e) (w 0x29ec296813c83f7 0xefc0ffc063155e 0x4c45388b50b12 0x2244008802f03f6)))) (q (q (q (w 0x1db40b289ce845f 0x162423c8193045e 0x234444888cb077e 0x440318013114e) (w 0x2aa2117c8b503f6 0xbc18081b3047a 0x4c45384fb09ee 0x224c6b38a648367)) (q (w 0x6cc57e8721003e 0x267c7648a210722 0x13d427e88df0b92 0x2f4460822f0a96) (w 0x229c253830111a2 0x18c0fd80c50fae 0xbc00988b50022 0xecc14d40119122))) (q (q (w 0x7ec00880b2817b 0x1e545784011916a 0x138406287d7086a 0x2ce46e84f50022) (w 0x6ce71c84350f01 0xebc07b824d0fca 0x237400884e11b3a 0x192476388c083f7)) (q (w 0xd940d985af1ae6 0x36741d784e101ee 0x7ec1688e4f10be 0x73c27088cb0166) (w 0xbc1b788a711ba 0x2aa059c0110026 0x237c055c4e30c72 0x2cc008885f0816))))) (q (q (q (q (w 0x7dc35e40f7805e 0x30040d9c3790fee 0x1bdc50586310b82 0x1a2434889051252) (w 0xc420e7c6130d16 0x29a41908627041e 0xd9467141fb8dd6 0x300423f81b2841f)) (q (w 0x24a437b8a0b0c62 0x1a2c3448691120a 0x2244309850301b2 0xc0400988a711a2) (w 0x16da0d9c02f0166 0xdfa117c3690f2a 0x118c12b8adb1c66 0x6cc0278e77057e))) (q (q (w 0x13d407b822f11be 0x8c60088d9d024e 0xdbc39081fb0345 0x2ce431841a3805e) (w 0x6ca0fdc6131416 0x3da0d9c23100c6 0x237c6ce80f7845e 0x6ce27a80110366)) (q (w 0x28405384310115 0x1bd44948683191e 0x1aec32282410dde 0x184c61c833b0682) (w 0x68c00c8e388143 0xa0403880a10f6a 0x19fc27186bb03e2 0x31c0608d4b0cda)))) (q (q (q (w 0x1db461c83410676 0x18ac1b788d11122 0x446ce81270602 0x6cc469885f0c26) (w 0x4c453802f0166 0x38cc21e82be80e3 0x146c07b40a18196 0x4403888df0197)) (q (w 0xfc42e240719b3a 0x35942678c8f14be 0x168c494870b0756 0x1bc43798935029a) (w 0x6fc6ca80070dde 0x1dac3818737187a 0x3046a58ef50cda 0x30e41a0833b018e))) (q (q (w 0x1e30983010eda 0x23444488d9d01de 0x442958013114e 0xbc03881b30166) (w 0x237c065801080e3 0xf0a038cd9d00e2 0x11ac12b80a10a1e 0x229c469885f1b3a)) (q (w 0x6cc01780b30026 0x39dc2318063009e 0x366a017c01100e2 0x36740988d0d1c9a) (w 0x118c131802f11be 0x1c40278e7700c6 0x8246ad40118022 0xf2447d874b1dea)))))) (q (q (q (q (q (w 0x23dc34486931db2 0x1a34525402f81b2 0x9240a74071957e 0x76a021c04304aa) (w 0x2861c5838f0492 0x2ce1df8589139d 0x9f2065cc331279 0x33421440f78056)) (q (w 0x2ca0a6cba51942 0xfaa030c06108ae 0x17b4503414f89de 0x1e4c1bc41a38996) (w 0x71a0d9c301183e 0x185c4df41c789de 0x76e37089731bc2 0xaa117c51b045d))) (q (q (w 0xb2405081b5064a 0x2600488a88143 0x14ca104c8fb0411 0x3440974231907e) (w 0x2dbc0b28aac8483 0x2732124c26b182e 0x3baa12ac4c708a2 0x18c05984790fda)) (q (w 0x164c569878484af 0x1e0c434425d8b1e 0x233a140c0110026 0x40c379429b9c9e) (w 0xaf60098d708207 0x16215fc4ff0779 0x115c32286f30e16 0x1dc534846a80b3)))) (q (q (q (w 0x1eb409182cf80ce 0x3a8c01a873500b2 0xfcc38b86fd1dea 0x130416686e10d6a) (w 0xaf43908301098e 0x3040638613057e 0x24140840b10a6 0x228c00880011142)) (q (w 0x121202cc01310f6 0x278409e84f908a2 0xafc060805913be 0x184c18080011142) (w 0x21ec45180090502 0x227202cc0110026 0x4402c813d9586 0x161401240598026))) (q (q (w 0x1c2c4f183e907ca 0x6cc37886f31316 0x62012c30100be 0x3401287ad0246) (w 0xb341f9842b089e 0x18e445184c70982 0x31c33680091ae2 0x305c77a87030182)) (q (w 0x44508ac3113a 0x1824160885304d6 0xa0400880591156 0x6ca012c01310f6) (w 0x14a45a841b38a7a 0xf6c00685cf08ba 0x11ac09180650032 0x19b401281b30f5a))))) (q (q (q (q (w 0x35c406380c10c72 0x2274429826b182e 0x22ac3048ac30582 0x228c43d828100b2) (w 0x4c00480011142 0x21ec13640198022 0x6400088a11146 0xa0400980110012)) (q (w 0x228c43d818c804b 0x2284012815305ca 0x4400480190002 0x58a012c2810026) (w 0xa041b78019052e 0x3c2c6ec40598022 0x20c1b48cff001a 0x227c0a9818c82c7))) (q (q (w 0x16442984bf02c6 0x94455887b1146 0x4400480190502 0x6443d80af0026) (w 0x4c00880090502 0x660098011027a 0x42012c1df09a1 0x4a40504059897a)) (q (w 0x1f3402f8ca48143 0xb2421140af8f3a 0x13f402f802e827b 0x6443588710f4e) (w 0x3b405b80af027a 0x641df80c50022 0x4f405087d8805f 0x184464f886c8143)))) (q (q (q (w 0x8d42de864b184e 0x5fc3af8799066e 0x1cac396891f0122 0x261c0a784ef1462) (w 0x21ac43b87c509fa 0x641df80110142 0xbe062802f04c6 0x3b401781451099)) (q (w 0x42017c0590022 0x33a41f14059828a 0x21e430e8a3d0143 0xbe017805910ee) (w 0x23ec3fc87e317f5 0x2b0c01740af89fa 0x1e64137402f8022 0x1c9c39686c90dbe))) (q (q (w 0x351c4c380af0e5e 0x21c442684fd077e 0x402c886b10de 0x3b405b80190c26) (w 0x1d2a057c02f0022 0x373c27a89e10286 0xfcc12484c708a2 0x4f61df8b6f19aa)) (q (w 0x13c02f846b0f4d 0x305c77a813c8287 0x87a0a7c01904d6 0x53c34483091202) (w 0x21c431c814301b2 0x3143e2826b10f2 0x2134008800110de 0x3b405b805910d6))))))) (q (q (q (q (q (q (w 0xbe057802f0022 0x4ba02cc0670111 0x12940bd4089859e 0x1c7c29f40af8022) (w 0x3143e28e2d09c6 0x4401780af094a 0x174c22e8cca805f 0x11ac006809100ca)) (q (w 0x98c6648435075e 0x1ebc27a82a909de 0x3074249840b0f9a 0x1a4400983bf018a) (w 0x1e6c6968001115e 0x39ac36e872d0dbe 0x4e008802f0032 0x2be19b8e651135))) (q (q (w 0x7a43e882f11985 0x233c14380af0f46 0x2be0088001119a 0x161470f8ad30d91) (w 0x7a46f08e71118a 0x19b43b98e030b8e 0xa8c60b8b6f1dea 0xe445c87db09de)) (q (w 0xefc13588e111b2 0x31c0178019018a 0x3a0c2af41438182 0x1f4c70181e9066e) (w 0x13d403c85e6829f 0xf8c1a885d1049a 0x305c336814f09de 0x3141df826b0546)))) (q (q (q (w 0xa1c30e802f0032 0x1e405087cc80f3 0x1eda03cc0c50c3a 0x286027805f08d6) (w 0x7bc14f81f10531 0x37dc48088fb1b3e 0x23dc06c84f50d12 0x23541df86390142)) (q (w 0x3040a180790fb2 0x31413580b7018e 0xbc00c8013015e 0x33a427783ae80f3) (w 0x23640a088b88143 0x93a057c0b7119e 0x5c44b984f503e2 0x18e467f800d080e))) (q (q (w 0x4400088c70fa2 0xa920a0c01916de 0x9743c785850cf6 0x3bd409e81d90b26) (w 0xcf40a083bf182e 0x33546468109066e 0x6413580b706de 0x4f6062802f0602)) (q (w 0x57c5a7818b0489 0x1b243af8371183a 0x367c36d86ef0d12 0x305c1df8de1124a) (w 0x11ac3d7414184d6 0x13d447b804f00be 0x7c431c8411049e 0x352c33686c30282))))) (q (q (q (q (w 0x304063826b182e 0xefc06287cd1162 0x2dc057813d115e 0xc0400880010032) (w 0x4e0098079005e 0x1bbc3a6879706f1 0x1e62a4858510e6 0x365403c822b10ad)) (q (w 0x1a7c701818f06da 0x31c0608d4b0cda 0x13bc1d78217049a 0x2dc3b680c50f86) (w 0xbc42d800110b2 0x6442a84fd0022 0xd442e784d880f3 0x378c057c28713a2))) (q (q (w 0x218403c8863050e 0x44c06e40798026 0x216400c80b709fa 0xc04008885b0002) (w 0xba40ab40dd805e 0x1bcc37b8669129e 0x16cc3174113983e 0x196c066800d0276)) (q (w 0x18e46fb81ef19fe 0x4ec19b81128277 0x7bc12c80c50f86 0x2dc00c84f51bee) (w 0x374431802f10b6 0xc041df8479016a 0x215442c885b00f2 0x6405b802f0026)))) (q (q (q (w 0x42009c0110002 0x4407680131586 0x13f405b8dab0027 0xfb46ba402f8032) (w 0xec40178e4f109a 0x6400980110002 0x216c047825680f3 0xbc72783bf057e)) (q (w 0x2dc00980790c26 0x20ca017c01909fa 0x1f4425288db0e3a 0x22bc43780c51be2) (w 0x1e60088001005e 0x11342528e210a85 0x18c47b8a7b09ea 0x393c42a83bf0b12))) (q (q (w 0x1c74582800c811f 0x2d625288db028e 0x4400c808f0025 0x4c03c8e4f109a) (w 0x2162017c02f0032 0x23e36c8079973a 0xbc047809903a9 0x4400080190026)) (q (w 0x393c56f88548133 0x6c4000808f0132 0x64009802f06de 0x3994057402f8022) (w 0x32047c001050e 0x3c6c0a588bb002e 0x29bc19b8d031942 0x1bec16e8925043e)))))) (q (q (q (q (q (w 0x1a2c344898b1202 0x233c43788c70026 0x442c826b005e 0x23c1d88aaf0022) (w 0x4c0088001119e 0xec2047c019005e 0x2ea04cc001050e 0xb6c7858df70bf2)) (q (w 0x12bc47b885709ea 0x2641df8063016e 0x32845c28f1b001a 0x4c0178e4f10c6) (w 0x2852017c0110032 0x1f0a04cc00d1e16 0xbc42640bb8846 0x4c00c808f1c9e))) (q (q (w 0x23c72786b2805f 0x4c00c8011005e 0x6c43048010805f 0xbe009802f06de) (w 0x21ba047c011147e 0x44000802f147e 0x1a24104816481bb 0x1db45b78aaf186a)) (q (w 0x4c44388c709fa 0x44e00880010032 0x22ba09dc1270169 0x4089813d9586) (w 0xcbc02041138022 0x1062d484ef10a2 0x44c00c8b9d0025 0x23c561886a8283)))) (q (q (q (w 0x1b820a0c0110282 0x1bdc52f81bf0812 0x36434786910e1a 0xefc2c4806314f6) (w 0x1f320a1c5030a02 0x4400980411586 0x22b409d87ce828f 0x44c5ce80c5028e)) (q (w 0x51e00880190026 0x297c57d84250385 0x1c443978763138e 0x3041ef8189018e) (w 0x18c0a381530e4a 0x641df80130b12 0x1a0a3c1410226 0x1e5ce8143018a))) (q (q (w 0x16b403d85db0bc1 0xaa20a1c1df04be 0x2e740088147000e 0x6400981130282) (w 0x5065c98010800f 0x2e740a082e1000d 0x44c00c80110026 0x21dc05087c4800f)) (q (w 0x1c062808f10f2 0x33fc0668162811f 0x1f1443683690143 0x3142578a3f10f2) (w 0x440178063000e 0x23c00c801301ba 0xbc51f8864811f 0x3532047c08f0022))))) (q (q (q (q (w 0x3c2c06287d1019a 0xda467f80830132 0x22ec00388cf005e 0x30f206ec0110002) (w 0xde433686a9034e 0x31c2098bbd1b82 0x71c466830109ce 0x162c06280c10fa2)) (q (w 0x231c46780dd02a6 0x640088001110e 0x18c003802f052e 0x23da06ec08f0026) (w 0x2384089c06303fe 0x231406287db0082 0x4c2c4808f000e 0x51e00c80dd077e))) (q (q (w 0x1f643e38e831dfd 0x10432e80a0829f 0x4c0178297029e 0x230c0e387ce8083) (w 0x44c062802f0082 0x23c06e8589077e 0x1060a380190026 0x19ec57f88a511ad)) (q (w 0x246455340a18d62 0x380c05087110ec6 0x31c337866d0ee6 0x164406081830312) (w 0x1c02085490e4a 0x4c2c4808f00c6 0x10600c80dd077e 0xe5452f8b970e21)))) (q (q (q (w 0x4c00c80dd0082 0x44000813c8083 0x13d456e408f8082 0x17e42a3865b0cb2) (w 0xda40418cff0132 0x22b411787bc8143 0x1c56285890142 0x4c017808f077e)) (q (w 0x28600880410032 0x30645c813b0fb5 0xa1c1548063095d 0xda40418cff001a) (w 0x284062802f0182 0x4c0038041011e 0x1040a080110032 0x173c50d8190800f))) (q (q (w 0x1e2c097401199da 0xc9401580968027 0xab200cc1b5062a 0x414454402f832a) (w 0x20e1d0800c8083 0x1b82047ce3b0019 0x3abc5c08c6506c6 0x28617683a2812f)) (q (w 0x20ea060cd4507f1 0x13ac26c40c581d6 0xf74008858c818f 0x2fa2008cec908b6) (w 0x131c19a40dd86c2 0x2ae28d80aa8227 0x3209ec56d1b69 0x11ea0a0c3210ca6)))))))) (q (q (q (q (q (q (q (w 0x34020a3c0971db6 0x1b420a7c007062e 0x3c2c00f8153800e 0x7e46a2864d0ae6) (w 0xca0abc0070a96 0x35410884b10152 0x11cc1cf4033800e 0x267c6e4816b0332)) (q (w 0x1c14940a9800e 0x65c032805682bf 0xaba0b1c007049a 0x5c600381658572) (w 0xc5c4c286030525 0xa2469e417b800e 0x30600385a90182 0x89c2c180ad026d))) (q (q (w 0x4bc03581ad091e 0x12d400a80491692 0x11bc1d982031d3e 0x9d406e836101aa) (w 0x1c31e4183800e 0x75a0c6c00702d2 0x287c46e418f800e 0x260c7578484832f)) (q (w 0x2fc4948669129e 0xdd437786f30dee 0x53c0af87d705e2 0x232c2fc86010432) (w 0xcfc2d4815714da 0x2dc0b488d110ea 0x63a0a7c00702e2 0x53c46f41998942)))) (q (q (q (w 0x5c40cc885f0952 0x65c0c68197000e 0x5c60ba88b4829f 0x53e0cb8199029e) (w 0x5d6031818718cd 0x232c25488df10ea 0x1c0a781970182 0x3c7405c8182831b)) (q (w 0x53c0cb80c10a56 0x1c0c6885f04ea 0x4dc12980ac8333 0x545a4806b035a) (w 0x21c41d8349096a 0x121c27580c71736 0x2bac0c180dd06c2 0x11bc149831b02e6))) (q (q (w 0x65c060852b029e 0x6640c6885f04ea 0x3abc0a34015800e 0x1d2c2e1847d1702) (w 0x265c49486ad0dee 0x1a2434786910d26 0x31406340878b12 0x60c06e8487044e)) (q (w 0x9d418d801503d6 0x16a4060818d10be 0x14ac0a7819708de 0x287c0cb8171000e) (w 0x17940f282c4802b 0xa4c0b7801f0ba6 0x31c2fc80eb0ac6 0x25ac547863f12da))))) (q (q (q (q (w 0x54423785a9082a 0x2b600a8197000e 0x540568273159d 0x59442f4015800e) (w 0x30600382eb015b 0x5a40608d3d1195 0x5a473840c1800e 0x30445a84e1000e)) (q (w 0x30646e8015114e 0x341c08d82e308d9 0x14ac25380070b52 0x30446f88dd002a) (w 0x13843e340c590ea 0x30446f80c5116a 0x30e2060c87511ba 0x1adc7878d950c36))) (q (q (w 0x1be476e8eb113ee 0x1db413d8bc10e96 0x31644888d109fa 0x7ac7278ed31195) (w 0x237c4bb8d0710be 0x16a458087d7018a 0x229c29584a7000e 0x30443a88dd002a)) (q (w 0x116c2e9899c8183 0x17ec30f84871e16 0x22d42708c9f07de 0x30600388dd0182) (w 0x129c2d484150235 0x5446e80c10102 0x316003817c8183 0x6e41d840dd8182)))) (q (q (q (w 0x5406080090002 0x31a075c00701ba 0x1f1c0578441088a 0x2a3a057c5a91a0e) (w 0x17a208dc00705c6 0x2cc3d2844d0842 0x4de0318e4f00c2 0x21620a3c77d155d)) (q (w 0x4de27e81371b02 0x4dc4578e4f10a9 0x6e41398e870236 0x2b0c00085a90c12) (w 0x5400480dd000e 0x233a06ec0eb0182 0x31405781b91b12 0x3ac06e80070002))) (q (q (w 0x2600a80c10012 0x134408b81350da5 0x74c1b986cb0396 0x1c15d816902ae) (w 0x2be0038438802b 0x306134814b0525 0x20a06ec27901d1 0x502041c5190a1e)) (q (w 0xa82074c00702b6 0x2992075cd9f0eb2 0x36e208dc00702e6 0x4d6150829d0302) (w 0x4bc1d980671bfd 0x48c0a1801f02c6 0x1c0b4848f0586 0xfcc061866e80cf)))))) (q (q (q (q (q (w 0x4de2df85048187 0x39da0a1c6010dad 0x373c42e406780ce 0x19a0a7c98306ea) (w 0x1f5c06c864702ae 0x1d2c2e0814e80cf 0x1a4434989290dee 0x53e30982bf0d12)) (q (w 0xcfc0a789bf00cd 0x232c4688297016e 0x22d4004861302ae 0x2e6c1cb806880cf) (w 0xd6420d822d176a 0x72c365811703ce 0x21d415d81d309a2 0x5a400b829700ce))) (q (q (w 0x1e02033c00702ae 0x2c31c8893008e 0x1f5c161846d091e 0x5a400b852308de) (w 0x2cec09f4047800e 0x12740258893035e 0xa5c315800b176a 0x5c291815708de)) (q (w 0x24077836f02d2 0x98c02b400b800e 0x12e003804f1cee 0x2e023800b01b2) (w 0x373c19c833d07f9 0x1bdc3a5863706ea 0x1a44349803b120a 0x132c183800b0d16)))) (q (q (q (w 0x2e004854f008e 0xaec0e980250569 0x237c291800b10ea 0xa5c00b815700ce) (w 0x2e00388b502d2 0x127c2378a350aed 0xa5c00a8875060e 0x2c4bd87d70012)) (q (w 0xcc409f4015914e 0x1ca424b88931692 0x13cc00a88df0a26 0x11bc0b4801702ae) (w 0x229c005849f0cee 0x12fc01d400b800e 0x373c23389730906 0x367c3a58491067a))) (q (q (w 0x364344869311f6 0x2dc3eb8327022a 0x122c25388d1052e 0x22d45b78cd50212) (w 0x95401d8972802b 0x5fc0c5804b01b2 0x234414b80b70516 0xefc5b78cd50212)) (q (w 0x2b940fb8636804b 0x1d2c3a086f9120a 0xf8405f822312a2 0xa5c05b80d9003a) (w 0x11e18384cb0212 0x1d2c31b8dcf0875 0x1a2c349803b120a 0x132c1838025008e))))) (q (q (q (q (w 0x2a446583bf002a 0x234414b80b70a9e 0x300c46f836f0916 0x2c0048b6f19aa) (w 0x1c12d4025916a 0x45c71f81ca808f 0xaec02381d30d96 0x12e43a800702d2)) (q (w 0xc8408a4025804a 0x1a241ba80d905e2 0xcfc6cf81270dde 0x15c05588de80af) (w 0xcfc2db88de80af 0x1b8c1004067866e 0x241df805780ae 0x5a400b80670016))) (q (q (w 0x15fa034c007004a 0xbc409f8893033e 0x1c02b82ff076e 0x152c65b816b0b3a) (w 0x5c03380691196 0x9400581690012 0x27fc33e400b800e 0x36400e86b71aaa)) (q (w 0x367c1008689060a 0xefc0848297016e 0x2e005804a802f 0x38c00f81a5025d) (w 0x334224810102a6 0x152c08d81f902b6 0x26a00ec0071a8a 0x9624f89530932)))) (q (q (q (w 0x3ad4449855b008d 0x7c2e68e371b06 0x33436581531962 0x152c6a281f90242) (w 0xdbc0e681751196 0x12e003800b052e 0x8cc3da824318e1 0x18c0c385890a4e)) (q (w 0x1c02588df0016 0x188c24a832680af 0x4846e485c90b1a 0x12c46f80571196) (w 0x1352025c00b052e 0x2404356829f0182 0x1c0c386890d1e 0x301c5da80f680af))) (q (q (w 0x2e6c049845d038a 0x1ed4132865301d2 0x56c0928057183a 0x7202bc0070fae) (w 0x21d402b88cb024a 0x763eb800b0096 0xdc31b8dcf192d 0x1a4c01d89050e96)) (q (w 0xc1c06c80f30d16 0x61c265806311a2 0x115c3628246806f 0x6ec29c809703e6) (w 0x1ab43a5847d09aa 0x1a3c34989971252 0x18c14b80b70d12 0x18c06c8589030e))))))) (q (q (q (q (q (q (w 0x17e4338404b8996 0x10b478d800d1e16 0x1c1ae8ca1128e 0xdc43a804b11be) (w 0x7446880090a9e 0x37409740378016 0x48408d851f1222 0x232c003854b08de)) (q (w 0x28a201bc8a7006e 0x10dc26684ab09ae 0x1da42bb8a8d0dd2 0xa5c05b8307067e) (w 0x234418c8613030e 0x31b2025c58900c6 0x153c02588df176a 0x19dc00e800b0012))) (q (q (w 0x229c01b88b5093e 0xf346de8482803b 0x22d424f801d1196 0x76453846f006e) (w 0x1ac01f83d10b01 0x99422e80b0806f 0x13f443a805d0f6a 0x1074552403f9806)) (q (w 0xe7c21f804712b6 0x37242c681cd0722 0xfc46f8597133e 0x7e42e5811b006e) (w 0x232c2a582970012 0xc9c006800b1c9e 0x122c29584a70ce6 0x86a023c007003a)))) (q (q (q (w 0x36470c86890b7a 0x2b6c0d4404b867e 0x3acc6c180370afa 0x172c0788140806f) (w 0x1ed423180370b9a 0xa5c19f8809024e 0x4446f854b0236 0x232c02388b50916)) (q (w 0x1c005801d1c9e 0x12dc2e5800c8023 0x9942318ce10bce 0x4cc1cd8107010a) (w 0x46c008887502b6 0x393c465854b03f2 0x1924271800b003a 0x460038047116a))) (q (q (w 0x198a01bc6130095 0x2843c040478996 0x172c00f8dbd05de 0x240447d85310b9a) (w 0x20c0fc854b0d12 0x443eb8047116a 0x740058e4f1196 0xe12025c0070012)) (q (w 0x30743da8463004e 0xac02388b50096 0x1f5c01b887503f2 0x7472788cb0022) (w 0x1c004800b00c6 0x1f5c02388b50c92 0x2c72788cb0022 0x10fa013c009003a))))) (q (q (q (q (w 0x37242c681cd0f92 0x9c46f8597133e 0x393c465848b052e 0x1c008800b003a) (w 0x1b8428381348017 0x4ba008c297016e 0x9433b80cf01ae 0x684788401d893e)) (q (w 0x132012c00704ea 0x2541ea814100da 0x37c00f820f0342 0x34409384e30202) (w 0x1c15b8438804f 0x1c00580ac806f 0x1ed467283d6808f 0xa4c17880330306))) (q (q (w 0x22d41b7846f008e 0x9d405c8211003a 0x12e003800b10be 0x3b0c25f87470d5d) (w 0xcc0c187b517ea 0x1f5c05c804b0296 0xdbc023858904ea 0x7445a82111196)) (q (w 0x12e003800b10be 0x23440258087155d 0x232c02380631122 0x229c00e88b50422) (w 0x12e003800b10be 0xedc67284571399 0xcc16a81830f6a 0x18c13a80b901aa)))) (q (q (q (w 0x84446580470b12 0x7445a836f08de 0xce003800b10be 0x2d7c0ef818317e9) (w 0xb5402483d9035a 0x18ac06a8369178a 0x7413a82110012 0xcc003800b10be)) (q (w 0x229c023804b11be 0x11dc575401d86de 0x21d415b80211b7e 0x217c13a88a7003a) (w 0x232a00ec0070016 0x2c42f8211033a 0x1c0238063003a 0x176405e88928043))) (q (q (w 0x1c841b58781004a 0x9d405c8673064e 0x1c005885f06d2 0x241421d8636804b) (w 0x132c3ea868b0076 0x237c01287d7060e 0x14ac253854f0042 0x95423c87170916)) (q (w 0x64c4688891077e 0x84446585890012 0x217c00e804700c6 0x224a010c0070016) (w 0x138c13a80270d56 0x9600381270e42 0x338c13e82ef19f5 0x9e324812709c6)))))) (q (q (q (q (q (w 0x121c34484670801 0x9c71980d90766 0xd8471c802501e2 0x9d405c84e30c92) (w 0x11c03182111196 0x2c42f801d0916 0x960038021116a 0x162412181031761)) (q (w 0x24142668da4804f 0x1a2c281850108b2 0x9c06c88f714f6 0x153c01287d7060e) (w 0x18c44888d10012 0x741df80470b12 0x2c42f82111196 0x2e2012c0070042))) (q (q (w 0xeb42db4033800e 0x16b40f683691666 0x237c28d841902de 0x22d4005885f004a) (w 0x30a010c0070042 0x11e412a8053017e 0x162403184fd057e 0x22d2012c613077e)) (q (w 0x23440048025006e 0x232c00e80471122 0x21d429a87d70422 0x1c005885f0042) (w 0x237c719834e803b 0x21d415b8477003a 0x2c42f82750042 0xc34165400b800e)))) (q (q (q (w 0x31dc39f89df1252 0x13f415f847904aa 0x7626583bf0c26 0x2a010ca1f0015) (w 0x31400540258c0e 0x1c0a180328077 0x2a1c2fc80988067 0x18e4019836b0896)) (q (w 0x113444b4033800e 0x11c412f83a50bd2 0x22ca023c0070b5a 0x13d423085ab17d6) (w 0x112c1278f1b188a 0xf5c3d680470822 0xcc3e5870f0996 0x22842c4800906de))) (q (q (w 0x5d4455800b0002 0x129444e803b00c6 0x8442988a1004a 0x1ee2012c00b0002) (w 0x21aa010c0250042 0x22ba012c0070c16 0x3a3c0008e4f0276 0x84004800b0076)) (q (w 0x8f40a44049867e 0x2aa43cf8109086e 0x393c5b3806317c6 0x4010862b0092) (w 0xcfc00486130076 0x393c01d40498016 0x3aa43e8404b8042 0x1d2c6e780330dc2))))) (q (q (q (q (w 0x335434886930dee 0x22bc0318b8f01b2 0xa6c561804b07ee 0x2c00080b70012) (w 0x12601080490076 0x1f0c09580270f49 0x2e7442a813b016a 0x12e0008859016e)) (q (w 0x1e946fb804703dd 0x132c0d1802709ea 0x2b0c42a80330f86 0xefc2c4804b10c6) (w 0x2dc004854f00c6 0x12442c803b0042 0x21ba004c00b0002 0x401d8e4f103e))) (q (q (w 0x1c01080090016 0x2c40f884c8043 0x6e400380090042 0x292004c0070016) (w 0x33545578c3508a2 0x17bc4b3400b89fa 0xc1c4df83750dde 0x9e00382948043)) (q (w 0x1eda019c007103d 0x44201dc007085e 0x1c0b04047800e 0x12e00381aa8093) (w 0x9ca026c007051d 0x1c15b4053800e 0x19e003828c80af 0x322034c0070521)))) (q (q (q (w 0x1c13a406b800e 0x20e003827680db 0xc5a042c00702a1 0x1c18e4095800e) (w 0x26e00383288133 0x3c2050c0070655 0x1c19940a5800e 0x16e003805a8153)) (q (w 0x6e2056c0070215 0x1c1a740b1800e 0x2f600381768173 0x1152060c0070701) (w 0x1c0f540c3800e 0x33600384808193 0x1f22067c007091d 0x1c25640d1800e))) (q (q (w 0x35e00384b281ab 0xc3a06ec0070a5d 0x1c14140df800e 0x8e003802281c7) (w 0x1562078c00705e5 0x1c17c40f7800e 0x42e00382fc8207 0x1752088c00706f5)) (q (w 0x1c3064117800e 0x48600386148237 0x18ea09ac0071d0d 0x1c1b5413f800e) (w 0x50e00386548283 0xfba0a7c0070d29 0x1c1ff4151800e 0x55e00386d482a7))))))))) (q (q (q (q (q (q (q (q (w 0x14d20b0c0070739 0x1c13f4163800e 0x5a600382c682cb 0xa0adc00702b5) (w 0x1c15d4003800e 0x59e003816682d7 0x36a0b7c0070571 0x1c1c440db800e)) (q (w 0x5ce003820482e3 0x6f20bbc00708e9 0x1c0ae417d800e 0x60e00383e682bb) (w 0x106a0c6c0070ae9 0x1c1554197800e 0x67600386aa8333 0x2ba003c00709b9))) (q (q (w 0x5ac05741a180a6 0x69672788a6815f 0x69e4b9827119dd 0x1d742f78c5d1b45) (w 0x6ae59d81ac8353 0x19408c80e108d5 0x19609180d3011a 0x24443008c0502bd)) (q (w 0xedc27a85bd0af6 0x1e6c1f28c9b1b6a 0xe9423787110e96 0x30640a4408d88ae) (w 0x17c1d3889681a7 0x27e41228c6508ae 0x19ac35d81130d82 0x184c10c84030d7a)))) (q (q (q (w 0x184c0698b6081c3 0x373c38086ba81a7 0x1e6436f894f179a 0x384069c0d30f36) (w 0x27c41ba8c0103ea 0x2419f88c111a2 0x5744bf806a81c3 0x1a1c34c82211372)) (q (w 0x373c35f86b5034e 0x260c5b08c191b5e 0x1d3c482894f1706 0x1bc437b89011252) (w 0x26fc46880e10dde 0x24309833f1182 0x30040fa80d281c3 0xcfc46889f106ea))) (q (q (w 0x4bc00d806a81a7 0x1afc27a86871222 0x260c1258c191b9e 0x2404494894f1706) (w 0x232c06986ef0dee 0x1f5c06780e10b0a 0x23442378613137e 0x6e004833f1182)) (q (w 0x2eb408a83a51891 0x11bc27789ed1e3a 0x362035c00911ba 0x1a4c5c18ba10e7a) (w 0xdd44f881f50dbe 0x5742a940d3867e 0x3b6c2d38bb70bd6 0x25c757869b0ece))))) (q (q (q (q (w 0x7d4069874b0eae 0x38619f837513e2 0x253c04b8bcd1db5 0x1e6c3cc86df0233) (w 0x234403587d701c2 0xbc44f8801b1182 0x1ae004833f06ea 0x37c30d82d90119)) (q (w 0x45409187b50476 0x13bc4f68f1d175a 0x234423780ef019e 0x232c17881f511ba) (w 0x23600488c10b0a 0x1b7c06981190f31 0x34e19f837513e2 0x1b7462586910381))) (q (q (w 0x3abc76d8ba11772 0x34c3a5879b012e 0xdd4035808d0fae 0x6c19f88d113e2) (w 0x3abc07d8dc680d7 0x45406c408d929e 0x2e0c04687d713da 0x1bcc37b89010cd2)) (q (w 0x6c46e806b0dde 0x2dc42f88d1067e 0x6e45380090046 0x21d2035c0bf0119) (w 0x194044401b8036 0x6c45a4065819e 0x2260b380488037 0x5bc0448aeb0141)))) (q (q (q (w 0x2400d806d0046 0x654064804c8037 0x1b40b983610566 0x6c453408d82de) (w 0x164235401b916a 0x28c028808a80b3 0x27c06c4051814e 0x1bbc344853706ee)) (q (w 0x22e19f8889123a 0x25e04281d302e1 0x1aa013c167004d 0x9c097406b8d26) (w 0xc40bc40278286 0x16c44b680468063 0x5ac04b802b01b6 0x5ac021402b810a))) (q (q (w 0x16844fb86ba8087 0x23bc1cc890b068a 0x230430988d11122 0x373a023c0090996) (w 0x1af204fc3cb06a6 0x1e32051c30d05f6 0x28c319878f00d6 0x1524201809f07e6)) (q (w 0x13e427f89111196 0x2344448804709ea 0xd426588c10c26 0x24246e740358012) (w 0x24a401a40478b3e 0x2cda01acc770e7e 0x113422b87b5087a 0x244421988ca80d7)))))) (q (q (q (q (q (w 0x224401a84f509f2 0x184c265804711a2 0x160201ac0091182 0x24440cf84f51d56) (w 0xd42c288cb07a6 0xc3417d89971252 0x1ac111831f0e7e 0x23043098143004e)) (q (w 0x2423784cb02d6 0x3d45da811e806b 0x13d43da81290122 0x277c1ac844d08ae) (w 0xbc40568067063e 0x132c0e98613006a 0x237445a80430fae 0x229c45a8023019a))) (q (q (w 0x6a01ac0090036 0x22d401180350056 0xd6062801b8012 0x10e6348b5f0451) (w 0x1284036818d08c9 0x1dc07e80f480cf 0xd2035c123025e 0x28e00480778046)) (q (w 0x6a4546859f0989 0x184c1838a290aee 0x29e0c3833f0b0e 0x6c0008175115d) (w 0x32601a80a310d6 0x21540b2800f00cd 0x6c05180350192 0x3c0298ace801f)))) (q (q (q (w 0x1dc44e400f8036 0x2302007c009001e 0x10c45e5401b8012 0x14dc1228d57134a) (w 0x7d410e891d123e 0xa9c19f823f0116 0x13f446888751916 0xd60078297016e)) (q (w 0x19e0b781951a69 0x1de0b7819b1bbd 0x1b40448e330119 0x237442f816f0117) (w 0x2cfc522408d806a 0x5bc03680c10c56 0x1b40788009049a 0x217c69787d702de))) (q (q (w 0xd4046861310ea 0x3c201ac00f09fa 0x31401a408d86ca 0x12242d88030806b) (w 0x242778b0102f6 0x8c468887168063 0x1e4445940a39aae 0x32627e823d0606)) (q (w 0x284c00282f51191 0xd0419d86b6800b 0x1adc11c8714819b 0x1e4426182f515f2) (w 0x13f400284fd0992 0x186c62940058192 0x253c4c180a281a7 0x1bdc79689290cd2))))) (q (q (q (q (w 0x1adc75886ef0de6 0x32427e80bf01a6 0x13f413d80c9019a 0xc2051c8d11122) (w 0x237405187d7094e 0xd443a800f0916 0x28e7938d588063 0xbdc25d81130195)) (q (w 0x162c5ce82d30326 0x230449a80a300c6 0x184c27e889111a2 0xd443a8009001e) (w 0x3040bc40318062 0x3c27e81468147 0xcdc6cb86888197 0x5940318ec701b2))) (q (q (w 0x230c466886100da 0x336004800109fa 0x27dc6888d950009 0x1db405f80c9010e) (w 0x216c42c87c300c6 0x48405884fd016e 0x3c06580cd0002 0x21da002c031006a)) (q (w 0x160188005026a 0x1f4203ccc0300f1 0x184c27e8d2f173a 0x39ec5ce87b2810f) (w 0xcdc1568227045a 0x30e4016802900e2 0x13406082f102f2 0x59404380a901e2)))) (q (q (q (w 0x3c27e807900da 0x184c0188001006a 0x3b1a014c009000a 0x1f140368165011a) (w 0x18c727801d109a 0x21b4432886f0b0e 0x3c27e80050052 0x240188001006a)) (q (w 0xa601588dc800b 0x2374042816101b9 0x348a015c85f00ae 0x1ed43448385066e) (w 0x2374042805d155e 0x14014802b09fa 0xc340fe4029801e 0x2dfc49e804505ae))) (q (q (w 0x132c16f8caf121a 0x1b1a015c61309fa 0x3e422340318c06 0x1ac2ab803d0912) (w 0x24c614803f08ba 0x1ed413280e90ca6 0xc84253888500ba 0xac3eb812502b6)) (q (w 0x1e7c46888c1066e 0x13f42458297016e 0x24014800f000a 0xb5c18685ba8057) (w 0x132c611893d16fe 0x234442f81630fae 0x13f401486130056 0xa6007800506de))))))) (q (q (q (q (q (q (w 0x393c02e80190f65 0x427e81450762 0xa4007829700a6 0x393c005402b800a) (w 0xac14b80b7028a 0x2e00780050052 0x216403080190f49 0xea00cc4fd10c2)) (q (w 0x35427e88cd00c2 0x51402980010032 0x2c00780050052 0x58c00e87ce8033) (w 0x220c45d88570b12 0x2ea015c00900c6 0x405b8859003a 0x179200ec06300a6))) (q (q (w 0xd34226809b041a 0x2cc2de811106fa 0x14c27e856f1d8e 0xd605e806d0b16) (w 0x101418682fb068d 0x24f4611873f044a 0x1f442658c7716fe 0x64c01a8887118e)) (q (w 0x13f400e8163121a 0x162c031861306de 0x6400081450056 0x3c00280290016) (w 0x244c0c58f0e800b 0xefc2c2828b0402 0x21fc456833f0017 0x1f3400088af1162)))) (q (q (q (w 0x22dc00788b50242 0x78a00cc009000a 0x109452f8b550312 0x1c346048afb169e) (w 0x1a2434788fb132e 0x162c03183bf01b2 0x22b400c885501da 0x445788b110fe)) (q (w 0x24002800f116a 0x514727813e8033 0x4457801910d6 0x66002800f116a) (w 0x24a46cf813d0541 0x7619f800f1202 0x1340e88083032d 0x8dc178804f004e))) (q (q (w 0xcfc4f8837501b2 0x1bbc001800510d6 0x4457801d0d12 0x64309800510d6) (w 0x4457800f1c9e 0x2bdc050401d800a 0x59403680050112 0x16c17881ce8053)) (q (w 0x23ec72c849301b2 0x22b42a488b110fe 0x4457800f077e 0x18c5488009000a) (w 0x7442a80290b0e 0x21ac45a8001115e 0x240028019115a 0x762668e448033))))) (q (q (q (q (w 0x512014c0051169 0x4457800f1c9e 0xae00c8029000a 0x265c5a7817f1a61) (w 0x1b40078005115a 0x34e42f240358012 0x2a41288b3f0296 0x1d345fc844d02a6)) (q (w 0x1b40a280350e0e 0xefc2c2802b10aa 0x402988af0a92 0x22b400780190052) (w 0x227a002c009000a 0x3e00480050f7e 0x5940018e4f10ad 0x6c0008adf1176))) (q (q (w 0xe0048005001e 0x3c4390824100cd 0x23a007c06d0112 0x25408d898d024e) (w 0x134c621401989d2 0x127c23783cd0906 0x1dfc78c40298012 0x3c6408280050a56)) (q (w 0x402015c0050a56 0x29400f800d01ca 0x1ec2f185cd0b96 0x118c1428d0d0426) (w 0xd6004813104c6 0x232a01dc97b0009 0x15dc5f18c39026e 0xec3eb83070052)))) (q (q (q (w 0x2dc30980050a56 0xcfc01588d1052e 0x12014c0050632 0x217a014c0290bee) (w 0xa42fb80050ef6 0x4ec4534029800a 0x63a01dc0050052 0x29a01fc005094a)) (q (w 0x21a2022c0050a56 0x1f2c01f80450342 0x21ec001802b0076 0x2c442985a51146) (w 0xa60148005114e 0x240b7805510bd 0x28a400e8c388057 0x1f5c18381090aee))) (q (q (w 0xcfc44888d10052 0x252200ec0030c26 0x1e143a681fb0796 0x39641df85011b3e) (w 0x100c00e80ef11a6 0x2344002852b0a92 0x184c19f80291122 0x10f401a403b8006)) (q (w 0x307417887b51466 0x14ac3c2868903f6 0x3bc46e889111a2 0xd600284e3024e) (w 0x367c150899516c1 0x1f5a01fc9011252 0xfc37780351536 0x232c46985030a02)))))) (q (q (q (q (q (w 0x237419f803b006b 0x14014848b0056 0x5bc42f816b10ea 0x1162c28002807f) (w 0xac46e833f006a 0x21d400280290916 0xfc0b7885f02d6 0x154045885e8057)) (q (w 0x122c002852b1e32 0x11401d403f8012 0xfc315833f006a 0x45a01ac0290056) (w 0x9c09780c101ce 0x30c03b403b8112 0x2240078e330076 0x18ac01a885f00da))) (q (q (w 0xa4015803f06de 0x3c0578874801f 0x180c5d6400f800a 0x57c10581788057) (w 0xd60048107033a 0x98201dc00900a9 0x7619f801d0472 0x24052802b01e1)) (q (w 0xed40bc817c8057 0x2440b680f500fa 0x118c01581df03ce 0x49c27188090f6a) (w 0xec46e801d0012 0x141b7833f039a 0xa442f800f0916 0x2eb43018034803b)))) (q (q (q (w 0x24099815b09c6 0xa4640885e8057 0x56201dc00f00c6 0x4433785f30b42) (w 0x24041f98b83053a 0x1a240c2874f082e 0x162c60e80f30d16 0x172c0ee401180c6)) (q (w 0x9946f28dbd1852 0x140400887b508c6 0x14ac01d84f50a06 0x237444888d10006) (w 0x232c01587d70102 0x7443a812d034a 0x122c007885f000a 0x4e2008c0090052))) (q (q (w 0x11a41dc841700e6 0x246c47b868b0be2 0xc2c58029183a 0x7740b6403b80c6) (w 0x9941c280ad0b9a 0xfe004812d08c6 0x105c3568d2112e5 0x1a3c2818501120a)) (q (w 0x1ed460e803b0d16 0xcdc1a28343007e 0x162c03188cb0022 0x122c01581a50fae) (w 0x217c44888d1001e 0x20446e86130052 0x1400e88750006 0x2405180488023))))) (q (q (q (q (w 0x1bcc3ee8716803b 0xdd428185010b3e 0x184c0148c391452 0x3a82015c3070006) (w 0x118c09582530fca 0x27dc6ca403b8032 0x2bfc4e18edc807f 0xa43b6803e808b)) (q (w 0x30fc3428050807f 0x34cc22983a700ea 0x3654340803f0a06 0x90c404833b008a) (w 0x85c3eb803b0f6a 0xa427081510032 0xdc43a889111a2 0xc2c58011000a))) (q (q (w 0x47200cc00f00c6 0xd9403887b508c6 0x138c01a82f1014a 0x21d403687d7024e) (w 0x382c6d84035806e 0x5541d4874f0d5a 0x34444e3868b0d1e 0x18c2c580bf0eda)) (q (w 0x1a2c06c403b8d42 0x34cc2cf83a714ba 0xd0419d86b70076 0x24d401a83070056) (w 0x18c00c88dd0c26 0x3c01480030b16 0x21d414b889111a2 0xe0088005006e)))) (q (q (q (w 0xe0018ac30009 0x3dc15681ab0099 0x160b2806d0002 0xd42007c183004d) (w 0x112c063800d0a42 0x237c008c28701ae 0x1de200cc8dd0006 0xc6a88c9b12fa)) (q (w 0xbdc19c83748053 0xd619e8f008057 0x18641dd859b17b5 0x3fc46884bf0226) (w 0x115c5d780350d7a 0xd601588d1013a 0xee3da812300c9 0x18e42938115006a))) (q (q (w 0x237c00c8549016e 0x6c2c288a710be 0x149c01d403f8006 0x1bdc4cb894f0052) (w 0x234405b803f0dde 0x152404f88a711be 0xc00c801b0b0a 0xd602f80348053)) (q (w 0x219c3cb89b117a5 0x2b2c0158035067a 0x23442a480b706ea 0xc1c2c288a710be) (w 0xa43eb84cb0036 0x25f44b040358032 0x24144a7866518ee 0x1bbc37886f7132e)))))))) (q (q (q (q (w 0x1f5c01a8003060e 0x152405b809f0052 0x6c2c288d10032 0x12e400487fe8053) (w 0x18ac2b3846f093e 0x229c01488b50032 0x68a014c00311be 0x154201ac4fb078a)) (q (w 0x1d8437c8905129e 0x27c35c87630eb6 0x15240d1803509ee 0xd600183bf0b0a) (w 0x62c489800b002d 0x2e2c283bf0516 0x5e001805f095d 0x641df852b0029))) (q (q (w 0xee014885f01de 0x237c01d80ab1169 0x33b46de403b8006 0x22d400188df171a) (w 0xcdc01d87d7006a 0x5c3da88d10016 0x6c00c802910be 0x34455d400b816e)) (q (w 0xd9c0174017825e 0x26200cc16f00da 0xf40c880db0392 0x5c0cd82b1055a) (w 0x5bc036808901e2 0x322400588df0032 0x24001836f0ace 0x16cc43e800c8017)))) (q (q (q (w 0x1fc0af82150c02 0x504052846d02ce 0x24442078a21025e 0x17242938639019e) (w 0x11bc46f800b1196 0x199a006c003114e 0x1be4349890501f6 0x2fc3a587410476)) (q (w 0x132c22b8d5112a2 0xde419e8866802f 0x6618383750056 0x3abc29c844f12c1) (w 0x24144a7866518ee 0x5c00c86f10dee 0x103c510801f03e2 0x1f5c26583070a4e))) (q (q (w 0x217c46880b7001a 0x22d42e4819911ba 0x232c46f88a7040e 0x303a006c0030016) (w 0x17e419b805d09ea 0x1642bd8e190f6a 0x5431c83b7022a 0x172400888dd0fae)) (w 0x237c42f800b1196 0x3424584a7110a 0x5600180090a56 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,127),(2,76171513979065939705167913),(3,140203236188200),(4,229),(5,136346354589736),(6,1116992768917905448),(7,869295895434281000),(8,2089213),(9,125358822178948),(10,9150404769022795382812),(14,101167016214569),(16,37782510824075525693423645),(17,125350835830825),(18,1121519467013865536),(19,103366442139688),(24,125358822547588),(25,2040001),(26,309516143387879345312399630365),(27,15101075639),(28,17047003262),(32,14362312790),(33,9298280532617031508124),(34,31435797845041965414195208),(35,4612235513113774620749),(37,101166680875141),(43,12953526455),(52,12953559213),(54,1499315),(55,13208364209366676987945),(75,139101174480936),(80,12349530262),(84,16711606436),(88,2039991),(90,16711950496),(91,1491011),(92,140200686051478),(98,2039848),(109,11611185192),(113,140202632290487),(117,1022632172982434875678038409271),(120,101167016558749),(129,140200686059680),(132,68723839295543),(133,140204712665279),(134,17114603735),(144,2072733),(166,1148524020469334173),(167,140204712927415),(171,140200686051463),(173,12953559197),(178,16711622839),(180,140204444229792),(181,12953526312),(184,869299194305052712),(187,6863017554519419576360),(201,468427693399597064),(208,16711950529),(210,1117010362244718633),(219,981903479848280197),(230,1116998273120780329),(233,12953460776),(237,1393940870750453483152542626525872306040176669),(307,140202832945215),(333,9371981886633818906665),(367,53332421566493),(371,136904231805024),(403,14698610845),(472,9298194941127789568041),(487,9408879931164336685096),(507,876646),(527,9298167939327409668252),(534,17114521772),(549,17114456236),(593,140203236532264),(599,38085775467805539186524168),(626,15503982688),(722,14362132566),(770,9408843866630572310661),(796,17114554525),(840,3514649),(841,3547417),(854,3481897),(902,3481929),(903,7896071240446439505981),(925,140203706294465),(950,6308945927),(957,15101255863),(988,14362001472),(1016,140202632265903),(1113,3579091739246523285552),(1152,3383607),(1190,1148519072331612310),(1209,262470492037476332793191841836),(1211,140204713115831),(1227,3383655),(1275,222655534047238),(1321,140204444491933),(1356,140203706245310),(1367,2293801),(1374,12987985065750416695304),(1377,2040033),(1384,1333122667527872550),(1407,89464348029149190027550728),(1430,140204511650014),(1463,6510272591),(1479,53332153065480),(1543,1148555359436914878),(1566,14905446628855839596585),(1602,4612122903329531944989),(1623,4612122919274464075836),(1642,68725987041367),(1662,140203706294462),(1663,17114456254),(1687,4612235510914549817373),(1705,9408974511706863960236),(1750,140203236532407),(1767,193522435891277),(1769,140204511649982),(1831,56630687752233),(1851,16644177929),(1883,1441187618577834025),(1903,17047494782),(1931,1040435979809603719),(1932,16912449632),(1933,17114554558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x18440f8804712e5 0xcf427a8c0f079e 0x132c6428caf066e 0x33545b78015060e) (w 0x2dc00888dd0212 0x2c46588c111a2 0xc006885f11be 0x128c465400d8012)) (q (w 0x3445a88df0016 0x1c465400d8006 0xc005800d11be 0xc46f4007818a) (w 0x10b403481708017 0x21d400581d306ba 0x42c04b400d800e 0x230473b84ae802b))) (q (q (w 0x5e09480090006 0x1a406d8177004d 0x5c4658d5303c2 0x34453801511ba) (w 0x21d40b5810303a6 0x2405b800b000e 0x340ab800e801b 0x1c005887502d6)) (q (w 0x6040104007818a 0x532005c007067a 0x8a006c15b024a 0x40a007c0070012) (w 0x15c05c80e3021e 0xb4302401590ea 0x7405083670fe2 0x59403680a901e2)))) (q (q (q (w 0x3adc0034017800e 0xa6c00088de8033 0xc43188b90046 0x237a00dc009000e) (w 0xe400d80030152 0x149c021401b8006 0x24018801c803f 0x12c225401d800e)) (q (w 0x734193801d036e 0x25ca00ec007094e 0x1d2c57f8abd0032 0x162c356870d0dee) (w 0x22ec34786910d26 0x2e3c0848cd507ee 0x8c0318e4f155e 0x216200cc009000e))) (q (q (w 0xec400c8857095e 0x8c245801d0002 0x48405b806306de 0x760048003000e) (w 0x22bc72782e71139 0x7442a88b50002 0x373a00ec0070036 0x2abc0ed86930e96)) (q (w 0x11400582df0326 0x217c46e87d70b16 0x2dc03188d11182 0x2e00480070046) (w 0x215c3e1803510b1 0x2c00083b10032 0x1c00480b70046 0x22bc727889c8017))))) (q (q (q (q (w 0x215445a8001003e 0x6c00e80110016 0x2c44bb400b800e 0x7625788ca8033) (w 0x1c03188c11122 0x6da00fc0090006 0x3c5c31c801319fe 0x4e004836900da)) (q (w 0x22cc4fb86171879 0x303c27a876d1a5e 0x107c26583070bf6 0x17240098a990fae) (w 0x129c44888dd003e 0x122c1b4801911a2 0x4e00480070046 0x4c00fc0170009))) (q (q (w 0x1c1b4801906de 0x4c00f88b48027 0xdbc005801906d2 0x107a005c0070036) (w 0x346e98f1b0bf6 0x21d425388cb06ba 0x3c245885f034a 0x21ba006c0070022)) (q (w 0x46003884d1c9e 0x3c00680010066 0x128472787b8801b 0x22d42728025115e) (w 0x2c00d800d10aa 0x43c0b4400d800e 0xda44a6800501c6 0x5c003816500da)))) (q (q (q (w 0x2c0068019002a 0xc76f80058036 0x1bc13383708017 0x1a9c35689970dea) (w 0x4ac3d6824315a2 0x61c52980b50e1e 0x169444f80410b0a 0x4341b788a710a6)) (q (w 0x3aa006c009000e 0x17e434483371202 0x172459680d919fa 0x393c561851b1196) (w 0x217a007c00700c6 0x2c006800f1586 0x18c00e400d800a 0x2244295814f1e32))) (q (q (w 0x240038ac31182 0x1dec4538dad0006 0x34002800b1586 0x217c0d288ca8007) (w 0x1e00380110342 0x42e4873b10e9 0x2c08687b9000e 0x21d2000c003000a)) (w 0xc0008ac3006e 0xa 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h12 h15 h16 h28 h36 h44 h58 h59 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4004,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1103 85),(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨⟨Z291,Z4086,Z291,Z291⟩,Z1288,(R (R u106 Z2164 106) u122 122),Z3388⟩,⟨(R Z720 u74 74),Z1513,Z2394,Z3639⟩,⟨Z941,Z1638,(R (R Z2645 u116 116) u123 123),Z3866⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4024,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1142 21),(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨(R Z374 u16 16),Z4126,(R Z374 u16 16),(R Z374 u16 16)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u106 Z2252 106),Z3501⟩,⟨(R u79 Z776 79),Z1539,(R u79 Z2424 79),Z3689⟩,⟨Z979,(R u101 (R u65 Z1703 65) 101),Z2771,Z3900⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,(R u101 Z1996 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R Z4145 u60 60),(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,Z1429,Z2332,Z3545⟩,⟨(R u21 (R u1 Z849 1) 21),Z1562,(R Z2485 u128 128),Z3759⟩,⟨Z1020,(R u36 Z1774 36),Z2824,Z3944⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4063,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u120 Z1226 120),(R u120 Z2053 120),Z3317⟩,⟨⟨(R u79 Z648 79),Z4167,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u85 Z1478 85),(R u106 Z2367 106),Z3593⟩,⟨Z920,Z1592,(R (R Z2591 u116 116) u122 122),Z3791⟩,⟨(R u85 Z1062 85),(R u36 Z1837 36),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u37 Z1906 37),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z300,Z4090,Z300,Z300⟩,Z1319,(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3432⟩,⟨(R u79 Z753 79),Z1518,(R Z2408 u15 15),Z3653⟩,⟨Z946,(R Z1654 u128 128),(R u36 Z2657 36),Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),Z1957,Z3155⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1375,Z2276,Z3509⟩,⟨(R u79 Z811 79),Z1543,(R u79 Z2428 79),Z3719⟩,⟨Z983,(R u36 Z1728 36),(R u120 Z2790 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u101 Z2000 101),Z3231⟩,⟨⟨(R (R u10 Z484 10) u42 42),Z4149,(R (R u10 Z484 10) u42 42),(R (R u10 Z484 10) u42 42)⟩,Z1438,Z2344,Z3563⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1577 u15 15),(R u57 Z2490 57),Z3763⟩,⟨Z1036,Z1785,(R u120 Z2837 120),Z3948⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4069,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1235,(R u57 Z2076 57),Z3322⟩,⟨(R u79 Z657 79),(R u85 Z1488 85),Z2371,Z3610⟩,⟨Z924,(R u79 Z1598 79),Z2604,Z3817⟩,⟨(R u85 Z1068 85),(R (R u36 Z1843 36) u44 44),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R u37 Z1910 37),Z3105⟩,⟨⟨(R u79 Z334 79),(R Z4097 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1338 u74 74) u122 122),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3437⟩,⟨(R u79 Z763 79),Z1527,Z2413,Z3660⟩,⟨Z959,(R Z1658 u128 128),(R u37 (R u21 Z2719 21) 37),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4033,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u37 Z1961 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z404,Z4135,Z404,Z404⟩,(R Z1391 u123 123),(R u101 Z2304 101),Z3515⟩,⟨Z818,Z1547,(R (R Z2457 u16 16) u44 44),Z3742⟩,⟨Z989,Z1757,(R u120 Z2794 120),Z3910⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4052,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u120 Z1217 120),(R u36 Z2022 36),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z555 79),(R Z4156 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1445 u76 76),(R Z2354 u42 42),Z3569⟩,⟨Z896,Z1583,(R Z2562 u58 58),Z3778⟩,⟨(R Z1040 u116 116),Z1810,(R u120 Z2841 120),Z3954⟩⟩,⟨⟨⟨Z247,Z4073,Z247,Z247⟩,(R u57 Z1248 57),(R u121 (R u106 Z2096 106) 121),Z3328⟩,⟨(R u10 Z690 10),Z1500,Z2375,Z3615⟩,⟨Z928,(R (R Z1627 u16 16) u28 28),(R Z2616 u59 59),Z3824⟩,⟨Z1076,(R u37 Z1879 37),(R u57 Z2926 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),(R u101 Z1932 101),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z346 79),Z4101,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1352,(R Z2219 u123 123),Z3488⟩,⟨(R u79 Z772 79),Z1533,(R u79 Z2417 79),Z3666⟩,⟨Z969,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4037,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R u101 Z1985 101),Z3193⟩,⟨⟨(R u65 Z449 65),Z4140,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1422,(R u101 Z2320 101),Z3522⟩,⟨Z830,Z1554,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3752⟩,⟨(R Z1013 u28 28),(R u36 Z1770 36),Z2798,Z3917⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4058,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u120 Z1221 120),(R Z2035 u56 56),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4160,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,(R u21 Z1452 21),(R u106 Z2361 106),Z3575⟩,⟨Z902,(R u79 Z1587 79),Z2577,Z3784⟩,⟨(R u21 Z1048 21),(R Z1814 u100 100),Z2852,Z3959⟩⟩,⟨⟨⟨Z286,Z4078,Z286,Z286⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3337⟩,⟨Z706,Z1507,Z2385,Z3619⟩,⟨Z932,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2639,Z3835⟩,⟨(R u21 Z1081 21),(R u101 Z1891 101),(R u121 Z2939 121),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1104 85),(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨Z293,Z4087,Z293,Z293⟩,(R u10 Z1305 10),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3395⟩,⟨Z721,Z1514,Z2399,Z3641⟩,⟨Z943,Z1643,(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4025,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1143 21),(R u101 Z1938 101),(R u121 Z3143 121)⟩,⟨⟨(R Z377 u16 16),Z4127,(R Z377 u16 16),(R Z377 u16 16)⟩,(R (R Z1367 u11 11) u59 59),Z2255,Z3505⟩,⟨(R u79 Z805 79),Z1540,Z2425,Z3706⟩,⟨Z980,(R u101 (R u65 Z1704 65) 101),Z2773,Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,(R u101 Z1997 101),(R Z3209 u122 122)⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4146,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1431,Z2333,Z3546⟩,⟨(R u85 (R u65 Z862 65) 85),Z1566,(R Z2486 u128 128),Z3760⟩,⟨Z1023,(R u36 Z1775 36),Z2826,Z3945⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4064,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u120 Z1227 120),(R u120 Z2057 120),Z3318⟩,⟨Z651,(R u85 Z1481 85),(R u106 Z2368 106),Z3602⟩,⟨Z921,(R u79 Z1595 79),(R Z2592 u122 122),Z3792⟩,⟨(R u85 Z1064 85),(R (R u36 Z1839 36) u44 44),(R u120 (R Z2908 u116 116) 120),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4011 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u37 Z1907 37),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4091,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1325,Z2170,Z3433⟩,⟨(R u79 Z754 79),Z1519,Z2409,Z3654⟩,⟨Z954,(R Z1655 u128 128),(R u36 Z2663 36),Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z1958,Z3158⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,Z1384,(R u37 Z2278 37),Z3510⟩,⟨(R u79 Z812 79),Z1544,Z2435,Z3721⟩,⟨Z984,(R Z1737 u42 42),(R u120 Z2791 120),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2009,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z550 79),(R Z4151 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1441 u76 76),Z2345,Z3564⟩,⟨Z883,(R Z1579 u15 15),(R u121 Z2516 121),Z3764⟩,⟨(R Z1037 u116 116),Z1791,(R u120 Z2838 120),Z3951⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4070,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1239 57),(R u57 Z2080 57),Z3323⟩,⟨(R u79 Z660 79),(R u85 Z1490 85),(R u106 Z2372 106),Z3611⟩,⟨Z925,(R u79 Z1599 79),Z2607,Z3820⟩,⟨(R u85 Z1069 85),(R (R u36 Z1844 36) u44 44),(R u57 Z2923 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4015,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z335 79),(R Z4098 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1339 u74 74) u122 122),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3439⟩,⟨(R u79 Z765 79),Z1529,Z2414,Z3661⟩,⟨Z962,Z1659,(R u37 (R u21 Z2720 21) 37),Z3881⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4034,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1171 85),(R u37 Z1969 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z405,Z4136,Z405,Z405⟩,(R Z1392 u123 123),(R u101 Z2310 101),Z3517⟩,⟨Z819,Z1548,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3746⟩,⟨Z990,(R u106 Z1758 106),(R u120 Z2795 120),Z3911⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4055,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1218 120),(R u36 Z2024 36),Z3251⟩,⟨⟨(R u79 Z556 79),(R Z4157 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1446 u76 76),(R u106 Z2356 106),Z3570⟩,⟨Z898,Z1584,(R Z2563 u58 58),Z3780⟩,⟨(R Z1041 u116 116),Z1811,(R u120 Z2842 120),Z3955⟩⟩,⟨⟨⟨Z261,Z4074,Z261,Z261⟩,(R u57 Z1251 57),(R u121 (R u106 Z2100 106) 121),Z3331⟩,⟨(R Z695 u16 16),Z1501,Z2379,Z3616⟩,⟨Z929,(R (R Z1628 u28 28) u64 64),(R Z2618 u59 59),Z3825⟩,⟨(R u21 Z1077 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,Z4019,Z35,Z35⟩,(R u21 Z1131 21),(R u101 Z1933 101),(R u57 Z3118 57)⟩,⟨⟨(R Z349 u69 69),Z4102,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1363 u28 28) u59 59),(R Z2220 u123 123),Z3495⟩,⟨(R u79 Z773 79),Z1536,(R u79 Z2418 79),Z3668⟩,⟨Z970,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,(R u101 Z1986 101),Z3194⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,(R u101 Z2322 101),Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),Z1557,Z2466,Z3755⟩,⟨(R Z1014 u28 28),(R u36 Z1771 36),Z2804,Z3941⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4059,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1222,(R u120 Z2045 120),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4161,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u21 Z1461 21),(R u106 Z2362 106),Z3577⟩,⟨Z903,Z1588,Z2586,Z3786⟩,⟨(R u21 Z1050 21),(R Z1815 u100 100),Z2858,Z3960⟩⟩,⟨⟨⟨Z287,Z4083,Z287,Z287⟩,(R u121 Z1274 121),(R u106 Z2144 106),Z3339⟩,⟨Z707,Z1510,Z2387,Z3620⟩,⟨Z933,Z1634,(R (R Z2641 u116 116) u123 123),Z3840⟩,⟨(R u21 Z1083 21),(R u101 Z1892 101),(R u121 Z2940 121),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u101 (R Z1904 u69 69) 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z296 u69 69),Z4088,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3399⟩,⟨(R Z722 u74 74),Z1515,(R Z2404 u15 15),Z3645⟩,⟨Z944,Z1646,(R u36 Z2650 36),Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u101 Z1939 101),(R u121 Z3144 121)⟩,⟨⟨(R Z378 u16 16),Z4128,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1369,(R u106 Z2261 106),Z3506⟩,⟨(R u79 Z806 79),Z1541,(R u79 Z2426 79),Z3716⟩,⟨Z981,Z1712,(R Z2776 u56 56),Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1205 u56 56),(R u101 Z1998 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4147,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,Z1433,Z2339,Z3550⟩,⟨(R u85 (R u65 Z868 65) 85),Z1571,(R Z2487 u128 128),Z3761⟩,⟨Z1026,Z1782,(R Z2829 u56 56),Z3946⟩⟩,⟨⟨⟨Z173,Z4065,Z173,Z173⟩,(R u120 Z1228 120),(R Z2059 u100 100),Z3319⟩,⟨Z654,(R u85 Z1482 85),Z2369,Z3606⟩,⟨Z922,(R u79 Z1596 79),(R (R Z2593 u116 116) u122 122),Z3810⟩,⟨(R u85 Z1065 85),(R (R u36 Z1840 36) u44 44),(R (R u120 Z2909 120) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4012 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u37 Z1908 37),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z331 79),Z4092,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1336 u122 122),(R (R Z2191 u44 44) u59 59),Z3434⟩,⟨(R u79 Z756 79),Z1520,Z2411,Z3656⟩,⟨Z956,(R Z1656 u128 128),(R u37 (R u21 Z2710 21) 37),Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4031 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R u37 Z1959 37),Z3166⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R Z1389 u123 123),(R u37 Z2281 37),Z3512⟩,⟨(R u79 Z813 79),Z1545,Z2437,Z3722⟩,⟨Z985,(R u106 Z1755 106),(R u120 Z2792 120),Z3908⟩⟩,⟨⟨⟨Z139,Z4050,Z139,Z139⟩,(R u120 Z1215 120),Z2011,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z551 79),Z4152,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1443 u76 76),Z2349,Z3566⟩,⟨Z894,Z1580,Z2537,Z3775⟩,⟨(R Z1038 u116 116),Z1808,(R u120 Z2839 120),Z3952⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4071,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u57 Z1242 57),(R Z2086 u42 42),Z3325⟩,⟨(R Z669 u69 69),(R u85 Z1493 85),(R u106 Z2373 106),Z3613⟩,⟨Z926,Z1601,Z2613,Z3821⟩,⟨(R u85 Z1073 85),(R u37 Z1875 37),(R u57 Z2924 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4016,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,(R u37 Z1913 37),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z343 79),Z4099,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1340 u74 74) u122 122),Z2201,Z3445⟩,⟨(R u79 Z766 79),Z1530,(R u79 Z2415 79),Z3663⟩,⟨Z967,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3882⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,Z1180,(R u37 Z1970 37),(R Z3183 u58 58)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R Z4138 u60 60),(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R Z1393 u123 123),(R u101 Z2311 101),Z3519⟩,⟨Z823,Z1550,(R (R Z2459 u16 16) u64 64),Z3747⟩,⟨(R Z1010 u28 28),(R Z1761 u100 100),Z2796,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4056,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1219,Z2026,Z3253⟩,⟨⟨(R u79 Z557 79),Z4158,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1447,Z2358,Z3572⟩,⟨Z899,(R u79 Z1585 79),(R Z2565 u58 58),Z3782⟩,⟨(R u21 Z1044 21),(R Z1812 u100 100),Z2849,Z3956⟩⟩,⟨⟨⟨Z262,(R Z4076 u60 60),Z262,Z262⟩,(R u121 Z1265 121),(R u121 Z2102 121),Z3333⟩,⟨Z701,Z1503,Z2382,Z3617⟩,⟨Z930,(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2620 u59 59),Z3830⟩,⟨(R u21 Z1078 21),(R u101 Z1889 101),(R u57 Z2928 57),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4020,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1133 21),(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨⟨Z353,Z4124,Z353,Z353⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R Z2222 u123 123),Z3496⟩,⟨(R u79 Z774 79),Z1537,Z2420,Z3670⟩,⟨Z971,(R u101 (R u65 Z1692 65) 101),Z2753,Z3896⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1193,(R u101 Z1987 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z455 u74 74),Z4142,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1425,Z2325,Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),Z1558,(R Z2482 u128 128),Z3756⟩,⟨(R Z1015 u28 28),(R u36 Z1772 36),Z2806,Z3942⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4060,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u120 Z1223 120),(R u120 Z2047 120),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u79 Z645 79),(R Z4165 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1470,Z2365,Z3578⟩,⟨Z904,(R u79 Z1589 79),(R (R Z2588 u116 116) u122 122),Z3787⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z1822 36),(R u120 Z2889 120),Z3981⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,(R u121 Z1277 121),(R u106 Z2145 106),Z3341⟩,⟨(R Z718 u74 74),Z1511,Z2388,Z3632⟩,⟨Z934,Z1635,(R (R Z2642 u116 116) u123 123),Z3854⟩,⟨(R u21 Z1085 21),(R u101 Z1894 101),(R u121 Z2941 121),Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),Z1905,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4089,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1315,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3417⟩,⟨(R Z723 u74 74),Z1516,(R Z2406 u15 15),Z3652⟩,⟨Z945,Z1653,Z2651,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1156 85),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨(R Z379 u16 16),(R Z4130 u60 60),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1372,(R (R Z2274 u76 76) u100 100),Z3508⟩,⟨(R u79 Z807 79),Z1542,(R u79 Z2427 79),Z3718⟩,⟨Z982,(R u36 Z1724 36),(R Z2777 u56 56),Z3903⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4047 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1206 u56 56),(R u101 Z1999 101),Z3211⟩,⟨⟨(R u12 (R u10 Z473 10) 12),Z4148,(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,Z1435,Z2343,Z3551⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1574 u15 15),Z2488,Z3762⟩,⟨Z1029,Z1783,(R Z2830 u56 56),Z3947⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,Z1229,Z2064,Z3321⟩,⟨(R u79 Z656 79),(R u85 Z1487 85),Z2370,Z3608⟩,⟨Z923,Z1597,Z2594,Z3816⟩,⟨(R u85 Z1066 85),(R (R u36 Z1842 36) u44 44),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4013,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R u37 Z1909 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z332,Z4093,Z332,Z332⟩,(R (R Z1337 u74 74) u122 122),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3436⟩,⟨(R u79 Z757 79),Z1525,(R u79 Z2412 79),Z3658⟩,⟨Z957,(R Z1657 u128 128),(R u37 (R u21 Z2716 21) 37),Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R Z1390 u123 123),(R u37 Z2287 37),Z3514⟩,⟨Z817,Z1546,(R (R Z2456 u44 44) u64 64),Z3724⟩,⟨Z988,(R u106 Z1756 106),(R u120 Z2793 120),Z3909⟩⟩,⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1216,(R u36 Z2016 36),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z554,Z4153,Z554,Z554⟩,(R Z1444 u76 76),(R Z2351 u42 42),Z3568⟩,⟨Z895,(R u79 Z1582 79),Z2541,Z3776⟩,⟨(R Z1039 u116 116),Z1809,(R u120 Z2840 120),Z3953⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4072,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2093 106) 121),Z3327⟩,⟨Z671,Z1496,(R u106 Z2374 106),Z3614⟩,⟨Z927,Z1606,(R Z2615 u59 59),Z3823⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1878 37),(R u57 Z2925 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z1931,(R u57 Z3112 57)⟩,⟨⟨Z345,Z4100,Z345,Z345⟩,Z1341,(R Z2217 u123 123),Z3458⟩,⟨(R u79 Z771 79),Z1532,Z2416,Z3665⟩,⟨Z968,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3883⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4036,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u37 Z1972 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1421,(R u101 Z2317 101),Z3521⟩,⟨(R Z829 u76 76),Z1553,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3749⟩,⟨(R Z1011 u28 28),Z1765,Z2797,Z3916⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4057,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1220,(R u36 Z2029 36),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z558,Z4159,Z558,Z558⟩,(R u21 Z1449 21),Z2359,Z3574⟩,⟨Z901,Z1586,(R Z2567 u58 58),Z3783⟩,⟨(R u21 Z1045 21),(R Z1813 u100 100),Z2850,(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z284,Z4077,Z284,Z284⟩,(R u121 Z1268 121),(R u121 Z2106 121),Z3335⟩,⟨Z705,Z1504,Z2383,Z3618⟩,⟨Z931,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2636,Z3833⟩,⟨(R u21 Z1080 21),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨Z372,Z4125,Z372,Z372⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u106 Z2250 106),Z3500⟩,⟨(R u79 Z775 79),Z1538,(R u79 Z2421 79),Z3672⟩,⟨Z972,(R u101 (R u65 Z1698 65) 101),Z2770,Z3899⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,(R u101 Z1995 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4143,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1427,Z2329,Z3528⟩,⟨(R u21 (R u1 Z847 1) 21),Z1560,(R Z2484 u128 128),Z3758⟩,⟨Z1017,(R u36 Z1773 36),Z2823,Z3943⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4062 u60 60),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u120 Z1224 120),(R u120 Z2051 120),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z647 79),(R Z4166 u60 60),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u85 Z1475 85),(R u106 Z2366 106),Z3579⟩,⟨Z906,(R u79 Z1591 79),(R (R Z2589 u116 116) u122 122),Z3789⟩,⟨(R u85 Z1060 85),(R u36 Z1825 36),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3982⟩⟩,⟨⟨⟨Z290,Z4085,Z290,Z290⟩,Z1282,(R u106 Z2154 106),Z3384⟩,⟨(R Z719 u74 74),Z1512,Z2390,Z3637⟩,⟨Z936,Z1637,(R (R Z2644 u116 116) u123 123),Z3861⟩,⟨Z1102,(R u101 Z1895 101),(R u121 Z2942 121),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
