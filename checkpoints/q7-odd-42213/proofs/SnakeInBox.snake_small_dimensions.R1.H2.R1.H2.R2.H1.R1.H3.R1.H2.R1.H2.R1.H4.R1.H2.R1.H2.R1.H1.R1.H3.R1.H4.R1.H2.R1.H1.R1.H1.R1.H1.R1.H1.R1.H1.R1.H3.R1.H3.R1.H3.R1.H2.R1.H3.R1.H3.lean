import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2690195 : Store4 := (node (node (node (node (node (lf 57349) (lf 1433773) (lf 132505178595473) (lf 7449862207)) (node (lf 9731907717) (lf 16174686353) (lf 53332690034775) (lf 3293515)) (node (lf 47830433718279) (lf 516143) (lf 9076843046387410583718) (lf 15033679968)) (node (lf 1351843) (lf 647245) (lf 62129856716849) (lf 16644595832))) (node (node (lf 1089541) (lf 11879686309) (lf 1794259) (lf 3293443)) (node (lf 113809185431687) (lf 32988906012692) (lf 1008928926708973726) (lf 3342691)) (node (lf 963857191810515078) (lf 140750240546992) (lf 16712016101) (lf 14362632278)) (node (lf 99517145063557) (lf 6241787981) (lf 9445818464106941382832) (lf 15772450916))) (node (node (lf 7231862348606289805445) (lf 4228243471) (lf 51682885648454) (lf 3309861)) (node (lf 10403094675) (lf 4161060886) (lf 1153045214564942032) (lf 98965710602256)) (node (lf 1269787) (lf 1613957) (lf 7584194661) (lf 117659019165736)) (node (lf 6912598055) (lf 1695823) (lf 2056403) (lf 6912598055))) (node (node (lf 13356032135) (lf 62125695672361) (lf 14967087323) (lf 3309885)) (node (lf 1220755) (lf 12685107379) (lf 8707908163813707907236) (lf 13087473688)) (node (lf 120958896734348) (lf 127008023109831) (lf 62129856897071) (lf 131953475846196)) (node (lf 26391030841352) (lf 16040845519) (lf 141303956300009) (lf 26391030841352)))) (node (node (node (lf 286727) (lf 1433763) (lf 132506252353741) (lf 7382745150)) (node (lf 92919001391241) (lf 3959857203) (lf 6510338127) (lf 3293521)) (node (lf 10256777027746147745798) (lf 12819341489) (lf 136904835916005) (lf 1925278)) (node (lf 1351717) (lf 1695949) (lf 62129789599792) (lf 14362173526))) (node (node (lf 2483134469) (lf 11611185293) (lf 14698569875) (lf 3293449)) (node (lf 927837190414786694) (lf 101716973625493) (lf 1843297) (lf 3244399)) (node (lf 18143619768329) (lf 581699) (lf 16175145129) (lf 15302156388)) (node (lf 125905692565637) (lf 7315628109) (lf 679987) (lf 15772467302))) (node (node (lf 4764803079) (lf 12819243183) (lf 135804653068439) (lf 3326247)) (node (lf 12013756563) (lf 136901614280873) (lf 6913040483) (lf 125353990062096)) (node (lf 14698143899) (lf 15369543813) (lf 7584194605) (lf 11275165736)) (node (lf 127005338443943) (lf 6375989319) (lf 1728691) (lf 127005338443943))) (node (node (lf 22541666164743) (lf 11216124826914795126800) (lf 1810525) (lf 3195205)) (node (lf 1253525) (lf 9224227824150620029082) (lf 1892455) (lf 126454038577176)) (node (lf 999886538786652302) (lf 14027382981) (lf 7449927727) (lf 15033983072)) (node (lf 97318121808009) (lf 62128917192783) (lf 1153058410315284712) (lf 97318121808009)))) (node (node (node (lf 1335429) (lf 1925307) (lf 16174948497) (lf 17248952545)) (node (lf 9731940485) (lf 12550840499) (lf 123710025195735) (lf 3277139)) (node (lf 118208171548823) (lf 12685090993) (lf 16175145191) (lf 11275624488)) (node (lf 29139809902597) (lf 1695939) (lf 132507057856721) (lf 125359358771296))) (node (node (lf 11074084997) (lf 15906218125) (lf 134155184259268) (lf 3326229)) (node (lf 936828446616682632) (lf 9002839869819446395028) (lf 53332555735073) (lf 3252619)) (node (lf 17593863929864) (lf 1630403) (lf 893035) (lf 1335403)) (node (lf 8412526037914533249156) (lf 14027432077) (lf 2007267) (lf 16108052592))) (node (node (lf 10134560903) (lf 16040452263) (lf 1108003719927611542) (lf 3260715)) (node (lf 29138736029715) (lf 16711622809) (lf 59930162520101) (lf 131951059927056)) (node (lf 14832328853) (lf 12027664488512300269574) (lf 132507057823949) (lf 12080144436)) (node (lf 1035923583015338118) (lf 4058707078566841466894) (lf 16712114357) (lf 1035923583015338118))) (node (node (lf 9740061023700435124228) (lf 16174686383) (lf 15101305051) (lf 3211591)) (node (lf 12147925125) (lf 1423171021246464044) (lf 60480052543558) (lf 136349643374616)) (node (lf 53328528744465) (lf 14027366537) (lf 132507191861423) (lf 15436636262)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 1153058410180968632) (lf 8560081976655523119240)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 5839151123) (lf 3195139)) (node (lf 13758734477) (lf 1482805) (lf 123710025097375) (lf 3293535)) (node (lf 711652314142883974) (lf 104466222612656) (lf 15638257833) (lf 1597475)) (node (lf 55528894275589) (lf 1925339) (lf 9445818464107210014928) (lf 131956428636256))) (node (node (lf 13221601413) (lf 7449485359) (lf 1098999269451923604) (lf 3293473)) (node (lf 1204243) (lf 4228177943) (lf 53332488618016) (lf 10604380176)) (node (lf 101165338640532) (lf 1459208065340948484) (lf 1958123) (lf 16644333688)) (node (lf 56628003282983) (lf 15906611405) (lf 2023651) (lf 56628003282983))) (node (node (lf 11208351879) (lf 8781505959783715618958) (lf 6376104027) (lf 3211569)) (node (lf 10268876947) (lf 4228358203) (lf 59380406452260) (lf 10939990040)) (node (lf 103364428988556) (lf 13893165191) (lf 1067481769849749676) (lf 125356405981236)) (node (lf 26940786663433) (lf 14027448463) (lf 16712130791) (lf 26940786663433))) (node (node (lf 92919001325703) (lf 16174686381) (lf 1843421) (lf 3162443)) (node (lf 1237015) (lf 1548461) (lf 128108608413863) (lf 12080889908)) (node (lf 303139) (lf 1044949476048404616) (lf 1076488969238724782) (lf 1925315)) (node (lf 368675) (lf 16174948559) (lf 884796) (lf 368675))))) (node (node (node (node (lf 155653) (lf 1417379) (lf 15101206733) (lf 901214)) (node (lf 92919001325701) (lf 8855234388183685070992) (lf 6510338139) (lf 3342667)) (node (lf 5838675991) (lf 12819325087) (lf 9076870068535266164902) (lf 15302115428)) (node (lf 1368227) (lf 745549) (lf 62129722499121) (lf 123159664394326))) (node (node (lf 1409359877) (lf 12685025453) (lf 1728659) (lf 3326211)) (node (lf 96217938927759) (lf 29140413874196) (lf 1008928926708908190) (lf 3309933)) (node (lf 1253401) (lf 140750106329264) (lf 15638241449) (lf 15033172003)) (node (lf 125906229469349) (lf 7315529805) (lf 9445818463007429755056) (lf 131956697071716))) (node (node (lf 1105927) (lf 7449600047) (lf 51682885648406) (lf 3211559)) (node (lf 12013707411) (lf 12416622761) (lf 140752589668560) (lf 13087408144)) (node (lf 155037179535378) (lf 15369543813) (lf 62129722662989) (lf 123156577386536)) (node (lf 6912532487) (lf 5436465223) (lf 2056371) (lf 6912532487))) (node (node (lf 7305658333200028598407) (lf 62125695672337) (lf 14832853147) (lf 3326269)) (node (lf 12147925139) (lf 16845873339) (lf 9003056068993060733092) (lf 117657945423896)) (node (lf 122606218076311) (lf 127007486173319) (lf 7584211023) (lf 14362001475)) (node (lf 26391030824968) (lf 14966972559) (lf 141303956299961) (lf 26391030824968)))) (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 132505178579089) (lf 141303956250849)) (node (lf 10268844169) (lf 3557187603) (lf 6376087639) (lf 3342673)) (node (lf 87421443301523) (lf 12819308721) (lf 15638257893) (lf 16107421808)) (node (lf 29140078370853) (lf 1679555) (lf 62129655382064) (lf 15772336214))) (node (node (lf 2483200005) (lf 15906218149) (lf 14832787605) (lf 3293455)) (node (lf 44533509529617) (lf 6936804533563976614036) (lf 53332690051153) (lf 3285391)) (node (lf 17593863946260) (lf 680003) (lf 16712016041) (lf 15435874339)) (node (lf 125906229436549) (lf 14027432133) (lf 6577340466) (lf 131956831289446))) (node (node (lf 2617434119) (lf 16040468655) (lf 1108007568553951430) (lf 3162411)) (node (lf 14161240211) (lf 136901614280857) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 14698111123) (lf 1630279) (lf 7315693645) (lf 15771959336)) (node (lf 127004935774343) (lf 7449731143) (lf 9224480056518695862450) (lf 127004935774343))) (node (node (lf 13745036271621) (lf 11879702697) (lf 6510321755) (lf 3227973)) (node (lf 99516071190661) (lf 1548349) (lf 61029808365607) (lf 10201423896)) (node (lf 999903581552459926) (lf 15638077639) (lf 110620845065368920025317422) (lf 15301640259)) (node (lf 128104984289445) (lf 62128917192781) (lf 1153058410315284664) (lf 128104984289445)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 8855446076609906966672) (lf 141303889133792)) (node (lf 11611021453) (lf 12148170899) (lf 123710025195679) (lf 3293523)) (node (lf 118207768879239) (lf 17248526521) (lf 132506789404841) (lf 12080021539)) (node (lf 55528894308389) (lf 1794255) (lf 132507057856689) (lf 126458870415456))) (node (node (lf 13221568645) (lf 1433647) (lf 120960373522580) (lf 3277079)) (node (lf 936845489248256140) (lf 9002857884217955877012) (lf 53332622934096) (lf 3187075)) (node (lf 84122774184073) (lf 1728707) (lf 909419) (lf 1925283)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 2007251) (lf 16643981419))) (node (node (lf 11208302727) (lf 12819226767) (lf 1108007568553853078) (lf 3309867)) (node (lf 29138736029701) (lf 136901614182553) (lf 59380406698052) (lf 136349106503696)) (node (lf 12684845197) (lf 12027736546106338197510) (lf 132507057823917) (lf 13087703092)) (node (lf 1384489) (lf 14027448519) (lf 2007269) (lf 1384489))) (node (node (lf 84122371432583) (lf 132503030849681) (lf 15101305051) (lf 3227975)) (node (lf 1220741) (lf 12685107381) (lf 60480052543526) (lf 1294371)) (node (lf 158331889188880) (lf 15638077577) (lf 131407143362735) (lf 876611)) (node (lf 8560118005452542083208) (lf 12396644407632502292496) (lf 138004414546106) (lf 8560118005452542083208)))) (node (node (node (lf 1335443) (lf 4094009381) (lf 6107586579) (lf 3227907)) (node (lf 918828891648401540) (lf 33538661834789) (lf 122610245099679) (lf 3318163)) (node (lf 963857191877664914) (lf 1153025970829459632) (lf 136905372803301) (lf 1335363)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 9445818464107210014896) (lf 136354475212896))) (node (node (lf 11074183301) (lf 4228243495) (lf 134155184144532) (lf 3326241)) (node (lf 1543675923) (lf 4161159206) (lf 1153045214564942032) (lf 9663963152)) (node (lf 828746454143238280) (lf 1679557) (lf 1925347) (lf 98967321215016)) (node (lf 2751782919) (lf 14832738445) (lf 2023635) (lf 2751782919))) (node (node (lf 13355835527) (lf 1450033) (lf 6241869907) (lf 3326257)) (node (lf 99516071190675) (lf 4094124083) (lf 128108474179749) (lf 92369177608216)) (node (lf 120956615032972) (lf 15503909063) (lf 1957999) (lf 126455917625396)) (node (lf 26940786647049) (lf 14966972615) (lf 16712130775) (lf 26940786647049))) (node (node (lf 10268778631) (lf 11879653521) (lf 15101305037) (lf 3195211)) (node (lf 1677910035) (lf 12685058221) (lf 9076870068535266394310) (lf 1294403)) (node (lf 319523) (lf 127556637982856) (lf 1974385) (lf 16107044931)) (node (lf 385059) (lf 14027448465) (lf 753724) (lf 385059))))) (node (node (node (node (lf 286725) (lf 1532077) (lf 16174948557) (lf 901182)) (node (lf 10268778629) (lf 1466419) (lf 53332690001999) (lf 3211601)) (node (lf 5838659603) (lf 12819226783) (lf 9076870067985174806694) (lf 15436333158)) (node (lf 1466531) (lf 745551) (lf 62129789829200) (lf 125358687682646))) (node (node (lf 2483101701) (lf 15906250925) (lf 14698602707) (lf 3350935)) (node (lf 113810124972175) (lf 32988905898004) (lf 1008928926440472734) (lf 3342701)) (node (lf 18143619768341) (lf 1597507) (lf 16712081641) (lf 15033720928)) (node (lf 125905424130181) (lf 6241755205) (lf 811091) (lf 136354743648356))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 47834259308566) (lf 3227943)) (node (lf 10403111059) (lf 12416622745) (lf 140752589652176) (lf 117657408552976)) (node (lf 10671579283) (lf 15369609413) (lf 62129722662957) (lf 125355600674856)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 1859795) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 62125695639569) (lf 14967070875) (lf 3350935)) (node (lf 10268876933) (lf 12550824091) (lf 9003074083391570215076) (lf 123155503644696)) (node (lf 122606218043535) (lf 127008023044231) (lf 7584210991) (lf 14362894422)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 141303956283577) (lf 97318121824421)))) (node (node (node (lf 1106053) (lf 1925295) (lf 16175079633) (lf 17249018097)) (node (lf 11342585993) (lf 483379) (lf 6376054863) (lf 3162451)) (node (lf 118207768879251) (lf 17248542905) (lf 128108608659625) (lf 16644292728)) (node (lf 24741763391493) (lf 1794253) (lf 141303419363537) (lf 131955757547606))) (node (node (lf 4630683653) (lf 12684992653) (lf 14832672917) (lf 3178773)) (node (lf 2951695233922430500872) (lf 9002857885867424759972) (lf 53332690051105) (lf 3309935)) (node (lf 13745371906056) (lf 811075) (lf 9150666052579048063144) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 2023669) (lf 136354877866086))) (node (node (lf 4764917767) (lf 12819226791) (lf 999917328870719638) (lf 3195179)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 15504023779) (lf 9664552976)) (node (lf 102815008776339) (lf 56630687948871) (lf 7315693613) (lf 131952670539816)) (node (lf 783718705347707014) (lf 7449862223) (lf 16712114405) (lf 783718705347707014))) (node (node (lf 22541666164741) (lf 97318524493969) (lf 6510321741) (lf 3342661)) (node (lf 10268876933) (lf 4094124085) (lf 56631493189671) (lf 15771828248)) (node (lf 999903581552459918) (lf 15637995657) (lf 132507192058063) (lf 15302418532)) (node (lf 6789194545579406164104) (lf 53331750395921) (lf 1121531563521933496) (lf 6789194545579406164104)))) (node (node (node (lf 1204359) (lf 1417261) (lf 1728595) (lf 3162371)) (node (lf 13758505101) (lf 12550824083) (lf 123710025162959) (lf 3178845)) (node (lf 118208171532435) (lf 17248526513) (lf 16712016103) (lf 12080930868)) (node (lf 55528088969221) (lf 1925327) (lf 141303419314385) (lf 15033262176))) (node (node (lf 10000375941) (lf 3288719399) (lf 134155184259220) (lf 3244315)) (node (lf 936845489248256136) (lf 9002857885867424645268) (lf 53332622934048) (lf 3219847)) (node (lf 828746454143238280) (lf 1859779) (lf 876643) (lf 16107044899)) (node (lf 1368103) (lf 15906480325) (lf 2007219) (lf 16644923512))) (node (node (lf 13355786375) (lf 16040583343) (lf 9076798001593970114710) (lf 3326251)) (node (lf 1243006692703223812) (lf 1116994424494424216) (lf 59380406698020) (lf 10604445720)) (node (lf 14832328845) (lf 14430101703) (lf 132507057627309) (lf 117659824472116)) (node (lf 26940786663461) (lf 14966989007) (lf 16443547829) (lf 26940786663461))) (node (node (lf 92918464454791) (lf 11879686313) (lf 1810651) (lf 3293511)) (node (lf 1482901) (lf 1548475) (lf 56631426072614) (lf 1335454)) (node (lf 158336117121040) (lf 127557309087940) (lf 1080995317913796814) (lf 1925187)) (node (lf 8560118009301034123400) (lf 12396716465226540220432) (lf 7315628093) (lf 8560118009301034123400)))) (node (node (node (lf 1597587) (lf 7315234853) (lf 12470404365078690807826) (lf 3252619)) (node (lf 1216014783430647814) (lf 33538661720085) (lf 122609976598687) (lf 3162467)) (node (lf 963853893275631750) (lf 140750240579768) (lf 16175145189) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 8892402629997261095088) (lf 126459138850916))) (node (node (lf 13221666949) (lf 3154436111) (lf 1761367) (lf 3178789)) (node (lf 5570207763) (lf 4161159190) (lf 123709958095056) (lf 10939924496)) (node (lf 101165338640520) (lf 15369609413) (lf 2056427) (lf 11274838056)) (node (lf 6912548903) (lf 15906480269) (lf 2023603) (lf 6912548903))) (node (node (lf 11208417415) (lf 62125695688745) (lf 6376087635) (lf 3178813)) (node (lf 10268876947) (lf 279256166205636634) (lf 9003074085041039229124) (lf 98966247473176)) (node (lf 120958896783508) (lf 14430036103) (lf 7584211047) (lf 12080472116)) (node (lf 26391030841380) (lf 16040714439) (lf 16577781975) (lf 26391030841380))) (node (node (lf 11342520455) (lf 16174686377) (lf 1810637) (lf 3244363)) (node (lf 47830433718291) (lf 1564735) (lf 9076870068535266394278) (lf 1597598)) (node (lf 417827) (lf 127557309087880) (lf 62129856946257) (lf 16107724912)) (node (lf 483375) (lf 132506252353743) (lf 7248511036) (lf 483375))))) (node (node (node (node (lf 155655) (lf 1925293) (lf 14027432081) (lf 770110)) (node (lf 11342520453) (lf 434227) (lf 6510338135) (lf 3244369)) (node (lf 5838659591) (lf 105015844126878) (lf 132506789404901) (lf 1294443)) (node (lf 1859747) (lf 12175328519692063703106) (lf 62129789829168) (lf 126458199326806))) (node (node (lf 4630585349) (lf 12684992677) (lf 14430134419) (lf 3178761)) (node (lf 113810124955783) (lf 101716973740197) (lf 1004422578034032798) (lf 3211631)) (node (lf 13745439023113) (lf 565315) (lf 136905372803241) (lf 15301640227)) (node (lf 125906229502117) (lf 7315497029) (lf 811059) (lf 15435915366))) (node (node (lf 2617319431) (lf 11879702695) (lf 51682885550102) (lf 3309863)) (node (lf 12013723795) (lf 16711622837) (lf 1859683) (lf 123154966773776)) (node (lf 12550660251) (lf 13758931077) (lf 7584194637) (lf 126455112319016)) (node (lf 96218610196615) (lf 7449747535) (lf 1859763) (lf 96218610196615))) (node (node (lf 13745036271623) (lf 11215841098488869093392) (lf 9224371956933029675162) (lf 3178821)) (node (lf 12147957909) (lf 16845856923) (lf 9003074085041038983332) (lf 125354526933016)) (node (lf 855771350710796430) (lf 8486466157489704943750) (lf 7449927759) (lf 15033172035)) (node (lf 128104984289447) (lf 1712209) (lf 141303956185273) (lf 128104984289447)))) (node (node (node (lf 1204357) (lf 1532067) (lf 15101206673) (lf 17249018081)) (node (lf 11342651529) (lf 417811) (lf 12913153249393756520526) (lf 3227987)) (node (lf 87421443301511) (lf 17248542897) (lf 136905372803303) (lf 11274616867)) (node (lf 55528357437477) (lf 1925325) (lf 141303419347177) (lf 136353804124246))) (node (node (lf 10000343173) (lf 15906349229) (lf 16443482261) (lf 3277077)) (node (lf 792713258540826760) (lf 9002857885867424759956) (lf 53332689952801) (lf 3342703)) (node (lf 17593863946248) (lf 1614019) (lf 1925227) (lf 1925155)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 2056437) (lf 16107044971))) (node (node (lf 4765048839) (lf 11745419407) (lf 1108007568553951382) (lf 3244331)) (node (lf 1220629) (lf 16711622825) (lf 1876069) (lf 15771762704)) (node (lf 10403094669) (lf 56630687883271) (lf 110016382146554406048989228) (lf 136350717116456)) (node (lf 1035920284480454790) (lf 7449731087) (lf 2040053) (lf 1035920284480454790))) (node (node (lf 22541666230281) (lf 11879702673) (lf 1567305453124927564) (lf 3162439)) (node (lf 12147957909) (lf 4094074925) (lf 61029808136231) (lf 131951596797976)) (node (lf 999903581552427150) (lf 15638077637) (lf 132507192058031) (lf 15435874371)) (node (lf 8560118009301034123428) (lf 62127843418129) (lf 1153058410315186360) (lf 8560118009301034123428)))) (node (node (node (lf 1335431) (lf 4094042157) (lf 6107619411) (lf 3187075)) (node (lf 11610988677) (lf 837768498751226002) (lf 123710025162911) (lf 3211615)) (node (lf 118208171532423) (lf 17248493745) (lf 136904835915945) (lf 548899)) (node (lf 55528894341157) (lf 1794243) (lf 141303419314353) (lf 15772418144))) (node (node (lf 11074117765) (lf 4228259887) (lf 134154513055892) (lf 3178785)) (node (lf 936845489248239752) (lf 4228276263) (lf 53332622835744) (lf 83572547584016)) (node (lf 84122707067016) (lf 1613893) (lf 1941739) (lf 16107462768)) (node (lf 3154452519) (lf 13758931085) (lf 2056439) (lf 136355548954736))) (node (node (lf 10134610055) (lf 16040452239) (lf 1794139) (lf 3178801)) (node (lf 1243022085866012676) (lf 1531963) (lf 55531914428452) (lf 10200834072)) (node (lf 12684796045) (lf 15503843527) (lf 1080994218401956012) (lf 123157382692916)) (node (lf 22542605918217) (lf 16040730831) (lf 2007221) (lf 22542605918217))) (node (node (lf 9731907719) (lf 11879686289) (lf 15101305037) (lf 3342663)) (node (lf 12147925125) (lf 1548469) (lf 60480052314150) (lf 11275583528)) (node (lf 1335331) (lf 114362498449544) (lf 1080995317913600174) (lf 1597547)) (node (lf 8560118009301034107016) (lf 15101206735) (lf 884828) (lf 8560118009301034107016)))) (node (node (node (lf 873787397950718084) (lf 7315365933) (lf 1761491) (lf 3260675)) (node (lf 87420906365063) (lf 32988906012708) (lf 1008928926708973774) (lf 3228003)) (node (lf 963857191877664902) (lf 140750240579760) (lf 132506789388457) (lf 14362001443)) (node (lf 99517413531813) (lf 5436448837) (lf 9445818464107209818288) (lf 15301697636))) (node (node (lf 13221798021) (lf 7449468967) (lf 52232641470535) (lf 3227941)) (node (lf 10134659219) (lf 3355754518) (lf 140752589668572) (lf 92368640737296)) (node (lf 101165338624136) (lf 1876165) (lf 1941613) (lf 13087604776)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 2056419) (lf 56627600613383))) (node (node (lf 13355901063) (lf 62125695688721) (lf 423388948615282714) (lf 3195197)) (node (lf 12147925139) (lf 12819341499) (lf 9003074085041039229092) (lf 10201096216)) (node (lf 120958896783500) (lf 15503777927) (lf 62129856897103) (lf 15772057652)) (node (lf 22542538801160) (lf 13893165199) (lf 2039929) (lf 22542538801160))) (node (node (lf 84122371432581) (lf 132503030800529) (lf 1826911) (lf 3260747)) (node (lf 1677910023) (lf 516155) (lf 8781695141208057757862) (lf 14362591318)) (node (lf 811043) (lf 127557309071496) (lf 62129856946225) (lf 16643981379)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 7248511036) (lf 10994736881380318609442))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ee61a684850881 0xaae15585b50569 0x26a15ac0f10342 0xb1415747bb876e) (w 0x16c427347bd85ee 0x6dc15d44e189c2 0x193c0ce81ff0602 0x186c30b861d0c7a)) (q (w 0x13f2273c00b0c2a 0x4aa3dfc5bd0b8e 0x157430247c18206 0x1264249839a8f87) (w 0x1f1e2d484428f8b 0x10d401e80e1003d 0x16cc21947c98862 0x170421a44338876))) (q (q (w 0x170614382bc8877 0x1f2e085810f003d 0x113622685bb08a5 0x10da229c49506aa) (w 0x1f3e07b87cd8682 0x1f4618183050425 0x4f23e9c4c909e1 0x16b42f747d5859a)) (q (w 0x17c616885ef8be2 0x1d3a3ebc6b50cf5 0x17a23ecc2d1059a 0x14ac2f747db8b9e) (w 0x1f7e29184dc8fbb 0x1bc23f0c35b08a1 0x1f8e3ec86db059e 0xa8a1e7c3cf0c05)))) (q (q (q (w 0x125c22747e58046 0x1fa619d84308fcf 0xaba3f5c35d0899 0x9d410947ed8b7a) (w 0x1fc616686f68fdf 0xaea3f9c2870545 0x10ca11ec241047a 0xb3439d47f58676)) (q (w 0x3bc3b047f7858a 0x194c34d86808ff3 0x17aa3fdc1ff070e 0xa4c15747fd8bb6) (w 0x14ac2f647ff81c6 0x200e1ae801e9003 0x1952402c19f0555 0x10d232ac1ff0c4a))) (q (q (w 0x169c26b4807883e 0x202e07481369013 0xe6a406c55d0c11 0xdf2407c47508fa) (w 0x7a408c37b0756 0x114239cc7390f02 0x384219478186ba 0x1612409c33b08fa)) (q (w 0x205e2a088158aba 0x7ca401c3311005 0x59a40cc1810306 0x194c0ff481b8182) (w 0x14640e581f48ca7 0x207e1da8598903b 0xf6c23083b30735 0x119a410c4c3098a))))) (q (q (q (q (w 0x4fa0a5c4290296 0x1bf400f442981ce 0x44c08686fd8dea 0x1f2c37f48238222) (w 0x1f2e41187210eca 0x2096294827d03e9 0x10ca3e4c80f0f91 0x7c23e833b01e6)) (q (w 0x1f2421084230736 0x209e23e87f4901f 0xdfa414c08b026d 0x17e2415c3e700ca) (w 0x39409f482d8a7e 0xf6c232849e905f 0x138a418c16f02ce 0x121c2204833867e))) (q (q (w 0xcc41ab880e906b 0x173c37680610306 0xe1c3eb86a6906f 0x1ac430d48398ad6) (w 0x20f6005864f1077 0x1374271822b0aad 0x2c41d867c907f 0x11b4259483b870e)) (q (w 0x210e1a4883e9083 0x119a422c287053d 0x169c15d48478292 0x212e14382ba9093) (w 0x188a426c19309ad 0x31408e46238c4a 0x18960c981dc823b 0x1362427c5d90bd1)))) (q (q (q (w 0xbac18f48518326 0x1684112859890a7 0x111a42ac5990ab2 0x216624388578206) (w 0x1f4242dc5490bf1 0x2176191832105f2 0x2a42fc3f1096d 0x137230dc61d0c36)) (q (w 0xebc2ac461d8b9a 0x4ba430c59b0b42 0x121c37f486380de 0x219e1d385f690cb) (w 0x1812434c1c90425 0x20f40ff486b85fa 0x193e32781fe907b 0x84a33ec67d070d))) (q (q (w 0xaba436c2fb05e6 0xa141594227844e 0x185c30a800a90df 0x185e0a2816a8c2b) (w 0x111a438c1030889 0x15042fb487381f2 0x21de16385ec90eb 0x12d243cc0cf0255)) (q (w 0xa1c15f487b890e 0x33c234843490fb 0x22061a484e290ff 0x77a441c0d30261) (w 0x8343e448858326 0x60c19882cf039a 0x17b420f85cf00c2 0x173c27c85d906c2)))))) (q (q (q (q (q (w 0x60c198880e8f93 0x203e3c585cf00c2 0x203a443c14502b9 0x20dc3e4885906ae) (w 0x24c05947c98696 0x20de1dc8430901f 0x1d02444c3490865 0x514066488b890e)) (q (w 0x5b408e816e911b 0x1f2616887c8823b 0x17b203fc07f0161 0x5240ae488f8b9e) (w 0x224e0a281669123 0x113a44ac0c102d1 0xb942e54897883e 0xbbc2fc42e585ce))) (q (q (w 0x1f5c34b42e78a92 0x24403f4697870e 0x1f5e12780a880ff 0xb4c44cc08f027d) (w 0x22762e885ec9137 0x176427c87c9111d 0xbd417c821289f3 0x227e2b286028f93)) (q (w 0x137a450c4970979 0xcdc21943b5876a 0x2296018837e9147 0x1352453c41f086d) (w 0x13c2454c2a30b4e 0x2d2455c4450b4a 0x157430148ad8146 0xdec206852c915f)))) (q (q (q (w 0x173c2f5452d86ee 0x142426685009163 0x125422548b38bb2 0x1094248844a916b) (w 0x22e626484f2916f 0x1a14334c6b50cd1 0xa440d782ac9177 0x6241554205840a)) (q (w 0x22fe1ee8576917b 0x23062b385690ff5 0x13da461c5a509e9 0x231e2ae88c5837a) (w 0x13ca464c55d1171 0x157427848cb8aba 0x233e2ae8586919b 0x1ec2468c4030989))) (q (q (w 0x1f1437c48d38a4a 0x1f423e2c7530ebe 0x235618e832304f2 0x235e1fe84950985) (w 0x12fa46cc47b0989 0x237624888db88e6 0x17e246fc085105d 0xbc09c48e18a82)) (q (w 0x17342f648e3827a 0xc8c13b87d091cb 0x230c22248e7863a 0x23a60a382e89187) (w 0x23ae01780310555 0x1402476c14702b9 0x3bc21b48ef80aa 0x23ce01984e291e3))))) (q (q (q (q (w 0x23d62d885c70561 0x23de2eb841f11e1 0x1132311c6230015 0x177428048f98922) (w 0x23f604f80b491f7 0x23fe2ea81ab0561 0xac2480c35f06f9 0x340904227844e)) (q (w 0xbac45e400f801e 0x22f601b81608243 0xf92481c4c909e9 0xcfc0d74905814a) (w 0xdf2483c2b1086e 0x46a484c40d0a22 0x242200ac11f002a 0xd2c1bb411b86be))) (q (q (w 0xdc11481ae823f 0x1eee01c87ba9217 0x242a3ebc0590fad 0x60c0e7490b8302) (w 0xa5e0c28296839f 0x15e22f9c53d0be5 0x14e42ba45798a72 0xd9e19883668aeb)) (q (w 0x7420e6c1830399 0x14e42bb41d18306 0x155e29b85568aef 0x6ba2acc5370ab1) (w 0x6040d641af8302 0x6c60c081b0835b 0x1f6a0d9c1810365 0x176c447490d8bb6)))) (q (q (q (w 0x22fe29c88be921f 0x153a3dec0e70f79 0x5ec0e2454f8a62 0x1076195841c838b) (w 0xd4a1a8c32906a1 0x5e40cd43538652 0xce619383388337 0x132a2b5c5330ad5)) (q (w 0x5e40ce44cb8a6a 0x10a61628428833b 0x20ca40ec07d1039 0x174c44048338ba6) (w 0x23c62eb88f09103 0x812410c32f1041 0x12341e74205841e 0x210e2e98842879f))) (q (q (w 0x139a460c5331181 0x188400544e782f2 0x186630c800a8c43 0x7fa005c61f0015) (w 0x19340ff461f8c96 0x7fe32881fe8c97 0xe1a326c679070d 0x19fc1c346518cf6)) (q (w 0x19ee34083868cf3 0x10721c3c683070d 0x1a3c20e467f8d26 0x1a0e348841c8d03) (w 0x132a20ec68d0839 0x1a84265468d8d3e 0x132e34e84ca8d1f 0x187a337c6b30cdd))))))) (q (q (q (q (q (q (w 0x1acc326461f8d66 0x1076359841c8c9b 0x197a265c6b30995 0x1ad430c465f8d6a) (w 0x192e35a864a8c33 0x18fa328c6b50ca1 0x1ac4322463f8d62 0x19ae358866a8c8b)) (q (w 0x1a02339c6b10ce5 0x1ac434646818d62 0x2e355800a8d1b 0x19e20ffc6ab03fd) (w 0x1a6c31446798d56 0x18ae34d862a8c53 0x19d231cc69b0c71 0x1a6c34446758d36))) (q (q (w 0x1a4634d86988d13 0x19ea310c69b0c41 0x1a6c33f467b8d36 0x192633286488cff) (w 0x198a318c6650c61 0x199431d46638cca 0x196e332865a8c77 0x7a332c779003d)) (q (w 0xccc00f43918722 0xcbe197801e8667 0x7a349c719003d 0xc9400f46998eee) (w 0xcc6198801e864b 0x7a19ac335003d 0xe5c00f438b8716 0x1a6e39f801e872f)))) (q (q (q (w 0x7a34ec76d003d 0x1d9400f469f8efa 0x1aae3b8801e8d43 0x7a358c6e1003d) (w 0x1d4c00f46b38ed2 0x7e361801e8d6b 0xe6a00ec01d0735 0x4c1cd46c38e3a)) (q (w 0x6600c839a8027 0x19921cdc7330d85 0x5dc34946658e66 0x1a6639886988d27) (w 0xcd2192c71b0649 0x5fc3474335830e 0x132e0bf84ca8d1f 0x1a6a346c17f0d19))) (q (q (w 0x1ca434e469b8e22 0x1a7e39b869e8d3b 0x1aaa350c7210d41 0x1b6435846ab8e5a) (w 0x1ace39286b28d63 0x7a35ac7150d69 0x64c454401f8d7a 0x64c404829e8d7b)) (q (w 0x1b8603d811a8d87 0x4c00c801d0e71 0x8840d947198f6a 0x72c28c881d03e6) (w 0x1cfe14382a08e3b 0x1d4e0d182930561 0x1d9606e80ed0d35 0x1da6206852906f9))))) (q (q (q (q (w 0x1db63b0855d0eb5 0x1dc6132806f03c5 0xaf23bbc193053d 0xec1564779850a) (w 0xce2102c2050522 0x11fc22a477d8cce 0x6e40df883c8f6b 0xa4410282ae8373)) (q (w 0x9dc1378212840b 0x78c03280b69013 0x20760e981891216 0xc62454c0fb0c35) (w 0x6f4279491185fa 0x1412489c4c90aba 0x120c303491586b6 0xfa41f58386922f))) (q (q (w 0x246e0de88b89233 0x247609782b903c1 0x247e29885330b0d 0x24860bd817903b9) (w 0x109c491c1150199 0x37c0a28293124b 0xc5c1028808924f 0x6542a1883a840b)) (q (w 0x1b403486229077 0xa3407d82bc9253 0x6ec0db86550c46 0x78c0f08195031e) (w 0x24b614782bc9257 0x24a4495492f81f6 0xf341c34929925e 0x24c62d482bc9257)))) (q (q (q (w 0x10d2317c00b0c5d 0x6f427a493381ea 0x38c07b8324926b 0x24e61ac8376926f) (w 0x24ee24e849b0e31 0x77a49ec4c91199 0x5f40bc82bf0252 0x6ec15f493f82f6)) (q (w 0x250e04080b69283 0x1dc47e49458122 0x4c1fd80b691fb 0x1c9a4a3c0910102) (w 0x25260bc817f09aa 0x1faa454c0ff1151 0x1504269494b822e 0x253e193832d129b))) (q (q (w 0xc9c196894d0ed5 0x254e29885f892a3 0x187c4aac65d05e1 0x16241e684b692af) (w 0x256648f8919070e 0x24ca4adc2d90c0d 0xc7a4aec41f0bae 0x11a44ae495f85fa)) (q (w 0x258e2a085f712c3 0x11f44a3894b0d39 0x1e8412d895d08ea 0xb643024965924e) (w 0x25a633d865312cf 0x160c259847f12c9 0x1c0c13286c90bee 0x1e024b1c96312c2)))))) (q (q (q (q (q (w 0x1b419c4781822e 0x19524b2c1e309b2 0x7f4178496b92b6 0x199c4b2818f12d6) (w 0x12ac4ac864d0cc6 0x23842fb846b0962 0x15042c583e907d6 0x11320fec91f1242)) (q (w 0xd7400c8663893a 0xd0434e8959822e 0x10d421b847508fa 0x3d449387a1083e) (w 0x7f44b5c5d70e06 0x7f614c895112c6 0x242c15985c90869 0x3d417b890b82c2))) (q (q (w 0x17dc4b1c4690bae 0x7f43c2854103a6 0x251447e873883fb 0x1f3e2eb87ce92db) (w 0x25be08a81170e71 0x18124b8c8750f49 0x18224b9c2370472 0x4c2304c2370472)) (q (w 0x187c32b4975819e 0xb426c497784d2 0x169c0ea82ba92f3 0x17741ad844a92f7) (w 0xce4311866c92fb 0x21ba4bfc327005a 0x196c1c3486f8312 0x85c298854b04d2)))) (q (q (q (w 0x120c24485f712e6 0xb6c2d549818bf6 0x1c5c3b9832d12ee 0x26044b982170656) (w 0x8dc15d47178bf6 0x260e29885f68ee7 0x16aa4c2c1710e2d 0x25a4146856b0992)) (q (w 0x1ab633d86ad0ff6 0x25a60bd817903bd 0x19e633c86830d59 0x135c2d585d710dd) (w 0x25fc33c832b065a 0x33c05d80ff12d2 0x1c5c0378131025e 0x25cc17582170a96))) (q (q (w 0x7f42fd84830bee 0x19e625c83c51306 0x17fe2a682170bfd 0xfd2356c54b0bed) (w 0x18bc06b47179176 0x7f44c286788c5f 0xb6449f897690df 0x5c42fd86070c12)) (q (w 0x260c2ff886f096a 0x13427a45ff83fa 0x21be26484d48c13 0x22ee1e483cd09e1) (w 0x135a304c04b0c11 0xe7c19c493f805a 0x14441ad88fa930b 0x261e26484d291f7))))) (q (q (q (q (w 0xfd24bcc19512f1 0x13621c1c3850706 0x180a4c4c3a50752 0xd6c27d498b8a66) (w 0x263e2088378931b 0x122425b83c70c05 0x264e10b85f89323 0xbfc30349958a9a)) (q (w 0x266626885aa932f 0x17fa4cdc03f065d 0xac0ef45ff92c2 0x7400c869c933b) (w 0x17fc4b5499f8026 0x65403681e28bff 0x268620f87e092d7 0x181a4d1c47f0c0d))) (q (q (w 0x6044cd49a585fa 0x269e23f844c9337 0x269a4d4c4830ca1 0xaf24d3c0f90696) (w 0xe7c38b49ab85b2 0xb64497439f930a 0x153419682f10c32 0x25ac49085f709ae)) (q (w 0xcac2d547178cbe 0x17dc26889a9135b 0x1c5c0c782f105b6 0x197c03489830532) (w 0xe7c1fa86850bf6 0x12d41e2896b00de 0xaca1cfc4b90d5a 0x175c44b82f70b7a)))) (q (q (q (w 0x4c4067812f01f2 0x11fc1cf81e30312 0x25842ff81fd096a 0x6405080b4873f) (w 0xacc14986fd00ee 0x8142088947103a 0x74c38486f50d72 0x5560aa80b28143)) (q (w 0x16f40c28781065d 0x1f3c21b881d0566 0x107c2eb82810822 0x7a102c92701ea) (w 0x134636787cf12b2 0x11f40508927040a 0x107c2eb80f508ea 0x156c43540a18c26))) (q (q (w 0x1044140859f063e 0x134232fc70b0d72 0x256434f44d1883e 0x134410287b10f9e) (w 0x107c23a847d124e 0x17dc29f80a10cbe 0xe7c17b81710952 0x17fc0fe896112ba)) (q (w 0x81600e83308143 0x153a1cfc3a30bed 0xe8c268c67b0d46 0x17ec2fb8483043e) (w 0x257423484b9096a 0x17fe3b5879f1322 0x1a7232fc6af0ad5 0xa04208894511fa)))))))) (q (q (q (q (q (q (q (w 0x5c438186c9124e 0x7f405087a30bfe 0x4c00c86a08143 0x242a2ffc78b003a) (w 0x74c4b146a381ea 0x24a417f82f08e2f 0x198633d83870cc2 0x120c33c86ad0a9a)) (q (w 0x1c5c25a85fb0bee 0x1d8c38f82991322 0x19e605087850f12 0x1a8e23485d70d45) (w 0x122424189810cc1 0x17dc2a6854b0bf6 0xbfc18089568cc3 0x17dc2a686610c0e))) (q (q (w 0x74c14c86a30bf6 0xbdc3c487630e3e 0x28433c878502e2 0x89c48340a183fa) (w 0x1f3c2eb829301c6 0x25bc49d844c83fb 0x198626484d6844f 0xc7a33cc0f9025d)) (q (w 0x107c4be46a38502 0x14441ad837c8e2f 0xfe42028718903b 0x241e2b7850290d7) (w 0x19ea485c0f5086d 0x19f2494c4890906 0x162a4a3c4890906 0xfb425c49578a82)))) (q (q (q (w 0xc6e17b831a92b3 0x258613c82710425 0x8161aa835d0409 0x1ec400e80190d3d) (w 0x25f6071833092c7 0x112a4c0c41f0f9d 0xcba4d4c355093a 0x3d421b833b0736)) (q (w 0x112c228849b022a 0x26be20f89a91302 0xcec19884750735 0x26bc07a8437100e) (w 0x249c20f89a91302 0x26be3c085d10bb6 0x140427d82510399 0xdf401983749363))) (q (q (w 0x26d607184369367 0x1a7a4dbc05106ed 0x7542c349b98f02 0x26e20eac4d51172) (w 0x74c39b870b03fa 0x1c0a4dcc981083e 0x26e44d787051226 0x14542f5860d083e)) (q (w 0x176c2e882c70bda 0x2540b049af8142 0x9cc05180b29373 0x28416385ee9377) (w 0x26f6050860d0a4a 0x756264855d03a9 0x223c07a85bb0869 0x15042fb85d108d2))))) (q (q (q (q (w 0x1e1c05082c70a2a 0x1e144de878d1226 0xf5c2bb49af935e 0x26fe07a82b2937b) (w 0xd4245dc8bb096d 0x70c15f49c1809e 0x193c31088a91387 0xf0c27849c58ca6)) (q (w 0x66a45dc8bb078e 0x18342f749c7843a 0x130a4e5c5251393 0x273e24c89cd87ee) (w 0x5ac0b482530151 0x274e1ed836693a3 0x161a4eac5cf086d 0x3ac09f49d78a82))) (q (q (w 0x1a6a4edc08513b3 0x1f9a4eec10b021e 0x14c47747e78222 0x277e019869a91df) (w 0xcca4f0c3f10b15 0x148447249e380f6 0x2796087813c91cb 0x279e01f84db035d)) (q (w 0x27a609c8051027d 0x13e627d84f909f9 0x18724f5c4cd09bd 0x11424f6c509099a) (w 0x202442e49ef883e 0x40c22149f185ea 0x27d62b1860293e7 0x25321e7c3cf07a1)))) (q (q (q (w 0x107c21843d18992 0x27c64f888e693ef 0x10c24fcc8090631 0xf9c2c449fb867e) (w 0xfdc4db845293fb 0x11c421684770032 0x1034261442d86ba 0x5ec0be82ba93ff)) (q (w 0xcac19488709403 0x28160a486fa9407 0x10d2503c1110df5 0x173c01ec431007a) (w 0xabc149899a9413 0x3041924a0b8556 0x283e41a8762941b 0x26b2506c0ed1419))) (q (q (w 0x1d8a4d6c287065a 0x103425d4a119406 0x3cc1a084328977 0x28561ab84fa9427) (w 0x285e19583291069 0x12f250cc3e70979 0x263250dc49507ee 0xca42224a1d8bba)) (q (w 0x79427e4a1f8656 0x74009832483cb 0x288e26b876a9443 0xbdc15581890356) (w 0x28341968327064a 0x3243de4a25858a 0x1bea512c5d7144a 0x21409f4a27828a)))))) (q (q (q (q (q (w 0x283451383251453 0x28ae0428136944f 0x17742284a2d864a 0xcb4193884c945f) (w 0x28ce19f84369463 0x28c43b58a358ba6 0x283420f873d0ea2 0x28de51382cd144a)) (q (w 0x28ca51cc22b0359 0x3e42e98a2d0196 0xca451884450ed6 0x28943a88a0d0656) (w 0xb3439e8a370ec6 0xb3409c4a0d944e 0x289e1668898944b 0x24d23f0c5dd0fc1))) (q (q (w 0x17ca49ac32d0652 0x13342ee85cb05ca 0x1cf450289350ede 0xc9406580c91422) (w 0x1b7c2ea81ab0346 0xc9c0c48a23141a 0x10344d940c9865a 0x1dbc288876706b6)) (q (w 0x24d43bd8763135e 0xb0c39e895110e2 0xca419282f70556 0x14a40f742e58656) (w 0x1cf40da827d0586 0x254449a89030ef6 0x1dba2f9c76b0652 0x31450885f30fc2)))) (q (q (q (w 0xaca065c2e50196 0xa142d542e585ee 0xcb419582f70566 0x1b7c06480cb0baa) (w 0x1d42064c937141a 0x32606480cb935a 0x16aa2f9c8710ec5 0x13344194951850e)) (q (w 0x283619f84e0940b 0x1142400c2d31001 0x113a508c44f07b6 0xb1c1574a238bb6) (w 0x28ce28a884e945b 0xece21a83b3086d 0x24d63b789350e79 0x17a251bc2d10271))) (q (q (w 0x213a287c5d90a1e 0x11dc219484f8a12 0x112c02f844e9477 0x28fe03d813c947b) (w 0x28f2520c94b0df5 0x62521c5db083e 0x114422683d5084a 0x1742ed837d1022)) (q (w 0x45c22a481180a6 0x176c30585e8948b 0x20464088500948f 0x1f6e2ec85150fb5) (w 0x233619683291199 0x1372516c5d11459 0x11fc5204a49867e 0x292e0b8885e9483))))) (q (q (q (q (w 0xadc3f084f50edd 0x107c37d85ab022e 0x2936196832b0652 0xb02520ca410c0d) (w 0x29345204a4f836a 0x290650b87630192 0x293616280ef0271 0x252a528c3f906fd)) (q (w 0xd7c1bd4a53893a 0x295e24b894a94ab 0x296650187630df6 0x296e03d84290195) (w 0x296652d8a590dbd 0x1d9a52dc4030979 0x3260648a4114b2 0x1312520c2f702b9))) (q (q (w 0x10ca52cc40d0c22 0x297e0778a5d867e 0x36c14984270199 0x108c21a4a61821a) (w 0x299623c8a5894c7 0x28863ba80191441 0x24d628585231269 0xcfc51083f71271)) (q (w 0x1ec52f847108ee 0x297e11885569273 0x299e52f893509c1 0xfdc534c93506fd) (w 0x6ac533804094d7 0x324530832501d6 0x20fa075ca651272 0xdec0758367099a)))) (q (q (q (w 0x29ac2ea8775126a 0x29a2075ca651272 0x287a075c0eb0806 0x29843b1813701f2) (w 0x3ac1a1832501b6 0x28d2075c9390192 0xc9406d8a1f8846 0x3ae49c80eb010a)) (q (w 0x17cc20f842d0861 0xcac3ba8329126e 0x171449a883e885b 0x10b42198a3508ee) (w 0x175407586df067e 0x12f2075ca650eea 0x253c3bd442d8932 0x3ae53280eb0ed6))) (q (q (w 0x32a2f9c065026d 0x2141bb40eb81d6 0x24e623d84bc926b 0x119a117c22f0aad) (w 0x145c2f6494f88e6 0x285e50b87668a2f 0x26c2213c4270fc1 0x14541ad85db1022)) (q (w 0x173c07488069023 0x102c04a80b694cf 0x3d423e815c8817 0x127424d8a2105ee) (w 0x1bec50187630192 0xc92510c9ad0ea2 0x252c49b89231302 0x16ac37d8751050a))))))) (q (q (q (q (q (q (w 0x1d8c20f8a21135a 0x324196832b1406 0x4c441584b88df7 0x248e19f83749057) (w 0x24de089810d0649 0x1bec36f8a07026d 0xcc03d83249407 0x1d8c53088f71406)) (q (w 0x32419583290882 0xce37d86df01de 0x1f3c49b87eb0649 0x1b7c064841f14c2) (w 0x283c019847f0df6 0x3ac3b3832b0652 0x3261af84fa8067 0x27da019c0330195))) (q (q (w 0x109422740cb867e 0x138c51c84dc81d7 0xdfa195c5b30b8a 0x37450f46df881a) (w 0x128e23084a28df7 0x1fae07785d70561 0x4f247bc47f0979 0x8a40d64937811e)) (q (w 0x280e040837693ef 0x15da503c7c7057d 0xa44156424b8496 0x9ac3f74a0f8346) (w 0xea422c83868fdf 0x26862ee89a08753 0x288617f83010ff5 0x2412530c03f0359)))) (q (q (q (w 0x74358490587f6 0x29a637680130032 0x6244ac0bf1129 0xaf2535c3f70806) (w 0x84a536c1030f8e 0x4c4b14a6f85be 0x188c1d449638f62 0x17ec15085f90056)) (q (w 0x11d44b143a9853e 0x174c0654a7188fa 0x29ce08781368197 0x16fc18f88e90fdd) (w 0x11dc3f44a758b8e 0x41c4a0819c94ef 0x194c32786210c7e 0x29ee149869294f3))) (q (q (w 0x1cd253ec54109a9 0x15044a44a7f8a4a 0x9944904a818e4e 0x121c0b884b69507) (w 0x2a1e0378130950b 0x5ec279855d14fd 0x3e409e4a7f82fe 0x5f40bd82be9513)) (q (w 0x2a3603289689517 0x4c00c801d0d25 0x2a4608182be951f 0x2a4253fca7f0e55) (w 0x28d2548c17d02f6 0x17144194a93883e 0x2a5e17e8a00952b 0xc624c6c4cd1319))))) (q (q (q (q (w 0x2a6e4908a9984b6 0x1cbc24d849d151d 0x2a7623f88ae951f 0x183439a85211501) (w 0x176c2e885eb0bda 0x29fc2f74a9f858e 0xb1c30788b10bb2 0x1cd453e872694ff)) (q (w 0x5fc0bc85250a42 0x2a8624388ae94fb 0x232a551c5d90e56 0x180a465c17f02f6) (w 0x2a8c43b4aa5890e 0x29f454f871f0ba2 0x272253fca7f0e46 0x29fc39a8a7d058e))) (q (q (w 0x29f604284289393 0x1f84089810d0d26 0x16cc2e487bc94ff 0x23ac53d4a7f94fe) (w 0x72c0e4886d055a 0x1cbc0bb81ef03ee 0x7244834a7b8586 0x21b44888a00920f)) (q (w 0x1cbc0bb827d120e 0x1464161835b0bba 0xcf413a8556920f 0x68c26f84e314f6) (w 0x1cd454085d5099a 0x2d2483c519120e 0x2a0c12d86bb137a 0x94447780591242)))) (q (q (q (w 0x142c28084fb1362 0x177439a8a81099a 0x29ee483870f06b6 0x16ac20a87b50c05) (w 0x13ec4d8855b00ba 0x17740bf817d0a02 0x29ec288890706b6 0x1c8c54689088f6b)) (q (w 0x29ec3da84cd0142 0x1b5c1ad89070e1e 0x2864e4843d14fe 0x3e40818a4d0dad) (w 0x1c7c0be817b057e 0x108c0fe40a18142 0x17541798a0e83fb 0x232c39542f38586))) (q (q (w 0x206c34947238142 0x23cc34947b5805e 0x14c2ea875311ea 0x1cd428f81ef03ee) (w 0x5dc17987ef0e46 0x1d4e0d182c30e5e 0x1a4c05f87b50de5 0x9341278753005e)) (q (w 0x7dc0f7805303a2 0x1fbc39187350a3e 0x5dc16181a305e6 0x2a3a126c0a10e5e) (w 0x5bc05780b50762 0x19403786bb0146 0x1bcc490896904b6 0x2a2c54d80f910da)))))) (q (q (q (q (q (w 0x2a4438f872f02ee 0x4d2127c24d0e1e 0x19407c83b181ce 0x9343878a8b12d2) (w 0x1b5c54b824e8d77 0x232c134424f8d76 0xf2c1a886770cb6 0x25a427984f500de)) (q (w 0x5fc004817b1242 0x1b5c54881fb03f2 0x934387824f058a 0xce20fcc0a10e56) (w 0xf2c1a886710cd2 0x135c27984f50a96 0x24002817b1292 0x1c9c548817f02f2))) (q (q (w 0x286050872b03f2 0xcdc2d5841511e1 0x1c9c05086d709ae 0x5fc0bc817d03f2) (w 0x13542a583388143 0x5fc0bc800509ae 0x5fe0b884b4800b 0x2a920fcc125088d)) (q (w 0xcfc21c41fb8ab6 0xebc26e424d8ba6 0x1c4c0bc87f2849f 0x121c25942698142) (w 0x108c0a680cc8cb7 0x1e43f78693052a 0xb3409a83190106 0x25a20bbc72f02ee)))) (q (q (q (w 0xbac0bb870f0be6 0x5f413480cf053e 0x1b5c050871302f2 0x9b445640a18de6) (w 0xbf407c80a082ef 0x5f40bd8a01057e 0x14942f440a19522 0x149c16785ee82f3)) (q (w 0x20c09f426d8c1a 0x4342134669859a 0x1a4e1758322884f 0xf2c1a8866f0ccd) (w 0x5ec45c8903000a 0x1c9c39580a10012 0x1c7c20f8a351342 0x5ec15f80f90142))) (q (q (w 0x1613480cf02fa 0x1a3a004c32d0d19 0xcb426540a1865a 0x5f61de8a5e82f7) (w 0x288a134c5cf100d 0x176427c432d883e 0x13e62e989fa8997 0x1c720fec01b03f9)) (q (w 0x61c53a466f801a 0x12841c984a48d1b 0x13fc2dc85028943 0x13fe03e866e894b) (w 0x1a32281c3a10d59 0x234369466f8a76 0x1f439c468d8e9e 0x64c3f9468f8e9e))))) (q (q (q (q (w 0x1aee264884c8d5b 0xb6405d86091079 0x774151829f046e 0x6f4143884b057e) (w 0x85c14f46d7800a 0x6f414386d703ba 0x77c01982870fca 0x64c26481bd0daf)) (q (w 0x1c3e48d85330de7 0xa8a389c0a10b55 0x1a40ef471d8332 0x6f415f41bf837e) (w 0x1c8e20784c48e3f 0x1c9e20c80fd0889 0x1cae16c82db0575 0x8e411b884909e5))) (q (q (w 0x1cbe081812c846f 0x25fa39ac7a1133d 0x14098812f0176 0x1ed607e84428ea7) (w 0xafa3f2c0f712f9 0x4e2147c105051e 0x281a403c10d01b6 0x121c3c7481b8206)) (q (w 0x10a60478428907b 0x64009801d003d 0x11ec26048498d9e 0x1174259484d8812) (w 0x8fc2c4486d88b6 0x11743414235846a 0x94c1168a6e9197 0x5ac0b4815b02ba)))) (q (q (q (w 0xaec0258108845b 0x1542264109857a 0x15143fd425380a2 0x1426b84d5074e) (w 0x17741ad88b691e7 0x241e1a08a0291eb 0xd4a484c48b0c05 0x12343fd491b8cee)) (q (w 0x10e2490c0050916 0x23024a4c5b10b8a 0x140dc48c1800a 0x20ee002883a8373) (w 0x2a30ac0050c29 0x1430c400b800a 0x188e00286228c33 0x188230dc0050c35))) (q (q (w 0x143294621800a 0x195600286548ca7 0x187a327c0050c9d 0x14325461f800a) (w 0x7fe00281fe8c97 0x25da3fdc0050ff5 0x143174969800a 0x25de002897e8c5f)) (q (w 0x2712454c0051151 0x14510497d800a 0xea600283a892ff 0x1ce2002c00514f1) (w 0x7124cfc0d901ca 0x1e1a4e2c6210c8e 0x26324e4c785140a 0x1884329498d8a16))))))))) (q (q (q (q (q (q (q (q (w 0x28062bc859c93f7 0x280e11582210b39 0x281603886150c4d 0x7400980190d65) (w 0x188c1c34a0f8f2e 0xafc2d384f29443 0x704180884a9447 0x297e0c982a2949b)) (q (w 0x11ba434c18310d1 0x212a537c64d0d2a 0x161253ac605047e 0x29e62b18603078a) (w 0x29ee1a080ed0865 0xd04219802f06ed 0x16fc2e382e894ff 0xa1c08182bc85d3))) (q (q (w 0x14e420685989503 0x142c5244a838a6e 0x292629d85370ba6 0xbf4545c4870c0d) (w 0x1b3c14087b0951b 0xaf407c89a0951f 0xbf454685ff050e 0xe641c78395141e)) (q (w 0x2a4623c84be951b 0xc3c54682fd1346 0x8fc30f8666861f 0x162c2c38027130a) (w 0xbb431281e309b2 0x64c2a088e105de 0x2a3606787f2930b 0xabc50585c911e1)))) (q (q (q (w 0x3be2eb80ef13d2 0x14ec29c81eb03c9 0x7944f380c883cb 0x172414984371336) (w 0x81c15582af0b7a 0x7962eb853b0a72 0x32629d85390191 0xc2c18480f503c9)) (q (w 0xd4a0f5c30f0ebe 0x2912187c67d0ce6 0x44418348f186ca 0x23ae47589d893cf) (w 0x6ba4ecc1bd0575 0x39c155813f03d2 0xc2c18488eb040e 0xabc063866483d3))) (q (q (w 0x175407389e90272 0xc2c18488eb03d2 0x7a614389d8818f 0x3e42e0430985fa) (w 0x1d2c03c813d11d7 0x1ea418582fd0612 0xc26063875f03d6 0xaf407c80d90271)) (q (w 0x1d7c18582fd050e 0xc261848665018e 0x276609e80bf027d 0xbf418488eb11c5) (w 0x31e063875f0616 0xc260b883f10971 0x7842ae806f151d 0xbf412d81bd0c0a))))) (q (q (q (q (w 0xe541cc80c714d2 0x1d2c0f587a9071e 0xbf43e187b104fa 0x1372063c1eb0f52) (w 0x14ec29b833f0ba6 0x23ae2ae89d683d7 0x17ba505c1bd03c1 0x5c425c4a458a36)) (q (w 0x2a6e28e81ea952f 0x1e8254fc51d09b9 0xcfc2724aa38ba6 0x14dc0ee8189154f) (w 0x1d2a554c74b0a76 0x96c5518aa9037a 0x176c4724aa38f42 0x14ec29b8aa69553))) (q (q (w 0x15243fd4aab8ba6 0x2abe0de887c955b 0x14842f74ab18206 0xb1407382b09567) (w 0x7740c481930ebe 0x6f440d42b184b6 0x2ade0888708956b 0x1d7c55cc1bd0c49)) (q (w 0x2a8c12d8ab89577 0x16f43de4abd8e96 0x6f403781e0957f 0x2b0e30082c09583) (w 0x276453e810f0cc9 0x282c3848065027a 0xa044248ac10dda 0xe3c12d89130f62)))) (q (q (q (w 0x1d2c5518399072a 0x1ec45508a0e9093 0xe541c7860d0c1e 0x212455d49d98732) (w 0x21263a58aa304b6 0x2b040de88c9151d 0x2af43af82c514d2 0x96c3a58aa31092)) (q (w 0x21261cc8395071e 0x1cfa53ec52303d5 0x29f43d04a8f819e 0x1ec44678a7d8a82) (w 0x212612d884904fa 0xaf430089fd0985 0x21c422385a908fe 0x2a408e49fd8206))) (q (q (w 0xe5410681cd04f6 0x1740b74aa3818e 0x11fc3848aa300b2 0xd2c25281b5140e) (w 0x1e2c12d810313fa 0x21243d4853b143a 0x2a0c3d88539018e 0xe3c1ca839914d2)) (q (w 0x2aee1a584a49507 0x40c5038447036a 0x1e2c5418a0f090e 0xe64534853b143a) (w 0x21243d4838f072a 0x121c40d4a838a72 0x6d42ee878b157b 0x14ec29c84a509f6)))))) (q (q (q (q (q (w 0x146428882829583 0x206c4d7875e8507 0x5bc39a847f0c4a 0x1c2402e80590a16) (w 0x6d40f3874b039a 0xe541c7820d04b6 0x21243d480c70732 0x246e311891a958b)) (q (w 0x1c22563c4690bed 0x20ec4794ac9892e 0x105c20c89f5158e 0x13c0db82ff0b4a) (w 0x27f440d8a6d0886 0x11fc564878b0206 0x1cd420784c3098a 0x142c141874b0f62))) (q (q (w 0x81c12d85190a22 0xe641ca838f041a 0x21243d487750a5e 0xe541cc8a691506) (w 0x177448a4283871e 0x1ea429d85391077 0x25ac30c49159092 0xd4c3a587350ce2)) (q (w 0x13c1e585190a16 0x111c50386030832 0x1e2c08184870886 0xa0c5078ac5122a) (w 0x21243d4877504b6 0xe3c1ca839914d2 0x3d415542839506 0x1cd40c481930ebe)))) (q (q (q (w 0x18661ca838f0732 0xd7c15685bd0a09 0x38c07b8665035e 0x175c29d8539040e) (w 0x1d7a0f2c50b03ca 0x14bc12d81e5130a 0xe6428587350e96 0x7740da8395071e)) (q (w 0xc5412d850b0c32 0x21243d487b1062e 0x146414185970e96 0x1ec20f2c8490f52) (w 0xaf4308860113ae 0x111424385a90f2e 0x40c0f58735088e 0xa0c12d84a50696))) (q (q (w 0x14ec0f28a1d0f16 0x29a442487a90a72 0x165e1c783950732 0xab40ee81930ebd) (w 0x81c12d8735035e 0xc541c783950732 0x16b40da8283062e 0x8340e6800d0b7a)) (q (w 0x1ea4524874b0b2e 0x3240e6400d9092 0x8342cb800d0193 0x3642487a903ca) (w 0xa0e15f85a910e1 0x6d41a582ad8206 0x28743c584fd09f6 0x2a8a18ac5390a76))))) (q (q (q (q (w 0x6d40e58a0708fe 0x29a400687090206 0x1e2c1c783950732 0x14e429d81e5143a) (w 0x4722cbc8490f52 0xd7c22380a908fe 0x1c242cb84a50696 0x34081827b041a)) (q (w 0x79450e878b018e 0x21243d485390a76 0xe3c1ca839914d2 0x1e842d684de801b) (w 0x6d40c4819309fa 0x14dc29c81e103c6 0x298426e411d8a76 0x14dc10381e189be))) (q (q (w 0xc5c2cc41e58a76 0x14dc29c8369027e 0x1fcc0678437001a 0x19413e874b03ae) (w 0x16ec0f287350562 0x13f43df84a50b5a 0x14ec006811d0532 0x14e41c783950732)) (q (w 0x21243d4827d0e96 0x16b4064411d84b6 0x6240c987a109be 0x474158c1b503ba) (w 0x1d2c29b820d04b6 0x14ec42487a904fa 0x165e52487a8823b 0xec44c45999092)))) (q (q (q (w 0xa6410381f30366 0x19922d4c08f059a 0x59c09a80c101ca 0xa1c15f80f90e12) (w 0x13fc05485a9036a 0x9ec1668599011e 0x1ea400680c7041a 0x30614c83951092)) (q (w 0x1d2c29b820d0561 0x261439a40c78a76 0x31c27e85ad03ca 0x4743d880c10e96) (w 0xe541c7853904b6 0x1ea429d852f0732 0x2612060c2991092 0x16aa063c74b0a5e))) (q (q (w 0x242d5411d8832 0x31c28587a08563 0x1ec21c7c25b0f52 0x21243d4838f0a22) (w 0x414221438f8182 0x30428c838e89ff 0x5ba060c8490f52 0x4e21c7c05f00b6)) (q (w 0x276c19880db0216 0x166600682c50e66 0x1c242cc80c10ebd 0x1d7c16283b08b33) (w 0x17c02a800d0182 0x16b455f43b18b32 0x304073875e8b33 0x1740298135001a))))))) (q (q (q (q (q (q (w 0x141427d81e7039a 0x3043af82c50b32 0x3429d820d0a72 0x361d888490f52) (w 0xcc2060c0c909f9 0x32609b80e501b2 0x4d6081893110e1 0x13520cdc02b0335)) (q (w 0x5720f3c21b043e 0x6e201ac15f006a 0x230a0afc2890516 0x193a0dcc34f020e) (w 0x195435743b18c7e 0x16a62b087fa8b33 0x3020f2c5cd03c9 0x64c43740c18bb2))) (q (q (w 0x83429c80c08c33 0x150430c40c18a76 0x1ea40f287a10e67 0xb3c3af874b0182) (w 0x166c060c7b1058e 0x17bc29b8539001a 0x132c55087a883cb 0x18343d8853b0a72)) (q (w 0x132e0f2860f0f2e 0x1e2a3dfc5db0bd9 0x132e2e787bf0996 0x132c0f2860d0181) (w 0x3020f2c5150183 0x121c45784cb91a6 0x1efc3fe878a8f7f 0x299a3dfc1e50f52)))) (q (q (q (w 0x27643c585f708d2 0x1ea430687b10a82 0x26bc30c875e8ffb 0x1bb44ec852b0e96) (w 0x18343d885410ffa 0x3040f287a90f7e 0x17aa3dfc5cf099e 0x1efe3df87970c1e)) (q (w 0x150429586190e95 0x1d7c0f287a90996 0x79606087bf0ba2 0x23240de87dd0e95) (w 0x17642f087a90996 0x181a0f2c0c103ca 0xc6432982fd1252 0x1e823dfc2eb05da))) (q (q (w 0x3040f287fd8a42 0x2126074813883cb 0x150e2a285430ff5 0x151606085150f51) (w 0x79416789130e95 0x3043fe84cb0a8a 0x34c068897c8183 0x121c226878a83cb)) (q (w 0x4bc25b80f908fe 0x1d2c367806f02e2 0x166c294836b0822 0x14dc29c859f07ce) (w 0x132e3d88797001a 0x132a2a2c8a90c9d 0x14dc29c859f081a 0x132e37687b1001a))))) (q (q (q (q (w 0x10443c58a850d9d 0x167456083e706b6 0x1ff629b8539001a 0x11a4243895d0f15) (w 0x1b3c0b884b9096e 0x12ca461c3e70822 0x14bc4a3867d08d6 0x230c2ce48c98eea)) (q (w 0x230e29b8539001a 0x1a0405e80fb0255 0x7ac3d084c90b56 0x11ac2368487128e) (w 0x1b3c0b884b9096e 0xf9c3ba852f0822 0x14dc29c800d0b3a 0x1ea4461875f050e))) (q (q (w 0x1ec430887970ffa 0x135c4e384d283d7 0x2e404f86648ffb 0x230e144829e8173) (w 0x234e24485670c05 0x245615180d30671 0x25ac0b8897312d1 0xa2c30d806d1106)) (q (w 0x14bc33589150512 0x5fa48ac1930eea 0x251c33e83f508d6 0x153448a86871192) (w 0x1aec43781bf0a96 0x234c3ba852f0326 0x23262438ab482ff 0x1ea40bf875f135e)))) (q (q (q (w 0x14a428887a10e96 0x18443cb81eb0a3a 0x5fe3d886ed0996 0x188a0f5c4791141) (w 0x1b403480b50172 0x2e6006877500ca 0x23da265c40d0b3d 0x17744c64915881e)) (q (w 0x5fa4c2c78b1263 0x27cc3c540c7818e 0x29bc22d870903d6 0x17dc53c87750a5e) (w 0x15042c5850307ce 0x23dc0bf86ed0f2e 0x17dc234858b07ce 0x23de0bf87970a82))) (q (q (w 0xb64329863902e9 0x23842978607131b 0x23dc130825d04ca 0x5d24e3c17f0e96) (w 0x1dd429783870c76 0x26244bd894c8c77 0x1614300863b074a 0x17dc22c826514f2)) (q (w 0x1fea31dc17f0a82 0x18ec281858112ce 0x97413089c708b2 0x23843ba852f11ee) (w 0x5fc2a085f714f2 0x29243d0463b8e96 0x259e3d4863b11ef 0x2dc34580370171)))))) (q (q (q (q (q (w 0x19403786cf07e6 0x1c24555818903c6 0x16242a383e7078a 0x259c2ae88cf115e) (w 0x1bb43a5817f001a 0x263205cc63b0f42 0x12344c249678a5e 0x165c3d0497b8a72)) (q (w 0x26161e488c48b2f 0x17ec4c6c45914dd 0x13da4e3c7750a5e 0x248433b81bd06a2) (w 0x14bc4e382d90caa 0x1d2c0c481bf0eea 0x16142a38aab130a 0x165c2ae88af0f86))) (q (q (w 0x97431d87a10dda 0x5fc3a580b904c2 0x18144b385f88b2f 0x9842cb85810b06) (w 0x5fc05c826504ba 0x1bc1f940b98e96 0xf142b1858887e7 0x5fc2a088f68b03)) (q (w 0x197406382f08b07 0x10ca063c52f0c3e 0x13643af833701ea 0x1d2c063818f05de) (w 0x17e456382d911ee 0x180c3d485650b06 0x31e0bf8607115e 0x15742c1c5830f51)))) (q (q (q (w 0x14bc4c6459782fe 0xfcc48e463b8eea 0xfce29786550d16 0x8ec0ee81891555) (w 0x18ec2fd82d907e6 0x1e842cb86050b12 0x16042a085490a8e 0x1d2c37680b9018e)) (q (w 0xe8453743f382fe 0xfcc2fb858b08b2 0x1dd429780c70b02 0x11644bf40c782fe) (w 0x9843ba852f0bf6 0x15fc30186050a8e 0xfce0bf874b018e 0x197416a829905e1))) (q (q (w 0xb6418c82f18c3e 0x3429783f305d6 0x181417e826104ba 0x1d2c0bf80c70afe) (w 0x7644ba43f38182 0x1ea420f84f7146a 0x12341e4897b0f16 0x15fc3d0860307e6)) (q (w 0x31c376817f0a82 0xbc205cc74b0172 0x14bc06085f905b2 0x3430382fd0632) (w 0x17e4175826104ba 0x12f20ecc74b02fe 0x24540ec42f1881e 0x99436780b9158e))))) (q (q (q (q (w 0x1e5c0bf874b018e 0x193c0dd861a8173 0x76623480ca818f 0x1ea21f9c2ff0c09) (w 0x22bc2c1463b8e2e 0x25fc302458382fe 0x15243ba852f0b2e 0x1224241817f0a8e)) (q (w 0x257c30345838b06 0x15ec2548613001a 0x5fc2c185f905d6 0x157431d45978182) (w 0x121c255878b0b0a 0x160c2fb859708fe 0x17da05cc17f0172 0x11ac48c458388b2))) (q (q (w 0x188a2cbc4b5096e 0x172a31dc0fd0202 0x17e232ec75f0bae 0x1a2e3fd867785da) (w 0x129210bc2170ff5 0x14e445787a90a32 0xd2c0da80b902fe 0x1bb40818a07088e)) (q (w 0xc5628c83148d9f 0xaf414282870cb9 0x14f420f889701f2 0x177418a453d8a76) (w 0x1e2a32ec7a9062b 0x216a18ac7a9062a 0x22bc32e485b85d6 0x1e2c0bf86ed0172)))) (q (q (q (w 0x28642c446cf8d9e 0x1240238282922b 0x192c32142838206 0x25fc42d8318923b) (w 0x343ba852f05fa 0x13c0e2485b82fe 0x1f0c30282c10aca 0xe1c324885b026a)) (q (w 0x2e40e987750a5e 0x122c24686ed02fe 0xbf43bc46498d9e 0xbac07a8319055e) (w 0x3432485470bf2 0x1bb408185d702fe 0x1e2c3af80b90586 0x17dc1d085848c93))) (q (q (w 0xb9c4bf43a18a8e 0x122c3bcc6010742 0x1b3c3ba852f091a 0x19243768a8102fe) (w 0x17743d446498f16 0x71229ec7c30a7a 0x29f42c2485b923a 0x5fc36780b90c02)) (q (w 0x11e425e853d07ce 0x1e5c0bf86cf08fe 0xb0c18d453d8c92 0x184c05c800d05fa) (w 0x5fc2bd80c10952 0xc6c3e1865c8637 0x1b3c05c84870f16 0xc6e0bf86ed0a7a)))))))) (q (q (q (q (q (q (q (w 0x14bc24184890ef1 0x14f40bf86cf0eea 0xc5218dc31b0ebe 0x1b3c05c84870f86) (w 0x1bb429e817f0636 0x5fe3eb816e8173 0xc6218acab70171 0x14f617e831b85ee)) (q (w 0x192605c82c5001a 0x4e232ec0e70171 0x1b3e32e80b9058a 0x14bc479812111c1) (w 0x184426541218eea 0x23fc3d081210f62 0xa142d3828d047e 0x43c15e82c10cca))) (q (q (w 0x197436780f90216 0x181c30283cd0916 0x14dc29c87090c92 0x48605c82c5001a) (w 0x4f447182530cc9 0xc1c18d42538172 0x201c56482530222 0x83416281210f16)) (q (w 0x48605c800d0422 0x2222129c83b0f51 0x29743d0428581e6 0xc1e06784690326) (w 0x4fc08580830cc9 0x1d2c1668a2513d2 0x1cfc14f80cf060e 0x1c2414380b90bf6)))) (q (q (q (w 0x29ca090c1210ebe 0xe43dd866500e6 0x10cc0ae8161028a 0x2e4103847901d2) (w 0x1e5c384812105d6 0x3429e86068073 0xe424380b9058a 0xa7c0c988f680e7)) (q (w 0x184c18f4121850e 0x12a400682eb060f 0x15ec17e80c10072 0x140de828e8997) (w 0xac0c9818b0f52 0x14bc39f829f0242 0xc0417f82870eea 0x1f5c1c784a48243))) (q (q (w 0x14442ce84110152 0x14dc1ca820d0a72 0x2a6c3d0438f801a 0x21cc0b7453d8e1e) (w 0x1ea42b5838f0796 0xe54254849f0a7a 0x2a94243843d0732 0xbbc32a86af0072)) (q (w 0x48417e84cb0f62 0xc0429780730ebe 0xe4243860705fe 0x184c19041218e96) (w 0x30401c84a9001a 0x48609087088183 0x30605c82cd0181 0x6d43d4851903e9))))) (q (q (q (q (w 0x30417e884b101a 0x23c166800d0af6 0x3e40bf40c18172 0x212c15f841105fa) (w 0x209429481b50b3a 0x14e404780c10f62 0xb340068537072a 0x12a424f82870172)) (q (w 0x121c21e8399072a 0x484039875f0072 0x11b44ac40398e12 0x306083861a80e7) (w 0x13ca090c1c30371 0x18ca0bfc23b0486 0x2ec01581090016 0x1704425829f0096))) (q (q (w 0xc6a084c2870e7e 0x6e605c82c5001a 0x2a433288930e11 0x20a409b807b010a) (w 0xbf405c8395041a 0x1d7c39f8315019e 0xe43c582fd0372 0x8344f386ce8153)) (q (w 0x2e401c878b0422 0x1dd408441b98372 0x1d7c05480390246 0x94a054c0b90372) (w 0x14ec29c81b5037a 0x6b455587a08213 0x81c06780ed0d5a 0x81e3a5875f0172)))) (q (q (q (w 0x1e840c984c90dad 0x1ea40848207146a 0x1e2c20f852f0fc2 0x6e43af874b0072) (w 0xe601c878b062a 0x2e4084c2cd126d 0x244415e42078072 0xb3405482eb001a)) (q (w 0x81c14380f90072 0x360dc875f0172 0xe603481010259 0x18ec311834f0889) (w 0x2e61e586028153 0x2e20dcc48d0882 0x15342fc40b98792 0x836019891a840f))) (q (q (w 0x1eba0f3c1e7040d 0x51c0b342078b0a 0x144420683748423 0xc56201896284a7) (w 0xae418dc0231339 0x8c01581e2871f 0xe5629a85aa83c7 0xe661e183cb0b09)) (q (w 0x64c143818b09cd 0x111604f80628787 0x127e130825d0c9d 0x272265c2ed1185) (w 0xb14155409d8482 0x139e01b89f68483 0x6f4389452f89ca 0x141c26e4537857e)))))) (q (q (q (q (q (w 0x14ee082892c8a73 0x84a29cc4cd0a71 0x344104213801a 0x18ce00687d08a7b) (w 0x2172324c00d1085 0x34430465d801a 0x1b3e006883e8ccb 0x215236bc00d0f91)) (q (w 0x3446a46ed801a 0x1c4e00688e68e13 0x2022009c00d0025 0x3400c474b801a) (w 0x76006801c8033 0x8123afc00d12c1 0x344fc4205801a 0x1de600689f08eeb))) (q (q (w 0x1fba3c5c00d1021 0x345354797801a 0x8b6006822c8f43 0x16aa006c00d10d1) (w 0xadc2d547a9851a 0x1ec62ea87bc856f 0x25523e4c0130d69 0x6435547d18c3e)) (q (w 0xdda3ebc013003a 0x14641ba47ef811a 0x1f2600c87c89013 0x1e5c18c480d803a) (w 0x7434d48118c66 0x16b43f648218026 0x1da604787688fdb 0x136241dc3fb0169)))) (q (q (q (w 0x19c097483f8a82 0x36407286b280cf 0x21560a382129087 0xde2116c1450459) (w 0x64410485d875e 0x218611d81c49043 0x2042434c05702d5 0x21ce0ae8811828e)) (q (w 0xc641dd827b0135 0x2044319887302b2 0x148c3cb81f68777 0x8b2179c1a305e6) (w 0x9d4319422d8216 0x8b600d822c9023 0x21ce24984991019 0x15e2444c5650b0d))) (q (q (w 0xbf454c489387f2 0x235618086069187 0x90c471c21f0fa1 0x42c087873891cf) (w 0xad440283ba91e7 0x126438c42b585ee 0x149c30585ee8777 0x1a740858702900b)) (q (w 0x23fe4b9888891ef 0x227228bc5d90a2d 0x704279489d8a56 0x2ab22b0c5611223) (w 0x42c35a491b8a8e 0x11cc23d801c923b 0x24de30589fe925b 0x25562a8833d09c1))))) (q (q (q (q (w 0x1f26239892d0f91 0x12924acc3590031 0x1714367495f8ab6 0x7cc12381d092c3) (w 0x102426241d183ee 0x91e20285a283e7 0x56a204c2d31009 0xb4c3ee48058292)) (q (w 0x1f7616787dc92cf 0x25ee1a7834d1441 0x257a4c2c1c313f5 0x29405a495f8696) (w 0xec61d8819c931b 0x332429c2fd10a5 0x204418e499d8b7a 0x6441e148118cba))) (q (q (w 0x271e0c984d48787 0x2a1a431c17110c5 0x14842f449d982e2 0x27c62b684a493cf) (w 0x1ce24fac56d0b41 0x6ac27149f780f6 0x1e5c0fa49f98686 0x23c40c49fb9032)) (q (w 0x344fd4819859a 0xb52006c2cd011e 0x6c24fdc1d30532 0xd5c4f849fd8076) (w 0x27d61fc89f493e3 0x27da139c2731159 0x15b450a48ad810a 0x78411084de93ef)))) (q (q (q (w 0x257e0da895e8443 0x4ba4f5c50713d5 0x157c2d4406980d2 0x28560c5829e8b53) (w 0x27c24aac51d12a9 0x173442749f18a22 0x279e2e689e6909f 0x27da4fcc5d513f1)) (q (w 0xb0c17949f78a22 0x3628c800c85e7 0xad2187c329061d 0x14c448d42b58586) (w 0x150e29885429237 0x16a2194c32912f5 0x70411b45a98a66 0x8b606c822c846f))) (q (q (w 0xc3a1ddc4930775 0x5240b541bb8376 0x28660c882a292f7 0x10b2510c1bd0f55) (w 0xd7c198442d87ee 0x7400983349493 0x43c48e4a618032 0x299e1e5830e923b)) (q (w 0x4aa535c28b0545 0xffc25e4a7d81fa 0x2a1e01d84329507 0x58254cc3491102) (w 0x20ca54dc09101e6 0x84a551c4cd0a16 0x156c30142498492 0x13340d288809557))))))) (q (q (q (q (q (q (w 0xa2614482a0955b 0x18142ad8abb0269 0x2712527c103149e 0xe543254ab78832) (w 0x7144e286430832 0x94141821b05b2 0xafc397873f0476 0xcc14387f31502)) (q (w 0x257c30142838206 0x190e42c8a07072b 0x221a4afc0e10d69 0x38439c488781c2) (w 0x110c1808ab69577 0x40c0198a6d140e 0x121c0818642956f 0x96442a816c8c87))) (q (q (w 0x223a55fc3d707aa 0x2a8c3734ac18a2a 0x2b260278446958b 0x10c2565c107057e) (w 0x741974acd8846 0xd241a2839b0032 0x1a60808068959f 0x12568c511149d)) (q (w 0x2ada002c1930316 0x2ade0818a071592 0x12564c39b0661 0x72002c033050e) (w 0xcec21c414b8296 0x2b5620b844295a7 0x18b406a4ad78916 0xa7a06ac0330c2a)))) (q (q (q (w 0x2b1214fc0d50056 0x13fa30ac1890326 0x2ec06a44ff8832 0xc040db884a8177) (w 0x2c604f80b08c5b 0xeae1d583d70031 0x14ec29b823b0ca9 0xf0c20c8105051e)) (q (w 0x1cfc10d82870d5a 0x41c4a04ac58fe6 0x25061438ac5020f 0x1cfa32fc6550cbd) (w 0xa1c3bb429f853e 0x2b6606e869e958b 0x2b6e166808f1049 0x1b5256ec10310c5))) (q (q (w 0x30c14b4adf8206 0x2142061c5cb0872 0x14c1be4297866e 0xab60de82ac8b97) (w 0x130a570c39b0665 0x194a571c3fd0932 0x8fc3fd4ae585fe 0x4dc21189e295cf)) (q (w 0xcba574ca7b086a 0x2ba4219810f0216 0x14444fa4aeb94f6 0x6f414780d493eb) (w 0xc6c14381071562 0x352576c1bd0e7e 0x105441a40d589fe 0x15740de8a2295df))))) (q (q (q (q (w 0x251447e869a95e3 0x2bd620b89f295e7 0x18ea077c2c501dd 0x1b4441463b80da) (w 0x157c1a687d280db 0x2bde558879c8abf 0x181c30182430ad5 0x110c026830e8ad7)) (q (w 0x3a4219404d8882 0x2bee2e284e495f3 0x2b6257ec55d1211 0x148c1bf4ad981da) (w 0x30257fc33f011e 0x14cc10340c1820a 0x34431141058a62 0xfec4c6420781a6))) (q (q (w 0x2c0607a82b4931b 0xde2581c6750c8d 0x13c2582c523067e 0x20ca21fc5a5087e) (w 0x9c26c4b078a46 0x29241bd4b09804a 0x2ab404786fb067e 0xcca524caa30302)) (q (w 0x61c5834aad8026 0x3b41954b0b8302 0xdfc02a8374961b 0xade15b8604961f) (w 0x2c461fc84050025 0x2c1a3dac4190f69 0x111a589c4f90b8a 0x4d44558b158c02)))) (q (q (q (w 0x9ec18c48ab8206 0x6ac1a484e4962f 0x195e30f86569633 0x277e09f89e913bd) (w 0x1e7a58dc1d91305 0x146428049c7938e 0x16cc2254b1d86b6 0x2c8628a84fa963f)) (q (w 0xe2420285791405 0x6dc06345798402 0x124c23884bc818f 0x10cc58684309407) (w 0x2a0e24c8a82961b 0x34c06388a9057d 0x22e2591c28701a2 0x1840e648b98382))) (q (q (w 0x23a2592c4fd09f6 0x1b3a474c5b70b7a 0x112a593c5ad0b72 0x1c32594c49506aa) (w 0x12544e64b2b892e 0x2cb624b86fc939b 0x1f5c197820504a5 0x6400e801312c6)) (q (w 0x2cc62e2844a965f 0x1574599c2650b11 0x2c7e2d68b1e966b 0x4623f3c7e70df9) (w 0x17743f0844b092e 0x4bc011812a966f 0x28561778a148047 0x112a59cc46b070d)))))) (q (q (q (q (q (w 0x138a59dc5bd0b92 0x11fc3014b3d8a12 0x60c0c38500967f 0x2d0639085dd06b6) (w 0x17342718a390c39 0x8640ee461d8a36 0x10c251cc18f10de 0x1a5c2474b4388f2)) (q (w 0x296e23d8a5a8d2f 0x11425a2c3c90ff5 0x12741cd436d86da 0x212436c4b478936) (w 0x60428e88329693 0x157434f8b4b830e 0x4400d834b118a 0x20dc2724b4d802e))) (q (q (w 0x126c24e8b47159e 0xb3434d8b4d089a 0x61c0c085d31692 0x6c00886d9083e) (w 0x4243884837802e 0x1b6441b869d0e1e 0x1f2c00b801b0022 0x5c008801b0d42)) (q (w 0x1b6241bc6f50db2 0x2b3e38787110212 0x1cac0c882370009 0x2bb40ef8a0b051e) (w 0x2c2c34d85f3037a 0x6c567872901d2 0x1b6439880170022 0x6f444c8710851f)))) (q (q (q (w 0x3e414382bf01d2 0x17ce36c8837051e 0x17cc166871f0d35 0xa1c00b80110036) (w 0x1b6441b828f01f2 0x17ce23b88d0851f 0x1faa41bc2d11395 0x234616281850302)) (q (w 0xa3e14787150db2 0x161411c865704cd 0x8e62a082ed0b16 0x1fec33b89bf0e29) (w 0x17e42fb82eb08da 0x1cc438d8181030a 0x26fe23e8af88caf 0x13c627989c109e1))) (q (q (w 0x17dc19b846915f1 0x1cb4006869b10a2 0x83c36c8203051e 0x150400d80170022) (w 0x282e0c08aa29383 0xbac12089c10d69 0x282c34e80cf0302 0x6c147872d0db2)) (q (w 0x1a7447080170022 0x44147872d1416 0xb92120c0170036 0xb960c081850bae) (w 0x228a4e0c715019e 0x228e2fb84d908d2 0x2704451829d0bf1 0x17da14ec0cf0a82))))) (q (q (q (q (w 0x2a41c388a388d6 0xee412684150f72 0x139429f8557073a 0x174c19f87210d56) (w 0x34c0688a931546 0x5c008801b0406 0x1cc438d81870302 0x20b427240a9819e)) (q (w 0xacc1758187067e 0x1ee60c081850baa 0xa7439480a90e2a 0x2a62bd80cf0482) (w 0x195a120c0f50f71 0x16142c383e904ba 0x17dc23582e70b52 0x14fc2ab839d0cee))) (q (q (w 0xcfc355869b09ca 0x15ec55185d3160e 0x1c6c0c381810406 0x6c00882410d6a) (w 0x1faa120c729002e 0x1a6c35e8715058a 0x1b64147872d001a 0x440c2801b0406)) (q (w 0x361078181002e 0x1c54107c0f505c9 0x9042a0869b0d7a 0x5c00d80110152) (w 0xb962b08652853b 0x1cfc264819705da 0x146435a86ab0fe6 0x18a40f681f10586)))) (q (q (q (w 0x60400f807104f6 0x90405487310306 0x74c00b801b0022 0x4aa2b0c065053a) (w 0x1c2b085a982e2 0x9042a0800d01f6 0x3407d812d0152 0x1e05482410a82)) (q (w 0x7c448185190e59 0x281413d80470092 0x4b40b88065003e 0x5c008801b0256) (w 0x74c38d81830302 0x1614235892a8093 0xfc40398309096e 0x11409486230ac2))) (q (q (w 0x1c02487310e36 0x9042a0800d053a 0x65c17240458152 0x1aac33b87f30992) (w 0x188416185190d6a 0x9ec07f81ed03e2 0x4c40b8801f011a 0x60c0c08049008a)) (q (w 0x150400687310e36 0x6c00880a90482 0x1e003829d002e 0xb0c35a82870e39) (w 0x7c046827b03da 0x1c584813102e2 0x9042a0800d053a 0x5c008801b0152)))))))))) (q (q (q (w 0x1f72003c1830302 0x11e4219400d8c1e 0x2cda024c0cf008b 0x177458e40a986b6) (w 0x14fc2e98aa683db 0x60447085f90e52 0x2a0c1cd4241830e 0x52421983b70f76)) (q (w 0x2504067816102ba 0x11e4398871b0406 0x2243dd429d8dea 0x3a409f81610866) (w 0x22623c8203059a 0x2adc49086010741 0x2a04141830101a6 0xa7438880890d62))) (q (q (w 0xbbc17587310e36 0x83c35a824105da 0x1c94008801b002e 0x25cc48a4089800e) (w 0x22bc1d0847f1242 0xbb423c80890aba 0x1cc438d824105de 0x83c35a80070e4a)) (w 0x22600b801b0022 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150837085292667578302660231172),(3,10939670625),(4,218259904036963),(5,1805979735667294212),(6,16711950505),(7,117658348609669),(9,119860593524869),(10,117658348617879),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,17593863946245),(25,67),(26,120958896783493),(28,391835709247488007),(30,134155184259205),(34,15101100180),(36,15101100053),(38,262474119405294048980687765580),(51,144128933447737351),(52,391835709717291015),(54,238713322386694149),(57,53331481591825),(63,936832844864536709),(68,10939670615),(78,1216014784571498502),(80,224307217989731),(84,69823768085967382944825478),(88,7674561686727914750087),(92,647239),(93,108099036849946628),(96,1787976885251268612),(97,5071211541165059928803139462316212),(99,262463237744544753136515039236),(100,7342533808598742532230),(101,15369732311),(106,3468379712220525805572),(117,1108007568822427798),(119,12617949337),(130,16107003984),(131,47832111587335),(132,11342651542),(141,1085494518889906311),(142,53881908641811),(143,114362363740231),(144,6912925703),(154,47833453936665),(165,9224371956932157210771),(170,8154397726069541183630),(175,2150190453584401461496005454520324),(187,7674633757517367353480),(188,1153058410315284721),(189,213861857525859),(190,16108069005),(191,56631426015279),(205,10773132750418941878293),(206,10773348923201055662084),(214,810742502202318980),(215,1026915284316102788),(216,1026919682362613892),(217,1026919682631049348),(220,5839142991),(221,262474119257666047147430453287),(223,463893304023654407),(226,10847144907794660253702),(230,95668787273862),(231,126455112851590),(232,70126183868677649702387846),(234,508966138433806377),(236,15369691229),(240,604186074354943536044875022504),(241,26391030702085),(242,17614360195764928003663795611616092181),(243,6778798125),(244,56629010014249),(245,123709488234655),(246,1040455773166313638),(249,1153054010859290829),(252,3468379737510098706453),(253,16039813207),(254,101167217836179),(255,1806001728584532012),(258,8043748802220791185540),(259,15089733919008555704326),(262,3763487110841554223108),(264,855786744209129614),(265,102266259734690),(267,2150158270771006118243477641109550),(272,604186074354943536044875063464),(275,74961333834901890245099640),(278,999920074226868371),(279,131957301805245),(282,62127776063527),(283,6912614447),(284,2292174759029295957594215480098832),(286,3355828239),(291,9445818463007429730480),(292,860289795288826018),(293,131957436039345),(294,125908847050900),(295,73753035317191154398240964),(297,1085494518890414276),(308,136903963369620),(310,16712081577),(313,8892267488468435869832),(321,3763527633344072458260),(322,15369732229),(324,32989308690452),(327,10939588632),(331,887268506998317097),(335,2213848007114798284806),(341,846777897163456660),(342,463918595072925721),(344,1787985133870661682),(346,815244452159545492),(347,60479716868135),(371,7583735853),(372,1022421581635739802),(376,123709958094993),(377,1031423831812882568),(387,9150666047628561055920),(388,508960090381033489),(391,32040297760945562395926534),(394,8855450585157538005104),(397,22542538678277),(402,80273342496835),(404,262474421489161483201370275844),(405,70126147096801536703266948),(406,136904097587350),(407,887298196832829572),(408,896305396087570564),(409,950348591616016516),(410,124804368744580),(412,178125984538628),(424,1468220762757849094),(425,1468229558850871302),(435,1035945575865442438),(438,9076847541189870796937),(449,1513271053555212304),(451,15053020595190753755202),(453,923326993851793540),(455,283749318056386565),(456,932334193106534532),(458,1044962113451778087),(459,986377388634980484),(460,62129655373895),(461,119860593524899),(463,6174679117),(464,7584202829),(468,2150170650171030010138756093460486),(469,1076480171736342663),(472,262473513614020486333089488900),(473,134154513129620),(474,73753035317191154129739940),(477,9150598493085333971064),(481,262463237744585285533027155974),(487,4058707082415199346758),(488,62129320009796),(505,901179),(516,1121528813467279513),(517,1085480221950484616),(526,1751949738842415122),(531,127008022667411),(532,12148088985),(534,123709823770783),(537,14765555860),(541,138005085651092),(543,495452590235639891),(546,59847953106111429574983815),(550,122060220711062),(553,123709488226454),(591,14610330271413866733609),(592,123160269340830),(593,1008928926910234782),(594,1071984270166769830),(605,1153054010859307228),(613,3959857188),(616,2271899778577775274351287710793772),(624,1062977070777794724),(627,98967322140813),(632,12027772588649064611918),(636,15369732306),(639,6308945939),(641,6778658893),(647,1153058410181042407),(651,1121530463137497257),(662,614087781132905173920030982280),(663,604186074244249544311061151885),(667,15052993569193063686166),(668,9003096605238333579460),(669,5838979091),(670,1153045213625245893),(673,279807395833728110513388732462),(674,262463237744553761984097738756),(679,13429734148748914294828),(683,131957301805228),(684,130307430383788),(687,508963389520404559),(693,1648379043114631246),(698,131957436235982),(699,131957436039342),(700,8892375605099149762725),(704,62128782958640),(705,7248535643),(715,123314603042287727302688800),(716,1652879341253935148),(724,436862909226844177),(736,4161183766),(741,1044949476048167047),(759,140754200363192),(760,140754200363161),(761,17181712589),(767,981902380337037398),(772,56631425687559),(778,8523080338336983064600),(779,999903581552427155),(780,486445391383273513),(781,1787965337157812228),(782,616566985794377865346520776836),(783,1751958533056086060),(784,1823994134176776196),(785,1842008532686258180),(786,454892702644117542),(789,3318031),(790,3557154857),(791,2435204416456364179460),(792,3350805),(793,105014904504479),(796,3318049),(797,123615875086324775648419849),(799,3252517),(801,1044962113653235737),(802,3252519),(804,8855482116403384385669),(805,1769972931565568044),(806,14352044320389790793794),(807,1783483730447679532),(808,14499618272979467206722),(809,1819512527466643500),(810,1842030525603495980),(813,53332488675408),(814,1153022671489089695),(815,277332120402588641210264829996),(816,56631627382820),(817,968387732626989206),(818,77380144857964065150337196),(820,92919001415813),(821,3252549),(823,9445755387320926019743),(825,3252551),(826,3318087),(827,7248240693),(828,83015275585544),(829,14942340130748496445506),(830,14610298737421724516418),(831,1824007332880343058),(832,1787978535861379090),(833,1801489334743490578),(836,3318097),(837,2190762707686417882119095995187244),(838,1116968032187777040),(839,9150242661430939549736),(840,3318111),(841,140749837828157),(843,262472306053458114634320543810),(844,80273342496875),(845,756685010740740136),(846,1026900988382969956),(847,1080944183911415920),(848,963850593599782998),(849,1153054008510218385),(853,1035908187637710950),(854,55528894308372),(856,684627416702812184),(857,1008886589873487968),(858,810728206269186100),(861,463926291520200745),(862,486444288650321940),(865,454900949786730537),(871,73753330478608783041462468),(875,12685000866),(879,1085495068646211720),(880,1085494518890045575),(886,77380144857964065150599372),(889,477438192128532521),(893,15369183379),(894,86871217586308),(900,9445818436615929086111),(903,56631627259945),(905,9445579743635178774673),(907,15503966423),(908,1117012568181407864),(910,454892702778163205),(911,56628204609558),(913,140752589652113),(915,47833453633555),(917,4094124070),(919,47830433693704),(921,508963389520125993),(922,1026940575633997924),(924,1116972980930379896),(927,4026966036),(933,102266460979345),(937,2804215865172004241414),(943,132503634845858),(946,756688860038086696),(948,1085491218543354009),(950,1080990366486618164),(952,508929300297359377),(953,27491079413798),(954,7010609527006506008721),(955,454896551270432809),(956,1153022670549541009),(958,213310356627460),(960,1108003719927292039),(965,1121523315976626344),(971,102266461036706),(976,123709689569415),(980,6577340475),(984,125906229543065),(986,51682885181459),(990,134152566751385),(991,30575813869615915354610820456695316524),(992,47830903496724),(993,7584145470),(994,1013432525396541492),(995,51682885394454),(996,8302030241950336450612),(997,84122774044758),(998,134154512662661),(999,14094344325),(1000,3910984495093021786156),(1001,60480052568134),(1002,92919001432200),(1003,1035947774888738918),(1004,101715094208552),(1005,17181909223),(1006,17181909161),(1007,9003074083391570215081),(1008,127008023134358),(1009,101712878960664),(1010,896315842521899142),(1011,609134509338806209880739856516),(1012,134155184259277),(1014,1112492474403037332),(1015,936857587298934929),(1016,101715430023208),(1017,3557064724),(1018,14765629588),(1019,101715093651496),(1020,1080948033208582196),(1021,262470492037476332793191841836),(1022,88255311515560969450618884),(1023,1098981675520925843),(1024,1121531563521417369),(1025,968383332164452484),(1026,990912325216272524),(1027,968375087102369939),(1028,1040445876421034153),(1029,10268885128),(1030,981897982156111924),(1031,936845491127328910),(1032,9445579743635648561311),(1033,1679507),(1034,62129655570512),(1035,62129320009808),(1036,127554691555481),(1037,51682885287961),(1038,1085494518219407496),(1039,77380144857964063808397509),(1040,981897982156013608),(1041,118207768879236),(1042,1085468676608802952),(1043,1679508),(1044,84122707067025),(1045,70124929098225129814695956),(1046,1941564),(1047,101165338525829),(1048,67707742001203571594543246),(1049,127558718603428),(1050,53332153090118),(1051,16712081561),(1052,2271904730338006202848682145497134),(1053,932341889620885640),(1054,1117010363385913439),(1055,62129185521700),(1056,53332622835789),(1057,1008890439170834528),(1058,4026966052),(1059,9224371956933029675167),(1060,12349284502),(1061,4161183782),(1062,1153054010859307213),(1063,140754200355045),(1064,486444289657053225),(1065,140749300031549),(1066,783720904035393691),(1067,51682885550105),(1068,53332152991769),(1069,262474118076930293647676858374),(1070,8744801638765108428936),(1071,508960090515308561),(1072,10847144917140509089798),(1073,436871705521209361),(1074,117658348167263),(1075,6174646341),(1076,8191210140077751656583),(1077,1117025213370474616),(1078,53332421533776),(1079,59380540940324),(1080,47834259308569),(1081,8302039248048468779060),(1082,7584129116),(1083,1121531563521933493),(1084,81915763957782),(1085,53332488675360),(1086,3557081110),(1087,134154512211989),(1088,1044961022799282309),(1089,238708374114467845),(1090,454892702174330888),(1091,120958896824467),(1092,62129655119919),(1093,963862685744357416),(1094,7748434239112925577363),(1095,136905708339384),(1096,990912327162519700),(1097,1085498917272559790),(1098,999886538451083406),(1099,135254830145686),(1100,101166412406932),(1101,136900540309652),(1102,1121531559494983849),(1103,7584071727),(1104,1013430876867526815),(1105,7248552027),(1106,1044949475913932933),(1107,134154848600212),(1108,1787965337627713540),(1109,56630687875097),(1110,1116976830026424440),(1111,7584145502),(1112,140754200477880),(1113,1121523316177813670),(1114,9076811512392852299974),(1115,1108009218089869510),(1116,60480052568111),(1117,463924644199129120),(1118,990895283188695173),(1119,131957435981998),(1120,33551491928950896100589612),(1121,103366441558065),(1122,60480052314153),(1123,62129319755817),(1124,463924093771915289),(1125,1801492083522560018),(1126,7584145475),(1127,62129655570480),(1128,12148039833),(1129,6913007695),(1130,770095),(1131,1153054010859249871),(1132,140752589553869),(1133,140752589668571),(1134,140752589643991),(1135,12349284485),(1136,7584129084),(1137,4021867623168180912174),(1138,136905708314808),(1139,33551713361930227492012084),(1140,1112493574183149727),(1141,62129320009776),(1142,990895284665180308),(1143,9076843046387410083975),(1144,74357461301979076927676551),(1145,9150301217023463555192),(1146,127008694296791),(1147,8412404431376664789092),(1148,1013430327111630998),(1149,1085494518957662374),(1150,936845490187804807),(1151,7584186415),(1152,1044962121102721159),(1153,56631627399206),(1154,8781650092015765151889),(1155,114362498031749),(1156,7382720599),(1157,134154513055925),(1158,140754200363223),(1159,136904768676024),(1160,60480052543535),(1161,62129320009769),(1163,6510305342),(1164,123314603042287727034376258),(1165,34156176199688194714189870),(1166,6641544022998964535348),(1167,7584178224),(1168,262472003526792244406432153644),(1169,127558718456006),(1170,7932901679850289528979),(1171,118209647992979),(1172,14942340134597927993410),(1174,123709890871443),(1175,4160954387),(1176,130857387729111),(1177,134155184259253),(1178,936857587298803845),(1179,136905372737758),(1180,123709957996749),(1181,9150589481488032718968),(1182,62129320009798),(1183,454917440850272261),(1184,32039744250525963392458772),(1185,936845489248239749),(1186,114361021636741),(1187,14610298741271156064322),(1188,124809335308436),(1189,122060220391559),(1190,62129185767492),(1191,9224385468831423414426),(1192,6577340469),(1193,876604),(1194,132506520756388),(1195,62129185620016),(1196,119860459266183),(1197,6308732987),(1198,14765711541),(1199,810729855536627764),(1200,73753330478608782034829508),(1201,1080983771162443888),(1202,802217790180640615974389973017),(1203,140754199847065),(1204,33853833920188962826453008),(1205,454889953395154949),(1206,74961075454362627395952760),(1207,9150553421901131186296),(1208,1117018059967438940),(1209,401455),(1210,81915763957768),(1211,342311506240749574),(1212,486444287844851717),(1213,999919526551478422),(1214,17614360195764927892965315670062546948),(1215,32039854985043497655459884),(1216,14429888645),(1217,876636),(1218,2150190453584585906418744278794244),(1219,59380540940356),(1220,55531578957860),(1221,876638),(1222,932341890560434312),(1223,8892375587506359509128),(1224,6510207008),(1225,7248158765),(1226,6778396717),(1227,770107),(1228,490947890223923237),(1229,108312969494662),(1230,9113637413006729183379),(1231,1116976830227726456),(1232,15503909014),(1233,1826878),(1234,1564766),(1235,118203875909655),(1236,1108003719927685279),(1237,33539064479766),(1238,548917),(1239,8412530502476195242009),(1240,74357498236005667501834374),(1241,127557309087877),(1242,1098993770954137747),(1243,936857587298787463),(1244,990904630581035153),(1245,8892267488468435869836),(1246,131957436063918),(1247,13758922905),(1249,56628204453895),(1250,252559716987521837668862312452),(1251,8412201745201760739369),(1252,8560253110688288637014),(1253,16712081592),(1254,140752589611215),(1255,140752589545631),(1256,67102983763327300746215558),(1257,1035950524204638342),(1258,136903292125332),(1259,62129789771824),(1260,436871705521192977),(1261,101167217713285),(1262,6198822165229935296552),(1263,59546385774528471940349992),(1264,508966138030718993),(1265,7785255666367503343748),(1266,828749752879349895),(1267,140754200477925),(1268,101165338624135),(1269,9003096605238333579428),(1270,1121526065091354820),(1271,135254360244374),(1272,132506654990502),(1273,51682885648409),(1274,1153054011261837488),(1275,1108018014988288207),(1276,1044961022799421573),(1277,1116994422614433833),(1278,1026919682362613909),(1279,140753663434974),(1280,596758434119235748101247860910),(1281,123709756670111),(1283,51682885287958),(1284,136903963328645),(1286,129757943210148),(1287,1008926177124515936),(1288,1108003719927685270),(1289,1802373),(1290,29140413947945),(1291,15033098307),(1292,238718270792957957),(1293,123709823836367),(1294,1071984270166999255),(1295,15369142419),(1296,1080990361922641959),(1297,60480052051990),(1298,92919001432212),(1299,11342651540),(1300,101165338624133),(1301,84122707067013),(1302,1121499673456427156),(1303,1040449725517054102),(1304,55529833930793),(1305,140754200461543),(1306,15369650324),(1307,136899466543252),(1308,463926289976598566),(1309,123708817047700),(1310,1108007568553951367),(1311,101165338640519),(1312,120958427021460),(1313,136904097587335),(1314,1153058409979617464),(1315,9187577559523157352663),(1316,1044962122512277657),(1317,508960090515251217),(1318,6912647215),(1319,1044962112981942297),(1320,1085495067438252168),(1321,118211392823431),(1322,1044962120297414791),(1323,123709487833223),(1324,16175079644),(1325,15101313229),(1326,15369732244),(1327,454892702778335252),(1328,124809201172684),(1329,134155183751315),(1330,1974497),(1331,33551602663466231138934790),(1332,981897982155882520),(1333,29139474219027),(1334,51682885484569),(1335,32040076413534073967444034),(1336,131956228079728),(1337,716156463324659847),(1338,4161183791),(1339,134155519803597),(1340,7584186447),(1341,14765203589),(1342,391830761445163027),(1343,120960239321221),(1344,47832916992025),(1346,436896997979660305),(1347,120959433744517),(1348,101165338525719),(1349,6510272574),(1350,9999654948),(1351,9999712309),(1352,17181712606),(1353,15369691284),(1354,127558718480548),(1355,436899746758729745),(1356,1044961022799741061),(1357,120958896709765),(1358,14966202471),(1359,9003096605238199337156),(1360,62129319977047),(1361,15504023716),(1362,7382769751),(1364,136904567349432),(1365,1957982),(1366,65894242622850079749456006),(1367,56628405936150),(1368,463918593932075033),(1369,140754200338616),(1370,463922444504473625),(1371,3763559177233161723908),(1372,463926290513526825),(1373,1116974630197821560),(1374,53332152729625),(1375,4239536171769933726358021562687630),(1376,136905708331192),(1377,61029270994966),(1378,55529364168745),(1379,1810540),(1380,65894058146399393546289284),(1381,51682885386247),(1382,134155184144531),(1384,1085494509628276761),(1385,1098999269451997332),(1386,51683154124822),(1387,6107619350),(1388,1080948033208762480),(1389,132502493905049),(1390,436896995362414609),(1391,86871619854359),(1392,65894242622850078675615876),(1393,1153054010859184287),(1394,1819512527802187820),(1395,2251609936497372893390938084573223),(1396,9003001988958993432724),(1397,9003001988959396110484),(1399,116004987002950),(1400,62129319518230),(1401,62870636630566821218623528),(1402,51683154124825),(1403,69521646793546584151105561),(1404,14765555865),(1405,9003074083390563582116),(1406,62129319927895),(1407,125908041408665),(1408,99517145039007),(1409,2679079),(1410,1031438677166071944),(1411,125909249368228),(1414,604184865318402908084122222745),(1415,127557309071495),(1416,132505782591621),(1417,125908846715044),(1418,499947392092069910),(1419,855787295642820753),(1420,9003074083391570092165),(1421,15369691243),(1423,134705074331846),(1424,9187586565073077551302),(1425,8052379075887457743594241323638805),(1426,74357719601440902301991080),(1427,9113772563881805840580),(1428,1108009217821393103),(1429,1117016417613045880),(1430,8302039254093500825732),(1431,557138912068617926374031491174),(1432,1108010317802823878),(1433,508967236401438737),(1434,508963388110741521),(1435,571996308160244826373180506246),(1436,123314344747336098625716290),(1437,122060220711091),(1438,75264635322576059558822052),(1439,1826926),(1440,127558852304982),(1441,134155519803588),(1442,2150170653798176453410861072367660),(1445,16175112355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690195,get4 s2690195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32a101c41f0fcd 0x4404486a108f2 0x1c39280170036 0x157438b872c841f) (w 0x83c34e85410b0a 0x1c940f583e7092e 0x22435086f5000e 0x1e00b801b0022)) (q (w 0x15740da85050d55 0x3e430282c10ab6 0xccc198833508aa 0x17743554089800e) (w 0x1fba044c0890f86 0x22bc355420f881e 0xcc422882418bba 0x11fc41180070666))) (q (q (w 0x1c1988823089a 0x24f41e48542853b 0x148c1f3869d0b0a 0xcbc192837b06ee) (w 0xb962ae80070662 0x19409680cf086d 0xcbc578869b05ca 0x113407c80070666)) (q (w 0xb9623f80070662 0x13c434d85a70a6d 0x195426e86750a46 0x14fc2a487350ca6) (w 0x117422c85f710ea 0x113407c82e5070a 0xcbc34c833508fe 0xe5c1c8843d0662)))) (q (q (q (w 0xbfc2d680070716 0x157414e86b10602 0x90612085dd0d56 0x140427d82510aed) (w 0x984591849e85cb 0x1ad40c986ad03ba 0xbfc59b8a0f135e 0xc9434c81c90d36)) (q (w 0x10f4199838b072e 0x142c34e829d0d62 0xcc41c8824105ca 0x6d42bd8335000e) (w 0xb9428c81cc8393 0x1c19883910482 0x7260e4857b066a 0x9041e4c51905c9))) (q (q (w 0xcd400383310722 0xbac18c440f8af6 0x103c34d82d50eee 0x724282824b05fa) (w 0xb94285869d0532 0x1c19883910482 0xa74143857b066a 0x90419882e50a2a)) (q (w 0x15ec0038391066a 0x26bc28c869a8393 0x142c0e486b5087a 0x15ec19a833105ca) (w 0xe4414e86b10482 0x2a450741c9800e 0xe5c1c883330392 0x2a614e80070716))))) (q (q (q (q (w 0xccc1988b3f0895 0x1aac2ae8241000e 0x11fc04440a98152 0x26c2044c0a90c0e) (w 0x173436740a98a2a 0x11e427c41c98a42 0x1af2120c0070666 0x1a742a0832f0092)) (q (w 0x2d0a024c0070482 0x9942c542418b9e 0x21d434e424b87e2 0x103e2a086bc853b) (w 0x10cc2e980cf0d3a 0x1c199832f0862 0x142c55086aa88ab 0x10bc20787350d9e))) (q (q (w 0xcbc19a857b019e 0x283c04485ff08aa 0xe5c1c583910092 0x28d414e4049800e) (w 0xccc22a84690092 0x174c2184049800e 0x24c3198306853b 0x5dc13d86d7016e)) (q (w 0x12434d857b0dfa 0x12143fd4177800e 0x12dc235825f04c6 0xfc418480730b16) (w 0xf9c0bb425f82e2 0x97c00f8239011a 0x1a6c1928699141e 0xb9c2a086770092)))) (q (q (q (w 0xe2c1c880890bfe 0x1aaa0bbc007072e 0xf9c0558809119e 0x2ae0038331065e) (w 0x16142ae83c90d55 0xe4419a857b0156 0xcbc198820f003e 0x1a6c0bb87c1000e)) (q (w 0x2242ff85410092 0x1c1cb838b0722 0x29a2044c0cf11c2 0x16b42e7808915f2) (w 0xa7434e84310866 0xe441cb8333065e 0x29a2044c0070716 0x11e42fe8177144e))) (q (q (w 0x174c217869d0a82 0xe2c1c883970b9e 0x11a4024869b000e 0x5dc47040ab8112) (w 0x23420941778bbe 0x1a72107c37506f6 0x3a4358852302ee 0x15ec107852b0e72)) (q (w 0xe2c1c88331065e 0x11e4024869b000e 0x224199832f086e 0x242a024c0070156) (w 0x1c199832f0bae 0x2a2024c0490d6a 0x160c22040898bb2 0x125451e40a9882e)))))) (q (q (q (q (q (w 0x5de2488a3c8157 0xde2107c24f0d9d 0x8ac1d781ad0062 0x1a8211cc6cf09ba) (w 0x2c2127c0790106 0x176456040b180ee 0x98e23684b884bf 0xa7601f84db0361)) (q (w 0x10c401e833f0361 0x14844fe8432860f 0xfc543429d853a 0xf2619f832a807f) (w 0x6c42e78307053a 0xf2451a41b1807e 0xc1e24d80ea853b 0xce21e4c41f13a9))) (q (q (w 0x14ac44744138cd6 0x11f423a8012885f 0x17741b088b488ab 0x11dc238801288bb) (w 0x175c4da403f807e 0x7ce23b81f2892b 0x127e05f80c502b1 0x31a24ac4230929)) (q (w 0x285406880d305da 0xa1c15f87f3108a 0x12d41e283f4896f 0xec33443f58972) (w 0x13ee3058a4489b7 0x2cf229bc49101d5 0x7ba2a1c5cd099a 0x94a2b0c2c304fa)))) (q (q (q (w 0x11d421a425386b6 0x11607480448b0b 0x10d22fec4790979 0x182e2eb842301c6) (w 0x1ad2123c555048d 0x434228462980f6 0x19a629089228caf 0x81610283550025)) (q (w 0x11841ea83ad1019 0x11a407484348deb 0x1cc61a28a3a8e37 0xc8c3bbc2eb0bf1) (w 0x1ee62a088eb04b6 0x1b3a3ddc1110df1 0x39451547e78686 0x1fbe24b86f88fd7))) (q (q (w 0x20263398947115d 0x17da15bc4ed056d 0xc7a237c91b08de 0x173c0bc48b58dae) (w 0x183428d85e882f3 0x233e08b86f88a37 0x1992404c80909e1 0x199636b82f90ade)) (q (w 0x1b5a475c14902d9 0x1c2632e870904e2 0x10c2485c171025d 0xec21c491588fa) (w 0x154c2fb81ad08d2 0x174c29c84e30a7e 0x10ca21cc507099a 0x107c225450786e2))))) (q (q (q (q (w 0x154e3dd844c8a73 0x248e1fb88f51019 0xfdc495c65b0ead 0xeb423483e7101a) (w 0x24f637a87170eaa 0x1d5449e84711255 0x1bd423483e70e2e 0x6f456d873a9257)) (q (w 0x15044818761036a 0x17dc29f84dd0eb2 0x1eec07585ad0b72 0x1c54102836906d6) (w 0x1d6c37a83ad0696 0x1bd42a984691256 0xfec23a880c81d7 0xeb423483090d82))) (q (q (w 0x154e3b080eb0dba 0x154c3ab83f70f91 0x2a5c3ab4553875a 0x154c208840d0d82) (w 0x11a41f380eb0dba 0x196c23c875681d7 0x11a41f380eb0eaa 0x14e62ed853881d7)) (q (w 0x28d419f85c50391 0x1bd61e985388aa7 0x270a3e4c0e90db9 0x127440646098c12) (w 0x45435a49038936 0x156c498876c9257 0x142c1288500927b 0x15dc2ee835b099a)))) (q (q (q (w 0x1ec1bb45758aea 0x270604289e2936b 0x275608889030899 0x24aa4f1c9030df1) (w 0x180a4fec44d1296 0x17ec16c85f711ce 0x3a444c48e78c0e 0x3ac25f4899859a)) (q (w 0xd945174a058986 0x1f41ac8b049417 0x174c19f8acc9457 0x240c19d8914945f) (w 0x114422685ad0df2 0x233e467841f06ba 0x195c4ea85ad0765 0x1d6426484f50696))) (q (q (w 0x1d6c37d80dd037a 0x2143f0873b0d6a 0x107c37c88cf011e 0x13d63dd880b0f76) (w 0x233c32bc0f312bd 0xcb405f83308f77 0x278a196c5391486 0x11dc406490388fa)) (q (w 0x245608b892a901b 0x13620a6c14d1249 0x1fd44f1421b8436 0x118c4ce44d99206) (w 0x27f448a8205089e 0x233c1a086b50df2 0x118e26c841f0e2a 0x1be422783411229))))))) (q (q (q (q (q (q (w 0x107c23184350b5a 0xa34573446389b2 0x25fc30282bd0582 0x239c24488e70906) (w 0x17dc07c821f0a96 0x11a422787590bf6 0x10dc21985ad0ba6 0x1d743a8875708c6)) (q (w 0xa3623c84d9083e 0xd0423380c5072d 0x113c51e841f040a 0x10cc2d685af163e) (w 0x107c38a828d086a 0x245437c428d89b2 0x16b42278433068e 0x107c14683b309b2))) (q (q (w 0x7ca146c28d08fa 0x1eec14642c18c22 0x113e23a8846851b 0x10c2231c4751009) (w 0xcb413444d98b9e 0x2032196c41f1412 0x44409e46b588e2 0xb7c11182488f77)) (q (w 0x34c01287f28447 0x101c05842499106 0x1d2c18182108163 0xb7e29783be8423) (w 0x15ac4ad82430b31 0xc0e24589090c0e 0x1c8a013c0270671 0x2d2c39b440788f2)))) (q (q (q (w 0x2204197452f800e 0x12434f459989c6 0x17542cc81ab0d3f 0x1e00387368b33) (w 0x37e06f80f10d3d 0x1c8e21084750861 0x1cde06e80ed0721 0x201623884771041)) (q (w 0xcec406c40506fd 0x220e16c88e2908f 0x206c11d85f70bf6 0x2c0c43048cf94da) (w 0x25343b0486186a6 0xa4c02448e38eb2 0xaac2ea81ab055e 0x11c423b87189207))) (q (q (w 0x24ae0a3816c922b 0x195a4a6c5d70ffd 0xa540a6465781ea 0xa562918a48829b) (w 0x2c824afc5d51631 0x10940bb499d8bb2 0x146e2e6851a82ef 0x248a227c421089d)) (q (w 0xf5437a49238806 0x220e29888828deb 0x197a430c04f10c1 0xe6c597465f8a66) (w 0x278e0688a6a93ab 0x2afa4fec5d31619 0x3843fa43d987b2 0x27fe30889fe9413))))) (q (q (q (q (w 0x130623984930981 0x1a7a40fc81f0dd9 0x5240a28a3b8026 0xe1c245856a947b) (w 0x8644c94a458d5e 0x21120c6c18d03ba 0x264e17785f9043a 0x11be326869508dd)) (q (w 0x227234aca6f0bed 0xefa164c5db0592 0x226a1dfc0990aaa 0x2184503455581d2) (w 0x1312430c10310b2 0x183c23c824106de 0xdbe3b981dc8483 0x2c216dc2db1355))) (q (q (w 0x38453140b1812a 0xf1c1e286028ee7 0xb2e16585ea878b 0x291a2f5c49311b5) (w 0x11e4178489b8a4a 0x236e23c8a12913b 0x13e24a7c149129d 0x180a4d5c42108e2)) (q (w 0x22ac24384ef89de 0xc82524cabd148f 0xd9a531c27d059a 0xcfc11c43678a22) (w 0x29ae2e984cd1546 0x217619e885d09b9 0x28fa305c4790c15 0x18ec0984a3f8226)))) (q (q (q (w 0x2464131463b8256 0x165c2428481070e 0xdfc1b3837684c7 0xd040428a7b01d6) (w 0x3ae27a810f123a 0xd9e11883bd0ab1 0x1216243846b11cd 0x24422acc48711a9)) (q (w 0x2a122cbc4c91182 0x23563aa86c107e2 0x142c26685d30441 0x275c2c387590a7e) (w 0x35c01c422184b6 0x162c48c86230c62 0x1d742a088a312d6 0x78c31140398ea2))) (q (q (w 0x12c448c80690c76 0x246c47387b50b16 0x15942b18485090e 0x235413d873b0442) (w 0x1d543a8875d05ae 0x18ba06bc6dd04b6 0x276408080fd03c6 0x1d2c39d86c110c6)) (q (w 0x1c5436e80d70f2e 0x35e12d87550ea2 0x29742d2833711c5 0x11ac074804d15f2) (w 0xfa41f5875d08d2 0x1d842c585f70ec2 0x886326877c83c7 0x6540ed862f0261)))))) (q (q (q (q (q (w 0x18ec336802687d3 0xfae03489770ea6 0x16941f485810881 0x1c9c1f584d3107e) (w 0xe64146875500d2 0xe062a087510702 0xe1c28183e90b15 0x1d7439380a90c46)) (q (w 0x1a40ca85410ea2 0x1944281858a8153 0x1ed4097858303b6 0xd4c106867101fa) (w 0x1d443ae80690152 0x2a60ca83810a82 0x1c9c3da8583061d 0x17dc41f898907d6))) (q (q (w 0x1d741c080690152 0xa343aa85410ea2 0x1f4416c8a6c8153 0x238414687550eba) (w 0x97413085f7095a 0x1ed207ec0a90a82 0x3f42c58039095e 0x2a414687550a82)) (q (w 0x29bc22d89f28073 0x162c28183c710ea 0x15043a8875d13ae 0x2a614687550072) (w 0x3f6470895b0fa1 0x1d74054825d04c2 0x22743ab40a98dba 0x65613286c108fe)))) (q (q (q (w 0x76e05486dd0072 0x16042818a6f10e9 0x2a42c181db0b16 0x1d443ae86dd0072) (w 0x2b1c25e40398a82 0x12ac43a40a98eae 0xf9c2a0847f0152 0x63c19b883e8153)) (q (w 0x22244ad87d1008a 0x2a40f1875711c2 0x15042bd875d0b16 0x13d43aa40a98072) (w 0x256a054c0390152 0x1d7447087d1090e 0x1d54054826104ba 0x3f20edc03909ea))) (q (q (w 0x97413081db032a 0x2a6489875d0152 0x3f62a088a31231 0x3220cac3470865) (w 0x22e226835d0116 0x32626c81b11529 0x171419580311065 0x17dc44185fa8363)) (q (w 0x8362e989ea83b7 0xe2453b803f0655 0x2a8c19f850b0d9e 0xe43ac85d3099a) (w 0xe62bd84e90e76 0x35c0d689430d81 0x1d5c11583af0ee2 0x1374367818909ce))))) (q (q (q (q (w 0x1cec19f8aa30072 0x1b742e98761099a 0x13741dc86ce8073 0xfe2e9833f13fa) (w 0x18a206bc76d1549 0x12ca130c80b0fd6 0x23f21a3c46d073e 0x29aa1c0c2810822)) (q (w 0x133401f43998a16 0x2e441c403f8a16 0x15642438859156a 0x6f451c439f954a) (w 0x22321f4c97f1072 0x1c6c07482610b6a 0xf1c07584150cb6 0x1b741f483c10372))) (q (q (w 0x1d740548761073e 0x2a942ac86f90ea2 0x1d5424383470c0e 0x10e43ad40eb851a) (w 0x1d540dc88d3082a 0x6343114261851a 0x20e41c381bd0242 0x1d443b0826112fe)) (q (w 0x181c27f8aa50ab2 0x1d6419f8487068e 0xa343aa848501d6 0xe2090c73b0eba) (w 0x15ec06b850b007e 0x121407587590242 0x1d7439d828d0eaa 0x190c36e40398eae)))) (q (q (q (w 0x7dc26d891c807f 0xfc166808f027a 0xa343aa80390df2 0x14a413e80eb8eae) (w 0x291c50341218072 0x226436e8103031b 0x121c01c81210eb6 0x4863ab828d0eaa)) (q (w 0x96c3ac854103c5 0x121c01f80eb052a 0x35c28c84e90ec2 0xa343aa87570242) (w 0x24f43ac40398072 0x287201fc57b10ea 0x184425d40d79662 0x281416087c481d7))) (q (q (w 0x12f2090c0390c22 0xe4491803f08d2 0xe43f781210ec2 0x2a4084873a807f) (w 0x1cc2054c1210ec2 0x1b74054875901d2 0x105c22180f90206 0x21cc4cb839d08de)) (q (w 0x12a43a8875d08fe 0x1be401c85630aca 0x4843b0803f0eaa 0x48444c83988213) (w 0x156c28584a483c7 0x986561881a83ef 0x1b7408181f7036a 0x78e01f875503c6)))))))) (q (q (q (q (q (q (q (w 0x1b720fbc10304c1 0xb6c07c81030152 0xf9c2c589950fa2 0x150443a8469097a) (w 0x4240f1875911c2 0x4843b085650eba 0xfe01c803f0eaa 0x242424685490d29)) (q (w 0x42614687551242 0xe8417f83010c06 0x1d443ae803f0c0a 0x4843b080390952) (w 0x1d443ae8108807f 0xbfc1d080390952 0x42630186050602 0x4840f1c76d0ec2))) (q (q (w 0x1f24219403f807e 0x12f41b58369149e 0xe401f83570d6a 0xd6c303847f0eaa) (w 0x2a43ac4261807e 0x40c20a86dd09f2 0x1ad4223844101f2 0xe41ad83570eaa)) (q (w 0x984300803f0696 0x78c09087610212 0xe6c10240398242 0xa4c06d8a2c807f) (w 0xebc1e985fe8153 0x2bfc29187df06f6 0xdba06dc33f0ba6 0xc1437f4109836e)))) (q (q (q (w 0x6de1d288668243 0x17fa0f1c7210dad 0x12fc261847107fa 0x1841bd426183e6) (w 0xa360fb8a2280c3 0x2ae0bb80ab0031 0x26ba016c02d0441 0x35a0bbc43d1526)) (q (w 0x23da06bc5dd06b6 0xb840664295821e 0x1cd4109869d0842 0x59c05280a3013e) (w 0xb8c10942e18e52 0x5940518735089e 0x2540498729014a 0x9640da881a82cb))) (q (q (w 0x1ca436b82f50e96 0xa54373847f03f6 0x55c170816502da 0x2540a980930122) (w 0x124c24c873485c7 0x45c08a869c85eb 0xbd43c882e30f0a 0x24c170816502da)) (q (w 0x54c0ab8091012a 0x127424d873482a7 0x1ca4319815282af 0x11d444841538126) (w 0x2324282879c82cb 0x9ec0e6c745039a 0x2340e686e685c3 0x1e143c882e1016a))))) (q (q (q (q (w 0x73637382e90416 0x9ec3ce88c90e89 0x14402e80b50a0a 0x59c14a86e7039a) (w 0x1e440a388e905d2 0x206c37341cd8f0a 0x1a740a28167052a 0x2d412c81b500a6)) (q (w 0x1e140e682130e96 0x55c1f083d507b6 0x294048847f05ea 0x2540a981650e6a) (w 0x73639480930c66 0x14402e83d90169 0x5bc3a581450d3a 0x18cc0e6892b02da))) (q (q (w 0x1ca40b28735014a 0x54c04880950126 0xbd40fd8790839b 0x184a0fdc1570f0a) (w 0x1e444648745059e 0x16540f882d48417 0x14143ce820b0c1a 0x96410988e905d2)) (q (w 0x2d418f831903f6 0x24c0d981530e52 0x1b9c02e805f00a2 0x59c07a82f501d2) (w 0x27c0b681570f0a 0x53c04880e10d3a 0x1d1202fc095039a 0x1d2c13d82d71282)))) (q (q (q (w 0x5b40ab878500be 0x2543b587290f3e 0x3d401c814f019e 0x734070869d013e) (w 0x24c39486330122 0x38436b815880bf 0x51402f87290146 0xeb41ea87348123)) (q (w 0x56c11184610166 0x5a4070872902b2 0x2460a2805f0122 0x127c0a7c3050dad) (w 0x24602f87290122 0x56c23083ad0e69 0x59c05980bf07aa 0x1b5c051826f02da))) (q (q (w 0x2440a2805f0e52 0x24407081588123 0x24aa02fc05f028a 0x2463a582770c66) (w 0x652051c54110a1 0x44c50540b388ee 0x121c0dc804c82a7 0x96c3498ac4809b)) (q (w 0x1d343d581579572 0x2acc4b385150f46 0x6ce41b82d10bde 0x96c10c854b0f7d) (w 0x2ae430c8ac5149a 0x73412f87aa839b 0x1e643d7803305a2 0x6ce41b81b30c1e)))))) (q (q (q (q (q (w 0x1d320fdc2d104bd 0x6ce41b81b30aaa 0x2232105c07b13c9 0x82c34f80d90216) (w 0x16ec2de88df0e16 0xb440d987a311ca 0x42c34f41b3906e 0xbdc01c42238416)) (q (w 0x1a7c07389e884df 0x276c41b826f0152 0x2a60d982d10072 0x1d320d9c2c71395) (w 0x10f41648aa9135e 0x2ad4580874c84ef 0x1e3424380070e16 0xb1c12f87ab04ee))) (q (q (w 0x17bc2dd824084ef 0x9dc3cc860f1162 0xe416381b30dde 0x11cc4b141b38152) (w 0x9de38f87aa8483 0x6cc14381030fb6 0x1d3430780a90dde 0x183c3ed4295801a)) (q (w 0x131424883148593 0x90216bc9cd097e 0x1e344e682d708f6 0x25a2120c60f052a) (w 0x77c316829580de 0x2b1455c872b043e 0x64c3d781bd0c32 0x1f6c3d542d78e9a)))) (q (q (q (w 0x1e8c3ee82d705c3 0x1d3216bc5db13ce 0xb8408182870e3e 0x1f7437782d70f1a) (w 0x190c510881a85af 0x1a7a170c74d090e 0x1e04538803d110e 0x1e34385841f1352)) (q (w 0x179c2f185e505c2 0x38434f42e18626 0x3cc3e642e381e6 0x32423e8b2685d3) (w 0x1e8c29088e5067e 0x1dec3d78299039a 0xb8412f87ab0e9a 0x1bbc120879905ae))) (q (q (w 0x1b42064c1b30152 0x1cfc1758b170b52 0x263216bc103059e 0x5c4368808d04f6) (w 0x10d42348a7110f6 0x33c2e7842f0b76 0x1c2c30382fd05ae 0x1e3216bc2cf090e)) (q (w 0x14ac16782d7121e 0x1bbc12087990192 0x26ea064c1b30152 0x1a8c2d186d706ce) (w 0x1b2a120c2810822 0x1cb4267824115ba 0x20cc01d861c8483 0xee292833f146a))))) (q (q (q (q (w 0x16ec01d87db15ed 0xa6430681790b72 0xb8655881b285af 0x2a0417e82410e09) (w 0x18343ed82d705c2 0x6cc064852504da 0xc7c474875e8483 0xb5e388884505d6)) (q (w 0x29f4096817100e1 0x187c4be862701a2 0x1bdc16b81970332 0x2a0417e830105fe) (w 0xb5e08182870e92 0x1d1c16b834f10ad 0xcc24382410e8a 0x16e42dd803b0fb6))) (q (q (w 0x324136860d02f2 0x2b12120c1b30532 0x2ae4425825b10a6 0x1e143a08787037a) (w 0x16e42dd803b0482 0x183414c87db02f2 0x9060d980c904da 0x864316872b0529)) (q (w 0x2ae456281df0a62 0x8660de81930c32 0x166c2d182551125 0x243412042558616) (w 0x906064860d0a4a 0xc7a14ac3110cc9 0x14fc12d82eb04aa 0x1ba430c8ab9158a)))) (q (q (q (w 0x9b436d860d0fb6 0x153a12ac5251396 0x1a9431b817307da 0xea16bc6550c3e) (w 0x1b9c28d85b90b76 0x90413681b30532 0x90412a80c90152 0x90606481b30152)) (q (w 0x16e42dd803b0dcd 0x183414c817904aa 0x1b7a006c6e5001a 0x103429e89d300aa) (w 0x1cd410c87d68077 0x19a440f83e11042 0x14943ed803b06ea 0x24dc20684c508c2))) (q (q (w 0x131423d826d0c1a 0x1834486860d081a 0x1e2c3c9403b8a4a 0x17a43c885b10432) (w 0x149430685db0a36 0x2abc3a141798e86 0x1f6c3c942558206 0x18340bc878304aa)) (q (w 0x904006826d0076 0x3605481b30192 0xf0c3f9812703bd 0x2abc17f80fb01fe) (w 0x1ebc3a681bd1096 0x2a3201dc7ab0ef6 0x3265898a5d0312 0x106434f8a570f19))))))) (q (q (q (q (q (q (w 0xbac176897d110e 0x1dec3d782a10e3a 0x49e143847911b6 0x16bc0bcc493129d) (w 0x33c413843512c6 0x13242d58415024e 0x11e421680c90f46 0xd1c4bf40c9850e)) (q (w 0x2492093c9930c0e 0x3840a288970b7a 0x26a422a41b3822a 0x1a7c1748a130b5a) (w 0x77e20f894b0366 0x12cc25a81710705 0x49c329846b0d12 0x1e340ef847f132e))) (q (q (w 0x3243cc88d31492 0x29344c9877b0f5e 0x912064c7ab0e16 0x8f42b481c1046e) (w 0x92445441c18602 0xee064803a846f 0x12da064c2ed0bf5 0x2e4223423d8326)) (q (w 0xc0417f8655148a 0x40c303839d1326 0x1264249878d12c6 0x1dec3d7870b092e) (w 0x15c197424188fe 0x5ac0b684310ee6 0x10840bc81490b5e 0x236c52d842d12c6)))) (q (q (q (w 0x1c2c15e82fd08f2 0x90438b878d0206 0x15e2748287000e 0x3e408189a10f19) (w 0x190c0f6878c8483 0xc7416a85190cde 0x6d438581230532 0x90415e82fd057e)) (q (w 0x248456541ed850e 0x11b431089990cfe 0x34c591819d08d6 0x21142fd85f901a2) (w 0x18fc0f682eb0e7e 0x8ec17f86530c9e 0x264c12082bf057a 0xec02b87990c26))) (q (q (w 0xa1c006877b0f5e 0xa8401580d48077 0xa1c2438acb108a 0x1d3456287a280af) (w 0x4445478a251526 0x1bbc02b878d0e16 0xa5c21940578076 0x258a0f6c4690bea)) (q (w 0x1c2c2b581650782 0x152c3bd87af1252 0x1bcc35781ed0bee 0x64c08486530caa) (w 0xbb417582870f5e 0x289c3a6882705de 0xec377805701d2 0x142c07c827680af))))) (q (q (q (q (w 0x17144e086cf026e 0x174c19f8a35143e 0x15c3d14109800e 0x209c513874d0212) (w 0xec377828701d2 0xd6c4da869e80af 0x8ec4c24109884e 0x90614385c1057e)) (q (w 0x1fac09b807b0d3d 0xda45018962848b 0x11e40228827085a 0x9563cc870b01d2) (w 0x119c062810f0d3d 0x2bac28385af026e 0x29ec210800701d2 0x31623884bd0e16))) (q (q (w 0x1bbc06284930e15 0x9b623c842c818b 0x1ec56c42778e16 0x11dc19d83770866) (w 0x31413b89630806 0x1bbc02b879904aa 0x11dc3fa403b8076 0x201c51f869e80af)) (q (w 0x27a434f40c593b6 0x276c3fc842903fa 0x95601c81fd858a 0xacc4388031023d) (w 0x11a41fb85fb05d6 0x1054210843312c6 0x1f3c1a080b30b92 0x1a7a059c5d701ee)))) (q (q (q (w 0x1bbc01c80b30c16 0x1c2a059c03b04aa 0xc41bb40f7924e 0x2cec1fb82b31336) (w 0x1c1028963163e 0x11cc44840318d3e 0xbdc06f8a5b0062 0x1e3438580f7092e)) (q (w 0xc601d80390166 0x258a059ca570e15 0x24ca07bc70b04da 0x175c53b80f708e2) (w 0x3dc23f8938823f 0x105421084430f42 0x2cc3c68103023e 0x95437780390062))) (q (q (w 0xd641ba40318076 0x27c03b883a8167 0x25434f874b12c6 0x58454d8887028e) (w 0x11a417b816502ba 0x121c4674095800e 0x254377878d0f5e 0x1e6401d86d10072)) (q (w 0xad43a640958062 0xe4003809515ba 0x1e643c686ef0076 0xe407a870b0062) (w 0xec01c81fd0076 0x31616280c4812b 0x204207bc0f502ed 0xbdc3a680070c26)))))) (q (q (q (q (q (w 0x34018803b0072 0x17243c0869e823f 0x1fb415582af0356 0x2c400c41778baa) (w 0x252c368849d0936 0x5dc06780df13b2 0xbdc08f89af124e 0x25406286ef087a)) (q (w 0xc43cc803b0072 0xb0c07b874c81bf 0xe406286ef01be 0xc43cc80950076) (w 0x6424d816e8063 0x2d404983fb0c66 0x27c0588211015e 0x1c2a01dc11700ee))) (q (q (w 0xf8c0b340318062 0xa2c08e409582d6 0x14441ad89b2813f 0x31613c8246815f) (w 0x37e26184610989 0x20b207bc5111681 0x874152411d85d6 0x23b208fc2ef0bf2)) (q (w 0x5de138875f0dae 0x21bc33083a7004d 0x7f61d38976804f 0x155a108c60d0aed) (w 0x17342a184df068a 0x8760d68509099a 0x19241a483b913d9 0x91e28484cd1532)))) (q (q (q (w 0x12212ac55703c1 0x7b213bca9b110e 0x7b62fb86bd019e 0x122145c89f0ff5) (w 0x98a14bca130ee6 0x26bc01c42a58c46 0xb864ef8432856b 0xbd62b683610949)) (q (w 0x14c1be858d1379 0x1334459808904a2 0xa4c07182b280a7 0x9462408ad48113) (w 0x145a149c60d0a1d 0x11540ca42f7859e 0xeac1be41958026 0x1f8a182c37b094a))) (q (q (w 0x2002185c1d30bbe 0xb9c34543118b9a 0xc2e185825e862b 0x176459288bf00a5) (w 0x14e4278509099a 0xb2e01c85d10595 0x1bfa1a2c1110cc5 0x7b4470434f8e12)) (q (w 0x8ac10e43618a82 0xcfc551824713da 0xb1c01c83610dce 0x1b6c006857b04be) (w 0x16120fdc30b03f6 0xed42a1421d8842 0x97e4778900848f 0x1bfa073c0e70071))))) (q (q (q (q (w 0x1e84556430b8206 0xdea1b4c40307ee 0x2b821b5c35f11de 0x174182436f8026) (w 0x145443b430580a2 0xe7e01c85d10bb2 0x11cc1d3c0191475 0xe9a1d5c47b125a)) (q (w 0xf3434b43a7803a 0x14242668246876b 0xdbe00c836e848f 0x6b21e3c4890965) (w 0xcf412383af114a 0x14c100825503c2 0x14541cf829905ee 0x173414984cd0b9a))) (q (q (w 0x786070821c80a7 0x1e4452f80cf0439 0x8061cf82870e86 0xba2123c1e10039) (w 0xb941af83310842 0x17641498007074e 0x26c2003c2470a2a 0x267417b83d704be)) (q (w 0x14542ec800706ae 0x6d415f40078b9e 0xe7c14383e1094a 0x112c3f080f90a2a) (w 0x1bda123c5d906b6 0x33c38182f714be 0x298424d846104d2 0x17641ad844b048e)))) (q (q (q (w 0x16c42e2839f050e 0x17455584a4848f 0x17623f835f0a2a 0xc34108825702cd) (w 0x8461af8515094a 0x16430382fd02cd 0x17423f84a10422 0x16c42f68a3308ca)) (q (w 0x14c12385150bb2 0x1bda02ec00714c2 0x1dc18586b910c6 0x15dc12b806302de) (w 0x1bda031c35f094a 0x5bc0b3c70306c2 0xc34100806300b2 0x17b414982f7001a))) (q (q (w 0x91c51985150bb2 0xe7c53081fb00a6 0x16602e80070b62 0x17402c844f0029) (w 0x91c2df81fb0246 0x560038a6100a6 0x10c401e81e1065d 0x61c530801508ea)) (q (w 0x5600385b10b8a 0x1e1201ec8750f21 0x7ec01e88750c86 0x11a402982470a2a) (w 0xf600385b1052e 0x14e0298167073d 0xf841ea85cb0949 0xc3402980a702de))))))))) (q (q (q (q (q (q (q (q (w 0x28cc01e830505ee 0x176400385b10bda 0x541ab83930a2a 0x17141b54007801a) (w 0xcec23e8431052e 0x1c28a85d90b9e 0x100c1d34007801a 0x1e1648006802b)) (q (w 0x1cfc01ecb230c9d 0x14e1438033142a 0x1c1202cc57b0019 0x11e43b9405d8446) (w 0x59e211836880c7 0x234c43a846d1011 0xe20b7c55d0992 0x2b8c4104187858e))) (q (q (w 0x78637b85eb0582 0x273c02c83ab097d 0x17cc41041fb8c1e 0x183c4e781fb0926) (w 0xbf43e141fb8dee 0x5b404881548403 0x4440748a3682ab 0x5c445786db1116)) (q (w 0x1643a680070e8e 0x1d1a108c1fb0e86 0x1643a680070402 0x88e55287408403) (w 0x1c3a382478aba 0x12740aa42558e9a 0x1afc05282550dea 0x11f423a82111042)))) (q (q (q (w 0x7ec3a180590e22 0xb820aac6f70402 0x80636d87e301d2 0x1d1c2ae82690445) (w 0x91a108c74d000e 0x7ec3a187110076 0x1643a680070e8e 0x8040b886bf0dee)) (q (w 0x1dcc079869b0bbe 0x1d0c0aa82110b9e 0x14e201dc05903f6 0x12d423f888b040a) (w 0x1c44234847d08ea 0xee0fd803b0e86 0x7ec3a1805904a9 0x176c20f878082ab))) (q (q (w 0x844079869b02aa 0x7ec01d87730e86 0xee37b85cf00b2 0x2520aac0e9104d) (w 0x1ec410869b028a 0x3a409b88270fd6 0x78630881e0812b 0x15c444a814d0425)) (q (w 0x2944828af3101e 0x1c440b886bf0502 0xd541fc81e10e86 0x8061aa834483f7) (w 0x1214108c41712a1 0x153432f87fb0992 0x156455285f7068e 0x256c16b85fb12b6))))) (q (q (q (q (w 0x87c32d84b50ab2 0x252111c5fb0bee 0x88c2348a7b13ba 0x1d04445860705fa) (w 0x1cf409186f70402 0x7843a1857b0e92 0x20e2111c3c10726 0xd1c3a4873d1492)) (q (w 0x91e2ac8aa5090e 0x91e123810304a1 0x1fec2cb87170e8d 0x12d41d1848309a2) (w 0x1cf417681fb0972 0x91c3a0849d0e92 0x87c37b857b0782 0x88c36d85fb0bee))) (q (q (w 0x1a6a0fdc1e10e86 0x26044a5844d022a 0x12741aa81fb0072 0x88c36d82470e82) (w 0x15ec0f087430782 0x252c34d41fb8dee 0x1d0424e81b31426 0xf0411186db048e)) (q (w 0x1bdc2bd81e10e86 0x1fea0d9c1fb08d2 0x222c2ac834712b6 0x87c3a4873d0e82) (w 0x181a0fdc5f70bf6 0xecc410422392fe 0xe432b81650bae 0x132427888c105da)))) (q (q (q (w 0x11fc38b894b0e8e 0x134432886710446 0x6cc2bd87490e7a 0x10f410f82eb0dee) (w 0x11d40654247883e 0xe742a588210e8a 0x17ec0d981fb048e 0x7ee0f087430bee)) (q (w 0xe0c0b889bf0db5 0x90c19d864b0d0a 0x180c25a84b312b6 0x115c24189171042) (w 0x87c0d9857b0e92 0x7843a185f70bf6 0x7ec1e283c6848f 0x7ee0f08743048e))) (q (q (w 0x5c435f828115e5 0x101419d8af90db6 0x91e37b81e10e86 0x1a6c0b883810d7d) (w 0x59407480f30db6 0x1d0c44382471042 0x95637b81b303c2 0x1b6c53d89dd1091)) (q (w 0xc4c20886bf02e2 0x9c429f859b0b3a 0x95417586d70bf2 0x180c3a3855b0a22) (w 0x1c4424488d31322 0x1d0c0fd84690dee 0x33434d425583c2 0x16cc2da807b0292)))))) (q (q (q (q (q (w 0xcec57481371042 0x29ec57c80e913ba 0x16d406642578e22 0xa4e070877304e3) (w 0x59423182f90135 0x1ac454409b871a 0x26c06781310256 0x1a6c1c086bf02e2)) (q (w 0x19f421081490526 0x11b439e846b04aa 0x1d0c12b86db0e92 0x1bdc0fd846903c2) (w 0xd74418406b8366 0x4c4032837700b6 0x91c34d80cf0c66 0xcec5048827077e))) (q (q (w 0x1c440358821080a 0x11a40f082570db6 0x16e0d986f703f6 0x2824413824710f1) (w 0x7ec23482570db6 0x88a035c1b30dee 0x4ac01c84ad023e 0x11b423580cf01ea)) (q (w 0xe423f81268447 0x8742d785d7089e 0x3e403588210446 0x11ac3a4873d00b6) (w 0x1d0c12b86db04aa 0x1bdc0fd846903c2 0x7ec2348a130366 0x1ae12b86f680b7)))) (q (q (q (w 0x3a4413882108ea 0x1f1c565830e8367 0x25407c8251088e 0x22bc303834705fa) (w 0x1bdc10087411116 0x1d240d983930782 0xb5204ac05b0e9a 0x1d143898a9301ea)) (q (w 0x17ec43a86bf05d6 0x12a430987110612 0x1b6c02d874d0dee 0x49a01dc03b012a) (w 0x150423f803914f2 0x32c3a281df12ba 0x1cf401d846908d6 0x16c3a686f70e92))) (q (q (w 0x9440278a668077 0x216455288af068e 0x1d0444581031036 0xec02d874d0e92) (w 0x12f201dc0950db6 0x2564d584f902ce 0x11a417588870ded 0x1d142a085f70bf2)) (q (w 0x174c03141678e9a 0x1d0c02d869b02ce 0xec3a188db0076 0x1d0c52b86f682cf) (w 0x1bda0b3c1670076 0x108421a85af02f2 0x1d9402b88051042 0x1bda0d9c03b0e86))))) (q (q (q (q (w 0xec3a181b304da 0x11a421686f68367 0xddc19f874510ea 0x16c3a683f706b2) (w 0x6cc03d803b0e86 0x6cc402806a8367 0x288a035c03b0e86 0x22bc455843f056e)) (q (w 0x11ba0d9c1030aba 0xfcc1d0848d0602 0x78648486030c0a 0x19d41a98b150269) (w 0x158c0fb81c50c8e 0x40c0d981e10aca 0x2adc300813483f7 0x7ec0fb8001009e))) (q (q (w 0x1ac36d81b303c2 0x1cf401d81670e82 0xee02d874d0e92 0xe2027c95d0071) (w 0x6f4146405b81ea 0x3d6162803880d7 0x2682077c0ef0071 0xaa40fa41358226)) (q (w 0xbec01c416783e2 0x67e0cf80388367 0xe20fac7bd0071 0xacc01c41fb855e) (w 0x91e15580388447 0xe212ac5d70071 0x38c01c40f181e2 0x95e154803881c7)))) (q (q (q (w 0xe2136c5d10071 0xb0c01c428d8baa 0x6860d080388527 0xe2153c2a70071) (w 0x68c01c42918522 0x69e0d380388347 0x6b20d5c1ab0071 0x249c01c41ad8532)) (q (w 0xaae52080388553 0xe2157c2990655 0x1f9401c42b39302 0xb0e3d88038856f) (w 0xe2162c2f30071 0x27e401c42c78ffe 0x30e14c80c28593 0xe216ac95f0071))) (q (q (w 0xa6411c42d791a2 0xb862b080388473 0xe2172c4950071 0xa6427342e9929a) (w 0xbde2cc803885e7 0xe216fc29905bd 0xa641cc42f99206 0x6c614c81b085f7)) (q (w 0xa72044c0890071 0x24cc01c42998532 0xe60b38038853b 0x59e30283b50c0d) (w 0x4b2184c46914b1 0x4840f1430b9152 0x9f430883210646 0xbf44d141218f1a))))))) (q (q (q (q (q (q (w 0x1e343088a6304c2 0x115c348848e84c3 0xff417685ff0ca6 0xf3442684c30752) (w 0x1814303823f08fe 0x1bfc07f8633042a 0xbf449785c10576 0x1d8c39087890952)) (q (w 0xa4c143878d0c22 0x85613086e30242 0x181430385670751 0x170415d80ff138a) (w 0xac14387630f12 0xbac39f80d1108a 0x48414981e30466 0x85418f82610dc6))) (q (q (w 0x1e343a0827d0c22 0x144c10682948577 0xbfc29f897d0f0e 0x8cc15d89930bf2) (w 0x62401580d103c6 0xc7c17588450e7e 0x1d8c3908789042a 0xa1c3c6827d0c22)) (q (w 0x98437181210526 0x11f41d341218e82 0x18b42a241e388ea 0xf0a106c287057e) (w 0x34c4be421585fe 0x18b410a82ff0546 0x3ec0de82871096 0x1d8c3c482bf01fe)))) (q (q (q (w 0x28540038787037a 0x61c14382cf0e82 0x8ce0698a18842b 0x62c42582ff0419) (w 0x18341a7418b8322 0x1e12106c7210f1a 0x1e12130c33f02de 0xaee3dc82959566)) (q (w 0x85a187c3f312f9 0x161c2c182d912e6 0x180c30285f914f2 0xaec3c342178742) (w 0xaee3c7860f000e 0xb6603b89070e71 0xbda00ac3f70029 0x1334285837506be))) (q (q (w 0x171451a432185ca 0xdfc02a82b705ee 0x2bea15bc2e506ea 0x3c4020843702fa) (w 0x5f617287390356 0x4261ad89350211 0xe2a0d5ca131575 0x5217bca1301c2)) (q (w 0x226a191ca7f116e 0x15ec1d3432b8b9e 0x1244075434593aa 0xd3c0ef8704869f) (w 0x1c121a7c8f50922 0x10d405f86ab14ae 0x2ca41aa8a7f0b5a 0x107c22983f708ba))))) (q (q (q (q (w 0x100c450870486d7 0xdac1a783448707 0x1a7a1a7c383068b 0xc8c05f837700a2) (w 0xd3c12989a106b6 0xcec02b8a770b5a 0x14620f83450806 0x2fe1ae89b713dd)) (q (w 0x29ec06e828f0661 0x38459642538246 0x16b405f80571426 0x100c19d841f14ee) (w 0x374147838a8647 0x225a1a2c12314f6 0x7ac07083230232 0x29dc2d680bf068a))) (q (q (w 0x15c201833b083e 0xfc22840bf80a2 0x2ca405581190a6e 0x114c47c8018807f) (w 0x4cc296411986ba 0xcbc4f787690656 0x107c05582530d3e 0x29ec05f84e90196)) (q (w 0x144091828f01ba 0xcbc08981188267 0xa3c09985ad0862 0x107c0918a7b01ba) (w 0x1c2a06ec0bf00a2 0xcdc52b870307a2 0x14420f85ad0862 0x46422480eb0196)))) (q (q (q (w 0x7ac37e4051817e 0x14434f80eb881a 0x7aa028c0e11426 0x2ac01f869f081a) (w 0x37450980e100a2 0x72028c0bf083e 0xfa06ec14b0922 0x37420681eb0406)) (q (w 0x16b405585af1652 0xd0405f841f086a 0x37434f80510866 0x2ca42d784330682) (w 0x14421a85ad0156 0xfe23c80bf083e 0x111a028c5110c85 0x1804055ca07072a))) (q (q (w 0x78205fc103149e 0x154454f40dd954a 0x44c09b4119867a 0xb44371413380f6) (w 0x68c270414b842a 0x172451a41e18a46 0x3d407385d303f6 0x2abc3c340f584de)) (q (w 0x3e43a082990a16 0x10844e0813b01b6 0x1c8437d8a350b8a 0x2c441bf40db81ea) (w 0x28a406d40f58a3a 0xb2c2de81f481b7 0x1d0209dc60f04da 0xaec3c6415782ae)))))) (q (q (q (q (q (w 0x4ec0ab840903d7 0x52c3c280070f0e 0x7aa09dc78f0c1e 0x1e3c09d814b09f6) (w 0x55e188878e8277 0x7ae30685270be1 0x1e140f5816f0f19 0x1e1c3b1878902ae)) (q (w 0x1e3c09d8783000e 0x7ae4b3878e82af 0x1f5409c80d9049d 0x7420fac78f05a6) (w 0x1f2c087824f09b6 0xb4c00381f50216 0x55c3c781eb0bc2 0x52c10641578dfe))) (q (q (w 0x3a406d41d18f1e 0x7343c2878f0296 0x4ec3c187630f12 0x1e1c0ab87410296) (w 0xbe206dc78f000e 0x1e240b7878513d2 0x1e0c00387870ec6 0x1e3c0e8814b0276)) (q (w 0x36e06d826f01ce 0x4ee11f82431095 0x7f2073c0e7027d 0x13543f9866101a2) (w 0x3a451a41578992 0x13941188040839b 0x231c3d640418352 0xc5c12c88548353)))) (q (q (q (w 0x3c319813f02da 0x1e4a007c41f026e 0x6f42618787106a 0x74620f841510fa) (w 0xec0e880f9026d 0x1040e7800f0696 0x1cdc19885d30b8a 0xf741ed83df06b2)) (q (w 0x2bfc1bf850b06ee 0x14bc19f86fb1382 0x3c2ab82d4801f 0xd6439b83310082) (w 0xddc2e285d30712 0x14bc4e0837f0a3a 0xdba007c33f0df6 0x1bec210800f08fa))) (q (q (w 0x2aba007c33f15f2 0x120c22f41cf81f2 0x162c0a082351236 0xec132815903ba) (w 0x17ec01882eb0066 0x9140e786ca8283 0x624265803b0282 0x13ac2d5414185e6)) (q (w 0x774177858902be 0x1e5436382650bf6 0x5043a187930f32 0x13940c480210066) (w 0x270420a80410aae 0xda4215846907ce 0x17141fd83c10a5e 0xf4c17d85d3067e))))) (q (q (q (q (w 0x10841d6836f07f2 0x12ca020c00f0df6 0x2cd4363414190ca 0x5043a187930f32) (w 0xbec020833314e6 0xdbc1fc83fb07a6 0x107c234842b075a 0x3c1b483e71382)) (q (w 0x2be437d84210a5e 0xf4c1b74041867e 0x148c3ef837b075e 0x10842e2833f0ba6) (w 0x3c37d852f1382 0x3e2e482c30082 0xcc2020c50b14a9 0x5061bf837500f6))) (q (q (w 0x28d2007c00f0399 0xcfc043802f0362 0x1f45288018805f 0x108415783330232) (w 0x10c414287730b8a 0x147419f85d30a5e 0xccc1fc8a2a82b3 0x14bc211836f055e)) (q (w 0x2ca0afc51d067e 0x20aa059c01907f2 0xdd4208801f02e2 0x38419886b10d66) (w 0x14bc0af8a35019e 0x2cc23c8469001e 0x14740ac847d08ea 0xbc07a415f867e)))) (q (q (q (w 0xcfc0ac847502be 0xb241c8402f8a3a 0x8742e2836f0166 0x14bc02d8827146a) (w 0xbc172851d0ba6 0x10841b7402f867e 0x13bc55b40b38846 0x3d6243881b10b2)) (q (w 0x40c035415981a6 0x57e45787ac80d7 0x11fc39c8b0f0a16 0x174c2fe88db00c6) (w 0x26ac00a87b7067e 0x287a031c02f0f36 0xb641bb41b181c2 0x2944b6809107b6))) (q (q (w 0x2c4059409187f6 0x2440f18431052e 0xcfc2e9852f0362 0x5c4369802f0f6e) (w 0x3c37880630e1a 0x73646487ac8123 0x20403b81b10d3d 0x4c43784077805e)) (q (w 0x1940678091001e 0x126442f879a8103 0x24401787b708fe 0x121c42f41b18da6) (w 0x1b4c048802f0f6e 0x17f43cd8a930f1e 0x20438680770362 0xdcc4b08a348363)))))))) (q (q (q (q (q (q (w 0x174c1c480810362 0x2972040c02f067e 0x6c6017808103c6 0xcfc2e982391065) (w 0x2a742fe41cf805e 0xb7c29f824b0f36 0x73c28583730f5a 0x1f402a833f0ba6)) (q (w 0x1dc36987b70e72 0x78c51780f30d1e 0x6c402d802f0102 0x15439183a680ab) (w 0xbc040833f0ba6 0x1542e284f880ab 0x156017808103c6 0x2a4c15980e30d3d))) (q (q (w 0xee41174077805e 0x108c17480e3049a 0x21743674081805e 0x1374040873906be) (w 0x174c266850b0592 0x7340178055067e 0x15429782c50e9e 0x2a4a040c00f0de2)) (q (w 0x6c63c780e380b6 0xd640be40818102 0x541bb85d3122a 0x15419f802f1356) (w 0x7361a581a882fb 0x26ac00a83770642 0xb143a780810f36 0xbc3db833f0a5e)))) (q (q (q (w 0x16c219408180aa 0x18439c41cf867e 0x88c044803901e2 0xee42ab822f044a) (w 0x68c0f08b070b8e 0xbc19f85d30a46 0x16c111403980aa 0xee401785d3045e)) (q (w 0x1840d3855680c3 0x20ca030c3b9005e 0xab2044c5c7054e 0xf9c25c41d18696) (w 0x1e6c23481d106f2 0x95c3d68a930f1e 0x18426e84e1099a 0x1bc419f85d30112))) (q (q (w 0x20402a8091001e 0x18601c874f02fa 0x1e6c00788c90de1 0x1eb401c874f02fa) (w 0x73c0d880610a16 0x18ec03482068073 0x1e3c49d81de80c3 0xbc23e887b0e1a)) (q (w 0x1a623480630122 0x1a7c0798aef0499 0x21741a5835f145e 0x174c266850b0d9e) (w 0x1e3c0178055067e 0x15603180690196 0x1ecc3bf806104c5 0x1e3c01787b70122))))) (q (q (q (q (w 0x1bc403180690196 0x18601c800f0e9e 0x3c37880910f81 0x252406780cb0f1e) (w 0x6245838069067e 0x8c152406180c2 0x40c4e1810313c6 0xbc3db8061050e)) (q (w 0xe404887b30efe 0x1eb400786f100c6 0x1a4065878f00aa 0xe657a88388047) (w 0x12d202ac1a70445 0x26e2030c48308d6 0x12c2e0406388fa 0x15f42fb404b9096))) (q (q (w 0x20610f821a80d3 0x29d2044c2cd0075 0x12341e740918602 0x17ea065c3c50ace) (w 0x514492417d90fe 0xc044c98ae4834f 0x73e58883768363 0xea0e8c26f048d)) (q (w 0xa3c39641a38346 0x78607b869e83bb 0x44e08681130e71 0xea077c26f01dd) (w 0xdb43dd407980f2 0x7ae2ed82d10222 0x1e420fac48d12fd 0x5f439f41fd801e)))) (q (q (q (w 0xc7417585bb02fb 0xbf40fe860f1162 0x3bc168873303d2 0x80e2aa803b0b9e) (w 0x3a441183490791 0x243c0f587031092 0xb442ef8aa101b6 0x80c2aa803b0e66)) (q (w 0x2a8406d41eb81de 0x80c2ef81eb083e 0x212446f805c83d7 0x1c0f5857b05a2) (w 0x209401d405d8152 0x7ae2a388148153 0x2ee025802b0175 0x261a101c0070f0d))) (q (q (w 0xad2103c54b036e 0x299434f420d8d76 0x7860f0832e842b 0xe1c07d802b0c45) (w 0x186030812f0262 0x7c50081710782 0x19404683710c12 0xb8413e81f1050e)) (q (w 0x60c4cd83250d32 0x85435986ab0412 0x152c197869f0a52 0x8344c3803b0a7e) (w 0x78435584c90cc2 0x1a7410a86b3066e 0x1b6428988188263 0x3dc0ee41e183ba)))))) (q (q (q (q (q (w 0x3de197869f0262 0x169402681b90605 0x214426b821f0a96 0xec0c9804d8d86) (w 0x1b6414781e105ae 0xcdc34c80490d3e 0x1a7410a86b3065e 0x1aec026413181ee)) (q (w 0x9bc111404d8326 0x124026825500b6 0x6144cd83370d32 0x854359869d065e) (w 0x242c00f404d81ee 0x7c4032808d0206 0x266c34f827d0a52 0xec098832f0306))) (q (q (w 0x85435980f7009a 0x134297832e809b 0x3de294803a809b 0x65200ac40d0029) (w 0x95414e40f381e6 0x61601785528263 0x22e204ac52f0129 0x14cc41c41958ad2)) (q (w 0x826193822083c3 0x32a016c3270059 0x64400240cb869a 0x6460f68ac4800b) (w 0xea0f6c2750075 0x9ac01d419f833e 0x86e13d803a841b 0xea10ec27d0075)))) (q (q (q (w 0x147c01d421f8a56 0x896286803a8443 0xea117c5230075 0x146401d42318a26) (w 0x8e6167803a846b 0xea125c2930075 0x23401d424d84fe 0x23e047803a811b)) (q (w 0xea041c0830075 0x1f401d407580ea 0x6860d0803a80fb 0xea0e3c1c70075) (w 0x69401d41cb8396 0x21e043803a834b 0xea0f7c1ef0075 0x74c0d7403b83e2))) (q (q (w 0x6b60e981ac835f 0x1a7a0e9c01506e9 0x8ac0d641f1805e 0xdea115c4e309ba) (w 0x25d4453424f811e 0x16b433c845084a7 0xccc198804d04a6 0x3dc046898e84a7)) (q (w 0xdec032825284af 0x1ac412b801f02e2 0x3dc0e98a0f049e 0xe2c198869f009a) (w 0x1120e9c391072e 0x15a44884045809a 0x16ac20d897c849f 0x12d4176829b02e6))))) (q (q (w 0x24a433d846b0bf6 0xdea0b9c24f0c72 0x138a127c08f01ee 0x7ba110c2210ba6) (w 0x60c0ee80890462 0x77610e81230302 0x1a7c0ee8331049d 0x44425141dd809a)) (q (w 0x1c5c3f085dd13ee 0x1c3c06786ab0866 0x3c01f869d14be 0x77419a804d0d3e) (w 0x7be3508287083e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262469584605138265085242023954),(3,2040039),(4,218259904036963),(5,1805979735667294212),(6,2039920),(7,1876121),(9,119860593524869),(10,15101280465),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(17,16644874360),(19,1459222910895161353),(22,3911115110478942609429),(23,1974501),(24,1966192),(25,67),(26,120958896783493),(28,152464945569209933507386492702049480065049),(29,8560081975006121230376),(30,2150098843603642681608406432948245),(31,1843415),(32,1040457421158416519),(34,1013394038596878468),(36,80273342496881),(37,4161183751),(38,108311694327940),(39,14765711412),(40,1085494510299570201),(41,32038748090314436808876057),(42,73752924452052736723288116),(43,15101173908),(44,2040049),(45,1220660),(46,2039961),(47,1026908136081072228),(48,17614238531023307682235435780409458694),(49,112712559526033),(51,144128933447737351),(52,62129856806993),(53,56630687637529),(54,238713322386694149),(57,53331481591825),(58,79723788034088),(59,125908510883892),(60,84121834545192),(62,9195020328),(63,936832844864536709),(64,55529901105197),(65,84121834528808),(67,9195003944),(68,12416393256),(69,8191322731717636309137),(70,9731907624),(71,10268778536),(72,434223),(74,125909182693596),(77,986375739501838468),(78,1216014784571498502),(79,53881908666387),(80,224307217989731),(81,508962287793905705),(84,1085468676407230504),(85,1044962113451909142),(87,1085494518219407493),(88,112710613344391),(89,14161658060),(92,647239),(93,2287634976262810951701),(95,1044962114592759833),(96,1787976885251268612),(97,5071211541165059928803139462316085),(98,1153054011328929965),(99,262463237744544753136515039236),(100,6174498869),(101,6912925775),(106,3468379712220525805572),(107,1071984270166966487),(109,117658012811350),(110,508967238146646082),(111,140752589643984),(113,15369691188),(115,101165338525748),(117,8892344071651461218436),(119,1253428),(120,10000310324),(121,14631420037),(122,436896995295305732),(123,16175145000),(126,123314603042289926527393858),(130,16107003984),(131,47832111587335),(132,8855477605105967595673),(137,9150553418602596302968),(140,1099010815599329485),(141,1085494518889906311),(142,1941693),(143,3557138452),(144,1013427571419430952),(147,32040113311525821013835829),(152,14765670452),(153,118207768854663),(154,127008022667399),(157,7449518127),(160,70125372265977752981749892),(165,136903560470614),(166,968376734893375635),(167,105016045355167),(169,1040449725516685447),(170,1679513),(171,3800484171886006312966),(172,3579060192606976942101),(175,1117019159479066718),(178,120409141010580),(179,32040076400021075927777342),(183,34156065577783194077020226),(185,36995442274646622422019159059919106253001154756612),(187,8892321532763677384852),(188,1126023616599310495),(189,213861857525859),(190,134154511941685),(191,56631426015279),(194,136904567259284),(195,16711622708),(197,32038969428718725579972633),(198,3800466180030907752470),(200,59380406329385),(202,6913040431),(205,10773132750418941878293),(206,10773348923201055662084),(207,95118829191208),(208,90718635196456),(209,125905154768936),(210,125905155432488),(211,968371787091050643),(212,9150620954452514357289),(213,1117013663867256952),(214,774709854475821097),(215,1026915284114505769),(216,222108462866485),(217,12684992564),(219,630853),(220,5839142991),(221,262474119257666047147430453287),(223,463893304023654407),(224,6912622639),(226,10847144907794660253702),(227,96218475716648),(228,9187559538527175278788),(229,127004801294376),(230,9150620997883693768745),(231,8892312537111576248453),(232,101166076821556),(233,7932829615108083712040),(234,508966138433806377),(236,15369691229),(237,50581763162158),(238,689131016330182696),(239,131956295262367),(240,277332120254960645426268094510),(241,16107937998),(242,17614360195764928003663795611616092181),(243,6778798125),(244,56629010014249),(245,62129319837773),(246,11879686184),(247,5645361285776857022517),(248,125903880372356),(249,140753663434957),(250,262472003637522253942685687852),(251,61028734124057),(252,3468379737510098706453),(253,9002857885867223187508),(254,123155570786400),(255,1806001728584532012),(256,118211392823449),(257,136903559790678),(258,981902929958592674),(259,6913040461),(260,3911115110478942609412),(261,101165741318279),(262,11879702568),(263,73753330478608783041503428),(264,53882177380405),(265,102266259734690),(266,123704857116804),(267,508967238281019458),(268,4132534598801453031449),(269,11879456808),(270,16174686248),(271,16712015912),(272,8892362092100640342056),(273,9002857882567748780084),(274,128108608659496),(275,74961333834901890245099640),(277,604184865318429929678664278057),(278,999920074226868371),(279,15638241320),(280,132506789404712),(281,238718270792998917),(282,15638257704),(283,14647012061239996260375),(284,16711622696),(286,32040260759357277675397142),(288,2150190453584585937943940529537028),(290,1080948033275986066),(291,846777896022474804),(292,29139205824517),(293,12415565864),(294,132503030603816),(296,53332421566486),(298,2007092),(303,9076843046387410665607),(304,529897880580200376993898479682),(308,136903963369620),(311,1548340),(312,9039850436711890976915),(313,8892267488468435869832),(315,8117414156583054655601),(321,3763527633344072458260),(324,32989308690452),(325,2292174756914044784723928140955692),(326,16443547700),(328,12550823988),(330,9445854479706598703190),(331,134155183636593),(335,2213848007114798284806),(340,118208171499572),(341,120956615032884),(344,1787985133870661682),(345,14429495348),(346,8412152194057900466201),(347,72544109497566628746117172),(352,16175079629),(355,1098981675520647220),(365,4094124054),(369,16107348102),(371,7583735853),(372,103366442246196),(376,123709958094993),(378,8892375605649576943782),(379,990904628836212870),(386,8560329701575210754183),(387,1108005919286091926),(388,16175079517),(389,14647012045846028025860),(391,18279035132496177543185860642841182212),(394,2292179712300979385088915261530158),(397,22542538678277),(402,80273342496835),(404,262474421489161483201370275844),(406,1121518367771648162),(410,124804368744580),(412,178125984538628),(419,6510329933),(424,1468220762757849094),(425,1468229558850871302),(432,62129185398825),(435,15906668685),(448,132501822644359),(455,283749318056386565),(456,932334193106534532),(461,119860593524899),(464,7584202829),(468,2150170650171030010138756093460486),(469,131956496638158),(472,262473513614020486333089488900),(477,9150598493085333971064),(482,663631),(488,62129320009796),(500,152464945569207456418050051920846720974889),(506,101553901355201108105232400),(515,17181712529),(517,1085480221950484616),(519,508962286787174420),(521,218258158952452),(526,1751949738842415122),(531,127008022667411),(534,123709823770783),(537,14765555860),(541,138005085651092),(546,59847953106111429574983815),(550,122060220711062),(551,137453853434015),(553,123709488226454),(554,14832746629),(567,2292174757518507694531242728308782),(593,1008928926910234782),(594,1071984270166769830),(608,1153045214363517087),(613,3959857188),(620,136903963328708),(632,12027772588649064611918),(639,6308945939),(643,120960306020489),(667,1108009218089869462),(669,5838979091),(683,131957301805228),(684,6510272559),(687,508963389520404559),(693,1648379043114631246),(698,1080995317578129614),(700,8892375605099149762725),(736,4161183766),(757,140752589643935),(759,140754200363192),(761,17181712589),(766,15101313232),(767,981902380337037398),(772,56631425908743),(778,8523080338336983064600),(779,999903581552427155),(781,1787965337157812228),(783,1751958533056086060),(784,1823994134176776196),(786,454892702644117542),(789,3318031),(790,3557154857),(793,105014904504479),(796,3318049),(799,3252517),(801,1044962113653235737),(802,3252519),(805,1769972931565568044),(806,14352044320389790793794),(807,1783483730447679532),(809,1819512527466643500),(810,1842030525603495980),(813,53332488675408),(814,1153022671489089695),(815,33854018585804027250196524),(816,56631627382820),(821,3252549),(825,3252551),(826,3318087),(827,7248240693),(829,14942340130748496445506),(832,1787978535861379090),(833,1801489334743490578),(838,1116968032187777040),(839,9150242661430939549736),(844,80273342496875),(846,1026900988382969956),(847,131951194325124),(848,963850593599782998),(853,1035908187637710950),(854,55528894308372),(856,684627416702812184),(857,1008886589873487968),(861,463926291520200745),(862,486444288650321940),(871,73753330478608783041462468),(875,12685000866),(879,1085495068646211720),(880,1085494518890045575),(886,77380144857964065150599372),(889,477438192128532521),(894,86871217586308),(900,1153054008107352223),(903,56631627259945),(907,15503966423),(908,1117012568181407864),(910,454892702778163205),(919,47830433693704),(921,508963389520125993),(924,1116972980930379896),(927,4026966036),(933,102266460979345),(937,2804215865172004241414),(952,508929300297359377),(954,7010609527006506008721),(955,1548396),(956,1153022670549541009),(960,1108003719927292039),(980,6577340475),(986,51682885181459),(992,47830903496724),(993,7584145470),(1000,3910984495093021786156),(1001,60480052568134),(1004,101715094208552),(1008,127008023134358),(1009,101712878960664),(1011,73753330478608783041462405),(1012,134155184259277),(1013,10268885125),(1016,101715430023208),(1017,3557064724),(1019,101715093651496),(1022,88255311515560969450618884),(1025,968383332164452484),(1030,1085495067304034440),(1033,1679507),(1034,62129655570512),(1035,62129320009808),(1038,1085494518219407496),(1043,1679508),(1044,84122707067025),(1047,101165338525829),(1049,127558718603428),(1054,1117010363385913439),(1055,62129185521700),(1056,53332622835789),(1057,1008890439170834528),(1058,4026966052),(1059,132506722082952),(1061,4161183782),(1068,53332152991769),(1069,262474118076930293647676858374),(1072,252569087933722972747066572825),(1073,436871705521209361),(1076,8191210140077751656583),(1077,1117025213370474616),(1078,53332421533776),(1080,47834259308569),(1082,7584129116),(1086,3557081110),(1088,1044961022799282309),(1090,454892702174330888),(1091,120958896824467),(1095,136905708339384),(1099,135254830145686),(1102,15101313169),(1104,1013430876867526815),(1105,7248552027),(1106,1044949475913932933),(1108,1787965337627713540),(1110,1116976830026424440),(1111,7584145502),(1114,1153025970024071330),(1117,463924644199129120),(1118,990895283188695173),(1120,33551491928950896100589612),(1121,103366441558065),(1122,60480052314153),(1124,463924093771915289),(1125,1801492083522560018),(1126,7584145475),(1129,6913007695),(1131,1153054010859249871),(1132,140752589553869),(1133,1843333),(1134,140752589643991),(1136,7584129084),(1138,136905708314808),(1139,58280425259060),(1141,999919526551478414),(1144,74357461301979076927676551),(1145,9150301217023463555192),(1146,127008694296791),(1149,1085494518957662374),(1151,7584186415),(1156,7382720599),(1161,62129320009769),(1164,123314603042287727034376258),(1165,34156176199688194714189870),(1167,7584178224),(1168,262472003526792244406432153644),(1170,7932901679850289528979),(1172,14942340134597927993410),(1176,130857387729111),(1180,123709957996749),(1181,9150589481488032718968),(1183,454917440850272261),(1186,114361021636741),(1187,14610298741271156064322),(1188,124809335308436),(1189,122060220391559),(1193,876604),(1194,132506520756388),(1195,62129185620016),(1196,119860459266183),(1202,802217790180640615974389973017),(1206,74961075454362627395952760),(1207,9150553421901131186296),(1208,1117018059967438940),(1212,486444287844851717),(1213,999919526551478422),(1214,17614360195764927892965315670062546948),(1215,32039854985043497655459884),(1217,876636),(1220,55531578957860),(1221,876638),(1222,932341890560434312),(1224,6510207008),(1225,434221),(1226,6778396717),(1227,770107),(1231,1116976830227726456),(1232,15503909014),(1234,1564766),(1235,118203875909655),(1236,1108003719927685279),(1237,15369773275),(1238,548917),(1241,127557309087877),(1248,950348592085876873),(1251,8412201745201760739369),(1252,8560253110688288637014),(1255,140752589545631),(1256,67102983763327300746215558),(1259,62129789771824),(1260,436871705521192977),(1264,508966138030718993),(1267,140754200477925),(1272,132506654990502),(1273,51682885648409),(1274,1153054011261837488),(1277,1116994422614433833),(1279,16175079646),(1280,596758434119235748101247860910),(1283,51682885287958),(1286,129757943210148),(1288,1108003719927685270),(1289,1802373),(1290,29140413947945),(1291,15033098307),(1293,123709823836367),(1303,15369732243),(1304,55529833930793),(1310,8855365009064680710278),(1313,136904097587335),(1317,508960090515251217),(1318,6912647215),(1319,1044962112981942297),(1321,118211392823431),(1323,123709487833223),(1325,15101313229),(1330,1974497),(1332,981897982155882520),(1335,32040076413534073967444034),(1340,7584186447),(1341,14765203589),(1344,47832916992025),(1348,101165338525719),(1349,6510272574),(1351,9999712309),(1352,17181712606),(1353,15369691284),(1358,14966202471),(1360,62129319977047),(1361,15504023716),(1362,7382769751),(1367,56628405936150),(1368,463918593932075033),(1371,3763559177233161723908),(1378,55529364168745),(1380,65894058146399393546289284),(1381,51682885386247),(1384,1085494509628276761),(1385,1098999269451997332),(1387,6107619350),(1391,86871619854359),(1404,14765555865),(1406,62129319927895),(1415,127557309071495),(1421,15369691243),(1425,8052379075887457743594241323638805),(1427,9113772563881805840580),(1429,1117016417613045880),(1430,8302039254093500825732),(1433,508967236401438737),(1436,123314344747336098625716290),(1440,127558852304982),(1442,2150170653798176453410861072367660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690195 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7740f8870f0d39 0x60c4f8839a83bb 0x5041f3865a849f 0x11a423a8511049e) (w 0x13434f8af9104e 0x1acc0ee86ab01d2 0x11607781ef008a 0x19ac037868707e9)) (q (w 0x1aec0df83390ea6 0x12d423f87170d56 0x6440c9854b0bea 0x1b4017869d158a) (w 0x114358869f0092 0x22ec03081568093 0x4bc00f80ff00e6 0x1aac032808d0992))) (q (q (w 0x60c5a0869d0076 0x74c01780f70302 0x1ac421e8699064a 0x1a7c024821d008a) (w 0x1860f8869c8093 0xc9435681250479 0x11435880490d32 0x234c0b9406d80c2)) (q (w 0x194c42d82070992 0x1cfc11d804705da 0xc9409485c110fa 0x65c0cc81710d32) (w 0x1ac4024806d0fe6 0x1812037c061008a 0xbb4327813b0362 0x3ec39f88a90c42)))) (q (q (q (w 0x66434c832501fe 0x1bc09687f3032e 0x1be02286b100c2 0x17ec2ad84ad0c05) (w 0x1a7c11885dd09fa 0x116c3414073866a 0x70c3d4800b0bf6 0x1cc35584c90482)) (q (w 0x1a641928845032e 0x6d406880d3087a 0x124037812510fa 0x114358806100da) (w 0xbd456485008017 0x90435582310bba 0xbbc176816500c6 0x21f40da800b05d6))) (q (q (w 0x33c06980d1024a 0x7c37e806d00de 0x1a64192804902e2 0x11435883350d3e) (w 0x2c07586b28017 0x164c272400b8d3e 0x87413c822b035a 0xc7c08e859e803f)) (q (w 0x1862e984e48093 0x264c3278b230fe5 0x1a6402286b10ab2 0x2c35084cb064a) (w 0x1fca036c2150d66 0x854359806d02b2 0x114358800b0d42 0x1a740cc80f480db))))) (q (q (q (q (w 0xcd4026869f0442 0x854359800b0d42 0x1be0c480450d62 0x7c2c8858f0091) (w 0x1a742e9822b00c2 0x1b40c4806f0326 0x2a94303855b05fa 0xcd4026869f090e)) (q (w 0x2c35082150d66 0x7e11c85ec8017 0x954026805b086d 0x27fa024c00b083e) (w 0x190c05586b308fe 0x124350869f0206 0x1a7c11880450d62 0x18610487fc809b))) (q (q (w 0x2c0cd80250e5d 0x12435080450d62 0x9c016872e80db 0x199c030806d0cc2) (w 0xc9433d864d0c82 0x13240f3800b0d32 0x13435580cb040e 0x11435880490d42)) (q (w 0x105c24589f2804f 0x1143588027005b 0xe2013c0490d42 0x2a9442c83470796) (w 0x1a7a01cc4870ab2 0x1a8403586ab15a2 0x11435880270092 0x1a7c28880be809b)))) (q (q (q (w 0x11435880490d42 0x2043e840618d56 0x1b62a581b70bf2 0x26540c7866712c9) (w 0x1b4490864d0a9a 0x1844848603091a 0x1ac026830105fe 0x2c34c8325004e)) (q (w 0x11435880490d42 0x9e34f802f0d3a 0x116381805f0d91 0x34c09680250545) (w 0x13612a82228093 0x17e003805d0dd1 0xde1de803709c9 0x21f2030c05b03a1))) (q (q (w 0x1694081887109da 0x97c4d9802680db 0x142c266857507ae 0x1be1ad85dd1262) (w 0x572039c4551425 0x33c54940eb85d6 0xd7c0e584a481eb 0x13340d2888081f7)) (q (w 0x87c00f411d844a 0x49654e8a42803f 0x1152094c5790359 0x29ec3cc879313e2) (w 0x9c1b0870f036a 0x42c087808910fa 0x1e4409b813f01f2 0x2032087c0ef001e)))))) (q (q (q (q (q (w 0x1ba096c33d0a3a 0x16b4218406f884e 0x5062e2822a8277 0x23c1058843021d) (w 0x7f2087c7010112 0x55e077810f0e1e 0x25e44c4892101a9 0x17dc08786ad0326)) (q (w 0x264c3ca80910246 0x43e00787910ece 0x152c2a089210ad5 0x84a0b9c6550d5e) (w 0x51c04b8319041a 0x58435982fd0112 0x41c074888701d6 0xbac08780430096))) (q (q (w 0x5cc2fb85f908d2 0x1e4438087950e4a 0x2441438993001e 0x24fa04bc1570ece) (w 0x111c060871d0332 0x6e424680b90b4a 0x1e443ca864f012e 0x2441438993001e)) (q (w 0x12c1d440978ece 0xbfc176848d0a76 0x1d9c1438097132e 0x189204bc0ef0f2a) (w 0x30612e89d7047e 0x1fcc39f82ed0009 0x43e1768288800b 0x13620abc21f111d)))) (q (q (q (w 0x173c290833f0282 0x180c0bf8b448283 0x132446086050fa6 0x15340cb84d482e7) (w 0x64009802682ff 0x17ac24c8013803a 0x23740f980128033 0x6d443e401d91ae)) (q (w 0xf84253403b8076 0x130c06f86ed0032 0x20c00540df8582 0x25c3c1400b80f2) (w 0x20e052801280f3 0x228204bc2370255 0x1fdc073412b802a 0x86c18c40e7811e))) (q (q (w 0xec20c0c2eb0d96 0x1cfc3f9810f05de 0x63e03c86e48307 0x65e09f810b0015) (w 0x11120ccc3670b39 0xd940e58075022e 0x45e0eb87f280eb 0x66e07888bd0445)) (q (w 0x15614681b300a9 0x1b9a0d2c2871429 0xc2c32741ad81de 0x6fe08a80268367) (w 0x6c0088017004d 0x5e454887c8023 0xc141d682f70a0d 0xd6c4d0837b06ea))))) (q (q (q (q (w 0x4a00dc0110676 0x20c05a41c388ae 0x2d612680838816 0x102c04184010025) (w 0x22418c4083849a 0x2c6058899e8397 0x21ac34680b50da5 0x16d40d38026816b)) (q (w 0x10d4508830701e6 0x1bc4074811102a6 0x1c320a9c5dd083e 0x3a437341a78222) (w 0x77620688a083a3 0x109429b85b702f1 0x1eac10c87a283df 0x494356879c83e3))) (q (q (w 0x33c00381d903e2 0x496234826905c6 0x49437488af0ddd 0xcb423f8059000e) (w 0x173c00f801108d2 0x25fc3e141258bb6 0x7c610f85ee83b3 0x514443814f02d5)) (q (w 0x11fc0ef870c829f 0x25b4409893a83e7 0x23820fec3e703be 0x1d413b820785d6) (w 0x1b4c01187a502be 0x1edc234870d1496 0x4540a7407583e6 0x4940f9414f8022)))) (q (q (q (w 0x292c3bc86d283e7 0x4437889fb0e1a 0x184c03a87b703e6 0x1d6092879b0de2) (w 0x284c0a788030899 0x1a3c42341f38022 0x25bc0f9893b1026 0x1c340f9ca1301ee)) (q (w 0x1774478420988d2 0x85410c87ac842b 0x15ec20f8a13004e 0x85623480230f4a) (w 0x3ce24d849d01e5 0x9c19d813b0f01 0x107c10a893b01e6 0x11a437880750412))) (q (q (w 0xedc0614075824a 0x170c2da85c71276 0x3340a7815b0b7a 0x38408a8145029a) (w 0x49420f846900ea 0x25ba03ac1250e1a 0x7bc2d785bf0fce 0x296c095842502f2)) (q (w 0x1d4234870d045e 0x25bc3bb80348187 0x296c0958a3d03de 0x11a43868a571436) (w 0x30c3db87a50a82 0xd603a8b2b00ea 0x2cca061c8e10f49 0xbc425e86d307ce))))))) (q (q (q (q (q (q (w 0xd423487ad0aba 0x35a066c0750f6e 0x33450d850b0aea 0x1d4595807508d2) (w 0xbc43b886d2819b 0x2cac0c987b708d2 0x1d437880cd0f4a 0xd603a8309006a)) (q (w 0x336307823903e1 0x183c26288dd0029 0xd603a8469006a 0x4fc09c810d0015) (w 0x1c3203ac0350fb2 0x1d435d87ad02a6 0x10cc2e983370f4a 0x11a420f80e9086a))) (q (q (w 0x7203ac0350246 0x17403a401d8c22 0x11fc0ef4035806a 0x76203ac035096a) (w 0x22bc2a484830912 0x86c0fe81eb102a 0x1ecc03a81710da6 0x1eb43db870d0efe)) (q (w 0x24ec24d801a80eb 0x1d43868717046a 0x89a03ac6f10f36 0x4a06bc86b1366) (w 0x35a079c47d08ea 0x7cc23e8475040a 0x1d603a801101ee 0x35e17682ef0c9d)))) (q (q (q (w 0x1d438641259152 0xe4c1aa81ce80eb 0x4ae03980870682 0x8c3d2803510e9) (w 0x1cc4b740358f6e 0x1eb42ee89a11352 0x8c3d2841f0432 0x15ec03a86f10e1a)) (q (w 0x1c6203ac03f006a 0x84a09dc45303de 0x44319414d8022 0x54e008865c829f) (w 0x1d2a0adc0110dad 0x441c841cf8022 0x7be008820483b3 0x27020f8c0110ee9))) (q (q (w 0x4438441f38022 0x5de008817683fb 0x22a102c011056d 0x44401408b8022) (w 0x84e00888b48413 0x1d2008c01103a5 0x21409441a7834e 0x4a628e812d12aa)) (q (w 0x1f8443581f31039 0x109c2ee8111060e 0x74e0a7831c825b 0x4f409c80d90015) (w 0x44c005882e83e7 0x1f8c03a81f3021a 0x24a2005c0750246 0x15741f8860303d6))))) (q (q (q (q (w 0x20a4058893a821b 0x194c08686d30116 0x1c3417f8301142a 0xa1c00581a703d2) (w 0x1edc03a87b30efe 0x1e92045c7ad0f36 0x82435682270252 0x4443f580cf01b2)) (q (w 0x1d4005808b0e1a 0x46444287a48163 0x27442da85c71276 0x1ce40328145124a) (w 0x2c44148133026e 0x1c3408882010fd6 0x1d400581bd0116 0x296c09d400b8f5a))) (q (q (w 0x2c3868111092e 0x4b4386400b80ea 0x2e03a800b006a 0xd60a981ed03a5) (w 0x7a03aca5303b1 0x2c62ed808b8b9e 0x3e444b40d98016 0x3e64578aaf08fe)) (q (w 0x4363c989130f21 0x26a43c081e3052d 0x173c07c841f0e0a 0xd4207cc5db000e) (w 0x3e4018411381fe 0x7aa06cc0d90016 0x22bc24189291232 0x2c02c80d881f3)))) (q (q (q (w 0xbf4103831e8017 0x11b414540d98c0e 0x134a08cc48708d6 0x86c06c4129874a) (w 0x8c3d28a4b0da6 0x1e3c25484870c26 0xc5206cc7b70016 0x4a43d9877f032a)) (q (w 0x157c57e85410992 0x2c3c780230f4a 0x158c24686028253 0x23ac43481aa825b) (w 0x1c6444e809b0292 0x1c3417e842d0776 0x2c3c781030b82 0x29bc1ce813391b6))) (q (q (w 0x1e6c23487b30efe 0x4ee4bf8a80826f 0x2c3c7812d026d 0x4de37887b701b2) (w 0xcec02b8b0f0355 0x4dc22b80150266 0x1e6c09487ad046a 0x1edc23486f101b2)) (q (w 0x8c1b087a481b3 0x4ea06cc7b701b2 0x25c2094c2ef091a 0x3663db80d90046) (w 0x25f2099c5af0875 0x27ec0fe409f813e 0x2d40b887c0826f 0x1e3c37880d90726)))))) (q (q (q (q (q (w 0xd9c50040b58016 0x1a3420880b704e6 0x2d43e081710da6 0x1bc4005878f02b2) (w 0x364017821d01ee 0x1e3c3788103155e 0x37a05ac7ad0016 0x2de308840d005e)) (q (w 0x4dc00580d901ee 0x36405a879b0c22 0x19e0b88066816b 0x10440b2827302b5) (w 0x1bc402880d881bf 0x53a028c00b0f1e 0x15bc38c8213018a 0x27ec10e85a113ea))) (q (q (w 0x103430884c103fa 0x2d428880510f36 0x31a028c70d01b2 0x2d650384ff132e) (w 0x4f409f80ed11e5 0xd4106815a818b 0x31438640c782a6 0x1443ec8051011e)) (q (w 0x1edc01180c2818b 0xf2c50a865e8187 0xc0417f8aa5088e 0x20f206cc2870c0e) (w 0x2abc3d640ed8016 0x4dc27480d8826f 0x3b42bd800b0f1e 0x2a22061c0c50186)))) (q (q (q (w 0x1443ec8051011e 0x2b143d240c38186 0x1e92061c0c30046 0xfc4132802312ae) (w 0x31e3ec80c681b3 0x2941fd807f11e5 0x59436987191052 0x31c074815501b2)) (q (w 0x1edc17584a90c26 0x1fe38680c300a2 0xbac10e89a50395 0x121c02880c300fe) (w 0x15aa063c00b0f1e 0x1c641e0857b0e1e 0x3a40aa87a502ca 0x1fc17580510046))) (q (q (w 0x156432a86af090e 0xbbc005878f018e 0x1c3406182ed0f66 0x54405381688047) (w 0xc344bd407f933e 0x3944cf88f30416 0x4fc189815c8187 0x5445681490186)) (q (w 0x30e25f84bd045a 0x1fe07288f300fd 0x4e4122830d0c2d 0xd2c1ab81a8818f) (w 0xddc1a1897081b3 0x42c47988ad01b2 0x273c1fb807f018e 0x31406184690756))))) (q (q (q (q (w 0x144011879b0f6e 0x1040e6837680ff 0x103c3d24041867a 0x33c4cf807b0082) (w 0x1e6c0288403018a 0x16cc13840418046 0x22b4479822b028a 0x142c266837f010a)) (q (w 0xcf40af8051018a 0x104011879b0806 0x5140b1824480f7 0x1ec3d288e101d6) (w 0x11fc1dd847b0082 0x1e6c3db870d00fe 0x1e6a020c0510046 0x2362028c02313fe))) (q (q (w 0x103402883bb0c22 0x1c3402080230f36 0x106081805e8047 0x1b8a028c05d0dcd) (w 0x174377407b81b6 0x183c399829480bb 0x1c00587870296 0x65c0f9407f8046)) (q (w 0x31650981408187 0x31e3c4876304c1 0x11f40b78b270f09 0x16ec3c487630862) (w 0x87c0ab80c701b3 0x2c3c187870296 0x36e01185cf000e 0x216402482510651)))) (q (q (q (w 0x121c3da82870206 0x5c40c085f881cb 0x33c3ce87c10a82 0x1c26c8435067e) (w 0x173c00f85bb0472 0x86c046898c81d7 0x196c1f886cb01db 0xbf4075846903c6)) (q (w 0x1e4c02085c10e0a 0xf443c840eb800e 0x1e42085c337067e 0x136423e88170392) (w 0x25641be410b8216 0xa5c26c807d0676 0x5f209bc21f0b9e 0x1b1a094c48b0252))) (q (q (w 0x78c09483ef01da 0xcc23f844f026e 0xf9c38085b70f2a 0x7c2dc85bb0216) (w 0x157455086030b9e 0x7e06d802301d6 0x21e043807d004d 0x239200fc01f0061)) (q (w 0x1c3c3852101b2 0x1e1206cc5cf0296 0x1e1c06380d906c2 0x31e0058023000e) (w 0x31423e8a8f0309 0x36600388e10f3a 0x21044bf85631549 0x170401682ef1232)))))))) (q (q (q (q (q (q (q (w 0xbbc17685590caa 0x1e9c3b780d90082 0x31c4648487000e 0x5b2016c023003e) (w 0x23944f380a7061a 0x61459382e302a2 0x31429081e308fa 0x1ccc3c84041867e)) (q (w 0x1c3c987010082 0x22bc3c9404188fe 0x8c0168041000e 0x63a00fc031003e) (w 0x7c005807b090e 0xb6457805e8017 0x2e0058023003e 0x172016c4870059))) (q (q (w 0x2e011801f0016 0x1b2a00fc023019a 0x183c0c984070ee2 0x11e406280070f3a) (w 0x2c00f807f1562 0x1ccc028401f8046 0x8c02f80cd018a 0xc400f800b08f2)) (q (w 0x632005c02300b2 0x3a4061401f890e 0x106143829e8047 0xa0a028c02f0dcd) (w 0x180406e405982b2 0x193c42d801680bb 0x29e433d40178066 0x1504329846d08d6)))) (q (q (q (w 0x18d203dc2ed10ea 0x120c2e081431152 0xcc4cb82ff05ba 0xa8406888450056) (w 0x21b420e402b850e 0x67431e817b0b56 0x158c244860280ff 0x14e0158052814f)) (q (w 0x1ada061c10f0365 0x14d44e340c5839e 0x12c403f40c78a62 0x21142fd80d301a2) (w 0x1fe4c982870e7e 0x1a0446583850ad5 0x152c22c8166819b 0x19dc06482ff132e))) (q (q (w 0x1aa44a3856a8193 0x14cc552879481b3 0xae176802a81b7 0xaf2075c28703c9) (w 0xa1c17f84cb0176 0x3b6264817e8177 0x2b62be857f0159 0x42e08e8a2f004d)) (q (w 0x127424d88270025 0x20e0468082823b 0x127424d801b0025 0x45c397401b8e2e) (w 0x1e4208bc10310fa 0x251401340f581ea 0x2a442f980188253 0xa041c081288033))))) (q (q (q (q (w 0x4de11a801a8253 0x11ac43680690c05 0xc2d586811196 0x1ec31f819d0012) (w 0x47c08780d703fe 0x24439f87f3050e 0x1e9c09b87888013 0x22a4023887c80d3)) (q (w 0x35c08780170186 0x334158407b8e7e 0x1a9c03d80030e3a 0x35c32581ff0012) (w 0x1cfc143811f021e 0x1a438340098122 0x26019800900d3 0xc7c17588e100fd))) (q (q (w 0x12a42ef857b0c26 0x4740ef400b8016 0x1b1410d800a80ff 0x4bc02582fd00ce) (w 0x2e07f887d008e 0x1fc38180fd12ad 0x19542bd800b1526 0x196407f806704ce)) (q (w 0x24401589930c96 0x45424d816a8017 0x1b2c0088083028a 0x20a008c8fb0256) (w 0x44362808d01be 0x1c1447d86fe8023 0x3342d584c70022 0x21f40da800b0062)))) (q (q (q (w 0x3fc03386a705fa 0x7fc32780430096 0xcc03480170c96 0xac4c9828701a2) (w 0x2406780d30122 0x2e40fc89908013 0x164004400b890e 0x182403880c28013)) (q (w 0x25a008c4c90e3a 0xcc00840178066 0x464c982870382 0x1b2438184110251) (w 0x440178043808a 0x5c07c81710062 0x193c32a86530c4e 0x70401980eb0c3e))) (q (q (w 0x460158993050e 0x284c443894b0d31 0x1c1c23482eb08fe 0x1e244c189531316) (w 0x8bc50640118022 0x460088008802f 0x36c243834701c9 0x11b459c40458952)) (q (w 0x240228010808f 0x46048807a8013 0x924008404b823e 0x17da008c033023e) (w 0x116c301809d015a 0x212c34088cb070a 0x19140e285ab02ea 0xa4050862b0c72)))))) (q (q (q (q (q (w 0x7fc0018001004a 0x1c7432a86530c9e 0xa1c3f980910096 0x24019810f023e) (w 0x4843c140118022 0x28406685aa804b 0x193c0ff80030d5e 0x244025871d0caa)) (q (w 0x43c08f8033050e 0x4dc3c140038022 0x4a008c7930e02 0x10b409980b302f2) (w 0x1bfc014c47900ae 0x33c0048011007e 0x2e41a840038006 0x12433a82b909ee))) (q (q (w 0x7040c181b10002 0x85c2a087c3050e 0xea000c8cd0aba 0x1c7406188a900ca) (w 0xbc07b821d0f22 0x624087864f050e 0xfc14381c10fe6 0xc40128033023e)) (q (w 0x293418740018002 0xfc07a4011850e 0x233417380108077 0x406880d30aba) (w 0x3aa008c0030012 0x3d407681950192 0x44012803f0ece 0x600480030002)))) (q (q (q (w 0xe11a80bf01b9 0xcc540805d156d 0x46000828301a6 0x4c2a5877702c9) (w 0x1c0401789f10f22 0x6d44ff839d0f26 0x2adc43e892108fe 0x40c4c982ff0602)) (q (w 0x34c06780331502 0x2400880310506 0x12404f40118002 0x1b4526899305fe) (w 0xa1c0198a810206 0x412000c0010022 0x11a423f84bd07ce 0x6430889831316))) (q (q (w 0x2400087950e0e 0x110408083528003 0xe14245841715ae 0x22bc28587868013) (w 0x17f414b847f161e 0x26ac2e9801508f2 0xc41b08785067e 0x437f80190c22)) (q (w 0x2c8c06b4011807e 0x30c0eb818a8033 0x8f40928ac4804b 0x62024c2870466) (w 0x276400cc0530056 0x26b402480430f22 0xbc06389930c5a 0x26b401287f28057))))) (q (q (q (q (w 0xa1c11989930c5a 0x6401d8782804b 0x18b44d68049004a 0x2c6c3c440199326) (w 0x440008019018e 0x6601487028023 0x133428588a50455 0x23343b780259546)) (q (w 0x26ac2e9877b002a 0x28c43b5802f067e 0x264c17f803c8077 0xec54081170c5a) (w 0x11fc04a80c68077 0xec4c1898b08d2 0x2201dc0010022 0xd1c06c81e10ce6))) (q (q (w 0x2a9424380450016 0xac3cc40098ab2 0x2606d81170012 0x40c06e86010169) (w 0x36c08b80d31502 0xec50b800905ce 0x104a000c0010022 0x26cc0df4009874a)) (q (w 0x77423981ef089a 0x103424b8a571272 0x437780f70daa 0x16ac05e80408017) (w 0x1ba4264873f0c12 0x3dc14380510036 0x436a80010dde 0x10141fc81c28023)))) (q (q (q (w 0x14fc2a5859d02e6 0x11c27885f70ab6 0x35c32a88d30ce6 0x6c37481950992) (w 0x1b8c07b86eb0066 0x14410e82ed05de 0x436a401b8002 0x4400086e50036)) (q (w 0x4371800b0dde 0x4c2d687e88017 0x127424d878103c6 0x107c03f81df05c6) (w 0x1b8c005857b0023 0x2e00086d50002 0x1b7c08d8341004d 0xa200dc0f7010e))) (q (q (w 0x4372801b01c2 0x2b7a00dc0010daa 0x10423482eb110e 0xf14010865b004e) (w 0x265c0d8865f0c42 0x13fc4c980ab1596 0x181c2ad80fb050e 0x6c2438559154a)) (q (w 0x3dc2bd86eb0066 0x6e000800b09d2 0x421e80b70dc9 0x49a010c0f70016) (w 0x14406584c90422 0x1ba43758033090e 0x2c01080010036 0x86587810a8037))))))) (q (q (q (q (q (q (w 0x174c367801508ee 0x8d4266833f1356 0xa407d82e28057 0x150410b86d50ab6) (w 0xcc11a802b0dce 0x400d86ef0dd6 0x264c1d081f48057 0x1f0c2ae88af15fa)) (q (w 0x1ba400086eb0066 0x2c372802b0077 0xae000801b0dde 0x1b3c10783b90041) (w 0x133419f85d309ba 0x49a010c2350036 0x1bac0198487025a 0x1b9c2a088a30002))) (q (q (w 0x400d86ef0042 0x1ba2010c00b0056 0xac010803d9542 0x4005801b0dde) (w 0x2abc4d388c48017 0xfc372401b915e 0x299437240218002 0xcfc012402b8002)) (q (w 0x1b9c4d580150ba6 0x2c01586ef06c2 0x1bbc01d80010dca 0x401086e30056) (w 0x5944d480128043 0x1b542ee841f104e 0x211437480cf05d6 0x64c37586f30fe6)))) (q (q (q (w 0x4371800b0dce 0x9600086ef005e 0x2a2c055838f01a9 0x1ab43748511090e) (w 0x1bac14381070de6 0x9401080010dde 0x437780510016 0x15ec00886d4804b)) (q (w 0x437180250002 0x1af44bc80088023 0x20fc060887501ae 0x437588e10a82) (w 0x582004c00b004a 0x137411583b9006e 0x133419f85d30d9e 0x33c17586e70a16))) (q (q (w 0x18543f988450012 0x4012800b0af6 0x840128011007a 0x23c09f40018002) (w 0x224011400981d2 0x1fc4004400b8002 0x128a004c0010016 0xd0453d837707aa)) (q (w 0x9a005c35b0e2e 0x2008c085084e 0x1c3c3814021801e 0x22010c0210012) (w 0x1c1200dc55d0036 0x2c01340218042 0x409a8011084e 0x4600e800b8042))))) (q (q (q (q (w 0x44018801b0e09 0x1b840578b2c8023 0x54000842713fe 0x28c381401b91ea) (w 0xc40378109066e 0x5400080090036 0x2e005801111ea 0x3a400988290135)) (q (w 0x804088815500e6 0x43a005c0010016 0x4600081230176 0x24a42ff83c10ad5) (w 0x644175854b02ca 0x1e143878ac506c2 0x3a4019800f02aa 0x192c35386530002))) (q (q (w 0x2c3c4862d0022 0x2c37f8009034a 0x111c05c81268037 0x186c18d82b904a2) (w 0x4427f864f000a 0x18b4545848701b6 0x41c25481a50066 0x1600d8009050e)) (q (w 0x1403c8a650061 0x62008c0010016 0xd84091800f03a2 0x400580790012) (w 0x4a000c0050022 0x812002c16500c6 0xa3419f850b041e 0x182004c001099a)))) (q (q (q (w 0x4071400b8496 0xd7403e837a801f 0x419f8077045e 0x26ac00a82048023) (w 0x56000833f045e 0x1ba200cc00f0dc5 0x3bc00c401b8012 0x278406240198002)) (q (w 0x57448d825b028e 0x9bc234846b063e 0x265c17e81db00b6 0x2a2c2ac80a70c26) (w 0x1b5401984a9090e 0x7600080ef0dde 0x86019855d01b9 0x16000826f0009))) (q (q (w 0xbc37780210035 0x407786eb0032 0xbc008878c8033 0x14fc3c482168037) (w 0xcc2ae80170022 0x2722011c0010346 0x133c0118011045e 0x46000801b0346)) (q (w 0xe2005c0010015 0x6e0818033003e 0x36c00d802f0f31 0x2a2a008c0110032) (w 0x4b42438aa110c2 0x252423e8556803f 0x42e3805b00aa 0xcfc11780171066)))))) (q (q (q (q (q (w 0x44000857b0346 0x4401780148023 0x5602d80288023 0x44a00bc02f0061) (w 0x169c32582bf0ce2 0x13dc27985490172 0x157417f8301042e 0x1e243c381bd0f86)) (q (w 0x3e00b800f0066 0x3c00b857b0011 0x532007c0190022 0xd8c04983e50ae6) (w 0x12641ff80a5028e 0x14155827702c2 0x402d826f08f2 0x12a406d801a800b))) (q (q (w 0x7dc1a381ba8037 0x2a9442c848701b6 0x543c940238952 0x15ec00480010e0a) (w 0x2b5c00b812d0046 0x3c008806b0206 0x1d407940098032 0x420f81310552)) (q (w 0x423c8130801f 0x5600080ee8023 0x5e00080ef0dc5 0x7ea00cc00104dd) (w 0x40c340258002 0xbe00082468057 0x3c201bc00100b5 0x412a40398002)))) (q (q (q (w 0xf600082908077 0x13a020c0010569 0x415940438002 0x11e00087d0808b) (w 0xba2024c001058d 0x4473404b8002 0x14600081da809f 0x682029c0010495)) (q (w 0x40cf40558002 0x16600080e680af 0x6b2026c0010099 0x40cd405b8002) (w 0x1762b7814c8003 0x1e3a030c0190049 0x11400740638406 0xc62022c701001f))) (q (q (w 0x2a2032c019029e 0x154017406780a6 0x19a034c027005f 0x192033c07d038e) (w 0xd402b8613043a 0xd600c80530016 0xbe0138039005d 0x19c23488750e15)) (q (w 0x15c0a687030086 0x9c01b8025007a 0x64024800b00aa 0x96004803b00a6) (w 0x92013c04b00d1 0xdc0304025806a 0x12c01740398076 0x10e01a8700805f))))) (q (q (q (q (w 0x10400a800f0da9 0x3e02280250012 0x101404c805d0b39 0x51c0a483670026) (w 0x640bb815d02c2 0xd2009c0090a22 0x5c3c186ff0082 0x532007c009001e)) (q (w 0x9c02b803d00ce 0xdc00580190072 0x2c4007400b80a6 0x962de8038802f) (w 0x5ba013c00d001d 0x1e142ef80630ec6 0x1e0c01380090f12 0x17a00bc00f002e))) (q (q (w 0x24020805b1226 0x4340138017001e 0x5c0078007004e 0x2c018400f8012) (w 0x90c01983e88017 0x29a420a8ad2802f 0x11ac00b83c10372 0x1441a3816508d2)) (q (w 0x1b541218019006e 0x16c37586070c06 0xec0078015090e 0x3c00d80090016) (w 0x14c012808a8017 0x6e2bd801c802f 0x76007800b003e 0x37423585630045)))) (q (q (q (w 0xcc243879f009e 0x46200fc0091192 0x29e429985a503ce 0x121c30184430bee) (w 0x2a2c17f801f0a82 0x6c0818033003a 0x7c200dc00f0016 0x1b2c00c8039007a)) (q (w 0x2324545886305fa 0xb40038103002e 0x2c007801b0056 0x662005c043000f) (w 0x4c0b083f90ada 0xdc028846902ee 0xc0400485110032 0x1c043cc8511149e))) (q (q (w 0x10f40c7806b0f26 0x340058007001e 0x6dc04080468017 0x2b5c16d800d88de) (w 0x1d9c21e818f0206 0x23fc4708a790f2a 0x1e44005800f0a82 0xfc003c009000e)) (q (w 0x3e01b80288017 0x4e00480070e06 0x16436a800f000d 0x5600a86d4802f) (w 0x40268229035d 0x6653280068003 0xdc01d800102c1 0x6401840018012))))))))) (q (q (q (w 0xbc11a80fa8033 0x1724008401b80a6 0x15743c3801b0002 0x85c23482eb0ab6) (w 0x1d8c00385f70bf2 0x2c3c285410f12 0x1e72000c0090032 0x643cf80210006)) (q (w 0xcc004800100b6 0x1c254800c8007 0x642a088ff14f2 0x181402988c28013) (w 0x2e00c8533123e 0x40c56b82db0011 0x400c85410bf2 0xbac00b800b0003))) (q (q (w 0x6400185410bf2 0x3c00a40038066 0x143664009800e 0x1c1c48f87a704ca) (w 0x75401980070002 0x6400980090a82 0x6 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h27 h28 h32 h44 h52 h58 h59 h62 h63 h64 h78 h80 h91 h96 h100 h106 h108 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690195 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1060 85),Z2047,(R u63 Z3231 63)⟩,⟨(R u100 Z180 100),(R u96 Z1228 96),Z2383,Z3668⟩,⟨Z521,(R u63 (R u27 Z1571 27) 63),Z2644,(R Z3972 u15 15)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),Z2869,Z4098⟩⟩,⟨⟨Z35,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3325⟩,⟨Z333,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2431 u127 127),Z3774⟩,⟨(R Z564 u91 91),(R u96 (R Z1657 u80 80) 96),(R u100 Z2687 100),Z3998⟩,⟨Z923,(R u37 Z1907 37),Z2910,Z4143⟩⟩,⟨⟨Z87,(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3495⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2485 u80 80),Z3901⟩,⟨Z618,(R u106 (R u100 Z1753 100) 106),(R u62 Z2764 62),Z4024⟩,⟨(R u27 Z954 27),Z1958,(R u121 Z2940 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z130 65),Z1195,(R u101 Z2304 101),Z3603⟩,⟨(R u106 (R u78 Z492 78) 106),(R u85 Z1478 85),Z2590,Z3927⟩,⟨(R (R u78 Z723 78) u80 80),Z1808,Z2813,Z4046⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3083,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1065 85),Z2051,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z184,(R u57 Z1242 57),(R u63 Z2390 63),Z3694⟩,⟨(R Z534 u15 15),(R u96 Z1634 96),Z2675,(R Z3976 u15 15)⟩,⟨Z883,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4127⟩⟩,⟨⟨(R u1 Z41 1),(R u85 Z1108 85),(R u121 Z2109 121),Z3357⟩,⟨(R Z349 u69 69),Z1328,Z2435,Z3821⟩,⟨Z570,(R u37 (R u1 Z1672 1) 37),(R u100 Z2692 100),Z4002⟩,⟨Z928,(R u37 Z1913 37),(R u57 Z2928 57),Z4149⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2215,Z3506⟩,⟨(R u65 Z449 65),Z1435,(R u57 Z2490 57),Z3910⟩,⟨(R u78 Z648 78),(R u106 Z1758 106),(R u62 Z2768 62),Z4028⟩,⟨Z969,(R u37 Z1969 37),(R u121 Z2944 121),Z969⟩⟩,⟨⟨Z149,(R Z1206 u32 32),Z2329,Z3633⟩,⟨(R u106 (R u78 Z498 78) 106),Z1496,Z2594,Z3933⟩,⟨(R Z772 u80 80),(R u100 Z1845 100),(R u63 Z2824 63),Z4086⟩,⟨Z1027,Z2019,(R Z3099 u108 108),Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),(R u100 Z2056 100),(R u96 Z3310 96)⟩,⟨(R u78 Z284 78),(R u121 Z1268 121),Z2409,Z3703⟩,⟨Z545,(R u96 Z1643 96),(R u100 Z2679 100),Z3982⟩,⟨Z897,(R u101 Z1894 101),Z2897,Z4133⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1112 85),(R (R u106 Z2164 106) u108 108),Z3420⟩,⟨(R Z401 u80 80),Z1338,Z2450,Z3854⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z4007⟩,⟨Z933,(R u101 Z1935 101),(R u121 Z2932 121),Z4155⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R Z2220 u108 108),Z3522⟩,⟨Z462,(R u96 Z1439 96),Z2548,Z3914⟩,⟨(R u78 Z704 78),(R Z1787 u36 36),Z2791,Z4036⟩,⟨(R Z988 u91 91),(R Z1983 u167 167),(R u121 Z2976 121),(R Z988 u91 91)⟩⟩,⟨⟨(R Z164 u36 36),(R u96 Z1217 96),(R u106 Z2356 106),Z3644⟩,⟨(R u78 Z502 78),(R (R Z1521 u14 14) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3937⟩,⟨Z795,(R u100 Z1857 100),Z2842,Z4090⟩,⟨Z1038,Z2031,(R Z3104 u108 108),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1080 21),(R u57 Z2080 57),Z3319⟩,⟨(R u78 Z293 78),Z1288,Z2417,Z3755⟩,⟨(R Z559 u91 91),(R u96 (R Z1653 u80 80) 96),(R u100 Z2683 100),Z3990⟩,⟨Z903,(R u101 Z1901 101),Z2906,Z4137⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1133 21),(R u106 Z2168 106),Z3473⟩,⟨Z406,(R u27 Z1358 27),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3897 u15 15)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2742 85) 101),Z4012⟩,⟨Z943,(R u101 Z1939 101),(R u121 Z2936 121),Z943⟩⟩,⟨⟨(R u65 Z126 65),Z1180,(R u37 Z2278 37),Z3546⟩,⟨(R u78 Z486 78),(R u21 Z1449 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3921⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1798 100),(R Z2804 u126 126),Z4042⟩,⟨Z995,(R u101 Z1988 101),(R u121 Z3027 121),Z995⟩⟩,⟨⟨Z175,(R u96 Z1223 96),(R u106 (R u78 Z2368 78) 106),Z3661⟩,⟨Z512,(R u96 (R u78 Z1540 78) 96),Z2630,(R Z3964 u15 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1867 100),(R Z2858 u127 127),Z4094⟩,⟨(R u21 Z1045 21),(R u100 Z2043 100),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190),(R u21 Z1045 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1061 85),(R u100 Z2048 100),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z181,Z1231,(R u63 Z2385 63),Z3670⟩,⟨(R u27 Z522 27),(R u96 Z1582 96),Z2645,(R Z3973 u15 15)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1875 37),Z2875,Z4124⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1104 85),(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨Z334,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2432 u127 127),Z3816⟩,⟨Z565,(R u96 (R Z1658 u80 80) 96),(R u100 Z2689 100),Z3999⟩,⟨Z924,(R u37 Z1908 37),Z2911,Z4144⟩⟩,⟨⟨Z88,(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u65 Z440 65),(R u96 Z1431 96),(R (R Z2486 u80 80) u108 108),Z3905⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1754 100),Z2765,Z4025⟩,⟨(R u27 Z956 27),(R u37 Z1959 37),(R u121 Z2941 121),(R u27 Z956 27)⟩⟩,⟨⟨Z139,Z1198,(R u101 Z2311 101),Z3604⟩,⟨(R u106 Z495 106),(R u85 Z1482 85),Z2591,Z3930⟩,⟨Z763,Z1810,(R u63 Z2814 63),Z4083⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1999 101),Z3085,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),Z2053,Z3307⟩,⟨(R u100 Z185 100),(R u57 Z1245 57),(R u63 Z2394 63),Z3696⟩,⟨Z539,(R u96 Z1637 96),(R u100 Z2676 100),(R Z3977 u15 15)⟩,⟨Z894,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R u106 Z2150 106),Z3388⟩,⟨Z373,Z1335,Z2437,Z3823⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u100 Z2693 100),Z4003⟩,⟨Z929,(R u101 Z1932 101),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4150⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1159 85),(R Z2217 u108 108),Z3517⟩,⟨(R u65 Z450 65),Z1436,Z2511,Z3911⟩,⟨(R u78 Z651 78),Z1765,(R u62 Z2770 62),Z4029⟩,⟨Z972,(R u37 Z1970 37),(R u121 Z2945 121),Z972⟩⟩,⟨⟨Z152,(R u96 Z1213 96),(R u62 Z2332 62),Z3635⟩,⟨Z499,Z1500,Z2607,Z3934⟩,⟨(R Z773 u80 80),(R u100 Z1850 100),Z2829,Z4087⟩,⟨Z1028,Z2025,(R Z3101 u108 108),Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),Z2061,(R (R Z3311 u126 126) u127 127)⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),Z2412,Z3704⟩,⟨Z547,(R u96 Z1645 96),Z2680,Z3983⟩,⟨Z898,(R u101 Z1895 101),Z2898,Z4134⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R (R u106 Z2165 106) u108 108),Z3427⟩,⟨(R Z403 u80 80),Z1339,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z593,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z4008⟩,⟨Z934,(R u101 Z1936 101),(R u121 Z2933 121),Z4156⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),(R Z2221 u108 108),Z3524⟩,⟨Z473,Z1440,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3915⟩,⟨(R u78 Z705 78),(R Z1788 u36 36),Z2792,Z4037⟩,⟨Z989,(R u101 Z1985 101),(R u121 (R u106 Z2980 106) 121),Z989⟩⟩,⟨⟨Z172,Z1218,(R u78 Z2359 78),Z3645⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1527 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3961 u15 15)⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1863 100),Z2851,Z4091⟩,⟨Z1039,(R Z2033 u36 36),(R (R Z3155 u126 126) u127 127),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1081 21),(R u57 Z2083 57),Z3321⟩,⟨(R Z296 u69 69),Z1293,Z2421,Z3756⟩,⟨(R Z561 u91 91),(R u96 Z1654 96),Z2684,Z3991⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),Z2907,Z4138⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1140 21),(R (R u106 Z2169 106) u108 108),Z3475⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2482 u108 108),Z3898⟩,⟨(R Z615 u108 108),(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨(R u27 Z944 27),(R u101 Z1940 101),(R u121 Z2937 121),(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z127 65),Z1182,(R u37 Z2281 37),Z3551⟩,⟨Z488,(R u21 Z1452 21),Z2583,Z3922⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1799 100),Z2806,Z4043⟩,⟨Z1001,(R u101 Z1995 101),(R u121 Z3028 121),Z1001⟩⟩,⟨⟨(R u100 Z176 100),(R u96 Z1225 96),(R u78 Z2370 78),Z3663⟩,⟨(R u27 Z515 27),(R u78 Z1543 78),Z2641,(R Z3967 u15 15)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u100 Z1868 100) u108 108),Z2859,Z4095⟩,⟨(R u21 Z1049 21),(R u100 Z2044 100),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190),(R u21 Z1049 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1062 85),(R u100 Z2049 100),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u100 Z182 100),Z1235,Z2387,Z3690⟩,⟨(R u27 Z528 27),(R u96 Z1587 96),Z2646,(R Z3974 u15 15)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1879 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1106 85),(R u121 Z2102 121),Z3328⟩,⟨Z335,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2433 u127 127),Z3817⟩,⟨Z566,Z1659,(R u100 Z2690 100),Z4000⟩,⟨Z925,(R u37 Z1910 37),(R u57 Z2926 57),Z4145⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u65 Z443 65),(R u96 Z1432 96),(R (R Z2487 u80 80) u108 108),Z3908⟩,⟨(R u78 Z645 78),(R u106 Z1755 106),Z2766,Z4026⟩,⟨Z959,(R u37 Z1960 37),(R u121 Z2942 121),Z959⟩⟩,⟨⟨Z141,Z1201,(R u101 Z2317 101),Z3613⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),Z2592,Z3931⟩,⟨Z768,Z1811,(R u63 Z2815 63),Z4084⟩,⟨Z1016,Z2009,Z3091,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R u100 Z2054 100),(R u96 Z3308 96)⟩,⟨(R u100 Z186 100),(R u57 (R u27 Z1248 27) 57),(R u63 Z2399 63),Z3697⟩,⟨Z542,(R u96 Z1639 96),Z2677,(R Z3978 u15 15)⟩,⟨Z895,(R u101 Z1891 101),Z2893,Z4129⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R u106 Z2161 106),Z3412⟩,⟨(R Z376 u136 136),Z1336,Z2439,Z3824⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z2695,Z4004⟩,⟨Z930,(R u101 Z1933 101),(R u121 Z2930 121),Z4151⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),(R Z2218 u108 108),Z3519⟩,⟨Z455,(R u96 Z1437 96),(R u121 Z2516 121),Z3912⟩,⟨Z656,Z1782,(R u62 Z2771 62),Z4030⟩,⟨(R Z983 u91 91),(R u37 Z1972 37),(R u121 Z2974 121),(R Z983 u91 91)⟩⟩,⟨⟨Z155,Z1214,(R u62 Z2343 62),Z3641⟩,⟨(R u106 Z500 106),(R u62 Z1507 62),Z2610,Z3935⟩,⟨(R Z774 u80 80),(R u100 Z1854 100),Z2838,Z4088⟩,⟨Z1036,Z2026,(R Z3102 u108 108),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,Z2064,Z3317⟩,⟨(R u78 Z288 78),(R u121 Z1280 121),Z2413,Z3742⟩,⟨Z551,(R u96 Z1647 96),(R u100 Z2681 100),Z3984⟩,⟨Z899,(R u101 Z1896 101),Z2902,Z4135⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1130 21),(R (R u106 Z2166 106) u108 108),Z3445⟩,⟨(R Z404 u80 80),Z1340,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨(R Z612 u80 80),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z4009⟩,⟨Z936,(R u101 Z1937 101),(R u121 Z2934 121),Z4157⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2222,Z3525⟩,⟨(R (R Z481 u14 14) u42 42),(R Z1444 u91 91),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3919 u15 15)⟩,⟨(R u78 Z706 78),(R u100 Z1796 100),Z2795,Z4040⟩,⟨Z990,(R u101 Z1986 101),(R u121 Z2981 121),Z990⟩⟩,⟨⟨Z173,(R u96 Z1219 96),(R u106 (R u78 Z2362 78) 106),Z3649⟩,⟨(R u106 (R u78 Z504 78) 106),(R u96 (R u78 Z1529 78) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3962 u15 15)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R u100 Z1865 100) u108 108),(R Z2853 u127 127),Z4092⟩,⟨Z1040,(R Z2034 u36 36),(R u62 Z3178 62),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1083 21),(R Z2086 u42 42),Z3322⟩,⟨(R (R Z326 u5 5) u15 15),Z1305,Z2426,Z3765⟩,⟨(R Z562 u91 91),(R u96 (R Z1655 u80 80) 96),(R u100 Z2685 100),Z3992⟩,⟨Z906,Z1905,Z2908,Z4141⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1141 21),Z2170,Z3488⟩,⟨(R u1 Z415 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2483 u80 80) u108 108),Z3899⟩,⟨(R (R Z616 u80 80) u108 108),(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101),Z4020⟩,⟨(R u27 Z945 27),(R u101 Z1941 101),(R u121 Z2938 121),(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z128 65),Z1189,(R u37 Z2287 37),Z3598⟩,⟨(R u106 Z489 106),(R (R Z1470 u61 61) u157 157),Z2588,Z3923⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1800 100),(R u63 Z2811 63),Z4044⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u121 Z3039 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1226 96),(R u106 (R u78 Z2373 78) 106),Z3665⟩,⟨Z516,Z1553,Z2642,(R Z3968 u15 15)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1869 100) u108 108),Z2862,Z4096⟩,⟨(R u21 Z1050 21),Z2045,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190),(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1064 85),(R u100 Z2050 100),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u100 Z183 100),(R u57 (R u27 Z1239 27) 57),(R u63 Z2388 63),Z3691⟩,⟨(R u27 Z532 27),(R (R Z1605 u91 91) u127 127),Z2674,(R Z3975 u15 15)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1107 85),(R u121 Z2106 121),Z3351⟩,⟨Z344,Z1316,(R Z2434 u127 127),Z3820⟩,⟨Z567,(R u37 (R u1 Z1666 1) 37),Z2691,Z4001⟩,⟨Z927,(R u37 Z1911 37),(R u57 Z2927 57),Z4148⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u65 Z446 65),(R u96 Z1433 96),Z2488,Z3909⟩,⟨(R u78 Z647 78),(R u106 Z1756 106),(R u62 Z2767 62),Z4027⟩,⟨Z968,(R u37 Z1961 37),(R u121 Z2943 121),Z968⟩⟩,⟨⟨Z146,(R Z1203 u32 32),Z2325,Z3632⟩,⟨(R u78 Z497 78),(R u85 Z1493 85),Z2593,Z3932⟩,⟨(R Z771 u80 80),Z1817,(R u63 Z2823 63),Z4085⟩,⟨Z1022,Z2011,Z3096,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R u100 Z2055 100),(R u96 Z3309 96)⟩,⟨(R u100 Z187 100),(R u57 (R u27 Z1251 27) 57),(R Z2404 u15 15),Z3701⟩,⟨Z543,(R u96 Z1641 96),Z2678,Z3981⟩,⟨Z896,(R u101 Z1892 101),Z2896,Z4130⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1111 85),(R u106 Z2162 106),Z3417⟩,⟨(R Z400 u80 80),Z1337,Z2444,Z3825⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2700,Z4006⟩,⟨Z932,(R u101 Z1934 101),(R u121 Z2931 121),Z4154⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),(R Z2219 u108 108),Z3521⟩,⟨Z459,(R u96 Z1438 96),Z2541,Z3913⟩,⟨(R u78 Z702 78),Z1785,Z2776,Z4031⟩,⟨(R Z986 u91 91),(R u37 Z1974 37),(R u121 (R u106 Z2975 106) 121),(R Z986 u91 91)⟩⟩,⟨⟨Z158,(R u96 Z1216 96),(R (R Z2351 u14 14) u42 42),Z3642⟩,⟨(R u106 Z501 106),(R u62 Z1518 62),Z2613,Z3936⟩,⟨(R Z775 u80 80),(R u100 Z1856 100),Z2839,Z4089⟩,⟨Z1037,Z2027,(R Z3103 u108 108),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1078 21),(R u57 Z2076 57),Z3318⟩,⟨(R u78 Z290 78),(R Z1282 u91 91),Z2415,Z3752⟩,⟨Z556,(R u96 Z1650 96),Z2682,Z3989⟩,⟨Z901,(R u101 Z1898 101),Z2903,Z4136⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1131 21),(R (R u106 Z2167 106) u108 108),Z3469⟩,⟨(R Z405 u80 80),(R u27 Z1352 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3895⟩,⟨(R (R Z613 u80 80) u108 108),Z1712,(R u101 (R u85 Z2736 85) 101),Z4010⟩,⟨(R u27 Z941 27),(R u101 Z1938 101),(R u121 Z2935 121),Z4162⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),Z2276,Z3545⟩,⟨(R (R Z484 u14 14) u42 42),Z1447,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3920⟩,⟨(R u78 Z714 78),(R u100 Z1797 100),(R Z2803 u126 126),Z4041⟩,⟨Z992,(R u101 Z1987 101),(R u121 (R u106 Z2982 106) 121),Z992⟩⟩,⟨⟨(R u100 Z174 100),(R u96 Z1222 96),(R u106 Z2366 106),Z3651⟩,⟨(R u106 Z505 106),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3963 u15 15)⟩,⟨Z830,(R (R u100 Z1866 100) u108 108),(R Z2856 u127 127),Z4093⟩,⟨Z1041,(R u100 Z2042 100),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190),Z1041⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1085 21),(R u121 (R u106 Z2093 106) 121),Z3323⟩,⟨Z331,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3769⟩,⟨(R Z563 u91 91),(R u96 (R Z1656 u80 80) 96),Z2686,Z3997⟩,⟨Z920,(R u37 Z1906 37),Z2909,Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1142 21),Z2181,Z3491⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u108 108),Z3900⟩,⟨(R (R Z617 u80 80) u108 108),(R u106 (R u100 Z1752 100) 106),Z2753,Z4021⟩,⟨Z946,Z1957,(R u121 Z2939 121),Z946⟩⟩,⟨⟨(R u65 Z129 65),Z1192,(R (R Z2299 u61 61) u173 173),Z3599⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),Z2589,Z3926⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1801 100),Z2812,Z4045⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3052,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z178,Z1227,Z2382,Z3666⟩,⟨(R u27 Z520 27),(R u63 (R u27 Z1566 27) 63),Z2643,(R Z3971 u15 15)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1870 100) u108 108),Z2863,Z4097⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
