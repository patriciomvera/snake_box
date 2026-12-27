import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 122610110881943) (lf 3244321)) (node (lf 11745239183) (lf 101717107859607) (lf 15101321423) (lf 1376296)) (node (lf 981886983818403986) (lf 6778560517) (lf 128108541542568) (lf 981886983818403986)) (node (lf 10846928735012546469894) (lf 7449862223) (lf 8389615675) (lf 10846928735012546469894))) (node (node (lf 10000343173) (lf 3288670225) (lf 136354476007636) (lf 3244331)) (node (lf 3422724115) (lf 4228341787) (lf 53332622835744) (lf 100066832859176)) (node (lf 12819062927) (lf 5839052807) (lf 130307430383788) (lf 12819062927)) (node (lf 26940786663461) (lf 6510223437) (lf 16980590828) (lf 26940786663461))) (node (node (lf 4765048839) (lf 12148170899) (lf 51133398294557) (lf 3195211)) (node (lf 46731190509573) (lf 139100905971869) (lf 59380406698020) (lf 138550679928886)) (node (lf 123705863938193) (lf 5436383241) (lf 139654017433774) (lf 123705863938193)) (node (lf 483375) (lf 6107619411) (lf 140204511707358) (lf 483375))) (node (node (lf 92918464454791) (lf 846777897163571348) (lf 69825498701915) (lf 3309923)) (node (lf 47832446984199) (lf 17114325179) (lf 56631426072614) (lf 126459138850916)) (node (lf 125906229469349) (lf 7315628109) (lf 2056419) (lf 125906229469349)) (node (lf 15906349229) (lf 119311307530437) (lf 3178761) (lf 15906349229)))) (node (node (node (lf 1106053) (lf 16040452239) (lf 999917878962176198) (lf 3195173)) (node (lf 13892968591) (lf 855785096552530070) (lf 17114587355) (lf 1753174)) (node (lf 103914386186389) (lf 11953940565911115702276) (lf 8389501029) (lf 103914386186389)) (node (lf 127005338443943) (lf 14966989007) (lf 17114833147) (lf 127005338443943))) (node (node (lf 11074117765) (lf 97318457409704) (lf 6376087635) (lf 3309875)) (node (lf 3025491222364862709779) (lf 12685107355) (lf 123709958062240) (lf 138549740404776)) (node (lf 999887088542466190) (lf 56630151012359) (lf 7449927759) (lf 999887088542466190)) (node (lf 22542538801160) (lf 794705) (lf 16980476092) (lf 22542538801160))) (node (node (lf 11208351879) (lf 1482805) (lf 53332555767837) (lf 3342667)) (node (lf 10182981046450943836164) (lf 1135011022429847708) (lf 130307766132901) (lf 125358553464916)) (node (lf 55528357437477) (lf 5369266184) (lf 7315529777) (lf 55528357437477)) (node (lf 1532079) (lf 14698586323) (lf 1148555359906676926) (lf 1532079))) (node (node (lf 92368641532036) (lf 1499191) (lf 69825364451415) (lf 3342701)) (node (lf 14429642899) (lf 17114325167) (lf 128108608413863) (lf 138553901154406)) (node (lf 125906229436549) (lf 14027432077) (lf 1859763) (lf 125906229436549)) (node (lf 3288719399) (lf 118761551708308) (lf 3227925) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 999917328870719638) (lf 3326245)) (node (lf 7674566190327676371080) (lf 101717107974313) (lf 17114587343) (lf 2031736)) (node (lf 846764701413228692) (lf 125908377182341) (lf 8389500973) (lf 846764701413228692)) (node (lf 100617059360903) (lf 16040714439) (lf 17114816699) (lf 100617059360903))) (node (node (lf 13221798021) (lf 3691421747) (lf 16846151899) (lf 3227973)) (node (lf 12013756563) (lf 12550824091) (lf 1859683) (lf 138550545711156)) (node (lf 1318945) (lf 118211393151111) (lf 69826438291535) (lf 1318945)) (node (lf 6789194545579406164104) (lf 123709085573265) (lf 69826438225983) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 29140413874196) (lf 68725718556749) (lf 3342685)) (node (lf 99516339626117) (lf 4228309039) (lf 1062977070778040484) (lf 139652204838996)) (node (lf 55528894275589) (lf 1794255) (lf 7248412720) (lf 55528894275589)) (node (lf 7315267629) (lf 14698569875) (lf 3219847) (lf 7315267629))) (node (node (lf 112709673787525) (lf 34088551858214) (lf 12913288357382577635406) (lf 3342703)) (node (lf 14429905047) (lf 4161142816) (lf 1071984270166999206) (lf 139654889193596)) (node (lf 30239724216359) (lf 1062963875027648652) (lf 136904835801273) (lf 30239724216359)) (node (lf 3154436111) (lf 1761367) (lf 3162391) (lf 3154436111)))) (node (node (node (lf 2483200005) (lf 3288702993) (lf 136904298930389) (lf 3309863)) (node (lf 7674638256168252833928) (lf 101717040857256) (lf 53332689952801) (lf 116558702215196)) (node (lf 14966595735) (lf 5839118407) (lf 139104127590605) (lf 14966595735)) (node (lf 819750800968704134) (lf 1712209) (lf 8389607532) (lf 819750800968704134))) (node (node (lf 2617319431) (lf 3691405331) (lf 53332555817045) (lf 3260743)) (node (lf 29139004465171) (lf 139100906021045) (lf 15436906723) (lf 123157516910646)) (node (lf 1297089471455658000) (lf 126457663250566) (lf 140203773452463) (lf 1297089471455658000)) (node (lf 8560118009301034123400) (lf 1728595) (lf 69826371108926) (lf 8560118009301034123400))) (node (node (lf 2751537159) (lf 103916265447573) (lf 105181121531399715726983196) (lf 3318163)) (node (lf 810733704834072708) (lf 69823216672815) (lf 1892455) (lf 139652339056726)) (node (lf 99517413531813) (lf 6241787981) (lf 811091) (lf 99517413531813)) (node (lf 15906250925) (lf 50583239802948) (lf 3293443) (lf 15906250925))) (node (node (lf 112711552966797) (lf 105015777091763) (lf 123710025162959) (lf 3309947)) (node (lf 10537361555) (lf 5704884293) (lf 136904835916005) (lf 10537361555)) (node (lf 56628540153895) (lf 7449747535) (lf 136904768684216) (lf 56628540153895)) (node (lf 4058562945784431820814) (lf 47834259308566) (lf 3195163) (lf 4058562945784431820814))))) (node (node (node (node (lf 155653) (lf 11745419407) (lf 119311441649815) (lf 3293473)) (node (lf 13892722831) (lf 100617327796375) (lf 17114603743) (lf 1474612)) (node (lf 1286173) (lf 55531042086981) (lf 136355080093864) (lf 1286173)) (node (lf 10847144907794660253702) (lf 7449731087) (lf 8523833435) (lf 10847144907794660253702))) (node (node (lf 11074084997) (lf 401425) (lf 1794139) (lf 3260715)) (node (lf 5570207763) (lf 8254906427) (lf 53332488618016) (lf 116559507521576)) (node (lf 14966841499) (lf 6912794631) (lf 138554371571884) (lf 14966841499)) (node (lf 22542605918217) (lf 663629) (lf 139105000063164) (lf 22542605918217))) (node (node (lf 10134560903) (lf 12550856883) (lf 68725718605853) (lf 3244363)) (node (lf 46732801187861) (lf 139100905906333) (lf 55531914428452) (lf 139650191573046)) (node (lf 123156108116112) (lf 5369282628) (lf 7449976913) (lf 123156108116112)) (node (lf 163831125229612) (lf 5839151123) (lf 140204511707326) (lf 163831125229612))) (node (node (lf 92918464454789) (lf 828761849185206420) (lf 53332690001999) (lf 3342691)) (node (lf 1252030384766599174) (lf 12819292335) (lf 60480052314150) (lf 138553766936676)) (node (lf 125905424130181) (lf 3984911095072614285324) (lf 2056403) (lf 125905424130181)) (node (lf 15906218125) (lf 117112149942421) (lf 3211529) (lf 15906218125)))) (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 999917878962176150) (lf 3227941)) (node (lf 927837190414786694) (lf 828762948696850582) (lf 140202699579599) (lf 1835104)) (node (lf 103914654638229) (lf 125908377247941) (lf 7315693645) (lf 103914654638229)) (node (lf 100616656707719) (lf 16040730831) (lf 16980599003) (lf 100616656707719))) (node (node (lf 13221601413) (lf 97318457376912) (lf 8255168603) (lf 3277119)) (node (lf 10134659219) (lf 16845873339) (lf 123709957996704) (lf 139649252048936)) (node (lf 999903581619568790) (lf 56630687883271) (lf 7449927727) (lf 999903581619568790)) (node (lf 26391030841352) (lf 6510223377) (lf 2089087) (lf 26391030841352))) (node (node (lf 13355835527) (lf 29140480991253) (lf 68725987057741) (lf 3293523)) (node (lf 99516339626131) (lf 1564735) (lf 128108474179749) (lf 126458065109076)) (node (lf 29139809902597) (lf 181425459019852) (lf 7382859856) (lf 29139809902597)) (node (lf 12483674284) (lf 14295916691) (lf 3162371) (lf 12483674284))) (node (node (lf 9887652997286160605188) (lf 34638307680279) (lf 69825364418639) (lf 3211631)) (node (lf 118209782145171) (lf 4228259873) (lf 127008828350631) (lf 139653412798566)) (node (lf 810742502202318980) (lf 15906480325) (lf 1728691) (lf 810742502202318980)) (node (lf 4228259887) (lf 972894631594852500) (lf 3277077) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 401455) (lf 123709622509781) (lf 3211559)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 1843297) (lf 2064508)) (node (lf 846764701413228684) (lf 116561924366468) (lf 7315497005) (lf 846764701413228684)) (node (lf 127005875364007) (lf 13893165199) (lf 1144052860663316666) (lf 127005875364007))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 14698569883) (lf 3293509)) (node (lf 14161240211) (lf 16845856923) (lf 6913040483) (lf 139650057355316)) (node (lf 2214830097) (lf 127007486173319) (lf 69826438291503) (lf 2214830097)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 69827176546398) (lf 8560118009301034123428))) (node (node (lf 7305658333200028598407) (lf 3557064724) (lf 51132995575837) (lf 3211615)) (node (lf 117108525670533) (lf 8523341879) (lf 1044961022799544484) (lf 123159664394326)) (node (lf 10773132750418941878276) (lf 14631420108) (lf 1007715) (lf 10773132750418941878276)) (node (lf 7315234853) (lf 981902380739747986) (lf 3227907) (lf 7315234853))) (node (node (lf 95118293082253) (lf 34088551858198) (lf 123710025195735) (lf 3252619)) (node (lf 118209782145159) (lf 4161142816) (lf 1044962122311188646) (lf 118209782145159)) (node (lf 25841275035655) (lf 1695823) (lf 16712007896) (lf 25841275035655)) (node (lf 7449468967) (lf 52232641372183) (lf 3211543) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 401453) (lf 123159866687700) (lf 3326247)) (node (lf 1204243) (lf 136351858475176) (lf 53332555735073) (lf 117658213859356)) (node (lf 10403111055) (lf 6912860231) (lf 139104127590573) (lf 10403111055)) (node (lf 1035927981531660455) (lf 6510223439) (lf 8389607516) (lf 1035927981531660455))) (node (node (lf 4764803079) (lf 11289668611578937106450) (lf 68725987057755) (lf 3293511)) (node (lf 46731190509587) (lf 139100906021021) (lf 1876069) (lf 125356540198966)) (node (lf 10805813393) (lf 5436399685) (lf 131407143362735) (lf 10805813393)) (node (lf 8560118009301034107016) (lf 5839167571) (lf 140204578824415) (lf 8560118009301034107016))) (node (node (lf 2751537157) (lf 101716973625493) (lf 105181121531399715726917660) (lf 3342687)) (node (lf 954848892909928580) (lf 11732696719070832541742) (lf 61029808136231) (lf 125359358771296)) (node (lf 95119098552453) (lf 7315529805) (lf 811059) (lf 95119098552453)) (node (lf 12684992677) (lf 50583239802900) (lf 3318163) (lf 12684992677))) (node (node (lf 918828892453707908) (lf 101717107957927) (lf 140202833862871) (lf 3342715)) (node (lf 12550643867) (lf 6778626117) (lf 128108608659625) (lf 12550643867)) (node (lf 56627600613383) (lf 6375989319) (lf 2056315) (lf 56627600613383)) (node (lf 11879702695) (lf 51682885550102) (lf 3326235) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 118211661586583) (lf 3326241)) (node (lf 11745222791) (lf 105015642742935) (lf 140202699612375) (lf 1490998)) (node (lf 18143888236565) (lf 46734412128261) (lf 136355080077480) (lf 18143888236565)) (node (lf 10847144912193109417990) (lf 4058707078566841466894) (lf 8523833403) (lf 10847144912193109417990))) (node (node (lf 13221568645) (lf 97318524493969) (lf 6376104027) (lf 3309867)) (node (lf 1812127763) (lf 549473243359494170) (lf 123709958062288) (lf 117659019165736)) (node (lf 12819030159) (lf 56630687948871) (lf 1957999) (lf 12819030159)) (node (lf 26940786663433) (lf 6510223437) (lf 16980590780) (lf 26940786663433))) (node (node (lf 11208302727) (lf 12282388627) (lf 53332555767885) (lf 3260747)) (node (lf 46732801122309) (lf 851282596235411612) (lf 59380406452260) (lf 117661971955796)) (node (lf 1351717) (lf 4698177544) (lf 7449976881) (lf 1351717)) (node (lf 1433773) (lf 12470404365078758055954) (lf 140204511576254) (lf 1433773))) (node (node (lf 92368171745412) (lf 846776247694688404) (lf 69825498701911) (lf 3178861)) (node (lf 1252047976952643590) (lf 140200551833775) (lf 131407277777095) (lf 139653278580836)) (node (lf 99517413499013) (lf 14027432133) (lf 2056371) (lf 99517413499013)) (node (lf 8707709976289488437388) (lf 119311307415701) (lf 3293453) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 1450033) (lf 972895731106496662) (lf 3260709)) (node (lf 26940249612297) (lf 855785096552431766) (lf 14967038159) (lf 1867876)) (node (lf 6936696433977169445004) (lf 117111747289221) (lf 7315693613) (lf 6936696433977169445004)) (node (lf 127005875314855) (lf 14027448463) (lf 16980598971) (lf 127005875314855))) (node (node (lf 11074183301) (lf 97318323159184) (lf 6376087579) (lf 3350935)) (node (lf 14161191059) (lf 12819325107) (lf 1013431976446263456) (lf 100067638165556)) (node (lf 999903581619568782) (lf 12027736550504854511622) (lf 8523735119) (lf 999903581619568782)) (node (lf 26391030824968) (lf 663569) (lf 69827243663455) (lf 26391030824968))) (node (node (lf 11208417415) (lf 3557179428) (lf 53332555702301) (lf 3277149)) (node (lf 117108525670547) (lf 4228341815) (lf 130307497435301) (lf 136353669906516)) (node (lf 55528894308389) (lf 1695949) (lf 7382859824) (lf 55528894308389)) (node (lf 1417261) (lf 14698602707) (lf 3187075) (lf 1417261))) (node (node (lf 86321394720901) (lf 30239992635415) (lf 12913153249393756520526) (lf 3285391)) (node (lf 12282159239) (lf 507952) (lf 131407143297191) (lf 138555109113976)) (node (lf 1026915284316102788) (lf 13758931085) (lf 137454121795762) (lf 1026915284316102788)) (node (lf 7449485359) (lf 117112082825364) (lf 3293461) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 3288703017) (lf 136903762043093) (lf 3227943)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 53332690051153) (lf 2080894)) (node (lf 846764701413179532) (lf 125358017388676) (lf 68726792429613) (lf 846764701413179532)) (node (lf 127005338427527) (lf 16040845519) (lf 2072701) (lf 127005338427527))) (node (node (lf 1105927) (lf 3557187603) (lf 16846119067) (lf 3211591)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 194620404039779) (lf 116560447045686)) (node (lf 6509830173) (lf 127008023044231) (lf 13503584176538181550126) (lf 6509830173)) (node (lf 8560081976655523119240) (lf 123159329751244) (lf 69827176546366) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 103915996995733) (lf 68725718556701) (lf 3277151)) (node (lf 117110136348821) (lf 8523341871) (lf 1062975421309026468) (lf 125358687682646)) (node (lf 10773348923201055662084) (lf 1679437) (lf 1007699) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 1744981) (lf 3252619) (lf 11879686309))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 140202833862875) (lf 3187075)) (node (lf 1270064574820999186) (lf 393248) (lf 1071984270166769830) (lf 1270064574820999186)) (node (lf 56628003282983) (lf 5436465223) (lf 16712007864) (lf 56628003282983)) (node (lf 4228243471) (lf 51682885648454) (lf 3277079) (lf 4228243471)))) (node (node (node (lf 4630814725) (lf 3288670225) (lf 136354006221012) (lf 3162411)) (node (lf 1543675923) (lf 136351858458792) (lf 53332622934096) (lf 125354795368476)) (node (lf 12819062935) (lf 5302181895) (lf 130307497500845) (lf 12819062935)) (node (lf 1035923583082487942) (lf 663631) (lf 8389492828) (lf 1035923583082487942))) (node (node (lf 2617434119) (lf 12282405043) (lf 53332555816989) (lf 3342663)) (node (lf 46732801122323) (lf 103915996946589) (lf 59930162274341) (lf 126456051843126)) (node (lf 15100813469) (lf 4765294601) (lf 140203773255855) (lf 15100813469)) (node (lf 385069) (lf 6107603027) (lf 140204578824383) (lf 385069))) (node (node (lf 2751602697) (lf 103915996881045) (lf 1826911) (lf 3162467)) (node (lf 1237015) (lf 12819325111) (lf 60480052543558) (lf 126458870415456)) (node (lf 125905692598437) (lf 6241755205) (lf 679987) (lf 125905692598437)) (node (lf 11611185293) (lf 46734747664404) (lf 3326211) (lf 11611185293))) (node (node (lf 9731956871) (lf 105015777091751) (lf 15101321431) (lf 1179664)) (node (lf 14698127515) (lf 6778691653) (lf 136904835915945) (lf 14698127515)) (node (lf 56628540203047) (lf 7449731143) (lf 8523849851) (lf 56628540203047)) (node (lf 12819243183) (lf 119311441748167) (lf 3178785) (lf 12819243183))))) (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 122609976533143) (lf 3178789)) (node (lf 13892706439) (lf 855785096552530086) (lf 14967070935) (lf 1736788)) (node (lf 51129505521685) (lf 55531042021381) (lf 1941613) (lf 51129505521685)) (node (lf 100617059377319) (lf 14027448519) (lf 13946306041455445753914) (lf 100617059377319))) (node (node (lf 10000375941) (lf 97318390276241) (lf 8255152219) (lf 3326251)) (node (lf 3422740499) (lf 12819341499) (lf 1013431976446263456) (lf 126455112319016)) (node (lf 14966841495) (lf 47834057990151) (lf 8523735143) (lf 14966841495)) (node (lf 26391030841380) (lf 53331750395921) (lf 139105000063164) (lf 26391030841380))) (node (node (lf 13355786375) (lf 837769598330101906) (lf 68725987057749) (lf 3293515)) (node (lf 10182836931262867980292) (lf 1135011022429913260) (lf 130307766132933) (lf 123159530176596)) (node (lf 29140078370853) (lf 5369282568) (lf 7449747505) (lf 29140078370853)) (node (lf 1532077) (lf 14430150867) (lf 140203706269886) (lf 1532077))) (node (node (lf 92368641532038) (lf 846777897163456660) (lf 69825498701903) (lf 3309933)) (node (lf 12282159251) (lf 17114325175) (lf 131407277777063) (lf 136354877866086)) (node (lf 125906229502117) (lf 15906513101) (lf 1859795) (lf 125906229502117)) (node (lf 1433647) (lf 118761551708356) (lf 3178773) (lf 1433647)))) (node (node (node (lf 9798992004) (lf 3288719401) (lf 999917878962077846) (lf 3309861)) (node (lf 6493974569610265067656) (lf 855784546461073558) (lf 17114587351) (lf 1884262)) (node (lf 720662262378037388) (lf 125907840311429) (lf 8389501005) (lf 720662262378037388)) (node (lf 127004935774343) (lf 14966972615) (lf 17114816731) (lf 127004935774343))) (node (node (lf 13221666949) (lf 1466419) (lf 4501428942933745877018) (lf 3178821)) (node (lf 14161207443) (lf 16845889723) (lf 123709555343520) (lf 126455917625396)) (node (lf 999903581619536014) (lf 127008023109831) (lf 8523735087) (lf 999903581619536014)) (node (lf 101716168335525) (lf 6510223377) (lf 69827243532351) (lf 101716168335525))) (node (node (lf 13355901063) (lf 3557179412) (lf 68725987057693) (lf 3293533)) (node (lf 117110136283283) (lf 8523341883) (lf 1062977070778040516) (lf 138552693194836)) (node (lf 55528894341157) (lf 1794253) (lf 7382630448) (lf 55528894341157)) (node (lf 3288703013) (lf 14430134419) (lf 3195139) (lf 3288703013))) (node (node (lf 95117487743109) (lf 34638307581975) (lf 12913288357932669026382) (lf 3309935)) (node (lf 14429642887) (lf 507936) (lf 1071984270166999238) (lf 139654620758136)) (node (lf 1368103) (lf 15906480269) (lf 2039929) (lf 1368103)) (node (lf 4228243495) (lf 118761551593620) (lf 3326229) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 3288703017) (lf 136904298930391) (lf 3260711)) (node (lf 7674638256168252850312) (lf 136901614280873) (lf 53332690051105) (lf 92369446043676)) (node (lf 12819112087) (lf 1630279) (lf 13429788191944442740780) (lf 12819112087)) (node (lf 127005875298439) (lf 16040714383) (lf 68727664902236) (lf 127005875298439))) (node (node (lf 1543577607) (lf 3959873587) (lf 1126021967331868826) (lf 3227975)) (node (lf 1220629) (lf 103916399665309) (lf 15504023779) (lf 117659958689846)) (node (lf 6509830161) (lf 117661570228358) (lf 140203773452495) (lf 6509830161)) (node (lf 8560118005452542083208) (lf 114912791199888) (lf 69827176415294) (lf 8560118005452542083208))) (node (node (lf 1140924423) (lf 103916265447589) (lf 68725718491165) (lf 3293535)) (node (lf 117110136283269) (lf 69823216705591) (lf 1062977070777794724) (lf 126458199326806)) (node (lf 10773348927599370608644) (lf 5436448837) (lf 1007667) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 51132995510293) (lf 3260675) (lf 12685025453))) (node (node (lf 95118293049477) (lf 34088551759894) (lf 15101321435) (lf 3219847)) (node (lf 1270064576834273307) (lf 1613893) (lf 1071983720075411622) (lf 1270064576834273307)) (node (lf 30239321546759) (lf 6376005711) (lf 16711876792) (lf 30239321546759)) (node (lf 7449600047) (lf 51682885648406) (lf 3293463) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 401449) (lf 136354476007638) (lf 3195179)) (node (lf 1812111379) (lf 4228341811) (lf 53332622934048) (lf 126454307012636)) (node (lf 14966546583) (lf 6912925767) (lf 139104127393965) (lf 14966546583)) (node (lf 1384489) (lf 6510223439) (lf 139105067180221) (lf 1384489))) (node (node (lf 4764917767) (lf 12550840499) (lf 68725718605909) (lf 3162443)) (node (lf 29139004465157) (lf 139100905971885) (lf 59380406698052) (lf 136351656640566)) (node (lf 15100813457) (lf 5436399625) (lf 131407076245678) (lf 15100813457)) (node (lf 483373) (lf 5704933395) (lf 140203773386943) (lf 483373))) (node (node (lf 9740061023700435124228) (lf 846777897163571364) (lf 53332690034775) (lf 3228003)) (node (lf 47832446984211) (lf 140200551866551) (lf 60480052543526) (lf 139653010145376)) (node (lf 99517145063557) (lf 7315497029) (lf 67076786634802) (lf 99517145063557)) (node (lf 15906218149) (lf 50583239688212) (lf 3350935) (lf 15906218149))) (node (node (lf 113809185431687) (lf 105015777091735) (lf 140202833862863) (lf 1277980)) (node (lf 120407060603027) (lf 5704818693) (lf 136904835899561) (lf 120407060603027)) (node (lf 56628540137479) (lf 5302181903) (lf 8389615707) (lf 56628540137479)) (node (lf 16040468655) (lf 122610110881991) (lf 3211553) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfd2379c31f07e9 0x99a37ac32508c6 0x1bde0688165057a 0x99a37cc23d0511) (w 0x16da37dc0d102be 0xeec1fb46fd8afa 0x165c2aa83d88dff 0x142417e84c48e03)) (q (w 0x1c162aa85b68e07 0x9d2383c48b0811 0x9c2384c4e10ab6 0x5540e182d902e2) (w 0x17342ea86070c42 0x1c2e00385cb0ba6 0x16d2386c56909e1 0x564290470f8a4e))) (q (q (w 0xf8c1b5826502c2 0x158c2e047118ad6 0x1c562ab82728e27 0x1c5e240847706a5) (w 0x3a38cc55d07ed 0x158c1f4471b819a 0x9ca38fc5a10e3b 0x16242d047218462)) (q (w 0x1c961dd83da8e47 0x1c9e07c80cb0219 0x137230bc66d0c2d 0xeec1fa47298966) (w 0x1cb633b86408e57 0x1692397c5890b49 0x72a398c589057e 0xb9c146473385d2)))) (q (q (q (w 0x1cde2ac84c28e6b 0x102a39cc2e70511 0x15542d9473b88fa 0x168a39fc3f50e7b) (w 0x8f439c47418b12 0x1d1616985b68e87 0x17e23a3c18f00a5 0x17cc07145f98cee)) (q (w 0x1d2e0ac81ca8e93 0x7c60fa81f104e1 0x103a0fac23104a1 0x176c2fb474d891e) (w 0x189432c86468bb7 0x9822fbc1c30696 0x33c007474f8482 0xdfc1c1873e8ea3))) (q (q (w 0x70c2ef862686ff 0x189e1e383e88707 0x169239fc55b0985 0x16340e547538582) (w 0x1d5e0ea81ca8eab 0x9823acc18d09e9 0x61c146475b8582 0x1d7e16f81ca8ebb)) (q (w 0x1a4a3b0c5090d19 0xa5c2ba4763888e 0x1d9e1dd83dc8ecb 0xa2a3b4c5830b6d) (w 0x15741ee476b8ad6 0x189631281c28edb 0x3fe1e880ff086d 0x1d421e8c23d0eb5))))) (q (q (q (q (w 0x534129475181ae 0x1dbe09882f48eb7 0x1a123b8c57d0b35 0x166a3b9c6830526) (w 0xb4c13847758af6 0x1de60a6824c8eef 0x93a3bdc21f034d 0x11941fa477d8aba)) (q (w 0x1e061d484a08eff 0x2ac007478388ca 0xd2c396866a8f0b 0x1e1e16582708cd7) (w 0x4d417a47898b92 0x1ddc2ab87448f17 0x13a42b9478d88ca 0x87c3b7812e8f1f))) (q (q (w 0xa0414a827d0d02 0x1e460b7878d0d0a 0x1a0c3c9c23104e1 0x1a140cc82970f2b) (w 0x171c165827d0402 0x1e460b787910d2a 0x19f23cbc5890b81 0x19cc2e9479980ba)) (q (w 0x1e7600386210f37 0x133c26981df0a45 0x1e8615f81ca8f3f 0x1e823d1c5070aa1) (w 0xc5c1a147a18572 0x1c3cd86428f4b 0x17443a4479b8696 0x12722e8c0070b9e)))) (q (q (q (w 0x113c25147498896 0x1ea612f86828f4f 0x3a3d5c5090aa1 0x8c412647ad81ce) (w 0x1ec633986428f5f 0x1ece25f85530b31 0x98a3dac5530981 0x87c2a847b7847a)) (q (w 0xe3c3c885748f73 0x105434483370726 0x13b427480510f1e 0x1e4617e83d88f1f) (w 0x3f421b47bb8d1a 0x1efe28c84d08f7b 0x9d23e0c2d30f25 0x156c13847c38462))) (q (q (w 0xaec16181ca8f8b 0x112409a84a28577 0x53426147c78752 0x17762ef85dc8f93) (w 0x12fa2efc2410169 0x1f361ec87cb8ab2 0x98416e81db0395 0x1f3e11e86f904c6)) (q (w 0x1f4606880cb001d 0x166a3e9c2430ad9 0x1f5e34387d5888e 0x1d3a3ecc57d0fa9) (w 0x32c1e8474f8196 0x1f7612181ca8fb7 0x165a3efc0d107a1 0xea424e47e18afa)))))) (q (q (q (q (q (w 0x1f960b787c08fc7 0xf6a3f3c58b0ad9 0x72a3f4c4490186 0x162c2c683530a3e) (w 0x1fae15d85a90b4a 0x124c3f6c41b0ae5 0x1fbe3c783f109d2 0xb4c3f8c21f05d9)) (q (w 0x1fd62ab82708fe7 0xa5c3fbc7f30d01 0x13a42ba86830ee6 0xbd23fcc6950fca) (w 0x1ff634087fb843e 0x3ec2c947ff831a 0x19fc09587eb01fa 0x15b43ff8131026a))) (q (q (w 0x1a140c9827d04f6 0xff420183ff0ff2 0x13ac27485730aea 0xff63f78689065e) (w 0x1702201c5550b35 0x124c20d83ff0eea 0x1e3c34383fd088e 0x13ae274857309da)) (q (w 0x1a223f5c2970d05 0x17041ff845d0e56 0x1fbe18b85890ae6 0xff43f784eb0d25) (w 0x13b4274878f0d0e 0x13ae28486ba87fb 0x15ca3c7c3a90945 0x15ca3f7c5c707fe)))) (q (q (q (w 0xe3c19b47f9882a 0x72a400c5c70fff 0x87c0d548038b22 0x201e1d48346900b) (w 0x1662404c5110b31 0x121c205480b8a8a 0x203e17e83de901b 0x174e2ea85d3000d)) (q (w 0x19c22eac0fb0255 0xbf435d48118706 0x20561af85969027 0x64c3eec7dd0511) (w 0x206611e825e902f 0x70a40dc1890395 0x59c40c479d8f3a 0x207e14987b6903b))) (q (q (w 0x70a410c3a90685 0x190c1a546218c42 0xaf415b81ca8c87 0x208e20183d8856f) (w 0x1ef2412c2fd0685 0x1342413c58f0912 0x11241ef48298a3a 0x20b601682609057)) (q (w 0x91a417c1db04c1 0xa4c40c40b18162 0x20c607d82b4848f 0x1342419c2930df1) (w 0xbdc1ee48358a36 0x20e62ab85b6906f 0x11141ec483b8eee 0x17342e58006907b))))) (q (q (q (q (w 0x1736224849e8b97 0x172241fc0dd07f5 0x3f41a9484185ce 0x21162c485c29087) (w 0x134a423c0b707d1 0xaac16448498622 0x3e4088484b83c2 0x213e0398094909b)) (q (w 0x93c428c5570b35 0x2156117828890a7 0x15b242bc31107dd 0x2d242cc3cb048a) (w 0x2176066885b81f2 0x172242fc3cb048a 0x1fe419b486185c2 0x219607e811090c7))) (q (q (w 0x93a433c3bb0fd1 0xf1c20548698186 0xacc158856c90d7 0x101e20387fe8567) (w 0x1cb61a5872d0ca5 0xaa416347ff88e2 0x21862c88860858f 0xbc2045c2030115)) (q (w 0x76c16442f18446 0x11942be874490db 0x1fbe3f7880090df 0x200602881990402) (w 0x171c16587950d09 0x1440b78337071e 0x13b427488010eca 0x200620b85728f2b)))) (q (q (q (w 0xff427487950d16 0x1e5413e87ee8f2b 0x15d427684e900a2 0xa4c2ba479589d2) (w 0x1e563ca86948fdf 0x4bc09583931085 0xbdc1f747178e2e 0x21ce1e383ea90e3)) (q (w 0x21d6128855b0981 0x30c43bc4550e49 0x21ee20a857890f3 0xfe443ec55909b9) (w 0x220620b857690ff 0x168c2b281d504bd 0x20404b488383b2 0x221e29385b2910b))) (q (q (w 0x15da444c45507b5 0x12dc279488b8832 0x452447c4f9111b 0x14e40e5489180e6) (w 0x225623c84089127 0x20b611e882d048d 0x225e07583cf0819 0x226617e873707b9)) (q (w 0x137a44dc4830b89 0x11542cd489d8966 0x97a450c57d113f 0x228e0e3823f02da) (w 0x229602780510515 0x452453c3910a81 0x14cc2fb48a983ba 0x156427045338a62))))))) (q (q (q (q (q (q (w 0x22b625b84f09157 0x1dac14482010339 0x149c44e48af8ad6 0x22ce2a984dc9163) (w 0x166245ac57d0b65 0xc5c27b48b78a12 0x131245dc5251173 0x13a414548bd8a12)) (q (w 0xa9c43648bf881a 0xd22436c26304c2 0x64c14348c1875a 0x231645583f89187) (w 0x21aa463c31f07f5 0x8c133486b8826 0x3ec08848c98042 0xa1402681989197))) (q (q (w 0xc7c1fc41998402 0x1d5e0fe8756850b 0x22d2466c04709e5 0x15a412f48cf8a4e) (w 0x234e2b4826291a3 0xd222eec5dd000d 0x65c14548d580ba 0x236618f84e291af)) (q (w 0x1d7a46dc081025d 0x724164475f85ca 0x237e0b4826291bb 0x170c470c205050d) (w 0xa2a471c58905ca 0x239611e86f90402 0x98a473c58d0396 0xb2c146482f905e)))) (q (q (q (w 0x149c2a648e982de 0x23b629285c891d7 0x4ba477c2cb050d 0x23c6171828d0406) (w 0x1382479c3ad0aa1 0x1f3a47ac31f0966 0x149c46c47cf91ca 0x8f447187a091ef)) (q (w 0x114024808e91c7 0x3400480da91f3 0x23f6026828691f7 0x222247fc3ad0cf9) (w 0x131c2d049018186 0x24162be85b49207 0x1ec61a587b10c61 0x241e2d0856109a9))) (q (q (w 0x200c0e582e10b89 0x1b8e17e86e29213 0x2c2045c0490115 0x167c42540b18562) (w 0x20b6149882c8563 0x1c5a425c2bf1105 0x11ac1bf4717827a 0x17662ec800686ff)) (q (w 0x1a2e7c5cf000d 0x18740e140078bae 0x187630f81c28baf 0x8ea0e1c6230385) (w 0x18fc1a5423b8c52 0x188e320834a8c3f 0xd2a314c6450695 0x19241a5463f8c8e))))) (q (q (q (q (w 0xf1632583c48697 0x12d2320c65f0969 0x198425a46458cc6 0x12d632e84b48c8f) (w 0x161a324c67b0b0d 0x19d42f845878cf2 0x175e33a85d68be3 0x12d230fc6750c3d)) (q (w 0x19dc30444b58cea 0x173e33b85ce8c13 0x188a30ec6770c39 0x19cc2f446238cee) (w 0x182e339860a8bd3 0x18c230ac6730c29 0x19cc31b46318ce6 0x190633986408c6f))) (q (q (w 0x18e2306c66d0c19 0x19b400346398cda 0x70e33681c2800f 0x1792314c66d0c51) (w 0x19642f645e58cb2 0x180e32c86028bdb 0x18ea319c6590c65 0x1964327463b8cb2)) (q (w 0x193e32c86568c97 0x18fa2ecc6590bb1 0x19641e2463f8cb2 0x18463168610878b) (w 0x186a2fdc62d0bf5 0x18b42f7461b8c5a 0x181631686048bdf 0x21d2316c8170519)))) (q (q (q (w 0x141c26a4657829a 0x1cfc12646598b3a 0x8cc3ce465d829a 0x93c0a5865f846a) (w 0x8c0b6466184a6 0x13ca331c263105e 0x7842d2466d831a 0x158c33ac5210ce7)) (q (w 0x1c7c1f483ef06d6 0x20bc16482608cef 0x93a33cc5650b22 0x1d7c144467b8462) (w 0x1abe18f86ae902f 0xfec1e183210ba5 0x57c131487587ee 0x3a485c23d1107))) (q (q (w 0x1682486c76b0316 0xf9c1b586758cea 0x244617b83ec921f 0x244e45b85570ef1) (w 0x245607988f90515 0x15ec27b85250b69 0x16143a249178ac2 0x246e016825e9233)) (q (w 0x1e6a451c8a3047e 0xd2248ec3bf077a 0x514261491f8752 0xf6405b855904ce) (w 0x1db4127492187be 0x16940ec87549247 0x10542bb47558b52 0x5d40bd879c924b)))))) (q (q (q (q (q (w 0x24a62c485c4924f 0x5b2495c5250a99 0x97c130802d03be 0x97e2d485a50aca) (w 0x982496c16f034d 0x1da2451c23f1146 0xe941a5492f88c2 0x15942d34931873e)) (q (w 0x24d62b1840c9267 0x20c249bc1791139 0x9bc0d54939847e 0x121c1e687bc9277) (w 0x3a405a493d8b16 0x32c07c8241079e 0x18fc3338516927f 0x250611c82728ccf))) (q (q (w 0xf624a1c0b707b9 0x118424f49458872 0x25262428352928f 0x252e292848f0b91) (w 0x251a4a6c58d0b49 0x7540b64947887a 0x253e1b6807a83ab 0x16da4a8c0310629)) (q (w 0xdac4a8495388ba 0x25560bc84e092a3 0x13724abc0d507d1 0x9d24acc4b30a4e) (w 0x141c2a5495b82ee 0x257e039808e92bb 0xe94251496180fa 0x25962be88b692c7)))) (q (q (q (w 0xfb41b6802b0629 0x166a4b3c0d5022a 0x3bc00749698b02 0x7b42da496b81d2) (w 0x7b42dc496d83d6 0x8f414d496f83d6 0x25b24b8c26704ca 0x1fd60f581e90fea)) (q (w 0x3a4b9c2e71251 0x25de079897581d6 0x25e60f581e904ed 0x22724bdc03f09c1) (w 0x137244ec1ed03d2 0x25ea4bec37b0702 0x123c2e2497b807a 0x26062c482e712ff))) (q (q (w 0x12fa4c1c48f0de1 0xd8426249858966 0x15942d2498786ba 0x16142db498984ca) (w 0xd8425f498b859e 0x263e259897a931b 0x16824c8c3c707d9 0x14542cc49938a0e)) (q (w 0x265e16782ee932b 0x3a4ccc48f0d85 0x17e407a499b8062 0x14543da899481eb) (w 0x17e600c81a88a2b 0xa3a4cec1d10b39 0x3541f6499f832e 0xb2c2db49a1878e))))) (q (q (q (q (w 0x2696078828e9347 0x13124d3c45d081d 0xd6c3e649a9828a 0xc5c4d349ab86ae) (w 0x26b62c285b4934f 0x26be1ab835b0e01 0x6662e481990821 0x26c610782150c49)) (q (w 0x171216dc62b05b5 0xf1c208462b8ebe 0x26d61de83d89367 0x16ca4dbc58d0b4d) (w 0xc5c20749b98a4a 0x1e5c10389089377 0x20b40b649bd9252 0xf620b6c2931032))) (q (q (w 0x52426247378e6e 0x5ce0b981aa937f 0x27062e0856109dd 0x270e23384610c7d) (w 0x271623384610c85 0x1b424a2c3bd1289 0x10541f449c7891e 0x3c439c49c9878e)) (q (w 0x27360b7828a9397 0xed24e7c5350a99 0xe9c25149d1870e 0x274e2b28262874f) (w 0x275606e83170821 0x275e208856709e5 0x14fa48dc91b04c1 0x24a43cb89d9840e)))) (q (q (q (w 0x27761e7800e93b7 0x2524efc0750229 0xba42e149e18102 0xa4c471816c93c7) (w 0x279617188c282db 0x279e06a82b704c1 0x91a4f4c07d011d 0x238c0b685a303be)) (q (w 0x12820b6c2930b12 0x27ae1cd834306f6 0xc524f6c89d05e5 0x12cc4be49ef86d6) (w 0x27ce4be84a093e3 0x27d6168817d04e1 0x13724fbc17f04e9 0x27cc4fcc37906ea))) (q (q (w 0x25c00f809493e7 0x86610c82f493f7 0x54a4fec4850811 0x1e5427849ff83a6) (w 0x28062d584ef0f2b 0x101a501c3910671 0xeac2504407809e 0x25c00f807a940b)) (q (w 0x4d42e6401f812a 0x281e06e828c80f7 0xd12504c5270a95 0x1144664a0b85fa) (w 0x2836284859c919b 0x1542507c507097d 0xe3c19c4a11875e 0xc6c26e4a138816)))))))) (q (q (q (q (q (q (q (w 0x149c2dc4a158a52 0x22ae45586f2942f 0xff627783fd09e1 0x133a50cc4b709a1) (w 0x141c50dc4f9096e 0x2040fd808e943b 0x238610388e0943f 0x39c510c0ed001d)) (q (w 0x28961e3840c9447 0x23f611e88fd1065 0xa32026c04d0339 0x12dc1fe4a2782de) (w 0x13e42ba4a2989f2 0x28b629685b29457 0xc641bfc37f0709 0xbf426143858a5a))) (q (q (w 0x189a518c4b3145f 0xaf440e46278826 0x28ce06888de903b 0xa2a51ac0f31449) (w 0x1f2c1ee4a3781da 0x130625984c08f97 0x46608c811f021d 0xbd208fc44b0f1d)) (q (w 0x10a41ed4a39933a 0x12dc2b64429884a 0xf9c01783e89477 0x984120899a947b) (w 0x16d251fc3ed04ce 0x1494514480b9016 0x290e104812e9483 0xe340974a458b8e)))) (q (q (q (w 0x29260ef816a948f 0x171a525c4cd07d9 0x12442e34a4d8906 0x29462c48752949f) (w 0x294e2c482e91135 0x103252ac3b10959 0x102a1c7c40b071e 0x105c39d4a57882a)) (q (w 0x296e29284dc94b3 0x15ca52ec2d30b69 0x4fc2564a5f89f2 0x1024027840a94c3) (w 0x3bc198840e94c7 0xf1c20a8a628663 0x299e077841094cb 0x9ca534c13d0951))) (q (q (w 0x29b61188a6b85a6 0x15ca537c5611401 0x1c7e38f83ef098e 0x29c62e089d90b89) (w 0x4023c6c1790f19 0x298a539c58d086a 0xf2c1f44a758ac6 0x29e60f1852294ef)) (q (w 0xbb253dc4b709a5 0xe2c2e34a7d85a6 0x158c2d04a7f8712 0xd941b38a8187ce) (w 0x2a1609e84a69507 0x2982543c57d0abd 0xeb42a74a618906 0x7842914a898446))))) (q (q (q (q (w 0x2a361e68a629517 0x153a547c4fd0af1 0x2a4e2928a91843e 0x102254ac13505dd) (w 0x58450c4a978672 0x2a6e22383d89533 0x102a406c3cd1019 0xb9c1474a9d879a)) (q (w 0x2a8616582ec953f 0xa2a4c9c993097d 0x8341764aa3831a 0x2a9e117824e954b) (w 0x1eda554c29104c1 0x134a555c29102c2 0xb8449c4aad87ca 0x24e60e58803056e))) (q (q (w 0x103c205833513b9 0xcd403e874693bb 0xb3404e879c8e8f 0x2abe13889f504ea) (w 0xfe2558c1ff0a81 0x10941a54ab38776 0xb642fb4ab586c2 0x10642b94ab785ae)) (q (w 0x2aee018816a9573 0x137427081f30301 0x2afe25b866c957b 0xd0a560c509097d) (w 0x143c1d1859706ba 0x72c15d89b69587 0x2f406285dc936f 0x1624174897e958b)))) (q (q (q (w 0x2b1e223882292ff 0x2b261e580cf0bbd 0x72a565c75f1089 0x16942d081e1054e) (w 0x642ee8ab4959b 0x9342cd824f0b32 0x197e32f824e959f 0x12724fec3cd13f9)) (q (w 0x742e84ad18676 0x93c1298231046a 0x147426a4ad387ae 0x2afe27d8abe95ab) (w 0x182c070895b02a9 0x2b5e31286210bb2 0x14fa56cc1d30b39 0x93256dc209072e))) (q (q (w 0x1041fc4ad995b2 0xa1256ec0e104ea 0x35c4414adf8776 0x172422e83f69107) (w 0x22b60c988ac95c3 0x98a39ec73d07ed 0x5a41894ae38ad6 0x2b9e0b3883495cb)) (q (w 0xbd214dc19f0535 0x1d1a574c223026e 0xd7c1a1474780c2 0x2bb61d4854e95d7) (w 0x1042577c36b0625 0x2bce2e48af18ac6 0x1c9257ac5630815 0xeac2514af7888e)))))) (q (q (q (q (q (w 0x2bee1c8833695f3 0x2bfe3368afd89e2 0x1482580c2950af1 0x258a290c36f03c6) (w 0x158c1f64963888a 0x2c1605b88709607 0x12ba583c4830951 0xd642a843898712)) (q (w 0x90c4184b0986c2 0xfec45d873c9063 0xa3414380dd0ad2 0x15ec2e2473d88ca) (w 0x29e61b78a789617 0x295a47ec29311f9 0xa444854a57878e 0x1d1e0778746961b))) (q (q (w 0x145233cc5890cf1 0x11ac1c24515839e 0x19c0048068870b 0x8ac0e2822c80cf) (w 0x8ae1ac89aa80d3 0xe12116c451135d 0x11141a54385873a 0x12cc3e449ab8872)) (q (w 0x26242b18a4a935f 0x35416085a50b52 0x158c4a883ec9497 0xb043a989890b52) (w 0x148408a495181aa 0x942587c5a90a43 0xeec3c84b1182a2 0x2c5614a85749627)))) (q (q (q (w 0x15b258bc58b0ea5 0xdac2d44b198972 0x2c7614985769637 0x2c7e1ee8ac51355) (w 0x10742544b218f22 0x1f163e284de9647 0x1372592c1ed03d6 0x2ca62598b27863e)) (q (w 0xd0c595c3b91221 0x16242b64b2d87ea 0x188c329846e965f 0xbec28584be9663) (w 0xf342084b338ab2 0x37c11c8274966b 0x114440a83d8966f 0x2cee0f985349673))) (q (q (w 0x2cf62e585e7018d 0xc643958377068d 0x2cfe0e781568e57 0x17225a0c53909e9) (w 0x1ed445b4b438a72 0x224e44984f68f6b 0x12721c4c3890951 0x38459e4b45888e)) (q (w 0x11ec2084b4781be 0x7a40f9854e9693 0x2d362aa8a2c9697 0x199a5a7c41307cd) (w 0x2d462a5854f03a2 0x392554c23d1551 0x2d4e1398271007a 0x2d562c184690b65))))) (q (q (q (q (w 0x16d25abc13f0251 0x11ac2fb47158e2a 0xec41a94b5988d2 0x146c2d04b5b8766) (w 0x159c1f64b5d8cea 0x12841ac849e96bf 0x2d8e1cd85f696c3 0x1a22580c4ff1601)) (q (w 0x60a5b2c691082a 0x13825b3c5d90c32 0x2d943434b698646 0x13ec2784b6b8ade) (w 0xd2a5b6c4b7031a 0x17643074b6f958a 0x6025b9c15516e3 0x26c25bac6210c2a))) (q (q (w 0x2dde17782f5059a 0xe6c5bcc3190685 0xf3c075840a96f7 0x2dfe2b285a096fb) (w 0x78e0f181e10229 0x2e0605984330201 0x934127801916e5 0xc84562864496e7)) (q (w 0x7241624b83863e 0x70c16d4b85838a 0x2e1e0a7824c85b7 0x13ca5c4c2911031) (w 0x2cf25c5c18f066a 0x117c3214b8d813a 0x1d7c2e44b8f88c6 0x2e4e17c879a9723)))) (q (q (q (w 0x21dc1ec80c10176 0x2e5619083190776 0xfb2441c2911105 0x5343814b9781ae) (w 0x22e60b788b89733 0x7d25cdc047066d 0x229427b4b9d816e 0x299e19a8a66973f)) (q (w 0x1c3a5d0c1790f25 0x26ec2714ba38afa 0x2e9628885f69377 0x6aa5d3c55b164d) (w 0x1341444ba982f2 0xc7c1a1404d850e 0xa3c18b883e9757 0x15325d6c4f7107f))) (q (q (w 0x2aec2674baf8a12 0x16bc2af4abb89a2 0x2ec606f83f68b5f 0xcda5d9c5d107f1) (w 0xf1c5a74bb5882e 0x2ede1e38a3c969f 0x2c9a5dcc76b0815 0xa1a5ddc70f0aa6)) (q (w 0x640a94bbd847a 0x2f062938aec977f 0x26ba31ec5dd0c79 0xc7c4554bc385fa) (w 0xcac07088c49157 0x2f1e3058620978b 0x2f262bf843f0b2d 0x29325e5c2e71135))))))) (q (q (q (q (q (q (w 0x2f42e84bcd8596 0x281e1658a06979f 0x17da5e8c1450499 0x15f42cc4bd38a56) (w 0x2f5e1698ba297ab 0x2f663798559164d 0x2f6e1d484650939 0x2f76286850b0bed)) (q (w 0xf725efc04b0671 0x51426a4be185fa 0x130c4ff84be97c7 0x2f96119824c93ff) (w 0x2f9e23385310b65 0xc7c1e0846907e9 0x914073885c97d3 0xb3c4d6485d8796))) (q (q (w 0x18840bb85d297d7 0x2fbe2c0859897db 0x18825f8c4bd0499 0xa4437c4bf38a5e) (w 0x2fde027833697eb 0x2fe625982fd1581 0x152a5fdc21b05d9 0x2ffe2a78bfd83a2)) (q (w 0x184a07bc2a101ed 0xb2c17742a18c3a 0x165c1ac854a9803 0xa840c14c038a1e) (w 0x3016078886a8543 0x301e16a82cf0c49 0x2ce2604c8b30e1d 0x2c1894b398776)))) (q (q (q (w 0x30361be834a9817 0x137a42bc0d310ad 0x149c4438c0f8aa6 0x2d8e21d8b629823) (w 0x17da455c1791155 0x112c1d34c1388be 0x305616685f6874f 0x188260bc0e10ba5)) (q (w 0x6843c94c19859a 0x5fc5e24c1b85da 0x7bc0fb84de978b 0x2d4c00385f4983b) (w 0x307e122885a800f 0x2482610c14d0f5d 0x15743f4492185fa 0x3142e947e990d2))) (q (q (w 0xe041bb854e9847 0x309e01f8b8c984b 0x30a61dd86ff07ea 0x1534115850d16b1) (w 0xb3c16a85b10a9e 0x30b624189729857 0x1772617c37b07f1 0x10944da4c3181c2)) (q (w 0x6ac01b8ab29867 0x672559c17b0656 0x30d609780490406 0x2636181898d07b1) (w 0x116a61bc4270abd 0x2f8261cc6290c9a 0x15fc2cd4c3b8776 0x8ea61fc43f187b))))) (q (q (q (q (w 0x7a40c2429f853e 0x6a2620c1a9035a 0x6fc11d4c438082 0x6f40c24c4582ae) (w 0x310459f81570356 0x311e1af83d8837b 0x31262c284db0b69 0x6f22c3c5870abd)) (q (w 0x173c2ec86130c1e 0x313617c834a9897 0x313e0d48b3f0355 0x2c8a628c2230aa1) (w 0x2ce41a54c53827a 0x3156234846b0afa 0x303262bc14f04a5 0x301c2db85b9084e))) (q (q (w 0x29443494c0d8bb2 0x316634a8a518cfe 0x30b43424c5b8d06 0x211262fc0df18bb) (w 0x1a3c422c53905d2 0x317c2ee834b064a 0xfd401f872f0f42 0x18540de4c5f8776)) (q (w 0x318630f86430c0e 0x313a631c47506a5 0x6f2136c55f04da 0x12d432286070c36) (w 0x157c2138c60896b 0x318662580a7096a 0x1914307842704d9 0x37c2ee85d90696)))) (q (q (q (w 0xc6419e831f18c2 0x9b601f835d0776 0x9b2630c5db01c5 0xeec1fa86ff05fe) (w 0x7410f81ac84db 0xc643cd4c65802e 0x9b41ee4c6785fe 0x9b661d83bb07b6)) (q (w 0x285a606c5dd1819 0x13ca474cc1111d2 0x268c1444c69832e 0x141c4d44c6b8af6) (w 0x1e6a4c4c5a91312 0x26a6060844108a6 0x6b22fcc0130bf1 0x87c636c0130032))) (q (q (w 0x26a4638cc2918df 0xb4c2dc837d18e7 0xeec1fa803f013a 0x31844d84c758dfe) (w 0xfc04e8c6d18c3 0x2744c58c750ba2 0xeec1fa803f04da 0x165462d4c758dfe)) (q (w 0x31e606085d098ef 0x11043458c5f0d29 0x1a4c37f80c108a6 0x9b463a8c7108aa) (w 0x31d63a9867e98bf 0xdf42a54c7b8b12 0x92462f4c7d86ea 0x31fe01f85d098bf)))))) (q (q (q (q (q (w 0x26c41764c8187ea 0x1764640898b05a6 0x317c1ec801b013a 0x1bfc1dd83f5007e) (w 0x1da262fc24904da 0xbe46278c6704de 0xfc2ec860f05fa 0x320e37f83bb07ea)) (q (w 0x94a642c14704a5 0x1dc0074c87803a 0x2f3e0628bce9913 0x32141ae8c871819) (w 0x160c1a54c0d87ba 0x321e2dc85b706fa 0x1c2c63382d70ed1 0x37c0fa814d028e))) (q (q (w 0x1bfc1fa803f0462 0xeec1ed83dd06ba 0x6c17e8c4a8ed3 0xfd419e8c829897) (w 0x52c3b44c838776 0xeec640476983ea 0x14bc2dc4c818dfe 0x8c40a3870a9917)) (q (w 0x317c341470b829a 0x323611a824e98bf 0x3032640c14b1902 0xfc6408251046a) (w 0xeec1ed86ff07ea 0x320601f8bce981b 0x1bfc1dd83f5181a 0x323e03e8052981b)))) (q (q (q (w 0x31448c870b0499 0x303411880df0ed2 0x1bfc1fa803f18be 0x27463c4c5f8776) (w 0x185c37a8c4098f3 0x38c2f985f50c46 0x641ec8945088a 0x31e461480130036)) (q (w 0x2741dd83f5007e 0x320c1ec46f58dfe 0xfd401f8b8d0892 0x1bd437f809d0776) (w 0x161410b838298f3 0x9bc22285b7190e 0x31b40d483d912de 0x31e4009801b0032))) (q (q (w 0xfd437f826d0dea 0x2f6a37acc5f0776 0x2b141698c87088a 0xfc37a8c0d0ed2) (w 0x317c37f83bb07ea 0x1b6c61686e48deb 0xfc0a585d08ed3 0x5c63081ac92df)) (q (w 0x25bc128823318fe 0xeec1fa83dd007e 0x18fc323496f8dfe 0x161a606c319063e) (w 0x161e18c8c0d0c7e 0x25ba62fc6470abd 0x18824b7c26d191a 0x145a630c2170422))))) (q (q (q (q (w 0x10fc3214c7986c2 0xcf46254c8388a2 0x32044b74c4b863e 0x321e37f83bb07ea) (w 0xc646258c7307b1 0x2742e84c738776 0x25bc04e8c729923 0x1bfc1dd83f5007e)) (q (w 0x191c61b496f990e 0xf740a6835d18ce 0xeec11881f507b6 0x68c1a44c37863e) (w 0x116c16683590f26 0x2e0c2af84270c92 0x194411883bb029a 0x5e4557442787ae))) (q (q (w 0x3140a581f4955f 0x2e0c2ec8c369707 0xbb419e893a986f 0xeec213821f07b2) (w 0x30dc0618b830bba 0xd2a213c0df01c2 0x30fc641859d188e 0x17741dd87af084e)) (q (w 0x37c0708b830ba6 0x68c3c944278632 0x24ee62683d88347 0xbb415182d10c41) (w 0x4e4323821d0abe 0x1ebc0a38b77155e 0x1672151c6010462 0x26a43c84c3786be)))) (q (q (q (w 0x313c13782ec988f 0x183c4d483d9067a 0x30a418c821f0bb2 0xfd437a842704da) (w 0x25bc37f80df01c2 0x30fc5ca4c738776 0xeec18c8c46972b 0x9b406f80e11852)) (q (w 0x1bfc1dd83f5084e 0x31bc63986f512de 0x1bfc1fa842704da 0x109e1dd896f0dea) (w 0xfc19d8ad30939 0xf6237ac3bb07ea 0x1bfc01f86f5163e 0x1bd61dd83f50632))) (q (q (w 0xf624b7c03f15a5 0x32346334ad195a2 0x11144d58ac507ba 0x2b4e18c83bb0872) (w 0x31c237ac6f5084d 0x1bd413684270892 0x6c09a8c28963f 0x30a61dd83d9093e)) (q (w 0xf641fa801b184d 0x30a2613c3bb0dfe 0x109c37a826d163e 0x109e11989b084db) (w 0xd1a37ac0490339 0xc846334b1f806e 0x25cc35c4c4785f2 0x310e01d8c4298e3))))))))) (q (q (q (q (q (q (q (q (w 0x6a2639c2fd0cb9 0x310c1fc803d006e 0x21a421382ec9887 0x18a4603864d08b6) (w 0x87409c44278c7e 0x51c60382ed05de 0x1a2c629867e8c53 0x11741f883d50ade)) (q (w 0x1254213846e8c9b 0x199c31185510ca6 0xf742148c8506ba 0x109e10f8c2507b6) (w 0x30e2643c35f0aa1 0x317434a4b099612 0x317463886de98bb 0x109458446df88ba))) (q (q (w 0x1b7c3494b09984a 0x24c4643834a8dbf 0x15441af866698e3 0x310c0a382f50932) (w 0x87c6128c71158a 0x31c622f83bb084e 0x31c41ec849705e9 0xbb2638c3bb043e)) (q (w 0x321e10f8a910b62 0x181456286291885 0x321c1ab834b0c7e 0x2c2436f83d908d2) (w 0x309421380c318e2 0x109e13683bb043e 0x177236fc059068d 0x9441838ab5046a)))) (q (q (q (w 0x5341ed83dd0cae 0x2ece1bd8bb28caf 0x94432b8307046a 0x195e0a683bb07ba) (w 0x261c2128b8f08b5 0x174c32882fd07b2 0x30c06280bd158a 0x109c0a68c430cae)) (q (w 0x2a2213c26d0776 0x37c1fc40a981be 0xb340d1834688b7 0x11bc324837b06ee) (w 0x157c314842b0cb6 0x1ebc0a38aaf0c8a 0x17f42ec8ac50186 0x2b7433d80bd0b96))) (q (q (w 0x9b45c183bb0462 0xbe41ec41a3884e 0x2e3c56284631356 0x2e0c33d80bd0ba6) (w 0x68c1dd823115ba 0x109c610842704da 0x109e612834a8347 0x321433085dd041e)) (q (w 0x93c11a82530296 0x1644d881728c53 0x2a420b9c63f0bee 0x5cc324c3770702) (w 0x93c119862902e7 0xf6c2148451190a 0x2ecc64146298776 0x3141dd8c430ba6))))) (q (q (q (q (w 0xd7c2134651817a 0x25a44d88c3f0b3a 0x31456285d9084f 0x195e31483d7017a) (w 0x30fc2ce835f02e5 0x310c0a3817392d2 0x18a41dd83d70cae 0xfe232bc26d0346)) (q (w 0xd1232dc37b01c6 0x11ba4c3c32100b2 0x194c10f82ed180e 0x1094223863f0c46) (w 0x51c3248aaf88a2 0x18a432b83d90ca2 0x18a61dd81a304da 0xa8a328c17909c5))) (q (q (w 0x174c2ec8901088e 0x8c456e867b017a 0xf62151cb830776 0x2b142ec82a3084e) (w 0x68c136867b017a 0xeec1188add1706 0x18a411887790c52 0xa1419e81bc8347)) (q (w 0x177405381bd87f2 0x11bc62483f88547 0x2c8c345442781c6 0x194c2f984268c53) (w 0x18fc30c8c410c46 0x125c17744278352 0x5c11d829f084e 0x18641518003003a)))) (q (q (q (w 0x10a431f834b0c1e 0xeec1ed83dd06ba 0x5c30b8c408477 0x38c2e885f5003a) (w 0xe041fc84dd014e 0xf742ad823b06f6 0x183c62240a78776 0xdec1bb86de8477)) (q (w 0x4621823b0c7e 0x10a41ae80a7000a 0x9b41dd83db07ba 0xd7459840a78346) (w 0x4cc17a423b8c92 0x317a151c21d053f 0x6b2213c5ad0a4e 0x15341a0866703a6))) (q (q (w 0x18fc10f84271522 0x10a4053823b08d6 0xf6c1ee835d04da 0x2c7c1fc40a78776) (w 0xfe211dc37b06ee 0xd0602c8c4f007a 0x8ec31f860f0642 0x125c3fd44278002)) (q (w 0x29c1dd83db0b5b 0x114c58440a784da 0x183c30c81bc8beb 0x312c1fc41bd813a) (w 0x185e00d83bb0ba2 0xbe4213863f037a 0x26a20dec3bb0036 0x87433e46578176)))))) (q (q (q (q (q (w 0x2c8c098813f05ea 0x1a2c1f883d50ade 0x6f236fc26d08ba 0xf624d4c45f08c6) (w 0x1b7c1dd89a90b5a 0x29e0d1826d014e 0x2cc22d6c5390f2d 0x37c4a046df8c92)) (q (w 0xd2c63285dc9283 0xb4c4a0846b084e 0x5c0d449a98dbe 0x2c8e59b85dd003a) (w 0xf741ae84291351 0xd224d4c3bb07b6 0xec6274bb38026 0x173c070817707f2))) (q (q (w 0x146c0b54c458c12 0x141c19d87b89893 0x2f8a625c5890b42 0x87c2a881ad0a0e) (w 0x312c37586e5096e 0xfcc19d8285067a 0x1fc219dc2f70776 0x9ae322855f04d6)) (q (w 0x14942ad87870b8d 0x1e1e0bc865109c2 0x1774136845d04d6 0xeec1fc80e1013a) (w 0x10ac19d86950036 0xbe4598426b84da 0x26a4324826d04d6 0x9ae13681a3014e)))) (q (q (q (w 0x109410f85f51661 0x30463b433b86f6 0x10942378653188a 0xf6419d83f9013a) (w 0xd0a2fac9a90776 0xcec2fa864986ee 0x29c1dd826b07b2 0xbba135c26d0346)) (q (w 0x9ac349433b820e 0x157a135c0a70fe6 0xc7c32845f5846e 0x2cdc2fc80c69353) (w 0xd2c1ab84a297c7 0x6c59e85dd026a 0x55e0e981569897 0x8ec0538c3f0379))) (q (q (w 0x8ee1dd826d0346 0xfe42af833d0969 0xeec30b809d0142 0x6f4215801b0346) (w 0x12d611d81a304da 0x8ec25a8c91185d 0x8ee1dd801b04da 0x187c306837b0681)) (q (w 0x406385e70bd6 0x2a1c5984341800a 0xfe4050837b181a 0x196a25acc91167a) (w 0x184c30c86230bb6 0xc00980191882 0x17d225ac341096a 0x27406345f58b02))))) (q (q (q (q (w 0x6c1a585ef050a 0x2acc3068b3e8cb7 0x31c59e85eb1886 0xa322f5c1a30776) (w 0x68c0de460d81da 0x2a6c136845f08c6 0x28e40b941bd8776 0x68c05d81351896)) (q (w 0x111c136845f08c6 0x312a0b9c3bb1536 0x5de4a0827702ee 0xcf40d681570b39) (w 0x2e3c31f860b1362 0x30dc4b4845f08c6 0x6f40b98b4707f2 0xeec2238a9b0036))) (q (q (w 0x185a0b9c1a304da 0x30fc2ce835f084e 0xeec05d845507b2 0xa120dec1a304da) (w 0x6f411d85eb013a 0x8ee1dd83d90036 0xcf61fc837b1661 0x5cc0d183bb171a)) (q (w 0x31bc228826d084a 0x8ec21284510682 0x6f40d1826d0776 0xbb413781a68477) (w 0xfe430389b102ae 0x2b741bd85cb0bb2 0x1674329855708de 0x25a46228c3f0b36)))) (q (q (q (w 0xeec05d80c108aa 0x8ec0b981a304da 0x16741af8b3088df 0xfe41bd8173187e) (w 0x68c1ec801b168e 0x9b41dd823b08de 0xeec5a3833c86bf 0x11bc11d81730346)) (q (w 0xd7c228826d084a 0x2e34142423b98de 0x15f459c84b50682 0x68c2348173037a) (w 0x31bc136823b0776 0x4e20b9c23b0fe6 0x10a436f41bd80ba 0xf6c2288af704da))) (q (q (w 0x6b211dc3bb02e6 0x8540e982f5037a 0x31543028aaf0b32 0x9b411d846b0afa) (w 0x5cc1ed887715ee 0xb4431241738776 0x2ec2138c4a837b 0x128c1ed83d906ae)) (q (w 0x68c1dd81350892 0x9ac136845f08c6 0x2842c3423b82e6 0xb341fc8465188e) (w 0x8ec00d8b4702ee 0x118c1dd83db07b2 0x68c135826d08be 0xf6417c8173014e))))))) (q (q (q (q (q (q (w 0x2cec5a840a18776 0x5de31f866f02f2 0x2f8c1ee84271645 0x11144d585ef02ee) (w 0x117c11d80a1092a 0x29c135846308ca 0x68c13683bb02e6 0x29e01b81aa8143)) (q (w 0x2820b9c2fd0141 0x2840b987b30a12 0x5de32b83dc82e7 0x1a142c487310c55) (w 0x5cc34186950d26 0x8ee0d1826d08ba 0xbb20b9c1730d25 0x9b4050821f1856))) (q (q (w 0x70c32a40a18476 0x8ee39889bc8387 0x68c0b986830d2a 0x2843f9826d08ba) (w 0x2dba0b9c6810143 0x2bdc118830315ba 0xeec34986831536 0x9ae1188adc8347)) (q (w 0x2b12136c37b0c91 0x15c1a3433d84d6 0xd0617b865880af 0xcf21abcad916e5) (w 0x3844bc433d8776 0xb444a082f30ba6 0x109e51c862486bf 0x9ac05e823106ad)))) (q (q (q (w 0x1a1434981a30d06 0x1c9422f84630142 0x25a421341a38776 0x155c5e884d6884f) (w 0x11be2ce859b0a0e 0x60a1afc35f084d 0x250459b82d10cb6 0x17a430a80c7000a)) (q (w 0x6c22f8463171e 0x1b401940c7826a 0xbd40f582ee896b 0x16743604427884e) (w 0x1a14063835e8b0f 0x118c5c7863f0d26 0xeec1ec801b08be 0xeec61b83d8818f))) (q (q (w 0x17ae2ab824c86bf 0x1a4a302c59b0d25 0x28412480c706be 0x5ca063c1a30e4a) (w 0xb9c58541a38522 0x31c22e86950c0a 0x4cc02f872a818f 0x172c2ec85e1084e)) (q (w 0xfe404e8b4701c2 0x1786050842786f6 0x178230bcc3f1661 0x1c941dd83d90036) (w 0x92406386850c2e 0x17861dd83d905f2 0x1a4a315c4fb14f5 0x13ec35e45e18bc2))))) (q (q (q (q (w 0xdec1c084d709ba 0x51425e8b310d76 0x30fc2ab8553049a 0x1ab42c385070b36) (w 0xbdc06380a10d42 0x161e1dd85e107b2 0x2b6412684bd16e5 0x2f413582310b3a)) (q (w 0x19261dd83d907b6 0x185c05083bb084d 0x31c05085870c92 0xeec1ed83d90036) (w 0x73c176435f86be 0x4e2213c24d16e6 0x73c0e982f511e6 0x12ec118824d16e6))) (q (q (w 0x9ac2e986010dc6 0x1b0435880c3017a 0x6c06380a106be 0xeec2f083db07b2) (w 0x5cc55587ba86bf 0xd7c1dd8725016e 0x155c5f8859c86bf 0xd7c1ec86050d06)) (q (w 0x13ec34745878776 0xe040a284dd09ae 0x2cc4283824d06f6 0x1a342ab85530b3a) (w 0xbdc06386050d06 0x5cc1af83bb07b2 0xeec1ec8c370b0e 0x31c2158604818f)))) (q (q (q (w 0xd7e2f5859a818f 0x2b32063c0c70d25 0x16243cb89290a72 0x161e142868e8857) (w 0x8ea2f0c51906a5 0x8ee063869508ba 0x1816070832107f1 0x171a30bc2e91489)) (q (w 0xcf4626464985d2 0xf64231845f0d06 0x194e1dd83db0d0a 0x196633f80c30d05) (w 0x15bc1f883d518a5 0x194c345865908ba 0x8ee1dd823b07b6 0x72a329c2e91685))) (q (q (w 0x44407d80f91912 0x185c484465b822a 0x72c03c83528cdf 0x45408880fb01fa) (w 0x162432985370576 0x1b7e22e89728d63 0x31a371c2bb0e5d 0x31e34a823b0dbe)) (q (w 0x294211dc2cd05dd 0x1cae0638449088e 0x1d7c007818b050d 0x1f6c3ef8b8902b2) (w 0x1eee33f823d0582 0x1f6e345813d0c51 0x31c32684550d25 0xe044ae85a08c9b)))))) (q (q (q (q (q (w 0x31dc2298b3106ee 0x19342c480c7084a 0x584315464d8e56 0x25e606e87388e57) (w 0x1a0a4d8c13d0cb1 0x204047464d8c9a 0x31c223868a937b 0x250407b80a8948b)) (q (w 0x9441ee801d0ba6 0xeec1358231067a 0x25cc34940a98bf6 0x26ac054868508ba) (w 0x11242228b8f08c6 0x1a2c32680c7084a 0xaec32d40a9948a 0x1cc07d81ca81ef))) (q (q (w 0x44615d81150222 0xcf6249845d0c51 0xcf22fdc60702a9 0xfc41ea867f027a) (w 0x1a4a19ec0a90ade 0x1154054865b98ba 0xcf2054c0c7067a 0x1934054823110d2)) (q (w 0x31e0b08b888153 0xcf617182dd0395 0x1a52326c4b31579 0x6c63f40a98152) (w 0x1c9404e83d907ea 0x1a12522c3bb0dfe 0x1a1434981a30f76 0x111c22481730d06)))) (q (q (q (w 0x1c923ddc0a9148a 0xeec1fa803f179e 0xfd401f8ad30dfe 0x2a43dd86ff0776) (w 0xeec61483da8f77 0x111c2248c58948b 0x29160548683148a 0x291456983bb15a1)) (q (w 0x1eec37f80e107ea 0x17023ddc0a90776 0x78c2d34a458722 0x29ee64083f494a3) (w 0x226a543c1db0b51 0x1e842d24a9b8aca 0x3743a18684955f 0x19fa3a1c0a90dfe))) (q (q (w 0x6343574ab38fa2 0x1bfc06e83f50e6a 0x2a41dd87430d5a 0x319c1ee46ad82e6) (w 0x1a0c0d186848d5f 0x88c33e46ad8d5a 0x4c409f82f50e87 0x2b4624187310cde)) (q (w 0xfd41ed8b95184d 0xba415b4ad38776 0x2c2e1cc834895bb 0x2e34009841d094e) (w 0x115433f813d07ae 0x10fc35783d50906 0x15bc1f88ad308a2 0x1a2c37f80e101be))))) (q (q (q (q (w 0xeec35683f50f76 0x2b4434146ad8152 0x1bfc06e86ad0d26 0x1ab63dd80a90d16) (w 0x1abe244849106a5 0xeec18c8c4702ed 0x1eec34541778882 0xf7411a8c4695a3)) (q (w 0x2b4e61f83bb049e 0x2b4a591c51f0b4d 0x2b42569c03f179e 0x1bfc1fa8ad30cb6) (w 0x2a635683bb0152 0x15bc1f883d50c51 0x19fc09e84830f76 0x2a4568823110d2))) (q (q (w 0x2a8a054c6950d5a 0x84c1794629847a 0x232c0e546ad85a2 0x7bc0c147bb8576) (w 0x2b4659b89411197 0x72a569c18b0c19 0xcf43ae4b3b856a 0x2cfe15f875d8f42)) (q (w 0x2ec32b85dd1275 0x7cc0c146578182 0x5dc10d8b089277 0x187462a830507b2) (w 0x184c30d86230b9e 0x7cc11b80410306 0x1c54139827709b6 0x2e4a0bbc3bb07f2)))) (q (q (q (w 0xd6461c4b4385fe 0xf641a18657168f 0xf741d18bb28caf 0x184c31185cf060a) (w 0xdf426d81f30306 0x37c2dc883b0b06 0xfc05082d30e8a 0x2a437f83bb07ea)) (q (w 0x20bc511875c860b 0x3a3aecb0d1552 0x3b407381731216 0x242e34281a30d0a) (w 0x1a140d186290b0d 0x242e1dd81731216 0x1d7611e875d0d25 0x1932554cb4307b9))) (q (q (w 0x1936346868f131e 0x2a40508c550c36 0x3743148aab07e6 0x5cc34281a31216) (w 0x5cc34281a30eba 0x119405081769217 0xb4c4a0846b08d2 0x22f434641778152)) (q (w 0x16640e88a7c931f 0xadc1324b6f8afa 0x157c5ac822f03ce 0x5845d186470bea) (w 0x6433f898f0976 0x5cc1dd801b0182 0xb4c4a08c550bba 0x2ce431f817701c2)))))))) (q (q (q (q (q (q (q (w 0x2dbc23584690afa 0xeec55480a91216 0xb4c4a0846b08d2 0x242c0bb80e10152) (w 0x191e1ac83428beb 0x11941dd8b430cad 0xb4c4a0846b08d2 0x17d405480e107e6)) (q (w 0x384554890b02ee 0x242c169894102ee 0x2a423584690776 0x68c0c58a368beb) (w 0x21dc3428ab3047a 0x2cfc0634657816e 0x1a3c55f868c90ef 0xfe418b828505fa))) (q (q (w 0x1932485c6850776 0x3741f98aa310ee 0x1a4c11e81a31216 0x18fc30c80a10d0a) (w 0x195c054846b08d2 0x2dc1ee872506ba 0x3845a146198776 0x186416981771282)) (q (w 0xeec2fa80b707ba 0x2a4235846902e6 0x17d629785b482ef 0xc841fc80370689) (w 0x1a3c0d186288c33 0x3740b9831f0d0a 0x5dc37f83bb07ea 0x68e259898c82e7)))) (q (q (q (w 0x5ce0bb830502e5 0x5de55f88a716d9 0x1a2a0b9c1730d05 0xeec1ee865914d2) (w 0x119422e81730492 0x15bc1f8841d0152 0x1f6c32c464d87aa 0x3da32bc24907aa)) (q (w 0xbb207bc189031e 0x301c2a2c5b50a8a 0x1f6e2be85991012 0x175619e85d50395) (w 0x73c17685b10a99 0x284129815503a6 0xd2c30883d702e6 0x2a4235846906ba))) (q (q (w 0x1532050c2fd05fe 0x28432648778a5e 0xcf415d8a508143 0x15842b4828f05c6) (w 0x229c1718a428c9b 0x1c92485c66d09e2 0x15bc1f880a10cae 0x2a4232845d02e6)) (q (w 0x1bfc53d83dc8143 0x2a605081730776 0x195e12981d30aa1 0x1bfc1dd896f07e9) (w 0x2a605481730142 0xf6c0508a7b0dfd 0x2a60b980a90776 0x5ce3c9893b0b71))))) (q (q (q (q (w 0x28605480a10609 0x2a627e8afd09e5 0x15e2182c8a709e1 0x29e4019493b89fe) (w 0x284348496f89ae 0x263e22e88ec931b 0x21b613087a110d9 0x432521c2e70d29)) (q (w 0x13f42ba4a5180ee 0x2a8e0ae883494f7 0x2be257ec3b306a5 0xd9c2554af9826e) (w 0x162424186750b42 0x2cfe24483529673 0x25825b7c4650dfd 0x146c0e5496180c2))) (q (q (w 0x2e4e06f8b429713 0x2e5627e85391401 0x2ece2698aef09a1 0x13c25e7c4490f21) (w 0x25622dac5b50a4a 0x1a343478be3863e 0x1a344b2869297e3 0x226c56e869e981b)) (q (w 0x2b76284859d08aa 0x2b74613c4b31581 0xbf413382630aca 0x1a4c17e83bb1286) (w 0x30343468a7b0d2a 0x309c3474943931a 0x13f4346869305fa 0xf544a1841b0af2)))) (q (q (q (w 0x1a4a4a1c98d07e2 0x1a344a181450e06 0x250e53d868e8e07 0x2dc13185651325) (w 0xf744a184b305fa 0xbf41dd8a31028a 0x1a34381898d1286 0x13440178aee8e07)) (q (w 0x13fc3b2494389a6 0xfe2381c98d0e06 0x8fc3a54a318656 0x1d2e15b826104ce) (w 0x2e924b0c22712c1 0x1c0c3414add8a1e 0x2bbe5a58b668e07 0x28438182970d21))) (q (q (w 0x15441bc854c8e07 0x309e29e85c8974b 0xaea614c3130f3d 0x1c0c3414c2b840e) (w 0x30be29b87968e07 0x130a61bc4b1097d 0x92e2af83dd0496 0x1eca2fac2d50be9)) (q (w 0x21da620c50905fa 0xc9c1fa48778426 0x21dc32f8b590bee 0x1a52193c24f0466) (w 0x13c243bc8b70afa 0x149427a492b9256 0x311629b83369887 0x311e0978adb0b91)))))) (q (q (q (q (q (w 0xf5c1a5839d16f1 0x10fc1278703158a 0x2de6381823108a2 0x8c416980e1084d) (w 0x248a625c0bd0d0a 0xbf45634c4d803a 0x2296452800e989f 0x17da629c3bb0de5)) (q (w 0x287221fc451087e 0x11943794a1d85ee 0x3166171828e98ab 0x1a3258ac4ff1629) (w 0x21de4c68b1510ee 0x226c346857b116d 0x21dc4c68b1505ce 0x29b44b28c4a90ef))) (q (q (w 0x1c0c0cf86950d0a 0x312e38186850cf6 0x2b7c0708b7906ad 0x1c0c05e8231033e) (w 0x5740f184d086af 0x1a3c25b8b951212 0x13fc241813d06ae 0x263405b8c410d1a)) (q (w 0xeec38189010cfe 0x312c3428231049e 0xd5e34988770e06 0x43a43bc48314d1) (w 0xa5453d490181fa 0x2de6627868a94d3 0x1a3420d84ff0ae5 0x2de41f883d51897)))) (q (q (q (w 0xd5e3498357131a 0x310a5bcc4550cfd 0xebc2a74c43862e 0xbc609b82f098bf) (w 0xf62632ca6d0e05 0x2b145a1834b0c8e 0xeec63280e107e6 0x1c0c05e846908d6)) (q (w 0xf6c17c8c3898cb 0xeec6328c6787ba 0x11a423583570b2a 0x184c169817298cb) (w 0x67c06281738b9e 0x1c0c37f80df01c2 0x55237fc3bb0de6 0x18242f14c6f978e))) (q (q (w 0xb34168879c98e3 0x31fe19b84f698ef 0x6f2508c2231421 0x146c3a041bd859a) (w 0x1c0c0618c649903 0x5ce17f817298cb 0x1a1458a8a6917e1 0x11946328b15931a)) (q (w 0x3196629868e97e3 0x1bcc3428a690d1d 0x2fc44c683bb0dfe 0x1a3c27e85728dff) (w 0x37c5544bf18836 0x11ac2348a6d01c2 0x2aa637f87030776 0x1692643cbe10d19))))) (q (q (q (q (w 0x72438b858b058a 0x229c103804f06a6 0x223c27880a90666 0x134c28d8519035e) (w 0xfc41ee82f71436 0x12dc53d84fd0776 0x30ec345868f0d1a 0x9241dd8aa90de6)) (q (w 0x1bfc2d58357131a 0x5ca054cb150e06 0x2dbc3b380e101be 0xeec054846518aa) (w 0x2c5438186ff033e 0x92c2bd89928153 0x5ce1dd82fd0966 0x19620d7c2bb0b49))) (q (q (w 0x9243458a530dc6 0x10ae241842a8497 0x1bfe34a868f0d16 0x146c0ae883709ad) (w 0x294c241890909fe 0x5cc125868b0d1a 0x1bfe1dd86ff0d2a 0x1bfc24983d517e1)) (q (w 0x1c0c1ab898d0152 0x5cc625471787e2 0x1bfc24983f107aa 0x263438b87030152) (w 0x52c38540a986ae 0xd5e0708a3082e7 0x1bfe36e8a2b0db5 0x2e82385c53b06a5)))) (q (q (q (w 0x374474471785a6 0xc84590476787ee 0xbf41dd83850efe 0xeae1d588d49463) (w 0x24a2554c55b09b9 0x2c562c485c3072a 0x24225f8c2050519 0x24a417487a11902)) (q (w 0x8bc47788389897 0x23be04281ca9073 0x31262678c4909a5 0x13ca640c53909e1) (w 0x8bc4f24305860a 0x72c40d8c809913 0x20c641881ca9903 0x289a646c2d305dd))) (q (q (w 0x310a513c1a7067a 0x2f0c3754c9382de 0x1bcc3474c958dca 0x1cce1708732992f) (w 0x2c865bd89871641 0x1dca64ccc730d19 0xeec5904c9b84d2 0x211415d4b2185fa)) (q (w 0x2b2a64ec5a5108b 0x294c3714c9f8a72 0x18b619e862c94a7 0x20c25c4c58d1711) (w 0x20c62d3851b067a 0x2aea650c5190b41 0x1982651c5a10ac2 0x297c64b466185aa))))))) (q (q (q (q (q (q (w 0x124c1f8841b0d1a 0x325e1dd83d517c2 0x2c3a590cb210dc9 0x1a742508131108a) (w 0x30c05b8b2118e6 0x2a4c51448458752 0x1fb2422c3a9108a 0x124c1f883d50a02)) (q (w 0x1e8c3a04b0f908a 0x24a458a8b3e8e83 0x32843a082bb05d2 0x314c375869f0b12) (w 0xea410f8845161e 0x1e5a34fcc970186 0x11741d486951526 0x162464e469f8d3e))) (q (q (w 0x211643386970e83 0xeec42286f30d4d 0x24a41038acc8d4f 0x219e22e88458f2e) (w 0x1a7c35585890d4e 0x1a9e61682988d3f 0x1da2587c3670ce9 0x21a23b4c3bb17c2)) (q (w 0x1da435d8b218462 0x2f8436d8a530d3a 0xf543f646db8776 0x15d435384f907e2) (w 0x1a7c12586db09f2 0x2e242d4424b8d2a 0x6aa353c2bb0b4a 0xfd20bdc05902f6)))) (q (q (q (w 0x162436e831f10ce 0xb1236dca530776 0x1cbc5ae8769854e 0x24a4538834d0b12) (w 0x162436d8c6508ba 0x1fb658a8c628db7 0x1a7c12586db0d29 0x1a7e58785a08497)) (q (w 0xf5420d8a5f0d19 0x1b6e1dd8be107e2 0xeec529cc550d1d 0x1b6e125868b0db6) (w 0xaec0e5851f0b51 0x2c560c98c58961f 0x312259fc3bb190d 0xcdc0048b898626))) (q (q (w 0x328c447853b0a32 0x1a9c0e28193115a 0x13e425b85750532 0xfc41ea8b3f1893) (w 0x13bc0cb8336967f 0x2e22629c54109e2 0x314c1a883d30016 0x14645c282c50fa6)) (q (w 0x12dc2d085a50a36 0x146c54388349713 0x146438588ac906b 0x163441a8ca30396) (w 0x15d414c8b890b16 0x2cfc34684f9096e 0x92c2d583f107aa 0x319a41ac3bb17c2))))) (q (q (q (q (w 0x1a3c379846b08d2 0x124c08183bb0b2a 0x2cfe283854c950f 0x76c26a4b898b42) (w 0x16340e5851b0b52 0x16a25c4cb890ac2 0xbdc5c48b85167e 0x87c347852707ba)) (q (w 0x20d4543868d0776 0x92c1dd8be10db6 0x297c518868c8db7 0xfc41ea868b0836) (w 0x294c34548358496 0x20d612588350776 0xf5432c8c491931 0x2a42518c6db07e2))) (q (q (w 0x4f42558a538732 0x1a3c29386f308ba 0x20d451883bb0cb2 0x92e340824b0db6) (w 0x1a0a36dc059100d 0xbf41a4424b8496 0x28c629c88ac906b 0x932543c52917a5)) (q (w 0x92c3484b3f828e 0x1fb63f685c49713 0x2ce059843307a5 0xad612187d3056a) (w 0x31fa219c0590355 0x2f4e04480850412 0x2cd24a7c02b129d 0x8f44414b35890a)))) (q (q (q (w 0x31262098bb69107 0x2142314c2910c51 0xa443ae485188aa 0x2f4e1018bd28ebb) (w 0x31aa592c17d1649 0x145684c538aca 0x3156160874e95a3 0x133451f800913dd)) (q (w 0x15942d3856b07da 0xb0406a826704c2 0x25465258950947f 0x20c24b0c13b12c1) (w 0x65c51b48318576 0x292e09a82f2946f 0x36c19e80ab0511 0x2064416826102ce))) (q (q (w 0x1cba631c23d0526 0x112463a4c658f42 0x1c962c4872518cf 0x1a2c635c4831895) (w 0x1a5461d87250d1a 0x59c19e47258496 0x97e160825e9877 0xb0440c84c90b51)) (q (w 0x31fe1c384ee98eb 0x1fbc1dd84f9190d 0xa1c0b788f6990f 0x31d463182bf067a) (w 0x1fbc64385010d1e 0x9243b983d5047a 0x16c3cd48f78d0a 0x29042dc479b8746)))))) (q (q (q (q (q (w 0x1fcc47b4a4188ca 0x2dc40a948f78d02 0x92c47b872496e3 0x63448547258152) (w 0x242e2b2828e91ef 0x1752392c7251319 0xd1246dc33d11b6 0x14d23cdc3430f36)) (q (w 0x3f409548119022 0x19fc23285cc931b 0x173605b83d10d2a 0x1734631c1350cfd) (w 0x2dc14983d10d16 0x20d402d8b3c87a3 0xea4520868d179e 0xb4c347809d01c2))) (q (q (w 0x1a54342878d16de 0xf4412483bb0d02 0x1a44392824b0d16 0x319c589868c87a3) (w 0x124462545cd8b12 0x162458b8ca106a6 0x20d609a87fa8f1b 0x17343c68a418cfe)) (q (w 0x228a1e8c3d11712 0xf4434045cd8572 0x12441748c2687a3 0xf461e8868a8f1b) (w 0x12dc27c85371401 0x72c4f285869147 0x1f3c2e6882f01ba 0x2dc1dd8293047a)))) (q (q (q (w 0x161e342824b0e4a 0x161c2e6c7f70d29 0xc7c293887e8b0f 0x1f3c27c80dd0d1e) (w 0x1a5434282930fde 0x92c39285cd016e 0x12cc4c945878b0e 0x10ac346868f05fa)) (q (w 0x92c2c38c6b0b12 0x1c3a125c69107a2 0x161415243d1981e 0x92e054824a8b0f) (w 0x173610d82130705 0x16e2392c53b066d 0x11943bf883b1926 0x92e050824a8fef))) (q (q (w 0xa223fbc2d30fed 0xb2c2dc49938ad2 0x13d42b48525051e 0xfdc18b80dd09e6) (w 0x72a589c4650efe 0x2dca4a6c7a1129a 0x18cc0de41bf837e 0x2cf606e8a6c962f)) (q (w 0x1a045b7c75b0d19 0xf2c42d4b898d06 0x94c0a8865e90b7 0xe40c24bcf98ae) (w 0xd4c2c586748073 0x61625783891506 0x309e1d485250a9d 0x1a2c5148c4b843e))))) (q (q (q (q (w 0x1a0434384f91572 0x2e261258b890d22 0x1c8a53bc0cd14ed 0x2152339c5890ce6) (w 0xbbc12788558596 0x169c41889ee98cf 0x1dac20f856507ce 0x34c00781970516)) (q (w 0x1cc161885f022a 0x18b433f867d038a 0x1ff40988135026e 0x1a1c249856f07e2) (w 0x3224127485f8496 0x1b406981150576 0x39c33f867d001e 0x4c409a813701da))) (q (q (w 0x1a1c14e885f0ffa 0x1ff6125856f0d06 0x1a1242fc1930395 0x1ee23fecb890ffa) (w 0x11742558c6b8732 0x16a42d2850718a6 0x1b4069811498a7 0x46c5ad809098eb)) (q (w 0x20c097411b81fa 0x1352644c481190f 0x1a52649c5190616 0xa74340872f18a6) (w 0xbdc30c4c538ade 0x146c48385d1192f 0xa9c0c986a7058a 0x534144828b0d1a)))) (q (q (q (w 0x157411a81450296 0x314c1278253045e 0x1a2c34286830d02 0x2e242b7829d0ffa) (w 0x215417645d181ba 0x319a42ac21f049e 0x1a0c06e85d10262 0x2e242b7829d0d0a)) (q (w 0xc84330865a8ba3 0x157410f83f905da 0x1a2c6428595049e 0x174434086830ffa) (w 0x196e55881b48ba3 0x2bfa0fec1fd0395 0xe8c2a54661831a 0x1b4031808e8ffb))) (q (q (w 0x169c0158b02920f 0x4f40698521022a 0x2bfe10d8c069563 0x2e2625b81631091) (w 0x149427a870d107d 0x155438285b30596 0x196a41fc4651626 0x94433681450722)) (q (w 0x63411785690e1a 0x196c46686608cb7 0x19cc64f465b8ad2 0x4f408d466d8dc6) (w 0x2bfc17a411b80da 0xe8c1b14aff85de 0x10ba1b1c50b05f6 0x10be23483c10b06)))))))))) (q (q (q (q (q (w 0x2d541a5850b0ff9 0x2c44180873e8ffb 0x14bc3fe473f82a2 0x8d40a785dd0cbe) (w 0x190a589c24f04a6 0xfdc43a83c11666 0x2c4a629c465070a 0x2c52633c3850e7e)) (q (w 0x198432d8c9d81da 0x5de25b84fb02ee 0x319c190877d07f1 0xfc42d581770d1a) (w 0x17443418c5d0d0a 0x12f423483268cb7 0xfc30c83f505f6 0x93c1298b130aba))) (q (q (w 0x1a3462b873f070a 0x16ac1f88177007f 0x5de34185d10d0a 0xc9e3af8243051d) (w 0x1cbc3368673058a 0x196c06e81770d2a 0x5de2e88685031a 0x1c643468b1118a5)) (q (w 0x63441f846509f6 0x196e069800e8c33 0x2b8422e80ed0d62 0x8bc2ae8719153e) (w 0x4d433f8a77049e 0x162412586870262 0x8cc127466d85ce 0xd8439fc5f70d63)))) (q (q (q (w 0x2bb42a5821b0426 0x118c22f88410a4a 0x19b425084a308ba 0x15bc1f883a9083e) (w 0x186434a85890d16 0x18663458685031a 0x63441f84fb007d 0x6345538a9e807f)) (q (w 0x186406e803f0d2a 0x1a142e881770d16 0x29a4348403f8d06 0xfe2e88685007e) (w 0xbd20bbc0cd1099 0x1ee22e8c253039e 0x19ec01f46198752 0x1041fd403f8d06))) (q (q (w 0x2b32336c0e104ea 0x1624433477d85d2 0xe1c5ad83b6909b 0x162c48b83ed06ca) (w 0x15ec2da48678ac6 0x13c47b45b58ac2 0x13ec25b8abf0cc2 0x13c41c883528cc3)) (q (w 0xfb440d830b09e6 0x12dc2b1858d0b16 0x107c33b48f789f6 0x2eb2570c3f1154f) (w 0x15842b2857b1372 0xd4a4d1c57b1346 0x13ec57049b98616 0x2b86249818d107e))))) (q (q (q (q (w 0x6ba41fc18d107d 0x11944d1873d05c6 0x64c3538aa68e7b 0x1a9e24983f10e7a) (w 0xd1239ec2f716bd 0xc5458149a39656 0x148408a80790b4e 0x4f415d87bb1562)) (q (w 0x148639284f280f3 0x23c42b4870d01da 0x14a392c19313ca 0xccc043819701da) (w 0x1cc4dc800f00ce 0x4540bb83ed00ee 0xaec3dd85630b16 0xc4400740679062))) (q (q (w 0x15ac12280ed07da 0x19e03389e511e2 0x19c282872500f1 0x18bc1844067827a) (w 0x162c1e487bc80ef 0x5340a38ad6810f 0x106452f86768e4b 0x1c9611887248f77)) (q (w 0x82a07fc0ff06a5 0x624112808105d2 0x23c609d81110a72 0x442553c5371371) (w 0xb12558c13b13ca 0x10dc2d28b5d0552 0xec41a9858b0792 0xfd2154c4ab0766)))) (w 0x21d401b83211346 0xd541a586430bba 0x1174240847706a6 0x58b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,25994192765705135744663556),(15,515044718053547161499015979150),(28,10847144912193109417993),(31,1139537711398051860),(38,69520245219352135872135336),(43,43985162870791),(51,2821381866108131868520354318243370106059202708),(52,11879645328),(59,14315123807345938309124),(60,76472970819349932680650900),(61,53332622876701),(67,1139532766214004893),(69,113260906021007),(80,8120885333),(83,216195324652478471),(84,11342110805),(88,100067639189659),(89,117661972979867),(99,1031427681043259561),(122,1769964133459124242),(123,76473081247587506098249876),(127,9224371949235441213587),(136,9334836215603663110289),(140,1004389038701052044),(141,68007870329103000978653317),(143,68725986926624),(171,10773389486384832880644),(182,77078356174455570743861416),(185,314454301432251563378183651334),(187,959370085461631123),(189,56628070391815),(194,9335079445721628975264),(204,5172633490890096238072543470485671),(209,463926292661289037),(215,139104999555229),(222,222105577119788),(223,30225322444884697820577798),(225,192968183365676),(234,1026918033095172228),(241,1067448230181314708),(248,30239925592079),(250,30240126828564),(254,105015844151468),(268,3020161041),(277,55531042119757),(278,68725181653069),(285,3959873568),(291,1121499673590669476),(293,16979255381),(303,9335079423179291426973),(309,391858251249393671),(310,6375989316),(322,56630687973398),(333,136351858475049),(335,3221463057),(336,30829748429675369062522886),(337,2751701009),(340,626465670147069476404490109073),(344,138004615635100),(345,124258908332187),(346,619038331847659695132846284983),(347,103915996954781),(349,139100905914525),(354,4564094346459907661087358582931460),(355,1135011022027194523),(365,4648863265240792809516),(376,6510067729),(386,9371990951566763212966),(403,9408681751339047633046),(408,999917878962151559),(413,51131451678741),(414,12819292332),(416,8449626689443103211589),(421,224306412503116),(427,463918595878346759),(431,68725651185700),(433,55531511848972),(447,38387453479846891496267846),(449,224854020571180),(450,8523538511),(452,123709555335328),(455,972895731106570390),(467,563003284902903825),(469,53330877685777),(482,14942268070955837972498),(488,572017632728301606),(510,9187550532977523703905),(513,8389361747),(515,14966907031),(531,30225433125349140077887494),(532,52232909922324),(533,140204712976609),(535,572007736318550042),(537,26391030841351),(543,37782363340203724858834988),(557,391858252256043027),(567,8560320682276428677173),(602,59243416400319521383055493),(608,59380540940324),(629,1026920778988101686),(650,68726255132717),(656,591805464999363113123002499206),(665,38387490413869084560539692),(674,69827176538174),(707,571991241496346650),(726,1148557008704356527),(727,4685914399718014181426),(730,9261310487120478986302),(741,213856219611140),(742,27448000561),(743,216055242866692),(744,29140078297108),(745,218254266122244),(746,67102135280663800793243798),(747,213858904293420),(748,222652312633348),(749,3318039),(750,224851335888900),(751,7748447747163028619411),(752,1139541013222342862),(754,3318029),(756,3252501),(757,8254824484),(758,3318037),(759,3350805),(760,3186967),(762,8523825199),(763,3320765255823988736044),(764,22542538678277),(765,14315123785353289572356),(769,3318049),(770,47834259185671),(772,3219749),(773,3252517),(774,855785096552431751),(776,3350821),(778,3252519),(779,1148539962515521686),(780,7248551977),(781,3350823),(782,216057927548972),(783,213861052039244),(784,217707194990636),(785,216060075294796),(786,222105241501740),(787,123709488275604),(788,1040432131384615062),(789,1040457421158686884),(790,1040432681274671254),(792,3252549),(793,3318085),(795,3252551),(796,3285319),(797,3318087),(798,179771359150084),(799,222657145061452),(800,218259904036963),(801,217709342736460),(802,224307217989731),(803,51132458647620),(804,140203706269871),(805,3318109),(806,626466273170921565791928369300),(807,3318111),(808,495452588557656105),(809,1148555359436914863),(811,360317110469369876),(812,98966516178965),(813,959353042293112966),(814,55529901039657),(815,1955562061586669551620),(816,628943363872664627019871756448),(817,68915560935102388437680265),(819,37480722248671019093557292),(821,201766424133708),(822,423386197420032007),(823,1148539962314195094),(825,17114833069),(826,139104999997644),(827,1139536064547561620),(828,9408969982265559056532),(829,3691421716),(847,139104999997649),(851,344406966077623093934606478419173808283735),(854,3691372576),(855,17114587340),(856,3959857172),(877,53331011903495),(879,140204712583263),(881,140204712509597),(889,56631157776466),(890,1035923583082487951),(891,828761848849604741),(892,855785096552554646),(893,6936804533563372576901),(894,69827377741886),(895,9187487456185803374688),(896,563009333223923780),(897,92914571714612),(898,69825297276990),(899,9408812373322977894598),(900,463909248217432086),(901,1076487319165960367),(902,1071984270166614182),(903,69827176489022),(904,71636714075510014758789289),(905,140203706269907),(906,572017629976780822),(907,572013781216305193),(908,51682885394454),(909,959353042293014660),(910,138003206545556),(911,9335174023512827011220),(912,34088551882774),(913,17114833132),(914,1764713253186938012756388855562244),(915,6936791011218812985484),(916,60480052568134),(917,1040457421158785193),(918,192970331111500),(919,17114833084),(920,140204712566957),(921,17114325164),(922,1148519072331514006),(923,454914145604108324),(924,1148519072331612310),(925,1013428677844287638),(926,124808865153093),(927,27203708975707366946603028),(928,140204712976541),(929,1179697),(930,69827176415287),(931,1040449722765156487),(932,563003286044147789),(933,6789217066326523355284),(934,1148536666665304214),(935,846777897163399315),(936,117110136283270),(937,139104999612573),(938,139100838830254),(939,105015844151461),(940,8781695141206178586793),(941,55528894308372),(942,824258248953725052),(943,140200551833772),(944,15301845101),(945,138544975421525),(946,136904768397481),(947,55617339782617703566205010),(948,860291444757594268),(949,950360688727212182),(950,46733808001044),(951,1318960),(952,8523849820),(953,136901613240372),(954,16845348956),(955,69822679760934),(956,55528894382121),(957,2751774756),(958,140204713132223),(959,572010484829143110),(960,6510329888),(961,69825498636320),(962,83023128215684),(963,9408839333338694475817),(964,77078245444448225459585062),(965,6509953053),(966,140204511453359),(967,6510313504),(968,55531511914578),(969,34088551882790),(970,75264413966151874183225470),(971,140204713033950),(972,9664012297),(973,27203708948694015183831046),(974,2140029502323630850052),(975,9298203974172413624516),(976,139100905971886),(977,15905456176),(978,13355319364),(979,563003285104230429),(980,846777896962129972),(981,68726255386672),(982,100615448477828),(983,3691421732),(984,178676679950412),(985,68726725320772),(986,68726725320740),(987,828762948898160788),(988,7248412713),(989,9335174024612942618772),(990,1126021967331868829),(991,9335097462319832735908),(992,69822679785510),(993,30240126844950),(994,495452588020785190),(995,6510256157),(996,454917442998018089),(997,486444290798026772),(998,486444291267928132),(999,828762948898046100),(1000,99516339626118),(1001,1126024165750956215),(1002,68727664812117),(1003,116556622151777),(1004,69827377766485),(1005,27113021565),(1006,7010591510958058078358),(1007,9334881264245931221125),(1008,69827377856604),(1009,6510329948),(1010,91817744195637),(1011,1139534965237235890),(1012,53332018634781),(1013,136901614182452),(1014,9408979025751650697406),(1015,136904768413877),(1016,507945),(1017,8523276329),(1018,69822679752751),(1019,70126220505421030774947895),(1020,136904768676053),(1021,335904),(1022,15053115181779588407374),(1023,4649007398023202455628),(1024,136904768757975),(1025,140204578291884),(1026,2751774728),(1027,6510133256),(1028,8389607469),(1029,572025880340578353),(1030,120411020517526),(1031,55531511914516),(1032,38085258954455229361668140),(1033,1026920776303419446),(1034,563017029805252677),(1035,9408668240540568223894),(1036,846777897297813668),(1037,1040433780048076967),(1038,8449437548707872874653),(1039,1121496924677243028),(1040,6510133316),(1041,68725651447876),(1042,55531042111558),(1043,140202431103133),(1044,8560320698774472466596),(1045,436895897662758932),(1046,1121499673590669445),(1047,828761849185280148),(1048,9335178527110239469725),(1049,1121500773102297238),(1050,6509895709),(1051,108307600261140),(1052,6789226069124912496691),(1053,572008833883758630),(1054,436895898602676292),(1055,70126220757662195010773079),(1056,1148555359906676919),(1057,113263389155483),(1058,140204713132254),(1059,118761551708181),(1060,8560320698775009263749),(1061,1139511872942645421),(1062,17114832991),(1063,62870636653085369849487502),(1064,68725181407261),(1065,68725651185684),(1066,6789226060323852984340),(1067,1031443076219117701),(1068,1126024165952250003),(1069,7859114702455671259283),(1070,117110270566547),(1071,1040433780786299047),(1072,140203706269883),(1073,9187523500932721074310),(1074,986391683225854100),(1075,42041926823504789136312637927698980926),(1076,46732801359901),(1077,1013431976379195542),(1078,57732997103667068974366868),(1079,572025878663061559),(1080,118761551200325),(1081,972895731307806868),(1082,1787980734951243780),(1083,140202833805469),(1084,562997787881807901),(1085,1121523864994226360),(1086,60480052420678),(1087,495452589698629654),(1088,136904298913976),(1089,959367338091946117),(1090,7674638264415596716168),(1091,69827176489054),(1092,562996688168656916),(1093,136904298897592),(1094,1044962122512515238),(1095,1121523316177813670),(1096,6936754982421794029713),(1097,77077544414117043620905126),(1098,8302007728900404797638),(1099,972895730301067411),(1100,55531041751060),(1101,140204511600830),(1102,56631627227183),(1103,68727664713757),(1104,69827377668125),(1105,1148554809681158351),(1106,7342632904285098229892),(1107,139654017376430),(1108,6936754985170774499476),(1109,463922444504588329),(1110,8781695141208258961583),(1111,69521019982603231002017926),(1112,69825901404198),(1113,67627347927110),(1114,69827377872990),(1115,8389607525),(1116,1071983720074371111),(1117,1040455769877504071),(1118,68726255288356),(1119,4726373431238916359465472586301590),(1120,4563542024),(1121,8523251547150365376687),(1122,463918595072901142),(1123,56631157776406),(1124,846777897163235461),(1125,10847144917140509089798),(1126,1044962122310688903),(1127,69827377815646),(1128,1022420481855627428),(1129,1022418282630906004),(1130,43985028849681),(1131,8523224525002509566087),(1132,60480052453414),(1133,67102135271650004267352209),(1134,1135011021691650204),(1135,8449437547608159715461),(1136,1076461478293684399),(1137,9408978992213794414773),(1138,828762948898250902),(1139,76473819184913246393303190),(1140,6789226060328819548254),(1141,69826236964912),(1142,1148555358832672879),(1143,102266125279367),(1144,77078356093358340113072273),(1145,7248150545),(1146,56631627538470),(1147,626473528497010440557682827412),(1148,6494006103054195196039),(1149,116558702747783),(1150,1121500773102297223),(1151,1179729),(1152,986376289861664908),(1153,1139548160316448965),(1154,69827377872958),(1155,53198971783202859289526405),(1156,140202632134828),(1157,1130507972356915350),(1158,63777626210742464689619076),(1159,76473782530140620585607378),(1160,117112082432069),(1161,68726255165481),(1162,4361173682034490242070852326752391),(1163,9261305965378909757502),(1164,69825297080375),(1165,846777897163571333),(1166,3136320334185749331972),(1167,6510116872),(1168,6936804533558808641621),(1169,46733808017428),(1170,136903627808952),(1171,31131979875570177766735876),(1172,140204712902846),(1173,8560329705971109429296),(1174,91812442480676),(1175,69825498669118),(1176,224306882363473),(1177,139104060145843),(1178,1130522268155822230),(1179,495452590638030889),(1180,1148517422460141725),(1181,1121522215793655977),(1182,139102919516317),(1183,118209647976595),(1184,47832917008403),(1185,8560320698774942154901),(1186,53332421550148),(1187,572010485097168925),(1188,1148540514956067020),(1189,1148555358362910831),(1190,139100369043628),(1191,108313439338637),(1192,139102516584605),(1193,122604070322238),(1194,463924642386993193),(1195,972894631594729629),(1196,69825901404230),(1197,247725470047715335),(1198,15905701968),(1199,53199119357155448965939336),(1200,779215654804922503),(1201,53332018831392),(1202,8523849829),(1203,68916630976868551216070813),(1204,8389361723),(1205,14429642884),(1206,69827176046639),(1207,623991905946860888497117528197),(1208,9150431836806961201300),(1209,140204712902839),(1210,968374535333134468),(1211,118209782145156),(1212,1148519072331612183),(1213,56631425687559),(1214,56631426277455),(1215,140204712845487),(1216,140204712845495),(1217,1135029716073300092),(1218,59380540940356),(1219,47833319546887),(1220,9334899277542714024004),(1221,8523595835),(1222,8191340761509778399382),(1223,1148555356684542047),(1224,118211795779732),(1225,1022421581367271574),(1226,68727664844845),(1227,8523309088),(1228,1004420926618452022),(1229,108312969494662),(1230,68725651152941),(1231,8523251546600273789063),(1232,968391031027835037),(1234,968378385771675814),(1235,972895727079120967),(1236,495452589698506793),(1237,1837521980522930254),(1238,69826370846779),(1239,463926291520200745),(1240,1013408883010084885),(1241,999917329072046230),(1242,50583642480708),(1243,1139540459775164573),(1244,1031444175731146949),(1245,67103352950408152362049574),(1246,6494042131851214160008),(1247,486444289656987689),(1248,9408911461862038290630),(1249,1824027674583752780),(1250,1783495277937418316),(1251,1004420928631717972),(1252,136903627808916),(1253,1148536114828992690),(1254,828762948696719399),(1255,110621361560689984376537134),(1256,123159329734855),(1257,1130504673687797908),(1258,999917328869679127),(1259,70126220933327874010955926),(1260,131407076245695),(1261,1148557008637247694),(1262,8523395679932774531204),(1263,7564011834922329342097),(1264,7674638264415596716172),(1265,140204511707311),(1266,1040432681274720431),(1267,7859141737249454276765),(1268,6493974569610130817159),(1269,53331616104480),(1270,463926291117498400),(1271,130307430326404),(1272,56631627604047),(1273,463924644199129120),(1274,56628540227631),(1275,463901001544548359),(1276,56631426162767),(1277,7674638256168252850309),(1278,1148538315999994054),(1279,88255311515560969450618884),(1280,9408961004756541432034),(1281,131407076188294),(1282,53332622442513),(1283,828762947890700311),(1284,69826236964944),(1285,55531042029576),(1286,8389435484),(1287,130298906689604),(1288,7248551953),(1289,69521204589670402033369222),(1290,6913015887),(1291,69825901346878),(1292,1062977070912282788),(1293,1121526065091354820),(1294,1121523316177084485),(1295,6457112614906776092808),(1296,100615448576132),(1297,12282159236),(1298,972895731307823254),(1299,55617339985305522233745444),(1300,1121527164602982497),(1301,136904701681848),(1302,69827176415311),(1303,55531914567716),(1304,9408884439714383716527),(1305,8449437547608159789189),(1306,7969961830873688367239),(1307,1040432681274720391),(1308,68725651120160),(1309,1126026915805282482),(1310,118761551708293),(1311,1139527816062607517),(1312,10469777449),(1313,12819292286),(1314,1148555358832812231),(1315,8191295734861366821014),(1316,1067452079008948356),(1317,53330475089949),(1318,140203706294462),(1319,140203706147006),(1320,56825896815999337094086789),(1321,14026653737),(1322,8302034751047723122833),(1323,1121518367436087446),(1324,1121520016703504534),(1325,131398552535110),(1326,69827176546359),(1327,136904701681880),(1328,1148541614534819985),(1329,999917878962176135),(1330,1121518367436087431),(1331,1040453574143393927),(1332,136904701305001),(1333,69822679760918),(1334,69822679785494),(1335,9408970018003512787175),(1336,1148555359369806030),(1337,1139548704904274066),(1338,1130525566757953671),(1339,118761551274131),(1340,16913375373),(1341,136904701313193),(1342,8523276336),(1343,140201759989950),(1344,1139540462594072772),(1345,1139529467276435661),(1346,1013431976446263453),(1347,4095641104608263618604),(1348,901137),(1349,138554371571901),(1350,999919528296767623),(1351,1121523315305283753),(1352,7382630441),(1353,16039673897),(1354,6510067741),(1355,69521425955105635693084806),(1356,8707908164913420738729),(1357,140202833592499),(1358,999919528296767638),(1359,1148518522240155798),(1360,1564720),(1361,9335097462319832473769),(1362,1450046),(1363,77077839584557265688633541),(1364,60480052314163),(1365,1031424932129874068),(1366,70126147164367078200475797),(1367,139104999612590),(1368,626467482133711239657792110737),(1369,99515802632220),(1370,1837528577726980174),(1371,38386715538020300621275180),(1372,136904768757973),(1373,71335183677961894102401192),(1374,88859848212345678522023942),(1375,1040457421293019305),(1376,68726255534148),(1377,68727664648262),(1378,1842018980395655174),(1379,68725986992196),(1380,959366236768223379),(1381,1148557009173799084),(1382,139104999694510),(1383,309521885564075998830773026822),(1384,10847144930335655264275),(1385,855785096552456327),(1386,8449626711987856973988),(1387,16617114660564635238629881849370001412),(1388,563000534513369133),(1389,16040902799),(1390,4612176960270029504558),(1391,56630687997974),(1392,42041865976272350296857723893738905687),(1393,950360688592978068),(1394,8449563661043385147557),(1395,9335097462319832539309),(1396,794641),(1397,59928753053766),(1398,7382769712),(1399,30830560059390264262836228),(1400,1130525566690705558),(1401,77077802650529023699435670),(1402,1130525566757953686),(1403,563003285574426644),(1404,6510313489),(1405,131406002446470),(1406,1013429776953229457),(1407,27113021472),(1408,1121522215793647785),(1409,138003005079700),(1410,118761550553109),(1411,140202833805472),(1412,4575224928077240205340),(1413,14026309640),(1414,824258248953725061),(1415,1139523418150256797),(1416,454892702778163205),(1418,1040432131183337622),(1419,178674867822636),(1420,1126026365982359730),(1421,139101979844796),(1422,136903694672053),(1423,43985162919943),(1424,46732935602205),(1425,1139548158437064877),(1426,56628540219439),(1427,60480052543575),(1428,60480052568151),(1430,7858979559828005453894),(1431,1148557008368713906),(1432,4649011904371877331020),(1433,6778675277),(1434,1148538315932745878),(1435,47832447107091),(1436,1148557008503054496),(1437,75564874335436931207626906),(1438,83021651173429),(1439,29140413947945),(1440,9408884439712303276198),(1441,3320796782121629925382),(1442,563003286044188752),(1443,37480242601799905454964764),(1444,9408852905719624155286),(1445,5369094183),(1446,69825297277007),(1447,123709488275652),(1448,37480759142159166646894668),(1449,10256777048639016419346),(1450,69826371084375),(1451,8302034716959037333646),(1452,38386900045993434027507756),(1453,123709689569425),(1456,53332622811168),(1457,309514329703929954547395837996),(1458,119311306784854),(1459,30829305680793252013326340),(1460,56631425810439),(1461,136903760986196),(1462,1071983720276615337),(1463,125347882672148),(1464,15717659148632992979664900),(1465,30225101070441715888963590),(1466,17531416839961858464342022),(1467,222105040134176),(1468,85770296336469),(1469,53332153065540),(1470,999917878961954963),(1471,16980476083),(1472,116010960257179),(1473,382836208453361669),(1474,103915929854108),(1475,55528894382125),(1476,8560329707623531487365),(1477,8560329705974398263431),(1478,1918587497101152796676),(1479,1783478785128718412),(1480,9408965508355497320620),(1481,222855504344242878904793227270),(1482,9408961000907847622825),(1483,959382182505652357),(1484,563005484463202345),(1485,117661570228361),(1486,81917307691044),(1487,589329282504680839952236593287),(1488,463904850171043881),(1489,69827377815614),(1490,7248404528),(1491,60480052453427),(1492,463901001410486280),(1493,56630687957060),(1495,68726859538480),(1496,423386199232012307),(1497,8560320698774942154884),(1498,9187491977934352736390),(1499,118761685950597),(1500,67103352950426848959185046),(1501,572017632728506430),(1502,855785096552554662),(1503,10773132750418941878293),(1504,69825901371440),(1505,463926292661051433),(1506,56630687752199),(1507,161082346160172),(1508,68726725238869),(1509,140204511600823),(1510,140203706294335),(1511,454892702509727750),(1512,11073396786),(1513,1040455773099253903),(1514,8523849836),(1515,69827377815607),(1516,60480052510807),(1517,69825498677335),(1518,4021845121114304888878),(1519,126457663250575),(1520,55531042127892),(1521,69825901404247),(1522,3959857188),(1523,572024229798355023),(1524,69825901322327),(1525,8523726907),(1526,143617668984422448746939432964),(1527,8389492795),(1528,8818399452329718177942),(1529,1783495278876639276),(1530,855784546662424726),(1531,117661570228375),(1532,68726389776469),(1533,507949),(1534,60478508638253),(1535,7382630445),(1536,1564704),(1537,68727664918605),(1538,1013431976379195575),(1539,222109872152620),(1540,572017632728367166),(1541,116561924366483),(1542,16913301631),(1543,67627347927078),(1544,69825901346854),(1545,240189082819664412155060797484),(1546,27203708975712865108738092),(1547,14647106637931078631428),(1548,1783460090746355756),(1549,279253417023840293),(1550,56631426015279),(1551,7748456756011550802067),(1552,55529028624425),(1553,14647097629632178044934),(1554,6375989296),(1555,16039813168),(1556,76170886956420412948971652),(1557,1139542110183596189),(1558,140204712927415),(1559,1148557008704356559),(1560,15089828495700107870212),(1561,52232909922372),(1562,69521425837986203972141206),(1563,124801818337348),(1564,37480242601799905253621788),(1565,1031429330310701221),(1566,8389361755),(1567,8389353557),(1568,8389435477),(1569,1044962118283944007),(1570,9408915964910768808070),(1571,77078245408419437501218966),(1572,123709488275589),(1573,16039813161),(1574,382835107867820037),(1575,68726255525973),(1576,7248412689),(1578,1139511872942481555),(1580,824256600089084054),(1581,69277554475036),(1583,60479649480721),(1584,217707195015209),(1585,10469777441),(1586,140204712566958),(1588,8560329705973257527431),(1589,14026637353),(1590,26391030702085),(1591,30225285519868054475153412),(1592,2400521),(1593,55531041890345),(1594,7859159740101682143365),(1595,2324537475457372700676),(1596,13429788191944442880044),(1597,140204712566812),(1598,7248404551),(1599,8781695141208057848015),(1600,77077581330138582339649705),(1601,1783494178157273166),(1602,29140078370836),(1603,8191286718314249896081),(1604,8301967182756507205777),(1605,69825297104943),(1606,8523276320),(1607,7305658333200229924999),(1608,243207025671061508),(1609,9335083949870810767524),(1610,76775276074692848965296169),(1611,108307734478855),(1612,125350030254121),(1613,136901614297140),(1614,1040432131183337607),(1616,139105000005837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbac2d88bdd0a99 0x19f24d1c2d5059e 0xb1409881330552 0x2e40838105085e) (w 0x1a0c1c2867f017e 0x92c34386950d16 0x15a154c03f016e 0xc8402bc139075a)) (q (w 0x179c2f485cb0c02 0xa74033442f8192 0x14ec552820a80cf 0x2d622f4c3530112) (w 0xb8c2f483550b0e 0x1e44d18b8703ce 0x19c07b86610d1a 0xfdc22e8469010e))) (q (q (w 0xf0c11a809f013a 0x1a1c01f80b707e2 0x1a0c34a83850496 0x38c1fb40798262) (w 0x188c2f884690782 0xe8c09c85ff0bfa 0x6c00983491182 0x9a403c842f0002)) (q (w 0xe14345803f0496 0x1e615481030d2a 0x10bc043c0190499 0x1a141188a6d01be) (w 0x1a54125803f00f2 0x1e615481030d06 0x3de2d885471659 0x1ff416286610d19)))) (q (q (q (w 0xe0c09f80f716aa 0xc8416786810cfa 0x87c111821b0426 0x2e417a85d905de) (w 0xe1405b83f1017e 0x1aa07bc69515fe 0x142c5c385510446 0x116434683a306c6)) (q (w 0x11a403386610c7e 0x8d404e83f708ba 0x2dc1f880c90786 0x192c2f685e5070a) (w 0x19fc09e869515fe 0x1a1c2ca807901ee 0x1a2c01f86830496 0x11a41e083f680cf))) (q (q (w 0x38c1a483a30c7e 0xc000801b0026 0xe1401f826900ce 0x1a5403c8aff0bb6) (w 0xc64686848007 0x322001c0790d2a 0x2fca033c5cb0bce 0xe8c2a8854f0a26)) (q (w 0x19a035c64318c2 0xa743534079810e 0x1a1c01f80b715c2 0xe7c31f40878496) (w 0x2bfc5b084a1128e 0x19b403c40e3826a 0x1a1411882d31282 0xfc071867f010e))))) (q (q (q (q (w 0xc23286830496 0xf0c5d840038d2a 0x21e09d811080f3 0x1eec34584fd107d) (w 0x1b6a071c24b0d0e 0xf0c1fb40f78642 0x1e2c088c0671922 0x87c636846501ee)) (q (w 0x1a2c07186810496 0x2dc12586870f76 0xfc001869504d2 0x5bc621877e81c7) (w 0x11943bb87050b72 0x1a2c34a84fd05a6 0x2dc12586870f76 0x19a154c6850462))) (q (q (w 0x31b4070809d1496 0x1a0410f82d314da 0x1eec34586950552 0x1a1405b824b0d0e) (w 0xc341803f01c6 0xb640b887928007 0xaa6215800281c7 0xfbc2ee83b9192d)) (q (w 0x117c226834b07d2 0x4d43c084a308c6 0x23c433f80bf0172 0x1a1c05b8ae90cfa) (w 0x19f205fc3a90496 0xa742b58ae91562 0x92c34380b707d2 0x1a2c1f8841f017e)))) (q (q (q (w 0xfc34180030552 0x107c05f86811482 0x1a2c001803f07e2 0x17da05fc6830552) (w 0x117c0f582cd089a 0xbbc25181cf08c6 0x4d4126878105ea 0x1a32162c3a90462)) (q (w 0x1a043bc878d1372 0x23c41f780870792 0x19f4162867f07d2 0x1a1c1f8841f15d2) (w 0x8c434585890496 0xaa4001803f016e 0x2fe34180bf0d0a 0x1d0433f81350941))) (q (q (w 0x1eec34583a9109a 0x2fc001803f016e 0x14a01fc24b0d0e 0x14e19984f7072e) (w 0xfdc1e0887500d5 0x2fe03e809080d7 0x72a154c0e112b5 0x2dc48842c5962a)) (q (w 0x94a190c75b0cba 0x211a1b1c65d160a 0xc541f3439f8ac6 0x15942c682c48857) (w 0xb162d485a50a36 0x15b2217c3c907cd 0x16243be44598792 0x16c62b183e68b0f)))))) (q (q (q (q (q (w 0x1a3a2e5c17911e9 0x28f421545db9652 0x1da429f85c68857 0x2ac06c45e5970a) (w 0x10ae2b1842a8bd3 0x16a42d289ef0b61 0x180612c80d70bfb 0x192e10f87990359)) (q (w 0x198634f8a830855 0x10ba353c4190e3d 0x16c2217c58b1206 0x131e2d485a5098e) (w 0x17864dc85e11501 0x131e20c84c71571 0x189238fc47f185d 0x1134251474185ae))) (q (q (w 0x83c17947698742 0x168405b8b02841f 0x31b4088477d8eb6 0x83e16a820e8eff) (w 0x1b9435583210d65 0x162422e85c48643 0xbd410f86ab0f02 0x1862359c2ef0596)) (q (w 0x158c190478b8a0e 0xc863c587230b42 0xc843c5c9510cfd 0xc8635981350d02) (w 0x25cc2fb82cd0d41 0x7ac355821b074a 0x1dfc5b786828d67 0x87c53e824b01ee)))) (q (q (q (w 0x1a042328783026a 0xc843c181350f16 0xc8603c806681ef 0x1d9a3bfc5571459) (w 0x1bca3b3c8870aaa 0x16923c5c8870aaa 0x14f432445b18b62 0x14944ae87228c93)) (q (w 0x117c2e386b30ffb 0xb2c3c0845d08c6 0x1e0c35582f505de 0x1abc2e346b38ff6) (w 0x141c28c854d0a4a 0xbb416586950e46 0x1d9c34746af843e 0x1a144a88003053a))) (q (q (w 0x16ac2328a7d0cfe 0x4d4340821f0d5e 0xe07b856f0d66 0x6f2357c1f705b5) (w 0x1ace17a82ef0436 0x19b23b3c0791861 0x1e42ee87670e32 0xe94226849c8ecf)) (q (w 0x14a41928728874b 0x20fe476854c889b 0x26fa426c39b0941 0x85417a48758a1a) (w 0x135c25b8502910f 0xbdc283814509aa 0x17446a8551035a 0x10f424f48c18442))))) (q (q (q (q (w 0x2adc2db48d588be 0x130c26285530a1a 0x1d9c180891f002a 0xe145ed843d0696) (w 0x18fc35943a5874a 0x131606f8c16887b 0x1d9e17782cb1251 0xd1c1a180170611)) (q (w 0x23c6166861c91db 0x23d64768631171d 0x19c22dc3c308b5 0x173a481c31f178a) (w 0x5c02f85e308b6 0xc7c5e28343068e 0x256e3b4843c88b7 0x3544ab871107dd))) (q (q (w 0x11743b34957883e 0xea422d47678f02 0x4dc001819f12bb 0x92401f87670d1e) (w 0x26fe46a895a92e7 0x19fc16089570b4d 0x1a0c3c08463137e 0xc249856f07e2)) (q (w 0x1a0a4abc9730b12 0x25cc4ab813518f6 0x1a341d2867e92af 0xfc3fb84fb12a2) (w 0x16e41fa84db0d1e 0x1194169883b0e0a 0xe964ab80030d2a 0x1a541d286df0d09)))) (q (q (q (w 0x44236fc78108ca 0x1fde127824d0032 0xcae38c83fb0656 0x15742ac897b0fed) (w 0x1a0c34786f30656 0x4d41d2824b007e 0xa4451f432b8dbe 0x3c10689068e33)) (q (w 0x2b6c07380ed0a9e 0xb9c4208c470a4a 0x119424c86950b12 0x1c6401f832b08ba) (w 0x4d409b867f0cfa 0xc34286df0262 0xcf45694003874a 0xe9601f868e8657))) (q (q (w 0x12661b38365099d 0xae411f87110ad9 0x1a3236fc5891902 0x1a04342868f0b96) (w 0x1c6609882ee8e23 0x12aa001c0030d15 0x14945e647f7827e 0x1c8c283854d05da)) (q (w 0x12aa483c21f0d2a 0x2a4422e83990ede 0x87c48385270f16 0x1dbe34780030d02) (w 0xa3a413c3c9104d 0x151c22d495781da 0x25ce1f987148a8f 0x18842ec84c513ed))))))) (q (q (q (q (q (q (w 0x285a4dfc2cd037a 0x285a4f7c95907e6 0x25ce293895912e6 0xfce2a983f309b9) (w 0x19d409e834d0bc9 0x1cbc3398b390906 0x27bc53645e58b12 0x9242f2869505a6)) (q (w 0x14942ed45e58d1a 0x1a54241879713df 0x2dc2516c68d05a6 0x261417681cf003a) (w 0x28fe39185070982 0x250451f89730d29 0x2f1434685e5145a 0x1796001876f033e))) (q (q (w 0x1a5433989ef1595 0x17962f2868d0d0a 0x179434685270bb5 0x93400c89028bb7) (w 0x15322f2c2310cf6 0x2e42928b730436 0x19ec24185e50f2e 0x12ec12587230a0e)) (q (w 0x1fb22f2cbc50462 0x19ce2c487230a32 0x1794339875f0d09 0xc34a87230a36) (w 0x17963b785db033e 0x29b438783f3142d 0x23aa1f9c52705a6 0x184c10d86230a26)))) (q (q (q (w 0x138c01e818116ea 0x2d5418f838510fe 0x1c3c16a82cf0a4e 0x149c1f98b270aa6) (w 0x6062f2876f033e 0x23fa1f9c5271775 0x14942a583990fee 0x253417484830b8e)) (q (w 0x1a5439187310a0e 0xfca2f2c6830a27 0x3a1f9c5e505a6 0xa4406782bf0656) (w 0x1a145558883018e 0x604001868307e6 0x6fa0c0c5db0ede 0x60434741bf8466))) (q (q (w 0x2c52195c03f0303 0x1fcc2f243f39446 0xcac00182490d02 0x1ac23489a28bb7) (w 0x3b4073800f0022 0xbd458a82cf01ba 0x87c11e87a105da 0x26242b189108bcb)) (q (w 0x6042f286738b4a 0x1a343428907070a 0x176c001832b0d02 0x1cc648386808bcb) (w 0x3b43b7caa1051d 0x1fcc342823d032e 0x1cc4340800f043e 0x6042f280cf01ae))))) (q (q (q (q (w 0x255a2f2c0030656 0x144c00147ed832e 0xdbc04a45138656 0x19d633a869f0b42) (w 0x219c1f6894f0129 0x19f404086750ac6 0x206c10682230262 0xae43d08a7d05de)) (q (w 0x1a344a88673057e 0x18433e467385a6 0x29f410682230362 0x10f20d8c25d04b2) (w 0xd4c09483550262 0x12c199845d08d2 0x245c5398745009e 0x6c42d2857b0b16))) (q (q (w 0x33c06b800f031e 0x17940c082d30ce6 0xcac001838512a2 0x33c510404b8a26) (w 0x1a1431488830eba 0xcac0c085950096 0x95c0dc404b8bca 0x162444d41b1836a)) (q (w 0x6341488bbc8373 0x144e04e806684bb 0x13362d384cd04c9 0x4b22f2c31109a9) (w 0x1ac1f6845d1702 0x3b400780110622 0x2f4c58a80dd01ce 0xbb409882cb059e)))) (q (q (q (w 0x87c1c2823d05ea 0x12dc1f887310d0a 0x12c001832b0d02 0xb0415c85db0302) (w 0x1792001c32b0f42 0x8f41f9406b82d2 0x327400743f38d42 0x21644cf800e8c53)) (q (w 0x72c2c682dd1446 0x12dc35083f3047a 0x18a21f9c1810096 0xe430985cf0136) (w 0xe634284d903ce 0x169c28384c91255 0x5bc01c81cb0b1a 0x6b40d3805b00b2))) (q (q (w 0x12dc342821f047a 0x5a41f981450302 0x25c4195804b02ce 0xcac2b785db0006) (w 0x64c4708b9e8007 0x9643d08685001e 0x60402584b704aa 0xe619580d7019e)) (q (w 0x1a1400780ed0589 0x176c01c80d7019e 0x12c0c0832b0006 0xe602a8b0a8007) (w 0x1c340ffc1ff0369 0x95640d81cb119a 0x2040d88039003d 0x4cc176867d041a)))))) (q (q (q (q (q (w 0x19fc16982ef0262 0x1cac17b82c10d2a 0x13ec55182b91036 0x7e3d08685096e) (w 0x90411f8255001d 0x23dc00f84cc8073 0x134436f8c931556 0xcac0b0872b0072)) (q (w 0xc27d8b891546 0x7e0c0804b096e 0xe4268859f0ad9 0x12dc27d8aa302c2) (w 0x19f403081b48073 0xbbc1768133041a 0x58434a867f05a6 0x31c342818f09f6))) (q (q (w 0x3541f1800f0072 0x2e2436f801f019e 0x584268872b1546 0xc19584fb096e) (w 0x1e2a001c1810096 0xc348401f88ca 0x141c17b877c8073 0x12cc0a684c10986)) (q (w 0x1a0c340868f0d1a 0x12c3f787108097 0x17da025c0390a02 0x92401f4181859e) (w 0x3de07b868a8363 0x222c3dd8601007d 0xe407b804b0832 0x2d9c0a8824c8097)))) (q (q (q (w 0x1e4c4a0827301c2 0xe4429f40f78462 0x104410284ed04ab 0x17142e385631216) (w 0xcae10f854c858b 0x237a1f9c14d145d 0x238c39744cd81ae 0xb2c22e85b88bb7)) (q (w 0xa22314c28d1772 0xee4208467381e2 0x1a7e1e384208ceb 0x2fb2350c015034d) (w 0x141c2cc46df82e2 0x320c22180668e1b 0x129a388c5d30c86 0xfd2240c481148e))) (q (q (w 0x129e4fc83770ab2 0xf72398c44f1419 0xd441db42ff85fe 0x12a409f84a5069e) (w 0x1df600186868ebb 0x13da028c051051d 0xd4a3ddc4b710be 0x11e452a47ef870e)) (q (w 0x1d76239875c8fef 0x217e233852d0b71 0x219e29b832f09dd 0x2336288850916e5) (w 0x13ba471c47b1251 0x102a47bc4b709f2 0x240e2b1857b12a6 0xd2a088c3210221))))) (q (q (q (q (w 0x35431343218876 0x91407580b4920f 0x92c35a40b5879e 0xeb446049118d6e) (w 0xe0c3348516922f 0x19a627c84d28a2f 0x24ae2c0857f15b9 0x5142ab870d09ad)) (q (w 0x2f82386c253049e 0x25221f9c3f30ab2 0xecc54249498916 0xf0421283f4929b) (w 0x191e1ae864692a7 0x255e284854911d9 0x1e5a396c72d08d9 0x9b43ff497388f6))) (q (q (w 0x267e28c84d49313 0x8c405e80c5000d 0xe4c1cb8af2800f 0x2f46114397825e) (w 0x5fc19184e29347 0x27be1df83da82ff 0x21fa4fcc3870671 0x281e2938ba3140e)) (q (w 0x1c024d6c2d71359 0x208a516c2f90a1e 0x11ec43543418682 0x12bc08585fc947f) (w 0x17f633b866101b2 0x2222520c5090f65 0x1672444c4550806 0x202c53e4a4787ae)))) (q (q (q (w 0x17f2405c57d05a6 0x3c446d45fd8826 0x16a458a82ba91b7 0x11445164a4b96fe) (w 0x13bc102854088a3 0x10541f54a2d89e6 0x2956039810c87d7 0x17aa539c0b707dd)) (q (w 0x22a2540c809029e 0x22a60f184d503b6 0x2a0e1d4845f0939 0xd4a542c55507f1) (w 0x12dc197856d086a 0x1ac54589709543 0x2a9625b8aab02d2 0xac612b82b109a9))) (q (q (w 0x2aae56483cb0565 0xf6222cc58f08b1 0x14b445a4ab18776 0x1892565cc83184a) (w 0x20e2569cc071916 0x69c126868502de 0x92414e814714fa 0x22a41cc56f033e)) (q (w 0x236c14785d50112 0x4c423e80f1025e 0x8f417682f50596 0x1a0c53e81cd0d0a) (w 0x2c244c58ad31072 0x2a42044c68b0cfe 0x190c41cc52d073a 0x1a24044844108a6)))))))) (q (q (q (q (q (q (q (w 0x552044cacb0142 0x8cc126824f018a 0x21a4061876c8883 0x12cc60e89ec8187) (w 0x1064353867693db 0x2b2e0bc87c28cef 0xe3604c838d011d 0x22da570c21f15d9)) (q (w 0x14242604af38aae 0x2c261e383ea960b 0xf1c018802d07d5 0xe441ca840e8063) (w 0x2256197889487d7 0x2ad655e861b1569 0x16720e8c1d105e9 0xb1c08a4abd8a22))) (q (q (w 0xf1c39d42c7821e 0x2c2e1ce8b468e77 0x19a254ec4731539 0x121c4dc4669896e) (w 0x12d618884b49627 0x23da593c1cf04a5 0x19723cac4b70f2a 0x17fc09c465d85ee)) (q (w 0x25ae4b589dc91ef 0x17a206cc00901b1 0x1cec33b85fd019a 0x1302066c4171892) (w 0x130628688eb039e 0x1b7a2fec3351469 0x85c2a8473b846e 0x277607d810c842f)))) (q (q (q (w 0x27f64fe8a8d0671 0x1c1a546c0f10821 0xe1e1c583870e26 0x27da595c5271811) (w 0xa0c208497b92f6 0x11ec4ed42838ad6 0x20f617c883c93b7 0xd0c1a4803b0659)) (q (w 0x236e09d88da93ef 0x2ce6233839b0939 0x2d1e25b84fb1715 0xa2a206c3350819) (w 0x295a5aac24501d6 0x10323c2ca650f0a 0x3406c4a5781de 0x25603e809481b3))) (q (q (w 0x26425aec58f14e1 0x16244224b5f8622 0x28f43c289c8908b 0x15025b3c3c7082a) (w 0x13ec5514b71840e 0xdb41894aa3896e 0x14243e5402b8056 0xe742fb436d85fa)) (q (w 0x129e1ba84a68f97 0x75e15381d703f9 0x7f64048557167d 0xdc25bfc50717a9) (w 0x177a038c30d00e2 0xdc611e82610502 0x22b4103c207051d 0x2bec27945df8326))))) (q (q (q (q (w 0x2bee1e7800d096e 0x8f4153827d04c1 0x1be412b8bb2854f 0x158c00584b7056a) (w 0x2be05783cf0796 0x2bc1538afb09e1 0xcda057c4b7015a 0x13c4147839101d6)) (q (w 0x15b4157800d09e6 0xa9e25b823d015e 0x2ac37c825b1285 0xabc1538371019e) (w 0x2bc2b682b30556 0x250a057c23d096e 0x13440f08265019e 0x12dc0c981cb02ce))) (q (q (w 0x2dc2153c0af047a 0x2b4147856d0b7a 0x13cc1c8823d0156 0x2b625b82a709e2) (w 0x59c26881e104c9 0x72c07385de854f 0x12dc05780ad054e 0x177c2a040ad847a)) (q (w 0x13cc278804f0666 0x3c25b823d032e 0x28436340af815a 0x64c29088ac856b) (w 0x5a44a182650f42 0x8f425b80af0012 0x148c15c81ca815f 0x250c18782a704ca)))) (q (q (q (w 0x3c0b484d309a2 0x12dc27888ad032e 0x2cea199c0ad047a 0x14e43af80b30f42) (w 0x2b9c0578b2f0b12 0x2be199823d096e 0x148c3cf8ae509a1 0x200c2b683d3069e)) (q (w 0x2bc056823d096e 0x59c4a182a68167 0x13ca1b8c23d096e 0xccc25b8197114e) (w 0xdc405980ad001e 0x134418785228167 0x12dc059816909a6 0x13ca057c371015e))) (q (q (w 0x64c29d85df17ee 0xccc11e84b7015e 0x2ce0b4800e815f 0x21240074333832e) (w 0xcce0cb83330797 0xf2e00781690795 0x2b425b833309e1 0xf8c2694333815e)) (q (w 0x1d7c2b68167054e 0x177c14788a70b7a 0xf2c0cb84f3009e 0x2bc056823d096e) (w 0x2b41e540af8666 0xcd463442a7896e 0x134415c85228667 0xbc4cd830f04ca)))))) (q (q (q (q (q (w 0x134a1f1c4b7001e 0xdc40e583e30166 0x2b411e84f30326 0x12dc0578333054e) (w 0x15b42cf852287c7 0xc3c1328353079a 0x5a426984d11286 0x2b411e8371001e)) (q (w 0xcbc25b8333054e 0x164a056c0af07c6 0xabc28e85190ebe 0x30ec26a40af869e) (w 0xcce12d80b4854f 0x267a1b8c3cd0fcd 0xf8e0b48353061e 0x17644da821f0111))) (q (q (w 0x1643cd86950ba6 0xe741d4868100b6 0xbdc34883450686 0x2cbc28c82a70136) (w 0x3ac1e78353051e 0x12dc1b883e3001e 0xc5c27d84f9047a 0xcbc19a80ad09d2)) (q (w 0x141c2cc86928113 0x5a4187857b09aa 0x3ac202800f0ada 0x13a411e84b7051e) (w 0x26e0448335015a 0xa9e04d851d0679 0x14860b4830f09a9 0x2d5411e827f153d)))) (q (q (q (w 0xf3c2b682af0b26 0x12dc1538521001e 0xcd405684e9047a 0x26e04d8089069e) (w 0xbc153ca8b09a9 0x22940b488df1236 0x13a411e84b716aa 0xe641a1402f815a)) (q (w 0x108416587190956 0x10c44d2827f0816 0x13541e682f70ada 0x8f425b816906a6) (w 0x2b4274831709f2 0x22404d802f065e 0x2a8419984d48863 0x10c40078313079e))) (q (q (w 0xbc19a823d096e 0x165a017c0890136 0x15ec3498ab308aa 0x9941a983cd0ada) (w 0xbc28384c91516 0x2b411e84b70136 0x1a1c044832f066a 0x2261258688805f)) (q (w 0x1a4404dc0a10d11 0x95c16082a68667 0x2b427c8332854f 0x2d5a017c687005e) (w 0x1eb2218c0fd08ee 0x59c19e828f009e 0x107a264c23d02d2 0x4041f7812d027e))))) (q (q (q (q (w 0x39c0078311054e 0xd441c9820b00d2 0x101c0278337069a 0xb8c143828f04b2) (w 0x13e411e84b70392 0x13a401784e509f6 0x2a943d64069815a 0x9640278337069a)) (q (w 0x13e411e8287051e 0x1a43d084e9005e 0x87c3404069815a 0x1a416582ed0203) (w 0x402034c0ad09f6 0xfb2080c0ad09f6 0x1d441dc82650996 0x8f406e804f07f2))) (q (q (w 0x2b40178069062e 0x2b4274823d0ede 0x1352034c6890202 0x2a8418580af0992) (w 0x3c0758ac9051e 0xf1c3a8856d16be 0x13a40178069066a 0xbe056823d096e)) (q (w 0x1a61e3830b07d9 0x10d4034848d06a5 0xbc0758ac90822 0x12dc11e83c70ada) (w 0xe542dd8b7080d3 0x65c20884f7051e 0x35c5af40af81e6 0x3c06780688203)))) (q (q (q (w 0xf1c2b680af0202 0x1a6017823d096e 0x2be0b382bf04c9 0x72c3dd8193040d) (w 0x293a080c02f047a 0x13544dc82e70a6e 0x2bc132859303c2 0x2aac21a810102ce)) (q (w 0x2164067823d1592 0x23843dd4207896e 0x81a153c2ab0396 0x1644449420781ce) (w 0x164c1a88540872b 0x101c2c78aa6880f 0x1ac007819709ee 0x99415e81e10562))) (q (q (w 0x12dc0e281c702ce 0xac6103802f047a 0x164c1a78aa51441 0x8f42b682070202) (w 0x132605684f9096e 0xa3c265c1691441 0x132415582af04ca 0x15b4103802f072a)) (q (w 0x992157c4b7047a 0x65c3dd82ab0166 0x2b415882af09ce 0x8f42b68207005e) (w 0x26e41f640b3896e 0x2bc3dd81cb0a76 0xbc059858b0b1a 0x2ce25b823d0ada))))))) (q (q (q (q (q (q (w 0x2cc41782a704c1 0xbc11e84b70ada 0x46409e84aa8167 0x29e41b383ef083e) (w 0xd4a153c2c91516 0x95c26a82a71926 0x99212bc3c91372 0x238429d82570996)) (q (w 0x12dc3dd81010396 0xbc05684f9047a 0x2ce059820700d2 0xa3c0b788050d01) (w 0x5a41b7803300aa 0x1fb4007806b09f6 0xc2c25b8207047a 0x59c56a4257815a))) (q (q (w 0x15043af87ec854f 0x8f40cb84f7055f 0x2cc0e4834d005e 0xac625b830b054e) (w 0x13dc292832b0d01 0x141c19e82570502 0xac4007806b11be 0xbc05684fb047a)) (q (w 0x12dc18582a7040e 0x8f40e482ae84af 0xa0407681008503 0x35c007819709ee) (w 0xd34103802f04ae 0x95e25b830b054e 0xd4a140c75f16e1 0x1fb2157c53708b2)))) (q (q (q (w 0xc34989050596 0x13e434886890d2a 0xabc2928069015a 0x95c017819709ee) (w 0x2ca034c4b7047a 0x2a94132851b0572 0x3c06b816900d6 0x8f425b825700d2)) (q (w 0x1a610380ad09f2 0xacc21a8b490b25 0x225c05a856d0842 0x28411e8689079e) (w 0x2b427c84b701ce 0xcca035c069005e 0x2ce05684f901e2 0x1a4c33f84550681))) (q (q (w 0xb2c1478193056e 0x8f425b826505da 0xa0414740b5843e 0x1540b7805309ee) (w 0x59c0d681a7001e 0x8f425b814502d2 0x1ac05980b5005e 0x139c2e14053843e)) (q (w 0x4043af8591051e 0x1a02035c0ad047a 0x14c05680b389f6 0x1dba029c0690d0e) (w 0x1a4c4448ab3032e 0x1a1c10f80b7047a 0xa9c1dc8836816b 0x14dc2de83530ada))))) (q (q (q (q (w 0x24143558b3500d6 0x13dc14785250596 0x222434b87d1032e 0x1a8c35480a10d4a) (w 0xbc11e84b7016a 0x2dc05684fb00d2 0x2224559406b80a6 0x284344869301e6)) (q (w 0x14c0358687016e 0x2b427c869100d2 0x1ae044868680a7 0x226029806901e2) (w 0xd4c15f8b1b054d 0x10842c684790202 0xf3c44b856d0822 0x1a4044806b06e2))) (q (q (w 0x14c05684f9005e 0xa3a05ac4b7047a 0x3c0cb84f716e2 0x224035837107c6) (w 0x8f4029802f00d2 0xcf2080c0b5096e 0xa3c3d085a30a36 0x158c11e84e70a76)) (q (w 0x1ac08084790822 0xbc03480530112 0x1e644024207815a 0x20c1d8809284af) (w 0xa0412b86808503 0x99411480270042 0x3c2d181690a36 0x5bc0c981970f42)))) (q (q (q (w 0x10442b1820709ee 0x1a4044806b08f2 0x14c05684fb005e 0x40405a84b7047a) (w 0x13dc0c98aae804f 0x9c210893507d6 0x1a4044806b0202 0x14c05684f9005e)) (q (w 0x16fc1474027896e 0xf8c007819709ee 0x22403583710916 0x8f4029802f00d2) (w 0x40601380b5096e 0x1d7c1f180db015d 0x1084471871f0ea6 0x9c2c48101081e))) (q (q (w 0x2240358371016a 0x13e4017806900a6 0x9e25b823d015a 0x2a6a017c29d0519) (w 0xba029ca9f05ce 0x107c1e384110b7e 0x65c27b888f00a6 0xbe55f8027096e)) (q (w 0x14e2b685bd051d 0xbe00780ed005d 0x2d22034c85110d1 0x1074210829d0ed6) (w 0x2afc01380ed005e 0xbe0078197111e 0x28c40ae83270395 0x1cd2044c4fb0c56)))))) (q (q (q (q (q (w 0x10744dc8089053a 0x65c19a804f004e 0x159413c889a815b 0x28041e98a2b00a6) (w 0x12dc056841909f2 0xbc0278335032e 0x292450d40ad801e 0x106c53489b90cd2)) (q (w 0xcd401380ad083e 0xa72017c00f005e 0x65c39a802714be 0xbe007804f005e) (w 0x222056c56b07cd 0x57464040b59372 0x14c1b5824309a2 0x2db427d84b70112))) (q (q (w 0x13c01780b507a6 0x3c1a98197066a 0x14e17e87cc805f 0x2262be85450b31) (w 0x3a05ac4f90f29 0x99c0b482610482 0x4062ae860481b7 0x2d8424f8b630941)) (q (w 0x9cc4658274840f 0x154c52d85c88453 0xe8c39642798af6 0xa9e1c2863e8503) (w 0x191c3f0835b15d5 0xfd41e082a6855f 0x4b2153c62516b2 0x11f460242b181f6)))) (q (q (q (w 0xae609f8c888567 0xe5a164c48b070d 0x34c25a43278922 0xcce2b083948657) (w 0xbfa1a0c2fd0e6d 0x67c48b42ff818a 0xbdc1eb846e86b7 0x29e40f182c6870f)) (q (w 0x2f540e987ae872b 0xf8e0e288dc872f 0x10762bf84250b35 0xb1c08a81db0065) (w 0x142402941db86ca 0x116620c8876886b 0x2a3a237c47b14c5 0x29d454b44b5852e))) (q (q (w 0x1dc2264c563069a 0xddc45a44cb820e 0x7dc271437986f2 0xb2425644e383de) (w 0x13962938936895b 0x1c2219bc3371459 0x27d44df44e782f2 0x13de0a585dc89d3)) (q (w 0x2d0a27dcc850ccd 0xf7c1ed83bd077e 0x148611e828a87b7 0x151624e898f0a9d) (w 0x137a14fc223053d 0xfba0bac52b02ea 0x2384026458b861a 0x165e09a87a68b1b))))) (q (q (q (q (w 0x1f4a2cfc55b12a9 0x17222d1c1cb1006 0x1722276c41109da 0x4dc50245bb984e) (w 0x16fe16885d68b7b 0x19d210bc511042d 0x177e4128be1062e 0x1e72315c35116b9)) (q (w 0xe4c5ef46758176 0x1a8e1ae88148d2f 0x11fe23a847f06a5 0xa92352c58f0b89) (w 0x8de2c2823705ae 0x99a080c1010551 0x1b22152c8d1155a 0x3062354c0030142))) (q (q (w 0x17b4064894105a2 0x640aa860f0c16 0x19b633681108c1f 0x1eba155c2ab0395) (w 0x2d3455b46ab9836 0x22ec2a746c78e0a 0x103400746c98686 0x19e633c8682881b)) (q (w 0x1c6a11cc2390e75 0x5145ce470981a6 0x1c6e23b87bc8e33 0x128a0fcc7f503f1) (w 0x1234546473786ee 0x114021828c8e77 0x1165f785f68087 0x1dbe5ea81d304a5)))) (q (q (q (w 0x1b5215ac2b50da5 0x92414c46a98d52 0x12dc62583fc8f2b 0x1a023cec4f90d02) (w 0x29a43ce47bb95c2 0x1ef62918aba8f3b 0x1a123e9c38b0769 0xfc344479d8f3a)) (q (w 0x1226244898c8fcf 0x5ac1a68009066d 0x286c334879f03be 0x1a2a0b5c4f9096e) (w 0x105c3ae41df882e 0x15ac202828e866f 0xc3e1878352880b 0x77e3ce81df14bd))) (q (q (w 0x28aa3aec5570b31 0x164c2b6879f84f6 0x1ef400581c707a6 0x5ac1a683510626) (w 0x13bc0138419176a 0x12dc27c84f1032e 0x28ec0e38592902b 0xd341a883e10f7a)) (q (w 0x13e425b886302d6 0x205437f827b0836 0x9c52f84bb09b2 0x13e4278819709de) (w 0xe445da427b896e 0xf4c3cf8a3a87c3 0x30a40e3800b080e 0x64c1a683510f7a))))))))) (q (q (q (q (q (q (q (q (w 0x13e425b84f3145a 0x1ef2005c419004e 0x229c0e28abb06d6 0x13e425b816b0016) (w 0x297c13d868b004e 0x30a41a7802e8017 0x228c1f0800d0012 0x106427c84b71402)) (q (w 0x9ee23a86a482d7 0x13440a2877b0d01 0x120c2e288030a3a 0x5bc13e827b06a6) (w 0x1a2c2ba816b09e6 0x12dc00588a31462 0x1e740ef8a5f09f2 0x9c0ef87e70d0a))) (q (q (w 0x2e3428a690d0a 0x3a0b5c1891681 0x1a120bbcc7502ee 0x1bec00741df94d2) (w 0x9f614b8c550582 0x1f4a1a6c9c315fd 0x244c341434f86d2 0xf4e58e868486d3)) (q (w 0xf4c34189130d01 0xf4e005868d03be 0xf8634684551419 0x22f405b8145103d) (w 0x1a041b482fd06da 0xf4c20c86870d1a 0xda634281df0016 0x12ba1b6c75d049d)))) (q (q (q (w 0x192c0a087f715fa 0x19fc20b8337029a 0x1a0c03586810d1a 0xda434981df0016) (w 0x1a64125869a866f 0xcdc149888104be 0x1a4c34281df0016 0x2204035425f86d2)) (q (w 0x19643ad43378526 0x40c340868d0d0e 0x2c12f83370d06 0xda4349868503be) (w 0x106458e80cc84bf 0x1a4c12f804b0d12 0x77c342800b06d2 0x97e0a68362819b))) (q (q (w 0x20b43a78a37001d 0x8f414989e5056e 0xd8e17288c2866f 0x22fa1b4c9770819) (w 0xf4e4bb8369048a 0x1a24489803f0d25 0xa4c341800b0d1a 0x101e0ef86810d0a)) (q (w 0x2dc343865d1611 0xbf4343440d98e6 0x1a32257c2f71612 0x77c340800b0ef2) (w 0x156c34282930d06 0x12be257868c89df 0x53425784ef0985 0x1a04005868d016e))))) (q (q (q (q (w 0xa4c341840703be 0x1a04346875b0d0a 0xa4c34181df0016 0x77c34042938d0a) (w 0x3c0cb876a880f 0x313c346436986d2 0x1a1c17e882a895f 0x235c33f80b70ea2)) (q (w 0x1a3407883370f9e 0x10341f944c3847a 0x10345db8686881b 0x1a342618683080e) (w 0x103634282930016 0x10341b483cf07a5 0xa4c34280f10af2 0x1964043879886d3))) (q (q (w 0x87c1f981ad016e 0x12bc3498683029a 0x18b40e2836916d6 0x2c261868d01e2) (w 0x101c1f882930d0a 0x1a1c0258688835b 0xda4489869286d3 0x1a3400581df035a)) (q (w 0x1ac34943698016 0xda41ea868d1732 0x77c340800b035a 0xf4e3c1869486d3) (w 0x1a241e9833718c5 0x12bc34943378d06 0x101e1d4859687a7 0x1cc433f440d8d3a)))) (q (q (q (w 0x1a1c4f3840d0987 0x5b41e9823d06c6 0x1a0c19b816d0d26 0x2c14981ad06d2) (w 0x1ed2005c68503be 0x2c345416d8a12 0xadc08a400b819a 0x6b610f8bae819b)) (q (w 0x1a4a0efc22d0bed 0x1d92116c24b15ee 0x33c132429389f2 0x10541f343378482) (w 0x29bc2e44363878e 0xf4e2c5835286d3 0xda629b849106d1 0x1d2c13085691729))) (q (q (w 0x183a206c29701aa 0x86c175821301ee 0x17bc56880c889df 0x143c2ce45698c36) (w 0x15a22c9c44b0b17 0x18fc1a586b3026a 0x64231845f0b26 0x15a6118824f049a)) (q (w 0x1c22c9c43b0939 0x3e4007806303b6 0xe54163810f12c2 0xda41a9407180ea) (w 0x209c17682cb00e2 0x4c409a8c6309de 0x15a4574867d0f02 0x165427e819f09b2)))))) (q (q (q (q (q (w 0x2dc124824d0d0e 0x2c34a8231049e 0x19fc15b840c80e3 0x76e395868d0e62) (w 0x2b02038c5ab00e1 0x1cc433f80d50e7a 0x28a4500868d0962 0x141c54c436989fa)) (q (w 0x113c398859d0d1a 0x76c1f2874b0cfe 0x12d427e83690a72 0x1a1c0388683052e) (w 0x1a54437800a80e3 0x7a407b407180e2 0x272453b865a83b7 0x1a221f2ca5706d3))) (q (q (w 0x1a1c01f840d8ff2 0x13be506868c807f 0x1c427e840d0d0d 0xa5c27e803f0d26) (w 0xfc55c868a807f 0x176201fc4fd0d0e 0x2e1c0de80e10032 0x9d459b824d049e)) (q (w 0x29ea038c2310f26 0x2024022403f807e 0x1a24054803e808b 0x1e01e80068153) (w 0xb4c53687c104a2 0x12bc34542518462 0x2a414984b5082e 0x318c3c7440d807e)))) (q (q (q (w 0x2be433e874704fa 0x105c345840d0d26 0x28ba2b4c0a9096a 0x2e2c25888d1028a) (w 0x112433f82c104fa 0x1a3420686930ad2 0xa5c20b82930d16 0x2a401f84fd096a)) (q (w 0xa4e2b085a084fb 0x1e9427942978a0e 0x2972206c2bb0312 0xbf420685a70af6) (w 0xa5c1fe85250752 0x13f428387230d2a 0x1a4c224867f0016 0xff214bc03f088e))) (q (q (w 0xea42a58525186e 0xffc0b582ba87fb 0x16242b988450b4a 0xa5c1fe416b89fa) (w 0xa5e01f84fd05fa 0x1efa1fec93d06a5 0x14ec49e835317a2 0x169a1ffc4b70576)) (q (w 0xff416985190b6a 0x8c41ff85410312 0xcbc3f2888e87fb 0xa5c3468a2907fa) (w 0x1a4c33f816b0d2a 0xfc27e84470892 0x2c13e86830152 0x2a427e8800852f))))) (q (q (q (q (w 0x9c214bc2970d16 0x1e1188273000e 0x141c2848a190d19 0x8c412681450b3a) (w 0x1a0c14b84fd0016 0xab449443fd84fa 0x1c8a156c48506e2 0x320415683530a32)) (q (w 0x12dc05484fd1146 0x51412842ad9546 0x13f400587bf04a3 0xfc13e868307e2) (w 0xab434a80a9096e 0xfa1ffc3fd0d26 0x2a434183f104a2 0x94600582ad0d2a))) (q (q (w 0x206c0e581ff09e1 0x7243f2830483ff 0x302c007802503fe 0x1a541ff82510cd2) (w 0x12dc5a38aa3055a 0xfc05483d509fa 0x1a4c005827d0d06 0x318c25141c987fa)) (q (w 0x1a2c14b83a902d6 0x2a41fe86931002 0xea4412416b89fa 0x3740b789d683ff) (w 0x127422e8a6d0f82 0x1a541d481ff062e 0xfc0e4868d02d6 0xa5c005827d0d06)))) (q (q (q (w 0x13f405488010d16 0x297c3008298807f 0x2c13486771116 0x4c43fd40a98832) (w 0x259434a8b0702d7 0xfc34084190d1a 0x7fe53e86948393 0x2a43498a5f0391)) (q (w 0x452054c03f0832 0x286c268802b04b6 0x24e428e84f9096e 0xadc27c8575027a) (w 0x228c13d853906a6 0xb2c1698695016a 0x87c054800b05da 0x28aa05ac03f0d02))) (q (q (w 0x2c13480b50532 0x28742ce40b5807e 0x2d433f84551046 0x1a2c34980a90d0e) (w 0xb4c1688810816b 0x946620868c8393 0x2a43438693016a 0x8e413b40b58d16)) (q (w 0x4c4179423984e6 0x1a0410f847d0952 0x319212dc417007e 0x1aa13dc47b0b5a) (w 0x1a5416980a904b6 0x1ac440829904f6 0x9a434580a9016a 0x1eea054c03f0016))))))) (q (q (q (q (q (q (w 0x2a45148525007e 0x96e1e483e8816b 0x9ee28488710f65 0x2d434685090c31) (w 0x9f601f86810152 0x31da14bc4470b39 0xab611886ab0552 0xbb21fec1bd04e5)) (q (w 0x2d434641e983d2 0xb4c10f82f2816b 0x1cbc3f9869487ff 0x2c3e3867f0582) (w 0x1a1c054803f0d02 0x1036341827d0d26 0x1a5425ac48f1089 0x2c610840c89f3))) (q (q (w 0x103605a803f0d02 0x15dc14c82591391 0x15bc5b2800b04d2 0x9f4349804b0d12) (w 0x103401f80b50976 0xffc1f28c628533 0xf1c340800b0152 0x12c2b78b650d12)) (q (w 0xfc05a84bb081a 0x1cbc34a827d0d26 0x2e13e86930532 0xfe04082e90259) (w 0xfc49c82b714a9 0x24e2054c0cb01f2 0x2d601f810d00e6 0x210c087806d076d)))) (q (q (q (w 0x9f62c1872c8197 0xa6652e83810e59 0x1da1dbc52d15b9 0xecc25540778c3e) (w 0xffe5228a7087cb 0x10363d98a47049d 0x13f649182f70e19 0x10362848af30819)) (q (w 0x3a61e780e90815 0x1af435d84eb1309 0x14760bc877a89d7 0xf9a29dc2cd0b7d) (w 0x11d431545419372 0x143c47644758016 0x26e41b145698a12 0x1c1c1c887968b6b))) (q (q (w 0x1a7c20745bf8916 0x180648d86828bdf 0x321a30cc41f07d1 0x11c4fc461b8922) (w 0x1a5c039884f011e 0xc344808352808f 0x18ae09d806d1322 0x1a0a325c2d30e29)) (q (w 0x354341465b920e 0x19a6231884c8cbb 0x27f234ec8330d05 0x1a0a1a8c351090a) (w 0x174439f42418482 0x7ae17782f503d6 0x23a2e8c43b093d 0x210a096c12d03ae))))) (q (q (q (q (w 0xae615c812b129a 0x153a066c0d50199 0x23aa06ac52f12da 0x73c2f5469f83a6) (w 0x73e0e882f50b32 0x1a0a15ec2bd0d05 0x564341416582ca 0x98e131868282b3)) (q (w 0x1a0a2f5c6f70d05 0x98434146bd8df2 0x996132868284c3 0x1a0a133c2670d05) (w 0x34434146f78e4e 0x33e067868281a3 0x1a0a12cc2590d05 0x57c34140d781ae))) (q (q (w 0xa46148868282bf 0x1a0a11ec23d0d05 0x584341423f847e 0x59e0b3868282c3) (w 0xa720b4c1690d05 0xb04341429d8492 0xafe15f86828583 0x1a0a37cc7530d05)) (q (w 0x91c34146fb9032 0x1bfe3e78682848f 0x1a0a383c7df0d05 0x207c34142b7856e) (w 0x2c612480b08e1b 0x1a0a38ac8c90d05 0x20bc34147279096 0x1cc63d086828e57)))) (q (q (q (w 0x1a0a39ec8e50d05 0x234c341473f91a2 0x1d2e49f86828e8f 0x1a0a331c6630d05) (w 0x25c434147539342 0x1d764b386828eb7 0x1a0a3b2c9e70d05 0x23f434147518ea2)) (q (w 0x1de63e886828ed7 0x1a0a3bdc81d0d05 0x1edc34147839466 0x1e764a886828f2f) (w 0x1a0a3cfc8830d05 0x2fd434147a1972e 0x1ece47386828f4b 0x1a0a32cc2490cb1))) (q (q (w 0x24e434147b59566 0x1eee43686828f6f 0x1a0a3a7c74f0d05 0x315434140c7818e) (w 0x97612e86828f7b 0x1a0a1d2c2490749 0x2abc34145db8bb6 0x17a612485e88f8f)) (q (w 0x1a0a163c249058d 0x2bc34143cb8796 0x1f3e12489b0815f 0x1a0a06cc24901b1) (w 0x133434140db81b6 0x9e0138682899b 0x1a0a124c2490729 0x274c34143958a42)))))) (q (q (q (q (q (w 0x1f4657186828a43 0x1a0a3e9cb0d0d05 0xcdc34142a5854a 0x1f7e4908682866f) (w 0x1a0a054c0a90d05 0x33434140b5816a 0xc1c3b68b10819b 0x1b3400586ca860f)) (q (w 0x31462682528d07 0x1f962b7835a8edb 0x1f9e0d588b9068d 0x15842b3819909e9) (w 0x122c43385370eb2 0x6f40f44199865e 0x290434641e980e2 0x164411f856c8917))) (q (q (w 0xadc44887b6847f 0x14fe470853e89eb 0x159e20983c70a81 0x3a2b6c74709a5) (w 0x31241f480ab14c6 0x104c51f847b078e 0x2d401f82b68157 0x1b7c21985d8807f)) (q (w 0x14445e38156816b 0x53c58241578a12 0x167e2cf8270829f 0xb2c16981b90da1) (w 0x1d6612586928373 0x2d3c1c78a9d1371 0x12b23fbc3c70826 0x5e42cf44ad88f6)))) (q (q (q (w 0x20064e182068b3f 0x17ea401c21f1781 0x20563d785fb8a76 0x2b1a40cc0c5000e) (w 0x206e2238853070e 0x1e4a40ec1350d35 0x31ba0f9c1f303ee 0x2b642ce85810a12)) (q (w 0x90442d481f8b36 0x156c0ba865e9047 0x94c12781470296 0x13e027805082eb) (w 0x16742cd85431165 0xc9443e83f480a3 0x176a32fc4630a52 0x5943ad482b9936))) (q (q (w 0xa7432e475b856e 0x158c2b286190e72 0x20b601d85dc8c33 0x16d20b2c16504c9) (w 0x74c2a645b58b7e 0x2dd22dfc21b049a 0x10fc61e482f8082 0x15ec41f443f8bee)) (q (w 0x2024288821b0e66 0xf3438d4833839a 0x34408a471b8b1e 0xea45a2483780da) (w 0x210e1ce854a907f 0x149c06a8b4b181d 0xbe41d083429097 0x129426487ee8743))))) (q (q (q (q (w 0x3092264c5630812 0x1d621bbc37717fa 0x3ac20847ef90f2 0xf43904851879e) (w 0x2b6440c485b8f26 0x309240cc8530462 0x187c1cd849d0426 0x20f40aa86070bae)) (q (w 0x15542bf858106be 0x214c06284bb0faa 0xe6c2ab8ad88737 0x31431e439b8faa) (w 0x247c4fb83bf0076 0xbe441e83a107be 0x268c1ed43a18752 0x20f66038a948c7b))) (q (q (w 0x167456384bd06bd 0xea458544bd888e 0x9b42de805e90c7 0x268c2e786430bc6) (w 0x25144918869817a 0x30ac2d4486d8a16 0x21b2438c97311c6 0x21b61d483430076)) (q (w 0x21a2183c0c5060d 0x247c22283430076 0x169a434c3a9128a 0x21e62bd8553141e) (w 0x400a832d1415 0x188c308863513fe 0x156451783bd0696 0xd241ba8a0a865b)))) (q (q (q (w 0x188e1368b4c86eb 0x31fa31ac6590d0d 0x2d4312487d8716 0x1fac445806a816b) (w 0x1ac01c86889107 0xc03540399106 0x1a443f5888a9107 0x120c34a488f80d6)) (q (w 0x12941d2845d0f16 0x1a2434884190cc2 0x23c2330c06b0072 0x8a4390861305a2) (w 0x161188005013a 0x13a413783c30509 0x19c09985468453 0x8a417782ed1282))) (q (q (w 0x7a2114cbc51652 0x6e442d80f70bb2 0x1c40a88229000a 0x8c45c3867b0f5e) (w 0x1aa4344824b0006 0xe60cf80390cc2 0x16c42d28b1b0855 0x1a24025806a81ef)) (q (w 0x34c31540398072 0x67c2b788c08097 0x2fac16a8b5882a3 0x149c5d188cf1806) (w 0x1a320dcc57d1012 0x1a3c01381e992ca 0xdfa114c6950372 0xde61bc853108d6)))))))) (q (q (q (q (q (q (q (w 0x1a4a1bfc0a10d0d 0x8a61f888830452 0x1da44e1884d0695 0x8543128383128e) (w 0xf0e17782f5059e 0x646079819118b1 0x318c25087690699 0x19fc209868b0752)) (q (w 0x1a3c1658b2a8857 0x28d42fe8317009e 0x8f43a8865d0856 0x1e7421583e888d7) (w 0x1a2434a83c708d6 0x1ed4132442b8452 0x4bc0d38049028a 0x269409e847d02de))) (q (q (w 0x19fc11e82cb01e2 0x19fc160821f0fe2 0xf4629383d088d7 0x21aa274c2cb0111) (w 0x84c3e5453192ee 0x151e543854d0a96 0x1ac2063c0c70d01 0x13722d8c96907ae)) (q (w 0x154c60789a30082 0x25a42cd88530c42 0xca4554824c8083 0x182c06289a302aa) (w 0xca62748a42849b 0x52c0ba892716d1 0x94c2ad8233046a 0x1c4c2054175849e)))) (q (q (q (w 0x105c440847b04fe 0x9fc1f589d8846b 0x2c20b8881046a 0xd0c009882c846b) (w 0x112433f427f8692 0x17f640d868689d3 0x182e0e6876d1029 0xf6401e833b1719)) (q (w 0x155c2aa877707ba 0xf76169864b14ba 0xe5e16c83970e81 0x2c37684470d05) (w 0x2fbc312462b89b2 0x1b4412586d88c97 0x13c462284f28cc3 0x1ad405086b689e7))) (q (q (w 0x1aa605086d28d07 0x1ad63b587ad0d39 0x13d23a0c3ad18a1 0x6ec34046498c92) (w 0x5860b086808377 0x19d655e89690ce9 0x1a023d6c56504c1 0x115c59847cb9276)) (q (w 0x168648785a0902b 0x1a02416c8470cf5 0x24ac4e741b7836e 0x19c40d0855f0afa) (w 0x18841c18b370c82 0x5340a582310e4a 0x6860ed8792829b 0x76e1d485091411))))) (q (q (q (q (w 0x144a320c50f1411 0x1c8442d85138032 0x1a4c44487b48ce3 0x8c50f4721816e) (w 0x1cac00787b700da 0xa1c3da80e70e1a 0x8f464d876b0d3a 0x198c047484d85ce)) (q (w 0x1edc040818703f6 0x3c2f5878300da 0xa1c07680e70f6a 0x198e173823d0e72) (w 0x4bc0e2807d0339 0x1e0e173848f11b6 0x186406682050b85 0x1e0c34480a10d0e))) (q (q (w 0x122430d835300ea 0x1a44173823d051e 0x192420f83d2840b 0x1b434388270232) (w 0x1a243da800f0142 0x81407880ed01ce 0x213434886630522 0x4d409b867d18c6)) (q (w 0x1e82102c1310926 0x28434382850772 0x213408d8691004a 0x1a2406e8483007e) (w 0x3c068810301e2 0x1e82244c0e701da 0xc7c1dc834505ee 0x1e7c3408799050a)))) (q (q (q (w 0x39c076800f01ba 0x29321a2c0f10d12 0x1a4464d87d30b1a 0x12241a286870142) (w 0xb9c347823d01a2 0x3b400780f10d12 0xf8c026434581ce 0x2052026c23d0c02)) (q (w 0x15641e0840312fa 0xd1433f8285118e 0x4c406e80f10d12 0x30b4349868f0b56) (w 0xa3a1a2c2050d16 0xb9c1a287a5186a 0x1a2c098823d0906 0x20437a4205840a))) (q (q (w 0x2fbc35781ac868b 0x87c0b6814905da 0x9a434686930a12 0x1a0461680270b56) (w 0x122610282e704ba 0x21840f3875b0395 0x2fbc5d285251022 0x87c2d58509035a)) (q (w 0x46434988330d02 0x19f4343806d0006 0x1ed434581370142 0x1a443468689001e) (w 0xb9c3f680e704ba 0x9c26c800b047a 0x40c24480f1040a 0x79e631868a8233)))))) (q (q (q (q (q (w 0x79a08cc4890232 0x594007425d8912 0xadc3bc80f90b1b 0x2c54241812b0baa) (w 0x186611e82e70fda 0x19f403986f70b19 0x40c34587b5026e 0x2c5415b87b70262)) (q (w 0x97424482e70fda 0x4661028119047a 0x1a22102c6890452 0x46c08642298452) (w 0x6a2086c06d0e2a 0x1d5c0ee89150f32 0x3c37d8681028a 0x17ac4528a8d121a))) (q (q (w 0x5bc19e82dd056e 0x1d2c1ca86bd0e7a 0x8f410280f108fa 0x4dc34541a98262) (w 0x2454393869283bb 0x1cc11e800f0652 0x1d2c35e833d0bd6 0x77433e813101e2)) (q (w 0x6a608c82290352 0x258447c81d5048d 0x1ed415b877b00e6 0xa2c39e833d01a2) (w 0x8f4348869d0dfe 0x19f40d481030262 0x287c143420583ba 0x1b419e82b70046)))) (q (q (q (w 0x3c395826104c6 0x39c081823d0f6a 0x77433e820501da 0xecc06540238262) (w 0x20406889fb0762 0x39c07681fb001e 0x32e11e82e3050e 0xadc51180d10219)) (q (w 0x32e01181310196 0x1a04143821d1259 0x1c343e9833d028a 0x39c3da800f0e56) (w 0x8f4348867d01da 0x32e06581a90206 0x1a040a2821d034d 0x5bc15b818b048e))) (q (q (w 0x1bfc145873d0f6a 0x40c11e86910cfa 0x3a086c0cb0352 0xcf415b85eb0e9e) (w 0x1ea20d4c6bd05c6 0x1dec4b0884f03aa 0x1af4171833d056e 0x2403e843116b6)) (q (w 0x8c065810d0352 0x1caa011c131047a 0x8f411482b311f6 0x8c19e81e70232) (w 0x1bfc44588fa8197 0x3b40f380cb0d22 0x32e07686bd0046 0x5140b388990d19))))) (q (q (q (q (w 0x1cc43dd86fb016e 0x1a1c19e83290d26 0x3c4159873d0d7a 0x79c08c823d0452) (w 0x22c4346410d8046 0xe544578b0102de 0x1a3c0788a59082e 0x1c0c34341a98016)) (q (w 0xa2c39e8751033a 0x756005823d0dfe 0x1e7c34988a10d0d 0x840964205911e) (w 0x49c08e812500de 0x1341f1833d0f76 0x1804102888b00d6 0x1a240ea80e7001e))) (q (q (w 0x19fc099867d0352 0x464098823d0d2a 0x1a4400580cb03ce 0x4ba010c023021a) (w 0x8e078828f068a 0xefc1ce833f0f35 0x2dc5f085df077a 0x69c0d5814504ca)) (q (w 0x11f410f82fd0866 0x9c398868d0d0e 0xa3c011816f0326 0xa443408131047a) (w 0x8a4159847d01e2 0x4640108c9b0d22 0x19fc099867d03ce 0x13616587f08047)))) (q (q (q (w 0x8414886810046 0x8c45086928047 0x8a433f82b30d0e 0x4640f386910d2a) (w 0x1752011c0211936 0x1ed400782b702ca 0x11f409780490406 0x8f4147874b0206)) (q (w 0x1ed408a40cb81e2 0x236c02482bd00e6 0x8f41478103025e 0x15f43eb410d81e2) (w 0x12c0c8800e822b 0xd4c03a8115019a 0x19f40868487091a 0xca406581dd0d16))) (q (q (w 0x1d2c34a8131047a 0x8464d86910452 0x2c8a065c0230232 0x10840e5804f126a) (w 0x44c0c880fb0246 0xd4c41b8075001e 0x1d2c078823d091a 0x213a066c93d0582)) (q (w 0x16a428381d918d6 0xb0434081130242 0x33446d810d00e6 0xa4409881dd0cfa) (w 0x1a4c21580230452 0x326c34881190196 0x32c349846b0042 0x326c08c86910452))))))) (q (q (q (q (w 0x40c01082910d02 0xc48840218046 0x2f3c22040238d6e 0x26ac2fb8611158a) (w 0x247c1a1803b18fa 0x152c0f68439088a 0x32e1d485510436 0x336003885b07b5)) (q (w 0xcc2086c41d0ba1 0x77433e4115891a 0x48e0738c1e8233 0x29c2092c0d307a5) (w 0x4ec0bb41278016 0x4ce29783b6825b 0xfa0b2c57d0be9 0x4ec27a403f8276))) (q (q (w 0x64e192837882ef 0x255a0a5c14b0e49 0xaac3d641a98a1e 0x1a020eac5650e56) (w 0x56c34041ed844e 0x5660ac868082b7 0x1a02102c4ff0d01 0x894340421b852a)) (q (w 0x18e0318680844b 0x1a02030c0610d01 0xa44340415f82be 0x61e0c38680844f) (w 0x1a020c4c1890d01 0x634340418f831e 0x5760ae8680831b 0x1a020b1c1630d01)))) (q (w 0x1fac340418b8316 0x6ce0d986808453 0x66a0dac1b50d01 0x67c0ce419b833e) (w 0x91e0cf8504833b 0x140212ec19f0a05 0x67c0324261833e 0xa2e0cf829c80cb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(2,30829637780736124196659219),(3,3173222820734921252885),(5,2040039),(15,69825901371479),(16,12281348129),(17,1139528365683712054),(19,127008962437172),(21,14228693133),(23,5172586446448372684998147017162884),(24,1121514519010779269),(28,1139536065151549495),(31,77077212061951150754242612),(32,309518259081828128109772521516),(33,855785096552194183),(34,37783433354949389854539822),(35,69520577224711166858862737),(37,7933059331675972051077),(38,1564713),(39,896320791733747847),(40,563006584444821574),(41,59380406648917),(43,10625756970506051092487),(48,79723788034088),(49,79723788017704),(50,75325540171817),(51,3099179116718851145732),(52,68725181423645),(53,16980295892),(56,454911394811650086),(59,30226466282644251840389124),(60,51682885427219),(61,53332622876701),(67,1139506373773656209),(68,8523849790),(69,113260906021007),(74,7674638256168252833927),(77,14362288213),(80,8120885333),(83,216195324652478471),(84,77077212075463598836686900),(85,140202833797333),(86,118761551593651),(87,9335083923479846879284),(88,100067571884085),(89,128108608659496),(90,143617669058218433890434039812),(95,7674566190327542120583),(97,46733808017437),(99,1031427681042202664),(101,32644576216826786523553832),(102,27808467073966002502295605),(103,117107988783156),(104,86321663090740),(106,69827176300591),(107,117107988668468),(108,85771907293237),(109,8449455563653923258420),(113,571987392802971689),(116,122060287959187),(122,1769964133459124242),(123,1139536064547561660),(127,9224371949235441213587),(128,47832447131655),(134,68725987041312),(136,28412966872730374338822148),(138,118761685901447),(140,15033565217),(141,68007870329103000978653317),(143,68725986926624),(145,945856537599049875),(146,8043753310768690602117),(147,1148555360644874446),(150,959370085260206214),(153,4686036005705858367546),(165,215419098289421144135301373970),(166,1393935424570885494123712585968319398026747941),(167,563006585048571949),(168,1031390840490369041),(171,37782953514402599168942084),(172,95118829191208),(173,95118829854760),(174,125905692565544),(175,90718635196456),(176,125905154768936),(177,125905155432488),(178,8523849775),(179,125905692565556),(180,125905155432500),(181,1318953),(182,8389435428),(185,314454301432251563378183651334),(186,463899901630423060),(187,9408623190248629870644),(189,56628070391815),(191,60480052191239),(192,38386715538020300621201452),(194,9335079445721628975264),(195,100617059360808),(196,127005338427432),(197,100616522227752),(198,127005875298344),(199,127004801294376),(200,968374537145409671),(201,572025879065714767),(204,9408884439713444389047),(205,1035927981531652137),(206,1035923583015108649),(208,252570296601175567708568559656),(209,463926292661289037),(212,11954053169646232191025),(214,68726859538473),(215,139104999555229),(216,139103723774005),(217,8560118009300832780328),(218,8560081975006121230376),(219,8560118003803140194344),(220,69827377815639),(221,8560118009300698333224),(222,222105577119788),(223,3689614556259667820550),(225,192968183365676),(228,33551454981412405790564396),(231,68723033874464),(232,7315234848),(234,1130504673217904692),(235,12819341489),(237,572025879065829473),(238,15032655889),(239,309512213788597724866498904108),(241,1067448230181314708),(243,15033663521),(244,15301861501),(245,3320765255823653077012),(246,97318390079528),(248,30239925592079),(249,61026586763311),(250,30240126828564),(252,38387453335714109019439118),(254,68723033874473),(255,17046102064),(258,136904835899432),(259,37782510954677715259981856),(263,69822142816288),(267,68724845813801),(268,3020161041),(269,136901614297128),(274,97318524297256),(275,101717106917416),(276,136901613223976),(277,55531042119757),(278,53332153114644),(282,9408960997608574673079),(283,69822948237338),(284,2287643987311497232388),(285,3959873568),(286,12282388532),(287,1148542163887808564),(288,12013690932),(291,136355080077353),(292,9298226454232768348213),(293,16979255381),(294,65965170610928726251179067963838103573),(296,15301845077),(298,131407076188334),(299,9664012326),(300,103916265185332),(301,120411020501140),(302,136355080093737),(303,972894624278814761),(304,128108541542441),(305,828760198978109492),(306,846774597487591476),(307,846777896022474804),(309,391858251249393671),(310,6375989316),(316,9408839381171007447110),(317,972894627433521253),(318,38387933104204405648506956),(319,1842016232623218706),(320,3542202753600629383246),(321,8191322751510859112615),(322,56630687973398),(325,136351857418281),(329,16980476131),(331,68726725288021),(332,314473645758187589614835433527),(333,136351858475049),(335,237585),(336,30829748429675369062522886),(337,2751701009),(338,574473397238435683150463270964),(339,38386604848545360238723116),(340,391843407506776071),(342,26296165957181264858595332),(343,69827377602630),(344,8191210155471317213326),(345,123709488275639),(346,1008923978503233632),(347,103915527053364),(348,557140121031258947366996328593),(349,139100905914525),(350,103915459944500),(351,139100905906228),(352,139100905775156),(354,9408839394919399743638),(355,76168673036345256067563573),(356,1148536666665394383),(365,4648863265240792809516),(376,6510067729),(383,46734747541509),(386,9371990951566763212966),(387,55531041890309),(391,1031444175261311109),(400,15053106167432971141196),(403,9408807865323961450646),(404,12819292285),(405,69218862224589580804358277),(406,16949705682579025691499415636292304936),(409,9408970008105223291046),(411,959370085729984564),(413,51131451678741),(414,12819292332),(416,55531511914532),(421,224306412503116),(422,572010485365964832),(423,131406673617037),(424,1148544363515281623),(427,463918595878346759),(429,136354810109969),(431,68725651185700),(433,136903627808964),(436,9187451444438664192134),(438,68726724927508),(440,1139534965237276850),(442,454910296910757896),(443,60479515516973),(447,14228070487),(449,224854020571180),(450,8523538511),(451,70126146709430938404036629),(452,123709555335328),(454,7637744768020833730696),(455,972895731106570390),(458,828762947891413044),(459,14905541237433698803765),(461,69215615295855694734336040),(463,138003206545429),(464,252569087859931496701898629173),(466,139095066730549),(467,563003284902903825),(469,53330877685777),(481,4685909869177600213021),(482,14942268070955837972498),(485,70126147164364874680680500),(488,69825901084710),(494,38387453439304047811526660),(496,125352714870813),(498,1013431975707672721),(501,1076479072627450006),(505,454910295165706260),(510,1819484489383247894),(511,1148555359369806023),(513,8389361747),(514,7933050320630641516710),(515,8389402653),(518,68726255427637),(526,8389386331),(531,30225433125349140077887494),(532,52232909922324),(535,9335101965918990434517),(537,26391030841351),(538,68726255485013),(542,405366852517552160),(543,37782068160772248602787884),(550,56631627538511),(552,8389304397),(556,1148554809278374045),(557,3800421136335905292304),(567,9408852906269715611783),(570,140204444491995),(575,140202833862860),(576,8302007724501015724182),(581,15301845060),(588,1044961022799651021),(595,56630687965263),(598,9408852906269715587232),(599,125352714969173),(602,17114833111),(606,563005485268770869),(608,69825901404205),(609,85770296402017),(610,1787976884513071108),(611,9335174023513430991036),(612,75868581696523863687102679),(613,572025874367619093),(614,8449568153646620778548),(625,56629546967087),(626,572013784303329321),(627,463909248217456662),(628,85768417288277),(629,8486529194685381509174),(630,5172633488774476053746941877870742),(631,15301845084),(633,77077581330138584218648710),(635,15089675365617135403014),(636,16980303998),(637,2515288692007837601090940189351956),(638,8560320643241081217044),(649,3099219652964123844614),(650,68726255132717),(651,37480722248663321169739820),(654,56628540153892),(656,1130504672546816052),(664,8302034750498370150532),(665,38387490413869084560539692),(669,213859239911468),(671,8818579608409508077746),(672,8449590689239293116622),(674,77078245228206726352338992),(675,3984960640166006308908),(691,8449622215536330580174),(692,11954053169646232272966),(694,70126147029240944149037108),(707,17114833087),(709,8389361741),(713,563003286044237904),(715,68725986951197),(719,463909248687333417),(720,9335178526562698567890),(721,9408857406568660320428),(726,1148557008704356527),(727,4685914399718014181426),(728,562996687296487477),(730,5172640921855136222225553587609810),(733,9408965499557256110128),(734,6510329873),(735,60476696707117),(741,463926292795285545),(742,27448000561),(743,216055242866692),(745,218254266122244),(747,213858904293420),(748,222652312633348),(749,1148557005549920308),(750,224851335888900),(752,9335083945472965648590),(754,8707894651364685676677),(756,702644564997996597),(757,828757449729155124),(758,3318037),(759,74961665957369359648735382),(760,3186967),(762,8523825199),(763,3320765255823988736044),(764,22542538678277),(765,30225470027841188217004036),(766,8560320691072521740341),(768,846777896961876020),(769,3318049),(770,47834259185671),(772,3219749),(773,52289731429988060350554152),(774,855785096552431751),(775,2028456387321474250498254615838741),(778,3252519),(779,1148539962515521686),(780,631419243803485764905967206452),(782,216057927548972),(783,213861052039244),(784,217707194990636),(785,69824559046724),(786,222105241501740),(787,123709488275604),(788,534855083523314634201018392686),(789,9298199461219823001693),(790,1040432681274671254),(792,3252549),(793,3318085),(794,116558701961237),(795,3252551),(796,3285319),(797,3318087),(798,14647129172425581174790),(799,222657145061452),(800,572025879065657421),(801,217709342736460),(802,224307217989731),(803,6241755206),(805,1819522976182550572),(806,626466273170921565791928369300),(807,3318111),(808,495452588557656105),(809,1148555359436914863),(811,360317110469369876),(812,85767611654165),(813,1013428127953821748),(814,117108525670452),(815,56631359103055),(816,1144053407936053374),(819,37480722248671019093557292),(820,53332153065504),(821,201766424133708),(822,232759024621528839717965176836),(823,1148539962314195094),(824,25389729855899471700000789),(825,968378385838825650),(826,309512818251349879253610053636),(827,1139547610023633044),(828,9408969982263881269300),(829,3691421716),(833,963886880704634934),(843,15436669071),(847,572013780746477605),(848,216195324652363781),(849,68727664648261),(850,140202632503486),(851,9335174023513430990996),(852,1008923972396122197),(853,34088551882793),(854,3691372576),(855,4649079440771954163756),(856,3959857172),(857,27112431648),(858,1121500773101895732),(867,38386863166019934989246508),(868,8523413666834432950320),(877,53331011903495),(879,17531453724441157293981700),(881,140204712509597),(889,56631157776466),(892,139104999415860),(893,846777897297674292),(894,69827377741886),(895,828762946817654836),(896,563009333223923780),(898,69825297276990),(899,9334881264244320411700),(900,117108525670534),(901,1076487319165960367),(902,1121496923536261172),(903,69827176489022),(904,309513120224685469469543284740),(905,140203706269907),(907,572013781216305193),(908,90719708962869),(909,1148541614736203933),(910,138003206545556),(911,1148557008704381135),(912,1134989028706918452),(913,17114833132),(916,60480052568134),(918,3542202753600629358668),(919,17114833084),(920,139100905914420),(921,17114325164),(922,1148519072331514006),(923,436901396831920160),(924,1148519072331612310),(925,968389382498730167),(926,828762948495392820),(927,1022420481855488052),(928,884753),(929,1179697),(930,69827176415287),(931,1022418281489924148),(932,563003286044147789),(933,118208037281844),(934,1148536666665304214),(936,117107988676660),(937,968391031027638324),(938,139100838830254),(940,8322211925),(942,68916630976868549806759988),(943,140200551833772),(944,15301845101),(945,138544975421525),(946,7859141735599918260276),(947,140204711878688),(948,53331481591837),(949,1121500773101920308),(950,5704687621),(951,572025875709927444),(952,8523849820),(953,136901613240372),(954,16845348956),(955,69822679760934),(956,86321663098932),(958,139096341798996),(959,69825297244211),(960,6510329888),(962,9187478466036428349572),(963,9408839333338694475817),(964,77078245444448225459585062),(965,69825901346903),(966,140204511453359),(967,6510313504),(968,55531511914578),(969,34088551882790),(970,101717040758837),(971,828762947757178932),(974,139102516387892),(977,15905456176),(979,563003285104230429),(980,846777896962129972),(981,68726255386672),(983,3691421732),(984,178676679950412),(985,76473819184913245789143092),(987,1148513574035103796),(988,7248412713),(990,1139511871331786804),(991,9335097462319832735908),(992,69822679785510),(993,30240126844950),(994,495452588020785190),(995,139104999555124),(996,454917442998018089),(997,1121522215793655848),(998,486444291267928132),(999,1013398432549085205),(1000,950360687451996212),(1002,68727664812117),(1004,69827377766485),(1005,27113021565),(1006,7010591510958058078358),(1007,6936804489577739493428),(1008,69827377856604),(1009,6510329948),(1010,125902201888785),(1011,71939609680689989180268552),(1012,53332018634781),(1014,1040435979809603719),(1015,47834460495901),(1016,507945),(1017,8523276329),(1018,69822679752751),(1019,1031448024156119190),(1020,136904768676053),(1021,335904),(1022,140204713042000),(1023,4649007398023202455628),(1024,8214690364031415881901383115702304),(1025,69825901371433),(1026,2751774728),(1027,6510133256),(1028,8389607469),(1029,8523849783),(1030,120411020517526),(1031,55531511914516),(1032,38085258954455229361668140),(1033,1026920776303419446),(1035,9408668240540568223894),(1036,309515236361423700317595672616),(1037,8560320643241886785589),(1038,963856088674517025),(1039,309512817070776282281832390660),(1040,6510133316),(1041,7859020123015071555636),(1042,55531042111558),(1043,140202431127709),(1044,8560320698774472466596),(1045,1148557009911996468),(1046,972894631593697333),(1047,21460573363691889757585447),(1048,9335178527110239469725),(1050,6509895709),(1052,8523472937),(1053,572008833883758630),(1054,1819524074955964445),(1055,68725987065941),(1056,1148555359906676919),(1057,7382859855),(1058,17114833118),(1059,118761551708181),(1060,8560320698775009263749),(1061,69825901232175),(1063,62870636653085369849487502),(1064,999917328065290387),(1065,68725651185684),(1066,6789226060323852984340),(1067,1031443076219117701),(1068,1126024165952250003),(1069,34088551882759),(1070,117110270566547),(1071,69825498570814),(1073,558497487125094428),(1074,986391683225854100),(1075,9408884439714182652111),(1076,240188478282922579903769649156),(1078,2211032740005555101446982527426564),(1079,572025878663061559),(1080,9408979018055069393053),(1081,972895731307806868),(1082,55529900974121),(1083,140202833805469),(1084,1139514068072964164),(1085,1121523864994226360),(1086,1044962122311278799),(1087,495452589698629654),(1088,136904298913976),(1090,7674638264415596716168),(1091,3020234784),(1092,68725181227028),(1093,136904298897592),(1094,1044962122512515238),(1098,8523409190731657134287),(1102,56631627227183),(1103,68727664713757),(1106,7342632904285098229892),(1108,69219341984059482428383380),(1109,463922444504588329),(1114,69827377872990),(1115,8389607525),(1122,463918595072901142),(1123,56631157776406),(1126,37782953491883501117652998),(1127,69827377815646),(1130,436899197472735261),(1132,60480052453414),(1133,8191322743263783526545),(1137,1148557008301646014),(1140,6789226060328819548254),(1141,69826236964912),(1142,11953940565911384195142),(1143,102266125279367),(1145,7248150545),(1146,247617327813474943094565208134),(1147,1765463832702189584),(1149,116558702747783),(1151,1179729),(1153,9261238420729274294334),(1154,69827377872958),(1156,140202632134828),(1157,1130507972356915350),(1161,68726255165481),(1164,69825297080375),(1166,3136320334185749331972),(1167,6510116872),(1170,136903627808952),(1175,69825498669118),(1176,224306882363473),(1177,139104060145843),(1182,139102919516317),(1184,47832917008403),(1185,8560320698774942154901),(1186,53332421550148),(1188,140202699579596),(1189,1148555358362910831),(1191,108313439338637),(1193,51133398310982),(1194,463924642386993193),(1196,69825901404230),(1197,3579073717150761091101),(1198,3800466176180469694480),(1199,53199119357155448965939336),(1201,53332018831392),(1202,8523849829),(1204,8389361723),(1205,1040453574210543748),(1207,623991905946860888497117528197),(1209,1148557009174143191),(1210,968374535333134468),(1211,118209782145156),(1212,1148519072331612183),(1213,463924641380319239),(1215,140204712845487),(1216,140204712845495),(1217,1135029716073300092),(1219,47833319546887),(1220,4649007398023202439236),(1221,8523595835),(1224,118211795779732),(1225,1022421581367271574),(1226,68727664844845),(1227,8523309088),(1228,1004420926618452022),(1230,68725651152941),(1233,1787975784867209222),(1234,968378385771675814),(1235,972895727079120967),(1236,495452589698506793),(1237,1837521980522930254),(1238,69826370822199),(1239,463926291520200745),(1241,999917329072046230),(1242,50583642480708),(1243,1139540459775164573),(1244,1031444175731146949),(1245,67103352950408152362049574),(1246,6494042131851214160008),(1248,9408911461862038290630),(1249,1824027674583752780),(1250,1783495277937418316),(1251,1004420928631717972),(1252,136903627808916),(1253,1148536114828992690),(1254,828762948696719399),(1256,123159329734855),(1258,999917328869679127),(1261,9408979014756534509774),(1262,6936818032816577216652),(1263,7564011834922329342097),(1264,7674638264415596716172),(1265,140204511707311),(1268,6493974569610130817159),(1269,53331616104480),(1270,56631627210784),(1271,50583239294995),(1272,56631627604047),(1273,463924644199129120),(1274,56628540227631),(1275,12027736550504988786756),(1276,126457864577158),(1281,131407076188294),(1283,455617248938158368798257373254),(1286,8389435484),(1288,7248551953),(1289,69521204589670402033369222),(1290,6913015887),(1291,69825901346878),(1296,100615448576132),(1298,972895731307823254),(1299,55617339985305522233745444),(1302,9371990951566763475142),(1304,9408884439714383716527),(1306,7969961830873688367239),(1308,68725651120160),(1309,1126026915805282482),(1310,118761551708293),(1311,1148541614467752086),(1317,9335115477814967771286),(1318,140203706294462),(1320,56825896815999337094086789),(1321,14026653737),(1326,69827176546359),(1328,1148541614534819985),(1329,999917878962176135),(1330,1121518367436087431),(1331,1040453574143393927),(1333,69822679760918),(1334,69822679785494),(1336,1148555359369806030),(1337,118761551593493),(1338,1130525566757953671),(1339,118761551274131),(1342,8523276336),(1343,140201759989950),(1344,68726255165485),(1345,53332488708183),(1346,67625804152854),(1347,4095641104608263618604),(1348,901137),(1349,138554371571901),(1350,999917328870719671),(1352,7382630441),(1353,16039673897),(1355,69521425955105635693084806),(1368,50583374045252),(1370,18112820773423618009964136053772451846),(1372,136904768757973),(1374,8389361709),(1376,68726255534148),(1377,68727664648262),(1378,1842018980395655174),(1379,68725986992196),(1381,463901001746030614),(1382,139104999694510),(1383,309521885564075998830773026822),(1384,10847144930335655264275),(1385,1819524074754752556),(1387,16617114660564635238629881849370001412),(1388,563000534513369133),(1389,16040902799),(1390,4612176960270029504558),(1391,56630687997974),(1396,794641),(1398,7382769712),(1399,30830560059390264262836228),(1400,1130525566690705558),(1402,1130525566757953686),(1404,6510313489),(1407,27113021472),(1409,138003005079700),(1415,1139523418150256797),(1417,8449613206687674122437),(1419,178674867822636),(1420,1126026365982359730),(1423,43985162919943),(1424,46732935602205),(1426,56628540219439),(1427,29140346839060),(1429,69825901150270),(1430,7858979559828005453894),(1432,4649011904371877331020),(1433,6778675277),(1434,1148538315932745878),(1435,47832447107091),(1436,69825498677327),(1438,83021651173429),(1439,29140413947945),(1444,9408852905719624155286),(1445,5369094183),(1448,37480759142159166646894668),(1449,10256777048639016419346),(1450,968375087236694163),(1452,38386900045993434027507756),(1453,123709689569425),(1458,119311306784854),(1459,136904097587413),(1461,136903760986196),(1463,125347882672148),(1465,30225101070441715888963590),(1466,17531416839961858464342022),(1467,222105040134176),(1468,85770296336469),(1469,53332153065540),(1470,999917878961954963),(1471,15905841277),(1473,382836208453361669),(1478,1918587497101152796676),(1479,1783478785128718412),(1480,9408965508355497320620),(1481,222855504344242878904793227270),(1485,117661570228361),(1488,463904850171043881),(1489,69827377815614),(1490,7248404528),(1491,60480052453427),(1492,463901001410486280),(1493,56630687957060),(1503,10773132750418941878293),(1505,463926292661051433),(1506,56630687752199),(1508,68726725238869),(1509,140204511600823),(1514,8523849836),(1515,69827377815607),(1516,60480052510807),(1520,55531042127892),(1521,69825901404247),(1522,3959857188),(1523,572024229798355023),(1524,69825901322327),(1525,8523726907),(1527,8389492795),(1528,8818399452329718177942),(1532,68726389776469),(1533,507949),(1535,7382630445),(1536,1564704),(1542,16913301631),(1544,69825901346854),(1545,240189082819664412155060797484),(1546,27203708975712865108738092),(1550,56631426015279),(1552,55529028624425),(1554,6375989296),(1555,16039813168),(1561,52232909922372),(1564,37480242601799905253621788),(1567,8389353557),(1568,8389435477),(1571,77078245408419437501218966),(1572,123709488275589),(1575,68726255525973),(1581,69277554475036),(1583,60479649480721),(1585,10469777441),(1590,26391030702085),(1592,2400521),(1593,55531041890345),(1596,13429788191944442880044),(1598,7248404551),(1601,1783494178157273166),(1602,29140078370836),(1607,7305658333200229924999),(1608,243207025671061508),(1610,76775276074692848965296169),(1612,125350030254121),(1613,136901614297140),(1616,139105000005837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a0cfc19f0f29 0x113c033429182c2 0x6d214ac0a30806 0x18c04c429d82ba) (w 0x3a155c06f03da 0x14e42e342dd8316 0xaf452842e385d2 0x34408b8733023a)) (q (w 0x14843c687b6822f 0x17da068c0d10bd6 0x112c233849501aa 0x1c12740d58afa) (w 0x105c254411d8462 0xcc603e819c864b 0x27821a2c5291085 0x1f441f64379844a))) (q (q (w 0x1dc42218adc8763 0x1df434943b397aa 0x93c00c8154876f 0x182430e823317ca) (w 0x1efc0ae89b682ab 0x34c3c242338a32 0xf6e18583ee87a7 0x1e221f1c3c70b69)) (q (w 0x19444aa85250ab6 0x2dc13d43ed82f2 0x284c512427b8cf6 0x12dc0b188488857) (w 0xc4443941638166 0x11740b789ba8863 0x110629388e90c52 0x11ae50b89a71655)))) (q (q (q (w 0x12264528a35001d 0xc606b80310e19 0x12a6512831712b1 0x10aa220c0f10881) (w 0x8040ce442b878e 0x9140758b550512 0xa340c381ca8403 0x13d640b875f0486)) (q (w 0x1ce439a824505b9 0x3ec477800e848b 0x3ee095812f01f2 0x289a16ec3591661) (w 0x8560e68147042a 0x109a1acc1610f2d 0xbb44a089f50342 0xb4411886ab10b6))) (q (q (w 0x109e2f2800e8343 0x13fe00e801b03e9 0x143c5f284f70695 0x18c418444f795ba) (w 0x13dc3218001130e 0x2232000c5090a1e 0x27a227bc18d0166 0x140e039850180c2)) (q (w 0x1084207450583da 0xcca19cc3391366 0x1f120cac195066a 0x11ec422433382f2) (w 0x11ec2378a968b1b 0x72c0ae88288b6b 0x171c2c883530a72 0x164625b85c50d4a))))) (q (q (q (q (w 0x2d221f4c75107d1 0x149406e85d18e26 0x1e1c1998277062e 0x1a3a2eac47b02f2) (w 0x20419845df9352 0x25c1a7808e8663 0x149456d854f041a 0x1cc0f681e4811f)) (q (w 0x57426845e582ba 0x56437d415d8a36 0x17ae0af826282b3 0x182624782e7188d) (w 0x15ac1c8804f0671 0xb9c2058841081e 0x3cc1ca4339891e 0x562079c2270316))) (q (q (w 0x93a0acc227057e 0x188450a824d0ab6 0x1b52126ca870bee 0x28422384bd0736) (w 0xe46223878e857f 0x123c17380f10589 0x1b121cdc685058b 0x1ac349837f057e)) (q (w 0xdfe1cd82b5057f 0xd2a2edc2270bb5 0x5bc46245cd8b9a 0x1b1414380dd063e) (w 0xe4417387390d96 0xe6c3498021056a 0xdfc113823d0bb6 0xf5c33d42b58d0a)))) (q (q (q (w 0x128c212843d13d6 0xdfe4b183a90f02 0x9fa2edc3d710d1 0x206213fc0bd07ae) (w 0x145a308c4bd088e 0xddc17e854b0476 0x10943ff89eb0702 0x258c3c086ad0946)) (q (w 0x2bb21bbc3a90142 0x162416582eb1296 0x18760f687328c37 0x1c16582eb0b75) (w 0x123c34985890cf6 0xfc430883f106fe 0x1a2c15a82bf0d0e 0xad42d58376857f))) (q (q (w 0x311c023873286ff 0x9922ddc48f081e 0x1de4007822f02be 0x1d2c06e80ef04e6) (w 0x311c30e85ba84e7 0x186c160848f04e6 0x46434986890b12 0x10841bf813103ce)) (q (w 0x28415a82bf0ade 0x17142bd87d486ff 0xadc13945bb8596 0x1704538853d07d6) (w 0x11740f385bb0eea 0xea441f84a30d12 0x15bc210837f088e 0xad605082b5057e)))))) (q (q (q (q (q (w 0x145c2fb837b0e51 0x14942a58bff06c2 0xb2c16682d10b92 0x1a1a15fc42508ba) (w 0x280c20442b5856a 0x17142e3856314ea 0x1b4031809086c3 0x3bc2a7800f0732)) (q (w 0x1724623852515b6 0x123c09882cb05d6 0xad615a868a86f7 0x3c42478af50671) (w 0xdfe01086848673 0x17da1f5c2f7158d 0xb342fd820713e2 0xbbc0e7811f021a))) (q (q (w 0x1ebc00c823113ea 0x328423f410d8cf6 0x17a103c589108a 0x15241a483430076) (w 0x9342f18bef0b62 0x73c109822302aa 0x103461f876d05ea 0xe2c255403b88a2)) (q (w 0x102623d89db12e6 0x11ec23fc8450d25 0x28434482b50a7b 0x156c60e824c8a93) (w 0x1ac41b6824f0a22 0xc8c38845b1987e 0x144413c859d068a 0xc8c02b43459012)))) (q (q (q (w 0x9340aa81bf0bfe 0x156c19188cc80af 0x70460e84e30a8e 0x16c405e834500ae) (w 0x15e2288c3f00d2 0x88c109815511ed 0xca402b82ed17f6 0x1db403486850076)) (q (w 0xb2c02b41559882 0x55401d8bf9023a 0x284249847b0eda 0x2842a4868f0d12) (w 0x143c543403b856a 0x1c841ac40418082 0x4a202bc0f3044e 0x1de4084808501de))) (q (q (w 0x1fc1a94085856e 0x1fe04a809700ea 0x4bc2b186971691 0x19f204ac47b188e) (w 0xbb410682230a06 0x3bc04a82cb0e66 0x1d0a04bc779027a 0xb2c17482ed02ee)) (q (w 0xfc031811a8213 0x7dc2948c148237 0x1d0454482ed0a22 0x46c00741558446) (w 0x46e3a5847b01de 0x25c08d81090129 0x30fc0aa867d0282 0x2fe434680570d0a))))) (q (q (q (q (w 0x25e34784510b2a 0x154c4fa897b0ce9 0x222444f80c10aae 0x25c33f810988aa) (w 0x2fe434680570d0a 0x25202bc5950d1e 0x15c15a409581de 0x28434485490076)) (q (w 0x1e4388403b8d0e 0x55422d84a71662 0x6440f89530c8e 0x15a42888b1680af) (w 0x236203cc3ad0e82 0x4c0fa409782de 0x4e27f891f002a 0x46e25e881b0d75))) (q (q (w 0x19ea0aac22318bd 0x146c2f241bf8f9e 0x73c24b8ad88383 0x64118860f0cda) (w 0x1cc20e7c67b0f5e 0x25dc1438601030e 0x89c0ac88170ebe 0x77c2a841f5847a)) (q (w 0x23520efcbc9174a 0x1a434941f7826a 0x32c02940698cfe 0xc1c48f80cb90da) (w 0x83635c86bb1026 0xe340f283670769 0x7220f2c0730132 0xd22126cc25059a)))) (q (q (q (w 0x4c1d482fd0196 0xad6345868d0197 0xd4a106c0b3041a 0x123c49e86530466) (w 0x2c84349867f0b12 0x12dc43386850bfa 0x1a1415a803b041a 0x1d64344420d8d16)) (q (w 0xec059881b0467 0x32c36a42b5841a 0x1a2c34182b50142 0x162441840cb841a) (w 0x206c3f4867f0d26 0x1d32106c0b31462 0xea4412831701e2 0x15bc10684210d1a))) (q (q (w 0x32e065868b0076 0x5743af84050b45 0x2cc4468a31096e 0x32c04d420d831a) (w 0x182c42d8b728197 0x135c01582c7039a 0x2dc05e81450492 0x81c0df867b0f5e)) (q (w 0x1a141188b210cfe 0xec05984bb0196 0xb8458783528057 0x238c38f85ad0e36) (w 0x2c84206867f0d26 0xac23d86850d1a 0xae04d80cb0076 0x11ec34983290b21))))))) (q (q (q (q (q (q (w 0xec0598199041a 0x152a0ccc0cb0056 0x141c211805310c6 0x19fc587887106a6) (w 0x16b406182df0a4a 0xbf447189730e3e 0x14e23d868d0d26 0x664029840d0d19)) (q (w 0x26c065802b0076 0x4c1d48aee8057 0x1a140fa869280a7 0xca414340cb8056) (w 0x8f41138199831a 0x32c015803b0d0a 0x141c17b87008197 0x5840dfc4d109a6))) (q (q (w 0x31c402f41f5896e 0xdf42868a8902a6 0x544128c7d063a 0x17e17e8375073a) (w 0x31f4109866b0a69 0x16a428385510a96 0x17c1964153888a 0xbf43c883411666)) (q (w 0xb04631837680bf 0x20944a2805f02a6 0x136402fc3a905fa 0x16ac059868d07e2) (w 0x72a0a9c6930d16 0x12141e6823f05c6 0x57443387bf06a6 0x17a103c4b702c2)))) (q (q (q (w 0x1a341f884d90b56 0x32c0a982070d16 0x17e349803b0056 0x112403d87370879) (w 0x7b404c407b92c6 0x7d204cc13b00e6 0xec25781538166 0x1a2c02f84470056)) (q (w 0x634173828680bf 0x17e02f809a83eb 0x37427642078a7a 0x5bc13882750596) (w 0x6d411785650ad6 0x784189802504ca 0x250c1b5852303b2 0x2cc0b084d109a6))) (q (q (w 0x32c128803b096e 0xac23d858d040e 0x1a1c050868900be 0x16f41268154804b) (w 0x179a015c22305e2 0x6406486710a76 0x1da4334843c8077 0x72202fc13503ee)) (q (w 0x128461282cd03a2 0xebc1788a1102aa 0x174a065c1370446 0xa820e8c61515a2) (w 0x1c45f7855504d6 0x1c62848a81116e 0x82a0f0c779010d 0x6241748081044a))))) (q (q (q (q (w 0xdac54540818a72 0xb945f88b9083ef 0x9541414207838a 0x83614682890b92) (w 0x199c32189a31909 0x108419c86848427 0x81c106423f8ade 0x10e42228212840f)) (q (w 0x5ec2a885450a52 0x87c1d48bc315da 0x162436b868305ce 0x1b4c12580250b2a) (w 0x1b020bdc24b047e 0x15bc12e82c50236 0x1b5c60e82da8237 0x154c2c080a10fe2))) (q (q (w 0x111c1af859b028e 0x942d5811b0d26 0xb14354411b82f6 0x172208dc11b0d72) (w 0x1365768525009a 0x9410f8589091e 0x17120bdc68b00d6 0xb2c06e831715e2)) (q (w 0x8365d08acb0f0e 0x83437485bb0fe1 0x940bd811b091e 0x27d44b480408427) (w 0x111c59f8c3f052e 0x28410986930dae 0x5ec012811b0462 0xc8c36d40418d16)))) (q (q (q (w 0x5ee2b282068237 0x4bc48583310115 0x22e0788609064e 0x22a109c0bd13dd) (w 0x22c342423f85ce 0x1fc43fd82cb0262 0x834020802508f6 0x1a3c012804108f6)) (q (w 0x22e101819c8083 0xd1a020c0410135 0x80e1ce8059063a 0x3fc59a8335001d) (w 0x3fe1a9858f06a6 0x1a12125c5810fa9 0x15ac276424d81e2 0x141c2d342558e6a))) (q (q (w 0x942c483a90f72 0x123c33f86530576 0x16241cd80411642 0x16ec3c9426b8d26) (w 0x2cfc10986df091e 0x8c413584470496 0x1a2c012839b1706 0x3c42b282548427)) (q (w 0x1fc416586851396 0x9423d856f0516 0x1f0a020c2130082 0x6f436f85d9014e) (w 0x1fc43b680bd059a 0x8c459f821f0cf6 0x10604d80250082 0x942c4821f0099)))))) (q (q (q (q (q (w 0x136349848f0d16 0x14ac00a815703bd 0x87c199851d1752 0x16ec342868f17f6) (w 0xe44010844712d2 0x123c0208025009a 0x29e1c8804c802b 0x6ac13b80371719)) (q (w 0x1ffc0b884290bf2 0x12741c088110a1e 0x87c2238a910f72 0x25a42dd8bfb0752) (w 0x111c1f885ab026a 0x1041bf80a682af 0x13426c815682e3 0x540538171004a))) (q (q (w 0x56345848f0082 0x11ec29b832f0ba1 0x1a1401087fa809b 0x55e21a868c814f) (w 0x1a4c33f802707c1 0x1cfc4a141718d0a 0x15b4068830e83bf 0x92109c779001e)) (q (w 0x1a1400a847b047e 0x1a1407886188497 0x95602080150496 0x54125858d02e1) (w 0x84a0b8c2550082 0x1d2c0a282cb012a 0x94428e87f10e36 0x1024020868f0d26)))) (q (q (q (w 0x9a414d825d002a 0x2562b7802502e2 0x1a4c47182cb0ba9 0x5c4347867f0212) (w 0x25604a8025002a 0x3fa06dc77901b5 0x13623d804d07ca 0x14840ca8169001d)) (q (w 0xaf415b80850ca6 0x3bc02640858e96 0x19f404280db0012 0x16ac62d825106b6) (w 0x25400a847b0082 0x5c4134829b0206 0x1d82004c56f004a 0x10611088f30fca))) (q (q (w 0xb4405d80c10169 0x25a410f87f11112 0x19fc3498455157a 0x54004858d004a) (w 0x1a24012816b02e2 0x28c2af40098142 0xe0c064857b0c8a 0x31b409a85ed0b8a)) (q (w 0x6f416582cd05a2 0x1fc433d820d0ff6 0x87c489823103fa 0x260048686802b) (w 0xb342318acb0299 0x44414a85130342 0x1ebc02f87f10032 0x8c459f82a90cf6))))) (q (q (q (q (w 0x126024808a804b 0x2e942ce82dd07ed 0x14442aa857f0f72 0x6aa026c21f1012) (w 0x17e13784c50d42 0x2cfa042c2e70d81 0x19c43d7408b8462 0x28e15f82ee812b)) (q (w 0x1e042c485950d1e 0x21a05ac3a90946 0xd4c33d878d016e 0x2d40f38119104e) (w 0xdea05dc0090b12 0x2dc338810f01f2 0x46403a867b0f5e 0x2d4098813503ce))) (q (q (w 0x2405d83d50b12 0x128a05ac6850d16 0x16242ca87810146 0x2d43ce8c630752) (w 0x28e342868f0012 0x19fc4f582f70ea5 0x47c21d844f0ffe 0x16ac08687810946)) (q (w 0x2d61d483f10012 0xb2c1758c270b8d 0x25604a867a8177 0x1ccc060c1ed109d) (w 0x17142e080830716 0x18c00740c994e2 0x7b44af406380c2 0x23c2e387330242)))) (q (q (q (w 0x19743a5803f00c6 0x79c08c80bb012a 0x123c05a8131026a 0x1a141d480a30d26) (w 0x1a2c00483d50d1e 0x1d4280403f858a 0x12e0258353001e 0x104c1e3882d0d09)) (q (w 0x28f44bb408f8012 0x104c51f83c7011e 0x11bc1f4408f8012 0x2404ac413078e) (w 0x8f411385ea8147 0x23c05140b592ee 0x5ec144403f807e 0x27dc31d86b2811f))) (q (q (w 0x21c17b81e713d6 0xfc433d80b71322 0x204051c68b0752 0x1a2c3428ae90cfa) (w 0x20601f800909b2 0x73400284070075 0x1ebc33d82e31212 0xf54349868b0d0a)) (q (w 0x20401f84d90012 0x264438c84d28077 0x28ea040c0b31372 0x2042c784370162) (w 0x20625b8009078e 0x1a4c040827b0d19 0xf1c20988950b1a 0x1a14004803b007e)))))))) (q (q (q (q (q (q (q (w 0x10944c4403b858a 0x1e04251876905ee 0x1d440f3867f1322 0x19f41718a6703c2) (w 0xfc434583a915d2 0xec01f83c70b56 0x4b433e40818012 0x101c33f802b056e)) (q (w 0x24243458685039a 0x13641e382e314ce 0x2043498009007e 0x35c05a402b8076) (w 0x3cc5aa8395001e 0xaa040c18d044e 0xfc01d8081012a 0x27541f6402b8012))) (q (q (w 0x1624342868f1596 0xac00483c70d26 0xf5400a86848077 0xfe0158009002b) (w 0xfc35c820d0db9 0x28a01dc03b0056 0x1364574867d05c6 0x1a1434980090076)) (q (w 0xac00480150d16 0x3c404740158d16 0x5616280148077 0x75201fc4070cfd) (w 0x19742e385c105d2 0x101c548867f0a4a 0x54004829b0752 0x562b7802b08fe)))) (q (q (q (w 0xac1d48a930b8d 0x1a2c23f80150652 0x104c1e3882c802b 0x1a1400480150057) (w 0xacc0048015012a 0x5624780150012 0xd32040c9c30f01 0x1a543c084a3088a)) (q (w 0x23e00a83a90d0e 0x1a5204ac4e90d0d 0xb4c06640a3802a 0x174c04e824e8163) (w 0x173432b8ad2816b 0xb4c08e40cd8c7e 0x93c3bf80cc81b7 0x10e424d876d0bb6))) (q (q (w 0x33624b898b088a 0x71c04c8b0f13a1 0x236c2078063038a 0xea424e845d16fa) (w 0x2c4342824d0926 0x46434980cd1672 0xfc42b787d90842 0x2c604780a30926)) (q (w 0x33616c81f30b71 0x14a07fcbfb0541 0x161411b870f014a 0x29ac3e0803d05a6) (w 0x2c434340538462 0xd0a047c08f18c6 0x51417b81a709b6 0x236a052c4d1099e))))) (q (q (q (q (w 0xa4c05240b1891a 0x1ee454886f10a0e 0x15bc12e821f1036 0x23c00a83a90dd6) (w 0x40e401868e814b 0xd4a052c0a5011e 0x146428d893d0162 0x200c63986e08163)) (q (w 0x5404780a5192a 0x2a4435787f0814b 0x16410f87e68213 0x27145a8863d0a4a) (w 0x2ce424e83a108c2 0xea425b84bb09b2 0x111413f84fa821b 0x14b408689ab0872))) (q (q (w 0xea425d8a910f72 0x2941f8808f0fb2 0x2960478c990146 0x436297821115d9) (w 0x1a4442284010aed 0x81c28f8948821f 0x1624146818d0b52 0x86c348411189ea)) (q (w 0xb0c1738110823b 0x1a5408e810f09ea 0x1b0c4cc8844821f 0x260c01d410f821e) (w 0x86c36086f1010a 0x43c37686c10c56 0x152a01dc44707aa 0x73428385f70a5a)))) (q (q (q (w 0x61c15d81cb0b4e 0xa2414685650486 0x21616a82cf0596 0x10e442f863f15fd) (w 0x1734176410f888a 0x446222843910be 0x285c090c00b0d1d 0x10e4042810f092e)) (q (w 0x1a4407883a9088a 0xee08e82690076 0x1b4039873301f5 0x125c48c8110810b) (w 0x1a1207dc685021e 0xec27c80fb05a6 0x3ee24c83528077 0x43e36889c71089))) (q (q (w 0x12a201dc03b0d0d 0x1054185868d01de 0x16e2088c00b0d1e 0x21ec10d868505a6) (w 0x149c0888315040a 0x44622e800b0d1e 0x105451e836909f2 0xec1e38b6706c6)) (q (w 0x25604a803b8d22 0x28f42f480d90855 0x3661e384151392 0xec348800b012a) (w 0x25605984d08077 0x249410d867b09d5 0x2c24684871372 0x2dc1b182f716ce)))))) (q (q (q (q (q (w 0x1a1a096c6931392 0xec348812d088e 0x5361028574825b 0x4b434941718436) (w 0xcf43ee403b8076 0x5ee2468b12825b 0xbdc34789af0d1a 0x1a1c0058b6706c6)) (q (w 0x65601d84470d22 0x16244228ca11291 0x71e0908690834f 0xf1c2c481a70b41) (w 0x43e0878695082a 0x28d418b89590d19 0x2c130887b033e 0x2724384817b082a))) (q (q (w 0x1a4c0878b6706c6 0x2c06c410f8d0e 0x36441a869881b3 0x1a440ca803b021e) (w 0xf5c4d7410f838e 0x78625a86e483ab 0x7840d3c1a70d29 0x200c34981d503c3)) (q (w 0x7ec0cd41d587e6 0x7540f08692840f 0x65401d810f1006 0x364343403b838e) (w 0xb242648126821f 0x65623a847b094a 0x7561698b3d08d5 0x7920e0c2c30381)))) (q (q (q (w 0x3e4031800f005a 0x4ec04381130a02 0x1cc0f682c3038a 0x3e601d868a805b) (w 0x802089ca530949 0x8fa0f0c00b001a 0x11f41924201891e 0x1a1207cc0f9027a)) (q (w 0x2c0ca420d97ae 0x61c0964195882e 0x4b64c9828d02ba 0x27e402781911599) (w 0x102c20785630ad6 0x2c23e80f1094a 0x1a4c440819f082e 0x1a120c8cb790d16))) (q (q (w 0x1a54347821183aa 0x105c00588810436 0x43c0c8868b032a 0xee34880f90076) (w 0x264023885100c5 0x242023c8db03da 0x26f204cc69713f2 0x1d8c34340f9844a)) (q (w 0x7600e8308821f 0x64623984790acd 0x3f409486970821 0xc6c2364129879a) (w 0x7c45a581f88427 0xaec3aa41f185b2 0x236c246804b044a 0xb609d893d005a))))) (q (q (q (q (w 0x2a342b58049051d 0x11f446d40498d2e 0xe3c40685408097 0x12409741f9878e) (w 0xaec4ee81ca8443 0x56c0f2424381f2 0x3e412182bb03da 0x2c452541e580da)) (q (w 0x79c3c7868a8163 0x1a4420a86868487 0x86c078812c8497 0x1a12096c205067a) (w 0x4640e0812d01b6 0x105c1f8868d0f1e 0x4b6169800681b7 0x18c01a81e5001d))) (q (q (w 0xee45f38123123a 0x1a143c884170aaa 0x203c05b80c5025a 0x142c3c781310232) (w 0x36c17e84b3097e 0x105c00583f10d1e 0x1a2c348803b0496 0x90c34a8691082e)) (q (w 0x36e34884170076 0x2f5c34681710d09 0x2c347869303b6 0x105c34580db0d22) (w 0x40a06dc6950d22 0x46c4d141238016 0x233c32089c510a6 0x5c607882208237)))) (q (q (q (w 0x1a5420b81230d15 0x128a06dc69101b6 0x3220e0c3a90076 0x16240f38119091e) (w 0x206a064c1310016 0x1a4c627868d040a 0xfc45b581c10192 0x1a2c06d8691082e)) (q (w 0x1b8a0edc691082e 0xea425181e712fe 0x39456541e5882e 0x201402c85cf0be6) (w 0x8fc342817901cb 0x3143fd8131091e 0x2dac3498853017a 0x2c1f881e50d1e))) (q (q (w 0x105c06d81db0d16 0x15ca06dc6910076 0x47410841db840a 0x1a3c34a80db0f96) (w 0xf9a08ec6910016 0xda41e980d30222 0xf1c34880db1392 0x110206cc69101b2)) (q (w 0x203c09686850436 0x47434680d90d0e 0x1a3c34a80db07e2 0x36601d86910016) (w 0x124c34880c90381 0x10c4007411181b2 0x123c0748a6507a6 0x214a08ec49303ce))))))) (q (q (q (q (q (q (w 0x4b634983c7108e 0x36c01d82050bfa 0x13bc08886930d22 0x44601d81110d26) (w 0x7e20e0c35107c5 0x1a3c38b868501e2 0x70434a41e58016 0x15ca0f2c00b03ca)) (q (w 0x4b400581e504c2 0x15dc4c0819e825b 0x1a3a0f2c1230d2a 0x39208dc3a90236) (w 0x5e442980bd018a 0x316005868f07e2 0x1a143fd81310401 0x1a4c08d8695018a))) (q (q (w 0x444096868703ca 0x36c348800b0076 0x3642c6868a818b 0xacc34240d9818a) (w 0x1a3c345869517ae 0x3002072c6930016 0x11ec25683610262 0xf1c005868b0b6a)) (q (w 0x36c06280d901ca 0x76c0ab40e58d22 0x36434980e50d0e 0xee06d86910076) (w 0x366345819116cd 0x149c345847d0225 0x1a3c01d80db018a 0x39634a86910016)))) (q (q (q (w 0x67a062c0c50d15 0x11ec1b08881046a 0xec07280c50016 0x3a01dc69101b6) (w 0x24c432040c581d2 0x281a06dc4611386 0x25e18f8527012e 0x13544548029058d)) (q (w 0x1c2400782490622 0x25625b80948053 0x12dc0c680b309e1 0xa642e802881cb) (w 0x153c2b485290f61 0x1d242fb40e98aa2 0x164c29787f1059e 0xea42be8809116a))) (q (q (w 0xcc18683b48223 0xaac037815b071a 0x131411c403383da 0x44e18b84f680df) (w 0x46e005801f0d1d 0x1a4401d86890d2a 0x19fc09a87670d16 0xec344412d8d16)) (q (w 0xea43d3869282af 0x1a2c33f812d026a 0x56e2aa8598825b 0x1a1a0f2cb5b14c1) (w 0xe20fcc21b1116 0x1ac20c868503b6 0x1ac0cf888a8403 0xec34886930402))))) (q (q (q (q (w 0x8061068120833f 0xa7c0f2c1e50cf9 0x80434a8475041b 0x1fbc34342018832) (w 0x1a440cf82010423 0x67e01d8689025a 0x10bc2f0816b0711 0x7e420c8ab904c2)) (q (w 0x2c34987590d0e 0x5ae348803b0d12 0x8440fcc21b1115 0x80601d86890d22) (w 0x321422b8b59119d 0xb3c16a84cb10a6 0x792108cba30ff6 0x106434a84750546))) (q (q (w 0xec34486910422 0x1a243f786870242 0x5ac10086910076 0x4b633f812d033e) (w 0xe142348add11d5 0x1e2c5d182d5059e 0xd3c105416b843e 0x72c11280f900fe)) (q (w 0x1f409d87330562 0xb1a03ec13b0a0a 0xce069806d0066 0x462036c8450d29) (w 0xd4c1b3836f06f2 0x1c8c09888270922 0x128434a8589035e 0xea400f806d08ba)))) (q (q (q (w 0x1a4409686890242 0x1b6349803b0d16 0xea434a87a30e45 0x87c34481c7003e) (w 0x1a4c01d868b00da 0x1b403586ce80db 0x1b601d86890eb2 0x76c07b810b0309)) (q (w 0x178203fc6770832 0x131c217810b0712 0x1fc55c82610832 0x1ac349800b0cee) (w 0x1a4401d806d0d26 0x2884122406b825a 0x1b4031803280db 0x1654096813b10ba))) (q (q (w 0xce348821b00d6 0xc7c035811f11e9 0xea434886890242 0x1b601d868b07aa) (w 0xea42c5831f11e9 0x484035806d092e 0xec344868b07aa 0xb34342406d8d22)) (q (w 0x173433e803305de 0x118c22f82f50446 0x2b0417d84650d2a 0x1a2409084b300d6) (w 0x1b401d868b0d22 0x142424b859c80ff 0x1ac345806d00fe 0x18bc32f861e80db)))))) (q (q (q (q (q (w 0xea42c9831f11da 0x2c34787e30896 0x1a2c344806d07aa 0x1fe348806b0076) (w 0x190c31f84c507f9 0x1a1422683010462 0xcc2598ac1029e 0x1a54574867d00fe)) (q (w 0x112c1d48593003e 0x1b4005868f0fc6 0x1ac01d868b0d12 0x143c3dc40338d22) (w 0x244c18f83a911ea 0xc7c1d480e880db 0x1b42c987e30896 0x2c347821f0752))) (q (q (w 0x1ac34483d50d22 0xce019803b0d16 0x2f5c036c4590d29 0x1a1203fc00b0d1e) (w 0x4b4348807f03f2 0xa3a069c03300d6 0x30444dc816f015a 0x120415c845d08ee)) (q (w 0x19f2056c13d01da 0xb2c05680ed9512 0x244c34685271746 0x1a3442b800f00da) (w 0x244c20c8a770d0a 0x1ac069812100fe 0xce09680330d22 0x8b45628b1f0509)))) (q (q (q (w 0xbe422f84630696 0xeec2238ab10de6 0xcc18f83a90d0e 0xec344868b00d6) (w 0x29fc29f406d838e 0xb9c25585c70aca 0x1fe00584831796 0x25a056c0330d0d)) (q (w 0x4845eb86850436 0x25e348806b02ae 0x29c41a985610931 0x34e64184ab06e6) (w 0x81406983871561 0x19ec4d184750016 0xeec1ab813d0906 0x28342268c8281a7))) (q (q (w 0x19ec4d180d30d1a 0x34e1dd83570d2a 0x86c0a68bf90d19 0x2b409080d30d0a) (w 0x4b4035806d02ae 0x71a04bc0970d22 0x1a2404b806b02d6 0x22c15640ad8076)) (q (w 0xeec56582ff01be 0xec34481c70d0e 0x3ea019c033012e 0x15c425585610716) (w 0x1fc2418bcb149a 0xb9c23a868d0d0a 0x1a5409e88770d0a 0x1a4405680331226))))) (q (q (q (q (w 0x1ac04b806d025a 0xee24a88f48067 0x7c2035c7690101 0x3fa036c23103e6) (w 0x14c3e0806d10b6 0x1a2c34a83a905a6 0x7cc5928aec80a7 0x20606d88ce80ff)) (q (w 0x26b431080b514d5 0x149c03f8bff02fe 0x1a2c34a83a90026 0x16ca029c23100a6) (w 0x27da03fc52d08ce 0xd34233863b06ba 0xb642e802c8117 0x22a04bc0f10161))) (q (q (w 0x1e0457f84a308ca 0xb4047408b8752 0x1a2c01981b10d12 0x202403f8180815b) (w 0x224225843b02ca 0x2b434987710afa 0x1a3c0458c630232 0x1a5402986850d16)) (q (w 0x318c035867e815b 0x19f40408693005a 0x2fac0aa86250706 0x212c3448bff011e) (w 0xea4056801f0a4e 0x14c34586950d0a 0x17bc546402d8066 0x15ac3f6405381e2)))) (q (q (q (w 0xcc05286868103 0x29633d8684811f 0xf1432285af10b5 0x1184312838302e6) (w 0x1ebc3f18237028e 0x41c05c81051842 0x29b2056c231021a 0x247c02c8067013a)) (q (w 0x2dc056899105ee 0x1a2404783d5014a 0x4c0458693074a 0x25c33e40138d0a) (w 0xb434583a902a2 0x19fc5b780678066 0xb43458693106a 0x12c439d8a2c8117))) (q (q (w 0xbdc41087c9062e 0x19c4c882470d1a 0x22c05b88350cfe 0x23c1e386930ade) (w 0x4c019802d0d16 0x1a5434983a50d12 0x4e347802d0d16 0x27dc5f285090039)) (q (w 0x18c431b8625008a 0x270c2308465088e 0x47c3c084a3138a 0x44200ec57d0752) (w 0x15f403f8771092e 0x15f4404807f003a 0x1a2c34a810d0026 0x1a2c34a8803005a))))))))) (q (q (q (q (q (q (q (q (w 0x1c2438e4013805a 0x7641385c500fa 0x1c22016ca730d61 0x1161f783e70102) (w 0x2fa033c3c11661 0x1d4022800f06ca 0xb2c1cf85c4808b 0x117422f82ef03d6)) (q (w 0x107c08f87810cd2 0xf541db868b0ade 0xcc00a86890012 0x9ec0e740758026) (w 0x1141a9407d87aa 0x18c00e8491024a 0x1a14194818d10ba 0x79c08c882700fa))) (q (q (w 0x107c03a8131080e 0xf541db868b0ade 0x4c00a86890012 0x2a0a00ec68f0066) (w 0xc6447640458876 0x12444dc802c80eb 0x1fec05d8109104e 0x1a343f88025007e)) (q (w 0x16ac00e825f042e 0x1a2c1d4856f083e 0x1a2400483d5076e 0x760198013002a) (w 0x22740d485150c95 0x18fc07480770c62 0x5e1a380170c86 0xf40d2845b16e9)))) (q (q (q (w 0x14ac4ce808d09c2 0x152c2a88553150a 0x143c08f8ac312d2 0x2eac1a380170896) (w 0x11400e865f063e 0x1a2c34483a9076e 0x4c004801507aa 0x9f450b40138066)) (q (w 0xb542fa839d0746 0x1a7c12940179096 0x160c109401d964e 0x149c1698a5d1656) (w 0x137441784de804b 0xf0420e83f6805b 0x168c0f6829c807b 0x2e6c006802f0792))) (q (q (w 0x13dc2798a310a6e 0x12dc0b180b301ca 0x65c306400d831a 0x11c49e8b5a805f) (w 0x2412023c14108fa 0x1dbc29985f709c6 0xc7c0c98be9055e 0x160c140407d8d62)) (q (w 0x17d403680cd184a 0x10b407a406d8fea 0x19ec1778105013e 0x60c11b898b0c26) (w 0x2fec42d806d0542 0x1b6118877705a6 0xdc43df870b0609 0x63425b80b301ca))))) (q (q (q (q (w 0x93c129822f028a 0x1a3c3498033002a 0xf7c3118c3880ff 0xbf459983bd0186) (w 0x124c03f868d17c2 0x1a1c01980150d2a 0x19f203fc0130566 0x5742928a890096)) (q (w 0x1a3c25b80b301ca 0x71402540818026 0x88c364404b810e 0x193402588ff0cfa) (w 0x1a3417e813d01e2 0x1fc31a80b70102 0x1a140c682b30d0e 0x4c249869300da))) (q (q (w 0x1a2400a86950d1e 0x1f3c27e406d8066 0xc141048687025e 0x2cc072847d0566) (w 0x1a34078818d096e 0x202c4b282cb0d0a 0x5434a806d0112 0xcc34780130d12)) (q (w 0x143c08982a680db 0xb3c40486850d1a 0x202c4b28bd502ca 0x1a4c34780890afa) (w 0x2b5a03fc06d074a 0x2fbc29181cd000a 0x254269850706d6 0x1c434684b70166)))) (q (q (q (w 0x1ebc0d081450032 0x1a4c34782310cf6 0x14940764005874a 0x1732006c0e5001a) (w 0x662a5854d073a 0x15fc00c85250b85 0x22dc17d8bef0af6 0x34346848b0a12)) (q (w 0x1a5400286850652 0x284349868700fe 0x1a3c03683f1074a 0x193c01240058066) (w 0xb4c2df8625142e 0x2fac249823113ea 0x5434a85270026 0x3600280330d12))) (q (q (w 0x1b662489770fed 0x155c2ad85f50059 0x2fac00e824f0a4e 0xcc00a86950a4e) (w 0x740238658803b 0x34342806d0d0e 0x19f434984d90d1a 0x1a5429380131512)) (q (w 0xcc0028689002a 0x18fc0d18686801b 0x189420985550b06 0x8c44fa81d514ba) (w 0x1a54260852717d6 0xb200ec033002a 0x12cc50a801d002e 0x124c5f5800d0982)))))) (q (q (q (q (q (w 0x5434a85270026 0x3600280330d12 0x1a2400a8bd70d29 0x2d6c33e401d8066) (w 0x4f40948a890956 0x3c4159868700d2 0x233c22e801d0d0a 0x1364009800d0b2a)) (q (w 0x1a2400a86950a4e 0xeda006c0050066 0xcc00280a10372 0x15c3d7402d801a) (w 0x8c45e2867b13ea 0xedc18f80130926 0x3401980050142 0x2a1c5d34047805a))) (q (q (w 0x324202bc6b1049e 0xd1c43f801b006e 0x2cc41ce852904da 0x150c596401b863e) (w 0x2dc00dc01b17b2 0x2b0c2cd895300ae 0x120c13c88090b32 0x124c02386850652)) (q (w 0xedc343831f0026 0x3401980050142 0x7fa002c02d0d2a 0x1410f8033002a) (w 0x3c442a8004801b 0x24cc4e68256805b 0x1f3c161804b03c6 0x18b401680b70c6a)))) (q (q (q (w 0x15bc002828b01e2 0x4c15986870066 0x1a3c349800d0d0a 0x1764101843e801b) (w 0x2f4003839705ae 0x1a1c2288b830cf6 0x202400980e30056 0x3400a86950afa)) (q (w 0x1e01980050d12 0x1a340c88a3d0a61 0xae20983c704be 0x3f4016cb5b0955) (w 0x504078847d0256 0xca4015868700d2 0x10433e80070d0a 0x4c344800d0b2a))) (q (q (w 0x4e2003c0050066 0xb5416786030766 0x4e2006c3850fb6 0x6f40a586030172) (w 0x1ebc33d82cd05a2 0x39c0a284268057 0xdb442a82530a0e 0xfe403383fa806f)) (q (w 0x6ac219833f1922 0xb6c1ce83a303de 0x31b43f881fd0212 0xa433f4047843e) (w 0xdc0238969020e 0x340158685005e 0xb2c34684b706b6 0x7f43f889130262))))) (q (q (q (q (w 0x124c2b7828b0ff6 0xe94349868f000a 0x4c00380a10d0e 0x2f0c28b40078066) (w 0x3c415982150d0e 0x15bc1458493002e 0x1c5c342821f11d6 0x149c54883a317d6)) (q (w 0x1c34480150d2a 0x3601980050026 0x34014c0a1076d 0x4fc0b8400d8066) (w 0x233c020845d0cfa 0x5434286950652 0x140098689003a 0x34019800709b2))) (q (q (w 0x156456786f2803b 0x255459b85290aa6 0x8c408081790bbe 0xc7c00684d9000a) (w 0x2015c007003a 0x2f5443f84e3013a 0x2fa403e85271746 0xc7c01980a1070a)) (q (w 0x2dc4a9801a8003 0x2b0c0ba859b0b32 0x124c24182791012 0x284343831f0026) (w 0x7400086950652 0xcc0028007001a 0x1b0a000c02b0d0a 0x1b02002c6b7002a)))) (q (q (q (w 0x4d403540078046 0x4e19e89a4801b 0x198200dc2251109 0x3543f0401d8012) (w 0x241437e892f0266 0xae00486d08047 0xd4a017c44b0641 0x2072019c86513be)) (q (w 0x416982f30f3a 0x416085a6806f 0x109461284708083 0x2ddc3c084a30c9e) (w 0x1624020869b026a 0x1ee428380370db2 0xde001821f0752 0x1e7433f81e712b5))) (q (q (w 0xb4c345885f125e 0xc34480150d2a 0x64453140418002 0x10431384130ea2) (w 0x40018689078e 0xd62025c693008f 0x15e11380f30ea2 0xc344804b0d0a)) (q (w 0x15a025c0010d26 0x24c0a140578002 0x6743a581fb129e 0x13c4fc800f00ca) (w 0x5ec54681710092 0xcf407883c70622 0x2644000823d0026 0x126000823d015e))))))) (q (q (q (q (q (q (w 0x19fc00688871079 0x1a5401080490cba 0x1a140138493002a 0x12c3498001008e) (w 0x1b40238684801b 0x1a24349800d0d16 0x76a006c6930006 0xfc4006869116ca)) (q (w 0x12620a81da808f 0x702025c0d70861 0x48c06c404f8016 0x1a445b2804f0d2a) (w 0x11c34983f1001a 0x360068690808f 0x13e00082290299 0x1a9c4458259098d))) (q (q (w 0x46c34440658002 0x1a4c00680650d16 0x161c2e14047808e 0x162410f8aed0a4a) (w 0x13c34580470d2a 0x36349800d00ca 0x2dfc04a40479016 0x19e2938a5c80cb)) (q (w 0xcaa034c0011045 0x134a035c00102d2 0x1654059809503ee 0x1b60008161001a) (w 0xadc581853913c5 0x441380331372 0x16c0de806e8067 0x2dec48f86430c7e)))) (q (q (q (w 0x1c618f84e680df 0x1f602e821d1751 0xea03fc9d1191d 0x77457c85bd023e) (w 0xee345831f08b6 0x148c1c9813b0181 0x14dc4e0867d10fa 0x32c25b80b3012a)) (q (w 0x12441d4803b0d1e 0x197441383db06a6 0xf5425d84070cfe 0x107c00681610b2a) (w 0x1a5400a86890d16 0xee0008691008e 0x1e6111807905d9 0x2a40bb80630035))) (q (q (w 0x409f84830cba 0xfd42a1815a8037 0x1442218b3117b2 0xe8c1ce801b0cfe) (w 0x1e433e845b0732 0x1a2424983d5063e 0x6d200dc695002a 0xf2c33e818f00c2)) (q (w 0x148c19b874103b2 0x1b4148850706d6 0x1a3c25b80b3012a 0x340b085950036) (w 0x1a44023803b0002 0x23d42a986a28077 0xc7c4558bab12aa 0xdcc03b40518752))))) (q (q (q (q (w 0x1f9c037803300b6 0x1494287865d0276 0x87c54887b90cfe 0xea410b8045080e) (w 0x1a3c25b835b0cfa 0x1a2401d868b00a2 0xf540068691002a 0x402386950976)) (q (w 0x202402f86208067 0x14ac2a9821f059a 0x1c42ef89550b3e 0x5434484d9063e) (w 0x143c3198074808b 0x2a443dc81bd0392 0x2022028c2cd042e 0x18632186210afe))) (q (q (w 0x17c026803d0bed 0x1441d1839d00c2 0x87c3f882d1059a 0x1a24022849307aa) (w 0xcc3488695002a 0x11c00684bb0076 0x90406782628067 0xf6000804a8077)) (q (w 0x1a1201dc0010075 0x62c3a8404580ae 0x89c1ac8329051a 0x11e000800d0d0a) (w 0x100c1c08ab50b31 0xd443f8a850ab2 0x1d44463831f050a 0x89c1ac80dd0d1e)))) (q (q (q (w 0x343428047004e 0x29c00080450d12 0x10a013c0330002 0x89c0d981b703ae) (w 0x312019c0010316 0x19c347403594ca 0x2c006857d0d0a 0x4743fd4043804e)) (q (w 0x10c02486950d16 0x64401a4045804e 0x2dac344803d008a 0x9a01ac02707aa) (w 0x2a2c268403d83b6 0x16542b687470616 0x19fa022c001001a 0x1141d4865d0b2e))) (q (q (w 0x584152800d0d16 0xf420c8229040a 0x1fa01ec001004e 0x2141c68091040e) (w 0x20c09d84910016 0x154035800f008b 0x1a5433e880700d2 0x19741ed825b06a6)) (q (w 0x37403e831f0926 0x9c01e804300e2 0x3401f8001006a 0x11e22c8026807f) (w 0x11d4023820d0cfd 0x9c01f868b0d2a 0x9c005868f0086 0xd540228352807f)))))) (q (q (q (q (q (w 0x3c01787e3171e 0x177432e882700d2 0x14a433f806b098a 0x2bb42cb805500b6) (w 0x37c10f83a9100e 0x1c433e80dd01c2 0x1a54345831f00fa 0x3401f84190d1e)) (q (w 0xf4013800b006a 0x3634280010086 0x31c01d8033001d 0x326c11e84cd02c2) (w 0x9c1028001004e 0xbcc16586b4805f 0x133410f80010042 0xbc0138c9b047a))) (q (q (w 0x19fa006c001001a 0x1692013cc6300f6 0xb0413984211206 0x1a44004869505a6) (w 0xbe0008685001a 0x43c0a98ba30d1d 0x24bc013802f0d26 0x1a1c004869505a6)) (q (w 0x3434486910d0a 0x4ca017c0010926 0x111c3f0890512d2 0x1a543f9802e8067) (w 0x1a44342800d0012 0x1a544378028805f 0xbc00680090d0a 0x117c02c8b92805f)))) (q (q (q (w 0x2ea40388ab108c6 0x1d6422383bb0de6 0xbe0178690806b 0x99a01dc00d0d0d) (w 0xf6000800d03be 0xbc0058103009d 0x1a4c3ac8689034e 0xec1c8803f8076)) (q (w 0x8a4102803c8087 0x6ea01ec00102c2 0x106c112874b00c6 0x81401e8579056e) (w 0x400681610452 0x323c2b083fe807b 0x185c0b3819b037e 0xbc00580ef0cde))) (q (q (w 0x116000848f088e 0x3c0b483eb12dd 0x165409880450ef2 0x2012022c0010e96) (w 0x11401e404782f2 0x124c0178c630232 0x45453a8126808b 0x45c2074049891e)) (q (w 0x1cc024800f0132 0x1142b883610e66 0x464098802f0016 0x124c2478c630e96) (w 0x15941ff40458002 0xaf40cd87a9191e 0x3bc337861702ce 0x4247802f0016))))) (q (q (q (q (w 0x34429081268093 0x1243bc800f02d2 0x123c0238055008a 0x200c34486950e96) (w 0x46401e821f006a 0x4c401f868f18c6 0xbc00584930086 0xbe34280010076)) (q (w 0x99201ac00104c5 0x432e403d8002 0x10e00080d6807f 0xb02022c0010479) (w 0x437c40478002 0x12e00086fe8093 0x1c1a026c0010ee5 0x438640518002))) (q (q (w 0x15e000873080ab 0x19e202cc0010e79 0x43a9405b8002 0x186000875c80bf) (w 0x1daa031c0010ec9 0x430040678002 0x1ae00087b280d3 0x20aa036c0010f79)) (q (w 0x43e3406f8002 0x1ce000865a80e3 0xe5203ac0010ea1 0x43ef40778002) (w 0x1ee000877880f3 0x8a203ec0010521 0x40b0407f8002 0x20e00083dc8103)))) (q (q (q (w 0x82042c00102bd 0x411340218002 0x22600080c6810f 0x562045c00104e5) (w 0x41d8408d8002 0x2460008bbe811f 0xc2049c00101e5 0x10942db40018002)) (q (w 0x31e41ec40318b06 0xe8c17c86650a96 0xc6c0be85f70bae 0x2cac1e885550b06) (w 0x26b41698bfb0e1e 0x1a3c01d84bb0a4e 0x15c117803c812b 0x13c40b781890eee))) (q (q (w 0xc4c00880830a4a 0x1f44a187bf05ee 0x3404a84b70166 0x4601d86930102) (w 0x1940088bd70d1d 0x463f980810022 0x1a52015c02b0d99 0x44006803d8012)) (q (w 0x13e027800d8d22 0x2ea201ec03d0d21 0x4434a405d80ba 0x19f409f802c8023) (w 0x1a3c241821f00ba 0xbc345801108ea 0x1a14006800b009e 0x1141948672801b)))))))) (q (q (q (q (q (q (w 0x15a008c00d010e 0x21c34980f100b2 0x26c008800d0112 0x21c0a686910076) (w 0x843fd4011801a 0x36008800d005b 0x4608f88010c49 0xbe006804700c1)) (q (w 0x21c04980750095 0x4ec1d5867c8077 0xf1c02f802f05ee 0xbc1e1867e805f) (w 0x42017c021041e 0x1a4c2be8995132e 0x1a3401d820f005e 0x4600680f10042))) (q (q (w 0xbe02180850069 0x14245fd8bef0045 0x8c02086928047 0x34342868d05a6) (w 0x8e34586870d22 0x1a1c01180110d15 0x69453e40118d12 0x125c24d883b0692)) (q (w 0xa64382402385a6 0xc419d8be10aaa 0x181a01ac2d308a6 0x74c0488b530be2) (w 0x1f341a0855d077e 0xee17e83d907be 0x1954115863913ed 0x29741c0846d1872)))) (q (q (q (w 0xb4c01888790e8a 0x240c024403185fa 0xb4c1ea808b0842 0x8c03c4041808e) (w 0x87c14d82f305fa 0xcc34980470082 0xb4c497868d004e 0x1a2c342800d0022)) (q (w 0x9e01087808047 0xee41a184950f21 0x14c20582fd062e 0x9c22e868d0842) (w 0x4400680f107aa 0x14400740118046 0x44345402380da 0x142c3e640118d12))) (q (q (w 0x2144ba40278606 0x24c03d80550096 0x12bc5b5403380fe 0x1fc2bb8693001a) (w 0x1a32020c68b0022 0x1fc4924043801a 0x1c3a024c0110d12 0x12fc28385a70af6)) (q (w 0x1a1c34282fd05a6 0xcc02184b3008e 0x12400880410d12 0xce008800b0d1e) (w 0x19fc020c4490f1d 0xcc0248c630d0e 0x424440338d16 0x672000c415008a))))) (q (q (q (q (w 0x1dc025805911f6 0x1394347404981e2 0x12e005800d0d1a 0xf42027c0110066) (w 0x19c03b82cb02de 0x1a4c028802312ee 0x7840008687189e 0x134346868f0d0a)) (q (w 0xcc008800b009e 0x40244023801a 0x8c005868503c2 0x44019804b009a) (w 0x1a42000c6890d16 0x8e00080118052 0x10a003c0070d7d 0x2011c02312ca))) (q (q (w 0x8c005868f003e 0x63458c40018d16 0xf3c0758b5500d6 0x24c0468069001e) (w 0x7e0068045010e 0x7c009818700ad 0x25aa009c045011a 0x104c1e3847d147a)) (q (w 0x8e0068038803f 0x30cc3968031004d 0x29743a2870f0a5a 0x11c34382fd10f2) (w 0x8c346867f00e6 0x1a4c000849305a6 0x92018c685001a 0x130400b8beb0386)))) (q (q (q (w 0x42498527142e 0x20e4396401785a6 0xec4da88750d8e 0xbf401a802707b2) (w 0x5c347801f0d0e 0x124c16980230d1a 0x3401886930002 0x600681e90d0a)) (q (w 0x8434487fb0025 0x60068c0d0002 0x4e02189650052 0x60218be30001) (w 0x482009c0130d21 0x1a22000c0130002 0x1a44009c0010146 0x17da00fc011002f))) (q (q (w 0x304a010c43b0432 0xe9c010849f1472 0x12cc11d89ed13e6 0x1a2a010c95d026e) (w 0xac00f80210036 0x402180170142 0x7200dc6910d0a 0x1a4c00983f10006)) (q (w 0x16c42c401d8002 0x62c0318075001e 0xca434a8287030e 0x40228087005e) (w 0x3c050802a801f 0x136425c801d0026 0x1a44000800d0036 0x8600086948037)))))) (q (q (w 0x190c18c838107e9 0x15fc302801903a2 0xbec1808bef0aaa 0x1a342458509116e) (w 0x4c00186930036 0x1a1400680210012 0x3c00440038d22 0x3400084b90dd6)) (w 0x21c022801d0332 0x4c0030036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,16644489256),(2,819724409534857270),(3,1117010367546884150),(4,16643989544),(5,2040039),(6,229),(8,16644014167),(10,17114521721),(11,2031702),(13,16643842088),(15,2031740),(16,254),(21,136353669955668),(22,1499177),(27,76472454256422090581663785),(28,1139536065151549495),(30,16644735102),(31,14295474325),(32,53332018462749),(33,100),(34,1499315),(35,16980091037),(38,16711622710),(55,140204713124023),(56,16980590766),(63,16711622696),(67,12416639016),(71,959374485118812308),(85,140202833797333),(100,77078356174453373866934305),(182,8389435428),(202,140204444491991),(214,68726859538473),(228,33551454981412405790564396),(250,9408879910273146044456),(281,14362312789),(304,128108541542441),(575,17114579068),(609,85770296402017),(741,463926292795285545),(919,17114833084),(981,68726255386672),(1020,136904768676053),(1022,140204713042000),(1088,136904298913976),(1093,136904298897592),(1212,1148519072331612183),(1372,136904768757973),(1376,68726255534148),(1391,56630687997974),(1490,7248404528),(1527,8389492795),(1532,68726389776469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753257 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x2437781f50dcd 0x6c0018045010e 0x1ff42e140038002 0xea4038858905d2) (w 0x1fc44585890d16 0x5140b640098006 0x12cc56082f7011e 0x1a4c346800b0d1e)) (q (w 0x1fc01086870012 0x130a007c00d0006 0x1a4c345800f007e 0x1a3401086870012) (w 0x1fc343888b001a 0x11c39740098006 0x1a2c06480410cfe 0x1fc11986931102))) (q (q (w 0x1a340048bf90006 0xc00580210d1e 0x98455c4003801a 0x26001800d0016) (w 0x5b417681490391 0xc00a8036801f 0x1afa009c6930d22 0x160008013000a)) (q (w 0x12009c5cb0005 0x1634580210022 0x13434680130d1d 0x9843fc85750d12) (w 0xc00680050016 0x84037801e800b 0x10a002c0050d26 0xc1d4821f0f56)))) (q (q (q (w 0x1a1c002868b0023 0x3401c8006800b 0x1c0558020800f 0x172c00740078d26) (w 0x87c2848ba517de 0x1a140018007035a 0xac00280170086 0xb400140078002)) (q (w 0x243434003800e 0xf54001c003000a 0x11fa002c001007a 0x84345848f0022) (w 0x1a240028021032a 0x1c0098042800f 0x26002800b0d1e 0x1a5456f804512f1))) (w 0x24002804d0d0a 0x1a3c0008003000e 0x50016 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h32 h36 h44 h52 h56 h58 h59 h64 h76 h79 h100 h110 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),Z2203,Z3471⟩,⟨(R u79 Z334 79),Z1375,(R u79 Z2417 79),(R (R Z3922 u12 12) u76 76)⟩,⟨(R Z669 u69 69),(R u36 Z1728 36),(R (R Z2696 u100 100) u120 120),(R Z669 u69 69)⟩,⟨(R Z957 u17 17),(R u37 Z1972 37),(R u57 Z3112 57),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z63 65),(R u56 Z1201 56),(R (R Z2275 u76 76) u100 100),Z3521⟩,⟨(R u1 Z414 1),(R u21 Z1461 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4018⟩,⟨(R u79 Z764 79),(R u36 Z1774 36),(R (R Z2802 u117 117) u120 120),(R u79 Z764 79)⟩,⟨Z990,(R u36 Z2022 36),(R (R (R Z3205 u110 110) u122 122) u128 128),Z990⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2336,Z3663⟩,⟨Z477,Z1545,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4063⟩,⟨Z818,(R u36 Z1831 36),(R (R Z2856 u117 117) u120 120),Z818⟩,⟨(R u21 Z1050 21),(R u57 Z2076 57),(R (R Z3258 u123 123) u128 128),(R u21 Z1050 21)⟩⟩,⟨⟨Z173,(R Z1337 u122 122),Z2385,Z3773⟩,⟨Z532,(R u79 Z1595 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4141⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z2939 121),Z924⟩,⟨(R u85 Z1111 85),Z2145,Z3351,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R Z2217 u123 123),Z3489⟩,⟨(R u79 Z346 79),(R Z1390 u123 123),(R u79 Z2424 79),(R (R Z3930 u12 12) u76 76)⟩,⟨Z703,(R Z1737 u33 33),(R u56 Z2764 56),Z703⟩,⟨Z969,(R u101 Z1986 101),(R u121 Z3132 121),Z969⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1230 u96 96) u120 120),(R u37 Z2287 37),Z3560⟩,⟨(R Z429 u137 137),(R u85 Z1481 85),(R (R Z2484 u110 110) u128 128),Z4032⟩,⟨(R u79 Z772 79),Z1784,(R u56 Z2812 56),(R u79 Z772 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u56 (R u36 Z2028 36) 56),(R (R (R Z3210 u110 110) u122 122) u128 128),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),Z1288,Z2342,Z3670⟩,⟨(R Z481 u12 12),(R Z1550 u96 96),Z2580,Z4116⟩,⟨Z896,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u56 Z2875 56),Z896⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),(R Z3263 u123 123),(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1341,Z2394,Z3817⟩,⟨(R u79 Z551 79),(R u79 Z1599 79),Z2630,Z4152⟩,⟨Z929,(R u101 Z1935 101),(R u121 Z2943 121),Z929⟩,⟨(R u21 Z1130 21),(R (R Z2166 u110 110) u122 122),Z3415,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,(R u56 Z1189 56),(R Z2222 u123 123),Z3496⟩,⟨Z401,Z1422,(R u79 Z2428 79),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z720 u110 110),Z1758,(R u56 Z2768 56),(R Z720 u110 110)⟩,⟨Z979,(R u101 Z1996 101),(R u121 Z3144 121),Z979⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1239 57),(R u101 Z2316 101),Z3635⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),Z2488,Z4048⟩,⟨Z777,Z1809,Z2823,Z777⟩,⟨Z1036,Z2046,Z3231,Z1036⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,Z3749⟩,⟨Z502,(R u32 Z1558 32),(R Z2589 u122 122),Z4123⟩,⟨Z903,(R u101 Z1895 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z903⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),Z3320,(R u21 Z1080 21)⟩⟩,⟨⟨Z286,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3825⟩,⟨(R u79 Z557 79),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z2642 u123 123),Z4167⟩,⟨Z941,(R Z1957 u110 110),Z3098,Z941⟩,⟨(R u21 Z1141 21),Z2170,Z3422,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1196 32),Z2261,Z3505⟩,⟨Z405,(R (R Z1441 u76 76) u96 96),Z2444,Z3950⟩,⟨(R u79 Z757 79),(R u36 Z1770 36),Z2796,(R u79 Z757 79)⟩,⟨(R Z983 u81 81),Z2011,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1251 57),Z2330,Z3647⟩,⟨Z465,Z1533,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4056⟩,⟨(R (R Z799 u12 12) u15 15),(R (R Z1814 u97 97) u100 100),Z2850,(R (R Z799 u12 12) u15 15)⟩,⟨Z1040,Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R u36 Z151 36),Z1326,Z2352,Z3756⟩,⟨(R Z506 u76 76),Z1571,Z2594,Z4132⟩,⟨Z920,(R u37 Z1907 37),(R u57 Z2926 57),Z920⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3325,(R u85 Z1106 85)⟩⟩,⟨⟨Z293,Z1368,Z2413,Z3871⟩,⟨(R u79 Z645 79),(R u36 Z1723 36),Z2675,(R u79 Z645 79)⟩,⟨Z945,(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),Z945⟩,⟨(R Z1154 u151 151),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3443,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1167 85),Z2205,Z3473⟩,⟨(R u79 Z335 79),Z1381,(R u79 Z2418 79),(R (R Z3923 u12 12) u76 76)⟩,⟨Z671,Z1729,(R (R Z2698 u100 100) u120 120),Z671⟩,⟨(R Z959 u17 17),(R u37 Z1974 37),(R u57 Z3117 57),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1202 32) 56),Z2276,Z3522⟩,⟨(R u1 Z415 1),(R u21 Z1462 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4023⟩,⟨(R u79 Z766 79),(R u36 Z1775 36),(R (R Z2803 u117 117) u120 120),(R u79 Z766 79)⟩,⟨Z992,(R u56 (R u36 Z2023 36) 56),(R (R Z3206 u122 122) u128 128),Z992⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1274 121),Z2339,Z3665⟩,⟨Z478,Z1546,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4064⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u56 Z2862 56),(R (R Z829 u76 76) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),(R (R Z3259 u123 123) u128 128),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z179,(R Z1338 u122 122),Z2387,Z3774⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1596 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4146⟩,⟨Z925,(R Z1931 u166 166),(R u121 Z2940 121),Z925⟩,⟨(R u85 Z1112 85),Z2152,Z3352,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1180,(R Z2219 u123 123),Z3491⟩,⟨(R Z349 u69 69),(R Z1391 u123 123),Z2425,(R (R Z3931 u12 12) u76 76)⟩,⟨Z709,Z1755,(R u56 Z2765 56),Z709⟩,⟨Z970,(R u101 Z1987 101),(R u121 Z3137 121),Z970⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1233 u96 96) u120 120),(R u37 Z2290 37),Z3610⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),(R (R Z2485 u110 110) u128 128),Z4033⟩,⟨(R u79 Z773 79),Z1785,(R u56 Z2813 56),(R u79 Z773 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2029 36),Z3211,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1296,Z2343,Z3704⟩,⟨Z491,Z1553,Z2583,Z4117⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z897⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2100 121),Z3317,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z268 u5 5),Z1353,Z2399,Z3820⟩,⟨Z554,(R u32 Z1614 32),Z2636,Z4153⟩,⟨(R Z930 u81 81),(R u101 Z1937 101),(R u121 Z2944 121),(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),(R Z2167 u122 122),Z3417,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u56 (R u32 Z1191 32) 56),Z2250,Z3500⟩,⟨Z402,Z1424,Z2435,(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z721 u110 110),(R (R Z1760 u97 97) u100 100),(R u56 Z2769 56),(R Z721 u110 110)⟩,⟨Z980,(R u101 Z1997 101),(R Z3155 u117 117),Z980⟩⟩,⟨⟨Z87,(R u57 Z1242 57),(R u101 Z2320 101),Z3639⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),(R u57 Z2490 57),Z4049⟩,⟨(R u32 Z791 32),Z1810,Z2824,(R u32 Z791 32)⟩,⟨Z1037,Z2052,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1037⟩⟩,⟨⟨Z139,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2347,Z3752⟩,⟨Z503,(R u32 Z1560 32),(R Z2591 u122 122),Z4124⟩,⟨(R Z904 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57),(R Z904 u17 17)⟩,⟨(R u21 Z1083 21),(R Z2112 u97 97),Z3321,(R u21 Z1083 21)⟩⟩,⟨⟨Z287,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3854⟩,⟨Z558,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2644 u123 123),Z558⟩,⟨Z942,Z1958,(R (R (R Z3099 u122 122) u123 123) u128 128),Z942⟩,⟨(R u21 Z1142 21),Z2188,Z3424,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 (R u32 Z1197 32) 56),(R (R Z2271 u76 76) u100 100),Z3506⟩,⟨Z406,(R (R Z1445 u76 76) u96 96),Z2450,Z3951⟩,⟨(R u79 Z761 79),(R u36 Z1771 36),Z2797,(R u79 Z761 79)⟩,⟨(R Z984 u81 81),(R u36 Z2016 36),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z984 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1256 u17 17),Z2332,Z3649⟩,⟨Z466,Z1536,Z2541,Z4057⟩,⟨(R u79 Z805 79),(R u36 Z1819 36),Z2851,(R u79 Z805 79)⟩,⟨Z1041,(R u57 Z2067 57),Z3251,Z1041⟩⟩,⟨⟨(R u36 Z157 36),Z1328,Z2353,Z3757⟩,⟨(R Z507 u76 76),(R Z1579 u15 15),Z2613,Z4133⟩,⟨Z921,(R u37 Z1908 37),(R u57 Z2927 57),Z921⟩,⟨(R u85 Z1107 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3326,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1369,Z2414,Z3872⟩,⟨(R u79 Z647 79),(R u36 Z1724 36),Z2677,(R u79 Z647 79)⟩,⟨Z946,(R u37 Z1969 37),Z3105,Z946⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3449,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2211,Z3475⟩,⟨(R u79 Z343 79),Z1384,Z2420,(R (R Z3924 u12 12) u76 76)⟩,⟨Z672,Z1730,(R (R Z2699 u100 100) u120 120),Z672⟩,⟨(R Z962 u17 17),(R Z1983 u167 167),(R u57 Z3118 57),(R Z962 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),Z1214,(R u37 Z2278 37),Z3524⟩,⟨(R u1 Z417 1),(R (R Z1470 u30 30) u157 157),(R (R Z2482 u110 110) u128 128),Z4024⟩,⟨(R u79 Z767 79),Z1782,Z2806,(R u79 Z767 79)⟩,⟨Z995,(R u56 Z2025 56),(R (R (R Z3207 u110 110) u122 122) u128 128),Z995⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),Z2340,Z3666⟩,⟨Z479,(R Z1547 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4114⟩,⟨Z883,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u56 Z2863 56),Z883⟩,⟨(R u85 Z1060 85),(R Z2086 u33 33),(R (R Z3260 u123 123) u128 128),(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1339 u122 122),Z2388,Z3810⟩,⟨(R (R Z534 u12 12) u15 15),Z1597,Z2626,Z4147⟩,⟨Z926,(R u101 Z1932 101),(R u121 Z2941 121),Z926⟩,⟨Z1128,Z2158,Z3378,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1182,(R Z2220 u123 123),Z3493⟩,⟨Z370,(R Z1392 u123 123),(R u79 Z2426 79),(R (R Z3932 u12 12) u76 76)⟩,⟨Z718,Z1756,(R u56 Z2766 56),Z718⟩,⟨Z971,(R u101 Z1988 101),(R u121 Z3138 121),Z971⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1234 u96 96) u120 120),(R u37 Z2291 37),Z3613⟩,⟨(R u65 Z441 65),(R u85 Z1484 85),(R Z2486 u128 128),Z4034⟩,⟨(R u79 Z774 79),(R Z1791 u33 33),(R u56 Z2814 56),(R u79 Z774 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u56 (R u36 Z2030 36) 56),Z3225,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2344,Z3746⟩,⟨Z492,(R u32 Z1554 32),Z2586,Z4121⟩,⟨Z898,(R u101 Z1889 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z898⟩,⟨Z1076,(R u121 Z2102 121),Z3318,Z1076⟩⟩,⟨⟨Z284,Z1355,(R Z2404 u15 15),Z3823⟩,⟨(R u79 Z555 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2639,Z4165⟩,⟨(R Z932 u81 81),(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R (R Z2168 u110 110) u122 122),Z3418,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1193 32),Z2252,Z3501⟩,⟨Z403,Z1429,Z2437,(R (R Z3939 u12 12) u76 76)⟩,⟨(R Z723 u110 110),(R (R Z1761 u97 97) u100 100),Z2771,(R Z723 u110 110)⟩,⟨Z981,(R u101 Z1998 101),Z3158,Z981⟩⟩,⟨⟨Z88,(R u57 Z1245 57),(R u101 Z2322 101),Z3644⟩,⟨Z455,Z1496,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4054⟩,⟨(R u32 Z793 32),Z1811,(R Z2832 u53 53),(R u32 Z793 32)⟩,⟨Z1038,(R (R Z2058 u100 100) u120 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨Z141,Z1320,Z2348,Z3754⟩,⟨Z504,(R u32 Z1562 32),(R Z2592 u122 122),Z4125⟩,⟨(R Z906 u17 17),Z1905,(R u57 Z2924 57),(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),Z2117,Z3322,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2411,Z3866⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),(R Z2645 u123 123),(R (R Z640 u5 5) u15 15)⟩,⟨Z943,(R u37 Z1959 37),(R (R (R Z3100 u122 122) u123 123) u128 128),Z943⟩,⟨(R u21 Z1143 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3427,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1199 32),(R (R Z2273 u76 76) u100 100),Z3517⟩,⟨(R u1 Z408 1),(R (R Z1446 u76 76) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u79 Z762 79),(R u36 Z1772 36),Z2798,(R u79 Z762 79)⟩,⟨(R Z985 u81 81),(R u56 (R u36 Z2017 36) 56),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),Z2333,Z3651⟩,⟨Z469,Z1543,Z2560,Z4058⟩,⟨(R u79 Z807 79),(R u36 Z1822 36),Z2852,(R u79 Z807 79)⟩,⟨(R u21 Z1044 21),(R u57 Z2070 57),Z3252,(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1331,Z2382,Z3765⟩,⟨Z512,(R u79 Z1591 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4134⟩,⟨Z922,(R u37 Z1910 37),(R u57 Z2928 57),Z922⟩,⟨(R u85 Z1108 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3327,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1372,(R u79 Z2415 79),(R (R Z3895 u12 12) u76 76)⟩,⟨(R u79 Z648 79),(R u36 Z1726 36),Z2682,(R u79 Z648 79)⟩,⟨Z954,(R u37 Z1970 37),(R u57 Z3106 57),Z954⟩,⟨(R u85 Z1157 85),Z2198,Z3469,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),Z2214,Z3488⟩,⟨(R u79 Z344 79),(R Z1389 u123 123),(R u79 Z2421 79),(R (R Z3929 u12 12) u76 76)⟩,⟨Z684,Z1732,Z2753,Z684⟩,⟨Z967,(R u101 Z1985 101),(R Z3129 u53 53),Z967⟩⟩,⟨⟨(R u65 Z66 65),Z1220,(R u37 Z2284 37),Z3525⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R Z2483 u110 110),Z4027⟩,⟨(R u79 Z769 79),Z1783,(R u56 Z2811 56),(R u79 Z769 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2026,(R (R Z3209 u110 110) u122 122),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1282 u81 81),Z2341,Z3668⟩,⟨(R Z480 u12 12),(R Z1548 u96 96),Z2579,Z4115⟩,⟨Z894,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u56 Z2869 56),Z894⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),(R (R Z3262 u123 123) u128 128),(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1340 u122 122),Z2390,Z3816⟩,⟨(R u79 Z550 79),(R u79 Z1598 79),Z2627,Z4151⟩,⟨Z927,(R u101 Z1934 101),(R u121 Z2942 121),Z927⟩,⟨Z1129,(R (R Z2164 u110 110) u122 122),Z3412,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1187 32),(R Z2221 u123 123),Z3495⟩,⟨Z400,(R Z1393 u123 123),(R u79 Z2427 79),(R (R Z3933 u12 12) u76 76)⟩,⟨(R Z719 u110 110),Z1757,(R u56 Z2767 56),(R Z719 u110 110)⟩,⟨Z972,(R u101 Z1995 101),(R u121 Z3143 121),Z972⟩⟩,⟨⟨(R u65 Z70 65),Z1235,(R Z2299 u173 173),Z3632⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R (R Z2487 u110 110) u128 128),Z4043⟩,⟨(R u79 Z775 79),Z1808,(R u56 Z2815 56),(R u79 Z775 79)⟩,⟨Z1017,(R u56 Z2031 56),Z3227,Z1017⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2345,Z3747⟩,⟨Z495,(R u32 Z1557 32),(R Z2588 u122 122),Z4122⟩,⟨Z901,(R u101 Z1891 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z901⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),Z3319,(R u21 Z1077 21)⟩⟩,⟨⟨Z285,Z1358,(R Z2406 u15 15),Z3824⟩,⟨(R u79 Z556 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),(R Z2641 u123 123),Z4166⟩,⟨Z936,(R u101 Z1941 101),Z3052,Z936⟩,⟨(R u21 Z1140 21),(R (R Z2169 u110 110) u122 122),Z3420,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1195 56),Z2255,Z3503⟩,⟨Z404,Z1435,Z2439,Z3943⟩,⟨(R u79 Z756 79),Z1765,(R Z2778 u53 53),(R u79 Z756 79)⟩,⟨Z982,(R u101 Z2000 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z982⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1248 57),(R Z2325 u110 110),Z3645⟩,⟨Z459,Z1532,(R u121 Z2516 121),Z4055⟩,⟨(R u32 Z797 32),(R (R Z1813 u97 97) u100 100),Z2849,(R u32 Z797 32)⟩,⟨Z1039,(R (R Z2060 u100 100) u120 120),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1039⟩⟩,⟨⟨(R u36 Z148 36),Z1325,Z2349,Z3755⟩,⟨Z505,Z1566,(R Z2593 u122 122),Z4126⟩,⟨(R Z908 u17 17),(R u37 Z1906 37),(R u57 Z2925 57),(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),Z2135,Z3323,(R u85 Z1104 85)⟩⟩,⟨⟨Z290,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3868⟩,⟨(R (R Z642 u5 5) u15 15),Z1712,(R Z2646 u123 123),(R (R Z642 u5 5) u15 15)⟩,⟨Z944,(R u37 Z1960 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z944⟩,⟨(R u21 Z1144 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3428,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 (R u32 Z1200 32) 56),(R (R Z2274 u76 76) u100 100),Z3519⟩,⟨(R u1 Z411 1),(R u21 Z1458 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3954⟩,⟨(R u79 Z763 79),(R u36 Z1773 36),Z2799,(R u79 Z763 79)⟩,⟨Z989,(R u56 Z2019 56),Z3193,Z989⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),Z2335,Z3661⟩,⟨Z476,Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4062⟩,⟨(R u79 Z812 79),(R u36 Z1825 36),(R (R Z2855 u117 117) u120 120),(R u79 Z812 79)⟩,⟨(R u21 Z1046 21),(R u57 Z2074 57),Z3257,(R u21 Z1046 21)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1336 u122 122),Z2383,Z3769⟩,⟨Z528,Z1592,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4140⟩,⟨Z923,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z923⟩,⟨(R u85 Z1109 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3328,(R u85 Z1109 85)⟩⟩,⟨⟨Z333,Z1373,Z2416,(R (R Z3918 u12 12) u76 76)⟩,⟨Z651,(R u36 Z1727 36),Z2688,Z651⟩,⟨Z956,(R u37 Z1971 37),(R u57 Z3111 57),Z956⟩,⟨(R u85 Z1159 85),Z2201,Z3470,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
