import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 876603) (lf 5704933395) (lf 3080313)) (node (node (lf 92368641532038) (lf 126459138850916) (lf 92368641532038) (lf 92368641532038)) (lf 11289668610479358230546) (lf 14698569883) (lf 3416479)) (node (lf 14429642899) (lf 139100905971885) (lf 1585320401457348688) (lf 3547567)) (node (lf 1859747) (lf 1679555) (lf 128108541542568) (lf 3408241))) (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 186923151433796) (lf 16980598971)) (node (lf 11745239183) (lf 846777897163571348) (lf 51132995575837) (lf 3424537)) (node (lf 120407060603027) (lf 1728707) (lf 8302034753247350751392) (lf 3293515)) (node (lf 125906229469349) (lf 7315628109) (lf 8389500973) (lf 3187075))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1540282755446259734) (lf 139105067180221)) (node (lf 7674638256168252850316) (lf 136351858458792) (lf 123709890863261) (lf 3260711)) (node (lf 121508719763613) (lf 1026932878448541828) (lf 1603340847750348836) (lf 3277149)) (node (lf 11745435815) (lf 6375989319) (lf 16040911023) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 136904298930391) (lf 17181819102)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 15101321435) (lf 3309875)) (node (lf 122056529363086) (lf 963883583311200390) (lf 131407277777095) (lf 3424613)) (node (lf 128104447402149) (lf 6510223437) (lf 1007667) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 15436374118) (lf 1106053) (lf 1106053)) (lf 1532077) (lf 14430150867) (lf 141303956054201)) (node (node (lf 86321394720901) (lf 138553766936676) (lf 86321394720901) (lf 86321394720901)) (lf 1532083) (lf 53332555817045) (lf 3383707)) (node (lf 1761431) (lf 1135011022429913260) (lf 123710025179345) (lf 3342661)) (node (lf 29139809902597) (lf 1794255) (lf 893035) (lf 3539313))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 119311307415701) (lf 2072701)) (node (lf 13892706439) (lf 12416606375) (lf 105181121531399715726917660) (lf 3244315)) (node (lf 1286173) (lf 6778626117) (lf 9445746396616225063072) (lf 3424597)) (node (lf 125905692565637) (lf 15906513101) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 122610110881991) (lf 1153060609606910172)) (node (lf 1812127763) (lf 4228341811) (lf 139103053717661) (lf 3408169)) (node (lf 8117288054694580748428) (lf 6912860231) (lf 128108474179749) (lf 3318163)) (node (lf 127004935774343) (lf 14966989007) (lf 7449976913) (lf 126453501706256))) (node (node (node (lf 2751537159) (lf 125358687682646) (lf 2751537159) (lf 2751537159)) (lf 3288670225) (lf 136354476007638) (lf 17249018081)) (node (lf 99516339626117) (lf 4094074909) (lf 15101321423) (lf 3473717)) (node (lf 15100813469) (lf 4765294601) (lf 127008828350631) (lf 3359079)) (node (lf 128105521160329) (lf 6510223377) (lf 1666398938913718322) (lf 138548935098396)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1925295) (lf 14430134419) (lf 140754200232120)) (node (node (lf 112711552868493) (lf 138553901154406) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 68725718605853) (lf 3326221)) (node (lf 18790662152) (lf 174826577149998) (lf 123709890961569) (lf 3424585)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 1941739) (lf 3252619))) (node (node (node (lf 10000375941) (lf 13087703092) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 990909030104334484) (lf 1711436586065690716)) (node (lf 44533509398537) (lf 12349489302) (lf 123709890977949) (lf 3522845)) (node (lf 1279072875734867980) (lf 55531042086981) (lf 15504023779) (lf 3359063)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 1067481769849749676) (lf 3506557))) (node (node (node (lf 11208302727) (lf 1925315) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 10134659219) (lf 12685107379) (lf 1826911) (lf 3522857)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1062975421309026468) (lf 3440993)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 202317522370640) (lf 10940022812))) (node (node (node (lf 2751602697) (lf 136353804124246) (lf 2751602697) (lf 2751602697)) (lf 97318524493969) (lf 8255152219) (lf 3187075)) (node (lf 810733704834072708) (lf 8389107741) (lf 14967070935) (lf 3326271)) (node (lf 1335331) (lf 1477224662940811272) (lf 1044962122311188646) (lf 3539303)) (node (lf 8560118005452542083208) (lf 123709085556881) (lf 1859795) (lf 12080930868)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 1171471) (lf 16913358972) (lf 1171471) (lf 1171471)) (lf 103916265447589) (lf 68725987057741) (lf 3211543)) (node (lf 1270064576834265106) (lf 21475344432) (lf 141302345441489) (lf 3162443)) (node (lf 99517413531813) (lf 7315529805) (lf 1941613) (lf 3449251))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 52232641372183) (lf 1711436585126035516)) (node (lf 97317584773263) (lf 12416622761) (lf 123709890928845) (lf 3309861)) (node (lf 103914386186381) (lf 117111747289221) (lf 59930162274341) (lf 3490135)) (node (lf 56628003282983) (lf 1695823) (lf 7449927727) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 1071953480082833550) (lf 999917878962077846) (lf 16846282975)) (node (lf 10403111059) (lf 16845856923) (lf 1576312652513886286) (lf 3260715)) (node (lf 14966595727) (lf 118211393151111) (lf 1612349146651181126) (lf 3539297)) (node (lf 1333088032240467976) (lf 1712209) (lf 202317522141232) (lf 116558702215196))) (node (node (node (lf 92918464454791) (lf 15033262176) (lf 92918464454791) (lf 92918464454791)) (lf 97318323159184) (lf 14967087323) (lf 3260675)) (node (lf 5838659603) (lf 103916399665309) (lf 1827031) (lf 3440961)) (node (lf 811043) (lf 647245) (lf 128108608659625) (lf 3211631)) (node (lf 483373) (lf 123159329734800) (lf 2039929) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 15301640227) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 6107619411) (lf 3080313)) (node (node (lf 92368641532036) (lf 15301697636) (lf 92368641532036) (lf 92368641532036)) (lf 1482931) (lf 16846119067) (lf 3449251)) (node (lf 14429642899) (lf 139100905971869) (lf 193520556818524) (lf 3178821)) (node (lf 1351717) (lf 1794253) (lf 136355080093864) (lf 3441009))) (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 119311307530437) (lf 2056411)) (node (lf 13892722831) (lf 828761849185206420) (lf 68725718556701) (lf 3473689)) (node (lf 14698111123) (lf 1859779) (lf 9445746397716005191840) (lf 3342667)) (node (lf 125905424130181) (lf 7315496973) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 122610110882003) (lf 141304224653533)) (node (lf 7674638256168252850312) (lf 1531963) (lf 139103322218653) (lf 3309863)) (node (lf 103914386137229) (lf 1026937276495052932) (lf 130307497681061) (lf 3342685)) (node (lf 127005338443943) (lf 7449731143) (lf 131407143362735) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 136353669906516) (lf 1122313) (lf 1122313)) (lf 401455) (lf 136904298930389) (lf 16779165918)) (node (lf 99516339626131) (lf 8389107771) (lf 123710025162959) (lf 3375413)) (node (lf 122056529330318) (lf 1035941177349128326) (lf 131407277777063) (lf 3457381)) (node (lf 128105521160359) (lf 663629) (lf 811091) (lf 10469859356)))) (node (node (node (node (lf 1204357) (lf 876579) (lf 1204357) (lf 1204357)) (lf 1925293) (lf 14698586323) (lf 136904835801273)) (node (node (lf 95117487743109) (lf 15435915366) (lf 95117487743109) (lf 95117487743109)) (lf 1466515) (lf 68725987057755) (lf 3178765)) (node (lf 14429642887) (lf 1135011022429913244) (lf 141302345490649) (lf 3211591)) (node (lf 55528894308389) (lf 1925327) (lf 909419) (lf 3359091))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 7315234829) (lf 990910679573217476) (lf 68727732019261)) (node (lf 13892968591) (lf 12416508055) (lf 105181121517887267174711324) (lf 3293467)) (node (lf 1279055281468424204) (lf 6778691653) (lf 1859683) (lf 3473749)) (node (lf 125906229436549) (lf 14027432077) (lf 130307497500845) (lf 3416479))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 122610110881943) (lf 1153060609606910140)) (node (lf 3422740499) (lf 4228341787) (lf 139103053652125) (lf 3424553)) (node (lf 8117414157133615939732) (lf 6912925767) (lf 1062977070778040516) (lf 3342687)) (node (lf 11745419399) (lf 16040730831) (lf 7449976881) (lf 136349106503696))) (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 401449) (lf 136354476007636) (lf 141304224751841)) (node (lf 117108525670533) (lf 8389107765) (lf 15101321423) (lf 3506485)) (node (lf 15100813457) (lf 5436399625) (lf 131407143297191) (lf 3408231)) (node (lf 6789194545579406164104) (lf 663569) (lf 2056419) (lf 11274616867)))) (node (node (node (node (lf 1335431) (lf 16643981347) (lf 1335431) (lf 1335431)) (lf 1532067) (lf 14698569875) (lf 136904768684216)) (node (node (lf 95118293049477) (lf 16643981419) (lf 95118293049477) (lf 95118293049477)) (lf 169328817643570) (lf 53332555767885) (lf 3522833)) (node (lf 18790662152) (lf 4228358193) (lf 141302345474257) (lf 3457353)) (node (lf 88253503491431971867082756) (lf 1679437) (lf 1958123) (lf 3375481))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 990910679573102740) (lf 1711436586065690684)) (node (lf 10035389090457605750792) (lf 101167016493206) (lf 139103053766869) (lf 3178789)) (node (lf 88521223397525) (lf 55531042021381) (lf 8634112179769926238370) (lf 3408215)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 1135037413930401964) (lf 3539325))) (node (node (node (lf 13355786375) (lf 16644595832) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 999917878962176198) (lf 17249034479)) (node (lf 10403094675) (lf 12685107355) (lf 53332690034775) (lf 3162411)) (node (lf 10805797007) (lf 56630687883271) (lf 1062977070777794724) (lf 3473761)) (node (lf 1384489) (lf 13893165199) (lf 202317522370608) (lf 92369446043676))) (node (node (node (lf 139273) (lf 138552827412566) (lf 139273) (lf 139273)) (lf 97318390276241) (lf 6376087635) (lf 3195139)) (node (lf 954848892909928580) (lf 68723570810925) (lf 1827035) (lf 3350935)) (node (lf 303139) (lf 180324605132808) (lf 1071984270166769830) (lf 3309933)) (node (lf 8560118009301034123400) (lf 123159329751244) (lf 1859763) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 186923151433810) (lf 13946297033705294348346)) (node (node (lf 9731956871) (lf 138555109113976) (lf 9731956871) (lf 9731956871)) (lf 103916265447573) (lf 53332555702301) (lf 3277079)) (node (lf 10537361555) (lf 21475328048) (lf 123709622460577) (lf 3195211)) (node (lf 95119098552453) (lf 5436448781) (lf 8389501029) (lf 3473785))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 1540282755446358086) (lf 141304224768237)) (node (lf 6493974569610265067656) (lf 16711622837) (lf 139103322218709) (lf 3326245)) (node (lf 121506572230797) (lf 125907840311429) (lf 1603340847750594628) (lf 3539287)) (node (lf 56627600613383) (lf 5436465223) (lf 7449731119) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 999917328870719638) (lf 140754267521246)) (node (lf 12013723795) (lf 1126003273486450842) (lf 1576312102422495310) (lf 3309867)) (node (lf 10403111055) (lf 127007486173319) (lf 1612349146651181094) (lf 3342691)) (node (lf 1333091880732508168) (lf 6510223439) (lf 202317387923504) (lf 117658213859356))) (node (node (node (lf 92918464454789) (lf 15772418144) (lf 92918464454789) (lf 92918464454789)) (lf 1466419) (lf 16846135515) (lf 3293443)) (node (lf 5838659591) (lf 139100906021045) (lf 1827023) (lf 3473729)) (node (lf 1351843) (lf 745549) (lf 136904835915945) (lf 3285391)) (node (lf 385059) (lf 1728595) (lf 3080313) (lf 14362001443))))) (node (node (node (node (node (lf 155655) (lf 15302156388) (lf 155655) (lf 155655)) (lf 1433773) (lf 5839151123) (lf 141303956185305)) (node (node (lf 1155085) (lf 15772450916) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 9224371956933029675162) (lf 3514795)) (node (lf 1237127) (lf 139100905906333) (lf 193520556818512) (lf 3227973)) (node (lf 29140078370853) (lf 1925325) (lf 136355080077480) (lf 3457393))) (node (node (node (lf 2483134469) (lf 125355600674856) (lf 2483134469) (lf 2483134469)) (lf 7315234853) (lf 121510599237829) (lf 2056379)) (node (lf 113811198713999) (lf 846776247694688404) (lf 68725718491165) (lf 3490073)) (node (lf 14698373275) (lf 1613893) (lf 9445746397716005126304) (lf 3375445)) (node (lf 99517413499013) (lf 14027432133) (lf 110016824868412175078228012) (lf 3277179))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 119311441748167) (lf 141304224522429)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 139103053717709) (lf 3326247)) (node (lf 121508719730829) (lf 1630279) (lf 130307766132933) (lf 3211615)) (node (lf 11342766215) (lf 7449862223) (lf 16040714415) (lf 123154966773776))) (node (node (node (lf 2751537159) (lf 138552693194836) (lf 2751537159) (lf 2751537159)) (lf 3288703017) (lf 123159866687700) (lf 17249050873)) (node (lf 117108525670547) (lf 68723570860085) (lf 15101321431) (lf 3391797)) (node (lf 122056126677134) (lf 1035945575395639430) (lf 128108608413863) (lf 3506533)) (node (lf 101716705222821) (lf 6510223437) (lf 811059) (lf 15771861020)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 1433763) (lf 14295916691) (lf 140754200363224)) (node (node (lf 95118293082253) (lf 15772467302) (lf 95118293082253) (lf 95118293082253)) (lf 12550824083) (lf 53332555816989) (lf 3244301)) (node (lf 18790662152) (lf 1135011022429847708) (lf 123709890961617) (lf 3375433)) (node (lf 55528088969221) (lf 1794243) (lf 876643) (lf 3391859))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 990910679573217428) (lf 68727731888189)) (node (lf 927837190414786694) (lf 12013854871) (lf 123709890978005) (lf 3326235)) (node (lf 1279072875734867994) (lf 5704818693) (lf 6913040483) (lf 3490133)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 9597689991) (lf 15436636262) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 119311441649815) (lf 1153060609606779068)) (node (lf 5570224147) (lf 8254906427) (lf 9298167940976811344076) (lf 3457321)) (node (lf 8117414157133615939724) (lf 5839052807) (lf 1062977070778040484) (lf 3375457)) (node (lf 15503581351) (lf 14027448463) (lf 7449747505) (lf 138548129792016))) (node (node (node (lf 73733) (lf 14362173526) (lf 73733) (lf 73733)) (lf 3288670225) (lf 1794139) (lf 141304157634784)) (node (lf 117110136348821) (lf 4094009373) (lf 1843423) (lf 3522869)) (node (lf 123705863938193) (lf 5436383241) (lf 1071984270166999238) (lf 3457383)) (node (lf 8560118009301034123428) (lf 6510223377) (lf 2056403) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 16644333688) (lf 1597575) (lf 1597575)) (lf 1925307) (lf 8043744303020015894674) (lf 2056315)) (node (node (lf 112710479093893) (lf 16644923512) (lf 112710479093893) (lf 112710479093893)) (lf 169328347856932) (lf 68725987057749) (lf 3391763)) (node (lf 2293768) (lf 175926021685296) (lf 123709890896033) (lf 3490121)) (node (lf 88255274378863047984037892) (lf 5436448837) (lf 1925347) (lf 3408249))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 1761367) (lf 1711436586065559612)) (node (lf 10035389090457605734408) (lf 12349390998) (lf 121510733455517) (lf 3195173)) (node (lf 86322065875085) (lf 11953940565911115702276) (lf 1876069) (lf 3424599)) (node (lf 8412526040113556504708) (lf 15906480269) (lf 1957999) (lf 3383707))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 16040452263) (lf 999917878962176150) (lf 17249034463)) (node (lf 12013707411) (lf 16845873339) (lf 53332690001999) (lf 3195179)) (node (lf 14966595739) (lf 12027736550504854511622) (lf 1892455) (lf 3490145)) (node (lf 26940786647049) (lf 16040845519) (lf 1657385143260282928) (lf 98966515908636))) (node (node (node (lf 2751602697) (lf 125359358771296) (lf 2751602697) (lf 2751602697)) (lf 97318457409704) (lf 6376087579) (lf 3227907)) (node (lf 954862087049461892) (lf 68723570810909) (lf 14967038159) (lf 3375425)) (node (lf 319523) (lf 180325276237832) (lf 1071983720075411622) (lf 3342701)) (node (lf 8560118009301034107016) (lf 114912791199888) (lf 1728691) (lf 1597603)))) (node (node (node (node (lf 1089541) (lf 13087604776) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 186922681647172) (lf 2072827)) (node (lf 96216999387271) (lf 101716973625493) (lf 68725987057693) (lf 3375385)) (node (lf 12550643867) (lf 1614019) (lf 141302345441441) (lf 3244363)) (node (lf 125905692598437) (lf 6241755205) (lf 7315693645) (lf 3506553))) (node (node (node (lf 7231862348606289805445) (lf 12080472116) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 1540282755446358038) (lf 141304224768221)) (node (lf 7674566190327676371080) (lf 16711622825) (lf 123709890928797) (lf 3211559)) (node (lf 121508719730843) (lf 125908377182341) (lf 1603340847750594596) (lf 3178845)) (node (lf 10846892702916925472774) (lf 6376005711) (lf 13503516619794991923246) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 3288719401) (lf 123709622509781) (lf 17181917422)) (node (lf 14161207443) (lf 1548349) (lf 123710025195735) (lf 3326251)) (node (lf 87971266216078) (lf 127008023044231) (lf 1612345298024710182) (lf 3375461)) (node (lf 1333091880732491784) (lf 663631) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 79174032212100) (lf 136354475212896) (lf 79174032212100) (lf 79174032212100)) (lf 3959857203) (lf 14832853147) (lf 3326211)) (node (lf 1252047976952643590) (lf 139100906021021) (lf 1843297) (lf 3506497)) (node (lf 1368227) (lf 1486246157188972620) (lf 136904835899561) (lf 3342703)) (node (lf 876591) (lf 5839167571) (lf 3080313) (lf 14362632278))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15435874339) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1417379) (lf 6107586579) (lf 141303956185273)) (node (node (lf 9887797121270329483268) (lf 136354743648356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 1810525) (lf 3547567)) (node (lf 14429642887) (lf 851282596235411612) (lf 193520556802128) (lf 3293509)) (node (lf 55528357437477) (lf 1695939) (lf 1925227) (lf 3482023))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 4094009357) (lf 121510599237781) (lf 16846119099)) (node (lf 11745222791) (lf 846777897163456660) (lf 105180088500219139439820828) (lf 3522841)) (node (lf 981886983818403986) (lf 5704884293) (lf 9445746397715736690848) (lf 3391829)) (node (lf 125906229502117) (lf 14832771277) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 119311441748119) (lf 139104127525053)) (node (lf 1204243) (lf 4094124059) (lf 121510330736797) (lf 3375401)) (node (lf 6936696433977169445004) (lf 5839118407) (lf 130307766132901) (lf 3277151)) (node (lf 15503532199) (lf 14027448519) (lf 1076488969238724782) (lf 125353990062096))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (lf 401453) (lf 136354006221012) (lf 17249050849)) (node (lf 117110136283283) (lf 4094074925) (lf 15101321431) (lf 3424565)) (node (lf 10805813393) (lf 5436399685) (lf 131407143526599) (lf 3539301)) (node (lf 128105521225897) (lf 794705) (lf 679987) (lf 136349911810076)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 1532079) (lf 14698602707) (lf 140754200363192)) (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 68725718605909) (lf 3293453)) (node (lf 2293782) (lf 1135011022027194524) (lf 141302345474265) (lf 3408201)) (node (lf 55528894341157) (lf 1925339) (lf 1007723) (lf 3424627))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 972894631594852500) (lf 68726792364093)) (node (lf 1187857) (lf 12349489318) (lf 139103322218715) (lf 3490077)) (node (lf 10478164998020038606860) (lf 6778560517) (lf 13060772241828668530722) (lf 3539285)) (node (lf 8412526040113757855906) (lf 15906480325) (lf 1135037413930598604) (lf 3473789))) (node (node (node (lf 10134560903) (lf 1597547) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 118211661586583) (lf 1139548160517701820)) (node (lf 10109185075051814371347) (lf 8254873627) (lf 9298167940976811278492) (lf 3506473)) (node (lf 8117414155484147122316) (lf 6912794631) (lf 1044961022799544484) (lf 3408225)) (node (lf 15503515783) (lf 14966972615) (lf 7315529777) (lf 10469269532))) (node (node (node (lf 2751537157) (lf 15772336214) (lf 2751537157) (lf 2751537157)) (lf 401425) (lf 6376104027) (lf 3162371)) (node (lf 117110136283269) (lf 8389107757) (lf 14967070935) (lf 3277119)) (node (lf 123156108116112) (lf 180325276237892) (lf 1071984270166999206) (lf 3506535)) (node (lf 8560081976655523119240) (lf 123709085573265) (lf 2056371) (lf 12080021539)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 1744981) (lf 8389615707)) (node (node (lf 918828892453707908) (lf 16912449643) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328817643556) (lf 53332555767837) (lf 3522835)) (node (lf 1270064576834273307) (lf 21475344444) (lf 141302345474209) (lf 3539273)) (node (lf 88255274414894044026257412) (lf 6241787981) (lf 2056427) (lf 3424633))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 52232641470487) (lf 14020088513050138345532)) (node (lf 88520417992845) (lf 11946737814) (lf 139103053766813) (lf 3227941)) (node (lf 103914386186389) (lf 125908377247941) (lf 55531981545509) (lf 3473751)) (node (lf 1368103) (lf 8707854109071898083468) (lf 7449927759) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 16040452239) (lf 972895731106496662) (lf 17248936159)) (node (lf 14161191059) (lf 12550824091) (lf 12913153249393756520526) (lf 3244331)) (node (lf 10805764239) (lf 127008023109831) (lf 61029808136231) (lf 3514795)) (node (lf 1333091880732508196) (lf 16040714383) (lf 1657385143260282928) (lf 13087506460))) (node (node (node (lf 335881) (lf 126458870415456) (lf 335881) (lf 335881)) (lf 97318457376912) (lf 8255135771) (lf 3252619)) (node (lf 1237015) (lf 68723570745373) (lf 14967038159) (lf 3408193)) (node (lf 417827) (lf 180325276221448) (lf 136904835916005) (lf 3162479)) (node (lf 385069) (lf 123159329751184) (lf 137454121795762) (lf 14227767331)))) (node (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 7315267629) (lf 1531274456545771588) (lf 16980599003)) (node (lf 113809185431687) (lf 846777897163571364) (lf 68725718556749) (lf 3408153)) (node (lf 14698127515) (lf 1630403) (lf 9445746397716005191888) (lf 3260747)) (node (lf 99517145063557) (lf 7315497029) (lf 8389501005) (lf 3539321))) (node (node (node (lf 1105927) (lf 15772057652) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 1540278906820018198) (lf 139105067180253)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 139103322218701) (lf 3227943)) (node (lf 103914654638229) (lf 954875284410613892) (lf 1603336999258325028) (lf 3244381)) (node (lf 10847144907794593103878) (lf 7449747535) (lf 16040911055) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 136903762043093) (lf 17181917406)) (node (lf 14161240211) (lf 4094124085) (lf 15101321435) (lf 3277107)) (node (lf 122056529363094) (lf 1035945575865442498) (lf 1612349146650951718) (lf 3391845)) (node (lf 101716168335525) (lf 6510223439) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 92368171745412) (lf 138553498501216) (lf 92368171745412) (lf 92368171745412)) (lf 3557187603) (lf 16846151899) (lf 3350935)) (node (lf 1237139) (lf 103915996946589) (lf 53332690051153) (lf 3522881)) (node (lf 1466531) (lf 1695949) (lf 136355080093924) (lf 3375473)) (node (lf 483363) (lf 6107603027) (lf 3080313) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ea30dc58f0c35 0x135421d489d8696 0x13243f3489f86a2 0x228616e82e90c9e) (w 0x228e35087990ea1 0xa9a452c2830561 0x10f2453c0e9033e 0x177c20c48a987fa)) (q (w 0x1eac3af48ab8c62 0x1504457c781115b 0x1cc422048b18bb6 0x22ce089869d0d12) (w 0x1cc245ac4f508a5 0x22e638688b78f6a 0x1d3c45dc7ab0f51 0x15ba45fc631117b))) (q (q (w 0x17b432d48c18be6 0x231645b869c9187 0x13841c848c7887a 0x179c21e48c989d6) (w 0xe4072801a9197 0x10b2466c42b085a 0x234632488cf8bda 0x106a469c61d0c91)) (q (w 0x38c0a348d587fa 0x22ec3c048d78236 0xa4a46cc5d10c62 0x23762f388db85d2) (w 0x237e1458289024d 0x234a360c77b0d81 0x210442188e18cca 0x2396296855891c7)))) (q (q (q (w 0x239e39887b50e49 0x1c6a474c7ab0ded 0x187432648eb8f46 0x23be3da874c91db) (w 0x17a2478c8e70839 0x18323c5c6890f16 0x1e6437348f38cca 0x23de27c845491eb)) (q (w 0x23e63b687870e6d 0x1c9a47dc5e30a7d 0x23fe3a788fd8f56 0x1d52477c8ef0e61) (w 0x141437e89018eae 0x241647486e49207 0xb3e23b82cf0231 0x11de34086e50529))) (q (q (w 0x1152483c7990e51 0x1874325490989ce 0x68444282169217 0x182486c17b0332) (w 0x199c476490f8392 0x244e3da87a69223 0x193a48ac199042d 0x1dfa48bc4870b32)) (q (w 0x1aba48cc7690f6a 0x22bc2ed46af8d0a 0x17fc342879c915f 0x1d3428247558eaa) (w 0x1b6c3a487209237 0xaca48ec20306fa 0xa1c150491f838a 0x6a491c0e71243))))) (q (q (q (q (w 0x19fc36e492581ce 0x1eac3ca46dd8406 0x24a62ff89278dca 0x14fa495c74f0a0d) (w 0xc0c326492d8bca 0x24c6264842c925f 0x24ce25a84c70721 0x1b9249ac2830541)) (q (w 0x214c00d49378f56 0x1d5c3754853902a 0xa5449dc72d1273 0x1e1c395493d883a) (w 0x14fc20e893f8ec6 0x250e47f85069283 0xc6a4a2c1c10569 0x250c2104947920a))) (q (q (w 0x252e2fa84309293 0x183a4a6c7570e59 0x5f40f8494f8cca 0x1664328495182f6) (w 0x25563cc879692a7 0x25662fe89578df2 0x23f43ca495b8632 0x257e3da876892bb)) (q (w 0xe424b0c5f50565 0x179c20e4963896e 0x1b6e36d820292cb 0x24ba4b3c4bb1221) (w 0x484242492f8986 0x25742fd41218826 0x25a624e81308827 0x25ae0be817f0565)))) (q (q (q (w 0xa4c47ac8f50f59 0x233649988cc92db 0x18d2499c7990f59 0x249247ac29711ea) (w 0x251c14b492581de 0xc6a4a3c18b04d6 0x22405d496f84d6 0x25ce243863492e3)) (q (w 0x1be2474c8e90f51 0x16ca4bac6cb0f32 0x189c2fb4977875e 0x25ee2f3829292f3) (w 0x115401c80d10035 0x11ec23f842b085a 0x1024466497d8812 0x17c0be831f06c2))) (q (q (w 0x1cd63cc8734919b 0x1d444bfc7990e21 0x260e28283751303 0x19d24c2c61d0cb5) (w 0x1c36b89878f22 0x153c11b85b29313 0x8dc0fa498b8a96 0x85a4c6c5b30462)) (q (w 0x1e64365498f8602 0x264e24384309323 0x1c724c7c2fb131d 0x261e1be8007130e) (w 0x58c0b2816711bd 0x22fc28049958562 0x265e14582b0917f 0x141c4ccc8bd0c69)))))) (q (q (q (q (q (w 0x245648a82a29337 0x14f24cec33d1315 0xa0c151499f8bba 0x1c9c3d5870e9343) (w 0x12124d2c36f1347 0x15324d3c11f096e 0xc1410b49a98b4e 0x132c4b142fd85fa)) (q (w 0x19f633f867c92c7 0x1c6233fc28701c1 0x26ae1be868b0f42 0x7d42a7823112ed) (w 0x25de15f81a10a9a 0x10644d6c5e30a75 0x26be34087270ebe 0x17da4d8c0e30035))) (q (q (w 0x22dc3d349b38512 0x1ce63ab8738936b 0x75a490c0e31241 0xa2410b49b78316) (w 0x1a243a685029373 0x17da4ddc43b0e62 0x125c20d49bd8c3e 0xe442d68216937f)) (q (w 0x1944326861f0c42 0x18324e0c96305fa 0xf9c28249c388ca 0x22f645e8506938b) (w 0x1d3c4e3c3e70a0d 0x272e3d486811393 0x18324ccc9990a05 0x18324e6c6610892)))) (q (q (q (w 0xf3c33049cf88be 0x17c18f89cd06c2 0xd824e6c5650ad6 0x189410b49d1879e) (w 0xc6c474863293a7 0x9ac0ed49d585d6 0x1c5434286cf13af 0x1dc4ecc3e706ea)) (q (w 0x260a4eec82113b7 0x168431949df80ee 0x1c524f1c2eb13c3 0x1b3e36787158eae) (w 0x1a9a4f2c5cb0c65 0x279e08a86a78d0e 0x1dc0db834513b1 0x27ae0e3881f13d3))) (q (q (w 0x27524f6c4f108a9 0xdd24f7c26b0b36 0xcac21049f180ee 0x27d6195841893e7) (w 0x1084483c9070f59 0x153c2cc83250c62 0x177c20d49f78a9a 0x1eb439689f98c6a)) (q (w 0x1b9c37586830d0a 0x19dc33a80068d0b 0x1a0c394841a8ceb 0x18d414987ad0bce) (w 0x18c233bc2eb0d0a 0x276c41247298b36 0x27ee03b81148e5b 0x178c4fec59b0a75))))) (q (q (q (q (w 0x1a04393875f0832 0x27fe08e815e8ebf 0xdca4bcc40f12f1 0xcac41c4a0180ee) (w 0x281607b810e9407 0x5f40e689b90561 0x71c1958824940f 0xd0e01d83429413)) (q (w 0x1d44341871106dd 0xa7a506c5071417 0x1a1c3684a0f8506 0x141c4c083708da3) (w 0x28460e1821686e3 0x1dc509c3e706e9 0x285e34386ec942b 0x283a4c4c9890405))) (q (q (w 0xaec4d04a19834e 0x28764c085069437 0x1eec1f3807306e1 0x94c12780bf13b6) (w 0xec42fb8625042e 0x10441438385074a 0x69c00d833f00fe 0x1534192803b0342)) (q (w 0x5f41a2831f0a96 0x18c21b8c05f036e 0xa1c2fb86151396 0xc7c0d5801b0822) (w 0x287e2cc805f02fa 0xebc19f80391435 0xc7c1b88a1f0a9e 0x1a16342829286e3)))) (q (q (q (w 0x19de33b82eb0bc2 0x12544ed8a1f9036 0x288e24a86769443 0xd141b881c71441) (w 0x105c2b48565036e 0xf9c1b74371892a 0x1b5e36b82029443 0x289631889070835)) (q (w 0xdf2513c5dd0a75 0xbe410b471d8e3a 0x23a431c4a2985fe 0x17bc16a89149457) (w 0x177c31a49158b2e 0x1c9c3d48419145b 0x1e1c3c24a2f8d02 0x176c518c7530f0b))) (q (q (w 0x28745094a338a0e 0x1dc51bc3e7146b 0xf9c1958a0c9473 0x28e451ec8251477) (w 0x28fe1a281c7092a 0x28fa520c3e71419 0xcac1b7437186e2 0x290e3328888947f)) (q (w 0x13cc522c11f0909 0xf9c4a44a478c46 0x1eac34f4a49892e 0x8cc0d64a4b8dca) (w 0xcfc1d686510532 0x1c3a526c54b0076 0x29462a08a4f915a 0x22c2526c5a71499))))))) (q (q (q (q (q (q (w 0x276c3dd826f07da 0x93c016832b017e 0x85c0d8872d04a6 0x16642d683b50752) (w 0x165c0c181b702fa 0x28ec39648b18c42 0x6ba51dc345090e 0x19440d7c2990466)) (q (w 0xe4452688b11476 0xaa42fb861f0b2e 0x6dc0be8345063e 0x111430781df082e) (w 0xd5c2b485650c1a 0x26de13589b69163 0x1a0c3888a3f0e59 0xf64526c5050ea2))) (q (q (w 0xd1418f8343076e 0x259414a4343882e 0x1a04372872714a7 0xf9c282874f14ab) (w 0x31252bc9db1036 0xc9452b4a5982ce 0x8d426883430a96 0xaec155821708aa)) (q (w 0x15a42b2817d039a 0xd140db818303be 0x188418f83570722 0x17dc2cb863d0c3e) (w 0x22c415486090ad2 0x6bc51d864e8687 0x104400d803b0a96 0x5f418f83430bda)))) (q (q (q (w 0x77c2b4856500be 0x294451f41af836e 0xd0e39683e70656 0x1bfc2ed86870f11) (w 0xe442d383428d0f 0x166431d85f7081e 0x77c15481af0b22 0x15a40db8345063e)) (q (w 0x6be458818306ae 0x1fa0efc0370541 0x265c00d4343805a 0x28fc52a870e9163) (w 0x6943968a091036 0x60c4ed83e70352 0x20ac50388b1036e 0x6dc0be834513b6))) (q (q (w 0x15940d78613089a 0xa820d7c31f00be 0x71c0d7472d8466 0x1c4e3c38712835f) (w 0x282608a88b18d46 0x1eea51dc9a30839 0x1082528c16302ce 0x1d3c19286810e4e)) (q (w 0x125c51e85070a9e 0x28f61f389db0fa6 0xe4252ac2bb141d 0x258c32785ad148a) (w 0xac2522c31f1056 0x281c5228a578bde 0x184c224844d088a 0x28f40e682fd06ae))))) (q (q (q (q (w 0x5f441585650ad2 0x11161a281b713b6 0x85c522c11d05b5 0x103c32783910b5a) (w 0xbf418f89630bda 0x153452649639056 0x11542fb84d10c76 0xaac154860912c6)) (q (w 0xc7c0e684451382 0x28f41f3835702fa 0x276c41585650ad2 0x71c0d78345036e) (w 0x1dc03987ba835f 0x1dc5048a12888b 0x45445185068c77 0x270615d88a492c7))) (q (q (w 0x1072504c5a90a99 0x1a7a51ec54f064a 0x124c20c4a4d91fa 0x19c4337800694b7) (w 0x71c4ed882e8cdf 0x6dc1a28371035e 0x1a04393841a835f 0xdc4d843718d3e)) (q (w 0xaec5148a550542 0x3742fb46718506 0x29763c386cc9363 0x27a44174a5f8d46) (w 0x231421f4a61838e 0x2996268866294c7 0x2702533ca170529 0x29ae0878a6981ee)))) (q (q (q (w 0x1c9c3408a6d8d3e 0x165c4e94a6f8836 0x276e4ed881a93a7 0xff40db81c714de) (w 0x43a537c345092a 0x29ce20d8a71949a 0x29d60b981770529 0x29de31184f30cc5)) (q (w 0x18d2537ca2314dd 0x1ea420d85df05e2 0x1f6c53686810e4e 0x5f418f81cd0ce2) (w 0x20d4437849500be 0x6bc5308a6f1446 0x29b608f83908ce3 0x1be4350c7990d41))) (q (q (w 0x19c253cc10f14df 0x187432e46718cca 0x159433889c294f7 0x6be27e8417035e) (w 0x452338c31f06c1 0xf9c4c14a7d80da 0x2a062b58a7a94ff 0x1152541c1af13d5)) (q (w 0x59c0a84a858812 0x282c2824a87811a 0x19945404a0b87ce 0x85c16a86629503) (w 0xa0c50d82a10466 0x734415856b02fa 0x184c22f8361079e 0x5f402f89250aca)))))) (q (q (q (q (q (w 0x249615d81c7063e 0x44a544c33d0a9d 0x27a44924a8b80ee 0x27a65378112924b) (w 0x2a3611d82d50619 0x6be0d7892513d5 0x2752492c2eb0c65 0x62c0ec49eb84d6)) (q (w 0x2a4608d814a951f 0x302549c05f0ce1 0x178431a4a95811a 0x1b943d48a978526) (w 0x2a6e3a78a998d02 0x233254ec49d0a0e 0xa4a466ca9308be 0x24e608786a51272))) (q (q (w 0x110454fc8ef0a09 0x22c645881129543 0x2982551c33d0865 0x297c5474a619502) (w 0xcdc03b87df022a 0x121c24e842b0fa6 0x25f446683911332 0x17dc26885970c2a)) (q (w 0x184c15582a908aa 0xc7c1ab845f0812 0x159402f81b702fa 0xbac0e38a830ad2) (w 0x34c0b2456994c2 0xc7c21680390036 0x29424bec05f02fa 0x141c14b80b103aa)))) (q (q (q (w 0x1d3c37381150636 0x1a04341869f0dee 0x133c31a87a90f5a 0x75617584fd090e) (w 0xaac0ea897d0855 0x10fc4ee41d58c26 0x1cc437282930bce 0x1a7434f86890d02)) (q (w 0x182452b80f7021e 0xbac0db834503aa 0xdfc32a86150bda 0x15a454983d30712) (w 0x2a0454181c714c2 0x13fc1b741d58aca 0x1a061928a208cab 0x198a341c487138d))) (q (q (w 0x7561e7856b03aa 0x1a26206828b0bed 0x1b96072811b01c1 0xd140db81d513b5) (w 0x7564e681c7035e 0x140c373c9e70eb1 0x206c22a807709a2 0x117c20482bd0556)) (q (w 0x127402f831f06c2 0x210c41f88cd0faa 0xd8422f86130ad2 0x7540d78a81063e) (w 0x6be02f85651506 0x7563d886eb152d 0xfca1b0c3e71541 0x15a606180bb0756))))) (q (q (q (q (w 0x52a363c7b50d8d 0x250c4df4731823e 0x1a123d4c3fd092e 0xb5c2fb468585ea) (w 0x11444e842d785b2 0x23bc28042d9863e 0xdf4475874488a3 0xb4c18447b589b6)) (q (w 0x23ae3128662919b 0xc6a4a1c2530159 0x824187497d84d2 0x25b431942098616) (w 0xc3e15d860e8617 0x1e1c4b6c6a30229 0x276e0ed89d18d9a 0x58c0af83d314d9))) (q (q (w 0xc6a464c31f1192 0xebc2a649dd8df2 0xc942194a518a9e 0x29861e3852094af) (w 0x184a536c5990ba5 0x1a8c0884a818576 0x76c366c6cd0f0e 0x6dc13580771507)) (q (w 0x20dc175831a9527 0x1be454980f71382 0x1dc0ed86cb0f32 0x9ac332887f036e) (w 0x1b2e0d789cd0cd2 0x10ba53cca790635 0xbc418d4a938812 0x1a162518684954b)))) (q (q (q (w 0x19a436581c71045 0x14f2365c1af139a 0x2a9e14a89cd8bca 0x1c043cc86ed0ec2) (w 0x18d2376c7b30f5a 0xbd425188d5120e 0x2aae22f86129553 0x76a4edc07713b5)) (q (w 0x178c2ac4aad80ee 0x2352558c43f155f 0x118c3084ab38946 0x2ade1f58374956b) (w 0x106a55cc0a10185 0x14c42b84abb8946 0x85a55fc577157b 0x268c1bb4ac18b82))) (q (q (w 0x2b0e49987609347 0x2952562c4e308a5 0x115a0efc28303be 0x1072563c1030822) (w 0x106a47dc32b11f6 0x197a564c8a911ce 0xc942a84acb89da 0x4361b8810c959b)) (q (w 0x18cc1b8c9130ed1 0x244e296859b0ab6 0x2b3e2af88f9087d 0x1daa458c8b106e9) (w 0xdc42ac4ad18f56 0x17402f82b286e3 0x2b56527837295a7 0x157256bc23502a1)))))))) (q (q (q (q (q (q (q (w 0x24642ac4ad98bc6 0x14c42b74adb8ba6 0x2b7e3cc878295bb 0xd2c46a88e7087d) (w 0x17742ac48e787fa 0x107c483863695c3 0x1d863cc876095c7 0x1db249fc93f0a75)) (q (w 0x2b44393476d8f0e 0xff4501841c8e4f 0x2b96273852695a3 0x18ca363c6c70ed1) (w 0xd142ba47698b36 0x115c2b282b295cf 0x2bae07b82b295d3 0x184a3b1c7870ec5))) (q (q (w 0x2b7c38847878aee 0x2b7e1bb85db0e23 0xaba576c07507d6 0x24cc3cb4aef839a) (w 0x1e4a3cbc5fb0c6a 0x17ec2208933916e 0x24cc21e4af18696 0x2bd61fe8af38bf6)) (q (w 0x106a542c45d1509 0x15c24aec5fb12ba 0x13440b14af780a6 0x2bee1f5837695f3) (w 0x14a257ec5f30545 0xed404b4aff8752 0x19f633e8006812f 0xdda580c4e508b1)))) (q (q (q (w 0xd2c2af4b0380ea 0x2c1e0508162960b 0xc32584c4a30c69 0x6ac1514b0b841e) (w 0x2c3e12a82ae961b 0x156a588c61d0cba 0x104c55d4b138a5a 0x1cb639682a2962b)) (q (w 0x1bfa58bc5b50cc5 0xfac2ed46ff8e02 0x2c6e01981509633 0xd2c58ec52d0ab9) (w 0x2c861168274963f 0x2c8e1418b11131d 0x3ca592c235017d 0x16c1574b278012))) (q (q (w 0x2cae25d842c9653 0x1532564c3fd1591 0x15143244b2d8462 0x2cc62f58550965f) (w 0x250a599c32b1111 0x164c2e3494380ae 0xd7e18f835e8b8f 0x14ca1b1c31f06c5)) (q (w 0xc8420a45338646 0xcfe18e833e882b 0x7421a0c31d0681 0xc7c1b241d182fa) (w 0x16be2c885ae86cb 0x16ca2d8c5910b61 0x5ec0d845b38b22 0x6b60bd81ac8363))))) (q (q (q (q (w 0x6d20d9c17b0365 0x190454641b582f6 0x16962c485a4951b 0x6fa0dec1750379) (w 0x5dc14041bf82ea 0x64e0b981928503 0x14ba2dec58b0b79 0x5cc0ca452f8b1a)) (q (w 0x65e0b98196832b 0x2ad20efc2bb03bd 0x16444c64b358cd6 0x23260b488c8931b) (w 0x1a576c26d15d9 0x19cc003467b8cf6 0x1e33c80068ce7 0x33a33cc695019d))) (q (q (w 0x1b4c10140cf8d2e 0x1a5e36a82028d2b 0xa02101c6d90405 0x1b8414046d38dbe) (w 0x1b5638c837c8503 0xdf236cc71b06f9 0x1c841be46df8e3e 0xdf6391837c8dc3)) (q (w 0x17a2297c75b0a5d 0x1e3c2f447198f1a 0x186e3d2861a8bd3 0x1c6233cc7ab0cf1) (w 0x1e642f447198f56 0x1a963ab86a48bd3 0x1a4a358c7010d61 0x1c0406746938e02)))) (q (q (q (w 0x1c063d08776819f 0x1b5234ac7a10d29 0x1e8c35a46d58f42 0x19ce3d186728d6b) (w 0x1b6234bc7a30d2d 0x1e4435b46d98f46 0x1afe3c886be8d6f 0x1a382c7910e09)) (q (w 0x1dec10140078ef6 0x1b7e3bd86de8407 0x1aaa347c7490d1d 0x1d2438346ab8e92) (w 0x19ee3a4867a8e0f 0x1bc2370c7490dc1 0x1bcc35d46f18de6 0x1ab637986ac8d77))) (q (q (w 0x1a42362c6f30d89 0x214400d46918de6 0xe1e1c3801a8de7 0x6a190c3210035) (w 0x1fcc00d431d863a 0x1c7e427801a8e37 0x6a18fc31f0035 0xe0400d43238646)) (q (w 0xe361c6801a8703 0x6a390c81d0035 0x211400d47239096 0x1d5e42a801a8e93) (w 0x6a3adc8470035 0x212400d4777909a 0x1e36418801a8ef7 0x6a3c7c7bf0035)))))) (q (q (q (q (q (w 0x641c8401b8fae 0x1e463fa83908033 0xe42007c00f0721 0x20443c84015802a) (w 0x1bce40886f28723 0x1c6a299c1810a65 0x203c38f471b82e2 0xc8e0c083228e3f)) (q (w 0x1c82297c1790a5d 0x201439147218fda 0x1d263fc87488e47 0x1d6a3abc8190ead) (w 0x20243bb475b8ffa 0x1dee400877a8eef 0x1e3a3c6c7f10f19 0x1f4400d478f8f72))) (q (q (w 0x1e4650382b48037 0xa523ccc57d12ed 0x62c55347a18bca 0x1e962cc85508f47) (w 0x1fa23d5c9590635 0x26223dcc2e905d6 0x6243dfc27f04fa 0x214a3e8c2970526)) (q (w 0x225400780150032 0x1fce456853c8faf 0x27bc18d85dd0dee 0x1bda3fac18b0b36) (w 0x128c18d881d9532 0x71c2b8483185d2 0x211e11d864c908b 0xebc2f688498b62)))) (q (q (q (w 0x12ec468842d0866 0x1cb418682a09097 0xa4a426c5ef0c4a 0xc5a427c5fd124e) (w 0x1eaa428c5ff12ae 0x166c58c485585d2 0xd2c41d495784de 0x10141a6867492b3)) (q (w 0xa8a4bbc43d0882 0x281e14189ef833e 0x2a9e17582f10fa9 0x2c664b081c50641) (w 0xebc424c8490c91 0x2cde469861d0856 0xbac3fa4b398976 0x3dc22b47f584d6))) (q (q (w 0x2cf601b829e9677 0x1bec3c283e70bb5 0x2cfe135859b0636 0x22ec29e85dd0c61) (w 0xffc4c34b41915a 0xf9c1bb49878802 0x2d164e586389687 0x293608a8a4d0841)) (q (w 0x16c250eca1d06ed 0x134422d4b47846e 0x23f44b282929693 0x117c3084b4b926e) (w 0x6e40dd8988969b 0x2d3e30e865e9313 0x2d462cc85b50ba5 0xa8401b82370361))))) (q (q (q (q (w 0x194432685ef053e 0xf7c1f2837c96a7 0x2d5e071874896ab 0x3f25acc59d0ba1) (w 0x176a34dc0070d36 0x291248bc507122e 0xb744b74b5b850a 0x16242c585d296bb)) (q (w 0x5d40b981d696bf 0x13c420789a696c3 0x1a9c3c449a78c3e 0x104408080e096c7) (w 0x2d96071811b050e 0x1dce37087730b49 0x180c5b3ca5d0f35 0x2dae47e841c96d3))) (q (q (w 0x16c25b6c4f9169d 0x13bc3eb4b6f8766 0x2dce310864c96e3 0x4525bac09b02c5) (w 0x13e42294b778d42 0x2dee076842c96f3 0x245a5bec3b30c99 0xf9c5bb87510f06)) (q (w 0x176a5bbc61d00ee 0x2e060ee8b7f8a72 0x2e0e03b83e706ee 0x1eaa5c2c6ff0635) (w 0x221a5c3cb7705ba 0x26444bf87851706 0x2e1c18d86f90df6 0x3125bbcb7705ba)))) (q (q (q (w 0xcac1bb4b878112 0x16642e84b8980ee 0x26c04680ba9717 0x2e3e1f28506971b) (w 0x2e462c4858b0ba1 0x5cc0bc853d1005 0x2dde1358b769727 0x225a5cac4950a0d)) (q (w 0x2e5e2c4858f0c66 0x141a5ccc58f0c61 0x1c545c14b9b8b9e 0x1e143cf86d10f3a) (w 0x18d25c1c6030f36 0x1a9c4fd4b9d8c32 0x2e86301879f173f 0x28ca5c1c26b1705))) (q (q (w 0xbc43f34ba387ce 0x4040838852974b 0x221c2cd8ba2974f 0x9ac5bb8ba11136) (w 0x1dc1f38ade9747 0x10240768431064a 0x125424e88630fce 0x166c1358ba3090e)) (q (w 0x2e8444388711136 0xa0c1524adf96ee 0x2e8e2c6853c96ef 0x7625ccc5891731) (w 0x18e25d4c17502e6 0xb8c5ce4bab843a 0x2ebe03b8ba8975b 0xe545d8ca270c61))))))) (q (q (q (q (q (q (w 0x1242ae4bb38b46 0x2ede0358114976b 0x1e7a5dac0471769 0x18040898bb98d4e) (w 0x2ef6296853a9777 0x14ea5dfc46f0f69 0x2ee43014bc18742 0x2f163538a8a9787)) (q (w 0x10c25e3c52d1769 0x2f143cf4bc98812 0x16643244bc58c06 0x16245d14bcb8c3a) (w 0x289e51386329747 0x106a5e6c03b0639 0x5439140cd819a 0x2eaa5e7c00f0032))) (q (q (w 0x19b432f4bab843e 0x63403581dc97a3 0x2f56077875697a7 0x45452fca5f03b9) (w 0x2f6638a879c97af 0x7725edc1cf056d 0x3b42184b6996d2 0x5ec5e64bdd8812)) (q (w 0x2f7e08482b6979b 0x2f862c4858d0a75 0x2f8e300876d0f35 0x3dc5f2c1b7056d) (w 0x2fa6451811297cf 0x6400780150eb5 0x26041bb4beb90de 0x1bbc1884bed8a0a)))) (q (q (q (w 0x2fc62f5866297df 0x116a5d3cba708a9 0x6dc0ec4bf38812 0x2fde373850497eb) (w 0xc5a5fcc3ff0831 0x4525fdc6a10df2 0x12dc3eb4a6f94de 0x1a9c5db4bfd8996)) (q (w 0x1a8c389837697ff 0x300e19783729803 0x1162602cac30a75 0xd02603c0f7068a) (w 0x3026216842f075a 0x6c2605c00b01ce 0x303615d8a0f03be 0x303e0c182dd14a9))) (q (q (w 0x2f32608c32506e5 0x3c1a04c13802a 0x3056216842f075a 0x10b226dc46f09b5) (w 0x2cea60bc40908be 0x4241584b3b868a 0x242e332890a9833 0xaec60dc2831831)) (q (w 0x6dc07b8a82983b 0x307e14182af114a 0x3062610c26b0576 0x1dc6104c238576) (w 0x3bc50d4adf95be 0x30963328b4e9843 0x19342cc8487135d 0x198a4d7c61d1216))))) (q (q (q (q (w 0xf1c1f94c2787a2 0x30ae24a85029853 0xaca616c49d0a05 0x5ec14f4bf597ea) (w 0xd1422d429f82fe 0x12543af4c2f81ee 0x3b4077801a8ebf 0x30ce456853a9863)) (q (w 0xc6a61ac0e7063d 0x28ae17785a11456 0x14ca618c0e71861 0x23fc20d45338b2a) (w 0x2cf415048ff8a06 0x2df65be890a967b 0x54261bc4110641 0x9ac60f4c39811e))) (q (q (w 0xaec5918c0c983f 0x279e4f387889877 0x30f60768a290541 0x295261fc09b0175) (w 0x2c8c61d864b046e 0x30ee15d86650c3a 0x31061b783c10a09 0x3102621c6bb0325)) (q (w 0x19c0894c4187b6 0x311e3aa8502988b 0x14ea3aac7550a0d 0x114a624c3290b46) (w 0xebc1a04c4b868a 0x313e03181ee989b 0x31461df83bb0ab1 0x302629c36d0229)))) (q (q (q (w 0xaba014c0c30052 0x13bc2294c558382 0x22ec5168aba98af 0x8940c94c5991fa) (w 0x31763ca85fe98b7 0x177433185b50ab5 0x1e5a62fc6350c2a 0x1b2c2b74c618bbe)) (q (w 0xd8a632c56d18c7 0x31a62b08c6787a2 0x1e7216cc05d05b1 0x3dc15a4c6b9202) (w 0x31be335861098db 0x1842638c8bb0ed1 0xff44ae4c738cd2 0x31de268843a98eb))) (q (q (w 0x174263cc4bb0865 0xd2c4134c7b8f0a 0x31fe3c285d898fb 0x2b8a640c59b144d) (w 0x107a571c5dd0bc6 0x14ec2ef8765129a 0xdca20fcae30c6e 0x14457b4ae38656)) (q (w 0x2bde007872080a3 0x18e2641c2eb1901 0x3016175859b180a 0x321628188ef0879) (w 0x31ae2fd8c6b0a09 0x17c12a856b03a1 0x31ae1f38c6a990f 0xd8a644c8b71139)))))) (q (q (q (q (q (w 0x1562645c455079e 0x141a646c5b70692 0x18e2647c5d91462 0x22f431c4c919586) (w 0x324e56c889c917b 0x32562b681af0add 0x325e2bb85310a95 0x326607f81050e41)) (q (w 0x1c8264dc40908ad 0x39c3904c9d81c6 0x73c55f4c9f81de 0xa0c59489c09943) (w 0x1994591864c9653 0x16c0e84ca38c3a 0x329e0db82b4994b 0x32a62bb85311929))) (q (q (w 0x19f2655c5770c1d 0xdf44bb80f901f6 0x23e42ac4cad8e3a 0x14b44fe4caf8882) (w 0x197c58789d293fb 0x257c5584cb18cc2 0x93c0e84ab1916e 0x32d625d86509967)) (q (w 0x2ada65bc93f0839 0xbfc50c4cb980e6 0x32ee0748b0c9433 0xaca65ec10b1935) (w 0x26b420e4cbf820a 0x330e296853c9983 0x2d1264ec0e91939 0xc6a5a2c4990b3e)))) (q (q (q (w 0x106a5d5c2ef1756 0x17fa239c46f08e6 0x14c42fb49339266 0x10ac01c842c998b) (w 0x332624b8420998f 0x1e52665c93b0525 0x10fa666c5ff1866 0x2ac0b149339266)) (q (w 0x29862718a608157 0x2f662ff8bd906e5 0x2aa667c2370359 0x13b433040ab89d6) (w 0x334e264864e99a3 0xa4a5f1cbe30ab1 0xfbc2934cd5942e 0x336650b876699af))) (q (q (w 0x336e22a83cf08ad 0x1cca66ec45f08a9 0x11844844c339866 0x10b41d6842e99bf) (w 0x1ba43b1853e99c3 0x33961ab88b499c7 0xdca673c5b50ab1 0x15dc3064ce98e26)) (q (w 0x33b637f831899d7 0x1832677c4b90865 0x5ac2934cf18cd2 0x114c02e845499e7) (w 0x41c1ac845899eb 0x102422f8cf499ef 0x33ee315853a99f3 0x153a67ec10708b5))))) (q (q (q (q (w 0x16c22b4cff867e 0x340e2d581ac9a03 0x1832682c1690a45 0x23464688c790a8a) (w 0x58a63cc0730225 0xd6422d40998132 0x120423e842c9a0f 0x34262cc8cd288fb)) (q (w 0x1942685c5ed19e9 0x13b42924aff95fe 0x343e206842c9a1b 0x153a688c23d0b65) (w 0x332c20e4d138a62 0x137c31184849997 0xf241e586609a2b 0x346617a82929a2f))) (q (q (w 0x10ac68dc5ed0c91 0x278268ec3a50752 0x5a429049e185de 0x13b46794d1f8982) (w 0x9bc1f585d899e7 0x348e11d85b29a43 0x184a692c40f19e9 0x25fc37c4d278af6)) (q (w 0x34ae13585d89a53 0xa42696c2eb0c71 0x13442824d2f85d6 0x34ce1b184529a63) (w 0x76a4f6c40f13d9 0x103c22a4d35836e 0x7c60e381f09a6f 0x184269cc5f5056d)))) (q (q (q (w 0x9a40ee4d3b8cca 0x34fe25d842a9a7b 0x12ec6a0c66711a5 0x35160e382b29a87) (w 0x351e158827b0525 0x26826a4c2350359 0xc5a6a5c2b90342 0x643a44d4d85d6)) (q (w 0x353e4308015001e 0x116422a835d186d 0xd7404d890e986f 0x24ce1fe8932921f) (w 0x6b26a8c4630c19 0x92c0de4d538076 0x21126aac5590aba 0x166c6664d578a62))) (q (q (w 0xaec07682a2999b 0x12545174d598506 0x1034073867e945f 0x17b43338aca9ab7) (w 0x1efe3df82929abb 0x7ba62bc40f18ad 0x357e03d819b04e6 0x355a6b0c5ab0aa1)) (q (w 0xf5c2e34d578af2 0x1b1c5b0425784ae 0x201c1a5826b0aba 0x2d860bc81750aee) (w 0x34ba6b1c32b0a7d 0x43a697c17302ee 0x11846394bc39786 0x359e3688bae9acb))))))))) (q (q (q (q (q (q (q (q (w 0x4543518a5d1751 0x71c1574d6980ee 0x35b61a284409ad7 0x77c15080d10e35) (w 0x2ca415781c1131e 0xa0c40681711382 0x35a43f5480d8576 0x1c6a406c80d1adf)) (q (w 0x35c6068810501d2 0x2ca25fdcbfb021d 0x316434f4b298576 0x1fdc25182f1021e) (w 0x1f3c594871b01de 0x203440b80d11ae2 0x1b345d447cf81ee 0xaba366c0f700ee))) (q (q (w 0x2ea615d880d8506 0x1c6c48a85331361 0x2ea402d81c1038e 0x1b343f58d4b033e) (w 0x1f3c50d82a102e2 0x16e4e082830576 0x5e40ba834b0ab9 0x1b3607789ee82e3)) (q (w 0x2e4a38dc10b123d 0x32fa3e7c8030b36 0x359c3cf491f838a 0x5cc6b149b18bfa) (w 0x2bac5e1417982f2 0x5e60bc880293df 0x26c602d89b11025 0x2142575c95f02e1)))) (q (q (q (w 0x2ee408a4b9385e2 0xae44524ba98bfe 0x358e07b8bc298b3 0x16c4098c5998b2) (w 0x198c2688af280b7 0x2b760e68adc95e7 0x16e02d89b10fd5 0xcfa4d8c5f50545)) (q (w 0x15f43074d678356 0x35ce0d38a089ae3 0x121c2cc82dd0c9d 0xfb428385db0f56) (w 0x1e44874d7584de 0x17dc2b3845a921f 0x35e65d787ea9aef 0xcfa6bdc3e70bb1))) (q (q (w 0x17b422d4d7d875e 0x19a43074d7f8cc6 0x360e1358aac9b03 0x1b226c2ca5d175d) (w 0x125446a47f38fe6 0x15bc1e886709b0f 0x1fbc49b8d2e9b13 0x16d42e84d8b80b6)) (q (w 0x1f3e2be87ce9b1b 0x34be02d8d2f0fdd 0x2eba6c7cd891089 0xaf43f58d8b0d92) (w 0x362c3ca85ff1026 0x36466c58c5c975f 0xc4426a86f106f9 0xc5c2828b450916))))) (q (q (q (q (w 0x1ffc1f382eb138e 0x7fc0fd861308c6 0x1bdc02d87ef1016 0x204c3fb8baf0e9e) (w 0x35e20fdcd8b1b22 0x7ec0b888070af6 0x204c6c5876b0d92 0x2bac40341719b22)) (q (w 0x7ee3e7857b0eba 0x36020ffc2bd0c25 0x1ffc6bc81fb057a 0x29744a6841b092a) (w 0x34bc1fe86e90dd6 0x24a453a417182e2 0x5c4405c81303f7 0x1fba0b8c05b0fde))) (q (q (w 0xa420fdc05b03f6 0xb744a94929942e 0xed411e85b095d7 0x35e62498b8e975f) (w 0x1ba20fdc1fb1025 0x29d43f748139b0a 0x11940ff4a7580b6 0x362e20b84351b0b)) (q (w 0x35ba6c8c66b1aa1 0x10c26b7c60f057a 0x19946b74d938bda 0x1b220b8c171102e) (w 0x2d840b8447788ee 0x35be2688c2496c3 0x5dc0ba8477136d 0x16c3f7880302e6)))) (q (q (q (w 0x299c3b8447796c2 0x15ec4018807163e 0x5cc0bb81750afa 0x5c60b8805b0fde) (w 0x5c60b884770fd5 0x14a20b9c2711571 0x5c40fd41758792 0xe841cb85da82e3)) (q (w 0x7ee1448a4482ef 0x11de26883d90a09 0x5c43fd845f03fd 0x1f3a401cd690fd6) (w 0x199440b8d2f19b2 0x1f3c15e8b4c8f9f 0x1fac40181710ff6 0x7fc3f547cf9ad2))) (q (q (w 0x15f40bc48039026 0x183a0bcc7cf0fee 0x2ae63328807857a 0x1ffc4e38495102e) (w 0x5c43fd880308c2 0x1bac48087cf0fee 0x1d8c40987eb02f2 0xcfa0b8ca750dd2)) (q (w 0x5c440541798076 0x2bfa02dc05b0fde 0x11745954171897e 0xed468847cf8812) (w 0x1fbe2048cdc8fd7 0x34723fbc2b9140d 0x41c48747fb874e 0x200e30e884c8fff)))))) (q (q (q (q (q (w 0x2ce2405c61d16f9 0x16243b948138cce 0x205e15d8ca28ee7 0x26ba426c2671455) (w 0x24041490f8cca 0x81413c40818102 0xdfc1fb408384ee 0x1034605427787f2)) (q (w 0xfde332880a84f3 0xdf21fcc3971765 0x304a405c4890926 0x2ebc0a849af8032) (w 0x18045a58794940f 0x29d60c882949457 0xa5a57fc6671309 0x5a40a8493b9276))) (q (q (w 0x1c9e3938b1e9657 0x184259cc3af0ca1 0x3e421f4b4d8576 0xa525b0c34b080a) (w 0x23144544b7d99c6 0x15f40f64baf821e 0x18d44838aba9767 0x22f2605c5e10bce)) (q (w 0x1562609c3e70b36 0x33662968ca38696 0x17da5e7c885179d 0x10c0de4cdd8c3a) (w 0x344607c843c99c7 0x166c4e38b410e9d 0x1b643a284d89a3b 0x35a61a5843e9a5f)))) (q (q (q (w 0xca42cec59d0a75 0x3bc61a4d958bc6 0x365e2e08572986b 0x198a6ccc6530bed) (w 0x267c3b44d9b8b82 0x32466488cc2933f 0x15d4560c5931581 0x5d60ba85229b3b)) (q (w 0x193a6cfc6651309 0x139422d4da18986 0x90c12585d89b47 0x369e22e8d3e9b4b) (w 0x1dca6d4c8ad0f45 0x36ae2e885d9043e 0x2576290848712b9 0x3a6d6c27d0525))) (q (q (w 0x2d3a6d7c3f107de 0x17c42184db18cce 0x14141cb85029b67 0x1f4602d87d09b6b) (w 0x19ba4c4c05b1311 0x16c003466f80b6 0x19ce02d8672800f 0x19f24c3c05b130d)) (q (w 0x16c33a467d80b6 0x19ee02d867a8ceb 0x1b7236dc05b0db5 0x16c36b46dd80b6) (w 0x1a5602d86948daf 0x80a34bc05b0d2d 0x16c4bb420380b6 0x1a6e02d869a92ef))))) (q (q (q (q (w 0x32b248ec05b1239 0x16c3df4cad80b6 0x1efe2be81fe80b7 0xa426dbc6df0e81) (w 0x1efc3ef4905920a 0x19ec36181bc9b73 0x36f61a7855c9b77 0x15ba6dfc57b03fd)) (q (w 0x370629881c70af2 0x370e434818b1041 0x37160ca867b0d71 0x371e36b86bf0379) (w 0x23fa637c46118dd 0x1dea6e4c4d30912 0x21ec00c800f002a 0x373633e837c9b97))) (q (q (w 0x373e208810308a9 0x53e0a7815502a1 0x19220aac3ad1671 0x178434243ad8bde) (w 0x8ec0a84aa99552 0x5f45084b39847a 0x2b5656a853a9423 0x129e36a873d094d)) (q (w 0xc1a0d4c1a90aa5 0x16a6e8c205041e 0xa5c07d80210436 0x2fba6e9c10f022a) (w 0xae45074bef8406 0x7241ae85709bab 0x1354269871c9baf 0xac40e089b89bb3)))) (q (q (q (w 0x376e15e89b9856a 0x22ec49b84a3152d 0x37761938dcc952f 0x10c2366c2b90d99) (w 0x6dc5734ddf81de 0x152c0bc854c9bc3 0x5e62ca8591070a 0x2ab26f1c1b70ae9)) (q (w 0x16542c989f11bc2 0x1b3e36781dc9bc3 0x1bca6f2c0530ce1 0x2cf415085f701ae) (w 0x33f206bc5950b2e 0x2d9c0ed46f386ba 0x60c5664b678c02 0x33f63538110959b))) (q (q (w 0x34ca6f3caab02f1 0x24726f4ccf90812 0x17946514deb8b42 0xabc65282b09bdb) (w 0x37be47c889c994b 0x21bc6f8c34b06dd 0x15f42a58de7064a 0x37826f3c5950b22)) (q (w 0x1e243c186d112fe 0x1dc5b34de18bb6 0x37ce01c833e96cf 0x152a6fac59b0ba5) (w 0x82c6a9c54d1aa6 0x29926fbc5950b22 0x15326fcc5930b2e 0x8541088885121a))))))) (q (q (q (q (q (q (w 0x19c2108c5950b22 0x10246d3421588c2 0x12ec2048cc6921b 0x37ee27686629b4f) (w 0x60c2fa89931a39 0x37f607b82b69327 0x2262649c34b1925 0x15f433288850b36)) (q (w 0x185c24786309bff 0x380e17587aa9c03 0x1e22702c59319a1 0x116a676cd7b19da) (w 0x7724b0c10912c2 0xa0c1604e0780ee 0x382e45b8d689c13 0x3402706c6030f26))) (q (q (w 0x257c6494d0180be 0x16e448e4c93916e 0x16542c8854c9c1f 0x164c2cb865c9c23) (w 0x272647e89c89c27 0x2a8270ac6651c25 0x37e41f3834b01ee 0x1b34344886f1632)) (q (w 0x319444688111556 0x384c334887b0b26 0x16542cb82830bee 0x24046fc8c2a9023) (w 0x218424a86390f62 0x166c59f882b1022 0x19a443d8e151132 0x28bc37b48119c26)))) (q (q (q (w 0x108c13588610636 0x8442a5882b064a 0xa0c2fb8811110a 0x22642ca85910b2e) (w 0x19a443d86131c2a 0x264c15348119c26 0xe1407683410542 0x19a443d8e151132)) (q (w 0x1d3a1c2ce130a6a 0x1d7e19589c70ebe 0x1c6c20a4993892a 0xa8406b838501c6) (w 0xa0c0ef8c0d0bee 0xe3c2cb820b0a6a 0xbc43f282dd0b2a 0x35e70a88991022))) (q (q (w 0xd2c03b86cf13e1 0x9ac555886f07ce 0x3844415818302f2 0x223406b88850422) (w 0x21ec2ca859318ca 0x32b206bce130cd2 0x1b445b895f191a 0x37e428289830e9a)) (q (w 0x161c2968c130916 0x3194446834b07ce 0x21ec5a285950b26 0x384c70a88990cd2) (w 0x1c5c13d892882f3 0x108c6f381830bee 0x22142a58df71c22 0x2aac43783e702f2))))) (q (q (q (q (w 0x20fc1758a2310c2 0x22642c8859701ae 0x164c632888d1c2a 0x384c334887b0b2a) (w 0x19ec36140d78c26 0x35a105cd5502f3 0xaf441542118576 0x2264108883f0fea)) (q (w 0x37da1c2c0d71c2a 0xe144428211057a 0x60c14b40d781ae 0xe16702887a8423) (w 0x17441c7c9191945 0x60c507883e8847 0x22f468e82dd05d6 0x338c64946cf87ce))) (q (q (w 0x37e428289830e9a 0x122c24c86e10d86 0x16dc1a585870d9e 0x14b41f384230b72) (w 0x293c1b74423910a 0x185c48e46cf8a76 0x10ac24388bf175a 0xc942db85b904ce)) (q (w 0x312429d85d10bb6 0x1d4c45688bb0f0a 0x37a426885050e9e 0x14b42c3838b0812) (w 0x21821c5c3e7111a 0x108c437838b1326 0x34ec6ff887b1132 0x22142bd888d0cd2)))) (q (q (q (w 0x20ac70986050afa 0x199453d438b81ae 0x16042cd8de08847 0x7722c3c1d30a6a) (w 0x1d642a886d10306 0x16445f68505064a 0x161c4428a650b2a 0x164c2cb84231132)) (q (w 0x1dc1f3826b01ae 0x31cc43d438b8716 0xe2c1c244238716 0xe1606b84230c0a) (w 0x27c21c5ca6f0635 0x181c32e44238e22 0x164c2cb80d7070a 0xe160c5829081af))) (q (q (w 0xd8a2c3c6e7138d 0x16560b1859180b2 0x1542303c32b0839 0x316c29d46e78306) (w 0x1c2419a47e58a7e 0xcac5a548118cfa 0xcac2478bf89057 0x218613f869a907f)) (q (w 0x772437c9890ab9 0x1b92442c18704ca 0x1b96206828b01fe 0xf841bb839d0a0d) (w 0xca45e08506911b 0x1dc1bb489987c2 0x24a613585da917f 0x21ec2c985971bf5)))))) (q (q (q (q (q (w 0x185c23786308b27 0x14142458b548b2f 0x3ec33e487b8a06 0xb943194a2f81f2) (w 0x1743384a4f8c32 0x2c666a2836294cb 0x2cfe296832b1999 0x35c44a8c6b0b25)) (q (w 0x164e131891c81af 0x174206bcdf901ad 0x22ec2cf8631072e 0x22563cd87850f2a) (w 0x19825e0c1091509 0x3ac5514bed8cda 0x2fe62ee855a9547 0x156a5c7c499171d))) (q (q (w 0x26fa606c249049a 0x23f44dfc8db0bce 0x61c36d4c5b942e 0x3ec08841878dc2) (w 0xef42ec406580ca 0x13b46d84de1878a 0x2c261788b089bcf 0x58c02b825303a1)) (q (w 0x1e2a6fbc169056e 0x8062c782010da6 0x12a2369c4ed1bed 0x12a236fc6df0e82) (w 0x10ec51784730e86 0xe743c988b7087e 0x23f41fe841b083a 0xff430347418f2a)))) (q (q (q (w 0x1e546fbc8fd0e87 0x16341004df98c02 0x37ee30b87968403 0x6fa6ffc8fd0c0d) (w 0x38160ec81dd0486 0x1d0439e83c10da9 0x10741ce84730952 0x1e5447e83fd0836)) (q (w 0x3846517880a8e83 0xff420d84d51786 0x384e300879511fa 0x1e2c0cb81f90501) (w 0x1af435c84711c0a 0x14bc03b8347195a 0x3e451786730cf6 0xe7445b843b01f6))) (q (q (w 0x3ec07c80070402 0xada0fcc34b065a 0x186431942818506 0x106c0fc841c8a5f) (w 0x23f43cf86d1051e 0x22dc1fe843b0f2a 0x37e457a86010f26 0x27c41de837c83f3)) (q (w 0x3e451780070402 0x106c1ce8bb70872 0x11cc3cf86a700ca 0x1e4c3ce871503f2) (w 0x23f41fe841d051e 0x1a9c54586010f2a 0x4520fcc6010f3e 0x1a9c100c43b06d2))))) (q (q (q (q (w 0x10743c988b70f3e 0x18043ca88fd07fa 0x47c08d8af68d73 0x1eec0af81cf07e2) (w 0x257403982b70da6 0xee41de846706ea 0x105c2fc8a2f06fa 0x1e7438a8829086a)) (q (w 0xff420d841d073a 0x1e5447e847309a2 0x10e407b81690c02 0x35c0fc82830d72) (w 0x23f41fe841d065a 0x4423c5c6010f2a 0x4524aec43f06d2 0x1a9c7098af78046))) (q (q (w 0x23f41fe841d0f3e 0x20ba6fcc6010f2a 0x1f4c55d8e059bce 0x25746fc88230f16) (w 0x1e7c35388290d72 0xff420e8793116e 0x7e4300879511fa 0xff44ae841c83f3)) (q (w 0x1e2e13785da8d73 0x25762c4858f1249 0x210c709cde7106d 0xb9c0c782969c2b) (w 0x9ec175884e9c2f 0x3dc6f382b1105e 0x1e7c35382c10d72 0x206c4118793116e)))) (q (q (q (w 0x18043ca88fd1742 0x8020fcc5f903f2 0x20a420e81f91bf2 0x1a9c47e88b71742) (w 0x18043cf87950f26 0x170453d41f987fa 0x1ae6171852e8403 0x386619683471b99)) (q (w 0x15c270dc26b16bd 0xf0c2e84e1d839e 0xb9c14b43c38776 0x26c0304e1f830a) (w 0x76c12585d49c43 0x379c43a45d584be 0x389636281be9c47 0x389e1a3834b06fa))) (q (q (w 0x842323c6470aa1 0xd3470c421185ba 0xe7c2ed4e29864e 0x5de0bb86de873f) (w 0x5da019c0331a91 0xdf20bbcde108de 0xaba1cfcb55073e 0x2bfa6a4c17f02fa)) (q (w 0x16a40d64aff8b82 0x1b9e2cc86e69c57 0x85a716c3bd06dd 0x35c4ce421781ae) (w 0x1e4606b8790933b 0xbf23ccc0d70f31 0x35c51442fd81ae 0x262e06b898a9453)))))))) (q (q (q (q (q (q (q (w 0x263a464c0d71191 0x35c591498f81ae 0x3e06b800e9647 0x6200ac0d70029) (w 0x35c60a401981ae 0x30f606b8c3c982b 0x205a61dc0d71875 0x35c6d7481781ae)) (q (w 0x26be06b89ae9b5f 0x28426edc0d71bb5 0x35c4dc4a1181ae 0x16f412f85da81af) (w 0x3c3c6425f8ba2 0x38be08282b49373 0x10fc718c3c11a5d 0xed459c85b09c67))) (q (q (w 0x187418181510c9e 0x6400a87769c6b 0xd1421f4e37801e 0x38b61e08e2c9c73) (w 0x26e271dc3e70ea9 0x13624dcc019002a 0x1c821bcc37906f6 0x35521bdc00f0032)) (q (w 0x22401e4bb5976a 0x38fe2f082909c7b 0x344a720c2b903f1 0xb9c36d4d138af2) (w 0xbc43e94e4385be 0xde63a583789c8b 0x229a3a5ce3f0c69 0x3fc0e087571452)))) (q (q (q (w 0xac46a482af020a 0x14fa453c7e90506 0x5a42924e478a5a 0x392e17e88ec9c93) (w 0x31ee2fd8c7b0f35 0x344a726c59b0a81 0x3dc1584e4f8342 0xa0c729cbc31ca3)) (q (w 0x127c6974e559c82 0x2ea72bc46f092a 0x199c7254e598142 0x396e2378d2e9c97) (w 0x36bc5c34e5d98ea 0x47c04d878d00f6 0x1ef40af81630236 0x10fc12d826f01ee))) (q (q (w 0x1e1472e83c11bc2 0x17ec3c9879b116e 0x206c26883fd02d2 0x127c6fc88371742) (w 0x395463a84a30faa 0x2e1e72a8df91c2a 0xadc2ac81c710ed 0xbac149827b0bca)) (q (w 0xf041e2843f01ee 0x285c45b895f1cae 0xff4300879f0f26 0x12545d08823170e) (w 0x127c72d4e5598ea 0x107457b87409cbb 0x1e5447e83fd0e83 0x397e300879f0d4e))))) (q (q (q (q (w 0xba442a82631ba5 0x18043cf8a170d4e 0x39545c38df91cbe 0x23408e82169ba7) (w 0x37e617e81510296 0x14e411286b30329 0x178401386330cde 0x3e4515884f052e)) (q (w 0x22ec515cba101f6 0x1e7c3ca8933142e 0x34bc1e085fb05d6 0x374c27e8b8708de) (w 0x1d02499cc75093e 0x1e7c3ca86a711fa 0x13f41fe89330c02 0x98442a47419ba6))) (q (q (w 0x4ac111805b010e 0x19d434686a90232 0xba46d68297004e 0xf0421f80fb01f2) (w 0x23f445b841d1a5e 0x1e543c98a170d62 0x11bc1fe86010f3e 0x12845c38dd309fa)) (q (w 0x375208ccc750e82 0x14b46aa42238342 0x12864d2841c84c3 0xff45178af70839) (w 0x14141dd880a8d1b 0x22dc480843b0d1a 0x1e4c3ce86a711fa 0x17ec57a879f0f2a)))) (q (q (q (w 0x1a3608c83fd188e 0x3c00c80150035 0x1d0611986508d53 0x229242ac5ef1595) (w 0x46457a893381ee 0xad40e38958934b 0x1e4c07b88b70876 0xff44d2860115ea)) (q (w 0x10724d2c1f90232 0x31d424f848f1c32 0x12472080f91c2a 0x1e4c47e88b70876) (w 0x26943008af50f2a 0x126346811907fa 0x372a4d2c28b0f19 0x10ea57bc4f309f6))) (q (q (w 0x28aa39cc76f0e72 0x22ec3cf8a1705d6 0x21d23b7c6010f2a 0xd2c19588771aae) (w 0x22dc20e843b068a 0x18043ca879311fa 0x2e84411811907fa 0x63c148468d8d1a)) (q (w 0x13cc6e5429185ce 0x2ccc6ab88909457 0xff420e83450696 0x10ec3b781f91bce) (w 0x23f41fe8793116e 0x1a3457a86010f2a 0xdea024c1190092 0xb9c6e24119802a)))))) (q (q (q (q (q (w 0xa0c6a241f9804e 0x1a36644875c86f7 0x85a3b7c1c51c5d 0xcb46ee4af585b6) (w 0x3fc082877a970f 0x31d61cb836e988f 0x6524ffc9ff042d 0x322614a82930442)) (q (w 0x6dc0e3855b1115 0x220a6a2c58d0b16 0x2e8e0c181a11746 0x351413d8dfd1785) (w 0x2e84414879312be 0x163c2fd87950e32 0x126024858d07fa 0x5ec3f88a1b1029))) (q (q (w 0x315662a8a289a8b 0x214a6e9c2830542 0x2c7a6eec10501fe 0x20e470ccd6911f2) (w 0x36266c485709c5f 0x25645674e418af6 0x15ec07b81b71076 0x16d46c082b1055e)) (q (w 0x19a432f86610bde 0x2b3e6a28dd31082 0x35a272ac59b15a9 0x20ec4ac88e511f2) (w 0x14b46198d6891f3 0x20ec41c8a030b36 0x3dc6c0857b0afa 0x30ce024884107fa)))) (q (q (q (w 0x2b3a72fc57d1b01 0x184a567c3fd0092 0x386423288390afa 0x1fac01e4e61886a) (w 0x398441d4e638aa6 0xabc07b81b7038e 0x21041fe84170562 0x2ac2730cacf0092)) (q (w 0x39043a6883b12b2 0x3dc1568435138e 0x323a732c5b50be6 0x26543de826f07da) (w 0x71c2e382570712 0x16d473282b5128a 0x125473085ef0cc6 0x20dc612876f1086))) (q (q (w 0x35145678dd31082 0x374a567c4d10092 0x19ea647c0491a8a 0x3741904dd381f6) (w 0xad2730c5330bee 0x214c0e28e659bba 0x12464780e301d2 0x1243fb8ddc9ccf)) (q (w 0x317a3fbc2830562 0x2534268895f0f62 0x128c55d8ac90e4a 0xb744c7889b18bf) (w 0x2cf4024881507fa 0x6dc0e081c7111e 0x3dc06880f3055e 0x1243f38283082e))))) (q (q (q (q (w 0xa0c73387f70562 0x31561418c548fef 0xabc2fb81c113a5 0x66408283230642) (w 0x38c1418c5514aa 0x323c4528d4901d2 0x24547304c558fee 0x352c40681c1038e)) (q (w 0x286c0cf82830542 0x24560248d451652 0x1ddc3ab84a311cd 0xd1c4d54c8f8036) (w 0x185c115843f010e 0x4c431a86390746 0x1cc35888b70f62 0x4343978725129a))) (q (q (w 0xff43f084a31576 0x36e472f8464821b 0x317c21a8e190fbe 0xb741fe8417021a) (w 0x125c72f887e821b 0xff470c88e71112 0x7408688a71122 0x34407b898f191e)) (q (w 0x20340e381c1036e 0x4363fb8c55122a 0xc8c1908cdd191d 0x20340e3810d03be) (w 0x245406880f70506 0x2c9a086c7f718aa 0x3407948a781a2 0x245406888a7021a)))) (q (q (q (w 0x270462a87f7082e 0x14b456a410d8fee 0x20ec50189590b36 0x7b441c80630af6) (w 0x8bc4218bb303d6 0x20e23fbc3050466 0x15ec2be85b511f2 0xc24332880714f6)) (q (w 0xff415782890fee 0x280a184c0491082 0x20dc20e87f79cbe 0x1ccc24a88a791fa) (w 0xbf442188a91592 0xff456783090382 0x12408688410fe2 0x3dc18448f981ee))) (q (q (w 0x198c12b81608613 0x125456484d1122b 0x38ba4d5cd81106e 0x274c4d54acf8afa) (w 0xdc56781f5045e 0x1e3441d88430056 0x7040e281c705fa 0x4fc09b8309036e)) (q (w 0x21041fe88f901a2 0x3dc08687f10092 0x23e633288ec8613 0x1fdc41b84951086) (w 0x1ccc24388fd083a 0x1fde1fe88a91592 0x239a4d5c66b08c9 0x3dc6198837092a))))))) (q (q (q (q (q (q (w 0x184c6c08464959f 0x30944214b278af6 0x20ec3fb8acf09a2 0x210421a8417164e) (w 0xc2407b8049021a 0x2b423fbc2b50613 0x27da393c8390e4e 0x257c2ae85dd0a56)) (q (w 0x210c24a841b0e4a 0x67440388370cca 0x2564393857d1cbe 0x20ec024884107fa) (w 0x6dc0e380d70e4f 0x4343f883090fee 0x125c45387328613 0x1fde1fe88e71ad2))) (q (q (w 0x35c15a81b70e4d 0x21043f887f701ee 0xc243ea883b0092 0x272455d4727821a) (w 0x199441b8843092e 0x1c9c2bd88071b02 0x21041fe83090faa 0x183a086c049021a)) (q (w 0x67450443098af6 0xaf415c88408e4f 0x1f2a086c049021a 0xfc43eb47f780e6) (w 0x274c5ad48a787de 0x13ac3eb49c9842e 0x19241d4852493ef 0x187433384ed1092)))) (q (q (q (w 0x2c9e27987d6959f 0x2e325adc26f0f95 0x16a410b4b8d80f2 0x1f9c24b8a729767) (w 0x272651489c89867 0x25343b187b11761 0x27d64fa859b0e56 0x15325d8c3af0b65)) (q (w 0x376262ac54f1afa 0x17241b74c5f8cea 0x352e37f8788991f 0x271a6dcc59b0d9d) (w 0x1d8c64048ef91de 0x10744a687b10e56 0x33f439d4c818656 0x153401c8d7c99fb))) (q (q (w 0x66410b4d7d8a9e 0xa1615082a7050a 0x29ca5c6c2731719 0x167c6f54e2f892a) (w 0x1cc4bf8afa9bd7 0x130400c4afb8f06 0x24fc20c4e5f8962 0x27d619589f4927f)) (q (w 0x13ec730c5c50cc5 0x17d452387d71ccf 0x300660081129cd3 0xdd2735c33f1315) (w 0x17ac32f4e6d8e26 0x39be33483f11316 0x27da738c5bf0fad 0x13ec59349f789be))))) (q (q (q (q (w 0x24fe195893e964f 0x5b408980730f79 0x22a41e18e569ce7 0x1ba445b8785087e) (w 0x34ba72bc2930dc6 0x1e1421f88a90786 0xff43d387af116e 0x24942f08e569ceb)) (q (w 0x127c17583fd1cea 0x395e0868677091e 0x98c1be85bb0ba5 0x6440c7805b145e) (w 0x1ebc3768a170f0a 0x1b5a376c0fb0f66 0x174c33a826704c6 0x1ba42da83330f0a))) (q (q (w 0x17741498663196e 0x249429785e10c2a 0x3e407d84ed0dda 0x19dc24f848f1cae) (w 0x43417584fd07fa 0x12444d88870b36 0x311607d8c449ceb 0x29c65998a710839)) (q (w 0x39d273bca2f06f9 0x32345c34e758cd2 0xa4c03385e504fe 0x285c5a5876d0222) (w 0x1cec39987370d4e 0x39e61fe888f1ad2 0x370402e85bf0ce1 0x10d407b8e791aae)))) (q (q (q (w 0x58c12b86629cf3 0x39f66f08d2e9cf7 0xfc42f78943056d 0x95c1e687d70cc6) (w 0x57c0b18521023e 0x7ba73fc4ed02d2 0xa2410b819d165a 0x16fc2e082b71bca)) (q (w 0x14c42bc81c71b82 0x119c73c8e7f1aae 0x205473a8435082e 0x1f9c247848705d6) (w 0x226c08686770946 0x232c1494b2d8092 0x39e60e38e409ceb 0x2cb273fc0271695))) (q (q (w 0x288c43e4b2d8cd2 0x2cb408680491136 0x3a0e0e382b49d03 0x1774742c32b196d) (w 0x166c72b86ed0ed2 0x19dc247849f07fa 0x2cb443a810d05d6 0xc7a376c10d1446)) (q (w 0x3dc5384ad395a6 0x1282538c6ed07fa 0xff419583e70696 0xaf45388e831122) (w 0x1bb443f88891d02 0x15f46c544a1965a 0x12865968e810942 0x1bb607f81050ead)))))) (q (q (q (q (q (w 0x2472538c57903e1 0x1072596c49f091e 0x114444e4d8b8a6e 0x9bc1c5445187ce) (w 0x1f2c740c0731caf 0x5d427087d707e2 0x5a423385290a46 0x19dc24384a30fce)) (q (w 0x128421a841710fa 0x434024889b05d6 0x12444d810d1446 0x39e60828e789d0f) (w 0x201a63bc34518ed 0x17946654e898afa 0x332e2cd832b196e 0x2c3c1e583090b8d))) (q (q (w 0x2b2c33085250bde 0x332c3ef84ed02d2 0xff433b8aa9090e 0x128474382bd1d12) (w 0x3412665c10d05d6 0xaf41844d0589da 0x33646478cb68613 0xc24448852d0696)) (q (w 0x1c94395895f0e26 0x3a244448b33083a 0x3a1c2508ccb07fa 0x105c2328610991f) (w 0x3a1c665c2bd086a 0x3762250cc8f0942 0x169c3eb4c8f8d7e 0x1c442e84e878c9e)))) (q (q (q (w 0x3a3605082169d17 0x3a3e1398271042d 0xa52748c439021d 0x39da0fcc29303f2) (w 0xdbc1b983e300da 0x2e1c20e872b0e26 0x39de21c80f907fa 0x124250866710f9)) (q (w 0xa4c16f81169d27 0xccc33e827f0cf2 0x24dc47e86ad083a 0x29cc094869f1016) (w 0x317a08bcc33021e 0x285c3a78a751af2 0x384233cc72f11fa 0xff420e841b0666))) (q (q (w 0xadc0e3888e8d5b 0x19e44af827b11ca 0x198c2da86ad0e4a 0x45c07b80f90872) (w 0x135408684d107fa 0x1284749861d09a6 0x37fc34f41178092 0xff408b80fb021e)) (q (w 0x19e658b8daa822f 0x1a8c24984ff0f0a 0x18a41fe810f14e6 0x187426984d509a2) (w 0x45e08b84a11d26 0x134c08b80fb1ced 0x271208bce9309aa 0x2a7a356c8fd0e9e))))) (q (q (q (q (w 0xda4517843b16aa 0x38a421d4a9f8046 0x2a7c08a869d116e 0x1ab420e80f907fa) (w 0x1ab65d783fd1b92 0x21f208bc1171d26 0x130c7254a9f9bce 0x21f46f384a0975f)) (q (w 0x8414b4c338092 0x37fe2688b4e9b93 0x45c2508c330d5a 0x45c33284a0822f) (w 0x30ce1f483748d5b 0x1842708c3e30dbd 0x17244724e29857a 0x2dac387876b147e))) (q (q (w 0x32de195852d196e 0x392e1848de710ed 0xd2c65b8e891c45 0x45c35683fd1c96) (w 0x119471444a18942 0x128427e8cca996f 0x2ea250c6ad022e 0x28c428246ad82ce)) (q (w 0xcac49e4a318ba2 0xf545a74ccb8316 0x35ea725c61d0cba 0x17944a04e778f0a) (w 0x2afa665cccb1d27 0x332a74ac345036e 0x35a274bc18b0656 0x297c0884cfd99fa)))) (q (q (q (w 0x3a6612a82b494bf 0x1e8a74dca17052d 0x220a3d1c29715d6 0x291410b4aeb9d0a) (w 0x3a7605382169d0b 0x38ae2a58e2b0a9d 0x3a1274fc5c10add 0xa5a742c2b7039a)) (q (w 0x284474f4a4b9496 0x12dc3264e9f842e 0x7ee0fd82169d43 0x3a8e6a9822d0a99) (w 0x179413f827d10dd 0x3a96261891090df 0x1934753c20105f9 0x3aae2e38a7a9d53))) (q (q (w 0x31405e825104e9 0x2ece3108bb29d5b 0x7ea57bcaf7169d 0x19220fdc64f0b52) (w 0x462757c5a70996 0x1dc5fb4eb189e6 0x29ea75ac3e71d67 0x11946754eb78b6a)) (q (w 0x3aee1a5863a9d73 0x3aa275ecd6f1d69 0x18743f68501090e 0x37de6fb874e8a03) (w 0x170408c82fd1d41 0x20946548eaf0b7e 0x18743f685011bee 0x14061f387a90fa6)))))))))) (q (q (q (q (q (q (w 0x16dc6fbc27d1239 0x1744149824104ce 0x166416e82fd0bb6 0x19243268a170f0a) (w 0x124c244873b0e6e 0x209c228889d090e 0x1fb441483fd0a02 0xf9c3d487d30c3a)) (q (w 0x2122280cebd1ade 0x3a5c71147a98752 0x105c4e14ea187fa 0x3a846f38577086a) (w 0x2ecc32849c38a02 0x76a328c2fd0c9a 0xb743e880690376 0x121c328864d0482))) (q (q (w 0x285c47e8e1f11aa 0x1a639d87330da2 0x1a4328cd6f0875 0x200443c88770696) (w 0xff474b861d10ea 0x21ba034c26b1bce 0x1db470f88db065a 0x1ccc39b8a171696)) (q (w 0xd2c32882e90e76 0xff443c87dd10ee 0x21be7258eaa8ca3 0x270c0348de70ca1) (w 0x379c41140698a02 0x1a603485010ca3 0x24a2280c7a90c91 0x73415b47a98b32)))) (q (q (q (w 0xe2e03b838a9387 0x1f7c1748bb384d6 0x16a43a08a089d2f 0x3a860db89da8e83) (w 0x222a754c5ef056e 0x162c2c68b5f071e 0x3aae0c18bd6871f 0x34aa034c66500d1)) (q (w 0x199439587851d6e 0x199421a8eb89d6f 0x1ea44714eb989fa 0x114439b84870f0a) (w 0x20ec4ac83e70876 0x2b423d4c6291ade 0xf9c20b8eb71d72 0x206c70983fd0f52))) (q (q (w 0x108c695406980d2 0x1ea62e08adc8847 0x383a568c5bf0cc5 0x240c18d4e0f8b6e) (w 0x3acc21c8a789207 0x384e1f3826b0c76 0x37e06f84810829 0x120614489b305b6)) (q (w 0x1b3275bc4d1162d 0x11746d346cd8506 0xdee15c837a9b4f 0x3a0a6f4c45f1bd1) (w 0xa7c1424eb9857a 0x2bde6f38af6850b 0x37aa605c4a31815 0x162c7074deb8b12))))) (q (q (q (q (w 0x389e1a68e269c1f 0x5da734c5ef1cd1 0x59c5c6417796be 0x2a5e17a8a96971b) (w 0xe7a0fdc2fd03f5 0x73c65f439f96be 0xc0c14f8c3a997f 0x15dc4a74ebf8576)) (q (w 0x3afe15d8ebf1d83 0x9ac761c07717ad 0x263a763c1831d8b 0x3cc6a24ec995de) (w 0x105c61d8017001a 0xaec7608ebf051e 0x6dc6c14d4580d2 0x19945888ca49b07))) (q (q (w 0x351403482830576 0x23fe1fe88fe80d3 0x2c4618184c316a5 0x15ba6a2c2dd0715) (w 0x6dc2a6878516a2 0x4544ed81830d46 0x1dc2bb85311d86 0x8140fd4b5184d6)) (q (w 0x16242c68aea9d7f 0x1cc08a4aeb8942 0x201c4d581fe9d83 0x2baa403c435082e) (w 0x1a440383fd0afa 0x201e2f782b680d3 0x20b24d5ce391089 0x2c1c4ff4aeb93f6)))) (q (q (q (w 0x3acc21c863a960f 0x38e60348a9f07ce 0x1e1471387730ba9 0xcac193822114ba) (w 0x134c6008bd70d46 0x43c31d89db09aa 0x9ac7598e1300ee 0x38e4449862907ce)) (q (w 0x1a44168a9f00d2 0x1a60348893022e 0xa5208bc11f02bd 0x1d644e345d58312) (w 0x15dc2df8c649c73 0xa247474ec38a62 0x1b720f9c2af03e6 0x263c1424ecb84c6))) (q (q (w 0x3b3607b837a850b 0x3b3e25784e10a45 0xac2034c04900d1 0x2dcc10b4ed18be6) (w 0xa2474f4b73931e 0x71c1578ed38be6 0x3b5e16f82929dab 0x1e8a76cc0f71385)) (q (w 0x1e8e0c58937115a 0x101407c88c7021d 0xa5c0c8805a918f 0x24dc6d44edb9c2e) (w 0x1dc0c58bd69b53 0x3aca76fc26b1dbb 0x221a770c3e71bfe 0x9ac77086651dba)))))) (q (q (q (w 0x17442628bca9dbb 0x392c27985b50232 0x1d4c3c28b4f0cba 0x2f2e30e8069103e) (w 0x19945e58dff0a09 0x2f2e76e882d07ce 0x15cc35185b518fd 0x276c1a28115036e)) (q (w 0x9ac31d807707ce 0x1f9a63fcbcb1036 0x3a9616e82e91d4a 0x221c42d8d9110e9) (w 0x208a76ec0691dbe 0x3b8e416881f1b22 0x21044198d91106d 0x1a463f8ee31dba))) (q (q (w 0x1d6430e891698ff 0xb7435186a70f0a 0x1dc1f38e13022a 0x2f2e5e5881b04d6) (w 0x2f3a709c6c91c0d 0x5a4767817502e2 0xc6c16e82e90fbe 0x1dc08a86a50dfa)) (w 0x21d4231866b0976 0x1a41358edf10b6 0x2f2c3288bcb0b0a 0x2e3)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(20,7674638256168252850309),(25,98967322140813),(36,8120885333),(40,1044962122310688903),(45,762603102947862041928107343876),(50,153937466695687),(52,16979255381),(64,11275468937),(65,11879645328),(75,1067447680156934276),(76,122056529330191),(85,1013423727357198486),(102,1531274456545288211),(103,15975249690491451785235),(107,828756900778885270),(111,117661972979867),(134,761166616981053492),(139,999919524538196118),(140,981897982156013608),(144,9224371956933029240979),(167,8228238752157111845004),(170,1153060606586691772),(184,626468088219921009159896227893),(185,7674633757517434462344),(186,9445746396616225054880),(187,111225750629473961313173532),(188,162179173105668),(195,2150185509078721687464053985058853),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599370608644),(212,8707908163811694452869),(214,810742502202318980),(215,1121523314164293729),(216,1026915284316102788),(217,1026919682362613892),(218,1026919682631049348),(222,1324083581899038726),(223,1324114368627269638),(232,1035923583082487942),(234,1927609366165815349),(239,136901815607429),(248,8560329682881567031432),(249,70124486700667224611496072),(252,762601289891174015509872132102),(253,76473782494107422701142173),(255,136904768684201),(256,140754468790447),(257,1806001728584532012),(260,138551150149788),(261,886396201584064465941450244100),(264,169337475604533),(266,9187491977934352736390),(267,102266259734690),(273,125906699329705),(299,16040902799),(303,111234678907652679683129385),(304,108209708004950944006864902),(315,15034097808),(316,1026939476591943827),(320,12148064406),(322,76471347307691621823561876),(328,1387164214124494893),(335,103366442524835),(359,155039394127890),(363,124258908332187),(364,14966907031),(382,1139514621251829917),(388,140754200354985),(389,4612235516959581970482),(391,140754200363189),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(415,116561924366468),(416,125358017388676),(417,92370050818182),(431,126458200178887),(432,436900846740488214),(433,126457663250566),(434,126458200121478),(440,1715931938080702534),(444,224306815295565),(445,127005741097110),(446,1837526928123871308),(448,923326993851793540),(450,11363649245956354228265),(451,932334193106534532),(453,4026925097),(454,986377388634980484),(455,126451018555440),(456,119860593524899),(463,123324010841229073163264048),(470,1153060608667254963),(481,202317387915335),(507,139104932700348),(508,14021128846212858519629),(521,2793593),(522,981902380739747986),(527,940872212773703600151911235644),(529,60478508810281),(546,11275468809),(552,3800466180031243804754),(569,186923352809557),(571,193529013477473),(574,986407079945396372),(576,9224389968032534331579),(592,92915846799445),(595,262472305979671137239970709532),(621,1576312102623821902),(640,9445872513899271258321),(663,1711436585125773371),(665,15436906723),(692,67707446749699107198189704),(707,6510313480),(712,126457663250575),(713,32039854985043497118474284),(714,8486502186286723629206),(715,1711436585126060123),(718,1603336999258398788),(722,13429788191944442740780),(727,138554371768524),(728,130307430383788),(729,138554371571884),(734,1648378493358686254),(739,131407076245678),(746,1387137825644027909),(756,1896082519909613618),(771,186923755413586),(781,1801508028924248122),(797,6510133289),(803,76473007717346079250292900),(810,12101501013750364815428),(823,213856219611140),(824,117661570228358),(825,216055242866692),(826,218254266122244),(827,68725651447861),(828,7464545771263415637701683330007116),(829,222652312633348),(830,224851335888900),(831,7748447747163028619411),(832,180333128196166),(833,23624130657),(834,562996686222671901),(835,176478864670768),(836,137454121820307),(838,1607841698129043538),(839,3318029),(840,3350797),(841,3547409),(842,1751958533056086060),(843,1769972931565568044),(845,387322213545590788),(848,3449113),(850,3514649),(851,3547417),(852,981897982155915292),(853,3318043),(854,6493961058811382956168),(855,3514653),(856,3547421),(858,3219749),(859,3252517),(860,208915598770235),(861,3350821),(863,3252519),(864,3285287),(866,3350823),(867,2941225),(869,136904701436071),(870,117110136447109),(871,3984951637365066612804),(872,3547433),(873,8486515681690362552470),(874,1751958535203831884),(875,1783483730447679532),(876,1769972933713313868),(877,1819512527466643500),(878,1842030525603495980),(879,307041169819187842248950251548),(880,1824016129241759820),(882,14295474323),(883,1031448572636012581),(886,138548599619708),(888,3350847),(889,1040453574143393927),(895,3547457),(896,3187055),(898,3252549),(899,3318085),(904,3023177),(905,3481929),(906,3514697),(908,1878068121400131634),(909,968375086901174407),(910,1783483732595425356),(911,80273342496875),(912,756685010740740136),(913,1026900988382969956),(915,9335097462319832473769),(916,1711436586065633372),(918,828761849185280148),(920,8117553784115428565140),(922,3449175),(924,1616843949111656518),(928,77380587552798587014054061),(929,186923755429973),(932,954843394345042004),(933,114859316620739711664037924),(938,66526963794000),(939,1134987379439861884),(941,963850593599782998),(943,563005485268828245),(944,3449189),(945,3481957),(948,1711436586065633340),(950,3481959),(951,12349415559),(953,37480722248671019093557292),(955,1035908187637710950),(957,1008886589873487968),(962,3481969),(963,1121523316177961144),(965,202317387923473),(966,810728206269186100),(967,657604719426961424),(968,127005942448278),(971,563017031751532604),(972,76171514145718916993065096),(976,169331434889252),(977,126039962567322489535766569),(978,1031448572636463213),(980,127558852845743),(981,8120664112),(986,3911137635074820390988),(988,138548934582325),(991,136904567357609),(999,1139534415213011092),(1000,762603102947862041928107630598),(1003,1117012568181407864),(1010,881501563282706316697627066372),(1013,16913375373),(1015,1121518367436087446),(1017,1337628469735735332),(1018,68726255165481),(1019,136349106503689),(1021,9445872495206566863053),(1023,1040449722765156487),(1025,1130504673687732372),(1027,16845684886),(1029,15053020599040051159118),(1030,12349513894),(1032,30226244885681618611650564),(1033,9335079445721628975314),(1035,1139547609687826594),(1038,1445724206037172277),(1045,1878056575655444533),(1048,562996686222655517),(1055,1531292599561445461),(1058,1044962122311188649),(1059,9445872513899875238061),(1060,9445872513899271258316),(1061,77380587534781988810170516),(1062,8389361709),(1063,66524480446514),(1064,8120680508),(1065,1116972980930379896),(1066,17181712563),(1072,3173078699497383575556),(1079,140754468782254),(1085,15054128499942419603550),(1090,1333121018059104264),(1094,1585447395251560456),(1098,1697925787183595597),(1100,13135667103081949831245),(1102,1540287703718486098),(1103,12618036870511105556559),(1104,626473226892776360600414953525),(1105,2892057),(1106,12349513878),(1107,9150598490336890331256),(1108,1540282755446382614),(1109,114860497212369227316109380),(1110,3416421),(1111,196270073970736),(1112,43985162911752),(1113,423386198426435592),(1114,972895731106570438),(1115,3383639),(1116,2810185),(1117,3416445),(1118,4612172460519632535612),(1119,180325276221481),(1120,1071984270166614182),(1121,140753462083795),(1122,2810137),(1123,6308945939),(1124,1013422079700344982),(1125,1540282755446104086),(1126,1135011022027194523),(1127,1130524467246309524),(1128,5192923331458787924176897320853652),(1129,140754468831452),(1130,186923151450197),(1131,6936791011218812985484),(1132,4612235518062315143248),(1133,169328347856925),(1134,169330361147421),(1135,119858781192347),(1136,139104932954332),(1137,8707854093673298853940),(1138,1612349146651205702),(1139,463921344993206294),(1140,3121473),(1141,15973728443),(1142,140754468700348),(1143,23019135068),(1144,188571949088836),(1145,139104932921560),(1146,4612235508163488948260),(1147,118761685926038),(1148,139104932823228),(1149,1603468391099310116),(1150,3416405),(1151,436900847076171861),(1152,3514721),(1153,436900846270644272),(1154,1445688469291941924),(1155,3121493),(1156,1013428677844287638),(1157,139104932954300),(1158,1139534415213011140),(1159,126039851868826056583192644),(1160,139103322210492),(1161,37783433363963737478234150),(1162,1126026365579296922),(1163,911230263721344474257608540208),(1164,3023207),(1165,226505905651792),(1166,32039854985043497118449708),(1167,101167016517767),(1168,846777897163399315),(1169,959370087072440467),(1170,1711436586065690677),(1171,3088693),(1172,202317387923497),(1173,228704928890960),(1174,1603336997244919844),(1175,9445872513899069612189),(1176,9335025395928627650708),(1177,12349513751),(1178,103366442524820),(1179,3416373),(1180,32988906012694),(1181,187470759501860),(1182,3136315825087020679204),(1183,3984951637365872042066),(1184,3726683702387559399460),(1185,113260906021007),(1186,101166815191190),(1187,55529364168745),(1188,436899747094724676),(1189,990909029164671124),(1190,3514709),(1191,139104932921528),(1192,1044936279962443912),(1193,1153060607593250925),(1194,3449209),(1195,202318528946193),(1196,1035926876180766772),(1197,8120680496),(1198,208915598762037),(1199,3383655),(1200,999917328065298598),(1201,53332488617992),(1202,186922681532467),(1203,139103322153148),(1204,10478313637150787346444),(1205,12349366422),(1206,3473416),(1207,21475328041),(1208,53198639728292136364343429),(1209,1711489362825265212),(1210,2629929),(1211,14648255077280829849604),(1212,1017933926738911410),(1213,169330361204789),(1214,175925887311889),(1215,3449161),(1216,2892105),(1217,436900846270726152),(1218,140754468847838),(1219,32039670540121858879045636),(1220,262474420308376188456381071364),(1221,9298203974172413624516),(1222,76171071437359852419358856),(1223,1139514621721690274),(1224,3449129),(1225,68726255525973),(1226,8191336254610944958606),(1227,12349259923),(1228,4612235510914550038588),(1229,4612235510914415722556),(1230,76170886956420413016080517),(1231,114861087508179586625536036),(1232,101167217803412),(1233,187472101801992),(1234,810746348211044404),(1235,139102919516317),(1236,9335097462319832735908),(1237,846821113092151425007304196118),(1238,1603340847750471748),(1239,981897982156251301),(1240,950360688592978068),(1241,137454121795771),(1242,3121495),(1243,1333121018595975206),(1244,981897982156111924),(1245,3579091739247999860806),(1246,1139534965237235890),(1247,12545173132139743846429),(1248,16711590038),(1249,127005539819670),(1250,23623114846),(1251,23623114844),(1252,815247201609728157),(1253,25569271900),(1254,1603340847750209572),(1255,1153058409375523029),(1256,2433032),(1257,138000387637410),(1258,563017030878797872),(1259,162730472685576),(1260,436887649513685000),(1261,3221561382),(1262,28186214448),(1263,436900846270726185),(1264,208915598884909),(1265,1711436586065240109),(1266,14020088513050339409969),(1267,3022856),(1268,21542125576),(1269,563017030878797865),(1270,120411020517526),(1271,101167016493177),(1272,180325276237865),(1273,186923755470933),(1274,563005484933226578),(1275,1117016417612955768),(1276,14021056788618216644668),(1277,2293801),(1278,1603350193733673028),(1279,67101803230257777208434838),(1280,180324605132841),(1281,1026919676791791668),(1282,2293911),(1283,71637267518359673010102420),(1284,9335097462319832473764),(1285,53332622753860),(1286,436899746759098436),(1287,103366442524836),(1288,1040433780048076967),(1289,180326417088520),(1290,180326417088553),(1291,3547445),(1292,1031425481885720733),(1293,136901345706132),(1294,436899746759081992),(1295,6641584539998488272936),(1296,180326417088580),(1297,68725986992181),(1298,4612235516961729716306),(1299,114861087508179586625601596),(1300,851279847053607069),(1301,1008928925903585376),(1302,1711436584052219964),(1303,224855966539780),(1304,495455339148984400),(1305,486442092244631600),(1306,436899746759098376),(1307,53332488536072),(1308,53332488536105),(1309,180875367694404),(1310,102767254987942251570307154),(1311,1477236208819634246),(1312,53332488536132),(1313,1157562008733712484),(1314,1126003273486450845),(1315,120960977617053),(1316,53332018757661),(1317,154485410668580),(1318,50583239688200),(1319,1711436585125765173),(1320,1044961022799618212),(1321,12545173125541533229092),(1322,136901815607460),(1323,990910679572709445),(1324,7674638254518985392264),(1325,12544222866021097775172),(1326,3481897),(1327,216195324518252552),(1328,68010194893611054185111712),(1329,1265559329550417942),(1330,117661570228375),(1331,238047824592932),(1332,16711589911),(1333,18792521909),(1334,202326045212720),(1335,2629640),(1336,8523427187534893187208),(1337,50583239802902),(1338,1387164214124494853),(1339,1949915),(1340,4026925078),(1341,17181941998),(1342,2293765),(1343,53332622753800),(1344,136904768684213),(1345,216195324652470280),(1346,1013431976379195542),(1347,8117414164280441471121),(1348,8560320698775009263749),(1349,18790817814),(1350,138004615635100),(1351,10920927384338228887560),(1352,8117414157133615890579),(1353,972895731307806868),(1354,62870636653085369849487502),(1355,1878069769794920477),(1356,1878069770264739893),(1357,1589839394113028149),(1358,4612122911575734919197),(1359,139104864895072),(1360,3579091736498750930966),(1361,8449599696438547423365),(1362,175930249445405),(1363,98966516506685),(1364,562997787881807901),(1365,1121523864994226360),(1366,162730942472230),(1367,1612349146651058246),(1368,15237506057473788264470),(1369,1531292598621872157),(1370,1153058408905744568),(1371,180324604715016),(1372,139104932921513),(1373,1531292598487629853),(1374,1044962122512515238),(1375,1121523316177813670),(1376,1076487317018214562),(1377,3121509),(1378,8302007728900404797638),(1379,118761685827731),(1380,423388948346871830),(1381,17181917409),(1382,1062975421307985957),(1383,1139536065151598752),(1384,137454457438415),(1385,7342632901535245418628),(1386,3984951637364395507720),(1387,66497856833789775383339156),(1388,1612345297018077222),(1389,4058770141607283441712),(1390,1071984270167023791),(1391,1026920227353051177),(1392,1612356293946564678),(1393,1477236208819552264),(1394,9445746394417134698656),(1395,1071983720075149383),(1396,576949881743031782161312530582),(1397,153948272263288),(1398,59378191638545),(1399,127005942497455),(1400,544992186069606422),(1401,9224443960092382609430),(1402,75564800503422440938160282),(1403,140754468569184),(1404,87970997715039),(1405,24763727889),(1406,1022418282630906004),(1407,1139537714419056815),(1408,1013428677844189334),(1409,1477224662806372369),(1410,1612349146651090982),(1411,67101729398244386383511697),(1412,1711436586065502237),(1413,1135011021691650204),(1414,8449437547608159715461),(1415,131403989008559),(1416,633901773084934034738583503005),(1417,1612349146651205670),(1418,563016479579717661),(1419,16779034735),(1420,62267022343054938212581510),(1421,66497856797758229383905413),(1422,1612345298226036774),(1423,1612345298226176038),(1424,97318457376933),(1425,9445872480361213501602),(1426,62870636653088117823225992),(1427,136354408792184),(1428,16711590023),(1429,8302025728451950051468),(1430,309517049787042102961060036652),(1431,77380587633865579531305157),(1432,1130533264211607716),(1433,1135032458745126981),(1434,1139547610023633080),(1435,77380587534779240031101138),(1436,8744747577974843482260),(1437,972895731105456151),(1438,846777897163571333),(1439,563016480787832917),(1440,15385147566807594008612),(1441,180326417072136),(1442,68725986926652),(1443,130307430383781),(1444,968389381894357087),(1445,1878047778421571637),(1446,140754200232117),(1447,17181941982),(1448,136904701681705),(1449,633901773084911518939671339176),(1450,1837526928593731665),(1451,64079746868077093224218708),(1452,1657385142790520909),(1453,136349106503729),(1454,21476384809),(1455,24696938544),(1456,188023401275411),(1457,3023129),(1458,118209647976595),(1459,66523675041830),(1460,544961945942654984),(1461,229253879316548),(1462,17181941975),(1463,130307430523052),(1464,9150589481488167305336),(1465,77380587498728999716487330),(1466,999887088273989767),(1467,103366241058964),(1468,118761685926086),(1469,8117540287063797440669),(1470,3726683693039764258852),(1471,13577258545797690425381),(1472,911213333151293993680575471624),(1473,66527232270377),(1474,29058629680),(1475,32039855016569794759639046),(1476,1477236208819634217),(1477,202326045212752),(1478,779215654804922503),(1479,193522435891277),(1480,24696938576),(1481,68727597416477),(1482,1585335794821406800),(1483,208924121587772),(1484,208915598762076),(1485,1585326998728441905),(1486,1711436584052031547),(1487,3547177),(1488,991273),(1489,1603380984488960107),(1490,1116978477884440637),(1491,74961592143371466978656376),(1492,991240),(1493,1711543788650594349),(1494,208915598639163),(1495,1139534412461129885),(1496,138554371514540),(1497,491561),(1498,108209708004949294739423255),(1499,18790817797),(1500,3088665),(1501,8120352776),(1502,1603340847884836932),(1503,3911137636724087832652),(1504,123709958054101),(1505,991254),(1506,8120508438),(1507,1612345298225651719),(1508,990910129817288852),(1509,76472970616663206812983383),(1510,108312969494662),(1511,1026940575633997924),(1512,1135044561695670494),(1513,1333121018260430853),(1514,76170185763930494244798588),(1515,26391030824968),(1516,66525151657992),(1517,127005539614855),(1518,8117535783463230546077),(1519,14429864102),(1520,195720251220036),(1521,544996034964373574),(1522,11946606631),(1523,11945697303),(1524,23689609224),(1525,981902380337037398),(1526,1135043461512954078),(1527,477416199010238508),(1528,15973769438),(1529,999917329072046230),(1530,89467299855024883839041544),(1531,53332622835720),(1532,1612356293946564646),(1533,4161241110),(1534,9335169515514481582200),(1535,29058473989),(1536,43985028694024),(1537,1477236207812411397),(1538,4612140935871996657717),(1539,999917878961037335),(1540,8412688192243149996164),(1541,562996686692442141),(1542,1612345298024652847),(1543,136901344862245),(1544,180333127974920),(1545,563005485268828220),(1546,68916815471344631917691028),(1547,1121517267924459668),(1548,14429913266),(1549,14429913269),(1550,16711868597),(1551,101167216795656),(1552,1121513417351659653),(1553,136903627546802),(1554,16980582622),(1555,137453853335751),(1556,123159329734855),(1557,1585335794821480533),(1558,1585335794821480477),(1559,999917328869679127),(1560,959366236432547868),(1561,1477234008789229576),(1562,7859209291242790887558),(1563,69823657410009289765077124),(1564,66498484090639526938181777),(1565,9335174022960722018466),(1566,64382089111547529435299997),(1567,6493974569610130817159),(1568,1585447395251576900),(1569,15089670863666976956420),(1570,18791194631),(1571,123155436830816),(1572,1603350193599430733),(1573,999917878962176071),(1574,130307430326404),(1575,8560081976655523119113),(1576,1612345298024800335),(1577,18791145541),(1578,8560320698774942154884),(1579,120411020517574),(1580,12148088953),(1581,15976758422209103831069),(1582,3407993),(1583,262472608284899501991146864644),(1584,563016480049487932),(1585,9187550532977523704007),(1586,1121527164670107874),(1587,131407076188294),(1588,131407277514886),(1589,8120967262),(1590,12349390871),(1591,1139547610023649464),(1592,1878069772278341692),(1593,136904298922168),(1594,1477231810236170308),(1595,1540353681462583378),(1596,18790662161),(1597,66527836340304),(1598,1035920279111000104),(1599,626467786099362749327264907351),(1600,563005484463439932),(1601,14021128846212858413109),(1602,3579091739247999860758),(1603,131404995559591),(1604,93098061459254595981475844),(1605,69521204589670402033369222),(1606,196819494387791),(1607,10884056438381826728012),(1608,37782916823603376103587876),(1609,1860043277261791270),(1610,9187550532977523703905),(1611,1121526065091354820),(1612,92369111253032),(1613,972895731307823254),(1614,6678478045741919027240),(1615,7859128219301800099880),(1616,1121523316177813639),(1617,1612349146651181143),(1618,1035929081311772840),(1619,12349259815),(1620,1121527164602982497),(1621,1153058409308528824),(1622,846783026873813153361980653572),(1623,33249260510085932839911446),(1624,9445732866023583219874),(1625,1035925232349929606),(1626,9445872506202488479932),(1627,9445854485206171025577),(1628,22012280849),(1629,8449437547608159789189),(1630,972895731307823239),(1631,127005942497415),(1632,13135613063734913310788),(1633,1603340847884836900),(1634,1126026915805282482),(1635,990910679573217413),(1636,1531277205324726301),(1637,30528513261094473681936420),(1638,563016480653590596),(1639,1067452079008948356),(1640,17181819105),(1641,9335178530960543547549),(1642,238048294379570),(1643,77379554490087314904318097),(1644,1612349146651205719),(1645,972895731106570390),(1646,139103389237426),(1647,1121520016703504534),(1648,972894631594926228),(1649,1324083581899038729),(1650,1040450275608510671),(1651,1612420065151172678),(1652,233650919079944),(1653,1153058409308528856),(1654,60479649595440),(1655,8302007727800557535380),(1656,136904768757976),(1657,1153045214162190481),(1658,999917878962176135),(1659,999917878962151559),(1660,1121518367436087431),(1661,107599010185718710017753149),(1662,463918595878076424),(1663,70126147164364328817426564),(1664,972895731106242695),(1665,71637304344289428509073540),(1666,1153045214430691485),(1667,8191322758109539254407),(1668,9335178518314481852525),(1669,1130525566757953671),(1670,1153045214430625952),(1671,990910679572709523),(1672,1540282755446358035),(1673,1040457421158686884),(1674,1013430877135978650),(1675,17181581519),(1676,1387177408264028189),(1677,1153060608667254995),(1678,563005485268828196),(1679,8302034751047790600349),(1680,24696963089),(1681,138554371571901),(1682,999919528296767623),(1683,1121523315305283753),(1684,2695489),(1685,202317522141225),(1686,1711436585126035509),(1687,3911142141423495266380),(1688,193529012559952),(1689,69521425955105635693084806),(1690,1333157302144147464),(1691,999919528296767638),(1692,14161330326),(1693,139104932790456),(1694,1333088032106094600),(1695,9335065929974743187652),(1696,139104060448988),(1697,139104060448981),(1698,12683968553),(1699,1387209850366689333),(1700,1507491),(1701,3023169),(1702,175930249560117),(1703,981901280825409620),(1704,1153058409375604949),(1705,71335183677961894102401192),(1706,108209708004949294739423238),(1707,127008962560169),(1708,1121513417351659677),(1709,959366236768223379),(1710,16980386003),(1711,8560068465856640852101),(1712,8449626711987856973988),(1713,1237113),(1714,136904298913976),(1715,8449563661043385147557),(1716,1540287703248683030),(1717,127005942497449),(1718,1540340480276619286),(1719,16980582495),(1720,1153058409173942441),(1721,9335097462319832539309),(1722,111234163051921928396480529),(1723,619042261483807790925434208406),(1724,193520556744781),(1725,202317522280496),(1726,8560320698774942154901),(1727,1071978771534889110),(1728,136904768757944),(1729,19865591849),(1730,9187523506980572004521),(1731,1531292599292977237),(1732,8560329705974331129990),(1733,12544240888116390019109),(1734,202326179414096),(1735,70126220951341720818466950),(1736,1139547610493493461),(1737,1130524467044843668),(1738,195719848419405),(1739,1044962120431952038),(1740,1157556511042060466),(1741,137454457438383),(1742,69823804902881143901438114),(1743,139104932970718),(1744,9335178530961348853917),(1745,1013428127752831126),(1746,202315508604967),(1747,1139534415213011077),(1748,1878060425019826217),(1749,911161349673182041492402323532),(1750,169328817692725),(1751,1013429776952729733),(1752,16980386014),(1753,1022438075987951764),(1754,193520556818509),(1755,1571814550109012044),(1756,4612140935871191367748),(1757,1697280620208058318852),(1758,1612345298024448007),(1759,136904701575337),(1760,130857387729065),(1761,8412679160296561352741),(1762,30224768984008543076139012),(1763,32038674249289998237229062),(1764,1387141674135789573),(1765,1008926177124515936),(1766,32039854985043494433767428),(1767,122060287959187),(1768,103915929854108),(1769,1824005679384510468),(1770,103366241099940),(1771,8560329705974398263431),(1772,14610298741271156154444),(1773,1121490876557967510),(1774,136349576364152),(1775,8117526774614708363397),(1776,202316515500080),(1777,1071983720075411495),(1778,117661570228361),(1779,2072801),(1780,9187514498681872752846),(1781,4612176960270029504558),(1782,1612349146651090995),(1783,1616848897383784530),(1784,1477237308465479748),(1785,116561924366485),(1786,1657393389731881008),(1787,262470492037476325645896499244),(1788,626464157218677832465591206033),(1789,563016480049553468),(1790,11946737687),(1791,17181941855),(1792,1711436585126027349),(1793,68727597342768),(1794,123706333429800),(1795,162730942472228),(1796,136351858450600),(1797,1860043276791988246),(1798,544992185599803414),(1799,4095641104608263618604),(1800,307041169819187842249151594524),(1801,228701640138788),(1802,98964368785460),(1803,169331569106989),(1804,3800484190580791099414),(1805,24696938537),(1806,1044962122311188615),(1807,169328347815977),(1808,7305658333200229924999),(1809,139103522553952),(1810,1842028325774876678),(1811,32039855025575894637199399),(1812,140754200232105),(1813,626467786025566774630070681732),(1814,180326282944580),(1815,563003285440184342),(1816,3911142141423495249991),(1817,6936846556754924743105144284610582),(1818,76472970796814341418229908),(1819,1035947774888738918),(1820,28991823964),(1821,8120967260),(1822,59243416400319521383055493),(1823,1387176309222187044),(1824,75264155684703894810968198),(1825,1819512527668027438),(1826,756690507694317608),(1827,1603338098971279396),(1828,9445746397716005126301),(1829,17181941967),(1830,1603350193599184932),(1831,1040457421158785193),(1832,12349489175),(1833,12349489273),(1834,4612140935870520262664),(1835,4026671112),(1836,6494042131851214160008),(1837,3911142141423696592972),(1838,37782843005098585406218318),(1839,1013431426018943123),(1840,137453853335727),(1841,623991905946860888497117528197),(1842,1116993873798791288),(1843,16778911919),(1844,74961518302332183054098552),(1845,76170886956420412948971652),(1846,233651590184968),(1847,5111783784385932226077834171941009),(1848,9150661547879103561848),(1849,84633109218593665676902422),(1850,103374521194786397276774422),(1851,233653603672112),(1852,9187519004480455909527),(1853,1126026365579296918),(1854,111225086546687307568218160),(1855,15384967396430998446085),(1856,491537),(1857,127005942423702),(1858,619039842045550389301737660566),(1859,5132068674705365723200650558799992),(1860,140754200338601),(1861,180877045629008),(1862,837764099563724943),(1863,837766848812695697),(1864,153938003943495),(1865,3726625153942196477988),(1866,1121523316176773159),(1867,1026906483658760233),(1868,131403988983958),(1869,238048294379556),(1870,837764099563708551),(1871,70126220951326327857029282),(1872,11207573545),(1873,71335183677961894102442152),(1874,9335169517707732688949),(1875,9445872503451293073565),(1876,137998776008745),(1877,90712930852872),(1878,62870489056614781230874760),(1879,9445872513899338244253),(1880,1004415980292866088),(1881,53332622835753),(1882,6510329897),(1883,16778125407),(1884,136904701190294),(1885,56631359103017),(1886,139104931815465),(1887,76473782494107422634033309),(1888,2293777),(1889,136904701681871),(1890,335908),(1891,1351721),(1892,76473081337668845903954082),(1893,1842030525603520556),(1894,127005741096983),(1896,15235219606),(1897,8560329680132989329570),(1898,8560329682881768399010),(1899,169328750534706),(1900,127005539819543),(1901,93091199274966624147718150),(1903,6778429481),(1904,140754467692585),(1905,76473118136546211071164456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753221,get4 s2753221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x414328c0ff0f19 0x19342f68807198e 0x1a9437e831b05ba 0x9ac4ed8115036e) (w 0x118c33584bb00ee 0x2104419881b106e 0x1a463f8bcb02e2 0x1af402181be82e3)) (q (w 0xb7c17382490d2e 0x18ec74a89da837f 0xd14608469784d6 0x2d465a881709797) (w 0x389a608c40b1365 0x22347598da508de 0x18ec1f389db138e 0x1c4c3c2875904d6))) (q (q (w 0x1dc08a86a30d4e 0x29942b8488d9126 0x1bf4752831a94cb 0x21f41358aeb0d4a) (w 0x462446cb51111a 0x4625a8c4b3098a 0x1d042d382171822 0x3b0c3328b510c92)) (q (w 0x207c2bb861d0f52 0x1a4446882d0fda 0x20da3a0c1710a62 0x206c2bb8d910d2e) (w 0x1a43a088411066 0x1034498417182e2 0x228c087474181ca 0x2a2401b8432911b)))) (q (q (q (w 0x37fc28148a3867a 0x187442388d29263 0x1e444988487108f 0x1a9c480810f01ee) (w 0xb042ff879f0f3a 0x2b42498c1710bf2 0x2404568c50309a2 0x304635485ff0f3a)) (q (w 0x134415888df02bd 0x2404087850301ee 0x237e3cf879d0d4e 0x198c0d985631c55) (w 0x28c11f800f135e 0x5bc4ca80b70172 0x13f446f8ed1056a 0x1e7c353810f01ee))) (q (q (w 0x1e74480850309a2 0x2e65d08170816f 0x131426484b3016d 0x121c322863d0c86) (w 0x3dc3c88069103e 0x17fc3cf86a7021e 0x256a05bc5f90582 0x1b6c13185d3049a)) (q (w 0x8416f85990cf6 0x17bc14a82930c9e 0x1e7c50b882904f6 0x8642ff879b0f0a) (w 0x5be1588791060a 0x5bc3e982e91a8d 0x10407b80f9016e 0x1a9c50b8115021e))))) (q (q (q (q (w 0x2e440d85ff0f3e 0x5c42fc89310582 0x2e613d82b6816f 0x208a0b7c1cd042d) (w 0x18a45d081b39c0a 0x206a05bc171016e 0x3ac0a841719742 0x36bc05e46458112)) (q (w 0x5240adc11f02b6 0x24c6051816291bf 0xcdc2a8499589d6 0x3c421649af8b4e) (w 0x102c3448c7f998e 0x15ec6c24daf8c3e 0x3616034843510c6 0xba405cc0b90525))) (q (q (w 0x38160e383090fce 0x71c75c88a10171 0x3dc702863d0c86 0x1a9c71c46438992) (w 0x190e2438643021e 0x3ae473c85f3055d 0x71c21a8e05857a 0x198c5238e709c4f)) (q (w 0x39a2593c5ad164e 0x19ec0c88887135e 0x2c9c10b82411c86 0xa4c0c182e90fce) (w 0x17d4144864f052a 0xadc403827b0be6 0x3e407d88151126 0x35b271cc1c701ee)))) (q (q (q (w 0x85c6cd8d9d09a2 0x17cc4038815164e 0x1f9c15b82890bea 0x9ec327829305d2) (w 0x22dc0e382b7100e 0x2d6a6b6c10f0d3a 0x16d450385d702ce 0x13446cd866303f6)) (q (w 0x205407583e70a0a 0x281e6ee85990c3a 0x86c5adc26317dd 0x29e45fd827d1cd3) (w 0x1f9c1748293052e 0x1a8c3c28893140e 0x193c08786a70eb2 0x389c71c8d6d0c3a))) (q (q (w 0x190e05b8d850c86 0x281e25984c50fad 0x2fea6b6c1c71c09 0xadc07b8a791cd2) (w 0x71c149827b04fa 0xb746b68893052e 0x190e05b84350c86 0x85c183816702e5)) (q (w 0xadc14483ad0476 0xb7418d80b10f96 0x3dc24383d911da 0x43c281850500c6) (w 0x37fc1848815022a 0x281475c4173838e 0x18f45688a06875b 0x11a46d7463d890e)))))) (q (q (q (q (q (w 0x23b659385ad0fae 0x193c182846918fd 0xa2c10b85bf11da 0x198c2f985f50512) (w 0x134430e82b71b36 0x43c07b863d138a 0x1bdc0b983ad102a 0x1bac49b86a51202)) (q (w 0x36140e384350c86 0x15ec55c4173816e 0x2dc0b9887d075b 0x5cc1d6884082e7) (w 0x71c6c74173816e 0x18f673686a2875b 0x190e760807307d6 0x1aa20b9cde702e5))) (q (q (w 0x43a476c4b3098a 0xa4c13d8ab99bfa 0x45412d8c4e95a3 0x2c9e14b81830636) (w 0x2c9a608cc110fb9 0x13cc4dc4b2785ba 0x2b461748ad098ff 0x7bc1398d750f81)) (q (w 0xa2414a8e9f0306 0xadc13d817f0be6 0x23b26b6c61d038e 0x7bc118864f19a6) (w 0xa5474f85bf0306 0x5fc2f982891182 0xadc30e81c704f6 0x35b459388ed838e)))) (q (q (q (w 0x43c08a80f700c6 0x23b2593c1c715a2 0x43c08a80f700c6 0x365c2f38c7691db) (w 0xb7417e82931b36 0x216440087dd11da 0x24043c28ad1164e 0x1bfc3538a17116e)) (q (w 0x1e7c3c9879d0f36 0x18740e380690bfe 0x3054259864e91db 0x3c40f7823708d2) (w 0x18c3de8d5f04e6 0x1a9c3c281151aea 0x1c9c2ff879f0f36 0xa2c4608e9f0b7e))) (q (q (w 0x10d42f985f50512 0x20cc30e81c70bf2 0x1c9e41b87f100d2 0x2c9e29881a31511) (w 0x7bc5c682330e4d 0x1ef46af82730f1a 0x1e1408a8d7500c6 0x1e743cd86a71202)) (q (w 0xa2c74f85ff0f3e 0x358c15b85f30512 0x187447687f1106e 0x1c9e05b8173038e) (w 0x23b625d84c30fb1 0x2e36191831f1089 0x1c9a5d7c201175d 0xca46ec47279bce))))) (q (q (q (q (w 0x10e4036867506de 0x43c08a80f901f6 0x216c60ac3e718d6 0x304263bc85f10b2) (w 0x121c26484b3098a 0x331c626864e9823 0xa4c16e8c110856 0x187415b827b0bea)) (q (w 0x20e2502c1c7140a 0x304641e8837182a 0x31dc6088ad11409 0x17e4034843508d2) (w 0x1e7c50b86a7038e 0x28162fd879d0e2a 0x56e044816902b5 0x29d408780f91ba5))) (q (q (w 0xb8417686da9823 0x15e46f38a04982b 0x2de0b98727016e 0x64453a832f1259) (w 0x100c6ca871c82e7 0x14fa393c43d12ee 0xa2415b453f8046 0x25de072878c925b)) (q (w 0x353a502c0e51521 0x86c18d4a9187de 0x24a263bc2e7052e 0x6418e4d6d87ce) (w 0xcf419b8391002a 0x19c1a688b29b0b 0x2d0c2348a56869b 0x3ec1a64a5780ee)))) (q (q (q (w 0x118c675884a869b 0x9345364d8f8cd6 0x36562df8d8494db 0x365e2df84fb1b3d) (w 0x26e26d7c4871c75 0x16d45184dd3898a 0x374e2598dd29bfb 0x17ac2ba81e30ad9)) (q (w 0x37e60b38df883c7 0x38161f3826b1205 0x389e135826f0f75 0xe1271cc09b0179) (w 0xd0469f4385939a 0x12cc205842a8683 0x9601281949cd3 0x39d230dc2030c35))) (q (q (w 0x1a7c34e8937116e 0x17d41574e6d821e 0x39d620585f69ce3 0x5419080f10861) (w 0x36141c88019001e 0x31342154ea58b4e 0x452767c649198e 0x1b1c547463d8c7a)) (q (w 0x292c08a46c7963e 0x16a547c2e91497 0x17b42154c45988a 0x63c0b98c449dbb) (w 0x331c1a04c45852e 0xae459143418976 0x37442e386609dcb 0x3ba606880f09dcf))))))) (q (q (q (q (q (q (w 0xe12100c20116e5 0x7743648937115a 0x205c41b80770316 0x21d4400882304d6) (w 0xfdc16e88d30b32 0x234e0c58a8e870b 0x34fa1a0c5ed0681 0x19346268b738bda)) (q (w 0xa6c0778c4d996a 0x1fec1a04eeb8976 0x2342280c4bb0a02 0x39a2468c4630976) (w 0x2dca597c61f165e 0x12ec65a864d0a8a 0x3a9468d8d3e8a8b 0xc825b9c4bb1b0a))) (q (q (w 0x3abc00a83918722 0x34fc3a08aa30bda 0x2dce25d8d8516e6 0x32d623185451b21) (w 0x141a68dc2c10569 0x34f2734c3e10936 0x2e844114d3d80ea 0x3bb60db88069d4b)) (q (w 0x35b2777c34b1401 0x28bc0874d6d8b32 0x3bce12685d29de3 0x193277ac773123a) (w 0xa7c3f84edd9dba 0x3bde13587aa853f 0x193a77cc24d17dd 0xc6416e8c1514da)))) (q (q (q (w 0x7c0954a6d8f56 0x3bee35886a7022a 0xb7437083e5122d 0x3bc277ec7ab14da) (w 0x247477fc2cb1df6 0x1354353849b06fa 0x3bec0434f0189a6 0x1a44097c2cb025e)) (q (w 0x141c1f28b55123a 0x1bfc41483171e02 0x1e74480879f0d62 0x305426984d50bfe) (w 0x1bfc77e826304ce 0x1e6c3c28d750f3e 0x240473484d50dc2 0x187463584d30f3a))) (q (q (w 0x209a77ec8290bfe 0x92458986630b7e 0x1eac18c8c15049a 0x257c3cf86ff1052) (w 0xc5a780c5ff0f26 0x99c48e8c15025e 0x121c5a88f0104c6 0x1b841be86911dfa)) (q (w 0x31ac26884d509a6 0x20a430e8d751cd2 0x24043cf86b10dfe 0x17fc3cd87850f3a) (w 0x20a46224691904a 0x1e544568a170d4e 0x1bfc18d8851048a 0x38d2622c5ff0f3e))))) (q (q (q (q (w 0x206a71ac4c901da 0x326473d4c45988a 0x2dc62282dd0c8a 0x31ac26881671c6a) (w 0x132430e8d750f76 0x24043c286910fa6 0x20942ff879d0f36 0x31166db84aa8d23)) (q (w 0x2392035c06b145d 0x174a6dbc5b706a2 0x2e843484e35962e 0x3bf61ed85048d23) (w 0x99617682650635 0x284c1b7806f0669 0x7dc3b9406f87ce 0x1bc1a5825f0b7a))) (q (q (w 0x1b5436c87030ef2 0x1c541f38dab0b16 0x180c3cd87850f3a 0x154c298858280df) (w 0xc942cc81830aa2 0x1d458185db03ba 0x19bc381425f84da 0x134c246850284db)) (q (w 0x1dce3b98ef28ef3 0xc6417682e10dba 0x9ac77b8b5507be 0x1e6c3c2879f0dfe) (w 0x1e744808db50a0a 0x1dcc60a4b038c06 0x3bfc428477385da 0x98c1338c15123a)))) (q (q (q (w 0x20a45aa86e114da 0x1e143cf86a70dfe 0x121c73487790f36 0x240428283df0a06) (w 0x2c0a536c6030f3a 0x1e143148a6d1c36 0x1e7448087790f36 0x18a433c4a6d8c06)) (q (w 0x39a430e879b0f0a 0x19e6301879d1202 0x305448e812f10a1 0x1e7c358826304ce) (w 0x39a436a868b0dc2 0x4be301879d1202 0x4bc3d587730631 0x20a4370867909fe))) (q (q (w 0x39a43cf86ff0c52 0x1e74480861d1aea 0x1344301879b0f0a 0x187453684d500de) (w 0x1a431487791cd2 0x1e7448086910a6a 0x3a441b7406f8c06 0x38ec1f38c45073a)) (q (w 0x1a9c03486291052 0x180c3ce87150f3e 0x31ac26984d500de 0x7dc378831080df) (w 0xf941628ef516aa 0xc6416e861d122e 0x1bc1358e1b1dee 0x18a463584d509a6)))))) (q (q (q (q (q (w 0x1e7c37f86910a6a 0x1e6c3c2879d1202 0x12345aa406f8c06 0x1c9a097c5050a06) (w 0x8c19a41f7868e 0x338a33cc37506de 0x16e41ba8899191e 0xd2c66c8b1f0a5a)) (q (w 0x1c146ec468b87ce 0x1d541b7839d0cf2 0x1a462fd879d0e2a 0xfcc61483cb0ae5) (w 0x1c9e17488508de3 0x31123b9c4031889 0x2e423bcc5d10742 0x1de42834a6d87ce))) (q (q (w 0x1e6c3c2879d1202 0xd2c34586908ef3 0x2e2c2a5468b87ce 0x1c54480868a8d23) (w 0x1e4c3ce88ad12be 0x14fa581c6030f2a 0x31aa29fc1150322 0x1a403781d31606)) (q (w 0x162c2c68ca29607 0x180c3c9895f1606 0x98c6fb884e9607 0x17641748e6904ce) (w 0x1e143ce89010ef2 0x16d41f386010f36 0x222c41d861d0cc6 0x134426a84d31606)))) (q (q (q (w 0x1a431480b718d6 0x152a037c06f18b2 0xfcc3bcc3a9074a 0x9fc07d8dc49607) (w 0xa4c0878c77052e 0x285c35386ff05d2 0x4525c5c5ff0f3e 0x1a9c1748b8b1b92)) (q (w 0x2e2e2ff879f142e 0x3a9262cc16b0f75 0x1c22647cde700de 0x2edc0898335145e) (w 0x6ec0138810976f 0x27c455681dd07c6 0x20462f28c0c8377 0x28aa6e2c40b148d))) (q (q (w 0x187440081fb1cce 0x372608282b69457 0x21240b4837f1dcd 0x199c4888acf09da) (w 0xa12567c4bb0c3a 0x311c3bd894501ce 0x200415c86cd0ede 0x300e0368c02850b)) (q (w 0x2bce20280f915e5 0x2c4c47283531b75 0xb3416487189b77 0x1bbc38e83110806) (w 0x1102003c0070cea 0x1a166c0fb06a6 0x13cc5798dcb0726 0x1e43c865709f6))))) (q (q (q (q (w 0x36ea579c4051a21 0x30340038b17962e 0xb34579853f0a5a 0x36dc3ca88ad0d4e) (w 0x1e4c45b895f0a5a 0x3042003c6030f3e 0x14fc6dd4c1184fe 0xd4c0de86c31822)) (q (w 0x14b46068b1311ca 0x198c2688006981b 0x1a9c60685b514f6 0x1e54456879f142e) (w 0x1874301879312be 0xabc0e2877a800f 0xae414186cd0d12 0x18740e98007106e))) (q (q (w 0x390c428400780de 0x1e4c45b8af30cf6 0x82a366c8790c06 0x186a105c34b16c2) (w 0x1c6414982c708ea 0x3e413f80cf0522 0x1b342688b17080a 0x285c3ca81d30c52)) (q (w 0x180c3c9895f0f3e 0x5cc30e88790a5a 0x1e54456879f142e 0x3adc6dd40cf8c06) (w 0x33c0028001059a 0x1e4c4af88b703a6 0x174a000c61d0c06 0x98c2dc82fd1a12)))) (q (q (q (w 0x1c9c3ee80010482 0x2004301879b0f0a 0x20da000c06f0c3a 0x1c00080cf850a) (w 0x323c2998de700de 0x40378e228003 0x3ec1a98ab08003 0x26c0b38af8800f)) (q (w 0x3dc2f187c5113a 0x22dc5588ca31a42 0x26a20b9c34b12be 0x28ac2f981e703ca) (w 0xad433182b704b2 0x16d40fd8c47014e 0x2a8c3bd81c502e6 0x17e421a84690e82))) (q (q (w 0x1e6c3c287931002 0x1f74264861d0c06 0x1bc0e985351716 0x3b5a067c06f019e) (w 0x1b04671417384fa 0x13641f1874706ea 0x178c201855d1a5e 0x7961a58af11ad2)) (q (w 0x46478de7019d 0x16e42db81e48003 0x257c45b8ab10b16 0x29f433940cf8696) (w 0x2b3c43b41e58d7a 0xa16147806f0002 0xa14148cee51075 0x202464786671222)))))))) (q (q (q (q (q (q (q (w 0x403788770976 0xb1e07d8eda850b 0x198429283cb1c6d 0x35742768169148e) (w 0x74c5c587e10cce 0x350c2d38c8f0a6a 0x443b84bb050a 0x199c488829100de)) (q (w 0x1bc43b84bb1012 0x1102000c001191e 0x2dc000406f83ee 0x304026834283ef) (w 0x29f433d404d818a 0xa460e78dc8850b 0x43a166c2b91019 0x180c3cf86a71d9a))) (q (q (w 0xb360e382cc88eb 0x2142c2850db5 0x664781f708ea 0x7de0d5833d0aa1) (w 0x11d645b895f0415 0x1414033806d0e9a 0x37fc26cc34b1306 0x186e412852d07ce)) (q (w 0x37fc03b834b14fd 0x3b84413461b8c36 0xe14424461b8c36 0x1dc46987dd0992) (w 0x186c43a882310fa 0x20b21c2c0010c3a 0x41a586650c76 0x1994447461b870a)))) (q (q (q (w 0x186e1c280010c36 0xe1430d866510f9 0x35bc4c143858002 0x206c4ac807707ce) (w 0x41c28841106e 0x186e27e8ee2870b 0x9ac0ee87a30d91 0x444386c18316)) (q (w 0x186c6a880770976 0x1604333800100d2 0x16046c8461b870a 0x41c2861b1082) (w 0x1dc6ff8982870b 0x443e882d07ce 0xe142c0830f0696 0x27645f388b08c37))) (q (q (w 0x20b41f3828300ee 0x41a5838510fa 0xc3a30dc61b0cca 0x444783850b02) (w 0x186c44786650c36 0x212a1c2cde70002 0xee42de461b9dd6 0x1b74327877d140e)) (q (w 0xbb41708599049a 0xc6c4948d2b05ba 0x1d4c37f87850632 0x187413588930eb2) (w 0x30541248aac85c3 0x1bfc36883190636 0x366c4c789170f12 0x134426a84d30dc2))))) (q (q (q (q (w 0x155417085051cd2 0x9ac1f388151126 0x295a170c0010c3a 0x1664494878312fe) (w 0x1324076830319a6 0x443e83e7086a 0xb843f342ed8c3a 0x4416887d05da)) (q (w 0x2da170c385016e 0x2e045a142ed851e 0x1c4c52e83e704d6 0x121c5a946cd8f0a) (w 0x1d4c18d89c705ba 0x201461d46e18df6 0xaec13586e10d9a 0x2d42370c0b700ee))) (q (q (w 0x211c10047199b2e 0x2dc37087ed0e32 0x30ea100c38505c2 0xb8405b82011002) (w 0x8061708665070a 0x2cd46c78eeb016d 0x8041c2866b08c6 0x1a8476c81128403)) (q (w 0xb744c7831b0df2 0xb861418077102a 0x60c6ee80ef16ed 0x44c3518a5d03ba) (w 0x2ab2370c82d01ee 0x1a8c52e871997ca 0x1b84575872784d6 0x9ac03b828305c2)))) (q (q (q (w 0x80405b8001105a 0xf442e342e1870a 0x116c12a856b070b 0x197c33085ed100e) (w 0x2e8c15c81ec84ab 0x24946d888968dc3 0x16242bc86e1107a 0x1b860e384e50b1e)) (q (w 0x180c3cd87851c35 0x222c1bd88290e8f 0x19944f5889686f7 0x2b7a3bdc58f0b12) (w 0x40c414871f161a 0xa0c4528b29059a 0x21b415d8d6510f2 0x1e0413585d2859b))) (q (q (w 0x1df62c585891b52 0x1df4441877b19d5 0x2df42f389408ef7 0x220a3bec18b0656) (w 0x217c43c877d0d2e 0x20a43bd845f08c2 0x33c23bdc58d1d72 0x4243bd480d88c2)) (q (w 0x217c07687e28ef7 0x162446c8495093a 0x30ea469c58b0b1e 0x234c44b894f0af6) (w 0xaec1f3880f0a6a 0x366422389c091a7 0x14c43c38cab1952 0x359443c88d31106)))))) (q (q (q (q (q (w 0x20f414182bb059a 0xdea166c86d0ef6 0x1b8443c437b8212 0x2e445af83e704b6) (w 0x1e6c45688bb0f0a 0x1d1c30088290f2a 0x222c16688931106 0xcac42f46e190da)) (q (w 0x16244928897121a 0x1d1e5f083250b1e 0x1e143a38a6d10f1 0x1e543cd88ad1176) (w 0x224c370886d0c02 0x20f2370c88b059a 0xb3444986e106f6 0x2422166c88b10da))) (q (q (w 0x424436437b8212 0x1d1e0778b0c8dc3 0x1e4c4af8ca70ab5 0x1b842c6858b0bfe) (w 0x1e1453646e1859a 0x2494469c7af0ef7 0x162422f8d3b112e 0x10040bc48d98b1e)) (q (w 0x2d0c30381bd00da 0x257c38a894d0ab6 0x2ef41a7875d0eca 0x220c1f3832b0d9e) (w 0x288c44b894f0afa 0x162c0fe858903a6 0x1e145c841798b1a 0x1dc1f381150d46)))) (q (q (q (w 0x217c0bc81bd9052 0x151c5a3417991b2 0x2c8c52a890b07ee 0x306c41e41fd861e) (w 0x224c6b2887902f2 0x5e6166886d0dc2 0x1e6a0dec2bd0379 0x6f444985ff0ef6)) (q (w 0x34e46d141bd82f2 0x15642ad8345036e 0x224c300879312be 0x21e42c6858b08c2) (w 0x1b862728db08a8f 0x162c15d8be31125 0xdc4492477b8b1a 0x1b8444b877b107a))) (q (q (w 0x16242a38b01068a 0x21e42c6858b0b1e 0x102422e845286e3 0x6f408483708a8f) (w 0x5e6166886d02f2 0x15620dec36308b5 0x452166c58d0b16 0x25ec20d43718e4e)) (q (w 0x16361358ada8b17 0x21a3bdc5991249 0x178c21d40878746 0x304a1d1cc51077a) (w 0x63c7074883893a 0x22b43b68cc319b2 0x185c21f87330e6e 0x166c319852f0bbe))))) (q (q (q (q (w 0x1e9c3ae8c490696 0xe0c1c483f4831f 0x12bc291816b0a3e 0x175e6a585d687eb) (w 0xdd246cc0731751 0x1a9c38a8113185e 0x2182488c79f0f3a 0x2ea4427804100da)) (q (w 0x9bc18d48619786 0x5fc0c085f6922f 0x253e02f82b69283 0x25ee41980691069) (w 0x26a600080690e91 0x2ef24ecc8ad1779 0x8d46a949eb8656 0x16644d64a2b8a9a))) (q (q (w 0x5f40b749ad883a 0x2ea20b7c5310aea 0x1a43fc4a57888a 0x353a53fc7fd14fb) (w 0xd8a567cbeb00d2 0x335a56dc3c7002a 0x13741fa4aeb89c6 0x2be603b8be895e7)) (q (w 0xd92580c4b51b89 0xd5c2b64365889a 0x377415b4b178b7e 0x2eb436b4b478506) (w 0x18743274b539756 0x14c42bb856c96bf 0xff434689ea96fb 0x2e062fa8ce08d1b)))) (q (q (q (w 0x2bf60d58afd1511 0x4f609e82d30619 0x169212fc3eb04bd 0x2d62169c6dd0eea) (w 0xba44a343e587ca 0x1dd62bb854e8b4b 0x37aa5acc7f510c9 0xc525c8c6190c2e)) (q (w 0xd2c1b04ba385d6 0x63e296818e86c3 0x21942da82eb1562 0x19a42768de70cc2) (w 0xb745074be18696 0x16d40db81e11226 0x2b2c33082af0c2a 0x1604432828309da))) (q (q (w 0x20cc15d830f03fa 0x19a442d87f917c2 0x19a456549138aaa 0x207c03b86c697c3) (w 0x6dc41982b1057a 0x2b2c40389c10bde 0x19a442d891301ee 0xa3c05b8b588d8f)) (q (w 0xabc2b18cd09227 0x19a418782bb0506 0x207c489883317c7 0x19a4363885d0612) (w 0x1b344b646c790b6 0x36fc40f491380ee 0x119442c885d1226 0x257c6aa496d886a))))))) (q (q (q (q (q (q (w 0xbac458818f00ce 0x31c25f2c34b0a5a 0x283c3b585df05ba 0x6dc0f08b1f1c32) (w 0x20cc14182af0c26 0xdf435f8a2f17ca 0xaf426a84d31bb2 0x207c26c832f0652)) (q (w 0x166c1f389130d9e 0x14b442f866510ca 0x32dc40f41e18696 0x25b40f08ebb086a) (w 0x1b1c232885b10b2 0x15ec0f841e1886a 0x1dec2a941f1857a 0xa5c14981830bc2))) (q (q (w 0x23746b446bf85d6 0x1a7c34e8937116e 0x442c46c7821e 0x22fc40d477b80d2) (w 0x181a4b6c8331406 0x15c25f2c77d0bc6 0x25ea5f3c17d0302 0x29fa5f4c8350002)) (q (w 0x2ec253fcb3518de 0x81c2a7854d11e6 0x21ba5d8c18102f6 0x19a46684c0d8cca) (w 0x250620489409823 0x1fb260ac3f11a3d 0x34ac1ba825b189e 0x5f40bd83e71af6)))) (q (q (q (w 0x1e6c3c2879d0e2a 0x5f40098d88985f 0x11bc21d4c4f8302 0xe7463a4c518806) (w 0x166c2e7867898e3 0x250630e894098eb 0x1532647c5791009 0x1542654c18102f6)) (q (w 0xf5c6bf4cab8b4e 0x312a1ebc16307a6 0xf1c1b14c4b89a2 0x3346630841a996f) (w 0x29460c0817b14a1 0x1d1424a868b09b5 0x171c1dc86d91b56 0x1fb41d085790eee))) (q (q (w 0x24043c28d2b0ba2 0x1e6c456895f0e2a 0x11bc3ca87930f3a 0x5c71d8c6b0bf6) (w 0x203c1068013001a 0x136e1f385350b6a 0x1c8403b89e71a55 0x5c26d88150afa)) (q (w 0xf9c2da8013001a 0x153452885b289b7 0x19b430e86628d17 0x279e26885b50cc2) (w 0x323a66bc80f0f69 0xf042e38c2f147e 0x198c3fc8cd70772 0x1344106861d1282))))) (q (q (q (q (w 0x1e7438a8c6b08de 0x17441d08d2b0fda 0xf9c301879b0f0a 0x344d4875b1c76) (w 0x32a24a0c013002e 0x166c330880509b6 0x16644a088190cda 0xf9c27e89e70ba2)) (q (w 0x1e6c3c28c6b09a2 0x5c00688530c06 0x30c415144db8026 0x25060bd801302fe) (w 0x279e0be817f17bd 0x15dc39089130e45 0x20244f38c4f1c82 0x5f4009800d002e))) (q (q (w 0x3522404c4db0302 0x18ec617c7ed057a 0x136e40484db0696 0x136c404c9e70eb5) (w 0x136e0098017001a 0x1a2a53ec20114f9 0x1a2e0c0817b040e 0xa92647c0f1085d)) (q (w 0x22aa654c7f11862 0x213a455c3270b3e 0x25aa316c5e10c5a 0x273453a496b8572) (w 0x6460c88937115a 0xb741758a550fe1 0x139454249cd82f6 0x33662bb8cf099af)))) (q (q (q (w 0x148a671c7f50f19 0x19a44004d09874e 0xaec3f84d1189b6 0x344439087f50c22) (w 0x136c4008cd90e46 0x3904009800d002e 0x4c0be818113ce 0x20647208a7c8c23)) (q (w 0x5f40098cd90c22 0x1ff426d88010302 0x2dac3c0461193ce 0x2064195859b0ba6) (w 0x1a41fe826b0e46 0x313c3fc87210aee 0x16d430884631c82 0x136c400818102fa))) (q (q (w 0x1ff4009800d002e 0xaec157461193ce 0xc325b5c17d02fe 0x81c14f82a301da) (w 0x1fc4109817b02fe 0x1fd45b587f0853f 0x1c8c53e87211032 0x18442b785770af6)) (q (w 0x6040be89e70ffa 0x1846009800d002e 0xa7e14782bb053d 0x81c18680f30549) (w 0x5ec006817f002e 0x4342c04a7d8426 0x203c6b28d810ffa 0x27aa5b5c28f1002)))))) (q (q (q (q (q (w 0x2daa66cc7ad0ec2 0x136c14f87f90576 0x30ba14fc6110a6a 0x206414f878d0fea) (w 0xa7e009800d002e 0x20643c682eb0715 0x5c009800d04d6 0xec41d280c496d7)) (q (w 0xea40624c2f867e 0x30bc2a885b30fd6 0x3a043c74c2f82da 0x1c845b58a7d185e) (w 0x1a2c2be827500fe 0x200414f8805041a 0x81c0bd818109b6 0x2734009800d002e))) (q (q (w 0xbc465441819032 0x4c0bf82dd05d6 0x2ecc390420d82f6 0x2014106868b0afa) (w 0x3400b8819053e 0x5d20c0c1810026 0x23445b98307027e 0x36442c08545165e)) (q (w 0x12ec231866b0576 0x234414d8cb4841b 0x9d6231866b0c36 0x2004231857d1761) (w 0x4fc626429f89b6 0x212c28080f10a52 0xa7c106461b8976 0x5c10382750c36)))) (q (q (q (w 0x29fc3088213001a 0x200423181810cd6 0x1a4404420789b6 0x4c10387f90302) (w 0x20220c0c017001a 0x5c00688531352 0x1fb2103c1810026 0xc6c07b826b12d6)) (q (w 0x1bfc00d82f1021e 0x20642fe879f0d4e 0x340c08853040e 0x2c5200dc013002e) (w 0x2a2a103c4a318c2 0xae439082b701ee 0x17ec3cf86a702fa 0x1243a481291282))) (q (q (w 0x214c4f387fd02fe 0x4c00680170302 0x167c718401b8036 0x18d4319843f08de) (w 0x203c2f085e71196 0x1e4c45b87951176 0xbac0bf82b701ee 0x1e344d488190bfe)) (q (w 0x340c088530036 0x4c00b817d09b6 0x1e7c50b82eb0526 0x1e344d488190bfe) (w 0x340c088530036 0x344048013002e 0x186a009c013002e 0x254c29d401b88ba))))) (q (q (q (q (w 0x6060848b0682ff 0x116a106c46108a5 0x123c31a421389f2 0xa7e5e1885284eb) (w 0x13946d1820d01ee 0x136e0098321063e 0x2f0c63580f71691 0x4c190831f0c23)) (q (w 0xe1c26d8dcb0c37 0x1a2e009838d0702 0x1d223fcc665139d 0x214a404c45f1446) (w 0xa0c66e468b8d16 0xa0c611868a901f 0xc8418f8b788d17 0x214a4a0c0131197))) (q (q (w 0x372c4a088090c36 0xe341c0838709b6 0x186e345878d0026 0x186c3ab8c25053d) (w 0xc7c10980f709f2 0x2db214fc0130642 0x15ec5c6461b8cca 0x127e24f88aa8d17)) (q (w 0x2f3a404c45f085d 0x117421547a58f4a 0x836272820c9157 0x10c24a0c4bd0855) (w 0x254e243849d1862 0x18e40c182dd1ba9 0x25ae45d859b1682 0x34124e6c2830bed)))) (q (q (q (w 0x4c34549cf8cd2 0x29f62be898a93cf 0x18c4b58799179d 0xf9c4e38a350e9e) (w 0xc8c66e875712a6 0x1d244f387770696 0xc84147871f021a 0xe1c14f8beb063a)) (q (w 0xa0c009838d0702 0x25ae2318c728f33 0x4343a487991b96 0xa7c5f5871f057e) (w 0x4c1c68381070e 0xaec6394799851e 0x161a58ac46314ff 0xc8c407875712a6))) (q (q (w 0xc843cc872100ee 0xe1c58a8dcb063a 0x203e009838d0702 0x3dc50a88b91ad1) (w 0xd2c14183fd0562 0xe041c3829f17d6 0x360245cc013071a 0x13b465849538b02)) (q (w 0x3cc3964b418506 0x254c3348b411432 0x1c843bb88b91b96 0xe3440787490f32) (w 0xa0c15d83870702 0x22e65f187998026 0x16642cd8c97179d 0x286624a8a2492a7))))))))) (q (q (q (q (q (q (q (q (w 0x254c50c88b91b95 0xa0c2fb86150f32 0xff4190831d0646 0x2b3c3ab8beb0e92) (w 0xe041c6829f101e 0x1c823ccc013070e 0x1c7c250480f8942 0xe041c3829f17d6)) (q (w 0x154245cc013071a 0x2b5a4a9c1ad0b66 0x286659c85510466 0x190c243878f02da) (w 0xc7419180f50cee 0x2aa4354834b082e 0x2fac03487570f1a 0xe1c1c68381053e))) (q (q (w 0x1fd45e789530026 0xc8c6e588b90e42 0x1d5c3cc878d063a 0xe1c14f8beb00d2) (w 0x3d6009838d0702 0x744354c8070cc5 0x15f44a982050b8e 0x1e6418e83231316)) (q (w 0x1144268855501ee 0xff40348757092a 0xe041c3829f17d6 0x1e3e07a8013071a) (w 0xcac45cc52d1b71 0x3d41f3878f0e46 0x2fac03487570696 0xe341c08387053e)))) (q (q (q (w 0x1fd440740f58026 0x2fac03487570e3e 0xe341c08387053e 0x1e643c6878f8026) (w 0x2f3c2bb898a901f 0xc8c07a8777101e 0xa7c5f58069063a 0x4c1c68381070e)) (q (w 0x1bfc175896e81eb 0x1ddc3908d690e76 0xc8c4c585770afa 0x1e643c683fd063a) (w 0xa7c5f580690eae 0x4c1c68381070e 0x1e3c39140f581ea 0x3d63cc878d01ea))) (q (q (w 0x1ce20c7ce0b031d 0x171c3318b1f09a2 0xad44a285ef036e 0x1ddc1a582bd0562) (w 0x279c3bb818f01ee 0xe341c3829f17d6 0xe043148a7d0e46 0xbac1918013063a)) (q (w 0x11420c7c7990f1a 0x35c42688849090e 0x372c30e86650cbe 0x1d2405b8777166a) (w 0xa7c5f5879901ea 0x4c1c68381070e 0x63e0c78757057a 0x11466e584631a7d))))) (q (q (q (q (w 0x1ce62318941191d 0x376433a80671161 0x1b3c1978329080a 0xd2c2cd83610bc6) (w 0x10dc26c478f87ce 0x1c7c3c784378bc6 0xf9c14f8beb03a6 0x29f439187391b96)) (q (w 0x1d240c787570646 0xc74190879901ea 0x4c1c68381070e 0x1c7c34587768e3f) (w 0x10dc1b0468b8026 0x1874332865f09a2 0x1ddc0c781d307ce 0x2fac3cc868b016e))) (q (q (w 0xe341c08387053e 0xe3434584510026 0xc841c08387063a 0x63e07a87490026) (w 0x118c4a08799191d 0xc7419080f50e92 0x1e6467144518026 0x1dda345c18f0e42)) (q (w 0x262c38fc5771d76 0xc8c314868b179e 0x2fac2288dcb063a 0xe040c78721053e) (w 0x1a2e009838d070e 0x1d5c170871f1c55 0x1c842288dcb0d16 0x1e6407a8749031e)))) (q (q (q (w 0xa7c5f5831d0646 0x4c1c68381070e 0x11a4341842a81eb 0x1d24190831d1b96) (w 0x17ec3ce89010092 0xe041c3829f17d6 0x3d44298013071a 0x11462f08796831f)) (q (w 0x1e94492468b909e 0xa5c2f081830ed2 0xc7419182eb109e 0x1e5445d879f142e) (w 0x2fac4d487570bf6 0xe341c08387053e 0x1c7e07a88530026 0x121c21882f11861))) (q (q (w 0x1d2419087290ed2 0x17ec3ca88bb0092 0xa7c5f589a90eae 0x214c1c68381070e) (w 0xc74727872301ea 0x18544e647398026 0xc8419187770e72 0x33a191c7210026)) (q (w 0x1e7438a87931ca2 0xe1c14f8beb0bf6 0x214c009838d0702 0xc8c14182b901ea) (w 0x13f4390871f0f1a 0x3dc5dd40cf831e 0x214c5d080ce831f 0x71c2c240cf81ea)))))) (q (q (q (q (q (w 0x10ea07ac5750ada 0x33d2191c4030b2e 0x137467a438789c6 0x1c7e2ef843e871b) (w 0x6ac0fb8d2316ed 0x2a342a847398a62 0x102c74347498532 0xa6450384310bda)) (q (w 0x1a405b8863053a 0x356c20682d68eef 0x170c6c287768f1f 0x188430f821702de) (w 0x16fc3bb461f902a 0x73c2ba85710a92 0x14c430f868910a6 0x2d1a2a4c1a70356))) (q (q (w 0x187e0d58853039e 0xfd23bbc6231ce9 0x177449f47998cce 0x203e31887a58bbe) (w 0x23f449b896511b5 0x18e4474896e9093 0x22ec3a548e985e2 0x1d2e3ac874f142e)) (q (w 0x212e23188d11095 0x257c38a8c030415 0x14b43ae8765116e 0x19c23a420b8696) (w 0x1bf45ae447580da 0x141a3aec1130d4a 0x134475a48d18932 0x3141e680ba927f)))) (q (q (q (w 0x1d2e3a589c69283 0x251626a83db1541 0x20224a9c5e10ed1 0xdc40449a98812) (w 0x361201dc4090076 0x30dc22b8479079e 0xf5422c48098812 0x17bc07043d587a2)) (q (w 0x131c25a800e939b 0x281e1ab8ac493cf 0x2422512c0f71789 0x34c44884a8d8812) (w 0x1e74480836906ce 0x8a410f87aa9543 0x34406c81468453 0xbdc2d0863881b3))) (q (q (w 0xc6c5ad831685ef 0x5244668150958b 0xe561ca8334919b 0x107416e85e302fd) (w 0x5fe47e88ad1696 0x34da567c3dd1c21 0x14c43ba4ad789ba 0x2c7e2ee8cfa8eeb)) (q (w 0x10b25a0c33d1c79 0x1d3a5a3c40d01ce 0xa5a5a4c75918b6 0x2df210ec21d0436) (w 0xc7a5adc53118c6 0x21fa5b5c03701aa 0x197a5b6cd3b18e6 0x31a43304b7989ca))))) (q (q (q (q (w 0x2de42f68d0b041a 0x83627284610cd2 0x2b2c23085ed06f5 0xe24267437b8cd2) (w 0x127428344cf86fe 0xf241d389b896f3 0x2be428243c988f2 0x2e3619b8cee96fb)) (q (w 0x2ec61f883ef1371 0x15d2086c10d1065 0x1d450e4bbb9b1a 0x26e4262842a80eb) (w 0x309472584ef1b0a 0x102422f88430cca 0x26e42628ece943b 0x28746128e4b09de))) (q (q (w 0x199430e845f0812 0x3dc6ed4a1d9086 0x20ec4ac852d195e 0x374c4238201016e) (w 0x29ec72584d10b6a 0x210c33287f1184a 0x80641c8a1d106a 0x28763328e4b1ba5)) (q (w 0x169c6128e4b18fd 0x17e41008a1d11c6 0x25ea100c8430cca 0x80642182010c36) (w 0x22c2471c0f71801 0x1fbc22980f7068a 0x260a50ec40908be 0x28742688b7d1676)))) (q (q (q (w 0x117c204807707ce 0x2cee00480f0943b 0x1a9c5f1c9fb1035 0x1e32611c7891803) (w 0x3ba2617c10b0206 0x2a34425801b01ca 0x6e230866b1b4e 0x23a2546c4e70a45)) (q (w 0x33cc3de4c318946 0x31363888928986f 0x1184231810d1069 0x125447f410d907a) (w 0x6343f98bd291ff 0x115423f85f6831b 0x17da06ac0d101aa 0x10bc23d880901b6))) (q (q (w 0x14c420480d5085a 0x36e446850681ab 0x13c409189cd0909 0x102421484251b0a) (w 0x35600580d48247 0x5c2212c35d1979 0xcf421780371a26 0x1fc406a84250f1a)) (q (w 0x15e40b840d58812 0x361421583b30a96 0x14c420480d51372 0x2d0a06ac40919ca) (w 0x1c5450a80771542 0x17ec204881b0f3a 0x5c606a845d106e 0xa341c989791371))))))) (q (q (q (q (q (q (w 0x15bc3818a110cf2 0x1b403385b50cde 0x1c543c283750ba2 0x14d420b879d0f36) (w 0x6741a280c707ce 0x48c2a585991a26 0x404204845b06ae 0x1e3422e883709f2)) (q (w 0x14c406a8dd7164e 0x31e30181710af2 0x35662b8d2506c5 0x19d2091c10908b5) (w 0x20da0b8c06d00ce 0x10a624384259c76 0x63a23fc10908a9 0xf1c3de845900e6))) (q (q (w 0x11fc20789b91762 0xe9c1e484290a1a 0x143607b81628853 0x2ec41e687bd18f2) (w 0xf2428a84ad1372 0x1a9c0248833074e 0x10a441a85fb0f3e 0x10a44e388368853)) (q (w 0x121c2fd879d1202 0xd3c1a48b868853 0x1fce46188b48a2b 0x197a404c40908a5) (w 0x20dc28983c908f6 0x230c68b89b89187 0x230e41b8513074e 0x1fce1e583c70fe5)))) (q (q (q (w 0x230c27e83a707e5 0x117c40449798712 0x14b423a83749013 0xc2441c883b12b2) (w 0x25fc5f181d31d12 0x1d643a687510d4e 0xf1c40488350a0e 0xf644bc89b9099a)) (q (w 0x18a41d383c9090e 0x210410088c309fa 0x30043ac43098852 0x167c19a49798a0e) (w 0x177429687030c62 0x19c03684750cde 0x1d3c45d8a3506de 0x22dc5b0875112fe))) (q (q (w 0x256419ac5070e9a 0x25e40e989cd9076 0x13f421a8465082e 0x10a442082011186) (w 0x1bc2508c3d9090e 0xe9c4bc8a11038e 0x230c1ec848709fa 0xc2421488410c0a)) (q (w 0x181644f891c8613 0x58a378c59b1251 0xf34267897982ce 0x3dc1d383f304ee) (w 0x13f431483c91516 0x121c28387590d4e 0x210410088c307b2 0x349c4e642778852))))) (q (q (q (q (w 0xfcc1c484cd082e 0xc2413b881b057a 0x18a41d3848707b2 0x210410088c309fa) (w 0x202426642778852 0xe9c1f98c290712 0x80431488c309fa 0x20d421488410792)) (q (w 0x99c621427784ee 0x1bc42ed802706fa 0x330c5de8c49191a 0x1e6c456895f0f0a) (w 0x14b42cd87950f26 0xbc42098cd08613 0x116a1e6c4a30793 0x296a156c5f5055a))) (q (q (w 0x59c0c04327864e 0x149c13b85228303 0x104e1ae845684ef 0x10a614581030565) (w 0x11541a284d11305 0x27643c044cd88ae 0x25da378c9570b36 0x34418f48c381d6)) (q (w 0x25de4048cf90fde 0x2fa4e6c0111675 0x26c06049d99852 0x296e311865e9423) (w 0x2a8633185b518f5 0x7ba593c33d1791 0x31a46bb856b16d6 0x2cee6e889cd0b8e)))) (q (q (q (w 0x2cec0b3813702bd 0x2f245e180f708b6 0x2d7c5df8e2d064a 0x17442ec859904b6) (w 0x1dc40d86630b6a 0x31ac48887bd00c6 0x1fc441e83e71aea 0x13e42438409086a)) (q (w 0x1c5430e839306fe 0x1e6c3c2879d1202 0x80442088430c06 0x210c5a78667106e) (w 0x95c356413789f2 0x17442cd8839018e 0x198431285b51d1e 0x1e6c3c287f10cbe))) (q (q (w 0x23c03b881b00c6 0xf9c48880730f7a 0x1f54204860309f2 0x20dc3368137093a) (w 0x4de42081370c52 0x331c21680d109b5 0x102422e890919ea 0x331c4bb8c1689b7)) (q (w 0x4da356c40908be 0x121c27c86ad09b6 0x5b429041378fe2 0x2dae0838d069677) (w 0x13e43568d631081 0x19b25d8c7f1090e 0x31c432d8c450c52 0x2ec422d834507a2)))))) (q (q (q (q (q (w 0x20f441b8c6b08de 0x1c540948409082e 0x1ab442085fb0f3a 0xee43f8848709f2) (w 0x2efe09b8b011372 0x151c53080f71ce5 0x26e45df845d1212 0x1a9c09b84091602)) (q (w 0x1ab442085fb0f3e 0x29863f8848709f2 0x126424587b518d5 0x26e442188370772) (w 0x2984311861d09b6 0x1ab44208435107a 0x4dc3f8848709f2 0x298621a87b489b7))) (q (q (w 0x8e405f81530189 0x16640928b5f060e 0xfcc2e8825b090a 0xee41e28de11372) (w 0x24443de806314c2 0x1e141f38c6b1aea 0x1e743cd861d1202 0x123424d86031086)) (q (w 0x102441e8837093a 0x121c27c86ad1082 0x136c3ea81370fe2 0x10245d88908824b) (w 0x198a092c12508ba 0x22ec51341378892 0xec419f4153915a 0x166c6604035806a)))) (q (q (q (w 0xcfe45688fd0656 0x174c12583dd1239 0x12361358aad117e 0x136e33185ef055d) (w 0x16121d1c3bb0745 0x6dc2b985750a62 0xdcc2e6834503b6 0x173603b81d3117e)) (q (w 0x34ac0ed85b51bc5 0x1114088490984d6 0x10ec2f18bb4944f 0x29864af88b70882) (w 0x2ec633883cf184d 0xa0c15082ab0cfd 0x229414c8c548cff 0x17b400585310902))) (q (q (w 0x37606e8411081a 0xadc1e881030ce1 0xa0c00885710ade 0xa746be44818a62) (w 0x19fc07380d1114a 0x17dc16b82d50902 0x376141853101ba 0x20b216bc2f10fb1)) (q (w 0x120643187e71862 0x8ec15280e71af9 0x73410b81a70a9a 0x37400b82830a62) (w 0xa0c06882b68cff 0x8ec152467f8cfe 0x270a5dfc1a70a9a 0x19fc5df821701fe))))) (q (q (q (q (w 0xa0c298801701ba 0x3760248858802f 0xa942d982fb042d 0x15346be833b177e) (w 0x73c18f81ab0a9e 0x15bc2b68add02fa 0x5f600b82830a62 0x170406f898f15e9)) (q (w 0x14c46b98cdd0c3a 0x153206fc17d0506 0xe0c2d9898b1ace 0x14c44e985f7082a) (w 0x37e06f80170506 0x14c40d38d7d177d 0x37e06f867f8506 0x7342e18a651385))) (q (q (w 0x5f4141853101be 0x2a2418e40df8026 0x6ac067417d8a9e 0xada0bec17d0b87) (w 0x73c2b88a6580ba 0x5c141853102fa 0x5f206fc0df189e 0x2f620bec531002e)) (q (w 0x4c0be4add80ee 0x2bd61ae8e1c82fb 0xa942a682fb0b65 0xc7401c8bcd0676) (w 0x6ac14f4bbf8a62 0x19fc10b8bbf0a9e 0xa0c2b88be7039a 0x37c57a817d002e)))) (q (q (q (w 0x19042d94bbf8a62 0xa94007840f0bee 0x153c2a68d7d0676 0xa0c33f831f0356) (w 0x14c457a817d002e 0x5e06f8bbf06ae 0x340bd8a5119fd 0x37c57a817d002e)) (q (w 0x103c4de400d8a62 0x3c19d8caa802f 0x40c15b40df8356 0x15941418bde82f7) (w 0x120444d417d801a 0x16ce69185508903 0x25ba320cbb31059 0x26f603b867f93d2))) (q (q (w 0x1b545178403087d 0xf8c1ee87030e12 0x381c4f88027072a 0x1e7436888b70e2a) (w 0x2b74301879f0f26 0x217c1a2839584d6 0x14d440f886310ae 0x5f400685790aee)) (q (w 0x1245d088208e07 0x21c4034848093d3 0xe42a8859913d2 0x190201cc1ab01d2) (w 0xa9416e848193d2 0x4c18f81ab0072 0xc0c2d9403980ba 0x3fc01c45b38532)))))))) (q (q (q (q (q (q (w 0x15e42bb82830a62 0xadc381817d001a 0xe600685650506 0x1740bec0ff063d) (w 0x1c0e14181ab056e 0x10cc0b0816b08d1 0x1ce42d98647024e 0x20c07f831f067a)) (q (w 0xdfc1c483d304b2 0xa6416c805d0ce2 0x83c15782b70536 0x15e42bb82830a62) (w 0x4c2b280390ac2 0x1ce40be4083801a 0xa6c02e867106fe 0xe414182af056e))) (q (q (w 0x4c041898f0aca 0xa0c55c4083801a 0x1594301879f0d4e 0x1594381417d801a) (w 0xdc214cc00d0026 0xa6415280ef1bba 0x20c0be882d00ee 0xe42bc85770506)) (q (w 0xecc0074083801a 0x5f659381f708f6 0x17dc0be817b063d 0xd741ab8409186a) (w 0x14c42b280390106 0xe600680130506 0x102401c81030425 0x18fc1d98d228107)))) (q (q (q (w 0x2c9c0d581f7054a 0x5f60858bda82f7 0xa7a0bdc0ef02f5 0x17dc0be817b0106) (w 0x20e14185310812 0x5ee0d383010549 0x4c14189c3042d 0x84e71387aa82fb)) (q (w 0x1f9c55689751549 0x389c109882d1136 0x144c28b8213818a 0x147410942998cda) (w 0x19b414c8b470a32 0x16fc27d8661036e 0x1fc2a88d85056e 0x8ec17f822f0472))) (q (q (w 0x69c0bd82a505ba 0x356c3c7848302fa 0x342bc85770506 0x1a2407380110016) (w 0x2c3c0b7417b8a62 0x5ea109c2d5042e 0x18946ce417b81fe 0x15d43118d94845f)) (q (w 0x1d240fb831d039e 0x69c15282ff0476 0xe400982830a62 0x4c117423982f6) (w 0x14c414185f70072 0xb542e182a48533 0xa642b181cf02de 0x5ec01c800d0472))))) (q (q (q (q (w 0x8e629882830bee 0xe40098ac102dd 0x1cb410982a082df 0xa0c29885f70472) (w 0x27ea109c0390026 0x1f9c55286f90d42 0xa0c30f82a505f2 0x15dc2bc882d04d6)) (q (w 0x15244d74239801a 0x14c443882391136 0x20c01c800d0aee 0x20ba11cc16f02f6) (w 0xf74494429993f6 0x9745f7429b894e 0xa6c5528b9304ca 0x1e6c3c2879f0dfe))) (q (q (w 0x99c5f7425d8c06 0x2a945c9826584c6 0x18cc238825d0fa6 0x13f414c8639172e) (w 0x16641d9843308d2 0xa942a882dd05f2 0xe4c16184170a62 0x1e7c35386ff066e)) (q (w 0x430187951176 0xa664eb882084bb 0x18c15b81b704ba 0x15e40d583b5007a) (w 0x1e7c36880830aee 0xa4419081f70c06 0x4c109817b0506 0x20e00683370a62)))) (q (q (q (w 0xa4212ec1a71ac1 0x18c0c7429b8506 0xed411c803d0106 0xc840d581f7161a) (w 0xa0c109816f0536 0xcdc12e817b0026 0xa6c1c040838a62 0x5ec009808301de)) (q (w 0x16fc3bb80148107 0x16a417d816e831f 0x6ac0fb8739054a 0x20c14d80cf01de) (w 0x20e0bd82830a62 0x10445638da308d5 0x9ac141871882df 0x5ee2fd879f0da2))) (q (q (w 0x2d7415241f781fe 0xa0c14880cf0356 0x7dc2fd879f0dfe 0xbe417f817c83ef) (w 0x5ba11cc2a50427 0xe400685770206 0x1394336416f8106 0xadc2b188eb0cba)) (q (w 0x15dc141817d0c4a 0x128c668429b801a 0x15e416e82130fa6 0x69c14d42d5801a) (w 0x20bc14182d5054a 0x3402485791042 0x17ec3ca88fd0212 0x15e402481f71042)))))) (q (q (q (q (w 0x2f1440f41f7801a 0x3dc00685790106 0x1f640c182388537 0x1bfc3688aa51c0e) (w 0x9ac14d85fb0f3e 0xa0c0fb881f10ca 0x7de00685790106 0x8e625182f119a1)) (q (w 0x8e43e98bdb1939 0x20bc2fd879511fa 0x20c141817b103e 0x5ee0fb800d0af2) (w 0x207c02481091041 0x15e40bd80f7178a 0x2fd20bdc083001a 0x7de1418183053a))) (q (q (w 0x38e07180e9019d 0x3840d385ed1d09 0xa0c109811b054a 0x2e9424042138026) (w 0x20c0b7821310c6 0x15dc0bd85791136 0x15dc30f416f801a 0xb743204213801a)) (q (w 0xa0c0b78213054a 0x342bb817b0af2 0xa0c3ae82a482df 0x5ec2bc882d00ee) (w 0x5bc07b800d0aee 0x84c0d58ddc8427 0x342bb817b02de 0x166401a855082df)))) (q (q (w 0x13c02a85d3017a 0x21f407185b502da 0xf9c0c187e70aea 0x2a943e581b707b2) (w 0x97c55689091c0e 0x297438987850dfa 0x3dc08886a30d4a 0x20b403b826b0a62)) (w 0xab 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(3,1860047126156468231),(6,127558852845749),(7,119860593524869),(9,163),(10,119860593524871),(11,1139534965237276850),(12,119860593524883),(13,76473745596118427185619124),(18,10773348923201055662093),(20,7674638256168252850309),(25,98967322140813),(26,14228693133),(28,127008962568373),(29,1121514519010779269),(36,8120885333),(38,62870636630570120693031052),(40,1044962122310688903),(42,337598494089145990862893785288244965908600),(45,762603102947862041928107343876),(50,153937466695687),(52,16979255381),(53,1842020079101992969),(55,881516675039932465394288345092),(58,3579082725450399948817),(64,11275468937),(65,127008962683061),(67,9887945740058032709636),(75,1067447680156934276),(76,122056529330191),(85,1013423727357198486),(91,139103724535895),(92,1387199954762039349),(99,69823915659921623767523380),(102,1531274456545288211),(103,9798992004),(106,8486502193434690511054),(107,828756900778885270),(108,6936696433976968110220),(109,53332488618006),(110,1008922872884494423),(111,76473007717344430653874309),(113,99516339626118),(122,9150657044280147460294),(134,9187491977932607660084),(139,999919524538196118),(140,981897982156013608),(144,9224371956933029240979),(145,122060220809414),(146,968391029953372212),(151,15054128489496455135261),(155,1126030763290714311),(158,1135028614817218715),(167,8228238752157111845004),(169,15385147566807593812028),(170,1153060606586691772),(173,68007870329103000978653317),(183,1135034115059785876),(184,26642366473),(185,20670013493),(186,9445746396616225054880),(187,111225750629473961313173532),(188,876630),(189,1135034115059785849),(190,1040433780652081302),(191,1032519373351505834279147438133),(192,8191322737215798485137),(195,2150185509078721687464053985058853),(198,3984951637362918891525),(199,72241841135666774467297415),(200,1878060425019826181),(201,10773132750418941878276),(202,10773348923201055662084),(203,10773348927599370608644),(212,8707908163811694452869),(214,810742502202318980),(215,1121523314164293729),(216,1026915284316102788),(217,92367299018792),(218,1026919682631049348),(221,446499648925451108525249122385554298781704),(222,69521425950599287017750662),(223,32040297639339025064321033),(232,1035923583082487942),(234,1927609366165815349),(239,136901815607429),(240,1121521665768611924),(241,9261337508720391168169),(242,162196755726342),(248,1121523312151003272),(249,70124486700667224611496072),(251,89467189116013653673713672),(252,762601289891174015509872132102),(253,76473782494107422701142173),(254,9445872513346562334882),(255,136904768684201),(256,136901278269492),(257,1806001728584532012),(259,563016479579537437),(260,138551150149788),(261,13171439194921415016454),(262,136904835866839),(264,169337475604533),(266,9187491977934352736390),(267,102266259734690),(270,169328347848749),(273,125906699329705),(276,8121065517),(279,75868618594502413506625698),(298,140752388284566),(299,16040902799),(302,8449626711987857039533),(304,108209708004950944006864902),(306,58278344605745),(310,178671847522308),(314,14020088513048997437500),(315,77379554490087313092378676),(316,1026939476591943827),(320,12148064406),(322,84628718344001738762240006),(328,15503605895),(332,10921436354321060249608),(335,118207298977924),(342,999917328065257639),(355,762603104460648186056806875159),(358,196819762864198),(359,155039394127890),(361,307042076882518952194490089516),(363,954848891298807869),(364,14966907031),(368,1139536064345866327),(374,139103723774005),(379,1711436584051908637),(382,1139514621251829917),(388,933444572464213354355070992436),(389,4612235516959581970482),(391,140754200363189),(399,896305396087570564),(401,114860570999345522087223366),(403,1531277205324841037),(410,2535556245424397309753708113346600),(415,229256563826773),(416,76473819383094722090934476),(417,92370050818182),(422,6308945927),(431,126458200178887),(432,463924094242054166),(433,126457663250566),(434,1035947224662728838),(440,97866601537544),(444,224306815295565),(445,16711950551),(446,1837526928123871308),(448,923326993851793540),(450,131407076188334),(451,8302007728900404797575),(453,4026925097),(454,8302021240249378291847),(455,126451018555440),(456,65894242622850078675615876),(458,36573917203493956090380329),(463,123324010841229073163264048),(465,13209409044479287631951),(470,8560329705974331154566),(481,202317387915335),(484,563016480049504285),(486,68727597604893),(490,1076479072627450006),(491,999917328669081750),(498,1657385142790660173),(506,9445872500154973249752),(507,139104932700348),(508,14021128846212858519629),(521,8523368657784918950023),(522,981902380739747986),(527,940872212773703600151911235644),(529,60478508810281),(530,1008905280698417204),(532,118209849376915),(539,31133418915285803584520215),(546,11275468809),(552,563016480049299507),(569,186923352809557),(570,15237474529527617355785),(571,193529013477473),(574,986407079945396372),(575,122060287959250),(582,500950148459309269538111541888698710065193),(591,1711554783766814797),(592,92915846799445),(595,262472305979671137239970709532),(614,65289927304980062171430920),(615,1135030266232430748),(620,31133455853815995061370920),(621,130856783380646),(640,77380587534781988810170577),(646,122056529264663),(650,32040334654437557770166290),(663,1711436585125773371),(665,15436906723),(671,13135342843908778795013),(674,633901773269419512416526049468),(675,1013431976379195590),(692,67707446749699107198189704),(707,6510313480),(709,12545173129390964834357),(710,4058770141607283441705),(712,126457663250575),(713,32039854985043497118474284),(714,8486502186286723629206),(715,1711436585126060123),(718,1603336999258398788),(722,55528894308381),(727,138554371768524),(728,130307430383788),(734,1648378493358686254),(739,131407076245678),(742,812178135432517987165048176681),(746,1387137825644027909),(747,1445715960773869616),(756,1896082519909613618),(770,465523892308116344900996899985041612193836),(771,186923755413586),(776,968389381894119521),(781,16980582615),(790,563017581507354677),(797,6510133289),(798,5369282568),(801,573457),(802,66498779238544706290983045),(808,810730955048255540),(810,12101501013750364815428),(823,213856219611140),(824,117661570228358),(825,216055242866692),(826,218254266122244),(827,68725651447861),(828,99143871148965503710101574),(829,222652312633348),(830,224851335888900),(831,32988100476936),(832,180333128196166),(833,23624130657),(834,562996686222671901),(835,176478864670768),(836,137454121820307),(837,563016480049299509),(838,3984960646214528458837),(839,3318029),(840,111229735725244657940938832),(841,3547409),(842,1751958533056086060),(843,1121523316176986153),(845,387322213545590788),(848,3449113),(850,3514649),(851,3547417),(852,130856783233174),(853,3318043),(854,9187478468785342161058),(855,3514653),(856,3547421),(858,3219749),(859,3252517),(860,208915598770235),(861,3350821),(863,114859317102700197466578997),(864,77380587498685011130130440),(866,3350823),(867,463918593931976726),(869,136904701436071),(870,1914085373479559176),(871,3984951637365066612804),(872,3547433),(873,8486515681690362552470),(874,1751958535203831884),(875,1783483730447679532),(876,1769972933713313868),(877,1819512527466643500),(878,1842030525603495980),(879,307041169819187842248950251548),(880,16980386007),(882,14295474323),(883,1031448572636012581),(886,138548599619708),(888,563006585048694801),(889,1040453574143393927),(895,3547457),(896,3187055),(898,3252549),(899,3318085),(904,3023177),(905,3481929),(906,3514697),(909,968375086901174407),(910,1783483732595425356),(911,1540298698364862486),(912,756685010740740136),(913,1026900988382969956),(915,154493330309161),(916,1711436586065633372),(920,8117553784115428565140),(922,3449175),(928,1139529467276009619),(929,186923755429973),(931,8449568153646822473861),(933,4612122918172804685860),(938,66526963794000),(939,1134987379439861884),(941,963850593599782998),(943,563005485268828245),(944,3449189),(945,3481957),(948,1711436586065633340),(950,3481959),(951,12349415559),(953,2515281262251871051044695214489628),(954,1121523316177797284),(956,1044961022799651021),(957,1139533859148005463),(958,454917444138868777),(962,3481969),(963,1121523316177961144),(965,202317387923473),(966,810728206269186100),(968,127005942448278),(971,563017031751532604),(972,1139534415682822360),(976,169331434889252),(977,126039962567322489535766569),(978,554002134573219925),(980,127558852845743),(981,8120664112),(986,3911137635074820390988),(988,138548934582325),(991,136904567357609),(999,1139534415213011092),(1000,762603102947862041928107630598),(1003,1117012568181407864),(1010,881501563282706316697627066372),(1013,16913375373),(1015,1121518367436087446),(1017,9445732883618252595407),(1018,68726255165481),(1019,136349106503689),(1020,1139547610493411541),(1021,9445872495206566863053),(1023,1040449722765156487),(1025,1130504673687732372),(1027,16845684886),(1028,1121518367436087494),(1029,15053020599040051159118),(1030,136904768757975),(1031,14020088505353087189077),(1032,1612345295675744303),(1033,9335079445721628975314),(1035,1139547609687826594),(1038,1445724206037172277),(1045,1878056575655444533),(1048,562996686222655517),(1055,1531292599561445461),(1058,1044962122311188649),(1059,140754468700333),(1060,1878047778421514269),(1061,9445872513349314060436),(1062,8389361709),(1063,66524480446514),(1064,8120680508),(1065,1116972980930379896),(1066,17181712563),(1072,66526225334325),(1079,140754468782254),(1085,15054128499942419603550),(1089,563005485268566045),(1090,1333121018059104264),(1094,2891798),(1098,1697925787183595597),(1100,13135667103081949831245),(1102,1540287703718486098),(1103,12618036870511105556559),(1104,626473226892776360600414953525),(1105,70126147164368727669645445),(1106,12349513878),(1107,9150598490336890331256),(1108,1540282755446382614),(1109,8302025743299115630788),(1110,3416421),(1111,196270073970736),(1112,43985162911752),(1113,423386198426435592),(1114,972895731106570438),(1115,3383639),(1116,4612149944719713550404),(1117,3416445),(1118,4612172460519632535612),(1119,180325276221481),(1120,1071984270166614182),(1121,7859123709654858776628),(1122,2810137),(1123,6308945939),(1124,1013422079700344982),(1125,7969961802832651796612),(1126,623988277361513036796581281932),(1127,1130524467246309524),(1128,1585335794821365837),(1129,25569353825),(1130,186923151450197),(1131,6936791011218812985484),(1132,991249),(1133,169328347856925),(1134,169330361147421),(1135,37388999907751830774237726857619374213),(1136,139104932954332),(1137,83018497163272),(1138,1612349146651205702),(1139,463921344993206294),(1140,563009333223563293),(1142,1139534415614607388),(1143,23019135068),(1144,188571949088836),(1145,139104932921560),(1146,4612235508163488948260),(1147,118761685926038),(1148,139104932823228),(1149,1603468391099310116),(1150,3416405),(1151,563003286044205141),(1152,3514721),(1153,436900846270644272),(1154,1445688469291941924),(1155,3121493),(1156,911213337948105049311302459400),(1157,139104932954300),(1158,1139534415213011140),(1159,126039851868826056583192644),(1160,13909844948905871671304),(1161,6778789929),(1162,1126026365579296922),(1163,21475328017),(1164,3023207),(1165,226505905651792),(1166,32039854985043497118449708),(1167,101167016517767),(1168,846777897163399315),(1169,959370087072440467),(1170,1711436586065690677),(1171,3088693),(1172,202317387923497),(1173,228704928890960),(1174,12550717590),(1175,9445872513899069612189),(1176,999912927468372113),(1177,12349513751),(1178,103366442524820),(1179,3416373),(1180,32988906012694),(1181,187470759501860),(1182,3136315825087020679204),(1183,14966071337),(1184,7637744768020833730696),(1185,113260906021007),(1186,436896997912920086),(1187,55529364168745),(1188,436899747094724676),(1189,990909029164671124),(1190,3514709),(1191,109413353570439),(1192,1044936279962443912),(1193,1711436584656011315),(1194,3449209),(1195,202318528946193),(1196,1035926876180766772),(1197,8120680496),(1198,208915598762037),(1199,3383655),(1200,999917328065298598),(1201,53332488617992),(1202,186922681532467),(1203,139103322153148),(1204,10478313637150787346444),(1205,136904298897592),(1206,99140329878559292205432884),(1207,21475328041),(1208,53198639728292136364343429),(1209,1711489362825265212),(1211,75263823593770421912248452),(1212,999885439006548110),(1213,1139528367697461300),(1214,175925887311889),(1215,3449161),(1216,2892105),(1217,436900846270726152),(1218,140754468847838),(1219,32039670540121858879045636),(1220,262474420308376188456381071364),(1221,9298203974172413624516),(1222,76171071437359852419358856),(1223,1139514621721690274),(1224,3449129),(1225,68726255525973),(1226,1013423726350483601),(1227,12349259923),(1228,4612235510914550038588),(1229,4612235510914415722556),(1230,76170886956420413016080517),(1231,114861087508179586625536036),(1232,101167217803412),(1233,187472101801992),(1234,810746348211044404),(1235,139102919516317),(1236,1121514519011033236),(1237,846821113092151425007304196118),(1238,13135613134653413302340),(1239,9335083949870810767524),(1240,950360688592978068),(1241,137454121795771),(1242,3121495),(1243,1333121018595975206),(1244,981897982156111924),(1245,3579091739247999860806),(1246,4026867734),(1247,12545173132139743846429),(1248,16711590038),(1250,23623114846),(1251,23623114844),(1252,815247201609728157),(1253,25569271900),(1254,98966516703367),(1255,1121520017039098013),(1256,2433032),(1257,138000387637410),(1258,563017030878797872),(1260,554658800159247563837660037256),(1261,3221561382),(1262,28186214448),(1263,436900846270726185),(1264,208915598884909),(1265,1711436586065240109),(1266,14020088513050339409969),(1267,995412629462950021),(1269,1603340847884836949),(1270,120411020517526),(1271,101167016493177),(1272,180325276237865),(1273,186923755470933),(1274,563005484933226578),(1275,1117016417612955768),(1276,14021056788618216644668),(1277,2293801),(1278,1603350193733673028),(1279,67101803230257777208434838),(1280,180324605132841),(1281,1026919676791791668),(1282,8117526762517664342163),(1283,8523409190731657134287),(1284,9335097462319832473764),(1285,53332622753860),(1286,436899746759098436),(1287,103366442524836),(1288,7674638256168252833927),(1289,180326417088520),(1290,180326417088553),(1291,3547445),(1292,567044850418962585529831628948),(1293,136901345706132),(1294,1121514519010222121),(1295,6641584539998488272936),(1296,180326417088580),(1297,68725986992181),(1298,10134429737),(1299,153942903357462),(1300,851279847053607069),(1301,71335183677961894102368397),(1302,1711436584052219964),(1303,224855966539780),(1304,495455339148984400),(1305,486442092244631600),(1306,436899746759098376),(1307,53332488536072),(1308,53332488536105),(1309,180875367694404),(1310,102767254987942251570307154),(1311,1477236208819634246),(1312,53332488536132),(1313,1157562008733712484),(1314,1126003273486450845),(1315,120960977617053),(1316,53332018757661),(1317,32988905897992),(1318,50583239688200),(1319,1711436585125765173),(1321,12545173125541533229092),(1322,136901815607460),(1323,11275468921),(1324,7674638254518985392264),(1325,17181688027),(1326,3481897),(1327,216195324518252552),(1328,124832438024648248009474088),(1329,1265559329550417942),(1330,109413353701511),(1331,238047824592932),(1332,16711589911),(1333,18792521909),(1334,24696938593),(1335,2629640),(1336,8523427187534893187208),(1337,50583239802902),(1338,1387164214124494853),(1339,1949915),(1340,4026925078),(1341,17181941998),(1342,76171514145718918536790185),(1343,136904298922165),(1344,136904768684213),(1345,216195324652470280),(1346,1013431976379195542),(1347,8117414164280441471121),(1348,8560320698775009263749),(1349,18790817814),(1350,9445746396616225120416),(1351,29139474292744),(1352,68010121088617062100770900),(1353,972895731307806868),(1354,62870636653085369849487502),(1355,1878069769794920477),(1356,1878069770264739893),(1357,1589839394113028149),(1358,4612122911575734919197),(1359,139104864895072),(1360,1126021960754364496),(1361,8449599696438547423365),(1362,175930249445405),(1363,98966516506685),(1364,562997787881807901),(1365,1121523864994226360),(1366,162730942472230),(1367,1612349146651058246),(1368,15237506057473788264470),(1369,1531292598621872157),(1370,1153058408905744568),(1371,180324604715016),(1373,1531292598487629853),(1374,1044962122512515238),(1375,1121523316177813670),(1377,3121509),(1378,1441210158901837868),(1379,118761685827731),(1380,423388948346871830),(1381,17181917409),(1382,1062975421307985957),(1383,37480611550193828399554588),(1384,1387262627998507037),(1385,7342632901535245418628),(1386,3984951637364395507720),(1387,1013430327178879126),(1388,1612345297018077222),(1389,1035947775090065607),(1390,66525151658025),(1391,1026920227353051177),(1392,1612356293946564678),(1393,1477236208819552264),(1394,9445746394417134698656),(1395,1071983720075149383),(1396,576949881743031782161312530582),(1397,77379554463065167384281233),(1398,59378191638545),(1399,127005942497455),(1400,544992186069606422),(1401,9445872500154771898583),(1402,1044962122311327879),(1403,140754468569184),(1404,23689764886),(1405,24763727889),(1406,70126147105802138955186309),(1407,1139537714419056815),(1408,14698586269),(1409,8560320698775747829966),(1410,1612349146651090982),(1411,67101729398244386383511697),(1412,1711436586065502237),(1413,1135011021691650204),(1415,131403989008559),(1416,633901773084934034738583503005),(1417,1612349146651205670),(1418,136904298897589),(1419,1044962122311327951),(1420,62267022343054938212581510),(1421,66497856797758229383905413),(1422,1612345298226036774),(1423,13134644798061365723197),(1424,97318457376933),(1425,9445872480361213501602),(1426,62870636653088117823225992),(1427,8449599695888791535749),(1428,16711590023),(1429,8302025728451950051468),(1430,309517049787042102961060036652),(1431,633901773269419509667948331221),(1432,1130533264211607716),(1433,1135032458745126981),(1434,1139547610023633080),(1435,77380587534779240031101138),(1436,8744747577974843482260),(1437,68010268698602297355378833),(1438,846777897163571333),(1439,563016480787832917),(1440,567040919343837847599174451333),(1441,180326417072136),(1442,68725986926652),(1444,1589824000480419869),(1445,1878047778421571637),(1446,140754200232117),(1447,17181941982),(1448,9335047913926496157736),(1449,119697677108564914904727598),(1450,1837526928593731665),(1451,64079746868077093224218708),(1452,9298113831801591341097),(1453,1121527164670107877),(1454,21476384809),(1455,139104060407996),(1456,188023401275411),(1457,3023129),(1458,118209647976595),(1459,66523675041830),(1460,544961945942654984),(1461,999917328870793351),(1462,1121515066820100192),(1463,130307430523052),(1464,9150589481488167305336),(1465,5192923325414011220623765154676916),(1466,999887088273989767),(1467,103366241058964),(1468,1585335794821365789),(1469,8117540287063797440669),(1470,436900846270488598),(1471,13577258545797690425381),(1472,972894631259168916),(1473,66527232270377),(1474,29058629680),(1475,32039855016569794759639046),(1476,1477236208819634217),(1477,4464562473632761446429),(1478,8449622214436684669076),(1479,193522435891277),(1480,563017580701925422),(1482,1585335794821406800),(1484,208915598762076),(1485,1585326998728441905),(1486,1711436584052031547),(1487,3547177),(1488,991273),(1489,1441220604396478512),(1491,74961592143371466978656376),(1492,991240),(1493,1711543788650594349),(1494,208915598639163),(1495,9445872503453708992669),(1496,137453316399238),(1497,491561),(1498,108209708004949294739423255),(1499,693276648355415132653111025672),(1500,3088665),(1501,111229698818230316463652944),(1502,1603340847884836932),(1504,123709958054101),(1505,991254),(1507,1612345298225651719),(1508,990910129817288852),(1509,180333263233032),(1510,108312969494662),(1511,1026940575633997924),(1512,1135044561695670494),(1513,1333121018260430853),(1514,76170185763930494244798588),(1515,26391030824968),(1517,127005539614855),(1518,8117535783463230546077),(1519,14429864102),(1520,16779256033),(1522,1531279404347858985),(1524,1139528365549494324),(1525,981902380337037398),(1526,1135043461512954078),(1527,477416199010238508),(1528,15973769438),(1529,999917329072046230),(1531,53332622835720),(1532,1612356293946564646),(1533,4161241110),(1534,9335169515514481582200),(1535,29058473989),(1537,180326685523973),(1538,4612140935871996657717),(1539,999917878961037335),(1540,8412688192243149996164),(1541,562996686692442141),(1542,139104932905134),(1543,136901344862245),(1544,16712057057),(1545,563005485268828220),(1546,8302034751047588880529),(1547,1121517267924459668),(1548,14429913266),(1549,14429913269),(1550,16711868597),(1551,101167216795656),(1552,1121513417351659653),(1553,202871976296500),(1554,16980582622),(1557,1585335794821480533),(1558,1585335794821480477),(1559,968372886065676340),(1561,1477234008789229576),(1562,7859209291242790887558),(1563,77379554463061317280759824),(1564,66498484090639526938181777),(1565,9335174022960722018466),(1566,64382089111547529435299997),(1567,6493974569610130817159),(1568,1585447395251576900),(1570,307041169708493863709275947036),(1571,123155436830816),(1572,1603350193599430733),(1573,972895731105652807),(1574,180876911181865),(1576,1540282205959020614),(1577,18791145541),(1580,1013402285939949584),(1582,3407993),(1583,262472608284899501991146864644),(1586,1121527164670107874),(1587,131407076188294),(1589,8120967262),(1590,12349390871),(1591,1139547610023649464),(1592,180326148710470),(1594,812186593374775202268337193009),(1595,175942530408493),(1596,18790662161),(1598,1035920279111000104),(1600,563005484463439932),(1601,14021128846212858413109),(1602,3579091739247999860758),(1603,131404995559591),(1604,93098061459254595981475844),(1605,69521204589670402033369222),(1606,196819494387791),(1608,37782916823603376103587876),(1609,1860043277261791270),(1610,9187550532977523703905),(1611,1121526065091354820),(1612,92369111253032),(1613,972895731307823254),(1614,6678478045741919027240),(1615,7859128219301800099880),(1616,1121523316177813639),(1617,1612349146651181143),(1618,1035929081311772840),(1619,12349259815),(1622,846783026873813153361980653572),(1625,1035925232349929606),(1626,77380587629359780612186300),(1627,126457864577158),(1628,22012280849),(1629,8449437547608159789189),(1630,972895731307823239),(1631,127005942497415),(1632,13135613063734913310788),(1634,1126026915805282482),(1635,990910679573217413),(1636,1531277205324726301),(1637,30528513261094473681936420),(1638,563016480653590596),(1639,1067452079008948356),(1641,9335178530960543547549),(1642,238048294379570),(1643,123709488275606),(1644,1715930838569099349),(1645,972895731106570390),(1646,139103389237426),(1647,1121520016703504534),(1648,972894631594926228),(1650,1040450275608510671),(1651,1612420065151172678),(1652,233650919079944),(1653,1153058409308528856),(1654,60479649595440),(1656,136904768757976),(1657,1153045214162190481),(1658,999917878962176135),(1659,999917878962151559),(1662,463918595878076424),(1664,972895731106242695),(1665,71637304344289428509073540),(1668,77379554490087315038904480),(1669,1130525566757953671),(1670,1153045214430625952),(1671,990910679572709523),(1673,1040457421158686884),(1674,1013430877135978650),(1675,17181581519),(1676,1387177408264028189),(1677,1116991674910032022),(1678,563005485268828196),(1680,24696963089),(1681,138554371571901),(1684,2695489),(1685,202317522141225),(1686,1711436585126035509),(1687,3911142141423495266380),(1689,69521425955105635693084806),(1690,1333157302144147464),(1692,14161330326),(1693,139104932790456),(1694,162730472669201),(1696,139104060448988),(1698,12683968553),(1699,1387209850366689333),(1702,175930249560117),(1703,981901280825409620),(1704,1153058409375604949),(1706,108209708004949294739423238),(1707,127008962560169),(1708,1121513417351659677),(1711,8560068465856640852101),(1712,8449626711987856973988),(1714,136904298913976),(1716,1540287703248683030),(1717,127005942497449),(1718,202326045106217),(1719,16980582495),(1722,111234163051921928396480529),(1724,193520556744781),(1725,202317522280496),(1728,136904768757944),(1729,19865591849),(1730,1031444175731146949),(1731,1531292599292977237),(1732,8560329705974331129990),(1733,12544240888116390019109),(1736,1139547610493493461),(1737,1130524467044843668),(1740,1157556511042060466),(1741,137454457438383),(1742,69823804902881143901438114),(1743,139104932970718),(1744,9335178530961348853917),(1745,1013428127752831126),(1746,202315508604967),(1747,1139534415213011077),(1748,1878060425019826217),(1750,169328817692725),(1751,14832050273),(1752,16980386014),(1753,1022438075987951764),(1754,193520556818509),(1755,1612345298226176079),(1758,1612345298024448007),(1759,136904701575337),(1760,130857387729065),(1761,8412679160296561352741),(1763,32038674249289998237229062),(1765,1008926177124515936),(1766,32039854985043494433767428),(1767,122060287959187),(1768,103915929854108),(1772,14610298741271156154444),(1774,136349576364152),(1775,8117526774614708363397),(1776,202316515500080),(1778,117661570228361),(1779,2072801),(1780,9187514498681872752846),(1781,4612176960270029504558),(1782,1612349146651090995),(1783,1616848897383784530),(1784,1477237308465479748),(1785,116561924366485),(1786,1657393389731881008),(1787,262470492037476325645896499244),(1788,76472675441733133644497041),(1789,563016480049553468),(1790,1076419691079778384),(1792,1711436585126027349),(1793,68727597342768),(1794,53332622671913),(1795,162730942472228),(1796,136351858450600),(1797,1860043276791988246),(1798,544992185599803414),(1799,4095641104608263618604),(1801,228701640138788),(1802,98964368785460),(1803,169331569106989),(1805,24696938537),(1807,169328347815977),(1808,7305658333200229924999),(1810,1842028325774876678),(1811,11275468849),(1812,140754200232105),(1814,180326282944580),(1815,563003285440184342),(1817,6936846556754924743105144284610582),(1818,1657462116724867120),(1820,7674566190327542120583),(1821,8120967260),(1823,1387176309222187044),(1826,756690507694317608),(1827,1603338098971279396),(1828,9445746397716005126301),(1829,17181941967),(1830,1603350193599184932),(1832,12349489175),(1833,12349489273),(1834,4612140935870520262664),(1835,4026671112),(1836,6494042131851214160008),(1837,3911142141423696592972),(1838,37782843005098585406218318),(1839,1013431426018943123),(1840,137453853335727),(1841,623991905946860888497117528197),(1842,1116993873798791288),(1843,16778911919),(1844,193520556679197),(1845,76170886956420412948971652),(1846,423386197755600918),(1847,5111783784385932226077834171941009),(1848,14161477798),(1851,233653603672112),(1852,9187519004480455909527),(1853,1126026365579296918),(1854,111225086546687307568218160),(1855,15384967396430998446085),(1856,491537),(1857,127005942423702),(1861,180877045629008),(1862,837764099563724943),(1863,837766848812695697),(1865,3726625153942196477988),(1866,1121523316176773159),(1867,1026906483658760233),(1868,131403988983958),(1869,238048294379556),(1870,837764099563708551),(1871,70126220951326327857029282),(1872,11207573545),(1873,71335183677961894102442152),(1875,9445872503451293073565),(1876,137998776008745),(1877,90712930852872),(1878,62870489056614781230874760),(1879,9445872513899338244253),(1880,1004415980292866088),(1881,53332622835753),(1884,136904701190294),(1885,56631359103017),(1886,139104931815465),(1887,76473782494107422634033309),(1888,2293777),(1889,136904701681871),(1890,335908),(1891,1351721),(1892,76473081337668845903954082),(1893,1842030525603520556),(1896,15235219606),(1897,8560329680132989329570),(1898,8560329682881768399010),(1901,93091199274966624147718150),(1902,77380587498748243787415740),(1903,6778429481),(1908,810733704968315012),(1910,16845553703),(1911,1477237308465381417),(1912,224868919074820),(1916,499957836982730796),(1917,1950091625946628101),(1918,193520556818511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15408a82830e4d 0x20b444d807702de 0x342bc857702f6 0xdc202ac0830072) (w 0x20b4141816f80ee 0x42400685770af2 0x15dc431806910e2 0x5ee02a8083001a)) (q (w 0x84e40f80691041 0x342bc8109144a 0x8e60bd80550106 0x97212fcba10425) (w 0x5f400c830102aa 0x11ac310850b09c6 0x104456385f708b6 0x5ec11c825f002e))) (q (q (w 0x15dc2bc80390106 0x14c41418055001a 0x37c5ed80ce82fb 0x8e412f801709ea) (w 0x342bc808302f6 0x5f4298828300aa 0x1164370846a802f 0x5ec11c825f002e)) (q (w 0x15e401c808300aa 0xada006c00d0aee 0x2afc68d401790aa 0xe66ab800d039e) (w 0xe202acd2b1045 0x1a1201cc0cf020a 0x36142a540839816 0x674496821682f7)))) (q (q (q (w 0x5f62bc8d130f52 0x342338d851a36 0x8e60e7835d00ba 0x73c11c8669002d) (w 0x33c01c805d0026 0x1dd46678c96802f 0x119475c8d850473 0xd74006801708d2)) (q (w 0x5e067803900ba 0x20cc42080491069 0x218c03488708073 0x1740e782b484bb) (w 0x97c11c82c084bf 0x18ec42c4239801a 0xf9c03a425f903e 0x206c41b87bd092a))) (q (q (w 0x97c1fe893d1086 0x21cc511886680eb 0x2fc03a8857106a 0x1534751827b0306) (w 0x319467886651b32 0x14c41608ceb0aee 0xe94192800d082a 0x8e415a83b1075e)) (q (w 0xd1400b8015039e 0x16402e805306ba 0x131c4e64075819e 0x8e62fa8b810856) (w 0x3403a8d85056e 0x17400b8015039e 0x67474f4075819e 0xadc1d782890a9a))))) (q (q (q (q (w 0x1d42bc853102fa 0x540e7801300ba 0x340c3ba4075819e 0x15dc2988d8502f6) (w 0xed41d88c9682f7 0xadc70482b482fb 0x12b425c811884bf 0x9141cc891c8537)) (q (w 0x2eb418d83170c72 0x3334421429d9756 0x189474f42d59072 0x15dc5ad42f98bd6) (w 0xd141b38bba85f7 0x14f42f1852b087e 0x22dc3ca88ad0a82 0xc763cd87850f26))) (q (q (w 0x1acc33784010c0d 0x2b1a190c06700da 0xdc638d81031632 0x155c41d85311211) (w 0xdd4695896d068a 0x9ac556807703a6 0x17342ab883a8733 0x1b9c41c43a58b6a)) (q (w 0x1acc38085bc8763 0x8844b74197832e 0xec42e9824b032e 0x1e1437f883b0a62) (w 0x1b447038aad0f36 0x2b8c41c826b0f3e 0xf741b9832d064a 0x180c3ce871506ea)))) (q (q (q (w 0x139426d419780ee 0x154c2cc85d30b6a 0x20dc0cb85550b06 0xdcc50a8839064a) (w 0x17e420b803915c6 0x1e7438a807703a6 0x2ab40db879b0f0a 0x1e7c3688e070306)) (q (w 0xe920cbc26b0c06 0xcb62e985db06ce 0x25821ccc5c90731 0xe646bd883709ce) (w 0x6dc0cb8345065a 0x1b4438a8785155a 0x180c3cf879d0f36 0x105c01c826b0582))) (q (q (w 0x198a0cbc5f903a6 0xcb630a85dd19ce 0x10721ccc52b15cd 0x12e43eb43a59276) (w 0x4740b043b1895a 0x21e1158086876b 0x2f02115c05d06c9 0x137c3cc436589ce)) (q (w 0x11c607688c2882b 0x32d223dc16b1329 0x3bc57e44818cd6 0xe36207838c8907) (w 0x1fca256c66b1095 0x12cc59744db89ea 0x7f633281fc8a27 0xb4a1ebc4fb07ad)))))) (q (q (q (q (q (w 0x3ac5a042d38b12 0x8be2f5822e8a93 0x2c1a041c2f50105 0xd1c4a2456382ce) (w 0x7ce4a881f28acb 0x2d4a23ac07708e9 0x2e6414e45899732 0x23341198150853b)) (q (w 0x2ce446640338066 0x2403a45b38fd6 0x14c46ab83ad0022 0x33a2dec38306fe) (w 0x47c08d85c3801e 0x187e1028b0a8b9b 0x188630b846f0c69 0x198a312c3f1179d))) (q (q (w 0x6f231fc20f0b8e 0x273a0dec0110206 0x33d2320c4bd08c6 0x394687464789ca) (w 0x139c6848ae48d0b 0x1a4000885c8dcf 0xb4e16985d08e03 0x1482381c1710dad)) (q (w 0x2a3238cc3ef09c6 0x34ca393c4c302d2 0x1cb62f6837f1a16 0xcf439ccdb30a9d) (w 0xbf466947498346 0x1dde57c89c68ebb 0x1e3e4178001103d 0x1e66124824d0abd)))) (q (q (q (w 0x16d42ae8eed0cc5 0x1fce024889a8abb 0x149a425c4db0a4d 0x35a21d3c523074e) (w 0x128242ac3fd11e2 0x219441784a1912e 0x118c71448c390e6 0x237a461c82f1186)) (q (w 0x230a46fc08901d6 0x261c30348c38cd2 0x230e1bd88c291d7 0xaca478cc4d1711) (w 0x1b4408880f71b06 0x22243a1872f0d4e 0x118443988c300ee 0xa0c15d846310ca))) (q (q (w 0x24cc67e492d8402 0xaec496800d1122 0xff446180770402 0x118c432846110e6) (w 0x35a44628a8a925b 0xef45c348c587fa 0x107444e89f108e6 0x1a8c47e88b70e26)) (q (w 0xd2c1fe869f0d3a 0xff451d8eee9267 0x3ec49981149277 0x225c44888c501f2) (w 0x118443988c300ee 0x28f2499c46310ca 0x2f5c34f818311fa 0x5a40194945822a))))) (q (q (q (q (w 0x2a3c0d687e9006e 0x1dd464b8183046e 0x107446a8325090e 0x24cc08a869f11fa) (w 0xff4461807703a6 0x24b4147846110e6 0x332a019c46310ca 0xcc4448b330316)) (q (w 0x21cc43283fd125a 0xce461846108c6 0x1df439785e514cd 0x23ea3bec18b17ca) (w 0x381c36488fd115a 0x60c6a28a0e91f7 0x80415d88fb125b 0x2224461826b0efa))) (q (q (w 0x60c07b8a5e91f7 0xaec50d88a51267 0x230a4a8c8c300ee 0x32fc3ab49619dbe) (w 0x254430980ef0b02 0x80415d828304f2 0x230c0e9826b12c2 0xcc47d88651112)) (q (w 0x23ee0198a7e8eaf 0x2b2a3dcc7b90715 0x9ac37686691d52 0x12f455149519186) (w 0x1d5c13589510f72 0x23ec42188c30066 0x8046078bd68067 0x1ee603b87b90716)))) (q (q (q (w 0x42466f85f517bd 0x230c13589db036e 0x15dc44e889091f7 0x17cc46a894502ee) (w 0x23f41fe826b02de 0x1e1434e88b70d3e 0x230c03b81150d46 0xcc43288fb10e6)) (q (w 0x1d5e094875709fa 0x1d5c3dcc26b0f71 0x5dc45447579186 0x23f445b878511aa) (w 0x1a7c34e86a30252 0x1d5c07b8a8b0f72 0xcc43288fb10e6 0xce27e88c304d6))) (q (q (w 0x12120bbce931279 0x3672242c11f0962 0xcc3f947579762 0x28bc5ff872e8f73) (w 0x188c08f89149153 0x188c279865e9187 0xff4195817691f7 0x5de41788890316)) (q (w 0x15dc48acebb1121 0x21fc41787f302ee 0x59c4b841778f72 0x18c038830d0f9a) (w 0x94c0db8a8303be 0x1bb4102820f049e 0xac465282af01ee 0x80414182bb105e))))))) (q (q (q (q (q (q (w 0x5dc417826b0aaa 0x1dc471424f8fe6 0x3459983e70562 0xaec141824f1122) (w 0x1ee443f81770402 0x22220bbc82f0fe6 0x6dc3668891157a 0x276c35183450696)) (q (w 0x5dc13581150c76 0x20bc03b87b910fe 0x376409741778942 0xffc2008b86849f) (w 0xaca250c4210836 0x60c64847b98506 0x166c15082a305ba 0x181c1d089868fe7))) (q (q (w 0x27ac471c32b0842 0x1b643d88e00927b 0xd54303870b129a 0xf740238557130e) (w 0x4445e98a0107c6 0x1e042ed8aad0ba6 0x9ac34f86c90e1e 0x1dc195833f0b36)) (q (w 0x26b21aac86d008f 0x121c32488fd115a 0x454526861d0d3e 0x119433580770656) (w 0xd54439841708ce 0x127c297848c8e17 0x1e0438a832b0b36 0x20fc3b187af115a)))) (q (q (q (w 0x2d32246c765129a 0x1e7c30088710cd6 0x1c2c56f8867173e 0x1df441a853510e6) (w 0x22a4717435586aa 0x13541fe837d0836 0x185432f470b89a6 0x23f43a78d78907f)) (q (w 0x20cc41a83fd064e 0x20cc46a8834864f 0x1d3c3858c2a9153 0x5dc19388a911fa) (w 0x20d441e883312f6 0x43c0358114864f 0xdf45aa88d080d7 0x21ec26a84d30e17))) (q (q (w 0x22a61378aa490f7 0x23461008b831081 0x80446ac1971081 0x102422e881292a3) (w 0x234441b89511066 0x8044208be90a6a 0xc9456e48139086 0x151c23883450866)) (q (w 0x117427284bd0c8e 0x23a43ea84250812 0x61c29e4425824a 0xc542ee8617049a) (w 0x1e7c37f852f0ed2 0xfe41358df5077e 0x166c3cd87851252 0x61e3ca88ad1176))))) (q (q (q (q (w 0xd141b58d350ae5 0x2c7c1b681da86d7 0x129c48e87290496 0xbbc2c2836b0646) (w 0xf9c0c382f105c6 0x24a42da83bf07f2 0x22ec45b87851bea 0x1e4c3cd86d1115a)) (q (w 0x20d42fe879f0f2a 0x14d441e8833084a 0x204c41d859b03a6 0x65e0cb85f904d6) (w 0x74c1f38c230bb5 0xdae13588130b36 0x1bfc55286410fa9 0x255c1ec8c36877f))) (q (q (w 0x118c1df87891252 0x166c1b588370cd2 0x65c420826b1026 0x25fc5c441979066) (w 0x204c2cd85db0f06 0xb8c596841887f3 0x14ec3b2848d129a 0x92c2ba89870a56)) (q (w 0x6dc1a2804b0b6a 0x2ab44428a011bea 0x1b24387878117a6 0xcfc03b826b0b36) (w 0xfe420cc3e307ba 0x204c29a883d1406 0x125419343f984d6 0xfe40cb4327882e)))) (q (q (q (w 0x6e42ad41979076 0x308c49443f98b72 0x2b52212c3e703a6 0x20d4419834b1406) (w 0x14d4334837b1aa2 0x204c2cd82c10a5a 0x15540e9858100ee 0xdac41b8535032e)) (q (w 0x1254092883286d7 0xf8c4578c48891b 0x32c088453b8b36 0x2102065c52d0bd2) (w 0x20d41df80f915e2 0x165c3948833024a 0x101c06587ad1c02 0x1a9c3688aad1312))) (q (q (w 0x109441b8077107a 0x63429d8e0f0c2e 0x166c0cb826b0a5a 0x19a46a840cb9026) (w 0x27ac2fd88331082 0x21021dfc7670f3e 0x20f40c385fb1b02 0x1604212883706d6)) (q (w 0x166c29a855503a6 0x21020c3c1971026 0x2d842fd883506f6 0x1dfc3c188b712aa) (w 0xb8c06589891bea 0x1b445568885030e 0x10942c08837077e 0x14b4135818d00ee)))))) (q (q (q (q (q (w 0x204c2cd81970aaa 0x32e0e98535107a 0x1dd20c3c3390865 0x6dc0c18abf1796) (w 0x25fc4c881db1c0e 0x19a4714418d80ee 0x5b4026410d821a 0xf642a68ea31456)) (q (w 0x34842ec85990f7a 0x32c41c826b0ba6 0x16d417d404d9036 0x1e0c55287d5009a) (w 0x14c42bb818d0df2 0x804065883904d6 0x2512026c10d1036 0x1dc065883904d6))) (q (q (w 0x20cc1fe810d1036 0x2a9c1c541db88c6 0xe2e2f58be086d7 0x2f821dfcb0f1949) (w 0x30441df84078bde 0x76c305810d009a 0x5a41b5404d8716 0x9ac33484ed04ee)) (q (w 0x134086881b0402 0x1341bd8834809b 0x20dc2468200809b 0x1adc2c4410d809a) (w 0x64c13186ff1176 0x28cc3ac874f05de 0x271c2cd8c131a3a 0x20dc3df883907ce)))) (q (q (q (w 0x74c0868201009a 0xf3c1b84193803a 0x1c6c3c68ac71b9e 0x42c68082b483b7) (w 0x76c2fa828b019e 0x203a0c9c193057a 0x301c51a41db99b2 0x43403b83e70eee)) (q (w 0x20dc27c81931036 0x32c41c4193809a 0x13451b883684ef 0x2e7c3ac436b80ee) (w 0x13441b83670a0e 0x18ec41b436b86d6 0xd9c4844371809a 0x17c41b8834512b2))) (q (q (w 0x1a8c3c28a5d0856 0xc941b58487022a 0x1dc10083271066 0x13441b8193106a) (w 0x17d448f8470864f 0x127421584330faa 0x20cc1f38335090e 0x1efc41d89591406)) (q (w 0xc9c40d8dbf057a 0x64c41a8201064a 0x22e2193c04d106e 0x36fc41c883b12b2) (w 0x64c41a82010f7e 0x13441b83e7064e 0x1c5c3178b8486d7 0x308c13588bf1252))))) (q (q (q (q (w 0xc9c100836b1036 0xdae026883707ce 0x20ec45f8dbf1035 0x271c3a8897f1be2) (w 0xc9c0c9883506d6 0x64e026883707ce 0x3ae2193c2f11105 0x65c41c436b9cf2)) (q (w 0x20dc1b5881b0d2e 0x20ca0cbc04d0aaa 0x117c08682010ebe 0xdc602688370326) (w 0x13441b86971035 0x3ae42268d5686f7 0x1d7c41c837b0717 0x65c22f810d1066))) (q (q (w 0x13441b81930402 0x206c15e8d6a832f 0x14c441c85f30196 0xd245064197832e) (w 0xdc441c437b87b6 0x1c4c3a989c686e3 0x19c10587e4879f 0xf3c77783731806)) (q (w 0x82e02688370a5a 0xf3e1f085a30d9d 0x109626984031375 0xf3c1be86bb0415) (w 0x1094296883d06f6 0x82e02688370402 0x140c51a84750e99 0xdee29684d507b6)))) (q (q (q (w 0x23bc5b08171146d 0x82c194837b0e3a 0x13441b883d084a 0xdee27f88b08417) (w 0x28bc33e8171069a 0x1db44fd8260879f 0x2d8439d87370d4e 0x1b1438e83cf000a)) (q (w 0x122c41e849906fa 0x80402688370416 0x1b41978e54800b 0x16100852d000a) (w 0x13541ed89df09b1 0xdc441a8959000a 0x20e4296804d106e 0x1e32002c1971076))) (q (q (w 0x1f5437284710e92 0x15f43b78487093a 0x105c100881b066a 0x18ec026883707ce) (w 0x206c15e804d106e 0x119402688370c76 0x1340c9843512b2 0x82e00281971076)) (q (w 0x35c130c103053d 0x154c38d819d0346 0x15f453e898d0be6 0x274c3314371857a) (w 0x112c0f981c10b8e 0x16ac2a940d781ae 0xdc41bf80d7033a 0x25fc3de836f064a)))))))) (q (q (q (q (q (q (q (w 0x28d43a8806300e6 0x15f415e83e7138e 0x64c10086290fe2 0x140cb804d106e) (w 0x161058835021a 0x20dc0028a391035 0x82c41a810d009a 0x1d3c47e84a0800b)) (q (w 0x141a78349138e 0x20d422f810d1066 0x20f40cb883b0416 0x160c9804d106e) (w 0x6a2026caa7062d 0x9cc118807d005e 0x3b540ce81ed14e2 0x71c6ab857900ba))) (q (q (w 0x17ec5dc8c7880fb 0x436002884101af 0x210403d80d70f79 0x35e74180f7000a) (w 0x7ac139810d0f79 0x43674180f7038e 0x43402780d70ca1 0x166c42140d79d06)) (q (w 0x210441a8be9063a 0x42c14f410d800a 0x3dc2fd810d0852 0x60c0cd80051082) (w 0x1f441c81c701ae 0x198a03ec7f11d06 0x85c6ce85c105b2 0x35ac2f785f30512)))) (q (q (q (w 0x3a0c0e387f100fa 0x35e07f82b680fb 0x71c3f88ed317bd 0x9341628bee8327) (w 0x9bc69089170632 0x64c10c8d5f0f7a 0x1e7c37f81c7107a 0x21042fd879b0f0a)) (q (w 0x89c5f74193800a 0x2d418c824d058a 0x1cc1378d21122e 0x1e7c34986ff07d6) (w 0x2d62fd879b0f0a 0x116a0cbc4f90d51 0xadc0cb85f50ac2 0x4240c981c709f2))) (q (q (w 0xc842f187e48327 0x65e08a860700da 0x30bc3ff89a5056d 0x20f405a87bd0326) (w 0x64e0e380051082 0x1ef4747819d03dd 0x63c69082891da6 0x16f41d685b500a2)) (q (w 0x1fc42988dc10af2 0x18043cd87850072 0x1442081c70326 0x7bc1ec8b24831f) (w 0x16d402880590ba2 0x17cc46083ad108a 0x2112028c273038e 0x1ef402883ad14ca))))) (q (q (q (q (w 0x20e42cd883d016a 0x18043cd8785031e 0x144208be91086 0x1e320d4c1c70326) (w 0x60c0f7807901ae 0x1440d4852b0a7a 0x1e544568d5f04e6 0x166c300879b0f0a)) (q (w 0x71c0c98be91086 0x63c41c80b50f7a 0x14641e80051082 0x2a8427e83dd1a5d) (w 0x1bc268859717a2 0x20f462482d5065e 0x20e42cd80051082 0x14ac4d540d79086))) (q (q (w 0xadc07b80d70bc6 0x1fc402882f91da6 0x22ec456883517d2 0x18043c988b70f2a) (w 0x1442081c70326 0x13f42534051831e 0x8bc2da8bd1112a 0x1344716834501ea)) (q (w 0x10f421f846f05e2 0x178c29b87290ed2 0x22dc3ca88bb0bba 0x3d63ce87150f26) (w 0x17412c80a50ce1 0x29611789d30ac2 0x29406b852b01e9 0x12415b80f7021a)))) (q (q (q (w 0x22b45f48843106a 0x1e4c45b87951176 0x1ef40e381930c02 0x21040c78839016a) (w 0x1440f3883d000a 0x962052c7f100fa 0x1d5c10b809d0b82 0x2942f785f30512)) (q (w 0x1ef40e381930fe2 0x20f40028841016a 0x29603e805103ce 0x26e4026809114b1) (w 0x2474377846d0622 0xf741f182630406 0x16fc2e885d307b2 0x13610c883d0b6a))) (q (q (w 0x198c32e84ed0cd9 0x79c0f480a5009a 0x1e5445d86b900a2 0x166c41e80b50f7a) (w 0x1e6c3c2818f1072 0x210c300879f0dfe 0x64c002884117d2 0xf4c05f40d780fa)) (q (w 0x2a9c338808d078e 0x201c0f1876900ba 0x29402680d70c2a 0x1ae402881e703d2) (w 0x2d43de87951176 0x63c41c859b107a 0x1e7c37f879b0f0a 0x21045f488430c02)))))) (q (q (q (q (q (w 0x1f40e38193000a 0x134065881a809b 0x36146b089b880a3 0x85c4e989b280fb) (w 0x16fc2fa807d014b 0x15d41578b010b82 0x381c1a281b70306 0x20f43f88395155a)) (q (w 0x12436882c10a62 0x1f5402888390072 0x1bfc40d826b154a 0x13441a85ff0f3e) (w 0x144208be91086 0x2104063827680a3 0x235203ec81b000a 0x14403e8833000a))) (q (q (w 0x198a026c04d1036 0x48a028c45b0ad6 0x3afc2b1407d8bda 0x35d451f87bd1072) (w 0x115422c85ed068a 0x121c24b84d10faa 0xf9c71d846b18d6 0x240438a87f109fa)) (q (w 0x17fc3cd87850f3a 0x105c42080390212 0x2d64218e15000a 0x197c73d81690cd9) (w 0xe408485ed09f2 0xf343ea8629082e 0x14420804d016a 0x5a41bf8594818f)))) (q (q (q (w 0x95422d866d1192 0x1f54063810909f2 0xe405a8629079a 0x14420804d082e) (w 0xbc414e85068073 0x31ac42040b5893a 0x49471d40c7800a 0x210401c8833106a)) (q (w 0x3762065c837000a 0x126406bc37502e2 0x2d8442189c707ce 0x31c06580010696) (w 0x1e7445b87151202 0x20f441b86030f26 0x13441d80051082 0x19e2063c0391066))) (q (q (w 0xc24036806704da 0x1e7438a883d06ea 0x20f45b08e5b0746 0x257c45b80c709fa) (w 0x2fa4421846f0f26 0x49441a834b18e2 0x1e7438a80391066 0x20ec00288410c06)) (q (w 0x32345c840cb809a 0x18d431c82630bba 0x1b741bc40f58636 0x383a086c263123a) (w 0x4342ed85d307c6 0x177430b862b191a 0x49641e8bee821b 0x1e644ac83651069))))) (q (q (q (q (w 0x2eb43c9895f024a 0x13446d888431756 0x1bfc01c8833018e 0x180c3ca88bb0f3e) (w 0x14420804d1076 0x151c41a41258196 0x16220c7c34512b2 0x256c1318c750e0a)) (q (w 0x434318859f024a 0x257c27e883d01ea 0x1e143ce87150f26 0x210c5d58bad0f36) (w 0x22ec3cf86ff1b62 0x210441d86030f2a 0x13440c780cb000a 0x13401c8833018e))) (q (q (w 0x90c123855e8197 0x1e4c4af879912b6 0x2eac56240f58c06 0xd94419410d975a) (w 0x328a01cc0c70072 0x2bc42f180f70aba 0x13441d834b113a 0x1562026c0051082)) (q (w 0x32c02641258aba 0x1e4c4af88b7106a 0x1442080390bfe 0x1a52002c0c709da) (w 0x9c5b4403981ea 0x125471d404d8046 0x25e11e8096818f 0x1642065c9870839)))) (q (q (q (w 0x13a45f540f587a6 0xd5442b418f89be 0x6a60738bd48327 0x78e1c683870029) (w 0x216a0f3c49710c9 0x3820f4c0010092 0x85c391840b05a2 0x28c050809b179e)) (q (w 0x1c8a070c80502ba 0x7b637281eb820a 0x2f3a0f9c5ff110d 0x382100cb0109f6) (w 0x234044814303da 0x386047813902ce 0x4e627084eb179d 0x50e27b84f1179d))) (q (q (w 0x59c0b1808903d9 0x12d439842038142 0x80c04782008417 0x7b60f6815c8403) (w 0x20141008217023a 0x2f3c0518089011a 0x23c0b380e10416 0x4d40b381ec81c3)) (q (w 0x38407287230136 0x27040f940e18112 0x1d444aa8c8501ee 0x13445118c2b000a) (w 0x1a4444849507fa 0x4e443a814310d2 0x386070885b011e 0x48414681451489))))))) (q (q (q (q (q (q (w 0x2f3c10b87230c4e 0x201405180a10136 0x384044808f011a 0x58c08d81ea8243) (w 0x2240b3812102c2 0x288c44440e181c2 0x288c42d412190ea 0x397c5e78875098e)) (q (w 0x14051815f08f2 0x28417e88891452 0x20140b3811b02ba 0x288c2768874826b) (w 0x4d40a480e510b6 0x28a417e80051112 0x3fc0af815d0142 0x46c0708167100a))) (q (q (w 0x397c2658120826b 0x3940518bcf10b6 0x57c0ae8479000a 0x3640a688d7028e) (w 0x3840b3811b026a 0x48627a8b7081b3 0x1209ac413019d 0x5dc43241399006)) (q (w 0x13bc52d414390e6 0x51e24a841a828b 0x52607580e5019d 0x11420f5c4e10909) (w 0x7b668c82f5093a 0x7ce0e88cb31cb1 0x7b62ff892703d9 0x1f62100c10b04c1)))) (q (q (q (w 0x353a101c7db0092 0x217210ccbeb0092 0x2622113c86b0092 0x12743ec404d809a) (w 0x374433422f892a 0x8f6380886a81bb 0x21a2123c77b10cd 0x175c18d41e983d2)) (q (w 0xcf440f83e704d6 0x9de34b8820849b 0x267419e83b3192d 0xa362bb85311146) (w 0xa3414ec697103d 0x340028a230f7e 0x14511829c851b 0x273423e429d801a))) (q (q (w 0x17403a8b0102ca 0x1a240678ca100b2 0x343df828d053a 0x14c464a86530cae) (w 0x1666758ec30aee 0x164146c697105d 0x5ec00c40598f7e 0x14c434486231d86)) (q (w 0x182452d417b801a 0x5c14ec2b509e6 0x73c650835b00ba 0xdac232817b019e) (w 0x5e02c853109fa 0xadc32c81af08b5 0x33c14584110bee 0x325400b8af50402))))) (q (q (q (q (w 0x197a00bc5770a62 0x110c0d7c2b10c12 0x2944e985f5088e 0xa7e2bb85310f52) (w 0x325c2d580590026 0x2412168c0170676 0xbac4ea831b0bc2 0x60c2cc8e27051a)) (q (w 0x3400287750346 0xb5600b833b192e 0x2fc0ab8159035d 0x2c842fa82d5018a) (w 0x15c40e680a513a6 0x68c01682d10ce2 0x2c0c64b87750b56 0x14c41bf817d0676))) (q (q (w 0x16400984fd0aee 0xfca02cc0170012 0x288c12640bf8796 0x32542da828d05d6) (w 0xbc0f8854d0b32 0x14c402c898b179a 0x5c004800b0aee 0xdaa005c00d000a)) (q (w 0x5e29887bf0716 0x242a02cc6970425 0xa7c50485a90466 0x14c400b805911e6) (w 0x16600580130aee 0x2c05b801704ed 0x15dc02c87f9001a 0x1044662400b8016)))) (q (q (q (w 0x14c457a8bcd0516 0x13cc08b40598aee 0x19ac2308af2822f 0x17d422782b682af) (w 0x1ea405286cb02b3 0x8dc00985770a62 0x11620becc970eea 0x33ac3c386570556)) (q (w 0x15dc2b68571053e 0x1dd411b817d0a62 0x1520bec013192e 0x108417583ff159e) (w 0x23f44248b4b083a 0x3a842b840558e1e 0x1e0c02a8373068a 0x21641358077031a))) (q (q (w 0x14c4230845f1046 0x194c02c40558aee 0x33ac2bb85310a9a 0x33c44f68dca80b3) (w 0x1541ea8059075e 0xc9408482fb0b6a 0x15dc21a817902fa 0x156005800d000a)) (q (w 0x166402cc5e11249 0x285c3d8854d0526 0xe94397894d0306 0x5f617583fd083a) (w 0x9ac175818d13b9 0x23cc334887f1046 0x33ac00680050aee 0x2dc3358866835f)))))) (q (q (q (q (q (w 0x8ce019887e83e3 0x33a10ac3d10429 0x216419b899d02f6 0x15dc298832502fa) (w 0x5ee119800d000a 0x16640c687830ba5 0x16d4650817b192e 0x19c20c6c82304d6)) (q (w 0x1dd411b81ad0012 0x6b6761800d192e 0x119402e829d1b09 0x63464381ad02f6) (w 0x14c46328ec3035e 0xe0c03a417b8aee 0x85400880091cd6 0x15dc2988c651d86))) (q (q (w 0x137c52d418d88c6 0x8560078e6a835b 0x76603b89d103b1 0x140ec817d103d) (w 0x152c2a683250306 0x4c32f89d30b56 0x854276866908c6 0x6342b881b7035a)) (q (w 0x1ea40bd84630cd2 0x6bc2bb85311d86 0x34005823300aa 0xa6474a837282f7) (w 0x1dc5a586c90e1e 0x274c5f0417d9042 0x325c4c585ab0f52 0x118c42b817d064a)))) (q (q (q (w 0x14c40bd886705d6 0x4c00680050aee 0x2c1198055035e 0x636034886682f7) (w 0x1f6c6f984c31655 0x5f416e82e902aa 0x5f642b8325006a 0x1dc0be8eab0ee9)) (q (w 0x2084433826b08c6 0x6bc0bd80b703e2 0x2c006800500aa 0x1560b488cc8017) (w 0xdaa005c0170015 0xabc2f98845089a 0x7fc0e382bd1d06 0x281406740178af6))) (q (q (w 0x241c407417b8c8a 0x6be1758c1282fb 0xcbc0c8870f1685 0xb1c087419180da) (w 0x2fe1d580be83b3 0x120f8c3f10a51 0x177c18541ff8fea 0xa4a10ac2eb0bce)) (q (w 0x18545f0405980b2 0x8546404237924a 0x207a10ac59b05d6 0x9363fa82150c82) (w 0x1892038c0711cad 0x13b429288fb07de 0x3a043e3816d0cd2 0x190442d8677090e))))) (q (q (q (q (w 0x5c00582eb049a 0x9de65f80e2849b 0xa0c1508aef1451 0xa0c13b82bb0026) (w 0x93612680050576 0x166c251817d13e5 0xa0c15d8cbe82fb 0x229407b89bc84ef)) (q (w 0x9dc06781df05ba 0x9de15d846304f2 0x1f7c3ec832b1c99 0x297445686fb154a) (w 0xabc0db81d70d92 0xa0c15d8a1b0306 0x35140ef41d784d6 0x3444e0427984d6))) (q (q (w 0x9dc0eb827901e6 0x18da0ebc24d0016 0x1d8c3d88541181e 0x1e944f9872b129a) (w 0x2c5440f832b0946 0x75c41287d30b36 0x75e12680170016 0x208213bc26303b1)) (q (w 0x2a9413181d906ca 0x20a437f86a7142e 0x1ecc11b41d985ea 0x20943e9859b03b2) (w 0x8de3fa87de83b3 0x76411b82f51765 0x1412680170016 0x20c40f41d983ae)))) (q (q (q (w 0x9ac418885a84f3 0x1f4a13cc2790fea 0x140ec8279046e 0x5c005824d03ae) (w 0x1df447686c083af 0x766002866b00ee 0x1f7c43484610e4d 0x76605b866b03b2)) (q (w 0x2bac29483f10231 0x1a7c76087bb02da 0x11840ab832b02fe 0x1f4c40f82130986) (w 0x1433581d9104a 0x75c01980170016 0x1f6403487da82ff 0xaec6378b1103b3))) (q (q (w 0x19ac00b800b02fe 0x7da0bfc1d70066 0x3cc068807713a2 0x4a450781df0542) (w 0xaec63782130506 0x3ce15d82831d92 0x84c434877d10ad 0x1b9c23d811883ef)) (q (w 0x1eec08780f702d6 0x207c4158e810d3e 0x11840028bb3104a 0x2dc0fb815705d2) (w 0x2c0bf80f3000a 0xcc33580170026 0x2d3400d40f383ae 0x384a00dc66b08c6))))))))) (q (q (q (q (q (q (q (q (w 0x21a46e187a304d6 0x2d34002801b1042 0x3cc23184bb05c2 0x2c0eb80330cd6) (w 0x80409a401b802e 0x13243a08cc701e7 0x3cc1458ae8826b 0x10e433f41578402)) (q (w 0x18ec480850502ff 0x21a437e83e700ee 0x75e3fa82eb12de 0x297c21c87530a09) (w 0xf9c03b863b0d9a 0x9ac44488730316 0x370c76241d783ae 0x5c00281d7016e))) (q (q (w 0x7de00582bb03af 0x293c2ed8ecb10f5 0x1a9c45d87850eb2 0xc6a11bc69f0d46) (w 0x1d6437f8a1704ee 0xbac0878a2f10f6 0x385a0c8c59b0322 0x64434f8237126e)) (q (w 0x2dc41781918b36 0x20a4412882107ce 0x1400b800b03ee 0x1ac43d41f78576) (w 0x26dc0df81dc80d7 0x1bdc364896f0632 0x120c5c26b0316 0x196a0dfc2bb1dbe)))) (q (q (q (w 0x2f3c11bc4f50b7e 0x3a9c1fb864d096e 0x2c0df86650c3a 0x4620dfc1f70026) (w 0xfdc32684b7046e 0x6fc332861d1d4e 0x6fe0fb80170026 0x36a416e85991215)) (q (w 0x62e74b818b128e 0x1f4c24b8b49138d 0x2c2aa818b103e 0x10d40bc8005002e) (w 0x6fe15d81bf03ee 0x42422b83450c75 0x117c09a42378812 0x5e40c541358812))) (q (q (w 0x2d4459b418b886a 0x4d4332818b19ca 0x15540df845f0812 0xaec00280170016) (w 0xc9c3e9418b83ee 0x331c07980e5037f 0x936204845f182e 0x93424389cb1a59)) (q (w 0x20bc511859b103e 0x24fc356424d904a 0x62c50e824c84ef 0x5c15d800503ee) (w 0x312c45842798016 0x1dc26680f716fa 0xa665ac885a851b 0xa64511877d1111))))) (q (q (q (q (w 0x5c005824d04f2 0x62c0fb82bb000a 0x4c5778c3c8317 0x264c40f41f78506) (w 0x1419387d303ee 0x186c4178825049a 0x7de0c580170016 0x5ba126cadf0009)) (q (w 0x7dc1f3828d0bea 0x10d43be824c84f3 0x952146c1f70016 0x2fdc51184d11486) (w 0x2b7c1f38077000a 0x7dc21a800b051a 0xa34489885a851b 0x7dc005827908be))) (q (q (w 0x9e601d8c2083ef 0x75c0fbc10903ed 0x84a0ebc00b051e 0x642146c82105c2) (w 0x20bc410882907ce 0x75c41281f7051a 0x287a0c8c0170016 0x394453941d7851e)) (q (w 0xa3614183fd092a 0xa3440f8c3d037d 0xa0c61d8aef105e 0x6fe0098821104a) (w 0x140df8077183d 0x2c0c581f70322 0x22ec4cf418b802e 0x1f720c8c59b115a)))) (q (q (q (w 0xcfc1788859187a 0xa0c70386c90322 0x21d4009892d04d6 0x208c135828315de) (w 0x1a417088588323 0x646433819110fe 0x1024555827902ad 0x3b240ef415788be)) (q (w 0x5ba0dfc2830026 0xa0c41181bf0402 0x1064478416f8322 0x5bc119859b0656) (w 0x21d40c8815710b2 0x7fc0abc82310f2 0x21d20b7c82310ea 0x55c00288230efa))) (q (q (w 0x2c00b816e8323 0x1f720b7c18b0036 0x2dc43381350b4a 0x64442c816f10fe) (w 0x2c43a8157000a 0x5c00d818b1046 0x5be4a3800482af 0x1f7409a877d10b1)) (q (w 0x2dc433816f05d2 0xaec00287f510fe 0x62c43a882302ae 0x2e00580170036) (w 0x54200bc1e110ad 0x3a45ab401b9452 0x288c0bb40b78fb2 0x9ac6fa413580d2)))))) (q (q (q (q (q (w 0x1a46c3817682af 0x62e335860c82df 0x10aa05ac6210169 0x61a0c8c40908be) (w 0x240a0c3c00f13ce 0x63442c41bf84de 0x166c1958152831b 0x7de46d87de83c3)) (q (w 0x7fe25d85010a51 0x311213cc32b103d 0x582146c50508de 0x2a943db42998142) (w 0x3e0078390853b 0x2a9214fce45105d 0x542e142ab84d6 0x130472f84b1058f))) (q (q (w 0x64e0c9886885a3 0x7c200cc019058d 0xfc459d41f182da 0xf741e1836e858f) (w 0x3a16ac7810e1e 0x11e400c400f802a 0x187433283f70c9a 0x90c1258cec802b)) (q (w 0x12dc26580188487 0x12cc262801885b3 0xbee511885685f3 0xd1c253430990ce) (w 0x5d426f80188617 0x120f8c1f10a46 0x24dc14942bf857e 0x2d2c19286be8623)))) (q (q (q (w 0xc862968c04863b 0xc42193c66b07e9 0x1b4a188c8bb12a6 0xcbe00580f7080e) (w 0x39bc2f7860b077d 0x13b45f086610a4a 0xc940b6882503e2 0x21545138743090e)) (q (w 0x1a9c334806911ce 0x10fc39988fd0e76 0x209c1a583fd065e 0x7cc157432f8016) (w 0x41464c83430112 0xa0c0058a1b114a 0x32644cb872083e7 0x119460d8a1e86ab))) (q (q (w 0xd6e411881f092a 0x30ca0f9c16703e5 0x10aa1b5c7bb088a 0x36140c843719b0a) (w 0xf444c2419185f2 0x3ac21bcc4f5116a 0x2cf4002438789f6 0xe3627d89308717)) (q (w 0xa521c8c1010e41 0x285c2f285e31b16 0xe563ca88fd0f3e 0xa6061802900fd) (w 0x2a5405d8053196d 0x20821d1c0f5011a 0x23aa1d2c81f0092 0xdbc03383db07c2))))) (q (q (q (q (w 0xeae1958c0315c6 0xeb63228a050e41 0x2f74002826700b5 0xdd4192806d00ce) (w 0x91463584ff06de 0xeb416e87ab10a2 0x1e7c50b882902ce 0x1c541a2848706d6)) (q (w 0x2c41686030f3a 0xba443043ad86ba 0xece61a8005075f 0xecc1dfc6811791) (w 0x1c541a284870fda 0x2c41686030f3a 0xeb43e9835d086a 0x2d9406f8720875b))) (q (q (w 0x8445af40df934e 0x8462d385310aa2 0x8441928c410195 0x1408a806d00ce) (w 0x269c298811901be 0x125441287d3105e 0xeb440f83ab092e 0x1a9c414835706ba)) (q (w 0x1e5447e879f142e 0xd1463884871202 0x20b4301879d0e2a 0x11dc0b140cb8016) (w 0x26c029805d0186 0xf1c1e9802881bf 0x380c12d80df0ce2 0xc9432a843a8053)))) (q (q (q (w 0x3b45bd843307f6 0x1f4c0b38029000a 0x1243c7881f093a 0x121c065882108d2) (w 0x24043c988b709fa 0x180c3ce871506d6 0x38ec1a2800b105a 0x1e3a014c00b105a)) (q (w 0x14345e140cb8092 0xa41b5816701ea 0x180c3ce871509a2 0x314c28340df868a) (w 0x8463e984971992 0x113461a805f04bd 0x141c243842b1792 0x142fc87ed06da))) (q (q (w 0x207c20487d3075e 0x1e7448080df0422 0x1e7c353879511fa 0xc9406588210c06) (w 0x1e7438a83451426 0x1e7438a8a210c06 0x17e63583450c06 0x3d424e89790fa5)) (q (w 0x1e7438a836b0052 0x134402f83450c06 0x31ac71d8bc301ee 0x17e1a58a608053) (w 0xbac06fc0ed0009 0xd6a108c629053e 0x125427e8a1f0576 0x307450f435b903e))))))) (q (q (q (q (q (q (w 0x207c1b5c82f092a 0x874131805a8757 0x19c37f8a170636 0x14145fb875900da) (w 0x20a46f483e709a2 0x3384108837f0016 0x327a10ec45f0812 0x8741d6c0051652)) (q (w 0xeac22f840919c2 0x22344e2421d905e 0x31f21d7c00514d2 0x187c49a43b38016) (w 0x2c40186630b8e 0x22c40f984448787 0x29a41bf83c307ce 0xeb41d784d10766))) (q (q (w 0xaec10e8821000a 0x5c41bd41f3800a 0x110438f871d0c6a 0xd2c1c988290aca) (w 0x9c674437b96c2 0x5c408a8a4b0d46 0x20a41be871d145e 0x10da013c2eb0726)) (q (w 0xdec013889f07b6 0x209c5b0834b05d6 0x122c212437b8016 0x1c740b88114875f) (w 0xf0e26a8efc8767 0x1ec435389010766 0x20a45b0837b0f66 0x209c1a583af0726)))) (q (q (q (w 0x3e4013437b8016 0x1a9c3a683c3021e 0xebc1bd873b116e 0x9e00588270696) (w 0x3e46ec801f0ce9 0x454616896901f6 0x1a7c3a786af021e 0x7e24e8a9903aa)) (q (w 0x1eec04781671c71 0x376428283d90162 0x3e41c9882902e2 0x91430240b180c6) (w 0x353418d85e704fa 0x1bf41498c770916 0x1a9449b8a99116e 0xdee175869f0d3a))) (q (q (w 0x2084417802703e5 0x29ac50f4027843a 0x12540b7872f0d4e 0x9c40f81f39042) (w 0x4c2013c82f043a 0x1d3c35785070736 0x46210eca9903aa 0x10243f78cdb09e2)) (q (w 0xdac40f80270212 0xe6e4e0800486d7 0xf1e0f983ad103d 0xf1c00fc21d003d) (w 0x20a458087d3093a 0x7cc40f82111042 0x7e24e801e843b 0x4ce0b2813302c5))))) (q (q (q (q (w 0x3ac07287210152 0x13ec414801f0fa6 0x208410e8119075a 0x2a60f9881f0422) (w 0x1a7c1bd84991531 0x209c41483ad01cb 0x207c10888210016 0x3dc05441f383e6)) (q (w 0xd6a054c1f3021e 0x9c054836b08be 0x13bc06a40a9905e 0x13dc08c40d58712) (w 0xd1452041f388f2 0xc9401381f31012 0xeac60b84871352 0xa1c00241f38152))) (q (q (w 0x8761bd81148423 0x91463b8df70525 0x2662143c3170636 0x3bc21adc6170916) (w 0x209c1bd821d00da 0x1264245837d0016 0x2c0408c83b91052 0x12743e98495103e)) (q (w 0x22464c436b9042 0xc6c12d838d0176 0x5c45b0873b0dfe 0x28c005882700c6) (w 0x2c413834b1162 0xd2c22288b086f7 0x7cc410800b104e 0xe240b3837a8713)))) (q (q (q (w 0x2c0408c836109fe 0x1453485650e3a 0x2c413882906d6 0x122c0f98821004e) (w 0x207c24e87d30932 0xe22013c82f092a 0xd844e484ff150e 0x29a42b2891d0482)) (q (w 0xbac17782e3000a 0x1fb4414802705ba 0x7cc410800b104e 0x126424584870152) (w 0x9e417849d0fa6 0x1fcc1aa8cbb1049 0x209c15d82831652 0x2a40138a1f0016))) (q (q (w 0xf9c19a40a9905e 0x2a400588270696 0x7cc410882f004e 0x2084414801e8153) (w 0x7cc054829f0fa6 0x2e6c31c401f905e 0x1a7c35388bb0eb2 0x145348a79021e)) (q (w 0x9c054829f003e 0x77c002401f905e 0x305404d85cc804f 0x2a623d815f02c6) (w 0x4ca00dc0ed0035 0x5ac71c804f09da 0xb946d640ed8136 0x249410d8e3e83bf)))))) (q (q (q (q (q (w 0x7ce17382290636 0x27e210dc3f11521 0x2fba114c72f0f66 0x2a9418b82630596) (w 0x1ac409686ff109a 0xbfc00242e385e2 0x6960d2800485cf 0x120ccc1990009)) (q (w 0x229400242a38546 0xa86150800485ff 0x1215dc2bb0009 0xa9c00242a5854a) (w 0x3c614780f0854f 0x12074c0e90009 0x3bc00240e781ce 0x67e0cf800481df))) (q (q (w 0x1215cc2b90009 0xa3c18342838506 0x6860d08004860f 0x120d3c1a70009) (w 0xa3c16041ab8356 0x6d614781b48583 0x12104c28f0411 0xc0400243038606)) (q (w 0xcd650780048603 0x121b5ca550009 0x286c002437b9452 0xc3e18780048713) (w 0x121d5c98f0009 0x2d9400243ad9646 0xf365bb8004878f 0x121e7cc3d0009)))) (q (q (q (w 0x2ca400243d3925e 0xf8640b800487ab 0x121facc1b0009 0x32ec0024407993a) (w 0x10664d080048827 0x12215cd590009 0xa3c6e844339bbe 0xa061408004886f)) (q (w 0x12220c9c90009 0x88c00244439242 0x111e1478b728447 0x12226c4830009) (w 0x2d3400241fd83fa 0x11461478ee8889f 0x12238c28f1199 0xa3c11c44779246))) (q (q (w 0x38e07180048473 0x1223cc28f1399 0x34002447d8e8e 0x120e14785b2801b) (w 0x12242c7b90009 0x2a04002448d9362 0x6a60d480048933 0x15205bc0b70009)) (q (w 0x2dec0024055851e 0x1600d8004851f 0x6e199896514e9 0xcce011802114a5) (w 0x12ce431800b10b9 0x285c3ca8e7f052d 0x61414b44b78f3e 0x41407f875a8997))))) (q (q (q (q (w 0xb741038202899b 0x6226fc38b0826 0x25c225ac4b5098e 0x18745f044e18146) (w 0x12cc034886a89d7 0x13de40e896e89e3 0xe0227fcb0f0b8d 0x57c3eb809b0236)) (q (w 0x3774461838d02c6 0x10241b843818026 0x264059437188ba 0x2ef4561841e8133) (w 0x24dc45d80588167 0xc5c1328aa4871b 0x18642c7838d0dee 0x1a40bb441f85d2))) (q (q (w 0x1406272884a82ef 0x135e36c874509ad 0x116a286c2030fcd 0x162a22bc4570a16) (w 0x76a285c93711fa 0x399c17e41db8b36 0x1874324864b05b2 0xcf421942d98b32)) (q (w 0x140c26a80b48a53 0x2084411829f0fa6 0x17941fc805a816b 0xa5c14981850312) (w 0x1034205800e830b 0x17602e894e801f 0xfe62a18d230799 0x18e431a85c915c1)))) (q (q (q (w 0x257c557843a881b 0x13542db8351116e 0x14de46e843a86a3 0x1bfc45d89010169) (w 0x17fc3cf87950f3a 0x208c417801f105a 0x14ee15d81fc816b 0x13141fb830707c1)) (q (w 0x30341c38205041e 0x84c3c7882d184a 0x20843f6862900d2 0x20bc24e80b487c3) (w 0xf8205ac4fd0252 0x1a43c7882d0016 0x31d21f0c8210c52 0x1c1a58b6104da))) (q (q (w 0x3bec412800d104e 0xb2c25287690b96 0x2fbc5d686190a5e 0x22ec45b8715062e) (w 0x1e543c9879d0dfe 0x17fc13382630f3e 0x105c41482c10f56 0xbc441683651042)) (q (w 0xbfc23e8c98800f 0x1da468c88250506 0xc5c5f786190592 0x1e5437f8a171176) (w 0x17fc13382630f3e 0x20a417880070f56 0x1e4168de7105e 0x154706800d104d)))))))) (q (q (q (q (q (q (w 0x10c40448a1907f6 0xcf407587bb1b66 0x12f407b8c9918f2 0x17fc3cf86a702d2) (w 0x2862136c3651042 0x74419e80eb0a62 0x94c02b89ff019e 0x1fb4136825f02c6)) (q (w 0x12f42768de7105a 0x1c3e981690dca 0xac4192894a84db 0x3ac00282c11906) (w 0x15c4ff80cf0126 0x1b9412f816304a6 0xca4185871e800b 0xb740a987690c72))) (q (q (w 0x1bc3e985970c8a 0x31e43dd80070b36 0x1a9c27e84171052 0x1e5445d88ad0f3e) (w 0x20bc2ff8793116e 0x20b41b288211bce 0x326400e80f7104a 0x1bc63c8c5880df)) (q (w 0x20b42ff879f0d4e 0x1fb4412800501ee 0x1f4c0b484bd09da 0x1e5445d88ad000e) (w 0x20b46f3882f0bfe 0x6941e6400584da 0x3ac15882c106f6 0x2f444e987210bde)))) (q (q (q (w 0x1b943f681cd039e 0x208400080b50fa6 0x97c0028823105a 0x2c4c2da8bec800f) (w 0x257c0008007104e 0x20b441085ff0f26 0x1e12f81b7000a 0x2f0c70180b10e41)) (q (w 0x1e3c06f80eb1752 0x17fc3ce8901082e 0x6dc649882680df 0x17fc3c984d104be) (w 0x24e41684f91042 0xdec11d82c10f21 0x25419c814f076e 0x24c0e681cf0e42))) (q (q (w 0x131c28283d900de 0x1e743e989010dca 0x208400085ff016a 0x1fb426884f9070e) (w 0x14411825f105a 0x24e1758d4680df 0x13b429040958582 0x162fc80048163)) (q (w 0x17fc3ce89010785 0x11020a7c0051046 0x37c1bd82a5034e 0x25441281cb0506) (w 0x1bc003872104be 0x3dc517801d0dca 0x43c003c4350fda 0x140c6da848b06fa))))) (q (q (q (q (w 0x1a9c06585f91052 0x1e74480879f142e 0x10d405a87d30bfe 0x53c00080051046) (w 0xb9c0d282a480df 0x54e0d382a4812b 0x134c5e180070e15 0x2d43e9814f00de)) (q (w 0x32c21a85f91052 0x24043cf8a170002 0x1441185ff0f3a 0x1be2638c38800f) (w 0x208420480290c21 0x160028823000e 0x117c20484f908fd 0x642003c005105a))) (q (q (w 0x34a41ba402986f2 0x1eec454834b00e6 0x148c28f816b07b2 0x1c410800b104e) (w 0x19043e984630cd2 0x32e205ac005105a 0x22a437c897f0696 0x14416800b104e)) (q (w 0x32e3dd80071042 0x20b432087d302d6 0xfbc065414f800a 0x2d414d814f0a4e) (w 0x118c33486410fa6 0x367a05ac005105a 0x147c3fd81190796 0xcc33584bb064e)))) (q (q (q (w 0x144168463016a 0x208c612801e816b 0x2d6002882d016a 0x19941f08eaf070d) (w 0x2d4002882d0c3a 0x1e003882105c2 0x7c41184ed0169 0x16002882d000e)) (q (w 0x462003c04b1b8d 0x238427a84ef0b4e 0x20b400f8c250426 0x84a05ac00518d6) (w 0x462065c0050dc2 0x147c26d865f0e5a 0x53e2728461028a 0x1eec22283eb1221))) (q (q (w 0x149458487d302da 0x1e5445d85830ef2 0x17f42f585ed0c2a 0x207c065882f0cbe) (w 0x53c41684e5000a 0x1f4c14f82068323 0x6462aa8190834b 0x20bc00281a5103d)) (q (w 0x69e46c87ba834b 0x6942728e4907de 0x20b40c881450232 0x6460658555029e) (w 0x69e41682c7034d 0x73648e8b2d1bf5 0xcec390810916e9 0x36b42cc83c7076e)))))) (q (q (q (w 0x1f20e7c08f0a5e 0xc543cc8663068a 0x155412082630b8e 0x20a40e781cc80fb) (w 0x736002881f0726 0x168413386151c69 0x1f40e641cf93c2 0x257c3cf8a170dfe)) (q (w 0x1e140e7837f0f26 0x17f43ca88bb0f36 0x54407680e280fb 0x1f4076c2dd05d6) (w 0x1eec04784e507ba 0x20b441781a511b2 0x2d441180cb0cd2 0x198c2f6891080fb))) (q (w 0x304062825700c6 0x1e7c37f831b04b6 0x1eec047807d01da 0x69c28e851911b2) (w 0x20bc2fe81a509ca 0x32c0c88669105a 0x1f62aa80b51046 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139102516093015),(2,14295564328),(3,32039153918680209994088487),(5,2040039),(6,15504023604),(7,117112150016204),(9,163),(10,1139547609889358012),(11,1121521665903853652),(12,14631420108),(13,12545173134338767101957),(15,1135044006570106920),(18,10773348923201055662093),(19,136901815214132),(20,5192923331458787892649500838895826),(25,138555177050236),(26,14228693133),(28,117572500547026714999865388),(29,1121514519010779269),(35,4612163455518998437929),(36,8120885333),(38,20106723626701343857950218702289166354),(40,75566387121593706102448278),(42,623989789994527079329942306869),(44,14020912673431214325813),(45,762603102947862041928107343876),(46,13356122247),(47,15238334719805694337064),(50,153937466695687),(52,16979255381),(53,106395802865776878770905129),(55,64382863906313925882445969),(56,4026867729),(58,69823915673428575634210948),(62,567043036845806252493015597096),(64,11275468937),(65,68725181423645),(67,1207024624592855044),(73,1387209850367221813),(74,6567820099297731452980),(75,130302598029444),(76,673506482657869168979168337928),(82,1017928976185000098),(84,68010268680557109097709713),(85,1013423727357198486),(88,1013430876934635680),(89,309517654618958857042269863996),(90,8449599670042483212328),(91,7822090597270244720668),(92,1387199954762039349),(95,131406673617037),(99,68727597703253),(101,139103321784360),(102,1531274456545288211),(103,9798992004),(106,126458535805143),(107,6652892822606032798558892484771858),(108,1026907036569444452),(109,53332488618006),(110,1008923978503233632),(111,117108525670452),(112,1026907036435193956),(113,86321663098932),(114,695760084921420339375214395445),(115,117107988783156),(116,86321663090740),(119,117107988668468),(120,702643465285042229),(121,8523368657784918917252),(122,15436669071),(134,14020966716626608816188),(139,120407261946006),(140,981897982156013608),(144,1117015317564457080),(145,122060220809414),(146,13208868638363600306246),(151,15054128489496455135261),(153,999885439006580878),(154,53332153114677),(155,1126030763290714311),(156,1130504672009945140),(158,1135028614817218715),(161,138552828133500),(162,17181663447),(163,1531292599292960850),(164,117108525670534),(167,633900564232901416197738004520),(169,8449455560357066211380),(170,1153060606586691772),(171,1657393389731881001),(172,118211661586598),(173,68007870329103000978653317),(183,186923486994517),(184,26642366473),(185,20670013493),(186,9445746396616225054880),(187,8322211925),(188,876630),(189,66498779238544706290983046),(190,68726255427613),(191,3505273226209085693960),(192,8191322737215798485137),(194,886458159327616250651175362566),(195,65894427121817113412665477),(197,1139547610493493464),(198,1139533865390080096),(199,1013432526067826774),(200,633894519419313381564698386472),(201,1026938377012428841),(202,10773348923201055662084),(203,881516076996489590781547806760),(204,95119098552372),(207,92919806599220),(208,125905424130100),(210,1134999475544072232),(212,9298118361792853803060),(213,125905155432500),(214,17181712603),(215,563005485268828213),(216,1026915284316102788),(217,92367299018792),(218,1026915284114505781),(221,446499648925451108525249122385554298781704),(222,8486502191235264528531),(223,436900846270644241),(232,1035923583082487942),(234,1927609366165815349),(235,6198669009303070220328),(236,1139528367697264668),(237,563006585048891477),(239,169333179768885),(240,1878069770868924476),(241,8302007728900404772999),(242,162196755726342),(243,9298113844446847803421),(244,1139536064412590180),(245,1126023616599310493),(246,563016480384786461),(248,77379554481080112495435921),(249,114859760166774358537576493),(251,11364221255888742555698),(252,762601289891174015509872132102),(253,76473782494107422701142173),(254,1139547607271751732),(255,77380587534781988810170528),(256,14429642884),(257,963886878959804444),(259,563016479579537437),(260,138551149953077),(261,8080633274370245238932),(262,136904835866839),(264,12013690932),(265,1139528367697362984),(266,68726255427637),(267,102266259734690),(268,8043744303019680432249),(269,8302016734450324480084),(270,309517050156031032579789856776),(273,125906699231284),(275,1035945576267456614),(276,1945623764675502140),(277,126458401448087),(279,954848891298914397),(281,138555176222816),(283,972895731306995753),(284,65289853495511063467188277),(286,1139537163924217958),(289,53330475081767),(291,1139533865389334624),(294,1026874047126208553),(295,1010278768699997415390159929373),(298,140752388284566),(299,16040902799),(302,1139547059529613432),(304,118207634522244),(306,58278344605745),(314,14020088513048997437500),(315,75263749806794127073615913),(316,954855486757838888),(320,11141300276),(321,1466420),(322,84628718344001738762240006),(323,792374716341868812860834414645),(326,58488547095799759425999097211971534876),(327,8117540287063797243956),(328,15503605895),(332,999895335282360465),(334,11806618847889209032720),(335,1134999475543580712),(336,846777896961998900),(337,828760198978109492),(338,846774597487591476),(339,846777896022474804),(341,175930249388061),(342,999917328065257639),(348,12416524340),(349,16711622708),(351,136901614182452),(352,136351858360373),(358,196819762864198),(359,155039394127890),(360,123709890871453),(361,7464233776522707238867563194990636),(362,228705666981956),(363,954848891298807869),(364,1153060603700682861),(369,1950127365242454045),(371,103915459944500),(374,139103723774005),(379,1711436584051908637),(380,139103053717710),(381,7896161295394677637173),(382,1139514621251829917),(383,12349259828),(384,139100905906228),(385,139100905775156),(387,851282595698409525),(388,8265105231898758266933),(391,140754200363060),(392,1878069770868719669),(398,8458705732248451886764614654328885),(399,896305396087570564),(400,4612149944720518840373),(401,114860570999345522087223366),(406,1612410720644554822),(407,75263934062534890323877928),(409,12545173125540526235653),(410,103366442385460),(415,229256563826773),(416,76473819383094722090934476),(417,92370050818182),(422,6308945927),(424,1860043277463117903),(426,828754699406573608),(429,563003286044237884),(431,126458200178887),(432,463924094242054166),(433,126457663250566),(434,15101255893),(437,136901815468084),(440,69219305198682468769243342),(445,851275997957562420),(448,614087780911251488516326064248),(450,131407076188334),(452,136900204724276),(453,846777896961876020),(454,1878069771338481717),(455,126451018555440),(456,7932856639454627004456),(458,1697912591500353589),(460,1071983716048068679),(461,16711335988),(463,123324010841229073163264048),(465,69520577224711166858862737),(466,963886879765110824),(467,9445746397715736666272),(469,1139514621251829812),(470,9445872480361213345844),(471,563003285842878534),(472,9150598491986426708088),(473,10330654112321108541458),(474,999901932352151694),(479,99140034744183052334538822),(481,193520556761167),(483,118208037281844),(484,563016480049504285),(486,103365100077108),(487,64382089098034530724585524),(489,9445872513899069415476),(490,16711213108),(491,118211392831638),(498,1657385142790660173),(506,14429913140),(507,139104932700348),(508,76171071423861699262971956),(515,6198813155830515793960),(518,940942633329894458006448947260),(521,8449437545957482864692),(522,139103322202328),(524,101166076821556),(527,563017580634611741),(529,60478508810281),(530,436899747497435206),(532,118209849376915),(533,1121513416210751540),(537,8117526774614707970100),(539,103915594154037),(544,783720904035377204),(545,846777895552704564),(547,5192923325414011220623765154676789),(550,8560320691626237272116),(551,140754200231988),(552,702644564997996597),(555,9482639882014462361750),(568,623988277066311086771828523061),(569,186923352809557),(570,1860043277530226697),(571,959370087072161844),(572,85771907293237),(573,123708950888593),(574,8449568153646620778548),(576,9335174023513430991036),(577,76171071383292465822990389),(578,101166211055668),(582,950360687451996212),(588,136904768684084),(591,1711554783766814797),(592,12544263402266236141574),(595,262472305979671137239970709532),(598,1139547610023633044),(601,116556286443604),(602,121510330744989),(603,1697903792789823493),(613,1387141674136084521),(614,117657878691926),(615,1135030266232430748),(619,32040076422541273759072332),(620,31133455853815995061370920),(623,38053492339940592131685649030203482164),(624,62568405139633267327172741),(629,16980582625),(632,9335088446873300566118),(635,563000534983155753),(639,1076486768604676274),(640,9445746394417134690464),(645,1878051627853119541),(646,1117010369560412188),(649,77380587557302186171629781),(650,32040334654437557770166290),(660,8449599694789078458420),(665,15436906723),(667,103374521194786397947863069),(669,139104932347956),(671,13135342843908778795013),(674,633901773269419512416526049468),(676,69218862224589580804358277),(689,8191129076933927813265),(692,67707446749699107198189704),(707,6510313480),(710,4058770141607283441705),(713,32039854985043497118474284),(718,1603336999258398788),(727,138554371768524),(728,130307430383788),(739,131407076245678),(746,1387137825644027909),(771,186923755413586),(781,16980582615),(783,138551150108828),(784,1711436584253612092),(790,563017581507354677),(797,6510133289),(798,5369282568),(799,1126026365579673787),(800,136904298897565),(801,573457),(803,1013428677844287623),(823,213856219611140),(824,117661570228358),(825,216055242866692),(826,218254266122244),(827,68725651447861),(828,99143871148965503710101574),(829,222652312633348),(830,224851335888900),(831,32988100476936),(833,23624130657),(834,990910679572783251),(835,176478864670768),(836,137454121820307),(837,563016480049299509),(838,3984960646214528458837),(839,3318029),(840,111229735725244657940938832),(841,3547409),(842,1751958533056086060),(845,387322213545590788),(848,3449113),(850,3514649),(851,3547417),(853,3318043),(854,9187478468785342161058),(855,3514653),(856,3547421),(858,3219749),(859,3252517),(867,463918593931976726),(872,3547433),(874,1751958535203831884),(875,1783483730447679532),(877,1819512527466643500),(878,1842030525603495980),(879,307041169819187842248950251548),(880,16980386007),(882,14295474323),(886,138548599619708),(888,563006585048694801),(889,1040453574143393927),(895,3547457),(897,3910970977696532807689),(898,3252549),(899,3318085),(904,3023177),(905,3481929),(906,3514697),(908,68010194893611054184792209),(910,1783483732595425356),(911,1540298698364862486),(912,756685010740740136),(918,9261301474976778084557),(922,3449175),(924,70126147137343280272146580),(928,1139529467276009619),(933,4612122918172804685860),(938,66526963794000),(941,963850593599782998),(942,76473782525628771802038429),(944,3449189),(945,3481957),(948,1711436586065633340),(950,3481959),(953,2515281262251871051044695214489628),(962,3481969),(965,202317387923473),(971,563017031751532604),(976,169331434889252),(980,127558852845743),(981,8120664112),(986,3911137635074820390988),(999,1139534415213011092),(1000,762603102947862041928107630598),(1003,1117012568181407864),(1013,16913375373),(1015,1121518367436087446),(1018,68726255165481),(1019,136349106503689),(1027,16845684886),(1029,15053020599040051159118),(1030,136904768757975),(1032,1612345295675744303),(1055,17181687931),(1059,140754468700333),(1060,1878047778421514269),(1062,8389361709),(1063,66524480446514),(1065,1116972980930379896),(1072,66526225334325),(1079,140754468782254),(1085,15054128499942419603543),(1098,1697925787183595597),(1100,13135667103081949831245),(1102,1540287703718486098),(1104,626473226892776360600414953525),(1107,9150598490336890331256),(1108,175930249289745),(1109,8302025743299115630788),(1110,3416421),(1112,43985162911752),(1113,423386198426435592),(1114,972895731106570438),(1115,3383639),(1117,3416445),(1118,4612172460519632535612),(1121,1035949974784049309),(1122,463918596079558678),(1123,6308945939),(1125,7969961802832651796612),(1127,1130524467246309524),(1129,25569353825),(1134,169330361147421),(1135,4564086918820114972439842120597637),(1136,139104932954332),(1137,841832173853807739499683299332),(1138,1612349146651205702),(1139,463921344993206294),(1144,486444290798125097),(1145,139104932921560),(1146,4612235508163488948260),(1147,118761685926038),(1148,139104932823228),(1149,2097371),(1150,3416405),(1151,563003286044205141),(1152,3514721),(1158,1139534415213011140),(1159,126039851868826056583192644),(1160,13909844948905871671304),(1161,6778789929),(1162,9298194909240140423209),(1163,21475328017),(1164,3023207),(1165,226505905651792),(1166,32039854985043497118449708),(1170,1711436586065690677),(1172,202317387923497),(1173,228704928890960),(1177,743176954865590280),(1179,3416373),(1180,32988906012694),(1181,463918596079779881),(1182,7221379650167043433489307002781700),(1184,7637744768020833730696),(1185,113260906021007),(1188,436899747094724676),(1190,3514709),(1198,208915598762037),(1199,3383655),(1201,53332488617992),(1203,139103322153148),(1205,136904298897592),(1207,21475328041),(1209,1711489362825265212),(1211,75263823593770421912248452),(1214,175925887311889),(1215,3449161),(1216,2892105),(1217,436900846270726152),(1218,140754468847838),(1220,262474420308376188456381071364),(1221,9298203974172413624516),(1224,3449129),(1229,4612235510914415722556),(1233,187472101801992),(1239,9335083949870810767524),(1242,3121495),(1247,12545173132139743846429),(1250,23623114846),(1251,23623114844),(1255,1121520017039098013),(1260,554658800159247563837660037256),(1261,3221561382),(1265,1711436586065240109),(1266,14020088513050339409969),(1271,101167016493177),(1272,180325276237865),(1273,186923755470933),(1274,563005484933226578),(1275,1117016417612955768),(1277,2293801),(1278,1603350193733673028),(1283,8523409190731657134287),(1285,53332622753860),(1288,7674638256168252833927),(1291,3547445),(1296,180326417088580),(1297,68725986992181),(1302,1711436584052219964),(1303,224855966539780),(1304,495455339148984400),(1306,436899746759098376),(1307,53332488536072),(1313,1157562008733712484),(1315,120960977617053),(1316,53332018757661),(1318,50583239688200),(1319,1711436585125765173),(1323,11275468921),(1326,3481897),(1327,216195324518252552),(1328,124832438024648248009474088),(1329,1265559329550417942),(1334,24696938593),(1335,2629640),(1339,1949915),(1340,4026925078),(1341,17181941998),(1346,1013431976379195542),(1348,8560320698775009263749),(1349,18790817814),(1353,972895731307806868),(1355,1878069769794920477),(1356,1878069770264739893),(1357,1589839394113028149),(1358,4612122911575734919197),(1359,139104864895072),(1362,175930249445405),(1364,562997787881807901),(1366,162730942472230),(1367,1612349146651058246),(1368,15237506057473788264470),(1369,1531292598621872157),(1370,1153058408905744568),(1371,180324604715016),(1373,1531292598487629853),(1374,1044962122512515238),(1380,423388948346871830),(1381,17181917409),(1382,1062975421307985957),(1384,1387262627998507037),(1385,7342632901535245418628),(1387,1013430327178879126),(1388,1612345297018077222),(1389,1035947775090065607),(1393,1477236208819552264),(1398,59378191638545),(1403,140754468569184),(1405,24763727889),(1407,1139537714419056815),(1408,14698586269),(1410,1612349146651090982),(1412,1711436586065502237),(1419,1044962122311327951),(1421,66497856797758229383905413),(1422,1612345298226036774),(1427,8449599695888791535749),(1432,1130533264211607716),(1433,1135032458745126981),(1434,1139547610023633080),(1439,563016480787832917),(1441,180326417072136),(1442,68725986926652),(1447,17181941982),(1454,21476384809),(1455,139104060407996),(1456,188023401275411),(1457,3023129),(1459,66523675041830),(1461,999917328870793351),(1462,1121515066820100192),(1463,130307430523052),(1468,1585335794821365789),(1471,13577258545797690425381),(1475,32039855016569794759639046),(1477,4464562473632761446429),(1478,8449622214436684669076),(1479,193522435891277),(1482,1585335794821406800),(1486,1711436584052031547),(1488,991273),(1489,1441220604396478512),(1491,74961592143371466978656376),(1492,991240),(1494,208915598639163),(1495,9445872503453708992669),(1497,491561),(1498,108209708004949294739423255),(1499,693276648355415132653111025672),(1502,1603340847884836932),(1505,991254),(1507,1612345298225651719),(1508,990910129817288852),(1512,1135044561695670494),(1519,14429864102),(1520,16779256033),(1527,477416199010238508),(1528,15973769438),(1529,999917329072046230),(1531,53332622835720),(1532,1612356293946564646),(1533,4161241110),(1534,9335169515514481582200),(1540,8412688192243149996164),(1542,139104932905134),(1545,563005485268828220),(1546,8302034751047588880529),(1547,1121517267924459668),(1548,14429913266),(1554,16980582622),(1567,6493974569610130817159),(1568,1585447395251576900),(1570,307041169708493863709275947036),(1571,123155436830816),(1576,1540282205959020614),(1582,3407993),(1583,262472608284899501991146864644),(1587,131407076188294),(1589,8120967262),(1590,12349390871),(1591,1139547610023649464),(1592,180326148710470),(1595,175942530408493),(1601,14021128846212858413109),(1604,93098061459254595981475844),(1605,69521204589670402033369222),(1606,196819494387791),(1613,972895731307823254),(1617,1612349146651181143),(1619,12349259815),(1622,846783026873813153361980653572),(1630,972895731307823239),(1632,13135613063734913310788),(1635,990910679573217413),(1642,238048294379570),(1643,123709488275606),(1646,139103389237426),(1656,136904768757976),(1657,1153045214162190481),(1658,999917878962176135),(1659,999917878962151559),(1669,1130525566757953671),(1670,1153045214430625952),(1674,1013430877135978650),(1675,17181581519),(1676,1387177408264028189),(1680,24696963089),(1684,2695489),(1685,202317522141225),(1686,1711436585126035509),(1687,3911142141423495266380),(1689,69521425955105635693084806),(1692,14161330326),(1693,139104932790456),(1694,162730472669201),(1696,139104060448988),(1702,175930249560117),(1704,1153058409375604949),(1706,108209708004949294739423238),(1714,136904298913976),(1716,1540287703248683030),(1718,202326045106217),(1719,16980582495),(1722,111234163051921928396480529),(1724,193520556744781),(1725,202317522280496),(1728,136904768757944),(1730,1031444175731146949),(1732,8560329705974331129990),(1736,1139547610493493461),(1737,1130524467044843668),(1741,137454457438383),(1744,9335178530961348853917),(1745,1013428127752831126),(1746,202315508604967),(1747,1139534415213011077),(1751,14832050273),(1752,16980386014),(1753,1022438075987951764),(1755,1612345298226176079),(1758,1612345298024448007),(1763,32038674249289998237229062),(1765,1008926177124515936),(1766,32039854985043494433767428),(1767,122060287959187),(1772,14610298741271156154444),(1774,136349576364152),(1776,202316515500080),(1778,117661570228361),(1779,2072801),(1780,9187514498681872752846),(1781,4612176960270029504558),(1782,1612349146651090995),(1783,1616848897383784530),(1784,1477237308465479748),(1785,116561924366485),(1788,76472675441733133644497041),(1790,1076419691079778384),(1793,68727597342768),(1794,53332622671913),(1797,1860043276791988246),(1798,544992185599803414),(1799,4095641104608263618604),(1803,169331569106989),(1805,24696938537),(1807,169328347815977),(1808,7305658333200229924999),(1810,1842028325774876678),(1814,180326282944580),(1817,6936846556754924743105144284610582),(1821,8120967260),(1827,1603338098971279396),(1829,17181941967),(1832,12349489175),(1833,12349489273),(1836,6494042131851214160008),(1838,37782843005098585406218318),(1840,137453853335727),(1841,623991905946860888497117528197),(1842,1116993873798791288),(1843,16778911919),(1844,193520556679197),(1845,76170886956420412948971652),(1846,423386197755600918),(1848,14161477798),(1851,233653603672112),(1853,1126026365579296918),(1854,111225086546687307568218160),(1856,491537),(1861,180877045629008),(1862,837764099563724943),(1868,131403988983958),(1869,238048294379556),(1870,837764099563708551),(1872,11207573545),(1878,62870489056614781230874760),(1879,9445872513899338244253),(1881,53332622835753),(1885,56631359103017),(1886,139104931815465),(1888,2293777),(1891,1351721),(1896,15235219606),(1901,93091199274966624147718150),(1902,77380587498748243787415740),(1911,1477237308465381417),(1916,499957836982730796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b41188bf10a99 0x2f40628ead04ae 0x154c24183f8817b 0xd0c017802b0a9e) (w 0x17c422b402f80fe 0x2402780531cd6 0x16d409b402f805e 0xe42027c3450ab2)) (q (w 0x14ac0278457020e 0x2244c585eb0be2 0x160c01780bd006a 0x1e4c4af84e50a42) (w 0x69448b87bb02da 0x142fe879f0dfe 0x32c0c88669105a 0x35408c40538aaa))) (q (q (w 0x14c03fc51907de 0x1e7c37f89170f76 0x19a441685550bfa 0x80422b40538322) (w 0x17ac2f8852b009e 0x257c01a80891316 0x20b400285fd0f26 0xd633485550b06)) (q (w 0x8b41188df30aa5 0xd40628ead02a2 0x1fc2908583005e 0x140d284e502da) (w 0x15540c88669105a 0x295c065805305ba 0x1f40c88669105a 0xc72017c0b51046)))) (q (q (q (w 0x1f4a01ac8bb05d6 0x1ccc47e8abb065e 0x124416834b0876 0x20bc017882107fa) (w 0x207c05a88230196 0x103c0f5402f800a 0x9ec60c404f8c46 0x3417582c10526)) (q (w 0x285c1d280cb105e 0x20b400285fb0f3e 0xbc41380538016 0x1f4635882280fb) (w 0xbc413800b105a 0x1f671d882c805f 0xd203fc3dd0ba1 0xd63cf8795142e))) (q (q (w 0x24045ca40b58bfe 0x1440f86030f3a 0x2f641183e7105a 0x1874060cd9b03f5) (w 0x13443f680bd105e 0x14e029800b005e 0x207c54b89bf0365 0x1f4a05ec8fd000a)) (q (w 0x285c00680bd00a6 0x20b430187950f3e 0x14ac34840538016 0x36945fc40bd864a) (w 0x147c3968ada81db 0x1ed209bc5ed08a6 0x1f20c8c4890926 0x207c417801f092a))))) (q (q (q (q (w 0x309403e41a5800a 0x64401784d1034a 0x207c21a802f1052 0x2f47164191800a) (w 0x257c38a8785191a 0x17ec3c9879d0f36 0x13446128583105a 0xbc1e28053104e)) (q (w 0x20b205ec19107b6 0x20bc00f84950eaa 0x207c0c883db017a 0x160c34840bd800a) (w 0x1e6c3c285f9077a 0x1e4c4af85590a56 0x38b419283c1078a 0xbc2fd879d0e2a))) (q (q (w 0x53a0c8c053104e 0x2f441180530cd2 0x127c23984d680a7 0x10d40c888bb11fa) (w 0x32c417802f1052 0x17ec3ca80bd1046 0x1440f8053105a 0x14e00283a5005f)) (q (w 0x253437f87b10219 0xa7c55984a30452 0x207c0bb88290fa6 0x207c410832f000a) (w 0x14c416801f1046 0xbe002802f0426 0x462029caa902ed 0x19a40a283a70a02)))) (q (q (q (w 0xb8c11440bd88c2 0x84c0bb829f0197 0x1f4c41480bd1042 0xbc2438005103e) (w 0x145c106860c817b 0x2aa4227410d8a22 0x207c086882102ee 0x144428b87d3000a)) (q (w 0x2f601784ed017a 0x2f441683c90fa5 0xbc2438005103e 0x45402084a0821b) (w 0x1e5435388fd021e 0x121c41485ff0f3e 0x1440f80bd105a 0x12fc25781190772))) (q (q (w 0x2f6017810d105e 0x18d430a85c50cb5 0x4363f682dd06f6 0x101c0a2c03f0941) (w 0x53e002881f1052 0x646208810308b5 0x6ac0c881450e41 0x138c414810d079a)) (q (w 0x53c45d80491042 0x20b42fd879511fa 0x12c408c83b903ae 0x207c261882f0982) (w 0xbc2878487000a 0x6ac1e38720828b 0x5141ac810d079a 0x12441084e30a1e)))))) (q (q (q (q (q (w 0x1e5447e814f1176 0xee40eb882d0bf6 0x20bc26084b10232 0x2f4002881f0986) (w 0x3982086c02f090e 0xb741bd86350c2a 0x373c39081ab079a 0xbc24381d70fda)) (q (w 0x43467b8005103e 0x1e5447e88bb029e 0x12441084e30bf6 0x12c408c83b9105a) (w 0x130c41781d70982 0x207c0178487017a 0x75c1ea410d800a 0xbc24384c3105e))) (q (q (w 0xd5208cc005103e 0x75c14182bb0826 0xbc24384c3105e 0x434002881f0232) (w 0x36bc01740bd817a 0x208c314801f105a 0x186c417410d817a 0x207c08681771042)) (q (w 0xbc243807d000a 0x1162017c0bd1046 0x1a0c411407d88d6 0x2f61818da10c9e) (w 0x11447e8c4111c5 0x2d0c00d83e706de 0x187405e86e11046 0x20a42cc859b105e)))) (q (q (q (w 0x23f43cf8a1704f2 0x1e7448087150f2a 0x2094002881f0c06 0x23f44568cc1005e) (w 0x9e440f86030f2a 0x1160178825000a 0x23e448784871255 0x9e41f3801f0606)) (q (w 0x114416802f104a 0x126205ec005103e 0x160405e882308c2 0x114416802f0016) (w 0x62c10a882e817b 0x2094002881f08c2 0x20b4017800b0b02 0x7a05ec0bd008a))) (q (q (w 0x20b405e88230c36 0xeec5714045808a 0xcbc41640bd86ee 0x2084002881f0092) (w 0xe94416410d808a 0x84c0868823003e 0x27f200fc005008a 0x18e43d6876104f2)) (q (w 0x20b40058827053e 0x5dc251859b074a 0xbc412843500d2 0x7c3e98005103e) (w 0x128c2cd80b2808b 0x11840c5882f053e 0x9e42c08a491046 0x1440f802f104a))))) (q (q (q (q (w 0x114410801f0fa6 0x65a022c00b104e 0x1a9c47e88ad1092 0x9e4301879f0f2a) (w 0x1440f802f104a 0x114416801f0fa6 0x19340aa8340800b 0x193200fc4bb1dba)) (q (w 0xbe30e886f086e 0x1163258b6f0c99 0x12059c2eb0621 0x46616e810d8446) (w 0x36f20a2c61704e9 0x9fc0c481851312 0xa4c14b85e504fa 0x226c24a84b2829f))) (q (q (w 0x1fa20aac5550016 0x219a0c2c22f03ce 0x3af400241898092 0x155c73b86a2832f) (w 0x1dc31d89db022a 0x13ac43341a584d6 0x387c0a74197832e 0x1bd437b895f126e)) (q (w 0x3abc18341a792de 0x81410780150032 0x30347258c2511f6 0x6ce332861d0016) (w 0xf9c18382d91461 0x8143fe8acb10ce 0x187432e85b5041e 0x54268800b181a)))) (q (q (q (w 0x563328e4b184a 0x1ff400a82bf03f9 0x3fc0674015832e 0x7361ea839b032f) (w 0x120e7c3eb0f15 0x68400241d783ea 0x79e25181da8343 0xc5c63b824500b5)) (q (w 0x1e7c02086ff142e 0x17fc5d48bc30f56 0x12744cd405b85d2 0x1f2c02487c083eb) (w 0x3be40ab41fb8f86 0x133402480b682af 0x410140b7820a 0x2cd40ec41fd8fb6))) (q (q (w 0x8362958acc8407 0x83e27784f50031 0xf14131832b05a5 0x1ed416f8de11882) (w 0xf9c2828c7710c2 0x1c5450b86ff0092 0x24043cf879b0f0a 0xd6a109c5fb0f3a)) (q (w 0x13940c742238c42 0x6b633481ac831f 0x5da114c1090999 0x8f4278422d9566) (w 0x8c60058de8845f 0x61a11dc00b1819 0x31bc101418781d6 0x90647f81768407))))))) (q (q (q (q (q (q (w 0x2f420dec4110379 0x59c0bd425f8016 0x7c60b681f082f7 0x230a136c2eb0719) (w 0xfb40df427589e6 0x90e1248242837f 0x1210fc21f0b25 0x66c002424984e6)) (q (w 0x6660cc80048337 0x12139c57d0009 0xaf400242798af2 0x9c613880048537) (w 0x1203dc07b0009 0x67c002407980f2 0xa7e15c8004833f 0x120e0c1c10009))) (q (q (w 0x72400241c38386 0x71e0e380048393 0x120cec19d0009 0x71400241a38346) (w 0xae615f8004838b 0x742002c1ef0009 0x74c0d841d183a6 0x2060e980808363)) (q (w 0x16020f7c1d30b05 0x74c16042bd83a6 0x39617580e483a7 0x9b215fc1c70ae1) (w 0xa5c0c185510b32 0xb1e175868a8583 0x3663ef80d90f8d 0x442169c19d0009)))) (q (q (q (w 0x3b6a021cbc70086 0x92c0218dc705be 0x257c3538b1d11ca 0x1e7c50b8e170f26) (w 0xda442440438c02 0x1e540b68ba90fd2 0x1e7c3538ec10f9a 0xda45d4424b8c02)) (q (w 0xe4c36f83ff083a 0x18043ca88fd0942 0xb661a48897069e 0x1aca16fc1e51769) (w 0x213c64482210072 0x322201cc5e50f42 0x88635a867304fe 0x88435e80391aa9))) (q (q (w 0x1b403381730086 0x1e7c50b88971752 0xe6300879312be 0x22c124807b0189) (w 0x1e7c0108e9a8087 0xba42ff805b1752 0x2b202dc8970043 0xd7418f81630086)) (q (w 0x14741e881d30a32 0x198c05284550246 0xa2c6cd825f1596 0xa0440385f30bea) (w 0x2c40c82b5056e 0x6dc1358b66815b 0x2c44d80ad038e 0x1f9c17880ca815b))))) (q (q (q (q (w 0x3a404a40cb9126 0x35b45af40958bde 0x3ac218425f90fa 0x2ff443184090672) (w 0x128c065428186fe 0x102445540cb8fce 0x1f2c3fb8ab685c3 0xc0e04d81d085c7)) (q (w 0xae016802b0e71 0x154c36881831a79 0x1f2c17181ef0e2e 0x3b1c0f78552805b) (w 0x3bba0f7c463066e 0x1be44bf86a1176e 0x6ea183c077154a 0xd2c39a899116c2))) (q (q (w 0x364a0ddceef00ee 0x13b4331838101d6 0xc2e0b685d30b6a 0xc2a0ddc97f0375) (w 0xc1c3f381bb0f06 0x16642d3889b04d6 0x14d420b839303de 0xcdc1708871111e)) (q (w 0x73a0f7c4630972 0x223c1a5802d0b32 0x6ec3c187cb10e2 0x105c0f787cb04d2) (w 0xb84438888f0a6a 0xb623184b9066e 0x99c13182cb0509 0x4ac18d831701f6)))) (q (q (q (w 0x1bdc3f38b61021e 0x23c45b86a50d5e 0x1f2c37186eb126e 0xd2c4498643052e) (w 0x34a448b4085810a 0x212095c7cb05c6 0x2160c181a105d6 0x1a845b082df021d)) (q (w 0x1bd437c88b712be 0xa7c15841ef8696 0x2792142c5f301ee 0x22ec45b8ab10e3e) (w 0xa14087869f0d3a 0x33c01f81ef0636 0xbc4295834b01ce 0x57416d8e8c807f))) (q (q (w 0x114410480d302d6 0x2443f3803f01e2 0xc432187cb011e 0x154459885f31b66) (w 0x223c1a58815010a 0xcdc170802d10e2 0xc6231889b0972 0x1c5c07b86930131)) (q (w 0x1fdc171826f1162 0x146c28488a70f96 0x3504018403f87b2 0x223c1a5803f076e) (w 0x12e419b82e110e2 0x432018c38308c6 0xb0c164830d1a32 0xc5c133826317de)))))) (q (q (q (q (q (w 0x1ecc37f8a17154a 0x226c3f382f11126 0x293c186810c807f 0x19e2042c89b0586) (w 0xf7438385d10e22 0x21448e86db1c1e 0x14d4552826704c6 0x21644d87e71126)) (q (w 0xecc03fc5b700fd 0x1a84048c78516c2 0x1bd437c86fb116e 0x12441a58893010a) (w 0x1f9c178803f0c72 0xa7c246403f9136 0x24940d080df0862 0x3dc2b140858c2e))) (q (q (w 0x35a4171809989a2 0x1eb445b897f113a 0x205420180850f4e 0x118c17088710696) (w 0x1a9c45b8090810b 0x2463d987a70f5e 0x1c7438483dd0cf1 0x1b403381710cfa)) (q (w 0xb7406f815081a7 0x129c078c6391a5a 0x5b4069837507ba 0x224c20b84fd05c6) (w 0x5b407840d38252 0x73c03f87cb094e 0x4a4449841709fa 0x25fc5b080d281e3)))) (q (q (q (w 0x3c43bf8783116e 0x105c01f80850122 0x21c41a588930a6a 0xfe231889b05c2) (w 0x205444e80991ad1 0x1fac2d5803e810b 0xe4c01885990b4e 0xcdc231802d111e)) (q (w 0x714732402d8972 0x19c400880748063 0x14c41c1837f057e 0x9e42a781a304f2) (w 0xb425c82e10a62 0x24dc160403f866e 0x226c175896f0dee 0xfc006853105da))) (q (q (w 0x12e419b82e110e2 0x3832016c463005a 0x4117403f95b2 0xa52048c43505da) (w 0x13e43f7409984fe 0x3c6075897681a7 0x232c19e832110e9 0x3c454983250202)) (q (w 0x13e467a86ad090e 0x102400588771002 0x50414c40f181a6 0xa94220813d0f8a) (w 0x198c2f780950de2 0x200429a8c090076 0x2a4c192862910ee 0x22d41e884f501be))))) (q (q (q (q (w 0x3c414784c71b96 0x25600580d50812 0x25443a833d04c1 0xd6406f8a9301a6) (w 0xa3c2638dcb116a 0x21f400580d501e2 0x102401440958812 0x34e12d80048053)) (q (w 0x2a22078cc8b1935 0x40613c85310346 0x2a4a09eccc708a1 0x32f40674141867a) (w 0xec1c4415d95a6 0x1024078403b81de 0xa2c08182b081e3 0xad40e082168207))) (q (q (w 0x33a0f7c2b10512 0xac415a828b038a 0x47474e80ce84c3 0xa160af81630236) (w 0x227424f81451cf9 0x1cbc39d87890f66 0xa261fe817710f2 0x10f2147c1a10831)) (q (w 0x2af214cc43f0782 0x33a160c1c704f2 0xbfa164c19f07aa 0xb7e0cf82db988e) (w 0xb7c16d80ef0711 0x211a16dc435031a 0x2db433281ef084e 0x3ac3ee86c701ee)))) (q (q (q (w 0x10d40c686291002 0xb6e16d800b10ee 0xce40e08e710861 0x199457b823b098a) (w 0x63616d8435031a 0x6360c68c4704c1 0x23416dc079187d 0x158c06782df8492)) (q (w 0x632170c1670dca 0x2d840b8418d8536 0xd4c5318064860f 0x66c002406581f6) (w 0xd8c5f9807c8617 0x13943238d3280fb 0xc0e0508302861b 0x179c20185d51959))) (q (q (w 0x13a400c4311913a 0x30c05f80ba862b 0x16d412b85d904b6 0x16a40ce854c8177) (w 0x6660cc8334833b 0x39ea12bc19f0545 0x11cc109431d89f2 0xf4402e807c8427)) (q (w 0x115433184590bea 0x11ac30e805d89f2 0x17e433681090bf2 0x31ac6bc8212863f) (w 0x31c4622421390ae 0x271c010834b09a6 0x84c034835118d6 0x1e5447e87930c52)))))))) (q (q (q (q (q (q (q (w 0x180c3ce89010e2a 0x91c034c23d14da 0x180c3cd8785063e 0x1212109c5f90cda) (w 0x42e14f81c50216 0x66614f83010331 0xe2c15080d1019d 0xabc0e083ab038a)) (q (w 0xa7c141819903de 0x4c2fc866d0426 0x664086804481a3 0x42412a4045875a) (w 0x84e068819989f2 0x180c3cd878500d1 0xf9c5a280d680d3 0x21741a589c516c2))) (q (q (w 0x50c17582fb0092 0x1e4c45b8a6d00d2 0x1e143ce89010e2a 0x84c06e86030f36) (w 0x4c30e804480d3 0xa7c1fa4045853e 0xfe0db803e81af 0x215c15780f70696)) (q (w 0x257c06382b110ba 0x50c06e85fb0f26 0xa7c14180450426 0x1f12034c0d100d2) (w 0x319c22940c79a42 0x197c33085ed1a16 0xf5c08b801881a3 0x36c4757818e81bb)))) (q (q (q (w 0x37208bc61d0cce 0xe412582d90212 0x4a402484fd022e 0xd2400d893c822f) (w 0x285c01c8889069e 0x1e5445688fd0f3e 0x5e408b86e10c06 0x1fa200dc0690092)) (q (w 0x6c6f3803980b6 0x379c448401b80d2 0x7c200dc0690036 0x7f202dc6670986) (w 0x3b040fd805b0042 0x6c233886d0286 0x1a9c03480490bf2 0x176200dc6030f3e))) (q (q (w 0x1a541ee82630b76 0x8940ca86b30daa 0x127c0b9826d052e 0xbac0a288fd03c2) (w 0x257417584b71176 0x22ec3cf8a170036 0x180c3ca879b0f0a 0x11633380448037)) (q (w 0x6c03480d70286 0x23c04f801880b7 0x62047ca110186 0x368a04fc3f107de) (w 0x39ec0b185ed01ea 0x6c06b40c389ca 0xac426f80b6822f 0x81c14f8283051e))))) (q (q (q (q (w 0x4640248b3f10d2 0x45c1138b3f10d2 0x6e00d804900b6 0x1f040b581090185) (w 0x17f43cf86ff122e 0xbac370886480b7 0x1a400d80d700b6 0x148413a821a80b7)) (q (w 0x1e5c5c584870fb2 0x13b40b5832d0ed2 0x119c3e08de710ca 0x215c1a585f9122e) (w 0x22ec3cf86ff10ba 0x17ec3c9895f0f2a 0xbac6f38864816f 0x3dc01f40b7816e))) (q (q (w 0xa7c14182ff055e 0x18043c9895f0696 0x215c03480b710ba 0x66200dc01b00b6) (w 0x20445f7403f8cda 0xeaa02dc1df0526 0x804157838b0382 0x1a6141829f0562)) (q (w 0xf4a05bc3310b39 0x28b40a340c38c3a 0x35e24a88fd1176 0x250411f83a907e5) (w 0x34a08bc08d018a 0x3f404c8d7b0306 0x1e6c3c2804100c6 0x88434c879f142e)))) (q (q (q (w 0x10450b88fd0666 0x2ea45e1879f0f2a 0x16d429a84350c06 0x14c40e382790ade) (w 0x56405240d38036 0x2af43d48531033a 0x21fa07ec1c704f2 0x9e407e80d3016a)) (q (w 0x45a05ac01b0026 0x7dc2b181670492 0x3b0430384d10f8e 0x23f4353801318d6) (w 0x3dc5d480630f2a 0x285c14982dd1786 0x10040c186030f3e 0x10d434d827f0132))) (q (q (w 0x285c3ca88fd0666 0x2f0c02086030f3e 0x2f2069c0b51752 0x12a436f873f02e2) (w 0x2dc210840107fe 0xe54059832b0c0e 0x1c5456880d310ea 0x1a9c50b88fd115a)) (q (w 0x180c3cf87950f3a 0x5e400d81c7016a 0xcac43440b5886a 0x1f6c38a80c11c5a) (w 0x124c3ce84d10f6a 0x31ac2438489092e 0x21b430e8e3b0bf6 0x4c51181770286)))))) (q (q (q (q (q (w 0x2d600d80b50312 0x2b201ac0350285 0x9ec5ef40ad8212 0x379c05682eb0526) (w 0x1394301879f142e 0x2b605a801b038e 0x1d423384150069 0x36242df80110012)) (q (w 0x14c413c8abd0ade 0x17ec00d81c70bf2 0x199c5d781fc806b 0x2cc19581431092) (w 0x17ec3ca803510d2 0x4c05a8049015a 0x92406240358036 0xaba056c167011a))) (q (q (w 0xa0c14f80b5838e 0x1e40838e20816f 0x6a05ec35d0392 0xd601a80b7816e) (w 0x219400d801301f9 0x16d41cc40c1806a 0x3161f28c711132 0x5c404cc5390131)) (q (w 0xf1439f83750ba2 0x31142558e2d0782 0x2b44635846f018a 0x217c00d81c71c76) (w 0x1e7c50b86a710b6 0x240438a8795115a 0x180c3cd87850f3a 0x30401a885907ce)))) (q (q (q (w 0x34e314803e8183 0x30606081078bf2 0x215c00d85550121 0x1b72048c0350182) (w 0x21ec0f9826303be 0x1e7c50b86ff0f56 0x1e7448087951176 0x50c08cc2eb0bfe)) (q (w 0x217c06088570122 0x31aa048c03510b2 0x242060cb8f1bb2 0x86c02141479bce) (w 0x604027828b019e 0x1f640b68bdf017a 0x285c48b8ad10f82 0x17ec3cf86ff0d4e))) (q (q (w 0x24400984e505d6 0x51c432801b038e 0x225410f40bd806a 0xb1c0ef862d0532) (w 0xfec2da85d10bb2 0x11b468a8a7707b2 0x28c16882190a42 0x33c03d815b02c2)) (q (w 0x2a407b810501fe 0x217c2fc8467182a 0x1e6c3c28793116e 0xbac48b87c102da) (w 0x1bfc50b8ad10fb2 0x13b42ff879f0d4e 0x219405e88570122 0xd400d81c7028e))))) (q (q (q (q (w 0x9c412c401b816e 0xd62e081c30142 0xab2048ce990cc5 0xad41588663070a) (w 0x2862f780918122 0x58c40383031285 0x2a6084831d07ae 0x17d402840b782d2)) (q (w 0x306408485ef056a 0x2f62d38d4080a3 0xa9202ec10900b9 0x620a3c0e91636) (w 0x5662f68623140e 0xa720a9c2e702a5 0x199c061415b84d6 0x6e5d0801a8187))) (q (q (w 0x21aa05bc4e5016d 0xd443b94173834a 0x1aa0c7c8b7113a 0x1e74480879f0d4e) (w 0xbbc4b7406b8c06 0x2e720cac79f0dfe 0x2dac0bd419d85ca 0x18742048e6705fa)) (q (w 0x1ec06741c38992 0x4cc23c41c980f2 0xf4417c807d077e 0x48c331834501ea) (w 0x1c5420485f90212 0x6c30e86030f3a 0x17e401f801300d2 0x59c06341e189f2)))) (q (q (q (w 0x4243318e7b0b6a 0x10d40bc80210fba 0x1874301879b0f0a 0x17e401f801300d2) (w 0x95a034c4f903c2 0x31e1008283053e 0x1a603483650035 0xac20f0c1c909c1)) (q (w 0x68c2a440a18142 0x5ee17e817a83e3 0xadc1ae828b019d 0x7de0e3820108b6) (w 0x6c03481fd8812 0xce45808018840f 0x81c109c0eb1792 0x19ba10cc01b05f2))) (q (q (w 0x1cf471685d10132 0x198c25587b50b6a 0x2444062846f00ce 0x1f7c1f389c718d6) (w 0x2b44103801d0432 0x5e40e38409082e 0x1e7c50b86a7086a 0x240438a8795115a)) (q (w 0x180c3cd87850f3a 0x6c03480fd0c3a 0x84c0fe40998026 0xbe404c8ad10fba) (w 0x285c3538069038e 0xfc00d86030f3e 0xa343aa40998bf2 0x3f6301879d1202))))))) (q (q (q (q (q (q (w 0x41c04c83570245 0xd9400d80690812 0x3bc06340998036 0x42c2148485019e) (w 0x1a404c81c7053e 0x4409340698036 0x3d4115836302ca 0x31e0758b268133)) (q (w 0x282083c6f302f5 0x37843da41278212 0x13e45d0806882cb 0x5ee6c28bc880d3) (w 0x2d7c04885ad0241 0x187415a81c70476 0x24600981ef040a 0x34ec182844b03dd))) (q (q (w 0xad20fecc2511f2 0x11ac02e8109038e 0x7f6009861d03fa 0x42422a81c71a71) (w 0xa6c23584f900ba 0x24202ec61d03fa 0x24600981ef060a 0x121c20b84fd00b9)) (q (w 0xa6c27c812680bb 0x105c02e889b02aa 0xfa45fb405d892a 0x34820aac7cb0fee) (w 0xb843e582e30e22 0x42409185b5068a 0x13e430e84090cc6 0x218c58080190502)))) (q (q (q (w 0x18a462280130772 0x7f602e88930252 0x70c3e58afb039d 0x4c0908b010032) (w 0x7f41c9839d0742 0x120e7c05d10c6 0x1a2466e82a90392 0x15fc29981ef036a)) (q (w 0x228412d85a70b5a 0x4c30e83170632 0x1d741288004836b 0xd142cc818300c2) (w 0x4c5108bbd1c8e 0xa541898b7e800b 0x9ec15480050526 0x1a2466e81c9019e))) (q (q (w 0x1874443857f0a66 0x15a2002c88f07ce 0x4fc138809d00f2 0x5ec5af875d0292) (w 0x6d404880050b4e 0x13f41bf82810402 0x4c431861d0812 0x4840e18018800b)) (q (w 0x1d6450b86ff000a 0x1d444bf874f115a 0xf9c28287530f0a 0x16009886302aa) (w 0x102427c8035020d 0x112407940798026 0xadc2f9828b0aea 0x71c0fb82010cae))))) (q (q (q (q (w 0x55403c80048123 0x73c236846f10c6 0x1630d805d090e 0x10dc1c185b116bd) (w 0x171c31f8099040a 0x17630e866307a2 0x29403d82490615 0xd404885610ace)) (q (w 0x48c331805d038e 0xba474087cb0c3a 0x4c3f384f9169e 0xe0c04b89d880bb) (w 0x2640e4800916be 0x6f403e843704e2 0x42407a85c70c7e 0x1e630e866307a2))) (q (q (w 0x48c03c81010121 0x1f2c27c8b4f00ba 0x1f9c17484fd1d02 0x114447b405d8812) (w 0x102402e8cc7085a 0x121c3f3849710c6 0x1994017405d800a 0x1424380798016)) (q (w 0x11e4078400580ba 0x117c60b8cc708a2 0x9e42a6405d8812 0x1427e803e80fb) (w 0x2c14d8126800b 0x16002803f89f2 0x25ba048c2730c1d 0x25e03b82eb14de)))) (q (q (q (w 0x6940024099800a 0x25bc16e825e813b 0x1a8c35287850dfa 0x26444d84fd13f6) (w 0x9da04cc487000a 0x389440540f18026 0x3acc1e082430096 0xf9c135863b13b6)) (q (w 0x1424380f10966 0x1604c800b1116 0x12025c00b00b9 0x4dc32f4005813a) (w 0x2c33481ad09ca 0x26642c805d88c2 0x276139829b0c25 0xdc08b40f190ea))) (q (q (w 0xb6c08d81c9019e 0x8140b38df9029a 0x4c0468249060a 0x59c27c80a8806f) (w 0xbac03887c50016 0x1430d803f0466 0x121c23089ce807f 0x1e4119403f807e)) (q (w 0x236025809880f3 0x121c3ee84a300f1 0x14243808d00ba 0xd94431403f807e) (w 0xfc002887d00bb 0x23619b81e280f3 0x2b41d181910391 0x26600981810492)))))) (q (q (q (q (q (w 0x13940e98051016d 0x14601f800510fa 0x3a043e588a70131 0x1b8444d82eb02d2) (w 0x1d204cc4e5009e 0x60415f828b0086 0x9e458b81c717be 0x1f2c45380130a62)) (q (w 0x221c17580991d02 0x1b8444d8169042a 0x1e402884e5009e 0x13e002803f10fa) (w 0x117466b813d0859 0x226c25188630812 0x21f424384e71b62 0xfc02787e7000a))) (q (q (w 0xfe1388e58800b 0xdc2027c2f30995 0x2e9a028c4dd09c6 0x1e6204845d018e) (w 0x26620083ff0a29 0x1f2c3fb83e912c5 0xb2c06487028153 0xc6c06d8115048a)) (q (w 0xba418b8c77025a 0xb84140866c816f 0x13e40b3819901ba 0x36c07b8013082e) (w 0x1ac405b87e70152 0x1d6437f86a7142e 0x224c43e83e7138e 0x179c0fc40a9800a)))) (q (q (q (w 0x27cc08a8041019a 0x218c4a4810f0836 0x1a9c50b88fd0152 0xf9c4e387590e9e) (w 0x161a054c87d000a 0x21f405480c780ee 0x4c10b40a9800a 0x336009837a8193)) (q (w 0xf3a06ec0130755 0x4c22040f38026 0x41e009856281eb 0x14ea084c0131bf1) (w 0x4c05241178026 0x46e0098284814b 0x572090c01305c1 0x4c0f741238026))) (q (q (w 0x49e37080a88027 0x107c0438003059d 0x1aac35b802511ea 0xb2c36d86d70d1e) (w 0x22a4552831704c6 0x1abc37b812d0262 0x226c0ea8a99109a 0x224c0028535024e)) (q (w 0x172001c7e705d2 0x221c093889b042a 0x218a001c0a90006 0x14403c40258cee) (w 0x6202ec0a9097a 0xc3460a815903d6 0x1f2c0b6871909ca 0x34b43d986ff122e))))) (q (q (q (q (w 0x12f402e88870b36 0xbac012840908ba 0x1400181271136 0x142c34f40038152) (w 0x2e9a03cc86313f6 0x11742048da709ce 0x13dc44d40878152 0x1f9c1748079010e)) (q (w 0x221a03cc003000a 0x143fa802500ba 0x49c44d80790006 0x9627c80a08007) (w 0x17650b86b1016d 0x21fa03cc2f503e9 0x268c21040878cee 0x257c557841a8143))) (q (q (w 0xd9c34f869d11fa 0x27c2054ca4d022a 0x23f4389841b0132 0x1dc050869f0d46) (w 0x36c07b80248133 0x1414d83e70016 0x186c04340258006 0x117c002802510b2)) (q (w 0x262050c00308c2 0x26142da81790152 0x142c16e83f7041e 0x199421a81150d3e) (w 0x21dc043809980ee 0x118405080c710b2 0xc005800508be 0x286139860c810f)))) (q (q (q (w 0x92014c6650051 0xa012c005018e 0x13e411840a98c36 0x8cc04a804b099e) (w 0xa6c6b2404b8006 0x21c01280a90096 0x19dc42e40958006 0x49e33b885881b7)) (q (w 0x21d2096c27319e2 0x4c643b885903b6 0x346272866901a1 0x254005812d0262) (w 0xc00280a90466 0x6204ac025010e 0x14627180510972 0xaf4014809910b1))) (q (q (w 0x2c43b80d511e6 0x21c04a804b0053 0x49c0018025000a 0xc00280290466) (w 0x1604a8025010e 0x21c002800b01a1 0x288c44840038006 0x3a2c638400590ba)) (q (w 0x1e0a012c3a1072e 0xa61358d2b0376 0xada025c02d1719 0xa440a440878472) (w 0x134432f85ef119e 0x3dc50b80b8812b 0x2542828e6d0eb2 0x127404b87e7038e))))))))) (q (q (q (q (q (q (q (q (w 0x218c0018871090e 0x25617583e71446 0x166403ec53100f9 0x1d2c45e88870306) (w 0xf9c04a80c7035e 0xbac27e866d08d2 0xc43882ed1136 0x17c3a64095911e)) (q (w 0x19ec6ec812f0d86 0x18f40368171145e 0x1b1c24d80fb01f2 0x25e1a5863b07ce) (w 0x198c62285b50049 0x9626884d309aa 0x282c3a6839d031d 0x224c04b80250a0a))) (q (q (w 0x21c41a583e7082e 0x9644d861d0006 0x1f9c04284c9006d 0x22dc23a80b70bc6) (w 0x1bfc3538a170d62 0x28d43ac874d0fee 0x224c44d8025138e 0xd2c31d83e709fa)) (q (w 0x43a012c00310e2 0x5c410e403781ca 0x179466a40859bb2 0x21428284d90eb2) (w 0xbac5a2803701f2 0xf9c1a5863b004a 0x9600188711126 0x1dfc29f83e518bd)))) (q (q (q (w 0x1dac4af86a7115a 0x198c09285b50ee2 0x3dc29684d10872 0x246a04cc0f901f6) (w 0x218a054c35107be 0x21c404a8025026a 0x26d46b440258006 0x2a7a04ac4030c42)) (q (w 0x9f413240b7804a 0x224c49c8bfb14f2 0x2dc05cc89b05d6 0x71c13c856e818f) (w 0x329c4ed40d18a62 0x19c4160826b03a6 0x5ac23d81630136 0xbac0018e810f96))) (q (q (w 0x21f427680b71136 0xdb464140d5804a 0x4542e887630f66 0x1a7c3c086e9142e) (w 0x166c175826d0526 0x201c13d86630b6a 0x221c3fa81c7056e 0x31c07b84ed01aa)) (q (w 0x2dc44d802510fa 0xb429040c7911e 0xec4311809f0fae 0x13b40b5847b1cf6) (w 0xd2c09580b901ee 0xbac063855510e2 0x21f400180b71136 0x10c238402d804a))))) (q (q (q (q (w 0xe0404f80eb0112 0x5ac27684bd1602 0x3dc3b581248173 0x2e43f386c704da) (w 0x221c29687f50b36 0xbac1a5812b005a 0xc43880b71136 0x21f427680c70aaa)) (q (w 0x1a1c18d402d804a 0x2a2c5b18d2a816f 0xa442da86710582 0x5dc10a88870cc6) (w 0x57a05cc00310e2 0x2e413a40c781ee 0x291c08f85f5018e 0xf6445383ef0c46))) (q (q (w 0x119c74085210f96 0x5a4276848705d6 0x5dc33b84a30fce 0xc438802d10c6) (w 0x2272012c02510fa 0x14da016c8b711ba 0x1a7c34e8937116e 0x31e26481088173)) (q (w 0x250401e833907e5 0x924021808b0336 0x22401f80c8807b 0xdfc2e34043807a) (w 0x1bfc353805c81ab 0x2ecc0c6405d8eb2 0x1744e340e585d2 0x392c17c405d812e)))) (q (q (q (w 0x2c117802f805e 0x25e01286650006 0x1d643a68a170059 0xf9c04b8d6f0a0a) (w 0xb60018025002a 0xba04bcd6f06c1 0xc00581d90cca 0x3812016c02d004a)) (q (w 0x3943ee402f89a2 0x940018015005a 0xbd424e8a9a805b 0x3b2072c3e716f2) (w 0x1e146468deb1c1e 0x185c30c85a112be 0x2d143a687530bba 0x12742838079117a))) (q (q (w 0x21ac43983e705ea 0x1e6012800b0006 0x39600580e51121 0x2a741f3889700b9) (w 0x9407283e705d2 0x373202ec02d00f2 0x984042801d0152 0xdc07b80f901f6)) (q (w 0xbac31d8b450536 0x1f841a587e3075e 0x9400187db0016 0x176016805d0fd2) (w 0x198c13980d50b5d 0x22c2f781d7047e 0x814124819b00f6 0xa6c00982610562)))))) (q (q (q (q (q (w 0x3dc3e28bb30016 0x134410486c70c86 0xbd400588770696 0x219c3ee802d0466) (w 0x1e602e80250006 0x1b8c158827b1a31 0x79403b8a610536 0xd3446380f7022a)) (q (w 0x21dc1a586c70172 0xb411980790016 0x9400188670fba 0x19d4127402d80ba) (w 0x39a407d80f9145e 0x1e6334809080bb 0x19a40d6809f19e5 0x118c041885680f7))) (q (q (w 0x13f400180150466 0x85442b4083804a 0xa6c04e8ab510d2 0x13f400180150466) (w 0x20c33481a7004a 0x2c001886d10d6 0x25aa041c2e9004a 0x1e400b408b8536)) (q (w 0x2ecc029829b0116 0x20c01282e90006 0xa6c1014053805a 0x25ba041c4fd0466) (w 0x14d416e81bb0df2 0x19ac0c582bd0a8a 0x2c3f0826b08c6 0x8cc0bb81d90106)))) (q (q (q (w 0x9400187db09fa 0x92041c053005a 0x1e43ef408b8116 0x22c3ec829b042a) (w 0x14c0168083004a 0x245c03d815a8117 0x1f8413581bb0df2 0xbac23184170016)) (q (w 0xb400187db0fea 0x94029808b0106 0x5ac04f8d0c80f7 0x19dc03884870f6e) (w 0x1f641758669035a 0x14c041808b00f6 0x21ca016c025005a 0x37f453d4015802a))) (q (q (w 0x309447084d10b32 0x224426483e70cca 0x4a029c00b10ee 0x1994423809701ee) (w 0x5401684c900a6 0x634012829b0006 0x4e0018025002a 0xfc04780bf04b1)) (q (w 0x59c1da80c904e2 0xfe0b382df0136 0x11c203dc6ed0241 0x1ec0758089007a) (w 0x18c03987cd02ce 0xd2c1b088b109a2 0xb4001801500a6 0x94009823307ce))))) (q (q (q (q (w 0x282c04c888880f7 0x17d42188325067a 0x98415880eb0bde 0x225c14d807b01ee) (w 0xc00a80530696 0x4c0128233005a 0x58409d894080f7 0x13ec051816704b6)) (q (w 0x2d84510867d073e 0x22dc4bf87850f9a 0x18c033806d00e6 0xee43a687510ea6) (w 0x12d44e38a37084a 0x8cc1a5807b090e 0x5401680530026 0x19ca009c003004a))) (q (q (w 0x1af46f884050046 0x22dc02f897f113a 0x1414020874d0ea2 0x8e1f3834b1306) (w 0x23e461282dd005d 0xb7453c402f8992 0x94017802c8083 0x5400589150026)) (q (w 0xbe0098003004a 0x16d443a852d0b19 0x23842cc8a7b0366 0x2c43b834b0cca) (w 0xb401782330992 0x4c0128003002a 0x119404e80168027 0x540bb8013005f)))) (q (q (q (w 0x216475d8003004a 0x4c432800b045e 0xc012801502ee 0x7c09f81fe8027) (w 0x12b4231866b0142 0x4fc0ba8446803f 0x19ac26184810a26 0x2c6c882bd08c6)) (q (w 0x4c019801f095a 0xc5200fc025005a 0x5c0d68c25017a 0x4c019802d0986) (w 0x9400a8177003e 0xac73140138006 0x7e07581a3067a 0x592011c02306c1))) (q (q (w 0x1bec45d87850446 0xae13789170dee 0x6ba019c22904c1 0x21a4029c471090e) (w 0x3ac04481f1007a 0x1f0c0b381c90066 0x21b431486e50056 0x4c14d82eb168a)) (q (w 0xae0128003005a 0x72416180eb0085 0xa6c3728bef0066 0x353418d824504ce) (w 0x1f0c3ac86ff02ce 0xf9c01581bf0a0a 0xbac016802510da 0x33a015c0030026))))))) (q (q (q (q (q (q (w 0x10e1308033820a 0x7c401e80531101 0x72402180eb0112 0x1b9474087c902ce) (w 0xb4012800b0536 0xf600982eb0c52 0xde01b80f90109 0xdc029c8d312b9)) (q (w 0xf400982eb168a 0x8c01e40378056 0x7a015c02b006e 0x1b941dc8043096a) (w 0x153a00fc8791a5e 0x3dc0d1833d1da2 0x7c37280950086 0x219c14d862904e6))) (q (q (w 0x9400588770006 0xac016801305d6 0x36dc48c807e803f 0x1e9c4af8124806f) (w 0x34bc04a862101ee 0x21d4296859b006e 0x219c268834b003e 0x2c43b88790006)) (q (w 0xac00982eb004a 0x640f08042803f 0x1f1458086e502ce 0x167c05b825b04de) (w 0x7c01ec39307c6 0x4c175802d0536 0x22ca00fc0250056 0x398c768806301ee)))) (q (q (q (w 0x9cc0d1833d0a9e 0x26d4696405f8536 0x166c01b84a7195a 0x74075805f10ea) (w 0xb409486e50086 0xa6c43c84170c52 0x2c43b834b003e 0xac009800310ce)) (q (w 0x37b4149401d804a 0x1db418d89250b96 0x1cdc37f8a171176 0x100c44e873b0e66) (w 0x7201bc2eb0c2e 0xb414d8037007a 0x2c43b801f05d6 0xc4338013004a))) (q (q (w 0x2c0b9401d8056 0x381200fc003004a 0x1dc175863b02fe 0x7e00e801f0026) (w 0x34bc1f1859f1251 0x1eb43c186211bc2 0xbac13587f50376 0x2c43b8879082e)) (q (w 0x285c45b83108057 0x1c5c38685b70b3e 0xd2c4f880291252 0x1fd413581bb0f06) (w 0x3bbc1068ca28053 0x1b44389876d03ba 0x16642e4873b0e6e 0x185c2018925113a))))) (q (q (q (q (w 0x37ba01bc26b00ee 0x129c31a840d0bbe 0xa41ee83e3006e 0x1fd40dd88750f5a) (w 0xd2c01582eb04d6 0x21dc43c84170252 0x7c00188670016 0x940168013003a)) (q (w 0x1bfc50b8286803b 0xbac1a586790e2e 0x134c5a28dd90e0a 0x7e1f382eb09aa) (w 0x9401686410039 0x25f40dd86f8803b 0x1443b402984d2 0x14c00f8022800b))) (q (q (w 0x18a400280f11446 0x854017401f8016 0xc240128465003e 0x7e0018013003a) (w 0x2ab402781b90fa1 0xa2403286d1142e 0x9ac43c885907fa 0xc24002801f1d76)) (q (w 0x18a4012800b0006 0x1600982eb003a 0x984082819704c1 0x17bc68b84fe803f) (w 0x13b456585250cc2 0x3602011c00b0cd2 0xc00b82730536 0xae002801d004a)))) (q (q (q (w 0x121c0b4829b0045 0xb4012802b0cee 0x3432011c013000a 0x1f0c015c09f02da) (w 0x1c433481ad090e 0x9400188570cee 0x4c175801d005a 0x1f22001c0050046)) (q (w 0x121c33481ad0056 0xbac00580db00e2 0x149430a89728057 0x5a43d684ed17c2) (w 0x6b40dd87c1013e 0xa613580290cd2 0x2e1c1ee85b70845 0x231449d838f01f2))) (q (q (w 0x123c032826b0696 0xac014867707fa 0xbac00e802d0006 0x8c00987f5000a) (w 0xdca001c0250016 0x524063400588ea 0x7245808035007e 0x1f6c3e184d10d0a)) (q (w 0x2b446ba8c6b090e 0x411e81c71c76 0x285c35380690c3a 0x1e143ce89010f3e) (w 0xc00d85fb0f36 0x454036805c8027 0x24043cf86a71786 0x7600185fb0f3a)))))) (q (q (q (q (q (w 0x3141a282c11111 0xf0c00e80fd18e2 0x1e5445683e7138e 0x1e143ce89010e2a) (w 0x71c00185fb0f36 0x105c009889110e6 0x17e403484690036 0x17ec3cd878514da)) (q (w 0x21c3ad40138006 0x61c00c83250452 0x1b9458083b91c5a 0x21ac3ed87b5038e) (w 0x6c08c800300d2 0x1c542fc806908d2 0x7b43cd878514da 0x271c2458c6b171e))) (q (q (w 0xc2fd879d1202 0x43ed40138026 0x285c0ef40238fd2 0x2e8400940258f3e) (w 0x31c407e40138006 0x1e4c1a58351003a 0x24044e383e70e2a 0x7600185fb0f3a)) (q (w 0x155433181670175 0x8c3e187410392 0x21cc30e80211aea 0x105c63584d1003a) (w 0x17e403484690036 0x1e6c3c28a6d1202 0x4c2fd879d07ce 0x18bc149401d8006)))) (q (q (q (w 0x1ed4646807f0bca 0x2e3c63589c70916 0x1e4c4af879f142e 0x1e6c3c28a6d1202) (w 0x8600185fb0f3a 0xf9c1ba83070181 0x240438a8793116e 0xd2c00185fb0f3a)) (q (w 0x1e14536801d0042 0xc00985fb0f36 0x765d080028027 0x945f740138026) (w 0x380c0f98317048a 0x91c43f887905d6 0x1e7c50b86ff00d2 0xc2fd87951176))) (q (q (w 0xf744f840138026 0x1c2ad4021868e 0x70415740078ab2 0x96175814e8047) (w 0xc0348de710e5 0xadc08082288053 0xa4c2cd827b10d2 0x1a40e382eb04da)) (q (w 0x74c049402b8006 0xac03b811101ee 0x285c35387950bf2 0x6c01485fb0f3e) (w 0x1a443580130006 0x172c003402b8006 0x179402d8ba304c6 0xbac13682930b42))))) (q (q (q (q (w 0x1e4c4af86ff0f2a 0xa40ef806910da 0xc2fd879f142e 0x1c0278024800f) (w 0x1e7c50b80130052 0x21b42fd879312be 0x1e001802b00d2 0x2b408388df0dd9)) (q (w 0x13b4372809f0392 0x1f340b48b01097a 0x1a9c0098ec10072 0x6c00085fb0f3e) (w 0xc5d08003000e 0xc5c587e0804b 0x1f45c587de8053 0x1da431985990052))) (q (q (w 0xa4c14b85e10306 0x1f22014c00305d6 0x60c03e402b9d82 0x3b0414b85990f8e) (w 0x1a9c3ca82eb04da 0xc2fd879f142e 0x1e54353802b0166 0xae00185fb0f3e)) (q (w 0x2b40f88033020d 0x2c04372809f0392 0x9b42cd888109da 0xb4a016c0030036) (w 0x1d420580a50492 0x1ea42df8de50022 0x9e406882c11b12 0x460e385310202)))) (q (q (q (w 0xa44056814900a9 0x2c0407081c9013e 0xbac14980d904f6 0x6c25e81290002) (w 0x4405980af0006 0x4c014802b005a 0x1e5445d879f142e 0x6c00384350bf6)) (q (w 0x600e80250006 0x31442f28c8d094d 0x9b416382930b3e 0x22dc3cf8a170f2a) (w 0x257c1a582cd0092 0xbac00185fb0f26 0x1642cd8b8a8023 0x1e5445d879f142e))) (q (q (w 0xbac00880030bf6 0x94003801309fa 0x13458240118002 0x278c2e485cf033a) (w 0x34bc30b832318a2 0x844f883e30622 0x2d8416680111dde 0x1c01280010696)) (q (w 0x22ec45b895f0e2a 0x1e543c9879d142e 0x4c27e85fb0f3e 0x1a443340018006) (w 0x82c03780188007 0xac423e86ec800f 0x31b2008c0010506 0xa3c0d48bc3038a)))))))) (q (q (q (q (q (w 0x4e5d08001053e 0xa3c23e80e7019d 0x4141829f0216 0x7046368bc28033) (w 0xa7c08680dd003b 0x4e5d080010026 0x117c04e82370465 0x48a010c0131136)) (q (w 0xa0c15d803b0206 0xa60778140804b 0x2434073808d10a5 0x21f43e78da708ba) (w 0xb6006888e8057 0xd60008033834a 0x64019c0130065 0x1024009802b0002))) (q (q (w 0x9200cc0010042 0x66000801908be 0xc944e389811be1 0xf9c216842f090e) (w 0x1f5c73380dc8043 0x17c420582a5135e 0x430e80210bea 0x3bc14f80428043)) (q (w 0x40d0802101ce 0x21c427e8469005a 0x4009889b0032 0x84022887c8043) (w 0x8600080131136 0x223a012c0010066 0x25bc57f86f90376 0x2f416e80dd13ee)))) (q (q (q (w 0x21f425d826b12ce 0x105c29a8021004a 0x4c44d801910e2 0xaec00840138002) (w 0x732008c0010026 0xae4139844d0002 0x45c00840198002 0xa8a008c0010026)) (q (w 0xa2009c21101ce 0x400940218002 0x2a1456b80508027 0x7144f7402588ba) (w 0x68400980cf0053 0x414f828308fa 0x84100402b9742 0x182010c45d004a))) (q (q (w 0x29c1af80070102 0x47406480ab0396 0x5a425e80df0296 0x214a003c001020a) (w 0xa7c009847d0062 0x401582830342 0x8406980108027 0x4a010c02b10e2)) (q (w 0xac006888f034a 0x51c42940258002 0x1b9425e8283000e 0x14a2003c00102d2) (w 0x12f4055811b001e 0x406f804b02d2 0x1a741fd8e0a801f 0x3774089833d0866))))) (q (q (q (w 0x1c066800f01ee 0x54c25e804b13ee 0x34447828301be 0x8421a801300ee) (w 0x4015802510fa 0x6ec37c82ab0fce 0x4420b853504d6 0x84006888f0026)) (q (w 0x64003c0010056 0x10ac49982fe801f 0xaba008c0010576 0x1a8c52e8aad036e) (w 0xa0c1358077022a 0x400780070576 0x3e0bb8014800f 0xa92009c0010545))) (q (q (w 0x415340158002 0x8600080de8033 0x3ba012c00101cd 0x4141402b8002) (w 0xce00081aa805b 0xe6a01bc00106d5 0x406640398002 0x9e00080268077)) (q (w 0x37201ec001061d 0x409c403f8002 0x116000824c8087 0xf52025c00101e5) (w 0x41c5404d8002 0x14600083f4809f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,123153423269974),(2,124833692403247459282239556),(3,1876181),(5,2040039),(6,15504023604),(7,136903559970901),(8,9187437901742870962184),(9,101167016476820),(10,103366039732372),(11,1121521665903853652),(12,103366442385556),(13,1736825),(14,101166814797864),(15,12349112360),(16,14295474325),(17,101167016566824),(18,14295408787),(19,16711647365),(20,828760197031731240),(21,14295408773),(22,179),(23,9187487472685859635240),(24,9150413797117268000808),(25,15369281669),(26,1117018609723121705),(27,16711647396),(28,2039958),(29,12685000861),(30,17181909224),(31,16980091054),(32,12683968534),(33,138001058594964),(34,125350835830825),(35,4612163455518998437929),(36,8120885333),(37,959367887646474397),(38,2039943),(39,103366442500229),(40,1761464),(53,4612231012262926278697),(60,1121522216397635624),(78,136904567357480),(88,1013430876934635680),(90,127005942497320),(97,139103321694260),(101,1116978477884440661),(103,9798992004),(107,1878069770600489020),(113,86321663098932),(116,86321663090740),(122,95669055627316),(134,125906698272808),(139,16980582452),(153,999885439006580878),(161,138552828133500),(162,1711436583985127484),(163,66497856856305024539598900),(169,8449410521610939695156),(171,911161651757067481314763309097),(183,186923486994517),(187,8322211925),(190,68726255427613),(194,1135023664799686749),(196,1008923972396122197),(201,1026938377012428841),(202,207266330812457),(207,90718635196456),(216,1026915284114505769),(226,11208286248),(232,1035923583015108649),(237,563006585048891477),(243,563006585048834077),(244,1139536064412590180),(253,1117010369560313872),(278,186922815889437),(281,138555176222816),(288,53332622893141),(291,1139533865389334624),(302,1139547059529613432),(313,136904835899432),(327,1031425479670136872),(333,16711622696),(335,12415565864),(349,16711622708),(350,128108541542441),(356,1121487026722865192),(362,228705666981956),(363,954848891298807869),(379,1711436584051908637),(415,229256563826773),(521,8449437545957482864692),(545,846777895552704564),(571,959370087072161844),(588,136904768684084),(646,1117010369560412188),(665,15436906723),(783,138551150108828),(831,32988100476936),(836,137454121820307),(838,3984960646214528458837),(850,3514649),(880,16980386007),(895,3547457),(905,3481929),(962,3481969),(1030,136904768757975),(1055,17181687931),(1117,3416445),(1139,463921344993206294),(1144,486444290798125097),(1150,3416405),(1161,6778789929),(1173,228704928890960),(1190,3514709),(1207,21475328041),(1274,563005484933226578),(1313,1157562008733712484),(1316,53332018757661),(1327,216195324518252552),(1373,1531292598487629853),(1380,423388948346871830),(1398,59378191638545),(1412,1711436586065502237),(1433,1135032458745126981),(1454,21476384809),(1488,991273),(1494,208915598639163),(1497,491561),(1519,14429864102),(1532,1612356293946564646),(1545,563005485268828220),(1548,14429913266),(1582,3407993),(1704,1153058409375604949),(1714,136904298913976),(1728,136904768757944),(1774,136349576364152),(1779,2072801),(1799,4095641104608263618604),(1805,24696938537),(1817,6936846556754924743105144284610582),(1832,12349489175),(1833,12349489273),(1838,37782843005098585406218318),(1872,11207573545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3d2029c0010825 0x422140558002 0x16e000811680b3 0x3202ec00108ed) (w 0x424c400d8002 0x18600082ba80bf 0x3a2031c00101c5 0x40cf40658002)) (q (w 0x1a6000829e80cf 0xa3a036c0010219 0x4164406f8002 0x1ce000815280e3) (w 0x30a03ac001028d 0x119404e40018002 0x8cc44d407b800e 0x50c007825c80fb))) (q (q (w 0x1fe00d8862801f 0x21c2040c00310f9 0xb472940838036 0x177c584408580d2) (w 0x21e47e88bb1576 0x8a044c06900a1 0x1fa011c069005a 0xbc03f408b800e)) (q (w 0x22a017c0070112 0xbe034802f00f2 0x3c0a1801d007d 0x224034806d000e) (w 0x35c62e401d805e 0x22403682dd0312 0x18d201fc02f003a 0x253426887b1107e)))) (q (q (q (w 0x21f40b78241092a 0xb74336803f10e2 0x74314808900da 0x1c00d403f805e) (w 0x14c018806280f3 0x1e4034806f005a 0x3dc7198ac88063 0x6dc5fc405387fa)) (q (w 0x167c70780530566 0x2eb431a863905ee 0x1ccc3b587b1028a 0x8b42518087129a) (w 0x21c444980310a1a 0xfc27e8079111e 0xb74006802d000e 0x74044806900da))) (q (q (w 0x22403d401d805e 0x741398d81003a 0x3a845ef401d80d2 0xbe00e826b005a) (w 0x15402b813300e5 0x74006802d03a2 0xcc0328014801b 0x187c0e84031805a)) (q (w 0xbc00380828067 0x740248034800f 0x32017c0070116 0xb415b816304a6) (w 0x19fc16e8030801b 0x3407b8ddd00ee 0x21f427680cb02d2 0x22c0bb8049005e))))) (q (q (q (q (w 0x9a003c01d000e 0x41407f80cf0082 0x9ac003803901ee 0x13c0674007803a) (w 0xac067400d80ba 0x19c009401d804a 0x29243f440138056 0x9600388651666)) (q (w 0x1c44381e91111 0x5411a81b0804f 0x1c010815100ea 0xabc019800c8057) (w 0x184016800b009a 0x33c0218688801b 0x12c014801d803a 0x155429980130046))) (q (q (w 0x6c0038069005a 0x740e282ae8053 0x1a401680130096 0xec00c40138046) (w 0x144041401980c6 0x1554299801300d2 0x1a400f401d800e 0xd2c1958004803f)) (q (w 0x8b4392872b0e26 0x2403380190fce 0x4c03f801d003e 0xa4443852d0046) (w 0x1c2aa853300d2 0x21405a888e800b 0x16002802d00d2 0xf9c24a80871255)))) (q (q (q (w 0x2600388750fbe 0xec01b805900e1 0x6601180050536 0x216c16b81851825) (w 0x16c009801910ca 0x1c002800b0a66 0x1d3c19f8008803b 0x61401283e70a0e)) (q (w 0x7420b805b0032 0x5a004c00509fa 0xa6c00988591aca 0x24002800b0a66) (w 0x79c3ee4013800e 0x76003887710ea 0x21a42518e5111cd 0x1c01688810fbe))) (q (q (w 0x76c72e868c803f 0xb543f087e30fb6 0x166c195817d067e 0x1f400e8d65003e) (w 0x24009805b0032 0x1400585f90536 0x5c21a8044800b 0x3542004c07f10b2)) (q (w 0x1c0058669057a 0x1140014013800a 0x21d2001c005000e 0x386c035819502ae) (w 0xc64162879b0f0a 0x1e7c37f896f04d6 0x1c00280030c06 0x1bf45ae80148007)))))) (q (q (q (q (w 0x44c52f86a50306 0x20200ac00504d6 0x660028007008a 0x21f200ec9130009) (w 0x9c00e887f048e 0x21fa00cc019086a 0x183c521801d00b6 0x640058061057a)) (q (w 0x221a00cc005000e 0xc003887d003a 0x4400640038032 0x6431480770006) (w 0x14004800504d6 0x2e840024009800e 0x346f3889a801b 0xac129803a8023))) (q (q (w 0x13b40b482b702c6 0x8425e801501ee 0x2eca00ac005005a 0x3400a87e705e2) (w 0x2403f80770022 0x20340c9400d800a 0x3400582bd0012 0x240098007000a)) (q (w 0x4c00b4011801a 0x240068011086a 0x3620b8009800e 0x224c000804700f9) (w 0x10d4443800309fa 0x3400480050036 0x1b8444d4001800e 0x5f4006801b0006)))) (q (q (q (w 0x6c00087e7110e 0x6003800d0012 0x119c47883d90161 0x2bb424381fb02da) (w 0xcac001859b13ea 0xff400d800f110e 0x2400280010106 0x27d2001c007001a)) (q (w 0xff4001850d0946 0x221c0008083001e 0x1c00680090036 0xb40308c188003) (w 0x119402f40038002 0x400582bd0006 0xe003800d000a 0x2c15e86690079))) (w 0x1c00280030002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h122 h123 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1057 21),(R u57 Z2074 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4141,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R Z1256 u27 27),(R u101 Z2320 101),Z3331⟩,⟨(R u79 Z551 79),Z1544,(R (R Z2456 u44 44) u64 64),Z3620⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R (R Z2696 u100 100) u120 120),Z3827⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4024,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R Z1337 u122 122),Z2347,Z3434⟩,⟨Z651,(R u101 (R u65 Z1703 65) 101),Z2483,Z3668⟩,⟨Z924,(R u37 Z1913 37),(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R (R Z2195 u44 44) u59 59),Z3193⟩,⟨Z403,(R (R Z1446 u76 76) u96 96),Z2370,Z3503⟩,⟨Z713,(R Z1761 u100 100),(R (R Z2567 u52 52) u58 58),Z3746⟩,⟨(R u91 Z967 91),(R u37 Z1969 37),(R u127 Z2850 127),Z3907⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,(R u32 Z1190 32),Z2255,(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨Z455,(R u32 Z1503 32),(R u79 Z2412 79),Z3560⟩,⟨(R (R u79 Z774 79) u95 95),(R Z1813 u100 100),Z2626,Z3778⟩,⟨Z1019,(R u36 Z2022 36),(R u57 Z2925 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1062 85),(R u121 Z2093 121),Z3097⟩,⟨⟨Z284,Z4146,Z284,Z284⟩,(R u121 (R u91 Z1274 91) 121),Z2330,Z3341⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1548 u96 96),Z2466,Z3641⟩,⟨Z897,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3832⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),Z2158,Z3158⟩,⟨(R u79 Z344 79),(R u91 Z1369 91),Z2353,Z3445⟩,⟨Z671,(R u36 Z1724 36),Z2487,Z3710⟩,⟨Z928,(R u101 Z1934 101),Z2797,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2201,(R Z3205 u122 122)⟩,⟨(R u1 Z417 1),(R u21 Z1458 21),Z2374,Z3509⟩,⟨Z719,(R u36 Z1771 36),Z2583,Z3756⟩,⟨Z972,(R u101 Z1986 101),(R u56 Z2862 56),Z3911⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4125,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1199 32),(R (R Z2274 u76 76) u100 100),(R u127 Z3296 127)⟩,⟨Z502,(R u32 Z1512 32),(R u127 Z2416 127),Z3568⟩,⟨(R u79 Z807 79),(R u36 Z1822 36),Z2636,Z3784⟩,⟨Z1035,(R u36 Z2029 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1068 85),(R u121 Z2106 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z289,Z4152,Z289,Z289⟩,(R (R Z1310 u28 28) u58 58),Z2339,Z3380⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R Z1579 u15 15) u27 27) u63 63),Z2474,Z3654⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R Z2168 u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨Z372,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2359,Z3458⟩,⟨(R (R Z697 u10 10) u16 16),Z1729,(R u121 Z2516 121),Z3716⟩,⟨Z932,(R u101 Z1938 101),(R Z2802 u120 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4094,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),Z2214,(R Z3210 u122 122)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),Z2382,Z3515⟩,⟨Z723,Z1782,(R Z2592 u122 122),Z3760⟩,⟨Z985,(R u101 Z1996 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3942⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4130,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1214,(R u37 Z2284 37),Z3318⟩,⟨(R Z506 u76 76),(R u32 Z1516 32),(R u79 Z2421 79),Z3612⟩,⟨Z830,(R (R u36 Z1840 36) u44 44),(R Z2644 u123 123),Z3792⟩,⟨Z1039,Z2052,(R u121 Z2942 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z300,Z4159,Z300,Z300⟩,Z1325,Z2343,Z3424⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2478,Z3661⟩,⟨Z920,(R u37 Z1908 37),Z2753,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),Z2188,(R (R Z3184 u58 58) u64 64)⟩,⟨Z387,(R u91 Z1422 91),Z2366,Z3495⟩,⟨Z705,Z1756,Z2560,Z3722⟩,⟨Z943,Z1958,(R u56 Z2813 56),Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1180 u95 95),(R Z2221 u123 123),(R u127 Z3251 127)⟩,⟨(R u65 Z443 65),(R u85 Z1493 85),(R (R Z2406 u15 15) u63 63),Z3522⟩,⟨(R u79 Z759 79),Z1809,(R (R Z2615 u52 52) u59 59),Z3764⟩,⟨(R (R Z1013 u28 28) u52 52),Z2011,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3950⟩⟩,⟨⟨⟨Z173,Z4135,Z173,Z173⟩,(R (R Z1234 u96 96) u120 120),(R u101 Z2304 101),Z3323⟩,⟨(R u12 Z516 12),Z1532,(R u127 (R u79 Z2427 79) 127),Z3616⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1873 37),Z2677,Z3820⟩,⟨(R u21 Z1046 21),(R (R Z2063 u100 100) u120 120),Z3052,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2076 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4142,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2322 101),Z3333⟩,⟨(R u91 Z554 91),Z1545,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3632⟩,⟨Z883,(R u101 Z1891 101),(R (R Z2698 u100 100) u120 120),Z3828⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4025,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),Z2145,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z335 79),(R Z1338 u122 122),Z2348,Z3436⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1704 65) 101),Z2484,Z3670⟩,⟨Z925,(R u37 Z1915 37),Z2770,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),Z2197,Z3198⟩,⟨Z404,Z1447,Z2371,Z3505⟩,⟨Z714,(R Z1762 u100 100),Z2574,Z3749⟩,⟨Z969,(R u37 Z1970 37),Z2851,Z3908⟩⟩,⟨⟨⟨Z141,Z4121,Z141,Z141⟩,(R u56 (R u32 Z1191 32) 56),Z2261,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨Z491,(R u32 Z1504 32),Z2413,Z3563⟩,⟨(R (R u79 Z775 79) u95 95),(R Z1814 u100 100),Z2627,Z3780⟩,⟨Z1024,(R u56 (R u36 Z2023 36) 56),(R u57 Z2926 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4005,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1064 85),(R u121 Z2096 121),Z3098⟩,⟨⟨Z285,Z4148,Z285,Z285⟩,(R u121 (R u91 Z1277 91) 121),Z2332,Z3372⟩,⟨(R u91 Z558 91),(R Z1549 u96 96),Z2467,Z3644⟩,⟨Z898,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1086 21),(R Z2164 u122 122),Z3167⟩,⟨(R u79 Z346 79),(R u91 Z1375 91),Z2354,Z3447⟩,⟨(R (R Z692 u10 10) u16 16),(R u36 Z1726 36),Z2488,Z3712⟩,⟨Z929,(R u101 Z1935 101),Z2798,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2203,(R Z3206 u122 122)⟩,⟨(R u1 Z420 1),(R u21 Z1461 21),Z2375,Z3510⟩,⟨Z720,(R u36 Z1773 36),(R Z2588 u122 122),Z3757⟩,⟨(R u91 Z979 91),(R u101 Z1987 101),(R u56 Z2863 56),Z3915⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4126,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2275 u76 76) u100 100),Z3302⟩,⟨Z503,(R u32 Z1513 32),(R u79 Z2417 79),Z3569⟩,⟨(R u79 Z812 79),(R u36 Z1825 36),Z2639,Z3786⟩,⟨Z1036,(R u56 (R u36 Z2030 36) 56),(R u121 Z2939 121),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1069 85),(R u121 Z2109 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z290,Z4156,Z290,Z290⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2340,Z3399⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1608 32),Z2475,Z3656⟩,⟨Z904,Z1905,(R u101 (R u85 Z2742 85) 101),Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R Z2169 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨(R Z378 u16 16),(R (R u91 Z1391 91) u123 123),Z2361,Z3488⟩,⟨Z698,Z1732,Z2537,Z3718⟩,⟨Z933,(R u101 Z1939 101),(R Z2803 u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4098,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),(R Z2217 u123 123),(R u127 Z3239 127)⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),Z2383,Z3517⟩,⟨(R u79 Z752 79),Z1785,(R Z2593 u122 122),Z3761⟩,⟨Z989,(R u101 Z1997 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4131,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1220,(R u37 Z2287 37),Z3319⟩,⟨(R Z507 u76 76),Z1518,(R u127 (R u79 Z2424 79) 127),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z2645 u123 123),Z3816⟩,⟨Z1040,(R (R Z2058 u100 100) u120 120),(R u121 Z2943 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4017,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3129 u63 63)⟩,⟨⟨(R u79 Z331 79),Z4165,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1326,Z2344,Z3427⟩,⟨(R u79 Z645 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2479,Z3663⟩,⟨Z921,(R u37 Z1909 37),(R u56 Z2764 56),Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R (R Z2191 u44 44) u59 59),Z3186⟩,⟨Z400,(R u91 Z1424 91),Z2367,Z3496⟩,⟨Z706,Z1757,(R (R Z2562 u52 52) u58 58),Z3724⟩,⟨Z946,(R u37 Z1959 37),(R u56 Z2816 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R Z2222 u123 123),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u65 Z446 65),(R Z1496 u95 95),(R (R Z2408 u15 15) u63 63),Z3524⟩,⟨(R u79 Z761 79),Z1810,(R (R Z2616 u52 52) u59 59),Z3774⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2016 36),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3951⟩⟩,⟨⟨⟨Z179,Z4136,Z179,Z179⟩,Z1235,(R u101 Z2310 101),Z3325⟩,⟨(R u12 Z521 12),Z1533,(R u127 (R u79 Z2428 79) 127),Z3617⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1875 37),Z2682,Z3823⟩,⟨(R u21 Z1049 21),Z2064,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u57 Z2080 57),Z3095⟩,⟨⟨Z247,Z4143,Z247,Z247⟩,(R u121 Z1268 121),Z2325,Z3337⟩,⟨(R u91 (R u79 Z555 79) 91),Z1546,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3635⟩,⟨Z894,(R u101 Z1892 101),(R (R Z2699 u100 100) u120 120),Z3829⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4026,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1083 21),Z2154,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z336,(R Z1339 u122 122),Z2349,Z3437⟩,⟨(R u79 Z660 79),Z1712,Z2485,Z3707⟩,⟨Z926,(R u101 Z1932 101),Z2778,Z3870⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2198,Z3200⟩,⟨Z405,(R u21 Z1449 21),Z2372,Z3506⟩,⟨Z717,Z1765,Z2579,Z3752⟩,⟨(R u91 Z970 91),(R u37 Z1972 37),(R u127 Z2852 127),Z3909⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4122,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u32 Z1193 32),(R (R Z2271 u76 76) u100 100),(R u127 Z3291 127)⟩,⟨Z492,Z1507,(R u127 Z2414 127),Z3564⟩,⟨(R (R u79 Z776 79) u95 95),(R Z1815 u100 100),Z2630,Z3782⟩,⟨Z1026,(R u56 Z2025 56),(R u57 Z2927 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1065 85),(R u121 Z2100 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z287,Z4149,Z287,Z287⟩,(R u121 Z1280 121),Z2333,Z3375⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R Z1550 u96 96),Z2472,Z3652⟩,⟨Z899,(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R Z2166 u122 122),Z3168⟩,⟨(R Z349 u69 69),(R u91 Z1381 91),Z2356,Z3449⟩,⟨(R (R Z694 u10 10) u16 16),(R u36 Z1727 36),(R u57 Z2490 57),Z3713⟩,⟨Z930,(R u101 Z1936 101),Z2799,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4090,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),Z2205,(R Z3207 u122 122)⟩,⟨(R u1 Z421 1),(R u21 Z1462 21),Z2376,Z3512⟩,⟨Z721,(R u36 Z1774 36),(R Z2589 u122 122),Z3758⟩,⟨(R u91 Z980 91),(R u101 Z1988 101),(R u56 Z2869 56),Z3916⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4127,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u56 Z1201 56),Z2276,(R (R Z3316 u96 96) u120 120)⟩,⟨Z504,(R u32 Z1514 32),(R u127 (R u79 Z2418 79) 127),Z3570⟩,⟨Z818,(R u36 Z1831 36),(R Z2641 u123 123),Z3789⟩,⟨Z1037,(R u56 Z2031 56),(R u121 Z2940 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1073 85),Z2112,Z3105⟩,⟨⟨Z291,Z4157,Z291,Z291⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2341,Z3403⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2476,Z3658⟩,⟨Z906,(R u37 Z1906 37),(R u101 (R u85 Z2745 85) 101),Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),Z2170,(R (R Z3181 u58 58) u64 64)⟩,⟨(R Z379 u16 16),(R (R (R u91 Z1392 91) u95 95) u123 123),Z2362,Z3489⟩,⟨Z702,(R Z1737 u33 33),Z2541,Z3719⟩,⟨Z934,(R u101 Z1941 101),Z2806,Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1168 85),(R Z2219 u123 123),(R u127 Z3240 127)⟩,⟨(R u65 Z440 65),(R u85 Z1482 85),Z2387,Z3519⟩,⟨(R u79 Z754 79),(R Z1791 u33 33),Z2594,Z3762⟩,⟨Z1001,(R u101 Z1998 101),(R u56 (R Z2882 u52 52) 56),Z3944⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4133,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2291 37),Z3321⟩,⟨(R Z509 u76 76),Z1519,(R u127 Z2425 127),Z3614⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2646 u123 123),Z3817⟩,⟨Z1041,(R (R Z2060 u100 100) u120 120),(R u121 Z2944 121),Z3992⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,(R u21 Z1078 21),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z332,Z1328,Z2345,Z3432⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1692 65) 101),Z2480,Z3665⟩,⟨Z922,(R u37 Z1910 37),(R u56 Z2765 56),Z3863⟩⟩,⟨⟨⟨Z87,Z4044,Z87,Z87⟩,(R u85 Z1112 85),(R (R Z2193 u44 44) u59 59),Z3187⟩,⟨Z401,(R u91 Z1429 91),Z2368,Z3500⟩,⟨Z707,Z1758,(R (R Z2563 u52 52) u58 58),Z3742⟩,⟨(R Z957 u27 27),(R u37 Z1960 37),(R Z2832 u63 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1187 32),Z2250,(R u127 (R (R Z3259 u95 95) u123 123) 127)⟩,⟨(R u65 Z447 65),Z1500,Z2409,Z3525⟩,⟨(R (R u79 Z771 79) u95 95),Z1811,(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨(R (R Z1015 u28 28) u52 52),(R u56 (R u36 Z2017 36) 56),(R u57 Z2923 57),Z3952⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4138,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u57 Z1242 57),(R u101 Z2311 101),Z3327⟩,⟨(R (R Z538 u15 15) u27 27),Z1536,Z2435,Z3618⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2688,Z3825⟩,⟨(R u21 Z1052 21),(R u57 Z2067 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4003,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1061 85),(R u57 Z2083 57),Z3096⟩,⟨⟨(R Z270 u5 5),Z4145,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2329,Z3339⟩,⟨(R u79 Z556 79),(R Z1547 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3639⟩,⟨Z896,(R u101 Z1894 101),Z2700,Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1084 21),Z2156,(R u121 Z3150 121)⟩,⟨(R u79 Z343 79),(R Z1340 u122 122),Z2351,Z3439⟩,⟨(R Z669 u69 69),(R u36 Z1723 36),Z2486,Z3708⟩,⟨Z927,(R u101 Z1933 101),Z2796,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),Z2200,Z3204⟩,⟨Z406,(R u21 Z1455 21),Z2373,Z3508⟩,⟨Z718,(R u36 Z1770 36),Z2580,Z3754⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),(R Z2855 u120 120),Z3910⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4124,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2273 u76 76) u100 100),(R u127 Z3293 127)⟩,⟨Z495,(R u32 Z1511 32),(R u79 Z2415 79),Z3566⟩,⟨(R u79 Z805 79),(R u36 Z1819 36),Z2632,Z3783⟩,⟨Z1033,(R u56 (R u36 Z2028 36) 56),(R u57 Z2928 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1066 85),(R u121 Z2102 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z288,Z4151,Z288,Z288⟩,Z1288,Z2335,Z3378⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R Z1552 u96 96),Z2473,Z3653⟩,⟨Z901,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R Z2167 u122 122),Z3178⟩,⟨Z353,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2358,Z3456⟩,⟨(R Z695 u16 16),(R u36 Z1728 36),(R Z2511 u33 33),Z3715⟩,⟨Z931,(R u101 Z1937 101),(R Z2800 u120 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4093,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2211,(R Z3209 u122 122)⟩,⟨(R Z429 u10 10),(R u21 Z1467 21),Z2379,Z3514⟩,⟨Z722,(R u36 Z1775 36),(R Z2591 u122 122),Z3759⟩,⟨(R u91 Z982 91),(R u101 Z1995 101),(R u56 Z2875 56),Z3941⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4128,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u56 (R u32 Z1202 32) 56),(R u37 Z2278 37),Z3317⟩,⟨Z505,(R u32 Z1515 32),(R u127 Z2420 127),Z3610⟩,⟨(R (R Z829 u76 76) u96 96),(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z2642 u123 123),Z3791⟩,⟨Z1038,Z2046,(R u121 Z2941 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2117,(R u57 Z3111 57)⟩,⟨⟨(R Z298 u69 69),Z4158,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2342,Z3410⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2477,Z3660⟩,⟨Z908,(R u37 Z1907 37),(R u101 (R u85 Z2746 85) 101),Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),Z2183,(R Z3183 u58 58)⟩,⟨Z381,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2365,Z3491⟩,⟨Z703,Z1755,Z2551,Z3721⟩,⟨Z936,Z1957,(R u56 Z2812 56),Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1171 85),(R Z2220 u123 123),(R u127 Z3245 127)⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),(R Z2403 u63 63),Z3521⟩,⟨(R u79 Z755 79),Z1808,Z2613,Z3763⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z2000 101),(R (R u56 Z2883 56) u64 64),Z3948⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4134,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R (R Z1233 u96 96) u120 120),(R u37 Z2296 37),Z3322⟩,⟨Z512,Z1520,(R u79 Z2426 79),Z3615⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2675,Z3818⟩,⟨(R u21 Z1044 21),(R (R Z2062 u100 100) u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1080 21),(R (R Z2142 u10 10) u58 58),(R u121 Z3137 121)⟩,⟨Z333,(R Z1336 u122 122),Z2346,Z3433⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1698 65) 101),Z2482,Z3666⟩,⟨Z923,(R u37 Z1911 37),(R u56 Z2767 56),Z3864⟩⟩,⟨⟨⟨Z88,Z4045,Z88,Z88⟩,Z1128,(R (R Z2194 u44 44) u59 59),Z3192⟩,⟨Z402,Z1435,Z2369,Z3501⟩,⟨Z709,(R Z1760 u100 100),(R (R Z2565 u52 52) u58 58),Z3745⟩,⟨(R Z962 u27 27),(R u37 Z1961 37),(R u127 Z2849 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1189 56),Z2252,(R u127 (R (R Z3260 u95 95) u123 123) 127)⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),(R u127 Z2411 127),Z3559⟩,⟨(R (R u79 Z773 79) u95 95),(R Z1812 u100 100),(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨Z1017,(R u56 Z2019 56),(R u57 Z2924 57),Z3953⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4139,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u57 Z1245 57),(R u101 Z2316 101),Z3328⟩,⟨(R u91 (R u79 Z550 79) 91),Z1543,Z2437,Z3619⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R (R Z2694 u100 100) u120 120),Z3826⟩,⟨(R u21 Z1053 21),(R u57 Z2070 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
