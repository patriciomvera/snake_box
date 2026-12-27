import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2748102 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228341811) (lf 7382630448) (lf 57349)) (node (lf 1543675923) (lf 6912925767) (lf 3211559) (lf 1543675923)) (node (lf 1368227) (lf 123709085556881) (lf 123154966773776) (lf 1368227)) (node (lf 11879686285) (lf 53332690051105) (lf 1925174) (lf 11879686285))) (node (node (lf 873787397950718084) (lf 8389107765) (lf 68726792364093) (lf 873787397950718084)) (node (lf 10182981046450943836164) (lf 647235) (lf 3326271) (lf 10182981046450943836164)) (node (lf 125906229502117) (lf 120960574849172) (lf 876572) (lf 125906229502117)) (node (lf 1450033) (lf 59930162520101) (lf 14227783764) (lf 1450033))) (node (node (lf 4764917767) (lf 1432179320012849198) (lf 3195139) (lf 4764917767)) (node (lf 14563844233) (lf 6241755205) (lf 3211615) (lf 14563844233)) (node (lf 26940786663461) (lf 1810525) (lf 1925283) (lf 26940786663461)) (node (lf 3959857203) (lf 60480052314150) (lf 15772418144) (lf 3959857203))) (node (node (lf 11342585993) (lf 1630403) (lf 3277077) (lf 11342585993)) (node (lf 104464343318678) (lf 16040730831) (lf 3342703) (lf 104464343318678)) (node (lf 876589) (lf 68725718491165) (lf 13087703092) (lf 876589)) (node (lf 103366442524820) (lf 68726792429645) (lf 103366442524820) (lf 103366442524820)))) (node (node (node (lf 548871) (lf 12819341499) (lf 1007667) (lf 548871)) (node (lf 10403094675) (lf 13826056386) (lf 3326247) (lf 10403094675)) (node (lf 29139809902597) (lf 5704933395) (lf 138548129792016) (lf 29139809902597)) (node (lf 15906349229) (lf 53332622835744) (lf 704579) (lf 15906349229))) (node (node (lf 2483200005) (lf 33538661785629) (lf 68726725247036) (lf 2483200005)) (node (lf 12147925125) (lf 12175328519692063703106) (lf 3293509) (lf 12147925125)) (node (lf 25841275035655) (lf 51682885648406) (lf 12080930868) (lf 25841275035655)) (node (lf 3288703017) (lf 59380406698020) (lf 14227955796) (lf 3288703017))) (node (node (lf 11208302727) (lf 4228259873) (lf 3260675) (lf 11208302727)) (node (lf 972878685320429704) (lf 15906513101) (lf 3318163) (lf 972878685320429704)) (node (lf 22542538801160) (lf 68725718605909) (lf 11274838056) (lf 22542538801160)) (node (lf 92484965266054652776169490) (lf 893035) (lf 15772450916) (lf 92484965266054652776169490))) (node (node (lf 9731956871) (lf 6778691653) (lf 3277079) (lf 9731956871)) (node (lf 6509830173) (lf 6510223439) (lf 3277179) (lf 6509830173)) (node (lf 1417379) (lf 123709890978005) (lf 125356405981236) (lf 1417379)) (node (lf 34638307680295) (lf 1067481769849749676) (lf 34638307680295) (lf 34638307680295)))) (node (node (node (lf 1204357) (lf 4094124085) (lf 67076786634802) (lf 1204357)) (node (lf 29139004465171) (lf 5436383241) (lf 3260715) (lf 29139004465171)) (node (lf 55528894341157) (lf 51132995510293) (lf 442396) (lf 55528894341157)) (node (lf 7449485359) (lf 1013430876934635680) (lf 15301640259) (lf 7449485359))) (node (node (lf 13221601413) (lf 95509714816837451367415836) (lf 140754468700348) (lf 13221601413)) (node (lf 1237015) (lf 1925325) (lf 3244363) (lf 1237015)) (node (lf 56627600613383) (lf 15034163412) (lf 14228414548) (lf 56627600613383)) (node (lf 3288670225) (lf 129757943210148) (lf 15301640278) (lf 3288670225))) (node (node (lf 2751537159) (lf 4161142816) (lf 3350935) (lf 2751537159)) (node (lf 14698111123) (lf 15906611405) (lf 3309923) (lf 14698111123)) (node (lf 128104984289445) (lf 68725987057749) (lf 123156577386536) (lf 128104984289445)) (node (lf 29140480991253) (lf 1941739) (lf 16912449638) (lf 29140480991253))) (node (node (lf 13892706439) (lf 55531042021381) (lf 3178785) (lf 13892706439)) (node (lf 1843361) (lf 663629) (lf 10939924496) (lf 1843361)) (node (lf 1925307) (lf 139103322218701) (lf 548918) (lf 1925307)) (node (lf 34088551858214) (lf 7449927727) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 1335431) (lf 68723570860085) (lf 13946297033705294348346) (lf 1335431)) (node (lf 46731190509573) (lf 5369282568) (lf 3277107) (lf 46731190509573)) (node (lf 88255274414894044026257412) (lf 50583239688212) (lf 704540) (lf 88255274414894044026257412)) (node (lf 12819226791) (lf 6913040483) (lf 1597547) (lf 12819226791))) (node (node (lf 1543577607) (lf 138551150198956) (lf 17249050849) (lf 1543577607)) (node (lf 1252047976952643590) (lf 1053962173398220994) (lf 3178845) (lf 1252047976952643590)) (node (lf 88859811084653856798556166) (lf 8255152219) (lf 15302156388) (lf 88859811084653856798556166)) (node (lf 97318524493969) (lf 61029808136231) (lf 16912449622) (lf 97318524493969))) (node (node (lf 9731907719) (lf 581699) (lf 3178765) (lf 9731907719)) (node (lf 51129505521685) (lf 7449747535) (lf 3342701) (lf 51129505521685)) (node (lf 8560118005452542083208) (lf 68725987057693) (lf 15771959336) (lf 8560118005452542083208)) (node (lf 29140413874196) (lf 7315693645) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 6493974569610265067656) (lf 954875284410613892) (lf 3195173) (lf 6493974569610265067656)) (node (lf 319523) (lf 6510223377) (lf 9664225296) (lf 319523)) (node (lf 7315267629) (lf 1576312652513886286) (lf 15033172022) (lf 7315267629)) (node (lf 12416622761) (lf 7449976881) (lf 12416622761) (lf 12416622761))))) (node (node (node (node (lf 155653) (lf 4228341787) (lf 7248412720) (lf 155653)) (node (lf 3422724115) (lf 5839052807) (lf 3227943) (lf 3422724115)) (node (lf 1351717) (lf 123159329751244) (lf 125353990062096) (lf 1351717)) (node (lf 12684992677) (lf 53332689952801) (lf 16912449590) (lf 12684992677))) (node (node (lf 1409359877) (lf 4094009373) (lf 68727664902236) (lf 1409359877)) (node (lf 12147925139) (lf 745551) (lf 3350935) (lf 12147925139)) (node (lf 125906229436549) (lf 990910679573102740) (lf 1925148) (lf 125906229436549)) (node (lf 3288719401) (lf 55531981545509) (lf 123159530176596) (lf 3288719401))) (node (node (lf 4765048839) (lf 1564859) (lf 3219847) (lf 4765048839)) (node (lf 828750302433935496) (lf 7315497029) (lf 3244383) (lf 828750302433935496)) (node (lf 22542605918217) (lf 53332555817045) (lf 16912769148) (lf 22542605918217)) (node (lf 3557187603) (lf 1908964) (lf 138553498501216) (lf 3557187603))) (node (node (lf 9887652997286160605188) (lf 1613893) (lf 3293461) (lf 9887652997286160605188)) (node (lf 104464343285902) (lf 14027448463) (lf 3252619) (lf 104464343285902)) (node (lf 483375) (lf 105180088500219139439820828) (lf 116560312827956) (lf 483375)) (node (lf 101167217803412) (lf 68726792429613) (lf 101167217803412) (lf 101167217803412)))) (node (node (node (lf 548883) (lf 12685107355) (lf 811091) (lf 548883)) (node (lf 10403111059) (lf 5436399685) (lf 3162411) (lf 10403111059)) (node (lf 55528894308389) (lf 6107619411) (lf 1335324) (lf 55528894308389)) (node (lf 15906218125) (lf 53332488618016) (lf 1597526) (lf 15906218125))) (node (node (lf 4630683653) (lf 68723570810925) (lf 139104127525053) (lf 4630683653)) (node (lf 14295408773) (lf 1695949) (lf 3342661) (lf 14295408773)) (node (lf 56628003282983) (lf 47834259308566) (lf 1335350) (lf 56628003282983)) (node (lf 3288703017) (lf 55531914428452) (lf 15772319828) (lf 3288703017))) (node (node (lf 11208351879) (lf 4094042145) (lf 3293443) (lf 11208351879)) (node (lf 972878685320413320) (lf 14027432077) (lf 3342687) (lf 972878685320413320)) (node (lf 26391030841352) (lf 51133398294557) (lf 13087604776) (lf 26391030841352)) (node (lf 1482805) (lf 909419) (lf 138553766936676) (lf 1482805))) (node (node (lf 113809185431687) (lf 5704818693) (lf 3293463) (lf 113809185431687)) (node (lf 6509830161) (lf 663631) (lf 3309947) (lf 6509830161)) (node (lf 1925293) (lf 139103322218715) (lf 12080431156) (lf 1925293)) (node (lf 34638307680279) (lf 1135037413930401964) (lf 34638307680279) (lf 34638307680279)))) (node (node (node (lf 1335429) (lf 4094124061) (lf 8389615707) (lf 1335429)) (node (lf 46731190509587) (lf 5369282628) (lf 3309867) (lf 46731190509587)) (node (lf 55528894275589) (lf 50583239802948) (lf 548892) (lf 55528894275589)) (node (lf 4228243495) (lf 1153045214430691488) (lf 15302418532) (lf 4228243495))) (node (node (lf 13221666949) (lf 139100906021045) (lf 139104060407996) (lf 13221666949)) (node (lf 47832446984211) (lf 1695939) (lf 3260747) (lf 47832446984211)) (node (lf 56628540203047) (lf 1794139) (lf 704547) (lf 56628540203047)) (node (lf 401449) (lf 127558718357668) (lf 835670) (lf 401449))) (node (node (lf 2751537157) (lf 4026925088) (lf 3178761) (lf 2751537157)) (node (lf 119859250946194) (lf 1695823) (lf 3342691) (lf 119859250946194)) (node (lf 128105521225897) (lf 53332555767837) (lf 125355600674856) (lf 128105521225897)) (node (lf 33538661720085) (lf 1958123) (lf 16912449643) (lf 33538661720085))) (node (node (lf 927837190414786694) (lf 97926681115943859833552900) (lf 3211553) (lf 927837190414786694)) (node (lf 15100813457) (lf 6510223437) (lf 92368640737296) (lf 15100813457)) (node (lf 1053944579064430754) (lf 1135030266232520908) (lf 1597494) (lf 1053944579064430754)) (node (lf 34088551858198) (lf 13503516619794991923246) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 1597575) (lf 68723570860061) (lf 2072701) (lf 1597575)) (node (lf 46732801187861) (lf 5369266184) (lf 3309875) (lf 46732801187861)) (node (lf 99517413531813) (lf 120960776315076) (lf 15033171996) (lf 99517413531813)) (node (lf 16040452263) (lf 106993846205060452603936802) (lf 1925315) (lf 16040452263))) (node (node (lf 2617319431) (lf 1564735) (lf 17249042656) (lf 2617319431)) (node (lf 1237139) (lf 5436448837) (lf 3244381) (lf 1237139)) (node (lf 88859811120685952352403462) (lf 6376087635) (lf 835619) (lf 88859811120685952352403462)) (node (lf 97318390276241) (lf 60480052543558) (lf 125359358771296) (lf 97318390276241))) (node (node (lf 11342520455) (lf 680003) (lf 3178773) (lf 11342520455)) (node (lf 51131384602653) (lf 6375989319) (lf 3211631) (lf 51131384602653)) (node (lf 8560118009301034123400) (lf 68725718556749) (lf 138549740404776) (lf 8560118009301034123400)) (node (lf 32988905898004) (lf 7315693613) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 7674566190327676371080) (lf 1026932878448541828) (lf 3227941) (lf 7674566190327676371080)) (node (lf 417827) (lf 663569) (lf 13087408144) (lf 417827)) (node (lf 4094009381) (lf 1576312102422495310) (lf 15301640246) (lf 4094009381)) (node (lf 12416614568) (lf 7449747505) (lf 12416614568) (lf 12416614568))))) (node (node (node (node (lf 548869) (lf 8254906427) (lf 1007715) (lf 548869)) (node (lf 3422740499) (lf 56630687948871) (lf 3260711) (lf 3422740499)) (node (lf 29140078370853) (lf 5839167571) (lf 9664512016) (lf 29140078370853)) (node (lf 15906218149) (lf 53332622934096) (lf 14227767363) (lf 15906218149))) (node (node (lf 2483101701) (lf 8389107757) (lf 68727664902204) (lf 2483101701)) (node (lf 14295408787) (lf 745539) (lf 3178821) (lf 14295408787)) (node (lf 1368103) (lf 52232641372183) (lf 16912449564) (lf 1368103)) (node (lf 3288719401) (lf 59930162274341) (lf 125358553464916) (lf 3288719401))) (node (node (lf 9597689991) (lf 1564847) (lf 3227907) (lf 9597689991)) (node (lf 972865490509791368) (lf 7315628109) (lf 3277151) (lf 972865490509791368)) (node (lf 26940786647049) (lf 68725987057755) (lf 98967321215016) (lf 26940786647049)) (node (lf 3959873587) (lf 1908904) (lf 15301656676) (lf 3959873587))) (node (node (lf 112161729912964) (lf 5704884293) (lf 3326229) (lf 112161729912964)) (node (lf 1318945) (lf 16040714383) (lf 3187075) (lf 1318945)) (node (lf 10994736881380318609442) (lf 105181121531399715726917660) (lf 12080300084) (lf 10994736881380318609442)) (node (lf 103366241058964) (lf 110016824868412175078228012) (lf 103366241058964) (lf 103366241058964)))) (node (node (node (lf 9518817198302440767492) (lf 12819325083) (lf 811059) (lf 9518817198302440767492)) (node (lf 84672462880915) (lf 4765294601) (lf 3195179) (lf 84672462880915)) (node (lf 55528088969221) (lf 5839151123) (lf 11274616860) (lf 55528088969221)) (node (lf 3288719399) (lf 141302345441489) (lf 15033172035) (lf 3288719399))) (node (node (lf 4630814725) (lf 68723570810909) (lf 140754468831452) (lf 4630814725)) (node (lf 14295670933) (lf 1679555) (lf 3162443) (lf 14295670933)) (node (lf 30239321546759) (lf 51682885550102) (lf 1335363) (lf 30239321546759)) (node (lf 3288702993) (lf 59380406452260) (lf 138552693194836) (lf 3288702993))) (node (node (lf 7305658333200028598407) (lf 4161241136) (lf 3318163) (lf 7305658333200028598407)) (node (lf 1270064574820999186) (lf 14832738501) (lf 3162467) (lf 1270064574820999186)) (node (lf 26391030824968) (lf 68725718605853) (lf 116559507521576) (lf 26391030824968)) (node (lf 33538661834789) (lf 876643) (lf 876646) (lf 33538661834789))) (node (node (lf 11745239183) (lf 6778560517) (lf 3195163) (lf 11745239183)) (node (lf 1297089471455658000) (lf 6510223439) (lf 3342715) (lf 1297089471455658000)) (node (lf 1532079) (lf 123709890928845) (lf 15772057652) (lf 1532079)) (node (lf 30239992635415) (lf 1957999) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 1597573) (lf 8389107771) (lf 8389615675) (lf 1597573)) (node (lf 46732801122323) (lf 43985163288584) (lf 3326251) (lf 46732801122323)) (node (lf 88253503491431971867082756) (lf 50583239802900) (lf 1597468) (lf 88253503491431971867082756)) (node (lf 7449468967) (lf 1153045214430625952) (lf 1597542) (lf 7449468967))) (node (node (lf 13221798021) (lf 139100905971885) (lf 1153060608667254972) (lf 13221798021)) (node (lf 47832446984199) (lf 1794255) (lf 3293515) (lf 47832446984199)) (node (lf 56628540137479) (lf 6376104027) (lf 1335382) (lf 56628540137479)) (node (lf 3288670225) (lf 129757741613220) (lf 876630) (lf 3288670225))) (node (node (lf 2751602697) (lf 1597507) (lf 3211529) (lf 2751602697)) (node (lf 51131384569883) (lf 5436465223) (lf 3195245) (lf 51131384569883)) (node (lf 128104984289417) (lf 68725987057741) (lf 11275124776) (lf 128104984289417)) (node (lf 32988906012708) (lf 1941613) (lf 16913358972) (lf 32988906012708))) (node (node (lf 2951695242168969052168) (lf 125908377247941) (lf 3244321) (lf 2951695242168969052168)) (node (lf 15100813457) (lf 53331750395921) (lf 98965710602256) (lf 15100813457)) (node (lf 3288703013) (lf 53332690034775) (lf 14227767350) (lf 3288703013)) (node (lf 30239925518358) (lf 131407344681134) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 1335443) (lf 4094074925) (lf 68727732019293) (lf 1335443)) (node (lf 46732801122309) (lf 647245) (lf 3178813) (lf 46732801122309)) (node (lf 99517145063557) (lf 120960776315028) (lf 15301640220) (lf 99517145063557)) (node (lf 12819226767) (lf 1876069) (lf 16912449603) (lf 12819226767))) (node (node (lf 4764803079) (lf 4228341815) (lf 3162371) (lf 4764803079)) (node (lf 1237127) (lf 6241787981) (lf 3277149) (lf 1237127)) (node (lf 95668787273890) (lf 8255168603) (lf 1335398) (lf 95668787273890)) (node (lf 97318457409704) (lf 60480052543526) (lf 15033221216) (lf 97318457409704))) (node (node (lf 9731907717) (lf 811075) (lf 3195157) (lf 9731907717)) (node (lf 51131384569877) (lf 7449731143) (lf 3285391) (lf 51131384569877)) (node (lf 385069) (lf 51132995575837) (lf 12080037940) (lf 385069)) (node (lf 103915996881045) (lf 8389501005) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 7674638256168252850312) (lf 5839118407) (lf 3260709) (lf 7674638256168252850312)) (node (lf 811043) (lf 6510223377) (lf 116557896908816) (lf 811043)) (node (lf 7315234853) (lf 1843297) (lf 835638) (lf 7315234853)) (node (lf 4094124083) (lf 7382859856) (lf 4094124083) (lf 4094124083))))) (node (node (node (node (lf 155655) (lf 4501284810151336230938) (lf 1007699) (lf 155655)) (node (lf 3025491222364862709779) (lf 56630687883271) (lf 3309863) (lf 3025491222364862709779)) (node (lf 55528357437477) (lf 6107603027) (lf 15771762704) (lf 55528357437477)) (node (lf 12684992653) (lf 53332622934048) (lf 14228676692) (lf 12684992653))) (node (node (lf 4630585349) (lf 8389107741) (lf 68727664771132) (lf 4630585349)) (node (lf 117110136283283) (lf 876635) (lf 3227973) (lf 117110136283283)) (node (lf 30239724216359) (lf 51682885648454) (lf 11275624488) (lf 30239724216359)) (node (lf 401455) (lf 59380406698052) (lf 14227914836) (lf 401455))) (node (node (lf 10134560903) (lf 4228358177) (lf 3252619) (lf 10134560903)) (node (lf 972878685320429716) (lf 3984911095072614285324) (lf 3293535) (lf 972878685320429716)) (node (lf 26391030841380) (lf 53332555816989) (lf 11274731560) (lf 26391030841380)) (node (lf 3691405331) (lf 1925227) (lf 15301697636) (lf 3691405331))) (node (node (lf 1171471) (lf 6778626117) (lf 3211543) (lf 1171471)) (node (lf 2214830097) (lf 1712209) (lf 3219847) (lf 2214830097)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 123157382692916) (lf 1433773)) (node (lf 846777897163456660) (lf 139104127590573) (lf 846777897163456660) (lf 846777897163456660)))) (node (node (node (lf 1106053) (lf 1548349) (lf 679987) (lf 1106053)) (node (lf 1220629) (lf 5436399625) (lf 3244331) (lf 1220629)) (node (lf 29140078338053) (lf 1744981) (lf 12080021532) (lf 29140078338053)) (node (lf 4228259887) (lf 1153045214430691536) (lf 15033983072) (lf 4228259887))) (node (node (lf 13221568645) (lf 68723570745373) (lf 140754468831420) (lf 13221568645)) (node (lf 117110136283269) (lf 1794253) (lf 3195211) (lf 117110136283269)) (node (lf 56628540153895) (lf 15101272277) (lf 1597603) (lf 56628540153895)) (node (lf 401453) (lf 129757943210180) (lf 15033172054) (lf 401453))) (node (node (lf 1122313) (lf 4161241120) (lf 3326211) (lf 1122313)) (node (lf 1270064576834273307) (lf 15906480325) (lf 3228003) (lf 1270064576834273307)) (node (lf 97318121808009) (lf 53332555767885) (lf 11274993704) (lf 97318121808009)) (node (lf 33538661834773) (lf 1007723) (lf 1925222) (lf 33538661834773))) (node (node (lf 13892722831) (lf 55531042086981) (lf 3326235) (lf 13892722831)) (node (lf 1319057) (lf 6510223437) (lf 9663905808) (lf 1319057)) (node (lf 1925295) (lf 139103322218709) (lf 138550545711156) (lf 1925295)) (node (lf 34638307581975) (lf 7449927759) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 33539064504349) (lf 8255135803) (lf 1204359)) (node (lf 29139004465157) (lf 4698177544) (lf 3227955) (lf 29139004465157)) (node (lf 88255274378863047984037892) (lf 46734747664404) (lf 14227767324) (lf 88255274378863047984037892)) (node (lf 7449600047) (lf 9445746396616225063072) (lf 1925187) (lf 7449600047))) (node (node (lf 1105927) (lf 103916332548268) (lf 17181819070) (lf 1105927)) (node (lf 1252030384766599174) (lf 1794243) (lf 3342667) (lf 1252030384766599174)) (node (lf 88858040197222780681601030) (lf 6241869907) (lf 15033720928) (lf 88858040197222780681601030)) (node (lf 401425) (lf 56631493189671) (lf 1925206) (lf 401425))) (node (node (lf 9740061023700435124228) (lf 565315) (lf 3260681) (lf 9740061023700435124228)) (node (lf 33537319477269) (lf 6376005711) (lf 3309933) (lf 33537319477269)) (node (lf 6789194545579406164104) (lf 53332555702301) (lf 11275165736) (lf 6789194545579406164104)) (node (lf 32988906012692) (lf 8389501029) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 114908697059465) (lf 125908377182341) (lf 3178789) (lf 114908697059465)) (node (lf 303139) (lf 794705) (lf 9664118800) (lf 303139)) (node (lf 4094042157) (lf 53332690001999) (lf 704566) (lf 4094042157)) (node (lf 34088551759894) (lf 7449976913) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 1597587) (lf 4094074909) (lf 68727731888189) (lf 1597587)) (node (lf 10182836931262867980292) (lf 745549) (lf 3277119) (lf 10182836931262867980292)) (node (lf 125906229469349) (lf 118761551593620) (lf 835612) (lf 125906229469349)) (node (lf 16040452239) (lf 59930162520133) (lf 16913031292) (lf 16040452239))) (node (node (lf 2617434119) (lf 4228309039) (lf 3187075) (lf 2617434119)) (node (lf 14563860617) (lf 7315529805) (lf 3342685) (lf 14563860617)) (node (lf 1384489) (lf 14765744282) (lf 1335403) (lf 1384489)) (node (lf 3691421747) (lf 56631426072614) (lf 15033262176) (lf 3691421747))) (node (node (lf 11342520453) (lf 1614019) (lf 3227925) (lf 11342520453)) (node (lf 87971266216078) (lf 7449862223) (lf 3309935) (lf 87971266216078)) (node (lf 483373) (lf 68725718556701) (lf 12080144436) (lf 483373)) (node (lf 103366442524836) (lf 8389500973) (lf 103366442524836) (lf 103366442524836))) (node (node (lf 1204243) (lf 6912860231) (lf 3309861) (lf 1204243)) (node (lf 1351843) (lf 123709085573265) (lf 9664380944) (lf 1351843)) (node (lf 7315365933) (lf 53332690051153) (lf 876598) (lf 7315365933)) (node (lf 8254890043) (lf 7382859824) (lf 8254890043) (lf 8254890043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9a20cc3cf0831 0xddc19345d78502 0xc1419445d9850a 0xefc20681f48bb7) (w 0x177e140832c8bbb 0xca22f0c40903e5 0x6fc0f945e3881e 0x179e18283148bcb)) (q (w 0x17a605d80bd0041 0xeea242c4dd0909 0x2b418e45eb8732 0x17be18283268bdb) (w 0x10c22f8c0f10189 0x5ca2f9c439046a 0x102c1d545f5848a 0x47c2e481728bef))) (q (q (w 0x10c22fcc0ff0236 0x139c23645fb8872 0x119e23380b688db 0x17f628780ad0a2d) (w 0x10ca2ffc1bf03b1 0x11aa300c34107aa 0x132425a444d889a 0x11ae0b282a90926)) (q (w 0x1252301c0a703c1 0xeaa24ac16508a2 0x7e42a34605881a 0xc1418b46078aba) (w 0x182e1ea84348c13 0x17a2249c49302c9 0x75a2f4c5350b16 0x42c0ea460d837e)))) (q (q (q (w 0x123c27184448c1f 0x6141f54611801a 0x5ca0c2c3af0766 0xf542014235846a) (w 0x18561a083208c27 0x119a11ac2330469 0x110e00684410886 0xea230bc1bf03a9)) (q (w 0x6fc0f84619880a 0x113e228844e8c37 0x1146189840b074d 0xc5230ec10b028d) (w 0x75a30fc3530136 0xbdc1c546218442 0x189611082528c47 0x1092313c2f70531))) (q (q (w 0x18ae110862987be 0x32316c2690625 0x15a2222c447088a 0xb0c211444784d2) (w 0x184630881648ad3 0xa4a317c40903ad 0x123c0b2463185ee 0x18ce20283a6891f)) (q (w 0x109a258c4b10551 0x18de1898635880e 0x187231cc2690525 0xd4c311463b8366) (w 0x18fe1a783128c7b 0x10f621f843d0019 0x7d221fc3530a21 0xd0418e4641837e))))) (q (q (q (q (w 0x103c1954643811e 0x191e11084248c8b 0x75c324c409084d 0x18f6074863c8c97) (w 0x1ea326c0510c4d 0x94a018c03100ba 0x664071464f8366 0x19461eb84228333)) (q (w 0x194e1ac80e9070d 0xc9a32ac1b104a5 0x3ac1c54657880e 0x3a4287465985fa) (w 0x197613183228cb7 0x100a32fc3d507fd 0xd7c316466185f6 0x76420683a88cc7))) (q (q (w 0x199e1af85e68ccb 0xcac334c40b0775 0x19b6036807c8cd7 0xef2337c35f0629) (w 0x102c1df46718732 0x19d609783c08ce7 0x109233bc4050775 0xf5c1d6467987ae)) (q (w 0x19f617d829a8cf7 0xd04218467f80aa 0x19cc19546818626 0x1a16140832a8d07) (w 0x32343c0ad063d 0x15414d444f889e 0x1a2e14083c08d13 0xa04346c399077d)))) (q (q (q (w 0x12402580788d1f 0x1a461b7831c8093 0xc7a349c09b0cdd 0x89c2884695805e) (w 0x89c28f46978b06 0x9a42e546998ba2 0x4f6080813c8d37 0xa221fac3d307e9)) (q (w 0x97c13c426184c2 0x9ee12f827a84f3 0xfaa144c3d107d1 0xf241f243e987a2) (w 0x4de07c813687cb 0x4e209dc0f90275 0x3ec0e4413981f2 0x72612b827281f7))) (q (q (w 0xfca08ac0f70229 0xf341cd42738796 0x45e07b81168737 0x3207bc0f70231) (w 0x110400641198896 0x36224800c87d7 0x5921f9c48b02c9 0x12440b24441891a)) (q (w 0x112624b80fa82cb 0x3ea225c49901f5 0x12b415440fb8936 0x123625782a88917) (w 0xaa2248c4b30551 0x12dc1544497896a 0x1266267839a8553 0xe6a24dc4d30735)))))) (q (q (q (q (q (w 0x13341cd44ad89a2 0x12be27484188737 0x1062259c4ed0831 0x13941f9441989d6) (w 0x122e272848a87e7 0x11721cdc4e50735 0x139c23c445d89ce 0x12d627384d488f3)) (q (w 0x11021f5c4e707d5 0x139c246444189ce 0x117e271845e891b 0x120a23dc4e308f5) (w 0x138c253448389c6 0x11262718448894f 0x11f224cc4e30931 0x137422b447d89ba))) (q (q (w 0x3626e800c88af 0x12420b2c4dd02c9 0x1324231449189ba 0x12a626484a888c7) (w 0x46225bc4c9098d 0x132424b41198992 0x128625184a0892f 0x1222237c4a308dd)) (q (w 0x128c23244898946 0x128e2cd802088cb 0x82159c2b30041 0x1664010425f84be) (w 0x95612a8020898f 0x82156c2ad0041 0x152c01042b7856e 0x13362c980208993)))) (q (q (q (w 0x82267c5870041 0x162c01044d18b3e 0x13562b9802089a7 0x8226ec5950041) (w 0x158401044e38b1e 0x139e27d802089cb 0xae2010c5150041 0x14bc15c401f803e)) (q (w 0x5600a82b889d3 0x13a200dc01b0571 0x150425142b98a82 0x131e29f84c68947) (w 0x126a12ac52d04a9 0x3f4256449b81fa 0xe6e07e839a895b 0x132224cc0fd0931))) (q (q (w 0x14e426644c98a4e 0x133e29884ce899b 0x134a268c54309a1 0x14ac26a44d38a6a) (w 0x137629e84dc89ab 0x1392271c53709c5 0x13c427344e58a52 0x86285802089cf)) (q (w 0xed2274c10b0cc9 0x752275c42907aa 0x1492276c10b0c0a 0x1842278c21f0442) (w 0x42427dc1c30382 0x94a285c1db03ae 0x6242184515843e 0x47c0f1452f8512))))) (q (q (q (q (w 0x1506131831e8a6b 0x152e05280ab0991 0x15860db83d70cc1 0x11122b9c2810ad5) (w 0xca4196830d0506 0x162e0db82508b0f 0x143a2c7c11d03c5 0x10b22c9c221044e)) (q (w 0xc6c167852f8a5e 0xc82167c36f085a 0x1024307459584c6 0xbdc20145998cf2) (w 0xea420284228b37 0x181617b829a8b3f 0x102c0f381030755 0x199618c8313011e))) (q (q (w 0x1a761ea83ed07fd 0x1a7e17682f30551 0x100a350c12f0ce1 0x52a300c38b0c02) (w 0xf2c1ff46a383de 0x135c1f246a58792 0x71c0f944d7892e 0x1aa604783168d4f)) (q (w 0xa22355c3430625 0x103c0f9428985a2 0x1ab608181e485a3 0x94a357c06901c5) (w 0x4bc1df46b18446 0x1ad609681f48d67 0x1ade21983410629 0xff235cc3d507f9)))) (q (q (q (w 0xe9a35dc3c90796 0x10942e946bd87ae 0x108a35fc3c9079e 0x71420846c1879e) (w 0x1b1620a84268d87 0x95c189421b8436 0xac1d646c784b6 0x1b2e1e683a88d93)) (q (w 0x11261008449091d 0x7da366c40d077d 0x7c2367c18f031a 0xf2436046d1831e) (w 0x1b4e1cc84108d83 0x11420bbc1770851 0x1b561f0845184de 0xefa362c2150d89))) (q (q (w 0x63433846d78082 0xb7c1dd46718322 0xfc36b46d985b6 0x1b6e11d81f08daf) (w 0x1b2236ec399074d 0xb141d646c9821a 0xb141d343ad8582 0x1b861cc86d68dbf)) (q (w 0x1042365c3c90d95 0x1092371c41d0742 0xa40a446338c66 0x7c00d84cc8dcb) (w 0x5e40bb44cd802a 0xf241e683a682ef 0x1ba611286108dcf 0xeaa375c413084d))))))) (q (q (q (q (q (q (w 0x6a424946ed821a 0x6c26946ef8346 0x1bc62db801f002a 0xefa24fc49f0481) (w 0x4bc1cc86a105ba 0xc7c166827a8de7 0x44053827b863a 0xb3613182968023)) (q (w 0xdea37ac1290295 0xc1c35546f7866a 0x1be61eb84028d57 0xe2217ac2f50715) (w 0x29c18f46fb85f2 0x1bfe09781468dfb 0xb6c1c447018206 0x942381c2e90526))) (q (q (w 0xf841d346718ce2 0x1b1c2c2470584ce 0x96412b82928e0f 0x1c2e36c83888e13) (w 0x1c3611f813303e1 0xeea387c13503e9 0x1c2c388c2d905aa 0x6b60d682528e17)) (q (w 0x1ca08ac17d0229 0x1ce07080df033a 0x1322070c3d707fd 0x19820cec0bb017a) (w 0xf5c3194713836e 0x1c5e13482968e2b 0xe2238cc2210e29 0x174065471b85ee)))) (q (q (q (w 0x3bc05e80c88e3b 0x9fc1dd471f80b2 0x11c065427f87de 0x19cc2eb4047818e) (w 0x1c8613483aa8ce7 0x5de112817704a5 0xcee19a833b0629 0xa5a2ccc2210b31)) (q (w 0x1612391c25704b2 0x22412a4725862e 0x95c12c86308e4f 0x1ca607486228c63) (w 0x1b1a395c0f10725 0x67c071472d86be 0x2ac393472f886e 0x17b619785ec8e4f))) (q (q (w 0x1cc612e8257074d 0x1c22399c4390859 0x1cc239ac39105ce 0x47c0f3473187ae) (w 0x7fc361473783f2 0x18c6318858c8d87 0x1ce612d82590655 0x23c062804f0529)) (q (w 0xa5612b82590c12 0x1c9c191802f0189 0xe4417382950b0a 0xa560278296805f) (w 0x15a39dc25704b2 0xde4262845705f6 0xa9400480050542 0x1cb404f400986fa))))) (q (q (q (q (w 0x10e4260859d08ba 0x2c00282a106f2 0x7ec0e5837d054a 0xa5c3848009027e) (w 0xa4a002c25704b2 0x30c002839505ce 0x95c12c86090e76 0x1614304808f0b0a)) (q (w 0x964193802f065e 0x1ce4058825704b6 0x16318858901e2 0xde420884b70831) (w 0x364127823d03d6 0x1824383872d01ba 0x97412b825b0542 0xc9c004c585054a))) (q (q (w 0xdf412d82590017 0xa5614a80c4805f 0x224289802f065e 0x1ce4058800504aa) (w 0x3c42c4825704b2 0x1c1a002c5710c62 0x75a017c341065e 0xa9604d82a1843e)) (q (w 0xd043634457837e 0x1cfe13b831e8e7b 0x3c414a474184aa 0x1cc42c887410116) (w 0x1cf42c2836f0b3a 0x14017825704b2 0x115c2af40058c62 0x95428985850152)))) (q (q (q (w 0x15c400280890e4e 0xbe12280e2800b 0x22607780610185 0xe42045c1b104a1) (w 0xc8a14ac2e70682 0x23c18f459186da 0x23c0eb472783ae 0x60410685f48e63)) (q (w 0x1a403d80e300fa 0xbe402784f901de 0x964384829705ce 0x2c412b85970a5a) (w 0x6fc15042f98e72 0x96c35480c48beb 0xbe42c446a984ae 0x3c439a4005800a))) (q (q (w 0x142c6836f065e 0x964005873885f3 0x15c417c851304b6 0x1622005c589000a) (w 0x183217cc0b10e72 0x1614056855f0b26 0x1cec06286a9011e 0x144a354c0f105f2)) (q (w 0xcbc396c5850e5a 0x1674002858d0d52 0x144a002c5710016 0x9642f787390012) (w 0xcbc2c2858906fa 0x39c12940098ae2 0x3d421c83968017 0xd0417382fb09f2)))))) (q (q (q (q (q (w 0x1cb42ce87070e12 0x13c06243978012 0x1a44354859c89f3 0x1aa62b88009072e) (w 0x1aa404780ad0e49 0x10da12bc25704b6 0x1dc03942e185c2 0x37c062804505c6)) (q (w 0x23c078839105f2 0x24002821f03ae 0x95c2af8513037e 0x13e439140058ae2) (w 0x3c42c487390162 0x167411681d7011e 0xe5c289800506de 0x157c2b881bf0012))) (q (q (w 0x3c41c8400584ae 0x11611286288013 0x1ce0db82fb0801 0x10a203bc1b30801) (w 0x96419342578442 0x8840ea42e384b6 0xe5e074851485f3 0x18c227cc0e9049d)) (q (w 0xd441894005800a 0x15c605881f48a27 0x532309c6130865 0xdbc18d46298362) (w 0x1aa61b787328c63 0x78a383c0ad03c5 0x7d2384c11f0146 0x7c26747238bc6)))) (q (q (q (w 0x1c962d5801b002a 0x1cb605180a9099d 0x7d411e80810c21 0xcaa308c1f10e1a) (w 0xcd41544733860a 0x65409b4735858a 0x113a39cc3bb077e 0x18da39dc095013a)) (q (w 0x834069463786a2 0x624104817281a7 0x75a0c4c431085a 0x34c06f420d89f6) (w 0x37e115842681a7 0xe1227dc331018d 0xb4221473d8516 0x75c0ed81bf0386))) (q (q (w 0x1ad408b44438622 0x123c08c847b016a 0x5f421447418926 0x67c17283f48e87) (w 0x8ac3a181d4833f 0x7d4021832a85cb 0xa041df43f5816a 0x1d1618286848e87)) (q (w 0x3e607e80f90e85 0x14ea07ec0af0b1d 0x10ca07cc53301f2 0x94c1a083d5041e) (w 0x3ac299c38b0806 0x10da17ec1b705fa 0xbdc200453b87da 0x1d1e1a885e68e87))))) (q (q (q (q (w 0x19723a4c1f90111 0x6e4336465d811e 0xb1415e84028cdb 0xd601a82788e97) (w 0x1262256c25d0959 0x97424d449984ba 0x97612e839a8937 0x1cd21cdc0ad0e59)) (q (w 0x7e4384472d8792 0x1b561ad86d48e13 0x135a167c439059d 0xd3c15444d78792) (w 0x44c0ec47358686 0x1d3e182862c8e9b 0x1cd23a8c12f03e9 0x3e431683170e76))) (q (q (w 0x1d5614083ba8ea7 0x165414947578732 0x13362e484cc8b2b 0xde23acc03b026d) (w 0xe9a3adc48d0982 0x1d76205826707b2 0x1d7e05981c703e9 0x1d861ad85690625)) (q (w 0xc4c213802b0dd1 0x9ca374c0f9062a 0x116c04f4763832a 0x13ea3b2c0f9087a) (w 0xb5c14c44fb83f2 0x3da2f7c27d0bde 0x2a438e476782ea 0xf5c30c86788e3b)))) (q (q (q (w 0x2cc05a87648c33 0x6340ca84008ed3 0x10040bc84d68ed7 0x894213476d87fa) (w 0x7c401f80b88edf 0x14d4008477183e6 0xbfc00a40a7814e 0xaf41c347738602)) (q (w 0x3e428547758712 0x10f607c843c8a17 0xfaa006c0f90019 0x3e422743eb81f2) (w 0x111607c8444889f 0x124a08cc0f90231 0x3e424a449381f2 0x123e07c848e892b))) (q (q (w 0x11021f9c0f907e5 0x3e40b2444181f2 0x161e07c858682cb 0x1122235c0f908d5) (w 0x3e4377444981f2 0x184607c86108ddf 0x832221c0f90885 0x3e439d420d81f2)) (q (w 0x3e607c87408e77 0x1d062358267074d 0x1dde08c84870271 0x124a3bcc4910979) (w 0x46423f477b8232 0x120c09b477d822e 0x6c2714137891e 0x1dfe2e0801f002a)))))))) (q (q (q (q (q (q (q (w 0x1bba3c0c44f0551 0x1e0e1278253047a 0x1e16174827d0525 0x11aa3c3c10b03b1) (w 0x10a420a841307c2 0x12e41b14789884e 0xa43be478b8916 0xc9a3c6c1d503ae)) (q (w 0x1cec24d478f84fa 0x119a3c8c2810506 0x5b411b446787d6 0x59424f416782ce) (w 0x127e08881d482db 0x12c23c9c0810ec9 0xc823cac37706ea 0xf4421740af815e))) (q (q (w 0xebc01a83b08f2f 0x129201ac3d10562 0x199c29143af87e6 0xf4c21b4799811e) (w 0x1e761ef846a8f37 0xa4a3cfc12f0295 0xcc13c47a18502 0xf4415881e7076a)) (q (w 0x9e61e8842c8067 0xac605887330b55 0x128a3d1c0b30651 0xcaa3d2c0a30152) (w 0x3a429147a788ce 0x17242fc83b08f53 0x17e61e8817102de 0x9343d5c2270a45)))) (q (q (q (w 0x1ebe10f85228f5b 0x16ac2ea83050d6d 0x148c04780ad044e 0x83c1e881f903c2) (w 0x2f405d84a28d6f 0x2b407e814f0186 0x16aa07ec1f90e0e 0x3942e780fd0e8a)) (q (w 0x16dc0d086b704a6 0x3f40f7868e81fb 0x173c2fc85810b6e 0x3f435b824c81fb) (w 0x1e2207ec5b70342 0xcf425783790702 0xcac1948411050a 0x7d409a8445061a))) (q (q (w 0x59424783990b2e 0x53e1e384410982 0x53c05a81ef0c21 0x75c11e81110226) (w 0xf1c126825303aa 0x6fc38681a10b2e 0x7520a7c7af0b9e 0x17241d881030f5e)) (q (w 0x3f42b681bf029e 0x3f61e885b70b02 0x128a0a7c23f08d5 0x1ade05d85f9823a) (w 0x1d160bd817f0751 0x17223c4c2210499 0x87424a4035806a 0x4740ac47b18422))))) (q (q (q (q (w 0x8e40ef411d80be 0x17220acc17102d6 0xf441d885b70d1e 0x19ce14086728f67) (w 0x4bc0a381030f65 0x173c2ac81a10b02 0x2d434140fd81fa 0x4bc3394683850e)) (q (w 0xcc05681e68ce7 0x1454129856d041e 0x1ea40a881a10786 0x5ac0b781bd02a6) (w 0x123a019c52301fa 0x10e40ac47b388f6 0x30c19782b08f6b 0x18342c042b18196))) (q (q (w 0x16dc14082b1011e 0x15b4110825301ca 0x5540a881530f6a 0x5ac21c81bd0baa) (w 0x3f42e781a102de 0x10da019c0330b82 0x7c207ec3d30476 0x1eb20a8c12f0d9a)) (q (w 0x54e01980fd0342 0xf44126820f085d 0x175401980fd0342 0x1254270403382a6) (w 0x55614085b682a7 0x11aa0b7c10303a9 0x103c2eb41bd87e2 0x1eb6097868e8d9b)))) (q (q (q (w 0x1ed61ed83d908d5 0x9323dbc12f0d15 0x9a418b47b98366 0x1ef61a283848f77) (w 0x4561d58115074d 0x4623dfc1c103a9 0x9c41d546e18dc2 0xa1c34647c1821a)) (q (w 0x1b7c1c5468d8262 0x1112133c2ef04ce 0x100a3e1c48f025a 0xcd421147c58366) (w 0x10e407e47c78826 0x9e61b782788f93 0x75c1a0820f0869 0x9a435e4435862a))) (q (q (w 0x6bc12646bd8732 0x5e41fe47cb844a 0x1f3e2ef85ce8f9b 0xe2a066c0cd040d) (w 0x69c2354207869e 0xe2c1ab85228fa3 0xf1c3ad42f385e6 0x80c06747d38b2e)) (q (w 0x80e2208480819f 0x173c16d82df0cd5 0x80c09c47d38fa6 0x2d401284448407) (w 0x1f563af81470296 0xc143b047d783ee 0x2b43cc85aa8ec3 0x1f6615285228f33)))))) (q (q (q (q (q (w 0x6fc1e883050869 0x32402d87a4886b 0x1d242ac47db818e 0x6cc04780b10a0e) (w 0x9342f3868501ce 0x83c1a085cf049e 0x1f242918797085a 0x16ac18283d10872)) (q (w 0x1af401a4797865e 0xcbc2d585cf078a 0x173c1408150806b 0x175207ec58101fa) (w 0x172201ac797006a 0x141c25187090ac2 0x54602d806100be 0x54415881550b9d))) (q (q (w 0x1e64078803503f2 0x1f6a01ac7970baa 0x1a142ac80b103f2 0xc1407885cf01fa) (w 0x3f621c82790b56 0x5220aac79f0b9d 0x173c09782390d5a 0x1e640b8816b009e)) (q (w 0x15642c080fd0baa 0x17540788799018a 0xd243e9416b81fa 0x8fc20486e90ec2) (w 0x1d7c0fb81f5047a 0x1ccc2e7812f050e 0x165c1e383050bb6 0x19220b8c0b10ab2)))) (q (q (q (w 0x4bc29181f5044e 0x16ac18e85cf0682 0x15640b580b102e2 0x160407e85d50f32) (w 0x32a0b5c5c1006a 0x3c40b581f902a2 0xd407e85d50f32 0x6fc3ec40358b82)) (q (w 0x15b419785ab0b02 0x148a07ec5c1006a 0x9e42d584350136 0x13c0aa41518872) (w 0x15640fd81b30196 0x15b42c0860d011e 0x5d414a840282ab 0x19e20b5c17d05ca))) (q (q (w 0x5ac3c6848f082a 0x5c60ea8597078e 0xfd422285cf0e1a 0xa42cb8305012a) (w 0x55409f860d03aa 0x175411080f1037e 0x3f42b6858102a2 0x5c213cc5c1006a)) (q (w 0x7cc0c6803f088a 0x3c42cb824d0c36 0x18340df81d50052 0x150438c41718442) (w 0x5c411e823f01f2 0x23c2cb83c702d6 0x18340ea802901e2 0x6fc0a885d50442))))) (q (q (q (q (w 0x9e42d585230122 0x18340788155027e 0x16040a885d50442 0x3f401a856d0b82) (w 0x3f611087b8806b 0x145201ac0350b6d 0x4bc3af41518362 0x5ae1cb803482ab)) (q (w 0x5c60f287010b9d 0x1bfa13cc7a90069 0xdd423585cf02f6 0x18041a082ed070e) (w 0x94c179820f0866 0xf1c11e823f04f2 0xd42c0859707a2 0x1ea412842958366))) (q (q (w 0xa5601a81b3052a 0x93410781710b01 0x10ec0d9879b0476 0xd42ea879906fa) (w 0xac61a8862c82e3 0xbb423583470a45 0x165c1e38389070e 0x11aa1cbc03505e6)) (q (w 0xe5c1bb843586ea 0x93c0c781af047a 0xbcc2cb83c704a6 0x79a179c0350b02) (w 0x1a43d287490d6e 0xd041c582e700fa 0x9e4179820f0866 0x141c0fc80ef00c2)))) (q (q (q (w 0xf4414a82fd0ab2 0xce01a856d0066 0x2ec05e85f902b1 0x94c0db85070e92) (w 0x1eac0fc85d50f32 0x17540b8855904f2 0xbd2019c56d0066 0x8f4235415986aa)) (q (w 0x6cc0b5852282e3 0x11120b5c0330ab2 0x1d7c3918279816a 0xbce11e848e852b) (w 0xbd62c081ef0f9d 0x123c0d7817d0b35 0x8f411f82f5052a 0x7540148597078e))) (q (q (w 0x16040df803503ae 0x9bc16342958066 0x12c439a869f07b2 0xc1420885d9082e) (w 0x4e403180a10732 0x120422c845b0926 0x10f42278119088a 0x2d4059878d07d6)) (q (w 0x6bc0db81a701d2 0x934127861b03e6 0x4fc2cb83c7052a 0x75c0ea802902d6) (w 0xcc2c081bf006a 0x32619880c880c7 0x18e01987af00c5 0x12bc18686d3022d))))))) (q (q (q (q (q (q (w 0x123c0b2811908f6 0xa562cb83c70926 0x5f412983830805 0x4d434142c7835e) (w 0x10ec20d829505eb 0x8f411f84370b9e 0x4fc1be83d30476 0x75c014837502d6)) (q (w 0x18c0df81d5058e 0xa5601a85810066 0x116c1ec84510141 0x111421e878d0f2a) (w 0x3a41c080b50166 0xb1c14a824f03e6 0x5ac09f8597078e 0x75c0ea802900c6))) (q (q (w 0xcc2c081bf006a 0xef2019c0330f5e 0x75201ac193032e 0x6fc126861b0282) (w 0x1dc4006846880c7 0xa5602782cc82d7 0xb1e31682690bed 0xb36152840f0c3d)) (q (w 0x1002019c0330b6d 0x1e4a1cbc2df05ae 0x176c19383c78082 0x5321e8c005060a) (w 0x9321e9c023021a 0xcaa20bc25101ae 0x2d4227445185b6 0x52c01c873288b3)))) (q (q (q (w 0xc4a098c131050e 0x1042251c26f0dbe 0x12f41b245078672 0xa8c1b244918922) (w 0x148e18287ba897b 0x1e022a0c3490dd5 0x4bc350875f0796 0x158610080fa8ab3)) (q (w 0x5240a6818d0275 0x160602181488adb 0x165e07b815f01f5 0x4ea2cdc4150849) (w 0x1d9c07b814b02ba 0xb0c18945ab8ada 0x170620c84108b6f 0x464240847f0b55))) (q (q (w 0x1d9c0a545c987d6 0xf3c32345cf8292 0x4440ed45d58792 0x120c2d545d9843a) (w 0x17de24584b108ee 0x17e620881ed0b9d 0x126c23b84890b55 0xce42fb461f84ba)) (q (w 0x1724042861f0822 0x11fc19c85f88bef 0x113c08c82a90936 0xa3414085f70166) (w 0xb04002830504fa 0x113405b45f78082 0x176c13585f68bf3 0x166a2fbc305064e))))) (q (q (q (q (w 0x6cc0a6469f842a 0x9ac13e87808d5b 0xc542fb83168d6f 0x1a92291c523060a) (w 0x148e29185f78366 0x1e02352c1ff0821 0x1b4e04c834b06ba 0x53236fc0230dc9)) (q (w 0x1bba372c0230052 0x26423345f98bf2 0x10404080050a22 0x1ba62ed8305064e) (w 0x1bae1e783cd0821 0xf4437fc1b30dc9 0xb5416e83fc8e03 0x41410e81da8e33))) (q (q (w 0xac13485c88e47 0x1dc600284668b93 0xa042b647978082 0x4242334799851a) (w 0x5323cdc041000a 0x7043cb80270bf2 0xc5c020879b03b2 0x17e62ed8305064e)) (q (w 0xa34145876b0295 0x9f424547978346 0x1e6e16083650972 0x104424782810931) (w 0x8843cd83390f2e 0x1418282a50422 0x12b23cbc1050216 0x1e9613e8281092e)))) (q (q (q (w 0xb043cd841f0822 0x1e9424b85c08f53 0x1e5c0eb47ab84fa 0xc5c2fc81c303b2) (w 0x17e61828327062a 0x1e5e35f82210ba5 0x17e629185f70bf1 0x12c23d7c2c507c9)) (q (w 0x1efa3e4c35b0692 0xa342e447bf8432 0xa7425e45c98502 0x1dc60408770897b) (w 0x141a2fcc6e90bf1 0x42c16086b7095a 0x1bac2ff8315062e 0x1ba61408305037e))) (q (q (w 0xaf430d81430535 0xce42598365047a 0xc1408587910822 0x1f3e18884bf037e) (w 0x1f4e0a38127091d 0x12ca3ecc12f0c21 0xed20ffc33903fe 0x4242ff442b8856)) (q (w 0x46437447db813a 0xa3435147dd8fb6 0x1f3c0d98313049a 0x1f6c227830503a6) (w 0x2cc05a87dd0136 0x84437787d28d47 0x1f3e0df81d5043a 0x1f2421485b70551)))))) (q (q (q (q (q (w 0x1f3c0e986a30a82 0x113c18281bf0dd6 0x1f743ed8119088a 0x16de13e80b3016a) (w 0x123a351c1430c35 0x10441268205047e 0x1f6407684ad0362 0x1f3c11081050f06)) (q (w 0x11d40df86eb000a 0x1f7616184288fa7 0x1b4a2dbc0050b6d 0xa340f683130dd6) (w 0x1b4a0f6c14d028e 0x1f7e134862d0dce 0xa342e781ef0499 0x5ec0b086d30626))) (q (q (w 0x46423f81ed01ee 0xf4413e81b3000a 0x2d419385b70a46 0xc142fc85db0166) (w 0xc1413e87de82c3 0x1405980b507a2 0xc1419385b70a46 0x5860b085f90bb6)) (q (w 0x148c0b080990e01 0x17e42ed83270b6e 0x1bac3d54161860a 0xd0c22181cd0422) (w 0xa2c132814d070a 0xc9c0208005051a 0x17dc39a417b860a 0x5ec18983170e76)))) (q (q (q (w 0x9f42ed8041000a 0xc4a0bdc305064e 0x1a940eb41cd8e7a 0x1e9435b81c30f56) (w 0x1cec18b81ed860a 0xc141a1834f0e6a 0x6cc0bd434384fa 0x5ec1a881cc82f7)) (q (w 0x5ee0b08305064e 0x148c0b083530e01 0xf422fcc17b0b6f 0xc4c1c3802b01d2) (w 0xac1e343d1860a 0xc142ed8313064e 0x17e41e843c7800a 0x5ee0b0817b0a46))) (q (q (w 0x46422287cf08cd 0x176c18283270082 0x1eec04e8095000a 0x5ec182810b0d96) (w 0x5822dbc5b702f7 0x5ec29185b707a2 0x5ee14181ec82c3 0x1ada0f6c0390531)) (q (w 0x16021e8c2650506 0xe40a44523807a 0x148e291832b007e 0x100c260837f06f1) (w 0x1c8c16084d7091a 0x17dc18a83170676 0x12422c0c1b3072e 0x26c28845b78e96))))) (q (q (q (q (w 0xe5c19a85b68bf3 0xc142fc85808b6f 0xa622c0c161000a 0x70c22746a580a2) (w 0x13a40ec82710e5a 0x13a60858315062e 0x70c380c2db0f4d 0xc5c0ec84e904e2)) (q (w 0x13a60858005060a 0xeb419a879506c9 0x111425f82690626 0x26c04e80950e76) (w 0x42c365852309d2 0x58400283050b02 0xcac059843c89d3 0xb041b2879b0972))) (q (q (w 0x21e059808686cb 0x104416f83c10959 0x12bc37482a9024e 0x3408c844f01f2) (w 0x1f6c10b80d5010e 0x75c19d83f50dd6 0xc5418b82c1037e 0x362ff8105060a)) (q (w 0x5ec257c0b30655 0x341b28795088a 0xc5418b833b0582 0x6fc1fa86eb0fb6) (w 0x1a8c14c400d860a 0x12cc16d82d7047a 0x104419e84cb06f2 0x1f3c08287d90936)))) (q (q (q (w 0x111408c873b0dd6 0x6fc1fa800d012a 0x5ee3ed8005060a 0x126c20882050965) (w 0x8160df861b0782 0x5ee274817b02c1 0x1cd41b2c2650625 0x1bac3ca873b06ee)) (q (w 0x1f6c0068095088a 0x5ec18281bf07ea 0x362748161000a 0x25408c84450f9d) (w 0xfd4006810b0bfe 0x13a40df87db0dd6 0xaa2006c005060a 0x113c0d1817b872e))) (q (q (w 0x76c08487230a16 0x1bd2274c1d70386 0x125c23580510dde 0xb5c16f80768b03) (w 0x13a42c0c5810d47 0x1c8c0eb86bf0382 0xa62274c41b0442 0x1b2e24d83c10286)) (q (w 0xc5419d835b09d1 0xcaa274c305000a 0xfac24084670f32 0x27418281d10a46) (w 0x1f22374c005012a 0xc1429184450e02 0x1afc0028095013a 0x7440e786e90626))))))))) (q (q (q (q (q (q (q (q (w 0x73e27483050836 0x150421482c302f5 0x1bac11086c50dde 0xcf4208417b860a) (w 0x1cec08c817a83a3 0x73c04a809d000a 0x160235fc4e90622 0x1b142a084290586)) (q (w 0x148c08281d30b03 0x73c37583110d7e 0x58400684e9060a 0x14414b41d3800a) (w 0xd443ad44e98506 0x14351835b066a 0x74c18983050dd6 0xc140068161039e))) (q (q (w 0xb7c22786ca839f 0xcac3ad80b305ae 0xd6c20f87a90822 0x17fc19d81d706a2) (w 0x1f6c3498315062e 0xc140df83f50dd6 0x1a4c1a887d283a7 0x74c04a84450232)) (q (w 0x1418281bf07ea 0x5ec18946938fb6 0x25439d81190d26 0x340b0800503a6) (w 0xc140df83f50fb6 0x63c30d417b839e 0x46424981270c3a 0x75404a82190456)))) (q (q (q (w 0xfd40bd810b0bfe 0x73c0df87db0dd6 0x360028305001a 0xcac342828d0b55) (w 0x73e227808502f7 0x93a0e9c0050eb5 0x15840fe81d30702 0x121c0e7800301f6)) (q (w 0x1424b82a908fe 0xc5418b82c10676 0x12142b640fb860a 0x11a40168027039f) (w 0xeec04280b708ce 0x3ec16d82df0656 0xc1418b840d000a 0x3ee23f8596810b))) (q (q (w 0x125c16d82d70d49 0x1c000852301f6 0xc5c19d82c1010a 0x5840028305062a) (w 0x1d6a042c5f7001a 0x6cc2db40fb8582 0x1a8c07d41d3800a 0xcec04286eb000a)) (q (w 0xc1418a831702c2 0xb5c0f6832a810b 0xfc19540fb85b6 0xa0c2b0c0510b9e) (w 0x407d849708fe 0x14ce0d985328b2f 0xc542d5c37f0702 0x5840428583060a))))) (q (q (q (q (w 0x16de1ae85b6810b 0x74c06e80d904a5 0x5ea0e9c5f70366 0x5ee040847f090e) (w 0xc1423385c90655 0x4c4233c02b000a 0x6cc28880930afa 0x74e18281d30626)) (q (w 0x165c24b817b08cd 0x14182802b04ca 0x1b4a2e4c57f02f7 0x74c0b0461d8126) (w 0x17220e9c085001a 0xc4a2e4c37506ee 0x160c18285c90b56 0x340b0808503a6))) (q (q (w 0x74e06d8250810b 0x16ae35185f70eb5 0x5222e4c0b30d4d 0x1d7c227802d004e) (w 0xb0419d85aa8293 0x141828315062e 0x1a4e351875a8b57 0x105c3b246a58ba6)) (q (w 0x1a9e00281b30dca 0x173a35fc0230535 0x2d4096832b007a 0x1a9a01ec47907d6) (w 0x11dc20885cf03d2 0x14227843d0936 0x24c28f44798056 0xc14342828308f2)))) (q (q (q (w 0x11e619e8325051a 0x126c20881eb0d4d 0x1b6c21b41eb8102 0x19d41df83ed081a) (w 0x5f40a346a7825e 0xa440d987d90806 0x4bc1df85cf081a 0x3422781eb0056)) (q (w 0x2d4040843d08ee 0xac00283050656 0x584153833d08f2 0x9943ad41eb801a) (w 0x130401e80830dd6 0x1418281eb06f2 0x1a8c015800d02c2 0x7ae0b080850b56))) (q (q (w 0x17dc0d985b70eb5 0x11e616d82a7866a 0xc1400282a70625 0x16ae16b8292854f) (w 0x7ac1898479054e 0x7ae0b08005060a 0xa9e06e80d9049d 0x6120b9c03302e5)) (q (w 0xcc11a41858066 0x560198014846b 0x7a00dc0330035 0xcc0c4401f8066) (w 0xce01987728313 0x9ca23cc41b03d5 0x6461fe84030322 0x27a2dbc3cb0f6d)))))) (q (q (q (q (q (w 0xe2a351c75f0dbe 0x113c07482a90576 0x1b2e01580050eca 0xc1436582650b2d) (w 0xdd41bb8005001a 0x1b4e188847902c2 0xcac11e82650f55 0x1b4c05980830b92)) (q (w 0x106c0428005060a 0x1b4e0b0847906ea 0x106412881e90821 0x1a8c361c6c30dde) (w 0x125c23284ad0f06 0xd4c1c0834f0e6a 0x3418286d30626 0x17dc1ba8377000a))) (q (q (w 0x58420d808508f2 0x1e0c36181488da7 0x1cd424b8597095a 0xc5418b8381069e) (w 0x3418285f70da6 0xddc20d8085000a 0x1b0e23c816106ea 0xc4c1c582910b9d)) (q (w 0x10f41a980e908ee 0xa4600286df0eca 0xd3c0a485b70551 0x1a0c1488315062e) (w 0xdd4361812f0ebe 0x106c042847906ee 0x140068161060a 0x11e636085d28523)))) (q (q (q (w 0x16de230847d01ed 0x112a07bc17d01ed 0x11f412e841103fa 0x1f1c2a080f708ee) (w 0x214360817b067a 0x148c003802b0622 0xc140b0800d01f6 0x1044146861e81f7)) (q (w 0x119c04080830656 0xcf4015800d060a 0x3ec006816102f6 0x7f43b8845083fb) (w 0xac2bf816101f6 0xb6c2b040fb860a 0x116c230848b08fa 0x1c000809f0afe))) (q (q (w 0x69420141fd800a 0x13420d2c3fd04e6 0x20404f425d8176 0x1415484650d0a) (w 0x11f43b3444b8056 0x1d9423085230262 0x140068305013e 0x114600283d08263)) (q (w 0x5ea230c01509c9 0x5841ba8377001a 0x144c1a8829108f2 0x5dc2c0417b860a) (w 0x24c07482270d96 0xdd41bb8005001a 0xa441a8847902c2 0x4c223ec3050a26))))) (q (q (q (q (w 0x4b4365415582aa 0x10a2096c5c903ee 0xa34112814d01ee 0x125c235847b0dde) (w 0x1b141ba83770f2a 0xe2c1238428851b 0x8fc14682bb0586 0x11f43b4832b025a)) (q (w 0x144c23c802b02f6 0xc141bb837506a2 0xa44002800d02c2 0xb0c2cb846682f7) (w 0x15fc18985410852 0xc14049835f044e 0xa36002800d02c2 0x1c29185b7013d))) (q (q (w 0x4c4040868488cf 0xc4c015828d01f6 0xb6c3ad40fb860a 0xc143c981318656) (w 0xcd40bd8005001a 0x7f437f835b02c2 0xc1407d833506b6 0x15fc146800d02c2)) (q (w 0x7f60f7814681f7 0x11dc37780f7082e 0xb6c21e81190656 0x1304204837907ea) (w 0xf42a084270852 0x2641af821b044e 0x340b083050126 0xf607d817b000a)))) (q (q (q (w 0x131424c81d106f1 0x1d7c0938165091e 0xb6c23387650106 0x3de00287690656) (w 0x150421482c30eb5 0x1b140bd80f7044a 0x1da419582db02aa 0xf400683130056)) (q (w 0x58418280fb000a 0xc143b4813081ef 0x3ec0bd8005001a 0xd6c0b08335007a) (w 0x148201ec6ff01ee 0xf407bc6c106be 0xcec0028692807b 0xc541ad874702c2))) (q (q (w 0x199c2908305007a 0x8fc249403d807a 0x24c2cb86ca81f7 0xe2c18a83130576) (w 0x3418280e906a6 0xdd41bb85d3000a 0xa4401e81eb02c2 0x114404187aa82ab)) (q (w 0x1da4096823d0656 0x174c00281550056 0xddc18283150626 0xa440f5816106ea) (w 0x99401e8085001a 0x1db2096c3050626 0x125c26f812f0ec6 0x165c0a4417b8ba6))))))) (q (q (q (q (q (q (w 0x11940bd86a3062e 0x4b41bf834f0e6a 0x7ac1bb837502aa 0xa4401e80850ba6) (w 0x140068161060a 0x52c01c832a807b 0x4b63a7803c810b 0xa43e083990ad9)) (q (w 0x55604f80010046 0x5ee01e83050561 0x2120e8c0810261 0xfcc37782db0252) (w 0x1d9422d84630916 0xf2042c005013e 0xcd40e8412984d2 0x117c241815483a3))) (q (q (w 0x8c0e7846882ab 0x142918765016e 0x3b4224824e8047 0x52c31981b10dc6) (w 0xfc01c8163042a 0xa40838765010a 0xb7c19585eb0046 0x55423a87c905b6)) (q (w 0xc14094831703a2 0xf436a8005001a 0x584096833502f6 0x3dc01e83050cc6) (w 0xc1405981308047 0xf401186d5000a 0x2de0b0833506a2 0x1b54002875b02c1)))) (q (q (q (w 0x33422040f7807a 0x93c076847308da 0x3dc16d832b03de 0xf4c36f81a30362) (w 0xeac291840d0eca 0xcd41a88005001a 0xc5c05b835f02c2 0x107401183050252)) (q (w 0x4b4210803d07c6 0x1b8c0e28084819b 0x341f180cd0052 0xd7c0b083350daa) (w 0x4a418b812d016e 0x8e01e8023060a 0x1b2410a82250109 0x4a418b80230c66))) (q (q (w 0x4b419a835f016e 0x1b540068161060a 0x9a43734023807a 0x8e01e8023010b) (w 0x156205bc61d062d 0x1bcc34684a30f82 0xf400283050732 0x3de21f812c819b)) (q (w 0xc5c351876300ed 0x125c23284df0252 0xd4c1bf834f0e6a 0xdd407b80cd025a) (w 0x340b0830506ee 0xb5c31c40cd800a 0xd74002875b05b6 0x4b401e83350a22))))) (q (q (q (q (w 0x93207bc161019a 0x7c268412983a6 0x8f40b284c48263 0x1da40f98379047e) (w 0x4340838317081a 0x12441d6826f0946 0xf4002800d060a 0xcd407b80cd0046)) (q (w 0xa74352400d82c2 0x341ae86a481ef 0x584096833501ee 0x360668023000a) (w 0xcd428d835d0d25 0xb242974023800a 0x10e421680f1072a 0xd041ce80cd0046))) (q (q (w 0x58401e800d025a 0xfd2006c03d010a 0xb6c2d54023837e 0x216011873a807b) (w 0x33600f801b08c1 0x13aa07bc0ff03c5 0x43608f81e7041e 0x12b409983f10781)) (q (w 0xa7c1bc412d8f22 0x7c2644155853a 0x9140b94161802a 0x10c408d828882cb) (w 0x5ee39b81e7085e 0x2f403880d301c5 0x216182808480e3 0x94422280b50d9d)))) (q (q (q (w 0x124a069c23f0b92 0x34c0e7c6c502ee 0x74e2ad854703a3 0x4e20f5c6d70e71) (w 0x17243af823f0896 0x117c241809f000e 0xac1ba83770f2a 0xe9408b426f81d2)) (q (w 0x1e540ea82e508f6 0x10a421382c30812 0xa262ad85450442 0x73c129818f049d) (w 0x15742c18221051b 0x34c0e7856e8523 0xac3638291010a 0x34e2f383050626))) (q (q (w 0xe0c3ca82a9092e 0x1b1c1ba83770576 0x32a0e7c3050626 0xc3c27b80610662) (w 0x2141374291811e 0xdf415482910563 0xc4c363837506ee 0xa4607580e5060a)) (q (w 0xb262ae82570b05 0x1d8421482470bc1 0x1b1c2b787690677 0xc1418982c30056) (w 0x125c13781d28757 0xac1ba83770f2a 0x91c3b485e083a7 0x1d841c5842901d2)))))) (q (q (q (q (q (w 0x156c0e982bb0586 0x1b1c0e581f90c0e 0x74e18283130056 0x188c15dc0e90a21) (w 0xeb41378622875b 0xc1418986c7001a 0x15ea137c1cb0bce 0xcea086c583021a)) (q (w 0xcee18283130586 0xc14189826504dd 0xf4e20481d484df 0xf5c1ef8427022e) (w 0x15742c182c90442 0xa4414442b18562 0xc1418986c70056 0x2c41e8832a8523))) (q (q (w 0x25412b85090112 0xa4416182c90756 0x73c1c580e901d6 0x9bc144808f06ea) (w 0xc4c36385e70056 0x74a0e7c00d060a 0x34a0e9c5e7001a 0xaa424b847b0562)) (q (w 0xdd41bb800d0f2a 0xc14189802b0d8e 0xc4c13281d30bce 0x432069c1cf060a) (w 0x15c2f7410d84d2 0x464229828d01ce 0x1da405a8227087a 0x340868546839f)))) (q (q (q (w 0xc4c13185e7011e 0x13c2f7410d860a 0xa2607881d38186 0xb6c1958081039d) (w 0xac0e581cf801a 0xa362f383050626 0x10c1f9823f03ed 0xa4604f876508b6)) (q (w 0xe7c1db84950935 0x17243af8411047e 0x1da419582910106 0x1f1c2a0876f044e) (w 0xa34148c75b067a 0x1406986c5021a 0xc14189802b0396 0x2c4144410d8bce))) (q (q (w 0xa2618282db0656 0x4342ad85350d35 0xc14189808f001a 0x12dc0e8410d8bce) (w 0x1da41bc833b0986 0xa740158429044e 0xc1418982c3053e 0x434182836483a3)) (q (w 0xc4c01581ce821b 0x73e14885e7060a 0x14069800d0c0e 0xc14189802b0396) (w 0x994362810d0bce 0x156a146c3050626 0xa34086800d03f2 0x5400d8130821b))))) (q (q (q (q (w 0xb7c1dd857c8263 0x1504202875b05b6 0x34c2ae8221084e 0x1e32146c10d000a) (w 0x88417281d5074a 0x25401181bf04ae 0x73c1828313062a 0x14069800d051a)) (q (w 0xc1418a83130056 0x95c0e841cf8d8a 0x34c0e782c30592 0x4341898315000a) (w 0x5d412641cf860a 0x12b20e8c1d50f1a 0x106424784110266 0x7bc0e88211043a))) (q (q (w 0xcac34d839d040a 0xc143ad82db05be 0x55408c8445001a 0x4e2102c4cb037e) (w 0x7cc0fa823f076e 0x1984076428d864a 0x1e340ba817d04a6 0x124a148c1bf03aa)) (q (w 0xa4414fc211043a 0x1a6c1ce84ad0e1a 0x11d4102833d0822 0x8c0df84450232) (w 0x15bc04d8095010a 0x34c00681cf0b06 0xc54189802b000a 0x1432069c305021a)))) (q (q (q (w 0xf4c213410d844e 0xa3411e85c0839f 0x1c04185c90656 0x20e002809f0ed2) (w 0xcaa04fc00d0a19 0x1402102c0b50506 0xa363a48397036e 0x38a158c2810aa9)) (q (w 0x5cc1218437033e 0xb26122872e833f 0x8d40cf83e7085d 0xc9621c80f10592) (w 0xc14158832b0162 0x154400685530a4e 0x7e429a42b1801a 0x2c434285c48677))) (q (q (w 0x5ec11a80f10592 0x3dc19d85bb0872 0x23c18282b103f2 0xc14137874f062a) (w 0xb34288426f81a6 0x21404142b18aba 0x125c154845f0906 0xdd41bb83050f2a)) (q (w 0x1ca4287433b84ca 0xd94166833a86cb 0x34c20d800d0562 0xc54189802b000a) (w 0x1572158c30504de 0xc1413783150bf2 0x26c316851c8677 0x9bc18a8313088e)))))))) (q (q (q (q (q (q (q (w 0x3c42b34365860a 0x15a1cfc26f0562 0x341cb85ef036e 0x62429d83fc8757) (w 0x10b40b382e707aa 0xede21c85fb072a 0xcac342828b0321 0xa2e164819e8323)) (q (w 0xf541f381910162 0x10662b9832a8323 0x2c40cf81830855 0x64421781670832) (w 0x46422984df0756 0x10e41318305087a 0x8140b3c529076e 0x159c2878093073e))) (q (q (w 0xc4c015800501a6 0xac4182826f062a 0x146a069c3650676 0x874247419181e2) (w 0x104409682910422 0x341d5875b067a 0x132c0aa84450136 0x11c422981bf010a)) (q (w 0xc140118119087a 0xd941ce80d3012a 0xac00282b10676 0x34e18283150626) (w 0xbf4096c0ef09dd 0x2f42c7802082ab 0x7e40aa84fb0176 0xdf41a885250a1a)))) (q (q (q (w 0x340698353061e 0x62c024815682ab 0x5cc0d084330236 0x9141218251046a) (w 0x13bc03480e30476 0x2f402d82fd025a 0x28c05480210032 0x149428681f902aa)) (q (w 0xd4c1a88341001a 0x10b2024c0d30702 0x10e416b82df0d72 0xd7c1ae85830eb6) (w 0xcd41a085790a22 0x46e002804901a6 0x121418b86bf0105 0x130426284b708ba))) (q (q (w 0xde41ad82bd0582 0xcd400683050eb6 0x12408d800501a6 0x55627d85508107) (w 0x9ac1f584550755 0x74c04786090317 0x2d4059850d03f2 0x64400687330162)) (q (w 0x14024808305b6 0xbc11a40838236 0x10cc27180ef00d2 0xf5405180a90a02) (w 0xe5c1fe828d036e 0x14dc2e187330162 0xb5c16d800d0aa2 0xb2411a402f85be))))) (q (q (q (q (w 0x10e42f9828a833f 0xa220e9c5270ab6 0xcac05881d303f2 0x74e006830505b6) (w 0xcac05980b50315 0x74c047831705b6 0x1d6c01780f1060a 0x46c041835f06ba)) (q (w 0x12406983350682 0x854127402f800a 0x34c1af850e8093 0xd4c2874083805e) (w 0x46e01780d30ace 0x62e1ae83350eb5 0x111c13580b302cd 0x62c16d803d0656))) (q (q (w 0xdf4102855f0a1e 0x34c041856f01e2 0x1574182802f0236 0xd7c28d402f805e) (w 0x21a041c0d306a2 0xb422285c9019e 0x6fc04281d9062e 0x21623783050046)) (q (w 0x1cd41a784b10a22 0xbc1a9800506ee 0x15e4067c0d3066a 0x132c39d83168237) (w 0xcd43ad83790582 0x12fc04284ba82cf 0x8c19a8167097a 0xa940028085860a)))) (q (q (q (w 0x20c067811b037e 0x45a041c02f01a6 0xc4401e40cf88ee 0xc5c0f68442807b) (w 0xb6c16b832b007a 0xdf419a83050eb6 0x34c1ad8083000a 0x20a01ec02f0442)) (q (w 0xedc2c1411b81e2 0x14441af811b0a56 0xbc0e580d30682 0xf4042411b8106) (w 0x14041837d01a6 0x45a01ec02f0236 0x12cc23b84110746 0x8a4043844f087a))) (q (q (w 0xc5c016821701aa 0x26c1af85ff03ae 0x8c0df8005007a 0x34182802f0236) (w 0xd0a011c0d3066a 0x7fc208402f84d2 0x1d4a01ec44f0746 0xc141a1827d005e)) (q (w 0x1d3401e402f86a2 0xf618b81d903ae 0x20e18281cd064d 0x5400f801b0041) (w 0x13bc03080c8810b 0x143c0fc82fd025a 0x3418785250a1a 0xd442ed80b106fa)))))) (q (q (q (q (q (w 0xbc011808306a6 0x176c19380410106 0xbe0118305000a 0x1ada041c6b7062d) (w 0x10a421382c30826 0xc4c04083c7044e 0xc9c0208005062a 0x1442043c5db060a)) (q (w 0xd7c04f40c986be 0x140c38484e6813f 0x34e02d806100be 0x1e4c014867b0cfa) (w 0xd7c02080050622 0x20c05880c3009e 0xd6c0208005060a 0x35606480b30692))) (q (q (w 0x354041c08f0105 0x1040028305013e 0x644059834906b6 0x143204fc35f0192) (w 0xc9c006809f03f2 0x21c1af85db060a 0x21e043835f0a1e 0x8fc11e86b1091d)) (q (w 0x39428081b70b16 0xac0aa8749088a 0xc54189851b011e 0x2c42bc80b3016a) (w 0xc1418785510bb6 0x154a04fc005001a 0x149c2ad862d064a 0x35614085d08193)))) (q (q (q (w 0x10e4078819f02f5 0x35407bc1f901ee 0xc54193808f0192 0xc1404f85db0162) (w 0x8c0178087001a 0x27c2b98326813f 0x111204fc023060a 0xc5c24785bb04e2)) (q (w 0x83c06e82230e6e 0x6dc11f823d04a6 0x1d2407285010b16 0x14182830f02aa) (w 0x20c00685510af2 0xc9c28d835d0696 0x176c05880b3016a 0x20e00283050af2))) (q (q (w 0x10e42f980f10515 0x55a064c5270ab6 0xb9c08084030342 0xe4c1ca828b0182) (w 0xf5407b81dd01e2 0x10e42f9842d0bf6 0xc9c06481f901aa 0xc1404185db0162)) (q (w 0x8c0178087001a 0x2da041c09f0682 0xd2c182827d07a2 0x2de041855c810f) (w 0x2d419380870a1d 0x20c2ed80b70166 0x8c1828005013e 0xc5c0e183d08107))))) (q (q (q (q (w 0x21e2a0830503ae 0x127a04fc02f0af1 0xa9428d40b7843a 0x20c017809f037e) (w 0x27e10785fa805f 0x9f41e887c90625 0x25404e8445060a 0x141108541010e)) (q (w 0xa0428f40878082 0xc14193809b0183 0x58204dc0830046 0x27c22140c98036) (w 0x1042c18341000a 0x21c1828317062a 0xbc01185db064e 0xbe04183050136))) (q (q (w 0xf4016821d0ef9 0x6fc05985ff03ae 0x26c18a8317005e 0x176c1938041010e) (w 0x341828083000a 0x69c128400d8046 0xaf41494023847e 0xf60be81d4805f)) (q (w 0x1732041c17d0805 0x341e683cb0eaa 0x21e05d84d4801b 0x26e02f805b09a1) (w 0xef204fc0f10195 0x1e7206ac3f10266 0xfb435c40f787ba 0x100c16c83fe8203)))) (q (q (q (w 0x4b605e825c8237 0x18da043c0bd010d 0x53a099c22104d2 0x120c3ca414f847a) (w 0xa1c142878082ab 0x59e09a877a82c3 0x162a0bdc0eb0df5 0x6e40b9418b81d6)) (q (w 0x1ecc08b41738376 0x8f411f877a833f 0x3ee11e80fa8373 0x5920ddc2f10921) (w 0x82411b41658486 0x6f61f781bc839b 0x52a0e9c10503a9 0x52a0eec0c5009e))) (q (q (w 0x7e408e41ed80a2 0x5e00b8070823b 0x1ed2038c3c901ed 0x9640b040f78792) (w 0x6f61e581bc82c3 0x9ca00bc2b5002d 0x174062415382a6 0x4bc0d9814683ff)) (q (w 0x82625480fa840b 0x17640ed81130419 0x90e17f8390841b 0x100a12cc06f01c5) (w 0x145a12ec17d02ea 0xa7c106426f86de 0x84c111849284e3 0x85c1148492850f))))))) (q (q (q (q (q (w 0xc2c3ae84b0842f 0x184a114c3290b0e 0x75a144c20f0496 0xbfc392428d8382) (w 0xa9610e860c8523 0x2d40fa80430659 0x6c00f825e8563 0xae613b82750572)) (q (w 0x3e216cc4a50391 0x140df810b020a 0xb6e0cb865e820b 0xca211bc20b046d) (w 0x116c05042fd8616 0x1e8a182c005087a 0xa0c3264313861a 0x1dc418683288507))) (q (q (w 0xcbc18e4325860a 0xcf602a814a8677 0x1ad21a1c21f0a35 0x19740ed4349816a) (w 0x4621a5c10b09da 0x85e10b8091012e 0x6221a7c1bf0c1d 0x8da0c4c437048a)) (q (w 0xdbc2fd833f0bda 0xb842f681cc846f 0x1a120e6c32f071e 0xa1c3c14245881e) (w 0xbbc1ab838a85c3 0x8fc0d18250867f 0x15431442e185c2 0x10bc34e843686a7)))) (q (q (q (w 0xc4c182435b8476 0xd9620385d686bb 0x3ea1c7c0ad0641 0xe7e129824f035e) (w 0x83c14381a70c01 0xdd41d1c497073e 0xbdc38d833f06ee 0x151c07485570a92)) (q (w 0xd9a1dbc50d0757 0x70430743c78ef2 0x1d7c376816087a3 0x1a3409783bf0292) (w 0x16406141498732 0x14c136860482c3 0xb8c18984588833 0x10742f182b0883b))) (q (q (w 0x107618982e3089e 0x10ae1f782850bd5 0x94421982db08d5 0xbb410782230426) (w 0xd1c32781b30bee 0x1dd41c383890682 0xb6e00283b701d2 0x4ec20883a1028d)) (q (w 0x1104244841d0402 0xa0413984db09c2 0xc9c19480410832 0x1f1412683db032e) (w 0xce40d9828900ee 0x3420d83c70616 0xe141a08389000a 0x4ec16287c48277))))) (q (q (q (q (w 0xb6c17b85f7070a 0xc34227413b876e 0xb741418419064e 0xe141b384bf00ee) (w 0xa74002800d0836 0xb6c09d82e90546 0x3a4299413b876e 0xf42100c3b705ee)) (q (w 0x18ec3b580f7053e 0x58c11840f78f8a 0x52407d8273049a 0x122c24e82a9092e) (w 0x3dc288848d09b6 0x6cc03b87c507b6 0xddc002841b092e 0x4ec10085f706ea))) (q (q (w 0xf643e240f7876e 0x3de17b83b701ee 0x4ee11181a904a5 0x3de07b82010a39) (w 0x189c14980530391 0x57426b414985ee 0x52414081a504e6 0x122c24684a509b6)) (q (w 0x1417b876d0796 0xf5408183b48293 0x1a24201814d04c6 0xeaa0aec1b500aa) (w 0xe74006841b0292 0xdd41bb833f01ee 0xd1c1c341638e36 0x1f1428641a586ea)))) (q (q (q (w 0xf2c3b641a9858a 0xbdc1c581a9078e 0xdd4002800d0836 0x3dc1ce871b06ee) (w 0x14421e416382c6 0xc9c14c8027061a 0xd9c13e87850972 0x7f41204051878e)) (q (w 0x12843d7815f02fa 0x9cc26d84e1096a 0xc2c0cb83290bae 0xa24028824d0546) (w 0xe143e28341058a 0x3420d82f70e86 0x17dc0d9800501d2 0x58c07b839d076e))) (q (w 0x57e060829280a3 0x14343e281490586 0x106c1ba8377073a 0x3a40288383001a) (w 0x28c0f702c6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,123709823844560),(5,32988570296337),(6,712789),(8,1026939476591943827),(10,119860593524869),(11,13892845703),(13,119860593524871),(15,119860593524883),(16,80273342496796),(17,3691372576),(23,51132458647620),(24,7674732831760427630725),(25,1013429776952729733),(26,56631426015279),(30,490925348289396781),(34,8389607469),(35,972878685320413319),(36,68723637968928),(40,139099495997527),(49,279256165937225769),(56,37782953658532082238308398),(57,901137),(59,7382630441),(65,43983686705189),(66,119860593524764),(67,10134519862),(68,828755250236260497),(69,34087612186641),(77,1135000024628928636),(79,1013428675763404936),(83,7969952807730374058131),(87,990909029164687493),(91,55528894382125),(96,5839052828),(100,981897982156013608),(102,981897982156111924),(103,14315123785353289572356),(105,815244450481340432),(106,56631425949743),(111,563017029805056045),(112,68726859538480),(124,1182075622925584638699248678375628351238979588),(125,1819512527802261548),(126,68723637919785),(128,16040960080),(130,17614035657403322253988199937570127876),(134,92367365840936),(138,88255311515560969450618884),(139,10773348923201055662084),(140,1823994134176776196),(141,7248404528),(142,1044934630695026821),(148,51131451834397),(150,138548599619708),(152,1135026966690889852),(153,563005485268770869),(155,262460819745340580137078677510),(156,10847144907794660253702),(157,24741763350557),(158,11678318759),(167,262470492037476332793527459884),(168,238713322386726929),(169,33551602663459632861003820),(170,89162190343223924555874370),(172,563003284902903825),(174,125899450425361),(175,47834125074460),(176,6789122477538799657095),(178,12819202210),(179,17614360195764928077432756408097587204),(181,212945636320753039272520499204),(182,3910993502292410744876),(183,90713736257586),(184,2150158270771006118244576951386156),(185,837766848812695697),(187,68725651120160),(189,6510329873),(194,1135034664815788228),(196,1153060608801472674),(197,6510067729),(200,10805313564),(204,788221754749403278),(206,92369111253032),(207,262473513614020486333089488900),(210,436899197472735261),(214,32988368994321),(220,262463237929061735117369688068),(221,2515281263158786803705049862651932),(222,33551491928950896100589612),(228,11953940565911115702276),(230,77379554481078466382373036),(231,563000534983155748),(232,2028404387190916764624879892971526),(233,270245118056177705),(238,65287897892914873678241830),(245,88859848212345678522023959),(246,26391030841351),(255,7969714098256210960517),(257,262474118076930293647676858374),(258,56628540153892),(259,436895898468458528),(260,1463728157239992364),(262,262473816140686350512724017158),(267,262463237855265752723526688774),(269,68725651234845),(276,262473817173825629575635451908),(282,1139514621721690274),(283,1139534415481446572),(289,8302025743848468381841),(290,56630687719446),(298,80273342496835),(299,68726725247029),(300,932349587208978577),(302,5369077797),(303,887298196832829572),(304,1687751),(307,454917444944371744),(311,1139534415614607388),(312,1000287592003346619396503273478),(316,119989097627488584571437060),(317,1026939476591673476),(319,6913015887),(323,1819512527667970077),(324,1139531657372999713),(325,1153016073479782550),(326,32989308690452),(328,68010121088617062100770900),(330,13221568582),(335,1819512527668027438),(336,29140413816852),(338,30240126902292),(339,51131451678741),(340,15053020595190753755202),(342,923326993851793540),(344,423386197420032007),(345,932334193106534532),(347,986377388634980484),(348,1031444175731146949),(349,6510002209),(355,55531511914532),(356,140749233717398),(358,53332018634781),(359,1139536065151566037),(360,45633893752854),(364,14315123807345938309124),(368,14905446623357140467741),(369,6308945987),(370,563000534513369133),(377,14610298722576773791788),(378,56630687752199),(380,68723033915428),(382,51683154124822),(386,3099179116718851145732),(393,51682885427219),(402,232759024621524324023240015876),(413,123709823819924),(414,26391030841361),(415,53331481591837),(417,123151745261621),(420,391843407506776071),(421,66498890031566697129222185),(423,454896551404675113),(425,2751758353),(429,1153060605444743216),(430,232759024621528827622867386372),(434,67626878091351),(455,120960574849205),(459,6375989296),(461,99515802632276),(463,1819512527600934944),(465,344383369562550460102928904414804800962589),(470,6510313526),(471,1463728156904374316),(483,2515281262251981731506388558430236),(489,67623992074276),(498,13429788191944442740780),(500,138554371571884),(501,1769950938648330244),(505,1751958533056086060),(506,391858251249369095),(523,34088081924117),(533,56631627538511),(538,17614238573116594006839822205619388460),(542,1751936540138848260),(543,53332555767862),(544,1769972931565568044),(546,1787965337157812228),(550,3318039),(555,46732935602205),(561,3318037),(562,3350805),(565,262470492037476332793191841836),(573,3252517),(581,14352044320389790793794),(583,1783483730447679532),(585,1819512527466643500),(586,1842030525603495980),(587,14942340130748496445506),(595,3252549),(596,3318085),(599,391858252256043027),(600,14610298737421724516418),(603,3318111),(611,80273342496875),(614,1026940575633997924),(615,954843394345042004),(616,1134987379439861884),(617,80273342496854),(622,80273342496870),(626,810728206269186100),(628,47833319546887),(632,16911933493),(636,53330475188253),(643,441403896880578610),(645,2150098844208105591415721020260358),(650,29140279623709),(663,1153060608130384076),(677,959359089606967336),(692,563017029805252677),(696,83016819294246),(697,98961885552692),(712,8302007727800557535380),(713,12080619581),(714,990909025942634566),(716,68726255165481),(717,68726724984891),(719,563009333827960868),(740,47832917008403),(746,8389484597),(747,56631157776466),(750,463909248217432086),(751,56631157776406),(754,34088551882774),(756,10134519894),(758,123709823819957),(760,1013428673481703560),(762,30240126771220),(763,876585),(765,139103322210492),(766,81919253839900),(767,30240126828564),(769,959370087072440467),(770,6510116872),(773,1153060607593250925),(774,32989040254996),(775,454896551270432809),(776,17614360195764021198591594200123359236),(778,117111142907997),(779,32989040255012),(780,68726255222820),(781,34088551882790),(784,68723033915412),(786,68723033899040),(789,68727664451629),(790,55531511914578),(791,67623992074260),(792,1139534415280120004),(793,563009333827764284),(794,68725651431484),(796,55531042111558),(798,6510256157),(799,436895898602676292),(800,30240126844950),(801,118761550749717),(802,47833453846550),(803,68727664902197),(804,68725651243059),(805,563000534983155732),(807,4026867744),(808,68727664844892),(809,68725987065885),(810,32988100558865),(811,67626274054214),(812,6510313489),(813,98962556485665),(816,7248150545),(818,56826302738913760392159300),(820,60480052420678),(821,495452589698629654),(822,7674633757517434462344),(823,562996688168656916),(824,463926291117498400),(825,463922444504588329),(826,495452588557656105),(827,67627347927110),(828,68727664844860),(829,68726255288356),(831,4563738641),(832,9445872479804813099076),(834,56630687973398),(835,118761551593653),(837,60480052453414),(839,56631627538470),(840,1139534415280119956),(842,972894627433619589),(843,16911933494),(844,16912269373),(847,8389492795),(848,495452590638030889),(851,1152978134153748521),(852,139104060448981),(853,53332421550148),(854,2751758344),(855,855771900198133895),(857,463924642386993193),(861,876624),(862,68726389776469),(864,8389484636),(866,8389361723),(870,56631157776435),(871,30239858483222),(872,247725470584791078),(875,56631425687559),(876,56631426277455),(878,59380540940356),(880,122407539720160235898421252),(882,26391030702085),(888,119860593524822),(891,1576312102623821902),(892,68726255386672),(894,972894630655205523),(897,53331616104480),(898,68726255534157),(899,117110337872036),(900,125906229469331),(901,463924644199129120),(902,56628540227631),(903,463901001544548359),(904,56631426162767),(905,884753),(906,68726255288380),(907,55531042029576),(908,7248404551),(909,6510329888),(910,7969822201690503389317),(911,118759605018759),(912,55531914567716),(914,981901280825409620),(915,7969952814319322701874),(917,140752589652184),(918,15053034108739421585474),(920,81917643235378),(927,1031443076219043973),(928,17946728128607861300258957993254961196),(929,7382769712),(930,55531914371117),(932,815244451354149009),(936,463901001544704022),(938,60480052543575),(939,60480052568151),(940,10846928735012546469897),(941,32040076422541273222185026),(942,6778675277),(943,47832447107091),(955,252559716987521837668862312452),(959,1008926177124515936),(960,262470492037476332790507159556),(962,53332153065540),(963,454892702778335252),(964,68723637919792),(965,2150173130585465956269840052797468),(966,2028404386586195586886435954900998),(967,51682885648463),(970,119687567288493311217205314),(971,16912310325),(975,463901001410486280),(976,56630687957060),(982,463926292795285545),(984,1842030525804879918),(988,4161241129),(989,55531042127892),(990,563003286044237904),(991,68723436593188),(992,454917444138770437),(993,17613609726801645310645872814238875652),(994,7248412713),(995,68726725271643),(996,119688268305299409180672066),(997,8389115949),(998,60478508638253),(1000,262470492037476332793191866412),(1002,982950687764386498554651525143),(1003,982950687764418027600803602470),(1006,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2748102,get4 s2748102 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2748102 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3de06d80d90c19 0xa1a0a4c0970be9 0x125c0b1c39f0046 0x6d613e82288353) (w 0xe141a082890c19 0xd04060859483fb 0x1c6c07482f7070a 0x23c0fe85fc8183)) (q (w 0x3407482f70182 0x30638d82bb0e36 0x80a0fec0b304f1 0x17940fa823f047a) (w 0xbdc19f83a28403 0xa4c01381c88453 0xb040af42318532 0x3420d8229078e))) (q (q (w 0xdd435d838b000a 0x57e17b80c106ee 0xa6413381550eb1 0x1d5c347839907e2) (w 0x15fc2be82f70502 0x57c09f80050af6 0x1e520aac0510182 0xb04114c231094e)) (q (w 0xa042be42418526 0xe2c35d824104cf 0xbdc1ce8005001a 0x5560af81550182) (w 0x11541f5830d095d 0xa4c14c802700ae 0x57e002828105ea 0x4fc07480eb0a3e)))) (q (q (q (w 0x3040aa838300a2 0x14415d815480a3 0x125c14f839e80a3 0x16ec3d685788183) (w 0x1bc15c41558b7a 0x2c411d80e30666 0x175c1d980ef06f2 0x140426181f503e2)) (q (w 0x1114206840b0206 0x51c1f7805500a6 0x1e7c17a875f077e 0xa042c6812f0cea) (w 0x55402885790366 0xf1402885bd0aa2 0xcbc1b7872a82ab 0x5560aa843902aa))) (q (q (w 0x1a12120c40d0069 0xfec0af427385a2 0xaa2141c1b704f3 0x1a1424a830b0eba) (w 0x932144c1ef047a 0x1a3c14182890686 0x10ac2df80050eae 0x6fc05b839901aa)) (q (w 0x35609f80510b76 0x1a14185875d0eb5 0x1402144c1ef0bbe 0x94405880e70e92) (w 0x1a3c141828904e6 0x16fc002813f0eae 0x159c056851b0856 0x15e402885bb01aa))))) (q (q (q (q (w 0x1c3a06ac15500a2 0x3ec247811903fa 0xcbc1674283847a 0xa5a06ac0d50513) (w 0xa0414ec2f10392 0xe7c20180e700ae 0x6bc0be8455094a 0xa0c1f5843d0232)) (q (w 0x52430681d50122 0x141ce813f043e 0xbd40df823f0b7e 0x15e4028800d0a36) (w 0xd0c0e8405780a2 0x4fc0df85c905ea 0x15c2bc8051073a 0x55406a8051000a))) (q (q (w 0x8dc15c863080af 0x17ec21c832f039a 0x52635483e706de 0xf0202bc05701aa) (w 0x78a0e6c66b03de 0x159c08f80ad03f2 0x1440aa80d500ae 0x1d202bc0d50292)) (q (w 0xa242de407585f6 0x16f206ac05700a2 0x15c06a80510292 0x15e0da832c80a3) (w 0x183a06ac0810609 0x7520a4c787042e 0x120408984410422 0x2d405b81390eee)))) (q (q (q (w 0x6fc30d85c903e6 0x55617b86ba8273 0x19520dac351084d 0xf2c1dd423781d6) (w 0x1c421242a3879a 0xb1609387c28577 0xd3418242cf83e2 0x1422284b10f92)) (q (w 0xb6e1b4839085a3 0x1c4416b840b064d 0xce61b5872a8667 0x14c421681010311) (w 0xe541738339065e 0x542080c36b01e2 0x342b2415181ce 0x3426741898ac6))) (q (q (w 0x9a436e433980a2 0x1bc400687248687 0x74e11581d2868f 0xaa2192c35d0649) (w 0x342ba42a9868a 0xbec0ae435d8aee 0x125426c83e482bb 0x1054209807086cf)) (q (w 0x3402885a280e3 0x159402881888707 0xe7e36c85d6872b 0x7921d0c2210c2d) (w 0x88411385290bfa 0xc9a1d1c0ff041e 0xba1d5c30b066a 0xd04214402f8582)))))) (q (q (q (q (q (w 0x3fc1d843238646 0xce41eb85428763 0xede009801d0032 0x121c08381fd03d5) (w 0xb7c24b846b0962 0x101c2098685064e 0x10942cd83a904da 0x1c140ca83b70dba)) (q (w 0x14b41cc87570d1e 0x341d182810a7e 0x7400c83390a86 0x9d41f441eb8026) (w 0x7ac29c83b10766 0x3426780ff02d2 0x4c00e80190672 0x8c417b875a82d3))) (q (q (w 0xc9c16f848b094a 0x101c209802f0eaa 0x14b42128429080a 0x150c00682810a7e) (w 0x4c00e80190672 0x14dc197800883d7 0x109c193834106fe 0xb9c1dd84050816)) (q (w 0xf541da82630526 0x14e407f83a303d6 0xce42a1800d099e 0xa04009801d0032) (w 0xed4131829307ee 0x3fc29c81eb07aa 0x150c00683a30502 0x4c00e853d0672)))) (q (q (q (w 0xe741e140098032 0x2629e81690012 0x3fe13183a50645 0x74009800909a5) (w 0x2740b540098032 0xc52009c1bf012a 0x8b401040198612 0xd7c31a866e803b)) (q (w 0xd0430583a68043 0x4441e941698816 0xc9a0b5c62b0456 0xe120f5c30b0f8e) (w 0x137216fc2f706ea 0x1e5425382310502 0x1944211838507ba 0x13440068255098e))) (q (q (w 0xab415986f10672 0x95617b8009056e 0x134412a83590109 0xab415986f10672) (w 0xc6a042c009056e 0x133c042877f065e 0xab415986f1001a 0x956004825f056e)) (q (w 0x9541a0801d084d 0x1dfc197868709ca 0x34267825f010a 0xacc378833909a2) (w 0x7600482b7055a 0xf5c266816f0769 0x102412f842907aa 0x1bc419c84d1003a))))) (q (q (q (q (w 0x2415b82ad0566 0x1bc419c84d10442 0x2415b82ad0566 0xc841978372810b) (w 0x2142728687015a 0xce400684cf04be 0xadc15682b30de2 0x133c30a80858012)) (q (w 0xab415986f1001a 0x1cc4004825f056e 0xd0420f838f09ca 0x133c00e8409010a) (w 0x1bc419c84d1001a 0xadc12f82b3055a 0x3c400b401d8012 0x5be203832a810b))) (q (q (w 0x28e05180a909a5 0x95602d805f09a5 0xd61cc80350ce1 0x125a12fc6490c1d) (w 0x5e412942ad86ee 0xf7c214417982fe 0x15c4062422f845e 0x2a15bc04f0286)) (q (w 0xbac0dd4321844e 0x9d613a85908377 0x33618082ff0199 0xc8e220847301d9) (w 0x100a195c1c50589 0x164c00541ab8356 0xcbc0c443398a1e 0xb9c32d838a8313)))) (q (q (q (w 0x6dc19c43738682 0xc2416281f48673 0xce427a438f881e 0x159c1b480cd819a) (w 0x158c1ca856f06e6 0x15921b9c565001a 0x98c17382930ae6 0xe8c0c4831a8747)) (q (w 0xad4181856306e6 0x99431f4189855e 0x61e0c3806484cb 0xcca15ac0ab0d29) (w 0x10240e9433385aa 0x342dc4373808a 0x2ac15943a38b5a 0xdb406442b3814a))) (q (q (w 0x6c419040c986d2 0xb6e07882da874f 0x10a40c782bf08d5 0x5dc3628253049e) (w 0x58605e8160831f 0xd9a12cc0f304b1 0x2414543678792 0x15e17180568517)) (q (w 0xe3a009c0050025 0x1b040c7425b84b6 0x5600a801c831f 0xb8e2098335084d) (w 0x16c41c7c00d0b49 0x81e17782068763 0x22a1d9c6d1028d 0x1442d3408b81ce))))))) (q (q (q (q (q (q (w 0x1442a643b5801a 0xa7414c43b78ab6 0xa7619783a28533 0x17421e0c12f0bb9) (w 0x6cc0818147025e 0xa7404f41478ab6 0x3438385ac813f 0xa0a0a3c1470b72)) (q (w 0xd5c0d442838e1a 0x1c6c1c5837706ea 0x160c0d4c0e905ee 0xf262ce85d30b86) (w 0xa74053809b013d 0xf240fc800d0b5a 0xad4096409b8a4a 0x185c10b85fe814f))) (q (q (w 0x17402c84d0842f 0x38c03380748793 0x6cc073808b0476 0xa7407880c5009e) (w 0x14940fc855b015a 0x83c09081e480cf 0x96411d824d02ca 0x1bf404680d10572)) (q (w 0x19c28483c90022 0x7e42ad85430366 0x2b414e80f1018a 0x5741d285ca80cf) (w 0xbec201814d0cfe 0xc418f407580aa 0xda4098803300de 0x1d4284833b06da)))) (q (q (q (w 0x3c403381b3025a 0xa7405681f90ab6 0x19e1b485ec8067 0x31a019c0330b85) (w 0x2b4078809f014e 0xce01985c3065e 0xab203ac09b028d 0xe2c1c4833506ae)) (q (w 0xba40d2846a8117 0x944109808b0346 0x13e409d82e1067e 0x10da045c52501d2) (w 0xdf43a183ed0876 0x22c2ad81b30476 0x16e42c1859d0ba6 0xce0fc855b0066))) (q (q (w 0xcc2dc80ad00e9 0x3bc0b040338b06 0xce01983a280eb 0x104c1ee81bd0ea9) (w 0x15ac2138429080a 0xd042af822f0436 0x26e0db83208117 0x27e1f8812b0779)) (q (w 0xe2a053c64503e5 0xd6411380d1831e 0x48611f83f281c7 0x9e013802d0299) (w 0x143a095c3df0355 0xddc1c2412d8ca6 0x4b42b7414785da 0x4b62b38377072a))))) (q (q (q (q (w 0x3a4329837501c5 0xe542b7855f0a1e 0x4b62b2812d0ace 0x3342b2800d0311) (w 0x3361ca856f025a 0x164c079808b0721 0x15941ca856f0a1e 0x15ba045c0cd025a)) (q (w 0x22c27a83950672 0x101c18582ba8117 0xcbc04540cd84fa 0x4b42b2800d0ac6) (w 0xb2c00b83028117 0x1a402c807d00f2 0x4b609383b2802f 0x1bc20b2c22d0c19))) (q (q (w 0x15a20c4c36b06e2 0x1441c7418f8582 0x31c03081fa834b 0x8fc17941ab818a) (w 0x11ec23180a10b92 0xa76014811708fe 0xad2156c2b10649 0x71c19540bf817e)) (q (w 0xad605d801c8563 0x17940fa819302cd 0x11fc08a4167837e 0x14640068516822b) (w 0x16cc00685a68327 0xaee0be81da8573 0x16ba165c3b50b65 0x6942d842ed8706)))) (q (q (q (w 0xbce2048646834b 0x75a181c2250929 0xd0412f42f385e6 0x87c28c425f8696) (w 0x97e110825e8617 0x1882070c1b301c1 0xb8c0714321837e 0xbf61ba82fc81c7)) (q (w 0x1f42024c23d0091 0x6bc21486c507ba 0x4e60c68138835f 0x3ec05a80290231) (w 0x1d7c0ea81d7016e 0x6fc002861b03ea 0x7c401f8012816b 0x54a009c1bf03e6))) (q (q (w 0xac40fb418d847e 0x1d020fbc00503e6 0xdbc1a342b18e8a 0x884031432586e2) (w 0x4b41a481488657 0x42e08581bf000a 0x18620a4c6650115 0xce61eb863301fe)) (q (w 0x146219dc10d0ab5 0x604032433f844e 0x52032c07d00f6 0x1ef200ac01f0036) (w 0x122c16c401b86ea 0x8ac01e8424803f 0x1ee11e8120807b 0x8c2090c2af0a5d)))))) (q (q (q (q (q (w 0x12c20c0c3d707ba 0xfd4222878d07c2 0x101c2098091012e 0xb94213860d0852) (w 0x195a157c1bf045a 0x8b4157842705aa 0xb6600683b685ab 0x191a1a3c2e306f1)) (q (w 0x192a1a5c22107a6 0x3bc0ff43698442 0x174c02885a883ff 0x191c0ba83d286db) (w 0x5e610e817904a6 0x22a148c3010521 0x78c04541df83be 0x7860f0808a83c7))) (q (q (w 0x22a056c0ad0115 0x79c04541e583ca 0x2a6054808a83cf 0x22a0fcc1f90115) (w 0x47c04542338466 0x48e091808a823f 0x22a0fdc1cb03f5 0x440454235846a)) (q (w 0xdc62f6808a8023 0x22a1bcc39b0115 0x1c7404543838e12 0x2be057808a8713) (w 0x22a08ec11d0115 0x1bf404540d381a6 0xe56301808a871f 0x22a033c0670115)))) (q (q (q (w 0x28c04540338066 0x28e0e581aa8117 0xaba0d5c7b10e59 0xb541c241cb86b2) (w 0x109c1e781cb06ee 0x72e116800506b2 0x462116c2150605 0x18320f6c2c503da)) (q (w 0x115c28c42af89e2 0x33e03d80ce85ab 0x1462181c5e9018d 0xf5c0cf439b8c7a) (w 0x109c1728429082a 0x23c0b28518833f 0xd0413b80ae82cb 0xbdc061838b0bd2))) (q (q (w 0x193c2a7838304aa 0x2be28c80ad01d2 0x125c1b387190461 0x84c11183570952) (w 0x2bc1c58335050e 0x3a417b871b0046 0x16242da841b0a32 0x13fa011c39d0b42)) (q (w 0x48c269807506a6 0x2b40f383950206 0x16bc11b84fe80eb 0x2b406380f101de) (w 0x15da057c075041e 0x23410582390046 0x13fc077816109a6 0x2bc19785af046e))))) (q (q (q (q (w 0xc3c0c181230bd2 0x78c03a820f015a 0x47c0f14023815a 0x8e05680230a9e) (w 0x78203ac1230bd1 0x6242fd408d841e 0x13fc38f8331010a 0x83c081814d00aa)) (q (w 0x77c19f85b90116 0x6cc0468023041e 0x153c08f81de8047 0x13fa011c20f0046) (w 0x394073823b0d5e 0x77a046c253049a 0x1e400b8301030e 0x13fc02580ef00fa))) (q (q (w 0x2340d081b702ae 0x2a404585190bd2 0xe0c12a811f0046 0x146200bc11f03c6) (w 0x3c2f4404b81ce 0x3c04581e2801f 0x8c327400f80ea 0x4f2011c0170a9e)) (q (w 0x1a4130804d0332 0x146407485af010a 0x394007801700b2 0x78c08186ac809b) (w 0x5c2a780c3009e 0x22a007c00f01ca 0x3e011800f009a 0x8c007804b09fd)))) (q (q (q (w 0xaac17f8064801f 0xe1c1bb80e2802f 0x153c2a8833b0a1a 0x12e1b782ec8047) (w 0x10a421383f70ced 0xa143348326809b 0x156a03ac37707de 0x143407485490046)) (q (w 0xdf42ad83590aa2 0x16403580648047 0x149c15980f50156 0xc418f82ff0556) (w 0xc607a82ff002e 0x9342138413035d 0x9641a0823b0676 0xc402e819d0486))) (q (q (w 0xb4c02885490aae 0x1bc07a854f05b2 0xb6404d850c8063 0xc601884f30a9e) (w 0xa6c13e80250f01 0x70c18d82630526 0x76c0eb8361069a 0x2b428680370c96)) (q (w 0x155c047810d0a96 0xc7417380c90a92 0x153c16c80310192 0x32407a8390806f) (w 0x26c27980370062 0xcbc2a782d90a1a 0xde11681ac8063 0x154402880230a19)))))))) (q (q (q (q (q (q (q (w 0x742011c54f0062 0x10c09b40318b92 0x1ae108828c80cb 0xe5a045c2eb07f9) (w 0x1792046c2d70f9a 0xe5a01fc61b007e 0x122c1748385034e 0x99408b847707e6)) (q (w 0x101c2098415039e 0x274110839d036a 0x102417240a986d2 0x8840da80a9015f) (w 0x32617b81ba8153 0x153c011800d0a99 0x38e1b583248047 0x3be00281ed0925))) (q (q (w 0x782086c107058d 0x48e00681f906f2 0x9a40a481690d01 0x17ec04280e2827b) (w 0x7e409e85a10246 0xdbc21840858762 0x472042c439010a 0x10dc2f483c30336)) (q (w 0x3c411d84390592 0x4841c68388823b 0x38c00a8121830e 0x1e433682ff0602) (w 0x68427f806100da 0x474127824d01ce 0x7e4107851901e2 0x4760428009046a)))) (q (q (q (w 0xc0414880e30241 0x1b403c866d05fe 0x14427e806102e6 0x3411a81f90466) (w 0x1e607280e700db 0x2407881b700d9 0x47403c820f04a6 0x64a004c0850012)) (q (w 0x2608e800900a2 0x802036c2a10a31 0x1e0df80070102 0xb542d0832f0d21) (w 0x240df806d011e 0x7bc186868480db 0x9e203cc0050506 0x9342e4830501ce))) (q (q (w 0xbd43ab8079049e 0x2d408982cb010b 0x6fc05b860d0c2e 0x38e006841b06da) (w 0x83c10f826f0bf5 0x694036800d01c6 0xb2a004c13f0012 0x2401181a50f5a)) (q (w 0x96c020871680db 0x18b40f68119028a 0x84c06e82e1058e 0x24c002822301ae) (w 0x43407740d78132 0x1ee406c823f047a 0x26406b864f0366 0x240d280230126))))) (q (q (q (q (w 0x8f407740d78b6a 0x41c0d98129047e 0x102c18487c10e42 0x146406b87bb0632) (w 0x1b42da85a104d2 0xa240048023034a 0x10e414086a68013 0xf9c145406d8596)) (q (w 0x2c406bc439085e 0xb2c1268273041e 0x10e421b40dd8012 0x38e11d81cd07da) (w 0x376165828101ba 0x41e00281bf03a1 0xa4403e806906f1 0x6dc27e80d30112))) (q (q (w 0x2c4080810703f2 0xe7416582f504e6 0x172412581a100a2 0x8c07280dd0492) (w 0x10e4006800900da 0x2c407880d680d3 0x38c1278273041e 0x2403482cb0502)) (q (w 0x1b6321842680d3 0x15da03ec43f0ae9 0x3427f4089801a 0x47c01140d389fa) (w 0xd341b0875a81af 0x10142058427064e 0xa0433a83bf07de 0x16c01140dd825e)))) (q (q (q (w 0x1b6036860c80b7 0x186a071c28f0295 0xa406a41018272 0x41e2f2803f01ab) (w 0x4362bb805106b9 0x90a089c00d06d9 0xf2c0a940f381e6 0x4761e5818c8233)) (q (w 0x41208fc22105e5 0x18401141058212 0x17e02f802280c3 0x8a090c1f90045) (w 0x56c011412382ae 0x4a609f83c48047 0x342097c13f03f5 0x3461c582d705c6))) (q (q (w 0x2e423b8003022d 0x84410e844d07e6 0x4d40eb81d9053e 0x6fc0f8801303e6) (w 0x186c02081b88007 0xfbc045404183ea 0x2e638a85ba8117 0x2b205ec0bd0569)) (q (w 0xce433c808f0c5e 0x18340478338826b 0x4f615e875a8273 0x30a09fc2450ea1) (w 0x1404058812100c2 0x39407386cf0346 0x146c113824f049a 0xbb42e18579047e)))))) (q (q (q (q (q (w 0x2b400685a28187 0x742061c0c30293 0x9342e4870d0202 0x8fc0df8063007e) (w 0x30c110857900c7 0xbb42e185bf0b1a 0xb401585fe8187 0x40610c828c8057)) (q (w 0x146a03cc1e900f1 0x364076414b81b2 0x11cc0e484e90a16 0x163424a84410956) (w 0x193c1b980c30b7e 0x16ec006815d0442 0x53617685c307ba 0x3f40a6823d0af1))) (q (q (w 0x3f608482ed0b86 0xbc420980d90f15 0x1f14212811f0236 0x6cc2df858d01fa) (w 0x170c110864f001a 0xe5c3c740d985da 0x18d412b842700e2 0x1b940a640fd8442)) (q (w 0x3641a587bf03b6 0x30c2c681b301fa 0x36617685c30442 0xbb42e183a10af1) (w 0x1ec01f803081fb 0xc84014811708ee 0x16340ba8579037e 0xbb42e182210b7e)))) (q (q (q (w 0x67a018c0d901fa 0x6fc19080290296 0x3f411080c30b7e 0x170c018862501b2) (w 0x78a018c57905da 0x52401fc0d70242 0x16f2018c5bb0062 0x163428d822701ba)) (q (w 0xc417685c30b7e 0x89c10a83228063 0xc6018857881b3 0x2e421482630c29) (w 0x168c0a483d7073a 0xbb42e18031001a 0x5ac042820281bb 0x3742cc820d016a))) (q (q (w 0x1024203802d07ea 0x163433c86190172 0x341ce80c30b7e 0x170c01883d70d3e) (w 0x7f402b402d85da 0xb041b187c704da 0x794081867b0b3e 0x8b40a4848f097e)) (q (w 0x83c1108227044a 0x30c2df858d005a 0xc41eb869f001a 0xb62bc82ed0b86) (w 0xc61f181110751 0x15602a81b10f3d 0x15e2bc807d0759 0x16e02d805f0039))))) (q (q (q (q (w 0xd4409980a90b61 0xb42d7405f801a 0xd9c108860c80fb 0x22c04683990622) (w 0x304385870307de 0xbdc38d838b066a 0x6fc3868207000a 0xc1dc8638810b)) (q (w 0x92c12387430c36 0xe0df870d05ee 0x9418380c90535 0xac2ff8319062e) (w 0x59a015c005013a 0x2c411e82490106 0x18340518013012a 0xc39880d30c2e))) (q (q (w 0xac17b80e501d6 0x17c16685b3010a 0x5540df8005001a 0x19640d582528007) (w 0x3ac0db817b0e26 0x1d438682f702be 0x55400185a70b42 0xcc403e81bf000a)) (q (w 0x35c1e1400380ae 0x452009c1230046 0x1aac3028497004a 0x9a439083d904fe) (w 0x3c2d883990686 0x55409080050b66 0x8f40de4023801a 0xb0c129837502fe)))) (q (q (q (w 0x5ec38980730316 0x57c3d080eb036e 0x8c2d382f70b42 0x1f40018057000a) (w 0x8e19b85068007 0xf1c11e82a704e1 0x2dc011846b092e 0x1b840b34023837e)) (q (w 0xae11e80fb019e 0x15e1ae84570325 0x24007c121001d 0xc00683a306ba) (w 0xfbc0b8405f80ae 0x1cc12683df032e 0x16c203ac1b70e26 0x17c15c86bd001e))) (q (q (w 0x15d202bc057001a 0x1a62d0805f80d2 0xccc3ad831305a1 0xeac017807502be) (w 0x185c0318029033e 0x15d40df82f50c1a 0x16a41be80690b5a 0x169c2d082810b0a)) (q (w 0x88402f85ac80eb 0x82202fc5a100ea 0xbec389818107be 0x10943ad836480eb) (w 0xbc402683f70756 0x7341f7807502be 0x13614085850b52 0xfec00981250d15))))))) (q (q (q (q (q (q (w 0x6dc27e815f00c2 0x484026824d0342 0x16b42d3837d0aea 0x1684001805f00d2) (w 0x7ac158401380ae 0x10ac1cc83d707e2 0x79a026c2810eae 0x169406b81210bfa)) (q (w 0x89c10a820f009a 0x17c03485ad0026 0x16a42c285a70b42 0xb92001c00300ae) (w 0x95a009c1790702 0x9040b6404d87c2 0xab202bc10103ae 0xa40df829d0026))) (q (q (w 0x16a009c3210742 0x116a02fc0cb0176 0xa4050810700f6 0x6a428b407b800e) (w 0x16842ba85850b52 0x44403d40838b46 0x72c1d083210026 0x103c13582ce80f7)) (q (w 0x36c18a83190032 0x1ee420b82130446 0x26407740198366 0x1ee4010823f0126) (w 0x8bc10d81b3044e 0xe6c2d7402186be 0x83c1ad4085801a 0x22e21c825304a2)))) (q (q (q (w 0x81415f817d06cd 0xae420083ff0d42 0x8f411f843707da 0x10e400181b30476) (w 0xe8c04580190746 0x6cc04485b50b12 0x84001800d010a 0x3404485b50a32)) (q (w 0x8604180198006 0x20e0df812d042d 0x16b400c80690041 0xb7408e40698032) (w 0x1cc03a805507be 0x15d42d4823d0e26 0x15600c800300d2 0x46c214813d0651))) (q (q (w 0xf7c20384130f8a 0x2160d98225008a 0xcf2044c0270cfd 0x16142d48089058a) (w 0x1f2c12685c9042a 0x1a40d9857500aa 0x15600c80030b42 0xd1a044c1ef0fa9)) (q (w 0x334196408b872e 0x145c113808b0652 0x3ec24784b70112 0x1a40d9837d0b52) (w 0x8400185850b42 0x642ba823f047a 0x22415e84b08117 0x104c3e2811b0852))))) (q (q (q (q (w 0x89402283df010a 0x6cc1be85a90116 0x168401080690aea 0x21600180190b0a) (w 0x3b409387d708e9 0x944126822701b2 0x15d402a80850f96 0xdf42c285a90366)) (q (w 0x642d0802100d2 0x16400e40198006 0x1560df81d28043 0x1a619081070741) (w 0x89c329835901a1 0x1194255408581d2 0x22e055801c8113 0x5201dc03b052d))) (q (q (w 0x22a046c2ff0602 0x7f40fb408b814a 0x2561bf82288127 0x2660f982fd029d) (w 0x146204ec2cb0ba1 0xb7a052c52500a2 0x9f411840a9868a 0xeec03283bc8157)) (q (w 0x15c3c481a707f2 0x4342c14057881a 0x8ac15d82f280cb 0x101c1cf82d08173) (w 0xf4087802f080a 0xa9430b80b305ca 0x8ac14081bf05ea 0x18d401780948167)))) (q (q (q (w 0x3414085df0d0a 0x2ee04a86cc805f 0x34140864b03ae 0x1e3405d81ce8183) (w 0x204006828101aa 0x36002802f0182 0xbbc1aa87dd0525 0x2cc0b7803c8187)) (q (w 0x16d201ec281037e 0xd5415440b38226 0x2be05780de8193 0x1ac05c805703ad) (w 0x15e2ea8221023e 0xf5c19c808f023d 0xb6a035c32f0442 0x10c01d40b9865e))) (q (q (w 0x1c01480ff0eee 0xee04782ae800f 0x2d403180b7000d 0x6fc01d86170c1a) (w 0x173400285c50afa 0xb415c832f0596 0x1e2d9809d0442 0x1054073817701f1)) (q (w 0xc74036851f0682 0x28c02d850500fe 0x9dc07880bd018a 0xc843938029011e) (w 0x15f40df83a100c6 0x141108007073a 0xae4197809d0b9a 0x1442003c5b3005a)))))) (q (q (q (q (q (w 0x1ec0034043810a 0x75406a81d680b7 0x75401482ac80db 0x13203dc1bf03ae) (w 0xdd424a84970192 0x1ec11e80fb06ee 0x4c05b822100d2 0x72c0df80050e1a)) (q (w 0xc3c028879700b6 0x2541cc80228027 0x57c14986590582 0xbd4002837705ee) (w 0x8e14081bf0e1a 0x5ec026c2f702bd 0x1e5c009809d0046 0xa72009c051061e))) (q (q (w 0x4e40cf8079054e 0x1401e82f50c22 0x8840df870d061e 0x1c1d083210052) (w 0x8e0288797065e 0x35407380a30a11 0x75c0f9824f0162 0x184201ec617037e)) (q (w 0x9dc00b405b80f2 0xc7c098806100de 0xb9c13a85090172 0x5f412e85cb0e26) (w 0xa401e805b0222 0x3c427881d70c2e 0x1e5c011803b05ea 0x1440df830f000a)))) (q (q (q (w 0x4c03e832f000e 0x1404285188027 0xe2a011c013002f 0x8c052403d8dee) (w 0x13e4048802a80b7 0x75c30b802900b6 0x16d40df80050616 0x292015c0130b66)) (q (w 0x185c0ba825301d2 0x8e011802b043a 0x1c4c1c980f509fd 0x12c21c86a907aa) (w 0xae2d7832f0b72 0x3c4051809b09fd 0x5d407b825280b7 0x179411e816705ca))) (q (q (w 0x1464048805b0162 0x88419086170052 0x16bc197802b02ca 0x16d40df80050046) (w 0x147a009c0130b66 0x1e0028007010a 0x8e140816f0cf1 0x1b5c03681c1026d)) (q (w 0x1d5c34781950046 0x88418783990062 0x282011c005010a 0x401c82990112) (w 0x2ec05740018102 0x304000800d00da 0x14140802f0186 0x214110830f0046))))) (q (q (q (q (w 0x1c0288797000a 0x1cfc04340018026 0x13dc04780a3001b 0x3c4197809b00ae) (w 0x1f4035857b0a22 0x19400980070002 0x4c2bb40018026 0x544000c0030002)) (q (w 0x24404b80f88007 0x4ec0418063047a 0x42c07484f90542 0x16e41a480a509e2) (w 0x1940df80b3000a 0x10414c40078002 0x25c25481450282 0x4ec1a786170122))) (q (q (w 0x87c15082e10a2a 0x1c028851901d2 0xc3c0df80b3000a 0x292003c00100ca) (w 0x17427885090016 0xec06380cb017a 0x2e03e80f1065e 0x6cc00580510055)) (q (w 0x194000812f000e 0xafc161829a800f 0x32404c814304ae 0x35424a83770c82) (w 0x21411f823d00f6 0xcac110832105f2 0x6fc1a48055000a 0x175418780170002)))) (q (q (q (w 0x10c003400b800e 0xc0a005c00b000a 0x16c439380f104ee 0x40b2822104be) (w 0x72009c1bf065e 0x64402380cb0d2a 0x185c082807f0122 0xc8401d823f047a)) (q (w 0x106c000832b0442 0x4bc009807d065e 0x1f400380010baa 0x17405e40078016) (w 0x1c7c04580a30196 0x144400184f701ea 0x2c03e832f000e 0x600c8001025e))) (q (q (w 0x12dc19a839706f5 0x3a4170871b0716 0x1440d982f70a32 0x1f402583708007) (w 0x2cc00780650006 0x1e000803300a2 0x2e00080ad007d 0x3ba007c017000d)) (q (w 0x7140e38045013e 0x3c415b8409081a 0x16d4102879f004a 0x8fc03840138366) (w 0x8e3dc84270852 0x16bc19780130b65 0x400380ad001e 0x14c07d8092801f))))))))) (q (q (q (q (q (w 0x1e1430284b1092e 0xd042ca4013800a 0x9c00f814704fa 0x4ac3e283dd0026) (w 0xe740d982f70152 0x5540568005061e 0x4003800b001e 0x61414a80c4804b)) (q (w 0x4a407883c10162 0x1a6401140298502 0x57428280f30682 0x1c16980050836) (w 0x2c409381dc8047 0x1ee412880a701b2 0xb407881b30f96 0x106c01480228057))) (q (q (w 0x2b41978275002a 0x94016800700ce 0x3e000800b001e 0xf7c0c08215075d) (w 0x1c4c03a824d07e2 0x5617d81b700e6 0x1acc1148405031d 0x1414086730f42)) (q (w 0x12a4055402385ee 0x1f1407d811d07ba 0x9611e812b00ee 0x1f2014c00f0aed) (w 0x1c00780050086 0x98c1338296805b 0x16402e801d071e 0x31200ec001009e)))) (q (q (q (w 0x13dc07a801d001a 0xb41978511074e 0x3c0058007015a 0x482003c0010052) (w 0x1c00c400b8002 0x360008010800f 0xca007c0010159 0x403340118002)) (q (w 0x1c0d285ca8003 0x3c02f80c6803b 0x9ea014c0f1065e 0x3c406580c7017e) (w 0xb6003832f001e 0xbe197800f0be1 0x57a018c00b0051 0x16ec17b8281002a))) (q (q (w 0xc3c2e3800b005a 0x1c2d8801d0032 0xf200ac0070af6 0x12dc17b871b04fe) (w 0xb403e80e902c6 0xe642bb85b50a32 0x44028800b002a 0x5e00b801d8032)) (q (w 0x5c2d780290031 0xdc23540178016 0x10d2016c3450192 0x564016838702ee) (w 0xe6402480350e16 0xa04151804d01d6 0xb4018807c805b 0x5c00c801d000a))))) (q (q (q (q (w 0xa403e4015802a 0x540058511010a 0x2e00c801d000a 0x2c28f40158b66) (w 0x1f401880188017 0x440058005010a 0x2e00c801500a2 0xcbc01781ff0041)) (q (w 0x5e00385b0802b 0x4400580b30005 0x4403e80510aee 0x6cc37c80168007) (w 0x76005807d05ee 0x9c2108147003d 0xf7401280130f72 0x1be4201857b0046))) (q (q (w 0x6cc00d85f70256 0x74003800b05ee 0x6403e8003000a 0x1c00480648007) (w 0xcfc19c40098022 0x2400b800f065e 0x1c2008c0030032 0x94213842905d6)) (q (w 0x2c41c8813f0682 0x140c11f8015011a 0x1474113809b049a 0x4197800d01e2) (w 0x6cc2e3857b001e 0xc00c8009000a 0x6003800b0022 0x464015812701c5)))) (q (q (w 0xcbc19c8225023a 0x1a7c330837d001e 0x46c20180e10bee 0x2c3d681b307ae) (w 0x1a5c09a40058012 0x2420d8005065e 0x6400180110002 0x19061e)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h56 h58 h59 h64 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2748102 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1458 21),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u1 Z3 1)⟩,⟨(R u1 Z408 1),(R u36 Z1773 36),Z3500,(R u1 Z408 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2052,Z3909,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1105 85),Z2439,(R Z4060 u91 91),(R u85 Z1105 85)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1513 32),Z3178,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z481 u12 12),(R u37 Z1878 37),Z3612,(R Z481 u12 12)⟩,⟨Z927,(R (R Z2168 u105 105) u122 122),(R Z3955 u78 78),Z927⟩,⟨Z1182,Z2548,(R Z4114 u107 107),Z1182⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1579 u15 15) u63 63),Z3319,(R u1 Z103 1)⟩,⟨(R u76 Z606 76),(R u37 Z1910 37),Z3752,(R u76 Z606 76)⟩,⟨Z990,Z2329,Z4008,Z990⟩,⟨(R u57 Z1242 57),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4136,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 (R u65 Z1698 65) 101),Z3417,(R u76 Z184 76)⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1987 101),Z3825,(R (R u79 Z773 79) u111 111)⟩,⟨(R u21 Z1048 21),Z2349,Z4037,(R u21 Z1048 21)⟩,⟨(R (R Z1337 u89 89) u122 122),Z2770,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1475 85),(R u57 Z2925 57),(R u1 Z11 1)⟩,⟨(R u65 Z437 65),(R (R (R Z1812 u100 100) u107 107) u115 115),Z3506,(R u65 Z437 65)⟩,⟨Z897,(R u57 Z2074 57),Z3916,Z897⟩,⟨(R u85 Z1111 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4083 u107 107),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1517,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z43 1)⟩,⟨(R u76 Z499 76),(R u37 (R Z1888 u5 5) 37),Z3639,(R u76 Z499 76)⟩,⟨Z942,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3984,Z942⟩,⟨(R u32 Z1193 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4118,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1614 32),Z3323,(R u65 Z117 65)⟩,⟨(R u76 Z616 76),(R u101 Z1934 101),Z3756,(R u76 Z616 76)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2335,Z4020,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1256,(R u37 (R u21 Z2710 21) 37),Z4143,Z1256⟩⟩,⟨⟨(R u79 Z331 79),(R u36 Z1726 36),Z3427,(R u79 Z331 79)⟩,⟨(R u32 Z793 32),(R u36 Z2016 36),Z3870,(R u32 Z793 32)⟩,⟨(R u85 Z1061 85),Z2356,Z4042,(R u85 Z1061 85)⟩,⟨Z1352,(R Z2802 u120 120),Z1352,Z1352⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1501 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z21 65)⟩,⟨Z465,(R u36 Z1831 36),Z3522,Z465⟩,⟨Z901,Z2135,(R (R Z3945 u78 78) u91 91),Z901⟩,⟨(R u21 Z1133 21),(R Z2483 u111 111),Z4087,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1525,(R (R Z3207 u122 122) u125 125),(R u65 Z68 65)⟩,⟨Z512,(R u101 Z1892 101),Z3665,Z512⟩,⟨Z946,(R (R (R Z2270 u100 100) u107 107) u124 124),Z3996,Z946⟩,⟨(R u32 Z1199 32),(R (R Z2589 u113 113) u122 122),(R Z4125 u107 107),(R u32 Z1199 32)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z3328,(R u36 Z151 36)⟩,⟨(R u79 Z657 79),(R u101 Z1939 101),Z3773,(R u79 Z657 79)⟩,⟨Z1028,Z2341,Z4025,Z1028⟩,⟨Z1296,(R u101 (R u85 Z2736 85) 101),(R Z4152 u115 115),Z1296⟩⟩,⟨⟨(R u79 Z344 79),Z1732,Z3469,(R u79 Z344 79)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u56 (R u36 Z2023 36) 56),Z3899,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1073 85),Z2369,(R Z4051 u91 91),(R u85 Z1073 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u56 Z2813 56),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1507,(R Z3129 u63 63),(R u65 Z26 65)⟩,⟨Z477,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3559,Z477⟩,⟨Z908,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3951 u78 78) u107 107),Z908⟩,⟨(R u85 Z1166 85),(R u57 Z2490 57),Z4093,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1550 u78 78) u96 96),(R u127 Z3293 127),(R u1 Z90 1)⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 (R Z1904 u69 69) 101),Z3742,(R (R Z534 u12 12) u15 15)⟩,⟨Z959,(R u37 Z2284 37),Z4002,Z959⟩,⟨Z1214,Z2613,(R Z4131 u107 107),Z1214⟩⟩,⟨⟨(R u76 Z172 76),(R u37 (R u1 Z1672 1) 37),Z3372,(R u76 Z172 76)⟩,⟨Z684,(R u37 Z1961 37),Z3817,Z684⟩,⟨Z1039,Z2345,Z4029,Z1039⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u56 Z2765 56),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,(R Z1760 u100 100),Z3489,Z400⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2029 36),Z3904,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1080 21),(R (R Z2406 u15 15) u63 63),(R Z4056 u91 91),(R u21 Z1080 21)⟩,⟨(R u76 Z1434 76),(R u56 Z2863 56),(R u76 Z1434 76),(R u76 Z1434 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1461 21),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u1 Z5 1)⟩,⟨(R u1 Z414 1),(R u36 Z1774 36),Z3501,(R u1 Z414 1)⟩,⟨Z883,(R (R Z2058 u100 100) u120 120),Z3910,Z883⟩,⟨(R u85 Z1107 85),Z2444,(R Z4063 u91 91),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z37 1),(R u32 Z1514 32),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u1 Z37 1)⟩,⟨(R u76 Z488 76),(R u37 Z1879 37),Z3613,(R u76 Z488 76)⟩,⟨Z929,(R Z2169 u122 122),(R Z3956 u78 78),Z929⟩,⟨(R u32 Z1187 32),Z2551,Z4115,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z104 1),(R u127 (R u79 Z1595 79) 127),Z3320,(R u1 Z104 1)⟩,⟨(R u76 Z612 76),(R u37 Z1911 37),Z3753,(R u76 Z612 76)⟩,⟨Z992,Z2330,Z4014,Z992⟩,⟨(R u57 Z1245 57),(R (R (R (R Z2694 u100 100) u115 115) u120 120) u124 124),Z4139,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z268 u5 5),Z1712,Z3418,(R Z268 u5 5)⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z1988 101),Z3854,(R (R u79 Z775 79) u111 111)⟩,⟨(R u21 Z1050 21),Z2351,Z4039,(R u21 Z1050 21)⟩,⟨(R (R Z1338 u89 89) u122 122),Z2771,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1481 85),(R u57 Z2926 57),(R u1 Z16 1)⟩,⟨(R u65 Z443 65),(R u36 Z1819 36),Z3517,(R u65 Z443 65)⟩,⟨Z898,(R u57 Z2076 57),(R Z3942 u78 78),Z898⟩,⟨(R u85 Z1112 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4084 u107 107),(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1518,Z3204,(R u1 Z44 1)⟩,⟨(R u76 Z500 76),(R u101 Z1889 101),Z3641,(R u76 Z500 76)⟩,⟨Z943,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3986 u91 91),Z943⟩,⟨(R u56 Z1195 56),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4119,(R u56 Z1195 56)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1620 32),Z3325,(R u65 Z126 65)⟩,⟨(R u76 Z617 76),(R u101 Z1935 101),Z3757,(R u76 Z617 76)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2336,Z4021,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1288,(R u37 (R u21 Z2716 21) 37),Z4146,Z1288⟩⟩,⟨⟨Z333,(R u36 Z1727 36),Z3428,Z333⟩,⟨(R u32 Z797 32),(R u56 (R u36 Z2017 36) 56),Z3871,(R u32 Z797 32)⟩,⟨(R u85 Z1064 85),Z2358,(R Z4043 u115 115),(R u85 Z1064 85)⟩,⟨Z1353,(R Z2803 u120 120),Z1353,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1503 32),(R u57 Z3111 57),(R u65 Z22 65)⟩,⟨Z466,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3524,Z466⟩,⟨Z903,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3947 u78 78),Z903⟩,⟨(R u21 Z1140 21),(R Z2484 u111 111),Z4088,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1533,(R (R Z3209 u122 122) u125 125),(R u65 Z70 65)⟩,⟨Z528,(R u101 Z1894 101),Z3666,Z528⟩,⟨Z954,Z2276,(R Z3997 u107 107),Z954⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2591 u113 113) u122 122),(R (R Z4126 u107 107) u115 115),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3351,(R u36 Z157 36)⟩,⟨(R (R Z669 u69 69) u78 78),Z1958,Z3774,(R (R Z669 u69 69) u78 78)⟩,⟨Z1033,Z2342,Z4026,Z1033⟩,⟨Z1305,(R u101 (R u85 Z2742 85) 101),Z4158,Z1305⟩⟩,⟨⟨(R Z349 u69 69),Z1737,Z3470,(R Z349 u69 69)⟩,⟨(R u79 Z812 79),(R u56 Z2025 56),Z3900,(R u79 Z812 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2379 u78 78),(R Z4052 u91 91),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2832 u63 63),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1510,Z3158,(R u65 Z27 65)⟩,⟨Z478,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3560,Z478⟩,⟨Z920,(R (R Z2164 u105 105) u122 122),(R Z3952 u78 78),Z920⟩,⟨(R u85 Z1168 85),Z2511,Z4094,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1553,(R (R (R Z3316 u96 96) u120 120) u124 124),(R u1 Z91 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1906 37),Z3745,(R u79 (R u76 Z539 76) 79)⟩,⟨Z962,(R u37 Z2287 37),(R Z4003 u115 115),Z962⟩,⟨Z1220,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4133,Z1220⟩⟩,⟨⟨(R u76 Z175 76),(R u37 (R u1 Z1677 1) 37),Z3412,(R u76 Z175 76)⟩,⟨Z687,(R u37 Z1969 37),Z3820,Z687⟩,⟨Z1040,Z2346,Z4032,Z1040⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u56 Z2766 56),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,(R Z1761 u100 100),Z3491,Z401⟩,⟨(R u21 (R u1 Z847 1) 21),(R u56 (R u36 Z2030 36) 56),Z3905,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1081 21),(R (R Z2408 u15 15) u63 63),(R Z4057 u91 91),(R u21 Z1081 21)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R u56 Z2869 56),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1462 21),(R u57 Z2923 57),(R u1 Z7 1)⟩,⟨(R u1 Z420 1),Z1782,Z3503,(R u1 Z420 1)⟩,⟨Z894,(R u57 Z2067 57),(R Z3911 u115 115),Z894⟩,⟨(R u85 Z1109 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4081,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1515 32),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u1 Z38 1)⟩,⟨(R u76 Z489 76),(R u37 Z1882 37),Z3632,(R u76 Z489 76)⟩,⟨Z936,Z2188,(R Z3959 u78 78),Z936⟩,⟨(R u56 Z1189 56),Z2560,Z4116,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z115 65),(R u127 (R u79 Z1599 79) 127),Z3321,(R u65 Z115 65)⟩,⟨(R u76 Z613 76),(R u37 Z1913 37),Z3754,(R u76 Z613 76)⟩,⟨Z1001,Z2332,Z4017,Z1001⟩,⟨(R u57 Z1248 57),(R (R (R (R Z2698 u100 100) u115 115) u120 120) u124 124),(R Z4141 u115 115),(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u36 Z1723 36),Z3420,(R (R Z298 u69 69) u78 78)⟩,⟨Z777,(R u101 Z2000 101),Z3866,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2353,(R Z4040 u107 107),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2778,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1487 85),(R u57 Z2927 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z455 u89 89) u105 105),(R u36 Z1822 36),Z3519,(R (R Z455 u89 89) u105 105)⟩,⟨Z899,(R u57 Z2080 57),(R Z3943 u78 78),Z899⟩,⟨(R u21 Z1130 21),Z2478,Z4085,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1519,(R (R Z3205 u122 122) u125 125),(R u1 Z45 1)⟩,⟨(R u76 Z501 76),(R u101 Z1890 101),Z3661,(R u76 Z501 76)⟩,⟨Z944,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3991,Z944⟩,⟨(R u32 Z1196 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4122,(R u32 Z1196 32)⟩⟩,⟨⟨Z139,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3326,Z139⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1936 101),Z3765,(R (R Z640 u5 5) u15 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2339,Z4023,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1293,(R u37 (R u21 Z2719 21) 37),(R Z4148 u115 115),Z1293⟩⟩,⟨⟨(R u79 Z334 79),(R u36 Z1728 36),Z3443,(R u79 Z334 79)⟩,⟨(R (R Z799 u12 12) u15 15),(R u56 Z2019 56),Z3872,(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1066 85),Z2366,Z4045,(R u85 Z1066 85)⟩,⟨Z1355,Z2806,Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1504 32),(R u57 Z3112 57),(R u65 Z23 65)⟩,⟨Z469,(R (R (R u36 Z1840 36) u44 44) u164 164),Z3525,Z469⟩,⟨Z904,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3948 u78 78),Z904⟩,⟨(R u21 Z1142 21),(R Z2485 u111 111),(R Z4090 u115 115),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1544,(R Z3210 u122 122),(R u65 Z71 65)⟩,⟨Z532,(R u101 Z1895 101),Z3668,Z532⟩,⟨Z956,(R u37 Z2278 37),(R Z3998 u107 107),Z956⟩,⟨(R u56 Z1201 56),(R (R Z2592 u113 113) u122 122),(R Z4127 u107 107),(R u56 Z1201 56)⟩⟩,⟨⟨(R u36 Z160 36),Z1659,Z3352,(R u36 Z160 36)⟩,⟨Z681,(R u37 Z1959 37),Z3811,Z681⟩,⟨Z1034,Z2343,(R Z4027 u115 115),Z1034⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2753,Z4159,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z378 u136 136),Z1755,Z3471,(R Z378 u136 136)⟩,⟨(R u76 Z821 76),Z2026,Z3901,(R u76 Z821 76)⟩,⟨(R u21 Z1077 21),Z2383,(R Z4054 u91 91),(R u21 Z1077 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2855 u115 115) u120 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1511 32),Z3166,(R u65 Z31 65)⟩,⟨Z479,(R u37 Z1873 37),Z3598,Z479⟩,⟨Z923,(R (R Z2166 u105 105) u122 122),(R Z3953 u78 78),Z923⟩,⟨(R u85 Z1169 85),Z2541,Z4099,(R u85 Z1169 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1554 32),Z3317,(R u1 Z92 1)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1907 37),Z3746,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z984 u91 91) u115 115),(R u37 Z2290 37),(R Z4004 u115 115),(R (R Z984 u91 91) u115 115)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4134 u115 115),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R u37 (R u1 Z1678 1) 37),Z3413,(R u76 Z178 76)⟩,⟨Z690,(R u37 Z1970 37),Z3823,Z690⟩,⟨(R u21 Z1044 21),Z2347,(R Z4034 u91 91),(R u21 Z1044 21)⟩,⟨Z1331,(R u56 Z2767 56),Z1331,Z1331⟩⟩,⟨⟨Z404,(R u36 Z1770 36),Z3493,Z404⟩,⟨(R u21 (R u1 Z849 1) 21),(R u56 Z2031 56),Z3907,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1083 21),Z2435,(R (R Z4058 u91 91) u115 115),(R u21 Z1083 21)⟩,⟨(R u21 Z1452 21),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1470 u157 157),(R u57 Z2924 57),(R u1 Z9 1)⟩,⟨(R Z429 u137 137),Z1785,Z3505,(R Z429 u137 137)⟩,⟨Z896,(R u57 Z2070 57),Z3913,Z896⟩,⟨(R u85 Z1110 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4082,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1516 32),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u1 Z39 1)⟩,⟨Z495,(R u37 Z1885 37),Z3635,Z495⟩,⟨Z941,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3982,Z941⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z4117 u115 115),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1609 32),Z3322,(R u65 Z116 65)⟩,⟨(R u76 Z614 76),(R Z1931 u166 166),Z3755,(R u76 Z614 76)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2333,(R Z4018 u91 91),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1251 57),Z2700,Z4142,(R u57 Z1251 57)⟩⟩,⟨⟨Z300,(R u36 Z1724 36),Z3424,Z300⟩,⟨(R u32 Z791 32),Z2011,Z3868,(R u32 Z791 32)⟩,⟨(R u85 Z1060 85),Z2354,Z4041,(R u85 Z1060 85)⟩,⟨(R Z1340 u122 122),Z2797,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1500,(R u57 Z2928 57),(R u65 Z19 65)⟩,⟨Z459,(R u36 Z1825 36),Z3521,Z459⟩,⟨Z900,Z2117,(R Z3944 u78 78),Z900⟩,⟨(R u21 Z1131 21),(R Z2482 u111 111),Z4086,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1520,(R (R Z3206 u122 122) u125 125),(R u65 Z65 65)⟩,⟨Z505,(R u101 Z1891 101),Z3663,Z505⟩,⟨Z945,(R u76 Z2262 76),Z3992,Z945⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2588 u113 113) u122 122),(R Z4124 u107 107),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z3327,Z141⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1937 101),Z3769,(R (R Z642 u5 5) u15 15)⟩,⟨Z1027,Z2340,(R Z4024 u107 107),Z1027⟩,⟨Z1294,(R u37 (R u21 Z2720 21) 37),(R Z4149 u115 115),Z1294⟩⟩,⟨⟨(R u79 Z335 79),Z1729,Z3449,(R u79 Z335 79)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z2022 36),(R Z3896 u78 78),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1068 85),Z2367,Z4048,(R u85 Z1068 85)⟩,⟨Z1358,(R u56 Z2812 56),Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1506,(R u57 Z3124 57),(R u65 Z25 65)⟩,⟨Z476,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3557,Z476⟩,⟨Z906,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3950 u78 78),Z906⟩,⟨(R u21 Z1144 21),Z2487,Z4092,(R u21 Z1144 21)⟩⟩,⟨⟨Z88,(R (R Z1547 u78 78) u96 96),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z88⟩,⟨(R (R Z533 u12 12) u15 15),(R u101 Z1898 101),Z3670,(R (R Z533 u12 12) u15 15)⟩,⟨Z957,(R u37 Z2281 37),Z4000,Z957⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2610,(R Z4128 u107 107),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R Z162 u12 12),(R u37 (R u1 Z1666 1) 37),Z3355,(R Z162 u12 12)⟩,⟨Z683,(R u37 Z1960 37),Z3816,Z683⟩,⟨Z1036,Z2344,Z4028,Z1036⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 Z2764 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z386,Z1758,Z3488,Z386⟩,⟨(R u21 (R u1 Z836 1) 21),(R u56 (R u36 Z2028 36) 56),(R Z3902 u91 91),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1078 21),Z2387,(R (R Z4055 u91 91) u107 107),(R u21 Z1078 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u56 Z2862 56),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1512 32),Z3168,(R u65 Z32 65)⟩,⟨(R Z480 u12 12),(R u37 Z1875 37),Z3610,(R Z480 u12 12)⟩,⟨Z924,(R (R Z2167 u105 105) u122 122),(R (R Z3954 u78 78) u115 115),Z924⟩,⟨(R u85 Z1171 85),Z2547,Z4100,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1558 32),Z3318,(R u1 Z102 1)⟩,⟨(R u76 Z600 76),(R u37 Z1908 37),Z3749,(R u76 Z600 76)⟩,⟨Z989,(R (R (R Z2325 u105 105) u111 111) u125 125),Z4007,Z989⟩,⟨(R u57 Z1239 57),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4135,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z181 76),(R u101 (R u65 Z1692 65) 101),Z3415,(R u76 Z181 76)⟩,⟨(R (R u79 Z772 79) u111 111),(R u37 Z1972 37),Z3824,(R (R u79 Z772 79) u111 111)⟩,⟨(R u21 Z1046 21),Z2348,Z4036,(R u21 Z1046 21)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u56 Z2768 56),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z406,(R u36 Z1771 36),Z3495,Z406⟩,⟨(R u85 (R u65 Z862 65) 85),Z2046,(R Z3908 u107 107),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1085 21),Z2437,(R Z4059 u91 91),(R u21 Z1085 21)⟩,⟨(R u21 Z1456 21),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
