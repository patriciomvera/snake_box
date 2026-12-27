import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2752696 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 7449485359) (lf 14967038159) (lf 3187075)) (node (lf 113809185431687) (lf 136901614297269) (lf 68726792429613) (lf 917539)) (node (lf 981886983818403986) (lf 11953940565911115702276) (lf 17249042680) (lf 15772336214)) (node (lf 127005338443943) (lf 14966989007) (lf 3227973) (lf 127005338443943))) (node (node (lf 4630683653) (lf 7583703087) (lf 195720318328900) (lf 1179683)) (node (lf 1204243) (lf 16845856923) (lf 69826438291503) (lf 15771959336)) (node (lf 122056126677134) (lf 127008023109831) (lf 3408153) (lf 138553901154406)) (node (lf 1333091880732491784) (lf 712789) (lf 3490125) (lf 1333091880732491784))) (node (node (lf 4765048839) (lf 169328817643556) (lf 196819494158374) (lf 11275567144)) (node (lf 117110136283283) (lf 139100905906333) (lf 141303956185305) (lf 12080627764)) (node (lf 55528894308389) (lf 1679555) (lf 3506473) (lf 55528894308389)) (node (lf 385069) (lf 119311441649815) (lf 3277149) (lf 385069))) (node (node (lf 2751537157) (lf 170428463505430) (lf 136355080093864) (lf 12080930868)) (node (lf 12282159251) (lf 516157) (lf 208915598639164) (lf 1597552)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 3408183) (lf 6641602578041397330052)) (node (lf 7315267629) (lf 6376087579) (lf 3539303) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 14967038159) (lf 3416479)) (node (lf 13892706439) (lf 136351858475188) (lf 139104127590573) (lf 16912449571)) (node (lf 86321998758028) (lf 125908377182341) (lf 3227907) (lf 14362329174)) (node (lf 100617059360903) (lf 16040714439) (lf 3375433) (lf 100617059360903))) (node (node (lf 11074084997) (lf 11216124826914795126824) (lf 130307766132933) (lf 12214992950)) (node (lf 12013707411) (lf 8389107771) (lf 131407344877742) (lf 11275321384)) (node (lf 999903581216882830) (lf 1035945575865442498) (lf 3195163) (lf 2031723)) (node (lf 97318121824393) (lf 712723) (lf 3375445) (lf 97318121824393))) (node (node (lf 13355786375) (lf 101716973740197) (lf 128108608413863) (lf 14228357204)) (node (lf 117110136283269) (lf 1564735) (lf 140754200363224) (lf 125356540198966)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 3244331) (lf 88255274378863047984037892)) (node (lf 1433773) (lf 118761685827734) (lf 3514795) (lf 1433773))) (node (node (lf 92918464454789) (lf 101717107957927) (lf 909419) (lf 1597603)) (node (lf 14429642887) (lf 1614019) (lf 139105067180221) (lf 117661971955796)) (node (lf 1368103) (lf 13758931085) (lf 3522871) (lf 1368103)) (node (lf 11879686309) (lf 68725718605909) (lf 3211631) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 17248755921) (lf 3539325)) (node (lf 114910844559503) (lf 1414164371881811994) (lf 1135037413930401964) (lf 98967321215016)) (node (lf 10403111055) (lf 1630279) (lf 3326211) (lf 15301738596)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 3490121) (lf 6715398561535624495238))) (node (node (lf 11074183301) (lf 12282405043) (lf 1062977070778040516) (lf 15302000740)) (node (lf 3556941843) (lf 8389107757) (lf 1657386792662171728) (lf 117659824472116)) (node (lf 1351843) (lf 5436383241) (lf 3309861) (lf 1032299)) (node (lf 128105521225897) (lf 14497259716) (lf 3490133) (lf 128105521225897))) (node (node (lf 11208417415) (lf 101716973625493) (lf 1044962122311188646) (lf 1278059)) (node (lf 1237015) (lf 8523341879) (lf 16980599003) (lf 12214730806)) (node (lf 125905692598437) (lf 1679437) (lf 3244337) (lf 125905692598437)) (node (lf 1433763) (lf 136903762043093) (lf 3457381) (lf 1433763))) (node (node (lf 1155085) (lf 100617327796375) (lf 2056427) (lf 14362632278)) (node (lf 172041) (lf 5704884293) (lf 139105000063164) (lf 15772319828)) (node (lf 56628540153895) (lf 6376005711) (lf 3375425) (lf 56628540153895)) (node (lf 11611185293) (lf 1567320846287716428) (lf 3408241) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 140752388292816) (lf 3441023)) (node (lf 7674638247921714299016) (lf 16845873339) (lf 62129856897071) (lf 117659019165736)) (node (lf 14966546575) (lf 5839052807) (lf 3383707) (lf 15435915366)) (node (lf 10920688686960707141640) (lf 1513271052884099148) (lf 3244363) (lf 10920688686960707141640))) (node (node (lf 1105927) (lf 12282388627) (lf 1062977070777794724) (lf 16912613500)) (node (lf 5704687637) (lf 139100906021021) (lf 2056419) (lf 15772057652)) (node (lf 1351717) (lf 180325276221448) (lf 3375401) (lf 1032304)) (node (lf 8560081976655523119240) (lf 118761551593620) (lf 3424599) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 846776247694688404) (lf 128108608659625) (lf 1278078)) (node (lf 5838659591) (lf 12819325111) (lf 2072701) (lf 14228676692)) (node (lf 99517413499013) (lf 6241755205) (lf 3473717) (lf 99517413499013)) (node (lf 1053944579064430754) (lf 1794139) (lf 3408231) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 828762948696850582) (lf 62129722662957) (lf 15436374118)) (node (lf 12550643867) (lf 5704818693) (lf 210015244632126) (lf 14228111444)) (node (lf 88858040197222780681601030) (lf 7449862223) (lf 3506497) (lf 88858040197222780681601030)) (node (lf 8707709976289488437388) (lf 1576312102422495310) (lf 3506545) (lf 8707709976289488437388))))) (node (node (node (node (lf 1106053) (lf 4228243495) (lf 1827031) (lf 3219847)) (node (lf 11745239183) (lf 136901614297257) (lf 110016382146554406048989228) (lf 1335408)) (node (lf 103914386186389) (lf 125908377247941) (lf 3162371) (lf 14362214486)) (node (lf 100616656707719) (lf 16040730831) (lf 3342661) (lf 100616656707719))) (node (node (lf 4630814725) (lf 3288703017) (lf 195720318328868) (lf 1335440)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 110620845065368920025317422) (lf 11275206696)) (node (lf 122058542629014) (lf 118211393151111) (lf 3473689) (lf 15436071014)) (node (lf 101716168335525) (lf 745557) (lf 3359055) (lf 101716168335525))) (node (node (lf 9597689991) (lf 169328817643540) (lf 1612349146650951718) (lf 12080873524)) (node (lf 99516339626117) (lf 851282596235411612) (lf 141303956185273) (lf 13087719478)) (node (lf 55528088969221) (lf 1794253) (lf 3522857) (lf 55528088969221)) (node (lf 483373) (lf 122609976533143) (lf 3211615) (lf 483373))) (node (node (lf 73733) (lf 170427993604118) (lf 136355080077480) (lf 12214255651)) (node (lf 14429642899) (lf 516145) (lf 1711436585126035516) (lf 2031811)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 3424567) (lf 8412490009117514285188)) (node (lf 4094009381) (lf 16846151899) (lf 3178861) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 14967054545) (lf 3441021)) (node (lf 13892968591) (lf 136351858475176) (lf 130307497500845) (lf 16912769148)) (node (lf 103364630364308) (lf 954875284410613892) (lf 3252619) (lf 126459138850916)) (node (lf 127005875364007) (lf 13893165199) (lf 3408201) (lf 127005875364007))) (node (node (lf 13221568645) (lf 97318524493969) (lf 130307766132901) (lf 1597584)) (node (lf 12013756563) (lf 68723570860085) (lf 131407344681134) (lf 100067638165556)) (node (lf 1335331) (lf 963883583311200390) (lf 3326235) (lf 2031851)) (node (lf 101716168335497) (lf 1744981) (lf 3391829) (lf 101716168335497))) (node (node (lf 10134610055) (lf 101716973740181) (lf 127008828350631) (lf 14362574934)) (node (lf 810733704834072708) (lf 4228341815) (lf 140754200363192) (lf 126456051843126)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 3309867) (lf 88255274414894044026257412)) (node (lf 1417379) (lf 999917878962077846) (lf 3375461) (lf 1417379))) (node (node (lf 92368171745412) (lf 105015777091735) (lf 1941739) (lf 14227767331)) (node (lf 14429905047) (lf 1630403) (lf 140754468946156) (lf 125358553464916)) (node (lf 30239724216359) (lf 15906480269) (lf 3359035) (lf 30239724216359)) (node (lf 12685025453) (lf 68725718556749) (lf 3285391) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 14899937488) (lf 3359103)) (node (lf 114908697043081) (lf 12819341499) (lf 1957999) (lf 100066832859176)) (node (lf 12819062935) (lf 5839118407) (lf 3350935) (lf 16644866148)) (node (lf 8486285992611741450374) (lf 1712209) (lf 3539273) (lf 8486285992611741450374))) (node (node (lf 13221666949) (lf 12550840499) (lf 1062977070778040484) (lf 15436218470)) (node (lf 5704425491) (lf 68723570810925) (lf 1657386792662171696) (lf 125356405981236)) (node (lf 1368227) (lf 180325276237892) (lf 3211559) (lf 1925246)) (node (lf 128105521160329) (lf 14497259668) (lf 3539285) (lf 128105521160329))) (node (node (lf 13355901063) (lf 846777897163571364) (lf 1071984270166769830) (lf 1278064)) (node (lf 3691175955) (lf 8523341871) (lf 16980598971) (lf 16644489270)) (node (lf 99517145063557) (lf 5436448837) (lf 3375413) (lf 99517145063557)) (node (lf 1532079) (lf 16711885015) (lf 3506533) (lf 1532079))) (node (node (lf 86321394720901) (lf 105015642742935) (lf 1941613) (lf 15301640227)) (node (lf 153933104447496) (lf 6778626117) (lf 140754468831420) (lf 14227996756)) (node (lf 56627600613383) (lf 7449747535) (lf 3408193) (lf 56627600613383)) (node (lf 15906218149) (lf 1826911) (lf 3441009) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 16040452239) (lf 17181638864) (lf 3473791)) (node (lf 936845489248256140) (lf 12819325083) (lf 69826572574799) (lf 125355600674856)) (node (lf 14966841499) (lf 56630687948871) (lf 3277077) (lf 15772467302)) (node (lf 1333091880732508196) (lf 14027448465) (lf 3260747) (lf 1333091880732508196))) (node (node (lf 1543626759) (lf 6863008549520194945170) (lf 1892455) (lf 1179774)) (node (lf 10182981059645083369476) (lf 103915996946589) (lf 2056371) (lf 12080513076)) (node (lf 29140078370853) (lf 745549) (lf 3408169) (lf 16913465468)) (node (lf 8560118005452542083208) (lf 1761367) (lf 3473751) (lf 8560118005452542083208))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 136904835915945) (lf 11274616867)) (node (lf 5838921751) (lf 12819292335) (lf 68726792364093) (lf 14362894422)) (node (lf 125906229502117) (lf 7315497029) (lf 3506485) (lf 125906229502117)) (node (lf 1417261) (lf 6376104027) (lf 3424615) (lf 1417261))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 68727060930637) (lf 1925155)) (node (lf 14698127515) (lf 6778560517) (lf 210015244501054) (lf 125358687682646)) (node (lf 88859811084653856798556166) (lf 7449731087) (lf 3522881) (lf 88859811084653856798556166)) (node (lf 1433647) (lf 1576329145188302926) (lf 3539313) (lf 1433647))))) (node (node (node (node (lf 1204357) (lf 7449468967) (lf 1827023) (lf 3375485)) (node (lf 13892722831) (lf 136901614280873) (lf 110016824868412175078228012) (lf 2031651)) (node (lf 103914386137229) (lf 117111747289221) (lf 3187075) (lf 16644751446)) (node (lf 127005875314855) (lf 14027448463) (lf 3211591) (lf 127005875314855))) (node (node (lf 9463472261) (lf 7583703085) (lf 195719848296484) (lf 11275468840)) (node (lf 1812127763) (lf 1548349) (lf 110621361574202983892762670) (lf 16644374568)) (node (lf 122058542629006) (lf 127007486173319) (lf 3490073) (lf 917611)) (node (lf 128104447402149) (lf 696339) (lf 3457359) (lf 128104447402149))) (node (node (lf 10134560903) (lf 169328347742228) (lf 131407277777095) (lf 12215091254)) (node (lf 117108525670533) (lf 1135011022429913260) (lf 141303956054201) (lf 116560447045686)) (node (lf 55528894341157) (lf 1925325) (lf 3162411) (lf 55528894341157)) (node (lf 483375) (lf 122060287959238) (lf 3293535) (lf 483375))) (node (node (lf 335881) (lf 1396149973036613654) (lf 1925227) (lf 12215148598)) (node (lf 118209782145171) (lf 499761) (lf 1711436585126035516) (lf 16913031292)) (node (lf 8412526037914533249156) (lf 14027432077) (lf 3473719) (lf 8412526037914533249156)) (node (lf 7315234853) (lf 16846119067) (lf 3309933) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 11879702671) (lf 17248805081) (lf 3473789)) (node (lf 927837190414786694) (lf 136351858458792) (lf 139104127393965) (lf 1032227)) (node (lf 103364630364300) (lf 1026932878448541828) (lf 3260675) (lf 15301697636)) (node (lf 127005338427527) (lf 16040845519) (lf 3424585) (lf 127005338427527))) (node (node (lf 11074117765) (lf 97318390276241) (lf 128108474179749) (lf 14228258900)) (node (lf 801725406134829203) (lf 4094074925) (lf 62129856946257) (lf 13087703092)) (node (lf 303139) (lf 1035941177349128326) (lf 3178789) (lf 16912449643)) (node (lf 101716705222821) (lf 1531274456545656852) (lf 3424597) (lf 101716705222821))) (node (node (lf 11208351879) (lf 103916265447589) (lf 1071984270166999238) (lf 15302099044)) (node (lf 954848892909928580) (lf 8523341883) (lf 140754200232120) (lf 12214689846)) (node (lf 99517413531813) (lf 1794243) (lf 3326251) (lf 99517413531813)) (node (lf 1532077) (lf 122060220711062) (lf 3391845) (lf 1532077))) (node (node (lf 92368641532038) (lf 101717107859607) (lf 1958123) (lf 14228414548)) (node (lf 118209782145159) (lf 1859779) (lf 1153060609606910140) (lf 126458065109076)) (node (lf 56628003282983) (lf 1062963875027648652) (lf 3391803) (lf 56628003282983)) (node (lf 15906250925) (lf 12839492372788973043788) (lf 3342703) (lf 15906250925)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 17181688024) (lf 3383707)) (node (lf 792713258540826760) (lf 12685107379) (lf 69826572574823) (lf 13087604776)) (node (lf 14966546583) (lf 6912860231) (lf 3416479) (lf 138553766936676)) (node (lf 1384489) (lf 7583965263) (lf 3162443) (lf 1384489))) (node (node (lf 13221798021) (lf 12148170899) (lf 1044961022799544484) (lf 1179760)) (node (lf 3556941829) (lf 103916399665309) (lf 1657386792661942320) (lf 126455917625396)) (node (lf 1466531) (lf 180324605132808) (lf 3227943) (lf 2031728)) (node (lf 6789194545579406164104) (lf 118761551593620) (lf 3359063) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 846777897163571348) (lf 1071983720075411622) (lf 2031772)) (node (lf 5838659603) (lf 69823216705591) (lf 16846119099) (lf 138550679928886)) (node (lf 125906229469349) (lf 6241787981) (lf 3391797) (lf 125906229469349)) (node (lf 1925295) (lf 16711885013) (lf 3539301) (lf 1925295))) (node (node (lf 95117487743109) (lf 855785096552530086) (lf 68727060930661) (lf 15302156388)) (node (lf 155037179535378) (lf 5167947781) (lf 69826438225983) (lf 16644735060)) (node (lf 56628540203047) (lf 6375989319) (lf 3440961) (lf 56628540203047)) (node (lf 15906349229) (lf 69825364451415) (lf 3457393) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 15504023779) (lf 3539327)) (node (lf 936845489248256136) (lf 16845889723) (lf 69826572574767) (lf 126455112319016)) (node (lf 14966841487) (lf 56630687883271) (lf 3293461) (lf 15435956326)) (node (lf 1333088032240467976) (lf 14027432081) (lf 3293515) (lf 1333088032240467976))) (node (node (lf 2617434119) (lf 1482805) (lf 196819964190790) (lf 1277987)) (node (lf 99516339626131) (lf 139100905971885) (lf 1859763) (lf 16644472884)) (node (lf 55528357437477) (lf 1486246157188972620) (lf 3424553) (lf 2031742)) (node (lf 8560118009301034123400) (lf 6376054855) (lf 3539287) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 1499191) (lf 136904835899561) (lf 11275624488)) (node (lf 47832446984211) (lf 105015844192430) (lf 208915598770268) (lf 15302418532)) (node (lf 125905692565637) (lf 7315628109) (lf 3522869) (lf 125905692565637)) (node (lf 3288703013) (lf 761947) (lf 3457383) (lf 3288703013))) (node (node (lf 112711552966797) (lf 855784546461073558) (lf 68727060930605) (lf 1335403)) (node (lf 102814874558611) (lf 55531042086981) (lf 1720444884026638398) (lf 126458199326806)) (node (lf 88859811120685952352403462) (lf 100949364644900102929432590) (lf 3547567) (lf 88859811120685952352403462)) (node (lf 3288719399) (lf 14967070935) (lf 3252619) (lf 3288719399))))) (node (node (node (node (lf 1335429) (lf 7449600047) (lf 14967070935) (lf 3391869)) (node (lf 113811198713999) (lf 101717040857256) (lf 139104127590605) (lf 2031779)) (node (lf 846763051944411276) (lf 125907840311429) (lf 3195139) (lf 138552827412566)) (node (lf 127004935774343) (lf 14966972615) (lf 3342663) (lf 127004935774343))) (node (node (lf 10000343173) (lf 7583703081) (lf 1603340847750348836) (lf 12080775220)) (node (lf 10134659219) (lf 4094124085) (lf 131407143362735) (lf 138549740404776)) (node (lf 122058542596238) (lf 127008023044231) (lf 3522841) (lf 1925232)) (node (lf 101716705222823) (lf 745559) (lf 3211601) (lf 101716705222823))) (node (node (lf 11208302727) (lf 1387141674136010772) (lf 131407277777063) (lf 1597596)) (node (lf 117110136348821) (lf 1135011022429847708) (lf 136904835801273) (lf 117659958689846)) (node (lf 55528894275589) (lf 1695939) (lf 3195179) (lf 55528894275589)) (node (lf 10994736881380318609442) (lf 122060287959190) (lf 3318163) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 105015777091763) (lf 893035) (lf 1597475)) (node (lf 12282159239) (lf 175926021685296) (lf 141304224768237) (lf 1597566)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 3506487) (lf 8412526040113556504708)) (node (lf 7315365933) (lf 137453853434010) (lf 3342701) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 17248805073) (lf 3506557)) (node (lf 114908697059469) (lf 4228358203) (lf 1067481769849749676) (lf 1335422)) (node (lf 103364630315148) (lf 1026937276495052932) (lf 3293443) (lf 15772450916)) (node (lf 127005875298439) (lf 16040714383) (lf 3457353) (lf 127005875298439))) (node (node (lf 13221601413) (lf 97318457409704) (lf 130307497435301) (lf 14362476630)) (node (lf 1220629) (lf 8389107765) (lf 62129856946225) (lf 116560312827956)) (node (lf 319523) (lf 5436399685) (lf 3227941) (lf 16913358972)) (node (lf 101716168319113) (lf 119311307415701) (lf 3473749) (lf 101716168319113))) (node (node (lf 13355835527) (lf 103916265447573) (lf 1071984270166999206) (lf 15436316774)) (node (lf 954862087049461892) (lf 4228309039) (lf 136904768684216) (lf 15772074038)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 3211569) (lf 95119098552453)) (node (lf 1925293) (lf 14564384981) (lf 3424613) (lf 1925293))) (node (node (lf 92368641532036) (lf 105015642841255) (lf 1925347) (lf 14362001443)) (node (lf 188437) (lf 1613893) (lf 140754468946108) (lf 14227955796)) (node (lf 30239321546759) (lf 5436465223) (lf 3350935) (lf 30239321546759)) (node (lf 12684992677) (lf 1567303803656110156) (lf 3375473) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 17181688016) (lf 3408255)) (node (lf 936828446616682632) (lf 12685107355) (lf 62129856897103) (lf 116559507521576)) (node (lf 12819062927) (lf 6912925767) (lf 3547567) (lf 15301853284)) (node (lf 26940786663461) (lf 7583965261) (lf 3195211) (lf 26940786663461))) (node (node (lf 7231862348606289805445) (lf 12550856883) (lf 1062975421309026468) (lf 2031760)) (node (lf 5704425477) (lf 139100906021045) (lf 1657386792527724592) (lf 12080472116)) (node (lf 1859747) (lf 180325276237832) (lf 3309863) (lf 16912449648)) (node (lf 8560118009301034123428) (lf 14295793812) (lf 3408215) (lf 8560118009301034123428))) (node (node (lf 7305658333200028598407) (lf 828761849185206420) (lf 136904835916005) (lf 16912711804)) (node (lf 3691175943) (lf 69823216672815) (lf 1135045110511911098) (lf 12214845494)) (node (lf 125905424130181) (lf 7315529805) (lf 3424565) (lf 125905424130181)) (node (lf 1532067) (lf 136354006221012) (lf 3359079) (lf 1532067))) (node (node (lf 95118293082253) (lf 855785096552530070) (lf 62129722662989) (lf 15435874339)) (node (lf 10537361555) (lf 6778691653) (lf 210015244632158) (lf 138552693194836)) (node (lf 56628540137479) (lf 7449731143) (lf 3473729) (lf 56628540137479)) (node (lf 15906218125) (lf 69825364418639) (lf 3482023) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 1876069) (lf 1278096)) (node (lf 936845489248239752) (lf 12550824091) (lf 69826438291535) (lf 11275165736)) (node (lf 104463940632718) (lf 12027736550504854511622) (lf 3375385) (lf 16644882534)) (node (lf 1333091880732508168) (lf 114912791199888) (lf 3342667) (lf 1333091880732508168))) (node (node (lf 4764917767) (lf 33538661720085) (lf 196819964190758) (lf 1335452)) (node (lf 117108525670547) (lf 139100905971869) (lf 16779067570) (lf 138550545711156)) (node (lf 29139809902597) (lf 1695949) (lf 3457321) (lf 16912466044)) (node (lf 8560118009301034107016) (lf 1540282755446259734) (lf 3178845) (lf 8560118009301034107016))) (node (node (lf 2751537159) (lf 170428463505446) (lf 128108541542568) (lf 12080021539)) (node (lf 47832446984199) (lf 4228358193) (lf 208915598770236) (lf 15436636262)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 3359031) (lf 125906229436549)) (node (lf 4094042157) (lf 778331) (lf 3506535) (lf 4094042157))) (node (node (lf 9731956871) (lf 101717107974313) (lf 68726792429645) (lf 1925283)) (node (lf 120407060603027) (lf 55531042021381) (lf 17249050873) (lf 14362173526)) (node (lf 100617059377319) (lf 14027448519) (lf 3178821) (lf 100617059377319)) (node (lf 4228259887) (lf 1827035) (lf 3449251) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x30c0ac82bb04b5 0x1d06118827682b3 0x1d0e061815304b5 0x1d160f781f1020d) (w 0x101409380530721 0x17323a3c20b041e 0x1d2e2f887498c12 0x16d23a6c0b90485)) (q (w 0x18542af45b58c2a 0x1d4630486068e9f 0x13e23a9c4bd089d 0xffc1a74755892a) (w 0x18543094757880a 0x41a3adc6050eb3 0x17c23aec0f7017a 0x12c426e875f8ea2))) (q (q (w 0x1d8e30485728ec3 0x155a3b2c6030b2d 0x17dc2dd47678bfe 0x1d3c2a947698bba) (w 0x16ae30485aa8ed7 0x9123b1c7630aa9 0x16b23b6c5150aaa 0x100c1e345ad8bfe)) (q (w 0x1dc616884fa8edf 0x14a23b9c6150ae1 0x185430245298c06 0x1dde30a85ee8eeb) (w 0x16723bcc6090be1 0x71c19e854b0b8e 0x1df611a82548ef7 0x13da3bfc0c10029)))) (q (q (q (w 0x144c2a6437b86f6 0x7a40ec454d838e 0x1e0e30485548f03 0x1b8e34386e30029) (w 0x16be2e885f70b5d 0x114a3c2c0f70029 0xafc12a4787830a 0x1e2e0bf827a8f13)) (q (w 0x16c23b9c7730c25 0xa1426545b18b92 0x1e3e23984f28f1b 0x175a3c8c4030795) (w 0x1e562e587938c2a 0x184a2a5c54b038d 0x1e5e25a87778eee 0xf9a3ccc77709f1))) (q (q (w 0x8c43c440ff81fe 0x1d9e3b3860a8f13 0x17fc305479b8486 0x1e7e3b384e08f3b) (w 0x135a3bfc0c90efd 0x1e860ea81d307c6 0x97a3d1c74f0c09 0x182429d47a585a2)) (q (w 0x9040cd87a78aaa 0x12fa3d4c141044e 0x145c30847ab89aa 0xcf43b285e88f5b) (w 0x17fc2dc44a38946 0x17a62ff858c8b73 0x1eb62b487ad09bd 0x158e30c85ff0ac5))))) (q (q (q (q (w 0x14223d7c4fb04be 0x42a487b18bfa 0x10d40f984908f67 0x7cc0df47b58862) (w 0x7623dbc49103da 0x17fc29e47b9857a 0x1ee615b87b88f77 0xcf400087b10b31)) (q (w 0x1ef62fe85988f63 0xf9a3dfc23104ad 0x121c21947c181f6 0xae416081d88f87) (w 0x1f1e0a084248f8b 0x49c090829b05b9 0x144628985108537 0x1082289c2350159))) (q (q (w 0x7622e6c5150b9a 0x95c12a82d903de 0x1df23e4c2310e82 0x1d0c00a877d817a) (w 0x1f2e0a0819a8e87 0x1e223e6c23703b1 0x134425f47cf8186 0x1f4e15782428fa3)) (q (w 0xcaa3eac3d10991 0x69c0c847d7870e 0x89c0cf41a78412 0x1f6e28b85928fb3) (w 0xabc3eec47d09bd 0x1f862e485908fbf 0x145c29347e38a82 0x1f9620383c68a4f)))) (q (q (q (w 0x23f3c065066d 0x90a284c50b0a12 0x1e7e157850b8f3e 0xcd23f4c0f90245) (w 0xbdc35947eb80ca 0x1fbe05c879e8fdb 0x13723f8c2f70d91 0x1f3413b47f386b6)) (q (w 0x1aaa3fac1330316 0x8c412947f78172 0x1fee11886b88ff3 0x15a23fec5170a85) (w 0x6040ec45698a2e 0x200605c82448fff 0x71a28bc5170ab9 0x56c3fc455d8f66))) (q (q (w 0x200e14087be8f67 0xcf22a4c549038d 0xad40ec45998b32 0x181c27048058576) (w 0x17dc2fa48078a2a 0x202617b83328beb 0x1482405c4bb04b1 0x162a406c5550c12)) (q (w 0x89c3e5480f8e92 0x204e3a4853a9023 0x1aa40ac03104a9 0x7bc12a48178052) (w 0x163e2fb858e9033 0x2ac11d481b8a46 0x14642af87a48157 0x207614087f88a33)))))) (q (q (q (q (q (w 0x1d02151c0f90545 0x1224219481f8502 0x141428180009043 0x141614287428a07) (w 0x148c29fc5f70a7d 0x208e09688008e87 0x69a412c0fb069d 0xbac19541a78266)) (q (w 0x20364068244904f 0x10d2414c0af0765 0x1dfc1d9482b8612 0x7d414c82c68eff) (w 0x6044028504905b 0xabc26f45058266 0x20c60a0819c905f 0x209a419c0f70215))) (q (q (w 0x1dc04d483580aa 0x14542aa8242906f 0x42c03987848a2b 0xee22aac3af021e) (w 0x8e425f47858612 0x20ee07b80ac9073 0x20fe11c883d817e 0x157c420c6150a71)) (q (w 0x210e07d810a8abf 0x12fa422c47509b9 0x1f5a150c2a1053e 0x170a1e1c2eb0786) (w 0xb123b2c33d0eca 0xabc3d44297852e 0x13dc3bb84b2858b 0xe1c1bf84168faf)))) (q (q (q (w 0x211e02a82eb0656 0x137a424c76b0485 0xf4c264479b8f36 0x213622488471097) (w 0x1c24427c3a10df1 0x214e1e983d510a3 0x25a42ac2810995 0x1ed242bc02b005e)) (q (w 0xcd419582ef067e 0x2166175831107a6 0x49c091838b1049 0x104a412c2eb0eae) (w 0xe74195885b8806 0xa1c1368825067e 0x196431d8859099e 0x15d42c882e70592))) (q (q (w 0x14f42a085ff0b92 0x1541758065033e 0x89c157823d0e66 0x1cfc35482c50e2e) (w 0x112c22481690e72 0x1c5a162c84d09fe 0xcae23984750866 0x1d3405783b30df1)) (q (w 0x13fc39f82af0486 0x182c26f453d909a 0x68c2ab832b0bfe 0xb1442984cf0a7a) (w 0xabc39c844b0892 0xb1642684ff0e7e 0x10d4195c3670865 0x67c3f183348a7b))))) (q (q (q (q (w 0xc442abc06505ee 0x214c3bf86f890a7 0x15409982eb02d2 0x133c14286a9044e) (w 0x1ce416286c10892 0x26c03c87b48eff 0xcd41c982ef0c76 0x15042e48591066e)) (q (w 0x89c3998065033e 0x1c5c18886590e72 0x64435482130efe 0x133c14081a7050a) (w 0x112c02a813302d2 0xb14360884d09fe 0x1f6c42c41a78892 0x155c0cf87170a86))) (q (q (w 0x1ccc188822700ca 0x150e1ea86f90e72 0x150c35485050cb1 0x5a416286c1034e) (w 0x112c224805505d6 0x69e42684ff0e66 0x133a162c6150b95 0x1940cf444b87a2)) (q (w 0x150e3cc84b28a0b 0x13322abc3d50999 0x20c04e459187a6 0x1e6624a84f68eff) (w 0x13da162c2c50c25 0x17fc30c46138f2e 0x115c20e84508f2f 0x1e763ce85ce8fb7)))) (q (q (q (w 0xf12426c42709be 0x205440e48538802 0xff41e248158462 0x217617b842490b3) (w 0x10fc26f87750bad 0x15413c477588ea 0xe24255485f80a6 0x218e407833490c3)) (q (w 0x113a432c1f1021d 0xf4c2674867883a 0x21ae2ff85f290d3 0x12d2436c5db0966) (w 0x21b421f486f8bde 0x1dd624a877490db 0x21b624a847510d9 0x173a3a5c74b0965))) (q (q (w 0x1e5c2ed45cf8bfe 0x1ab435c87568f2f 0x17762fb85dc8eaf 0x1062438c4030831) (w 0xff420a48738802 0x175e42085d690eb 0x1152420c47509bd 0x11d442648778622)) (q (w 0x1e74271484d85ee 0x17dc2e844e3884e 0x21e622b84ce8ba3 0x9d22c6c86b0b19) (w 0xf3c1e3486b8316 0x9c014825a90f7 0x21fe07c810a90fb 0x220637984950dd9))))))) (q (q (q (q (q (q (w 0x220e37683a10df9 0x1e02442c3170e05 0x12422847818416 0x13743af84b6910f) (w 0x222e25e82529113 0x95a446c2ef0671 0xd8c20d488f897a 0x144628880009123)) (q (w 0x9e2449c1ed086d 0x20c0934895831e 0x22660e982c6912f 0x106244dc15f04ad) (w 0x85413a489d8726 0x1d041088278913f 0x228e0ec88a18462 0x12ca40cc81904ad))) (q (q (w 0x1de425948a5892a 0x89c31a46078c0e 0x15ee2be857a8ef3 0xb6c13d8213024d) (w 0x15f618b84408427 0x1f22453c1e9045d 0x13404a47c99142 0xc06648a9808e)) (q (w 0x14413a40cd8016 0x176e2ff85da9157 0x13aa2ffc3f30829 0x1ef42c048ad8852) (w 0x12e421b47bd867a 0x22c617b8714915f 0x4c401681f102c5 0x8ee09a823a9167)))) (q (q (q (w 0x12a226bc47109ad 0xbac19444a988da 0xcb6175832c8653 0xc32185c2e90615) (w 0xba4187430d85d2 0x6460998190861f 0x12aa0c9c1330325 0x11ac24744ab88da)) (q (w 0x12462358490891f 0x5820b1c13102c5 0x4c40b241618262 0x59e098816682cb) (w 0x20b2055c29f0155 0x4c43c0429f89d2 0x20b623688608f03 0x120a242c4670909))) (q (q (w 0x4bc0bc448388ce 0x5f6097817c82f3 0x12920bdc12f02f5 0x4b40a444a588d2) (w 0x52e096814a8293 0x155a40ac2811029 0x11ac3db455789fe 0xdee1fb837a8f6f)) (q (w 0x1552106c20d0e8d 0x143c000455585d2 0x141e28380008a1f 0x71a000c50d0001) (w 0x151c0e3450d8a8a 0x15162b58290838f 0xcf2148c56d0521 0x165c19e45478b2a))))) (q (q (q (q (w 0x15b62cd833c8ad7 0xcf22cac59d0679 0x16841af433d8b3e 0x165e2d1837c86bf) (w 0x15121bec5a506f9 0x18542cb45458c2a 0xa4630482908b2f 0x14921bec5f706f9)) (q (w 0x17241af45258b92 0x1436300850c86bf 0x141a2a3c6010a8d 0x180c0e345078c06) (w 0x15ae301856a838f 0x14d2297c5fd0a5d 0x17f42c045358bfa 0x62f580008b03))) (q (q (w 0x14722b6c5eb0ad9 0x171c2e2451d8b8e 0x143e2e3850e8b37 0x14aa2cac5c70b29) (w 0xd1c00a452b8ade 0xba61748014868f 0x522b7c6670029 0xbb400a42eb85d6)) (q (w 0xd061a0801485db 0x521a6c34d0029 0x1b7400a459d8d2a 0x168636c80148b3f) (w 0x522d1c6e50029 0x1b8400a45a58dce 0x171e36d80148b8b 0x522e4c6c30029)))) (q (q (q (w 0x1ab400a45eb8dbe 0x17f631580148bef 0xd3a00ac6470029 0x19a41a740138026) (w 0x26004834e8c03 0x1802007c00f069d 0x4d4055434f8cfe 0x15be095856e8157)) (q (w 0x1672176c13705d9 0x19d42cf459d8cba 0x168633685a08b3f 0x16922d1c68b0b45) (w 0x1a0c2e245a58d1e 0x171e33885c68b8b 0x17aa2e4c6650b91 0x19842fb45eb8cf2))) (q (q (w 0x17f631185fc8bef 0x9ea00ac63f0029 0x50412246018fea 0x18260a084268c07) (w 0x58a30ac1410481 0x188e12b88190052 0x1b8a315c7830c29 0x1cac004800f0026)) (q (w 0x184428b82408c8f 0x504333c47509be 0x19e60c284508cd3 0x187433fc56904c1) (w 0x123c0fa84ee8d2b 0x1b0e18b86b48d5b 0xefc1d483190a11 0x1aec24a86b48db3)))))) (q (q (q (q (q (w 0x1b7617b87168db7 0x13aa36fc2af0c85 0x61422746ad8d5a 0x82c10b80948dc3) (w 0x1b9e01882528dcb 0x96c3a3c8b3021d 0xe941d187b08feb 0x96c09c84248f63)) (q (w 0x16ac3a483ad015e 0x22d61e884cc90c3 0x15760b681730ab9 0x95401881f302c5) (w 0x13cc27784bb04a6 0x22e60698508916f 0x13c2052c0a501e9 0x4b40cd48bb8976))) (q (q (w 0x101c3e048bd825e 0x38c05648bf89a2 0x230605e80f7046a 0x230e2ca85e50909) (w 0x13ba462c0d304c1 0x1fc09348c789a6 0x6000851a9193 0xc3228dc1e902c5)) (q (w 0xf1a465c367006a 0x5c422048cd81d6 0x234606383b2919f 0x10f2469c0c90765) (w 0xbdc19c48d5892a 0x5bc13148d780ca 0x2400785a491b3 0x1dc04a48db8e66)))) (q (q (q (w 0x108c33948dd80fe 0x35c45c48df825a 0x23863ac851e9173 0x1082471c75909f5) (w 0x137c39648e588ea 0x210437548e788ce 0xbc18648e98dee 0x31c08783b706d2)) (q (w 0x38c07486e291d7 0x7fc10084f891db 0x964118828a83ff 0x3ac1e448ef84b6) (w 0x23ce010842691e3 0x4cc23682150f71 0x4bc096819c91eb 0x11fc17e85cc91ef))) (q (q (w 0x23e615484e085fb 0x2ea47dc06511ed 0xfc22040018002 0x14242a8403f807a) (w 0x23ce0a188f28aa3 0x23f612c84bb09dd 0x9f247fc03505d1 0x3c2cf49018316)) (q (w 0x682481c0090026 0x682482c14300c2 0x1d1c47747438e86 0x23fe09888fe8e8f) (w 0x120a483c0eb04f9 0x171a484c5950bca 0x1c040098009001e 0x243626984f09217))))) (q (q (q (q (w 0x672487c2fb0669 0x1e7421049119026 0x245606083b29227 0xa043fc881502c5) (w 0x24661778334922f 0x4f4158848109c5 0x246e004830c89c7 0x236a48ec5690bc1)) (q (w 0xeca46dc7330026 0x4c4129491f87a2 0x161418f4921826a 0x34418883cc8b0b) (w 0x31c06480149247 0x1712493c0e9124b 0x24a63938013001e 0x24ae2b8874f04c1))) (q (q (w 0x2492496c0c105d5 0x1f441a749258182 0x24be17682eb026a 0x642471c2d111c5) (w 0x24c6228844d042a 0x12ca373c6e704a9 0x17d4211843f032e 0x24d603c810e9267)) (q (w 0x21aa49bc0830135 0xe0c255493985b6 0xbcc23f84209277 0x24fe1b3830c927b) (w 0x143c45c817704c5 0x10f24a0c54b0a92 0x26a1b9c37306de 0x113a012c09d004a)))) (q (q (q (w 0xe2419641a7834e 0x14c1e14445888a 0x1d8624a87608787 0x48c09082170119) (w 0x1f5a046c34907fe 0x13fc2664217892a 0x150e23a85428faf 0x10f2443c047110d)) (q (w 0x13f24a1c497062a 0x20640b14945892a 0x1224278494784ae 0x115c20e84309293) (w 0x227e10c889e9297 0x22ae11888ab103d 0x132a4a6c0510325 0x364288494f88ae))) (q (q (w 0x166419e86d901aa 0xc4c1bd859692a3 0x10f21bdc7590936 0x12c22cbc3bf0ed2) (w 0xbbc1d847698eee 0x254e1e783b28eef 0x228a4aac7930879 0x13bc27984d303e6)) (q (w 0x162419b48a38ff2 0x25663cb84f892af 0x9e23d9c2bb0f65 0x3b43c8495b81ce) (w 0x1e46118885f07a6 0x12fa4aec1150211 0xabc334495f883a 0xec401983b292c3)))))))) (q (q (q (q (q (q (q (w 0x95411a88fe92c7 0x49a4b2c3b704b6 0x22c09349678436 0x25a61c281268117) (w 0x22a4b5c42f076d 0xf3c1da408b880a 0xe6c20c496d8612 0x25be1e883c68833)) (q (w 0x1dba4b8c2c50841 0x1744212497387a6 0xe4c20949758ab2 0x25e616884f892ef) (w 0xf1a4bdc4570991 0xf444bec3c500a6 0x6341c684aa92ff 0xf324c0c451089a))) (q (q (w 0x26041e5498381d2 0xc9c228805107a6 0x261e1858434930b 0x98a4c4c2d104c1) (w 0x15a43d2498b81b6 0x836106809c931b 0x1242448c89109e5 0x107421a498f83ee)) (q (w 0x264e1b083b09323 0x1f724cac0790219 0x36c4c447dd8562 0x26660fa8490932f) (w 0x15d24cdc45b099d 0x89c25a499d8bd2 0x268615784e4933f 0xf124d1c2af0481)))) (q (q (q (w 0x6140dd49a5865a 0x26a60c28278934f 0x105a4d5c21d05cd 0x7c40b049ad87e6) (w 0x9fc0aa87be935f 0x2400985a08f7f 0x4224d8c6f1001e 0x83c25549b380f2)) (q (w 0x26de1ea84c8936b 0x5e24dcc03502c1 0x81621e8441040a 0xcca4ddc41d0cf1) (w 0x11ec1cb84dd06b2 0xa040638256937b 0x1f1448649bf8462 0x304289490d83b2))) (q (q (w 0x270e06d82609383 0x2449449c58e9e 0x92c11d49298e4e 0x8b40dc424b8152) (w 0x26ea4e3c069029e 0x23640a449bb88b2 0x1524287852f01be 0x175c45e48d98a96)) (q (w 0x1a0418b82270882 0x272609784570cee 0x1a024d1c12d1345 0x23da4e5c68d0eea) (w 0x39c2b748f78a7e 0xa041188255014e 0x19ec16d87b9102a 0x13fc45149cd8256))))) (q (q (q (q (w 0x19ec16d87b9139a 0x19da451c2810256 0x1e2431e49cd892a 0x1f3c31e47898502) (w 0x22ac3c480a70ade 0x1e2614088a3103e 0x18f407380c30add 0x4bc4e548a3814e)) (q (w 0x273e2eb843e9397 0x1efc32d82270a0a 0x4bc4e584950ce6 0x95415287890d12) (w 0x1a0434682810462 0x19ac1d0866e9397 0x19dc43c83d507a6 0x237a4e5c2811396))) (q (q (w 0x19cc23a88410f3a 0x1e2434486811396 0xa041188255054a 0x201431e47899146) (w 0xa04450867b0256 0x7c4454479d8f12 0x2f40ec87810ade 0x4ac31e862105b2)) (q (w 0x205412982790cf6 0x2284118879d04aa 0x4ae3c4881f0502 0x237a2b7c12f0af9) (w 0x89c23a88bd1026 0x116c22b865b0ce6 0x18f6096885c8c43 0x4ac342467b8ce6)))) (q (q (q (w 0x1e060c588668257 0x1a123c4c56f0ced 0x1e94346479d89fe 0x67429c874f10cf) (w 0x198c096812f00ca 0x155c335419d8256 0xa142c8866f0742 0x1e74342819d0cb6)) (q (w 0x19447b85648b23 0x228e0ad88208f3b 0x1a0245ec1950515 0x67432d46218c42) (w 0x158c27c419d850a 0x198c09787a505a2 0xd9c18548df8256 0x18844e6868091ef))) (q (q (w 0x1a3446f83d3099e 0x6760ce85910d12 0x262a46fc3f30f31 0x4ac33189cb825e) (w 0x1e224e6c19d0cde 0xe8433546218c42 0x177431084cf07aa 0x164434489cd0aca)) (q (w 0x23ea2c8c19d0cde 0x1e7413146218a7e 0x1644142865b01b6 0x19bc0958663025e) (w 0x209a095c685033a 0x1646227819d8712 0x4ac32f87831345 0x1e762c886788f13)))))) (q (q (q (q (q (w 0x196c3c4853b11f5 0x198a4d1c6850506 0x158409789a31316 0xd8c218498b8f12) (w 0x262c1ea84ce9347 0x196a4c5c6850cd6 0x15bc33b845b11f6 0x1e242ec853b1316)) (q (w 0x1e5431e48fb8d0a 0x262e14184ce8c7b 0x4b4400876b1395 0x23ea3b5c12b0cbe) (w 0x7dc24748fb8742 0x18f42b749cb86d6 0x116c22e86770ce6 0x15622b7c2830996))) (q (q (w 0x196c41186218c42 0x1a143b586630ade 0x197a2b7c12b0cbe 0x1a2231ec12b1046) (w 0x15bc47d876b89fe 0x13fc4db456f8d0a 0x1a242b7866b1047 0x2bc1db468991f6)) (q (w 0x14ea4e6c2ef11f7 0x2724344476d8eda 0x2044057876c9393 0x4b409786810766) (w 0xf54095865f0ce6 0x27262b7866b1392 0x1d2412289cd0849 0x15f42f085d90a2e)))) (q (q (q (w 0x117422d86730cee 0x4ac32f812d025e 0x15be344856f0cd6 0x15be2b789c90cb5) (w 0x106a344c22b0efd 0x8dc15143818702 0x15be2b786848547 0x15bc33783d11051)) (q (w 0x4ac32f812d048a 0x1e243b5412b8c42 0x1f5409787a50ac2 0x19bc1e8898b0cc6) (w 0x1a34095865b0ade 0x1d243bb84248cbf 0x1a3424a843f0bb2 0x117422d86730cee))) (q (q (w 0x4bc095865b0cbe 0x19bc1e88681025a 0x219c331412b8ade 0x154c3a7812f1316) (w 0x19ea096c6210cb6 0x4be095866b08ba 0x15bc33783d30259 0x1744310865b025e)) (q (w 0x18f4335412d8ab2 0x4ae342812d0256 0x12fa096c0350615 0x2ac07d812f89ae) (w 0xdac4c7456f8542 0x188614088aa8ba3 0x230a31ec0a7124d 0xfdc1bd465b88ce))))) (q (q (q (q (w 0x1b4001806e86f7 0x1be1ca837a80db 0x23f21bdc2810f21 0x31c15f84f312d6) (w 0x13cc46583b68cbf 0x198e06382bf11fa 0x13cc335c9cb021d 0x19ce0a382448cdf)) (q (w 0x13ca33bc2830995 0xa04266467b86ce 0x1a164ba82448d03 0x8a2346c3d70829) (w 0x10f22a8c12b0aa2 0x36c079476b862e 0x1e2638789028eff 0x1e462b585c307f5))) (q (q (w 0x219e17984770841 0x1052455c0c91259 0xf3c1d843818702 0xb4449582e69187) (w 0x11402483ca9197 0x240e07183c691fb 0xfd427b49278806 0xfd41fb877a9257)) (q (w 0x15ec173492d8256 0xe6c004496b8c22 0x12242754975873a 0x4ac2ae498f8d5a) (w 0x140e09585028abb 0x1ec2283c12b0a0d 0x4ac28847b18256 0x142609585088a23)))) (q (q (q (w 0x152a287c12b0a1d 0x4ac2a6454b8256 0x152609585488a9b 0x71a286c12b0a19) (w 0x4ac36c41c78256 0x1dee095877a8db3 0x22e2000c12b0001 0x4ac4a048b98256)) (q (w 0x254609589509283 0x1672095c12b11b1 0x11744c548d9817e 0x1dec17984209393) (w 0x126c24f871c939b 0x143c29b817a93a3 0x274e2b685c082f7 0x9e24eac45b1315))) (q (q (w 0x116422749d78ea6 0x1a624ecc41d030a 0x14c24edc6fb0282 0x5e2298c1490a1e) (w 0x13f20bcc5490a6a 0xf4c3eb49dd87ee 0x2786288833c93bf 0x6da4f1c0e5078d)) (q (w 0x13aa4f2c1bd0052 0x7d408749e78976 0x4cc3ff41f783ee 0x218e43184208fff) (w 0xfbe2a385bf07dd 0x904121801f0a61 0x7240e982c28a8f 0x16fe13f87f88587))))))) (q (q (q (q (q (q (w 0x27a60c3832708a1 0x9ec13b817f0f99 0xbc44f047cd8506 0x27863dd861885e3) (w 0x12540b884f90336 0x21de0b4887693d7 0x13b6235847109d9 0xd14218812d0865)) (q (w 0x1152096c46f08d6 0x21dc282434582d2 0x21de237846d0fce 0x6824f6c169089d) (w 0x15422649ef8282 0x11bc23689f1889e 0x260e193898293e7 0x97a276c4ed0e5d))) (q (q (w 0x12542a149f582e2 0x27e605c80f293ef 0x1dea4d2c97f1349 0x253413b49fb88fa) (w 0xc5c199494d84ea 0x1ff42f4887693fb 0x21de25b85fb0be6 0x5a40a087fb04e9)) (q (w 0xc2a3fdc19f0342 0x11d425949ff8066 0x11ac23884ea9403 0x10cc4dc84309407) (w 0x11bc23581cf1373 0x19fe068867e940b 0x1412503c0510321 0x1340934a098ffa)))) (q (q (q (w 0x2836502870e9417 0x13b2507c2f70fd5 0x1b82276c2a5055e 0x209a370c46f08da) (w 0xb4c3aa4a1187a6 0x78c0f384229427 0x285e075827a942b 0x11023b1c76305cd)) (q (w 0x31c1dc4a19863a 0x14be29785489437 0xb241688a170d9d 0x287627f8a02942f) (w 0x68250fc0eb0799 0x1cc04b4a2180ca 0x11c0d481929447 0x17b62a685ec8353))) (q (q (w 0x10ca512c1390481 0x1f2a513c46f08d6 0x584513870f139e 0x1c6c0c984950006) (w 0x1a8435c81d5039e 0x284426447cb82d2 0x1ccc3e5818f089a 0x89c42a846f0696)) (q (w 0x11b439382830d42 0x235419784b48f97 0x1d243c985fb0f8e 0x89c29d85390ffa) (w 0x89c5108727092a 0x1ae439981410e4e 0x1c6c14186a110aa 0x11b423787cb089e))))) (q (q (q (q (w 0x1f1e42a8283141a 0x1f2e22789f30321 0x1cba425c84b0e01 0x11c6235847109d6) (w 0x11bc0ea846d0f95 0x1f2e168873283ab 0xabc3a689b70de1 0x273e23882850d72)) (q (w 0x154c3a789c31095 0x1f1c36787cb139e 0x1c3c09c8a269097 0x5c4399886d13d6) (w 0x1a840ea82270e36 0x1c9c23887cb1096 0x13fc26587c70d9e 0x984051854688e3))) (q (q (w 0x21040bb89f50486 0x15a415787a50fba 0x185c3a8861d0a2e 0x1e92051c2d10eaa) (w 0x1b8422786cf02d2 0x1132370c46f08da 0xd2c23689f31422 0x1e5421047c788de)) (q (w 0x1f1c38d84950ed6 0x1c9c380847505ee 0x1cbc1ea86f107a6 0x1e56267873308e2) (w 0x1e5438783d50259 0x89c4fb412d899e 0x75435082d10e36 0x1cbc14082850d9e)))) (q (q (q (w 0x1c9c399812d08e2 0x1f1e051871a8f2b 0xa0c2b486cf0dc2 0x19a442086a10c22) (w 0x4b43ca86b9055e 0x1c9c238872f0e66 0x1c6c11389ea8cd3 0x1b3c0ea86a105a2)) (q (w 0x1ccc0968281050a 0x1c3c51381390e4e 0x113c3e341d58cd2 0x281414181a30d9e) (w 0x1c3c51381d50d72 0x4b439987270cd2 0x11bc23684710e5e 0x1e4c2e78932825b))) (q (q (w 0x756302860b0c1a 0x210425982df0ea9 0x17743a885ef0c36 0x125423a85d90f26) (w 0x11b605c851485bf 0x11c63aa82f712e1 0x5a445a8a170de2 0xb7c3b5843f0e02)) (q (w 0x1cbc23a8733092a 0x117438787271406 0x19a6096845b0e36 0x1b86210880f0665) (w 0x19a635084ff0cd1 0x17d4210832f0961 0x1d5430b861b0e92 0x10fc3808169142e)))))) (q (q (q (q (q (w 0x11d416f88d50ed6 0x1ccc24a86690e5e 0x117438d870f0e4e 0x19a609686a108b6) (w 0xa9415789170d71 0x73e3348195039e 0x107c22f847510ed 0x11dc3bd4795832a)) (q (w 0x1a543b847c788f2 0x203e16880db0f97 0x1ff417382c90ff5 0x73c42086110af6) (w 0x1c3c3348727044e 0x203c42d8700839f 0x1941c981cf0d9e 0x19a4113812d0f2a))) (q (q (w 0x1f5c39787270e1e 0x25dc3ca47fb8e66 0x1f5c39787fb07e6 0x19a43938227025a) (w 0x26b440747fb8e1e 0x1e540e786cf0726 0x1c040328a030e5e 0x1c3c3fd84c107a6)) (q (w 0x19a43938227025a 0x100c46641cf8e66 0xbbc19a83170e02 0x5c409c86cf086e) (w 0x1ff42f485050342 0x11bc235861d0c32 0x26f4496446b80ca 0x255430285890fba)))) (q (q (q (w 0x1c6c24a8465062e 0x73c22b87330e4e 0x23343804465825a 0xb4c1f986cf08ca) (w 0x1d543cc82d1059a 0x89c3eb872f08d6 0x1c6c39986690e4e 0x73e09681cf08ae)) (q (w 0x1c02232c58d0fcd 0xf541e986f10742 0xb7c46a41cf839e 0x18642ed876a88d7) (w 0x1ae2237c4950f32 0xa1438d86cf0146 0x73c096845b0506 0x287439787270e66))) (q (q (w 0x1e541f9889c8983 0x89c26384c3101e 0x258435c82810d9e 0x1a8409684570e1e) (w 0x1c9c50e872f0982 0x2102334c1cf0e66 0x100c20a46f192d6 0x130c33487010e1f)) (q (w 0x19a609681cf098e 0x1cbe3aa89e10a09 0x1e5611382d102e2 0x1f5e3aa877305cd) (w 0x131c3fdc5ff08dd 0x1c9c334871b0986 0x212e09681cf0e66 0x49c43bc04f0659))))) (q (q (q (q (w 0x1c0420180eb0796 0x13b43eb82c91096 0x1e5436782810d72 0x1a8411386690e36) (w 0x130c1a587270982 0x1ccc09681cf098e 0x73e16489c2825b 0xd2e20183cf0825)) (q (w 0x682260c50d0bc5 0x20f2263c13d0446 0x3ca276c23901c2 0xbfc21245e38166) (w 0xb3427c46698286 0x1ae624d84b48d43 0x1422367c0650671 0x12da380c54902de))) (q (q (w 0x89c173471b844e 0x1cce1ed84dc8e4f 0x20f606a80d90a21 0x43a425c053104d) (w 0x2276185802f0066 0x22d6158822505cd 0x245e25a81e10961 0xfc62b685c107e1)) (q (w 0x1caa2b6c0eb10f5 0xb342a5412d825a 0x3143c245c185a6 0x37e06f85088e57) (w 0x1e16173819704bd 0x10fa43dc1771431 0x143a101c203040e 0xbe41d6493382de)))) (q (q (q (w 0x16c06c80f292e3 0xde41b884b4935b 0x1d1e15f8746937b 0x67a240c48109bd) (w 0x5bc02d826505c6 0x16e02d80f2939f 0x278619e83190a21 0x1a324f5c467105d)) (q (w 0x51412349f38756 0xac42404a03855a 0x65e0cb843e8903 0x1142502c2a909bd) (w 0x7c0d04a0d831e 0xddc25840198032 0x7840d0401f86de 0x13f624e84fc86ef))) (q (q (w 0x166250bc07f00ad 0x26ba50cc3eb07d2 0x4cc13a49af805a 0x17c19a4a1d826a) (w 0x3741304a278632 0x28ae24481609453 0x7621b8c3710665 0x4b430041d9825a)) (q (w 0x1f2609687c88c03 0x20123e2c12d0f89 0x4b43da4805825a 0x209609688248f6b) (w 0x223dcc12d0f71 0x4b40074009825a 0x4e0968012801f 0x243248dc12d1235))))))))) (q (q (q (q (q (q (q (q (w 0x4b44ba490d825a 0x1f3609687cc92eb 0x52a096c12d0ffd 0x242fb414b83ca) (w 0x28b6167854a8fff 0x28be00480130b91 0x17aa518c0130b45 0x28ce0048013001e)) (q (w 0x1ffa1b8c37506e1 0x95a3ffc013001e 0x12ca51ac1350262 0x4c2ce4a378bea) (w 0xfc1024a398012 0x8160398036807f 0x28c24c8c4591321 0xb9a518c009001e))) (q (q (w 0x28ee120854703ba 0x28f615382ad0a95 0x109a51fc0b90d75 0x5544c8442788ea) (w 0x1f1411580949323 0x1cc084810f0222 0x1dc07c81d89483 0x290e3e2810f0216)) (q (w 0x16fa522c52d0291 0xb640ec4a4782aa 0x7dc27842d985b6 0x292e0f784f29493) (w 0x293615681450481 0x28e2527c39d1461 0x3c5174a39801e 0x8c1568530945f)))) (q (q (q (w 0x1f1443f81d88a63 0x294605385f690ff 0xcca178c2f905e1 0x140420b42f986aa) (w 0x295624e84f894a7 0x27664dd882d13b1 0xb9a0f2c1e50481 0x1f7c2e084f9095e)) (q (w 0x76252bc2af09be 0xb9a3f4c2d90fd2 0x12742594a5983fe 0xb643e28a4894b7) (w 0x12e425e827d05b6 0x20b416d89669493 0x5224b3c679089e 0x526122824303c6))) (q (q (w 0x297607380e10dc5 0x116c2c8c59108a1 0x2986416844e94bf 0x38400a4a6388a2) (w 0x299622e84ce802b 0x110a533c0e70b49 0x1e5e24a87550f2e 0x20b2534c4ff09dd)) (q (w 0x116c3a986790432 0x29ae13c84bd04f6 0x2082536c45b0995 0x9fc35e4a6f82a2) (w 0x1d7c420427f8506 0xe6c1ce864694e3 0x29d6202864694e7 0x29de13082d10e79))))) (q (q (q (q (w 0x255a46ec06711b9 0x76253cc06f0626 0x82c0934a7b8912 0x29fe1b3849094fb) (w 0x1814540c7590ea9 0x2a1647b84329507 0x2a1e27c8493089d 0x6da544c7c30615)) (q (w 0x29fa545c1810456 0xcc47b4a7f83ea 0x237247bc4350866 0x11ec4fd48dd845a) (w 0x2a3622e84ca93f7 0x6c60d981b10139 0x29620d9c30b0f69 0x88452d4a5985a6))) (q (q (w 0x29ae0c28a6a951f 0x165a548c31711a9 0xcf218dc3f70636 0x12bc4174a93907a) (w 0x15ec28b8a3a952b 0x2a5e0c28a5e9477 0x10fa3e6c2d90f99 0x217c175495992b2)) (q (w 0x2a660f6849090bf 0x168a51dca3b0c39 0x255a54dc0e101ce 0x255e24a831712aa) (w 0x1dea54ec5d1021d 0x120a54fc3eb07d2 0xe7431b44c18982 0xe041ff86471543)))) (q (q (q (w 0x2a8e1eb841b082a 0x2a8a552c2db04f9 0x39c54b4aa38756 0x2a9e22e8676952f) (w 0x2a42536c28314d9 0xfd42374aa985be 0x2ab62c684b09557 0x2abe116822b03b1)) (q (w 0x2e412185311001 0x28b61658a2c8a63 0x29aa558c2a5021d 0x15a44c44a6b8506) (w 0x2ad61cb83f09567 0x129c1c6838f0535 0x6760ce8930956f 0x12ac41382150fb5))) (q (q (w 0xc440b487da9573 0x1d0e3a180f29577 0x202a3a2c0f70e89 0x28ac21a480b9166) (w 0x3440944a2b8862 0xa8e15181d8957b 0x2afe4dc81e90865 0xb62560c4d109e1)) (q (w 0x1d2c2114ac380ee 0x2b1616c86008e97 0x2b1e0b5850f1479 0x5ac408855f04bd) (w 0x134c53d4ac9859e 0x122416c82a294f7 0x121c27542a389e2 0x2b362ca85c09597)))))) (q (q (q (q (q (w 0x196a51bc495146d 0xc0ce435786ae 0x2b3e1b186ac8cb7 0x13ca568c13512bd) (w 0x29ee3e284ef14f6 0x2092567cacf09d5 0x129c3ed8ab900a6 0x76424684f295a7)) (q (w 0x62c5524ad58f8a 0x1e0256ccad515af 0x1f1416c818b15a6 0x2b2c2778ad1131e) (w 0x39c55c498f88ae 0xb6c3c0827d094e 0x28aa55cc4570316 0x2a2600381311512))) (q (q (w 0xc565c30b1455 0x11340c7882695a3 0x2082569c4ab089e 0x92525c4891496) (w 0x126c4374adb92ea 0x2ae256ec39500de 0x263e4c78a7b0976 0x243255cc13b0481)) (q (w 0x15ca480c2d91202 0x67a56fc2e70a2a 0xb4456f405f80be 0x6a610481a895c3) (w 0x1f224d2c3d11349 0x119c4fd47c9946a 0x1f1e23387c693f7 0x290251ac39514f1)))) (q (q (q (w 0xc49f4a41800e 0x13c41db842f12ca 0x31c12d82550976 0x258c186442f857e) (w 0x197e32f866292cb 0x2922151c7c50545 0x63c4ad4663826e 0x1dfe032877e92b7)) (q (w 0x22da524c15b05b1 0x28242c948b7857e 0x29e61bf844c9413 0x49a1abc3570969) (w 0x14c10c86890816 0x297c3ed844f110e 0x2b8e20e81810106 0x9f24b3c18512cd))) (q (q (w 0xffc53a4ae58976 0xb6444b87e894eb 0x2b9e48e8440912f 0x28f2252c5ed0949) (w 0x17b656488111266 0x89c4aa85390341 0x105a408c317092a 0x202c27849338736)) (q (w 0x202e15f866b021e 0x105a53eca7d0535 0x8842a64ac994ea 0x129c4134ae9844a) (w 0x2bb61ff841495d7 0x231e3dc88c703b1 0x151a577c4b909dd 0x180a578c1c3054e))))) (q (q (q (q (w 0x208c37946038f06 0x180c29d4af38e6a 0x504301c0650342 0x1baa57bc22715eb) (w 0x2bca57cc7131046 0x2bce1d08af915ee 0x2be635288230d2d 0x2bcc35e88230d5d)) (q (w 0x24a2579c3a115f2 0x2bb420d83811326 0xe8437983d509fe 0x180e113860295f7) (w 0x1e2257dc14115f6 0x106c1c0899315da 0x2bec37583d509fe 0x28e257dc4630742))) (q (q (w 0x106c1c0899315da 0x1a9434b83d509fe 0x1d5a576c3a115f6 0x13fc20d84151326) (w 0x1af43578afb87aa 0x2bb61d08af315da 0x155a579c4d10d59 0xc4448c4afd850e)) (q (w 0x13fc4c786489233 0x115c20e86c51512 0xe841dd8823131f 0x682544caed08ae) (w 0x1db611380650eda 0x297418480c5076d 0x104a57fc687158a 0x29d43238b018736)))) (q (q (q (w 0x10dc0878303075e 0x122416080771582 0x19543b6813915fe 0x1bd420e87350c6e) (w 0x2a2414686d30742 0x115c57c43af95da 0x2bb41d083af0d4a 0x1abc22b8822875f)) (q (w 0x2bb41d083af0d7a 0x1db605f83b2875f 0x9e2544c0310771 0x762560c1350266) (w 0x2b045624aed8316 0x1cc062810e9607 0x4444ba8096960b 0x2c1e084811181f6))) (q (q (w 0x2c262028085024d 0x29b2585c20b03b1 0x2b5c4164a6d89fe 0x2bbc25d844f0cf2) (w 0x1ab2586c18509de 0x105c25c841d073a 0x8ac49b4b0f92ce 0x1954588c7c500f2)) (q (w 0x18dc5878a75073a 0xdfc22a4b0d961a 0x123432384171276 0x13445728ad705b2) (w 0x13bc57784f30976 0x2b6453a448d8d0e 0x13bc24684bb09a6 0xe7453a448d8d0e))))))) (q (q (q (q (q (q (w 0x2c3256cc8970362 0x1e72577ca6d0d0e 0x31432a479d830a 0x10743568305076e) (w 0x39c52e879d0972 0x29b437a83bb15de 0x3143374aef8742 0x1bd432a848d14ba)) (q (w 0xe5c258448d8742 0x1a1c56c878a961b 0x2523c5c08305b6 0x1e2c52e807300d2) (w 0x1f14160822b0106 0x116424686370caa 0x29b4343818515de 0x314331879c891b))) (q (q (w 0x2b4a331c1850006 0x2c2420784bd0d12 0x19c16c889704fa 0x20fc33186e311ba) (w 0xeec32a8687030a 0xe8453686370dea 0x12ac41384528cc7 0x123c208833f0d12)) (q (w 0x12e420e84f112c6 0x29743ce89c700d2 0xeec31b866301ce 0xe8453686f5030a) (w 0x1a243e2865488a7 0x297403489630822 0x1a1c22986370cc6 0x114e1d08a6d0dea)))) (q (q (q (w 0x2b1444b840f0361 0x1b8c31b88dd00fe 0x1ec16c8ae48363 0x314335810f09e2) (w 0x61432a883f0362 0x29b422c86f50d0e 0xbc1db41b18742 0x1954331c0c5021e)) (q (w 0x29b437a81b114ba 0xb043c541b18742 0x18dc32a86870f8a 0x29020d8ca6d0362) (w 0x29740348655018a 0x1bd422986370362 0x6c624683a114da 0x1b14229c45b1045))) (q (q (w 0xebc1d081b10da6 0x10740ab882a8363 0xbb41758678875f 0xb640a789a6891b) (w 0x39c070848d04d6 0xd9c08183b6829f 0x19e410d8825023e 0x2b5c25e875313ce)) (q (w 0x61416087c505b2 0x44603981108207 0x11dc179839706bd 0xcf423b8b0c823f) (w 0x219c2cc435f9256 0xc32335c6d9074e 0x14b40a4478b86c2 0x52620f81950a06))))) (q (q (q (q (w 0x28f41cb83a70b29 0x13c42398a8f096e 0x17da296c2a505ca 0x2654247483f817e) (w 0x8ac0ec890d01f2 0x2fc419448f845a 0x6d40c386e31067 0xa9409c8663091e)) (q (w 0x18dc32a8243048a 0x116c22c86870512 0x1b8c050814890cf 0x6ec0df8187091e) (w 0x9141528139160a 0x195441186870486 0x219c41182890c6e 0x9744c485610f06))) (q (q (w 0x6c406d80f300b2 0x5261cd89b08143 0xfcc496841706a2 0x29a4268877114aa) (w 0x91415282a703c6 0x13fc1d086ef0486 0x1e0c30e86f305a2 0x18b44c485610ad2)) (q (w 0x17403180a10dea 0x6c41d080db01e6 0x147c3a789888143 0x2860d880db0142) (w 0x1be20dfc45b0e79 0xe840df873d1046 0x114c35740a18142 0x2861d080a10d7a)))) (q (q (q (w 0x1a942b385250efd 0x1baa0dfc0db14ee 0x1bcc22b822715ea 0x13fc2ab84cb0d2e) (w 0x6c412e8287037e 0x2bf20dfc3a10142 0xe8435786bd04ba 0x2860d880a1037e)) (q (w 0x6c6156822515c1 0xc320dfc45b050d 0xd841bf839f12ea 0xab625c8a86848b) (w 0x4b448d838308a9 0x105c1608361048a 0x12e426883b70cde 0x105c3378acf0572))) (q (q (w 0xae60078826848b 0xb0e32282c313b1 0x11641d78a5d0205 0x259a081c6d30d0e) (w 0x10744dd879d00a6 0xe2415c448f88b2 0x4b41818451089e 0x107426984d1076e)) (q (w 0xc1452e42b988b2 0x12ec3438a751202 0xb0427483b70da6 0x1ab41b383b690cf) (w 0x914337886709d6 0x107c32a8245815e 0x916122864c90cf 0x292c16182b909dd)))))) (q (q (q (q (q (w 0x13ba161c459083a 0x107452582b90206 0x219c12282c308b2 0x40e1dd80a1015e) (w 0x1a1c53d81c915fd 0xa9412042458da6 0x68429d87830cde 0x1c4c03282270282)) (q (w 0x195405787350d4a 0x3c00982e88573 0xb0e1848303069e 0xa3432a82450571) (w 0xe8437a81030142 0xcdc17989e08207 0xc341db42458672 0x21fc331810f00fa))) (q (q (w 0x38424642b98f8a 0x297407d8ada891b 0x20c1158897024a 0x198e16d81c90d0e) (w 0x29d404d83690771 0x8ac331840f081a 0x2bc15c86370106 0xee2331c6550d0e)) (q (w 0xc9420683ff0586 0x11644dd848f0f3a 0x2bc1dd8663083a 0x123e08180a10da6) (w 0x39c331caeb08a1 0x24e410984bd0ea6 0x39c02b466f8316 0x1b41928089031e)))) (q (q (q (w 0x1ec03b82c305d2 0x13440878833076e 0x15e15187c510fe 0x39c1db830905d1) (w 0x15c49c82130472 0x118c33782b880af 0x10341d9405780ae 0x1a1c05783bb00ae)) (q (w 0x123c14686d30caa 0xe8437a80a10206 0x13443e040578d7a 0xa4429580f480f7) (w 0xe5c496833d054e 0xae41228a4d03f6 0x1cd434387290e26 0x1e0c1d086f50caa))) (q (q (w 0x2a2a081c3f707ea 0xab443f852d144a 0x40c20e845914de 0x15843c186870e52) (w 0xfdc2b285f50b1e 0x19544c485690c3a 0xb4439a80db0c6e 0x1ec539868900b2)) (q (w 0x18dc521818107e6 0xb4427d86870caa 0x36c4c485690c3a 0x6640b78ac68207) (w 0x232c29f823f01e2 0x1a944c482270aca 0x2bc08187290e6a 0x40e05880b501b6))))) (q (q (q (q (w 0x66600c816f0001 0x28414481030d79 0x4aa02bc05704ba 0x15a081c1410276) (w 0x29b4362412b88a6 0x4ae02b83a10256 0x2bc11fc3d50765 0xae602b80a10513)) (q (w 0xe4c0d087e30489 0x263c37584170282 0x1bbc1dd83f307ea 0x9161d0869709fe) (w 0xb84299817d0f51 0x13ec10386eb0a0e 0xefc27b898f0632 0x2b74122843b0776))) (q (q (w 0x1bcc34b822700ca 0x16d405a80b10742 0x50437542078eb2 0x81c29c898f0342) (w 0x89c1dd806501de 0xae41d086f30d2e 0x4ae09580a100ae 0x2b3a103c56309f5)) (q (w 0x105c0c08ae3055a 0x187427d83f31486 0xb444c485690c5a 0x36c1dd845b0992) (w 0x9161d084ff0cda 0x115c29f85ed0dd5 0x89c26585651196 0x1bbc12e82871312)))) (q (q (q (w 0x2bc27f82450d2e 0x36c05880b500ae 0x1bcc05086490256 0x1aba095c2b90742) (w 0x2bc02b83a1047e 0x1cf402bc12b0142 0xe8437c80a10512 0x1f1c259405780ae)) (q (w 0xb4c16682e309ea 0x4ae03f80968143 0x91a122c30d0761 0x1852144c1a10f4e) (w 0x20a412142b98ec6 0x2406583b685c7 0x32e24382c30026 0x114e2be85d71061))) (q (q (w 0x912247cae704c5 0x36c247424592c6 0x14b60b88317091f 0x1dfa299c8491385) (w 0x24fc1d84563901a 0x17b612780c909e6 0x91230ac7791441 0x22b41d8466f9326)) (q (w 0x10a41d8476389a2 0xb0c1d8442989e6 0xf5421488228ef3 0x1e7618b87ea8853) (w 0x19823d3c1eb045d 0x31c3a347a99242 0x140e281857e8e8f 0x19aa2bfc4951255)))))))) (q (q (q (q (q (q (q (w 0x37406f466b8626 0xccc00e830081bb 0x2c4288401d866e 0xef421e40df816a) (w 0x1f1e0708a66877b 0x243a3f1c0e704f9 0xc744aa480d80c6 0xbd403183349063)) (q (w 0x8841ab8a8e85eb 0xbd428342218382 0xde41fd87910b86 0x25541df83a708d2) (w 0xc5c3c980db10f6 0x225a17ac5b50752 0x20d4227484987e6 0x19ac1df4835889a))) (q (q (w 0x26c02188168cd7 0x63c3f14043813e 0x57c18484368fc7 0x219e23786a8902f) (w 0x175e54885d70341 0x14e43c988d50e79 0x1cd40a082270342 0x26dc03283170e26)) (q (w 0x175a43dc3a115f2 0x1cf4113814100ca 0x13fc38986a50e6a 0x208a2ebc45f10f6) (w 0x175c38f887b88be 0x175c57d86bc8baf 0x22b648e82608baf 0x197c32a43bd877a)))) (q (q (q (w 0x17b41d949018bae 0x175c48083d50aae 0x16542e084f88baf 0x24ac1cb839508f2) (w 0x17bc30d899f0966 0x125454887930bba 0x1c7c39a873d044e 0x13fc39487130d4a)) (q (w 0x8f402b45d78bae 0x8fc2f680569203 0x175c27f83d50aae 0x243e2178654921b) (w 0x175c02b87470ca9 0xbdc34245d7921a 0x32444d47478282 0x248607589729237))) (q (q (w 0x24fe36686ff0e52 0x1c024b3c4ff0829 0x2a5427c470182d6 0x154c28b87590c22) (w 0x104a4c7c24315c2 0x1014580499387fe 0x10144b48412932b 0x1c0445c826292d3)) (q (w 0x256245cc0b1016a 0x64216bc2d702ea 0x646227844d00aa 0x269e3f684210d65) (w 0x12fa4e3c21905b9 0x1ac24ecc135026e 0x10824f0c6af0742 0x7c44dc4a2585ee))))) (q (q (q (q (w 0x100c20b4a3d8866 0x11540998aec9483 0xe843364a4d883a 0x242c1d089b094cf) (w 0xd3c17488c294db 0x25d44d8800f0026 0x100420c434f873a 0x5dc18e848e8833)) (q (w 0x8c452e827c863b 0xac4154892c9363 0x107422b844c925b 0x176c0cb842294ef) (w 0x85c30b86190e92 0x65e23a8799092a 0x1dea211c2b31571 0x12dc0cd835503c6))) (q (q (w 0x31c4a9419b844e 0x8e407280ac92a7 0x2a1e17583c4815b 0x1b12545c2d10de1) (w 0x121254ac6c70742 0x1bca242c54d0bce 0x115c21a45e792c2 0x180410c89d69573)) (q (w 0x1f5a300c1c90316 0x179c37b4ac5844e 0x1df42d045e780ae 0x9d40c588050dce) (w 0x19b411882810c42 0x179e2f386ae958f 0x5643be895b0b41 0x2b1c49c82d9100a)))) (q (q (q (w 0x19242f382310502 0x1bca2f3c6eb0cda 0x204603281411022 0x39c07081590b41) (w 0x19b413a827905b2 0x89c3794ac78462 0xa0456381690a0a 0x5a42be85e10ffa)) (q (w 0x1abc3248281158e 0x1bac2f386ed1022 0x2843aa45e78df2 0x17741fa85ef0c36) (w 0x2a442cb831b12aa 0x344050c6f31102 0x1be437586ed062e 0x53c03485a08637))) (q (q (w 0x12f413a862d01ce 0xc6c22d8185152e 0x1a5c14183bb0cda 0xc5c050431b8bce) (w 0xfdc1af40a18dda 0x203423785110b2f 0x17743f085ef0c36 0x220454885df0f26)) (q (w 0x28406a80d90de6 0xc6c53586ed062e 0x1a5c37c86eb0dde 0x27741af40d58bce) (w 0x186c37786f31102 0x15f43c985dd0bde 0x9dc13c82c902d2 0x10ec11c828301c2)))))) (q (q (q (q (q (w 0x179c34b86f90dd6 0x384535431b81aa 0x177c3f0880c8afb 0x1bcc0508a91107a) (w 0x1bb418d86ed062e 0x179c34b80d50afa 0x1eda050c6eb0df2 0x4dc22840d58056)) (q (w 0xe74209431b8266 0x4cc00685908afb 0xd6417c4591826e 0x179e1ae83ee85f3) (w 0xcca3b2c76507f1 0x10da1b9c373062a 0xdfc19647b7890e 0x220624a89549023))) (q (q (w 0x277615282af0f51 0x14f609b81310a79 0x24ba563c4330922 0x1c00884550642) (w 0x24be09b8133001a 0x4416889070b91 0x4cc0068007026a 0x24345334ad38592)) (q (w 0x4c40e58ac6921b 0x249412c4ac7826e 0xd2426b4ad98cc2 0x2b6e0eb89a513b2) (w 0x1d1a571c2d509f1 0x11ec26e47478172 0x2b6c1fe84d695cf 0x1f6a4ecc9d903ae)))) (q (q (q (w 0x1142530c45714c2 0x4cc5314adb905a 0x218a575c1d1026e 0x964492866d05ee) (w 0x340988135054a 0x1a3c56986f100ca 0x89c23a89610cc2 0x218e1ce841a8de3)) (q (w 0x3400380110bfa 0x19be337841a924b 0x1a2c27f8925125d 0x167418884450de2) (w 0x29842cf8aeb08b6 0x4cc09b81d107a6 0x111600680070022 0x744255893b10e5))) (q (q (w 0x4dc22a83d309fe 0x24ec20d46f18266 0xb9a439c3d303a2 0x130c34789dd15a6) (w 0x28042fd857b10e6 0x115424986f10d16 0x116c2ce8227088a 0x4cc530859f15d6)) (q (w 0x1c00881d1026e 0x1d7c5004445801a 0x16744ee82271082 0x1a2c18d845b0986) (w 0x440e884ff105a 0x1bc6249800d000e 0x241406d85ff0cd5 0x1ff43a485b50b92))))) (q (q (q (q (w 0x17ec2f885ef0502 0x258450084cd0cc2 0x19c433e859d044e 0x167c3788493088a) (w 0x4cc09b81d114c2 0x297c00680070022 0x340998137088a 0x1a2c52f890c8bff)) (q (w 0x4cc0068a610bfe 0x111433881d1026e 0x17fc1ea8a668bff 0x17f22ffc4450ce2) (w 0x209c1bf838b013a 0x744117806b08aa 0x113c22d84450396 0x1c09981370bfe))) (q (q (w 0xb1a1bfc011001a 0x72c3d48257018e 0x19840eb8131026a 0x5c4436868e83af) (w 0xa042ce85c9044e 0x17ac0eb82c7850a 0x34003801106fe 0x17aa0ebc23d0d16)) (q (w 0x1c008837f058e 0x29c425942c7801a 0x2892222c475092a 0x21042ffc60b0b9e) (w 0x75c33682c713ba 0x13e20ebc68b08ea 0xa0c50e87590592 0x28c42085c90c0a)))) (q (q (q (w 0xabc1bf85eb092a 0x1c00889610cba 0x75c2fb868f001a 0x3400380110d16) (w 0xda41b0809e83af 0xd8c04f42c78616 0xb1c21b84910ba2 0x8bc09b81310bfa)) (q (w 0x117403581cb03a2 0x440eb8675158e 0x2b6209bc00d000e 0x3409a82a5055e) (w 0x130c20a41358262 0xb242e483f3143a 0x19c43eb879508de 0xf5409a89d90d1e))) (q (q (w 0x11742ce8227026e 0x1a2c0eb8675158e 0x1c008837f0bd6 0xe043bc4135801a) (w 0x208c22f81378ec6 0x19c20e5c3d509fe 0x11743ea868f0ff6 0x1c008837f0bd6)) (q (w 0x4d41ea84ff001a 0x13fc1bf866f0396 0x1c3a0e5c3d5026a 0xe842e381d187a6) (w 0x4d427f81cb0cda 0x4d60088007001a 0x10820e5c3cf0cdd 0x4d437141d78f1e))))))) (q (q (q (q (q (q (w 0x4d60068011000e 0xf12117c0eb112d 0xbac371837f87a6 0x13822cec403026a) (w 0xcbc21045c987d2 0x19761f58ae68bd7 0x2de05980b70a1d 0x114422682150955)) (q (w 0xed61e883b4842b 0x242a335c06513f1 0xd041a6859d0742 0x2192336c135068e) (w 0x19f60fb843703de 0xec2378c1e91125 0x19b42d0875f87aa 0x19b6371813505d2))) (q (q (w 0x1154226818508c5 0x1e3e1fe897c88c7 0xc8425f83e50025 0x266447747a9883a) (w 0x10743df815f102e 0x93414f84368f7f 0x1bd412883b6853f 0x27023eac3a100ae)) (q (w 0xb0c3ea48658542 0x13440ec8a4d094e 0x13c23eac68709a6 0x1b8c0c784510856) (w 0x57c20e87d51072 0x554145824d02b6 0x1a1c16c89b08517 0x21b6371818f0fab)))) (q (q (q (w 0x152a439c9a30f69 0x267a27ec5c109fa 0x141a449c49b072a 0xe7446d490d8162) (w 0x1d2421249258736 0x268e0638658925f 0x1f1c3e649b18766 0xf544d849d98d1e)) (q (w 0x26c639e86c10df2 0x104a4eec52d0e45 0x89c14449f9924a 0x287639f8739055e) (w 0x13fc50e4a6789e6 0x5840f981ef14ce 0x8f409c80af0062 0x1e0c17141ef8d52))) (q (q (w 0x89c15781a10a76 0xf5427f87390e7e 0x10b40b24a1d80ca 0x28744db83b9006a) (w 0x8f409c806503de 0x2a220b2c3d50d52 0x59439e41ef806a 0x27c1c2809482cb)) (q (w 0x10b64b0873e870b 0x106c1ff89250c75 0x1d1250ec3d5082a 0x1d1646e85a5017e) (w 0x112c39182f50e11 0x112e22e83d51336 0x1a24029839d1049 0x10743ed8a6114be))))) (q (q (q (q (w 0x4741dd82f50e46 0xd2c04e84130e12 0x73c384411d87aa 0x169403f878f024a) (w 0x249407d83b3017e 0x6bc0d6811d081e 0x1d3c2c7844b0346 0x1b5c12085530ab2)) (q (w 0x1d1415789d902ce 0xf5427f81ef0e7e 0x8f409c86590c76 0xd401883b4823b) (w 0x1cf408e8a1c806b 0x47637c89b102ca 0x5961c4838d0795 0x18ea0b3c32110a5))) (q (q (w 0xa5c08740998132 0xd4c18041ad8212 0x11b415281d6835f 0x227421b41cf8e92) (w 0x2ad20ebc4f10972 0x107455c4297872a 0xed6140886886a7 0x91a225c4070585)) (q (w 0x29da0eec1df03ba 0x1c1a0d3c41d034e 0xb443eb41df8806 0xe741cd87fe8ab3) (w 0x1dc41ed819a8b4b 0x14fc2fa861d108a 0x15842b285690ea2 0x2a2c154847504ca)))) (q (q (q (w 0x89c2a1849b093a 0x244c422419b85a2 0x1d161d086ae8d13 0x126c15482b1153d) (w 0xb4411385431516 0x21a622e89b690a7 0xf04300882d13ad 0x3a40718a868c03)) (q (w 0xb44355489d878e 0x276607582869363 0x21c20e5c4ff0395 0xf4c43a86270b4a) (w 0xf543fd86ba90e3 0x13fc36086b113c2 0x1afc27f88710d7e 0x15c43886b08ff7))) (q (q (w 0x1afc27f87fb0d6a 0x16362c6871a8ff7 0x186c2fa89770969 0x1a4411386db07a6) (w 0xb4446686aa90e3 0x28744388754943b 0x2782438c6b507a6 0x10f24f0c3d307aa)) (q (w 0x182c3c985cf0bd6 0xd9c06a45eb8c0a 0x3560ab8433086a 0x113a50ec0fb0249) (w 0x115c20e8a77108e 0xf1c1f184be908f 0x10741d980a70152 0xecc4b18a5087c7)))))) (q (q (q (q (q (w 0x59c3bc87e50f1e 0x1742844a51879e 0x55c44e4a5f80c6 0x29c61e883c494cf) (w 0x26961a483fd1349 0x1b04540806f1599 0x1ac417783330b12 0x1af41ea89a50762)) (q (w 0x10ec1ec83930d6e 0xf66357847b08fa 0x1ac41fe8a710d79 0x1abc1ec83110d86) (w 0x125436043d98876 0xccc3f085f90962 0xe4c4d286b10d86 0xf541d882ef0876))) (q (q (w 0xf6635783d90d7a 0xf642fcc7fb0d79 0xa9458286de87b3 0xf14188843c8dbf) (w 0x2a26169854c934b 0x9e218fc31f0669 0x17c255ac23901ca 0x29c1a04ab98b9a)) (q (w 0xec44b1891f061a 0x2944201897f12de 0xb7c21e43418cc2 0xb4434a897894a3) (w 0x11744c586ab158f 0xc440688a510d66 0x1aec1bf896f10e2 0xd0435a86db0ff6)))) (q (q (q (w 0x2b363a488e494a3 0xec430b86b305de 0xff420087990ef2 0xd0435a8a5107e6) (w 0x20fa1a0c7fb0d76 0x29c175483f818a 0x25be538897f12de 0x26a1a0c3410d79)) (q (w 0xf3c1a0497f80fe 0x247a528c6c10683 0x29c61e8896312de 0x12aa569c75109bd) (w 0x2ae42594ad98432 0xda41854ab9892a 0x11d44d3402f805e 0x23924d3c7490d66))) (q (q (w 0x6e2575c74905ee 0xd742ca4a999532 0x137c27083f70b82 0x184449584f709f2) (w 0x24ae2a985170eb2 0x2c2a486c0b51219 0xd120f5c29303d6 0x89c4cf819f0926)) (q (w 0x16d401f83be868b 0x9b4289403f8f26 0x9f2576c23104aa 0x62c3c08aef8432) (w 0xe24072882695eb 0x2c228844f04fa 0x107411884bf053a 0x1d0412888f695f3))))) (q (q (q (q (w 0x2be457680c1014e 0x12fc1508299053a 0x23da150c231083a 0x10cc0fa82590182) (w 0x10740c581d902b6 0x2bb615080110462 0x8c40538ad904f9 0x2bb422784510712)) (q (w 0x7d412c40a7883a 0x2bd2576c15b0866 0x29c57681d901c2 0x8c420e80110542) (w 0xc9457a84aa8023 0x114422780a780a6 0xa8620e8231031e 0xa842d083a10b8d))) (q (q (w 0x198c3c042a18022 0x23dc12c87b90316 0x1074150800302be 0xadc0ec42a18462) (w 0xc1c57682590922 0x57c21a843311ee 0x1e04099818f05d6 0x8c420e844f089a)) (q (w 0x23dc57641338022 0xc96118841d02b6 0x4cc20e818f15b5 0xbac1a382148b43) (w 0x1686008841d0b42 0x10d421983070921 0xa8420e85a102be 0x212c22842a1864a)))) (q (q (q (w 0xa840c584a715ea 0x4ce0998231083a 0x4cc09ac1350d05 0x10d441582e88267) (w 0x63c175815f0543 0x4420e844f089a 0x17122d0c1330b22 0x1a0e0af86638cda)) (q (w 0x29c22842a18542 0x8c420e82a1031e 0x168409985910022 0x107400882a0814f) (w 0xc9c5064133826a 0x10cc15b84908b43 0xcc47f830704b2 0x171215bc41d05d2))) (q (q (w 0x10d40af85c58b3a 0x62c19281d9056e 0x4411884510636 0x107405385a10266) (w 0x12fc2748490856f 0x10cc47b830704b2 0xc94175815f086a 0x168409980110462)) (q (w 0x4605382b7083a 0x1c098853d130d 0x29c2d081330022 0x121c26b4011883a) (w 0x10da053c343053a 0x94405641319492 0x4422b8734815b 0x2418387b68267)))))))))) (q (q (q (q (w 0x1d7432a42b782be 0x164c2bd82e7054a 0x1a941138065066a 0xb2409882ef005e) (w 0x394009827d090e 0x10743e882b70b3a 0x4d422c84570462 0xc9c00884490622)) (q (w 0xda098c1330642 0x3f426b40378186 0x39405e8513097e 0x241a07ec231083a) (w 0x30c12c82bb05b2 0x8c407e82eb02be 0xc9c0088449026a 0x115c32a40fd8686))) (q (q (w 0x3f609880fd0022 0xcc15bc999086d 0x217c0af889b0dce 0x4d4118841d156a) (w 0x195218dc0110892 0x241c09a82d90576 0x57c21b803304b2 0x112422b8231083a)) (q (w 0x2b421b43258022 0xc942ce830b0f52 0x4cc1938231083a 0x2b609880fd0636) (w 0x195218dc0bd0ca9 0x96418d82eb0186 0x3f4056842b1332 0x4409a84570462)))) (q (q (q (w 0x1bd2056c131064e 0x192a07ec01108ae 0xafc15b41318742 0xffc09042b7849a) (w 0xe84382431b81f6 0x115c05680fd064b 0x38417540ad8022 0xb6413e805301fb)) (q (w 0x10ae118815f02b6 0xc2415b81010249 0xd241c580e105d6 0xf0c0298827067e) (w 0x74c16d827504fa 0x11240568231083a 0x3f2080c011026a 0x14c413833f0f7e))) (q (q (w 0x8c413a827d049e 0x1ee422480ad08ae 0xade00881350202 0x194173899d0669) (w 0x89c32043c38d4a 0x7d421b82ef0786 0xb2414981d902b6 0xa940808805056e)) (w 0xc4422c8457083a 0x4060998011026a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3099287203109908037636),(4,119860593524869),(7,119860593524871),(8,1044962122512392373),(9,119860593524883),(10,824244503850303620),(12,1333091880732368901),(14,99143871148965503710101574),(15,1657386792527716423),(18,936845489248256133),(23,14228693133),(26,1121514519010779269),(27,59244043621148172366184581),(31,1022627332297918447693611843624),(33,7674638260567641563276),(43,139103724535895),(45,1261030437128667143),(47,1333091880732508167),(54,11275468937),(55,1860056472676393039),(61,139103120875677),(69,113812205592726),(70,986372990856986758),(76,7674638246272312606846),(80,9187505485982911357012),(81,4686036006804967055413),(82,155037179535383),(83,1130533813967495359),(85,100067639189659),(86,8523427202930069397685),(91,222656809050118),(101,626469297182805273467113865372),(102,116558702747783),(106,76170886956420411069636741),(110,1787976884513071108),(111,224853684822022),(126,7342628389138786730116),(127,1126021967331434643),(128,69823915655410328163246261),(129,421967749017621098016838501415330152333316),(136,5792975780109901430917),(142,11073994836),(143,15827815377532200001548),(149,936828446482432135),(150,1040433780048076967),(151,1135031365542559922),(152,14362574933),(154,163),(155,9445872504553489498325),(164,8043735294171023548500),(165,10773389486384832880644),(167,574474000741979680196495859848),(172,828761848849604741),(176,810742502202318980),(177,1026915284316102788),(178,1076479072627450006),(179,127008090284239),(188,262460819745340580137078677510),(189,30829305680793252013326340),(190,10847144912193109417990),(200,71939646596776408078729384),(201,1035923583082487942),(203,38388006967746293205286953),(204,6003801233232143086654711098679314),(205,2576175538829649057660727990730774),(206,591805464999363113123472277638),(211,9187550532977523728510),(212,126455716831369),(214,9297969755651077996684),(215,11953940565911451246596),(216,4685981931720245878804),(217,76170886956420412948971652),(223,9187528014426543669428),(227,1769972931565568044),(229,1139547610224976085),(231,126039962567257067520294965),(232,17181909207),(234,115154353777909426801123369),(235,626468994951323343263045550237),(236,102266259734690),(238,1387137825576951828),(239,138553431392342),(242,1387168612640792621),(245,105016045478050),(247,118761551339653),(251,130303739011220),(255,210015244132399),(257,196819494101039),(258,59243416400319521383055493),(259,170982581715006),(262,62871780360216891752513671),(265,999900284628361366),(266,1044962122311254214),(267,4685981960860659859504),(272,7464241208394663070267516257943599),(279,67103315912816914985099409),(285,837769598330101906),(287,16711852180),(290,125358822826188),(293,837771247731761301),(319,101717107875892),(324,18135842865286575351300104),(325,42041865976277187107071451566794121303),(328,1878035133500973082),(331,4575301495318219800657),(333,999899184512549006),(335,621515119063244966279559684252),(336,574473397570477072627467960454),(337,76473782494087081736028317),(342,115461677083684206663426110),(348,3726521559055132393513),(353,1031444175731146949),(354,3137893),(355,7822306793146197016708),(363,572017632728244271),(364,105015642783906),(367,13245334270803194994789),(369,1387227446780592181),(372,887298196832829572),(373,896305396087570564),(374,124804368744580),(376,32039855016569794759639046),(378,15238487854838012633143),(380,180326148710470),(382,1878069770868924493),(389,116561924366468),(390,125358017388676),(391,125358554259588),(397,120407060562062),(398,56630687752199),(399,812187196989031196101783388166),(402,16644751445),(404,126458200178887),(405,8560320698774472663204),(406,126457663250566),(414,1837526928123871308),(416,968391029953650740),(418,7464659664470876563976334306779144),(419,932334193106534532),(421,14430150864),(422,986377388634980484),(423,8043748804970039877716),(425,1121523316177797284),(427,61147003104704681321083656176239247404),(431,67798376576661560934468369624605581390),(440,180326282944580),(441,1612468993418453060),(443,10920963408737201324040),(445,1121514516997644423),(446,128452427041132916653998094),(447,136904097587398),(448,17181638863),(450,932341889620869256),(471,8560329707623531487365),(474,1121523864993980597),(478,33249260496571283989258262),(492,66196400173633820154298420),(497,69823915677937673894011027),(503,3911128627875431432268),(504,4575269962973801201740),(524,1153040266292748433),(529,1387177408263987241),(531,13134644792563807584292),(532,9445872513349582495932),(533,69218345801337105406009506),(534,9297726528831848095785),(535,1139527816062607517),(546,38388006967746293205008432),(549,8449613206687674122437),(553,31133566489221897969254408),(561,74962182506742967994728631),(562,202865264607273),(565,4686036006804967432262),(566,229253879136309),(567,572019281996005463),(568,38387564223370526039121982),(576,208915598712877),(577,13429734148748914294828),(578,307042076882518952194490089516),(582,574474000446768720773330813060),(583,463918595073040422),(584,138554371571884),(593,277332120402588647808677019694),(594,311994441502579288907440308268),(596,16040902830),(597,16040706222),(608,277331515939669825596911108140),(611,1333121018059104264),(619,138555311210682),(625,4612140932571850973225),(630,117110270566547),(638,1000371008844342418965220769836),(641,178671847522308),(642,162730942472230),(643,216055242866692),(644,218254266122244),(645,563000534983155732),(646,1751958533056086060),(647,222652312633348),(648,224851335888900),(650,229252201357332),(651,3547445),(652,227057674412070),(653,1026918033095172228),(654,3318037),(658,3514649),(659,3547417),(660,3219739),(661,3350811),(662,56630687752233),(663,1319612968828518444),(664,762601290481541885111883153414),(665,3210012724991399206932),(666,3252519),(671,3481897),(673,38388006967750141495722032),(674,1860020734991491098),(675,762601289559132618884565319686),(676,1783483730447679532),(677,1819512527466643500),(678,1842030525603495980),(680,277313379838514095941117591556),(682,537330359618613449152261136518),(683,139104932765880),(684,4685981958108994789424),(686,262474420308376188456381071364),(687,2548009),(689,3209981195944777252884),(692,3547447),(693,1769972933713313868),(694,122060220833975),(695,9298176926733038755995),(701,3547457),(702,122060287877265),(703,14093884491596093415511),(704,3252549),(706,14462706768234515324934),(710,1481746407060275241),(711,3481929),(712,127558852722851),(714,1824016129241759820),(715,67798376576661560934468369624605646935),(716,1783483732595425356),(717,3318111),(719,1026900988382969956),(721,1134987379439861884),(722,981899629812654132),(725,3416405),(726,3449173),(727,2924885),(728,3514709),(730,3383639),(732,3449175),(735,846777347407683748),(736,1819524075560099884),(738,118207298977924),(739,963850593599782998),(740,1711436583985127484),(742,229255422976068),(743,3449189),(744,16913375373),(747,1139536064345866327),(749,3449191),(750,3481959),(753,1261054626384470024),(755,4021867640762514702414),(756,3449161),(757,14056914439506230026321),(758,633901773084893518285124313237),(762,3481969),(763,810728206269186100),(764,12080611380),(766,80274013601924),(767,209464213676117),(768,574474001701354503711619473574),(769,4169419053360532979732),(771,1715933587817988144),(772,13134568224770857803817),(777,4685981961959567392816),(778,162737384923172),(784,1121500773102297223),(785,68915560935102388437680265),(789,1878056573977665577),(798,968391030020956309),(803,136354073264332),(813,591805464999363113123472277637),(814,1711436585461522509),(815,1153060607123431581),(817,9798992004),(819,4612194980714644938788),(820,1603336998385688581),(821,1261054628465025046),(822,80273342496881),(823,140752790946005),(825,1387164214124249093),(827,1153058409375260841),(828,8560329705973257527465),(829,1153060606586691772),(830,8449626707038511014036),(831,238054401359927),(832,1153058408301519029),(833,1031423831544316038),(834,454900949316829204),(836,4612194984565687418948),(838,1153057858948612308),(842,210560637919254),(848,210015244632123),(854,1153060609606844620),(860,13577375657530682368048),(865,1035926876180766772),(871,180325276221481),(876,14648255077280829849604),(877,1035926878865449012),(878,125352781979717),(879,7859123703056715194429),(880,486444290462498884),(881,136349240836228),(882,860283745827127432),(883,846777897163571333),(888,1031448572636569773),(896,262460819782225059435908317188),(903,17181638871),(909,1657386792527724585),(915,1441214007326769193),(917,1031443076219117701),(919,38387564200829984356769830),(921,1711436585126060123),(928,855785096552554646),(929,1771072098453525004296),(930,116560312852532),(931,55531041890345),(932,3416421),(933,4169459615997775708196),(934,169330495422517),(935,3383607),(936,3416445),(937,1071984270166614182),(938,1720444884228038718),(939,122609238179892),(940,3383679),(941,3137917),(943,16711852228),(944,38388006967749042118557776),(945,77380587557302186171629781),(946,3911137635074820390988),(947,3121461),(948,1724940787072729168),(949,196819964190807),(950,118761551274131),(951,14497276054),(952,210015244501047),(953,3137857),(954,38388006967746293205008422),(955,14497259589),(956,1031444175932530894),(957,32039854985043497118449708),(958,846777897163399315),(959,1261055728110870548),(960,8781695141208258961583),(961,3416373),(962,96725502829752199835623461),(963,8781695141206178586793),(964,1026940575633997924),(965,125358352932996),(966,1153058409375244457),(967,120411020517511),(968,4649056940368151035980),(969,3383655),(970,572019281995685929),(971,4685981958109665935398),(972,1720444884228038750),(973,563009331076177940),(974,1477237308465381417),(975,68725651185684),(976,138555311251631),(977,3121463),(978,170432825581606),(979,103915728519336),(980,571997517086037419956091707539),(981,124259512311986),(982,170982447611964),(983,572008833883758630),(984,3911092592480805240836),(985,8449437548707872874653),(986,9298203974172413624516),(988,1139514621721690274),(989,3449129),(990,1463728159052120140),(991,41875712476804072622985496182511534213),(992,137453853434013),(993,9335097462319832735908),(994,1139514621251829917),(995,100615448461438),(996,828762948898046100),(997,572008833883758614),(998,9187302802008508219542),(999,9334881264245931221125),(1000,139103389311154),(1001,169333179719700),(1002,9150409318809092800644),(1003,4685981958109129048112),(1004,1333127614860410888),(1005,1121523316177813670),(1006,208915598811181),(1007,1711436585461260333),(1008,3514697),(1009,1040435979809603719),(1010,120411020517526),(1011,180325276237865),(1012,67102135280663800927461526),(1013,180324605132841),(1014,1026919676791791668),(1015,68725651447861),(1016,1026920776303419446),(1017,1711436584052170821),(1018,68915708522567426263720084),(1019,819754093932625941),(1020,846777897297813668),(1021,136901278269492),(1022,3547433),(1023,981897982156111924),(1024,169330495365156),(1025,1121496924677243028),(1026,851279847053607069),(1027,229256563753020),(1028,1477236208819634246),(1029,9335079421529151479956),(1030,180326685523973),(1031,69825297309751),(1032,126457864577158),(1033,2924841),(1034,1121499673590669445),(1035,8707894651364685815941),(1036,828761849185280148),(1037,2695449),(1038,1121499673590669476),(1039,1121500773102297238),(1040,9335097462319832473764),(1041,139104932921557),(1042,918843738142515350),(1043,117661570228358),(1044,14497259541),(1046,16040648878),(1047,208915598770229),(1048,1860047126156468231),(1049,117110606110867),(1050,8781695141208057888974),(1051,7674638263315883761806),(1052,137454121574547),(1053,801727055402270867),(1054,224855966539780),(1055,7859123709654858776628),(1056,1711436585461653564),(1057,120409140994196),(1058,1711436585461653596),(1059,9445854492903893410006),(1060,55314702657000102192881759),(1062,4612194980716322717732),(1063,14228111447),(1064,14363033726),(1065,21104030014092485080527844676303437865),(1066,1153058409375260853),(1067,936857034120347781),(1068,120411020517574),(1069,14497276112),(1070,195719848435748),(1072,1032498819066746063026261762116),(1073,140751985549457),(1074,8338887690853832376467),(1075,6198614972155459985448),(1076,1153058409174180009),(1077,8523251547150365376687),(1078,74961924036127311799664772),(1079,1855545176266244144),(1080,5050889510830653109793233897922612),(1081,9298203974172413665476),(1082,140752186966231),(1083,126457663250575),(1084,1121523316177961144),(1085,9335174024063388131496),(1086,846777897163235461),(1087,9334836222201068494996),(1088,1860056472676524102),(1089,126458200227942),(1090,117655261208647),(1091,1044962122310688903),(1092,4612194984565083340848),(1093,1022420481855627428),(1094,180333128056840),(1095,1022418282630906004),(1096,1153060607324954812),(1097,1657394489444655145),(1098,8523224525002509566087),(1099,67102135271651103778979985),(1100,1135011021691650204),(1101,8449437547608159715461),(1102,999917878961782916),(1103,1076461478293684399),(1104,828762948898250902),(1105,9335097462319832539309),(1106,13577375657532561612848),(1107,97318457376933),(1108,792725353370058887),(1109,7859209291242790887558),(1110,197366498385942),(1111,1130533264211607716),(1112,1135032458745126981),(1113,125355601207437),(1114,1441220607819104301),(1115,77380587534759446472622237),(1116,8052884167512744383904839171907605),(1117,139104060145843),(1118,136351858475049),(1119,139102919516317),(1120,118209647976595),(1121,14430150852),(1122,170428463505427),(1123,9445872475962495828130),(1124,999903580948406407),(1125,571990141716267030),(1126,122060287959223),(1127,1612345296145539113),(1128,118761551470749),(1129,118761551470725),(1130,1612358493171146822),(1131,1477236208819634217),(1132,64381498707634834069553192),(1133,119860593524862),(1134,779215654804922503),(1135,1720497661725778023),(1136,3137817),(1137,227057674731575),(1138,1603350194404761668),(1139,208924121587772),(1140,114857251049340192068108348),(1141,1026937825646780573),(1142,136353871487108),(1143,9150431836806961201300),(1144,118761685827767),(1145,13134568224769045602309),(1146,1139542110049312935),(1147,8560320698774942154901),(1148,208915598639163),(1149,14295793685),(1150,999917878961578119),(1152,139103723774005),(1153,122060287959187),(1154,1333121018260430853),(1156,277331515939669833294834925612),(1157,981902380337037398),(1158,216057591799814),(1159,1139547059462275253),(1160,1607807609510068232),(1161,209464213676100),(1162,118761551470739),(1163,1657386792661942317),(1164,180333263233032),(1165,8449568153646822473861),(1166,2941239),(1167,136903627808916),(1168,16711868599),(1169,122060219670551),(1170,119860794368126),(1171,14497276051),(1172,119860593524848),(1173,765085332285319247030309584940),(1174,314474552821487180410968842286),(1175,229254952943652),(1176,70126220951332925597876358),(1177,140752388219025),(1178,923341288241266833),(1179,936845491261546636),(1180,1040432681274720431),(1181,16040730798),(1182,195721459179597),(1183,7181353014),(1184,6287809451552326257154449295425540),(1185,196820165517391),(1186,14093884491596093440062),(1187,68915560935102388437680260),(1188,1139548160047677613),(1189,1121526065091354820),(1190,69520245219352135872135336),(1191,1153058409308528824),(1192,846783026873813153361980653572),(1193,118211795656861),(1194,227056533954630),(1195,4685981958110806933512),(1196,572017632728301606),(1197,1040432681274720391),(1198,1004389038701052044),(1199,137454457495730),(1200,563012082606710825),(1201,14497259653),(1202,1026939476592132293),(1203,139104932839640),(1204,118761148891286),(1205,209461126332464),(1206,1031442526463230085),(1207,75263823593770421912248452),(1208,1531274456545263621),(1209,16711868566),(1210,119860794368133),(1211,14899937361),(1212,210015244632119),(1213,1153058409308528856),(1214,122060287959175),(1215,936845489248239751),(1216,8560329705974935371911),(1217,127008492937351),(1218,9187523510829668032647),(1220,170432825581590),(1221,1121523865061089449),(1222,238052790689830),(1223,314474553079592963810383011860),(1224,1040457421158785193),(1225,14698610896),(1226,14497210513),(1227,170432825843767),(1229,1121523315305283753),(1231,1657386792661942313),(1232,1711436585126035509),(1233,117110136283262),(1234,13208868674655000313959),(1235,126038929220839363006079028),(1236,8523224525002509721750),(1237,175933739221052),(1238,1261055727171174407),(1239,98967322140813),(1240,819754096751271988),(1241,923324245609709713),(1242,16040706225),(1243,140754200363221),(1244,71335183677961894102401192),(1245,1040457421293019305),(1246,1657386791655301168),(1247,9187437916045448609949),(1248,959366236768223379),(1249,170430141284407),(1250,227054990114871),(1251,131404458836150),(1252,1121522215793647785),(1253,15906668685),(1254,7220805245988741180522013437313068),(1255,11438314421428945076231),(1256,126452360929359),(1257,1571814550109012044),(1258,1121523315305275561),(1259,71939646596753318401589398),(1260,968375636791197847),(1261,8412679160296561352741),(1262,1035897189366685737),(1263,139104932782264),(1264,136903761756212),(1265,999917878961954963),(1266,8560118009301034123397),(1267,140754468831411),(1268,8560329705974398263431),(1269,208915598762037),(1270,1071984270166999079),(1271,10920927384338698674184),(1272,1071984270166999175),(1273,1153057858948612181),(1274,1396172513494884393),(1275,38388006967746293205024816),(1276,999918978540380286),(1277,37783101318059662709833774),(1278,1477237308465479748),(1279,116561924366485),(1280,13577366650333441073200),(1281,1387164214124453908),(1282,208915598770235),(1283,819750800968704151),(1284,180872884330534),(1285,999903582089298055),(1287,1477236208819552297),(1288,1121515618052923526),(1289,1720444884228038703),(1290,195719848239149),(1291,7305658333200229924999),(1292,14610384314611744284750),(1293,972894630655205533),(1294,999919526551462030),(1295,122060220711095),(1296,162730942472228),(1297,7674552679528794226821),(1298,195720318328917),(1299,1477228511097069575),(1300,1396163717401862163),(1301,626467786025566774630070681732),(1302,1819512527802261548),(1303,981897982156128310),(1304,1135026966690889852),(1305,1035947774888738918),(1306,572019280922140680),(1307,15680304481935450497072),(1308,981897982156013608),(1309,948292295525758166559466078214),(1310,71335183677961894102368397),(1311,98963563388949),(1312,17181630672),(1313,9334836216703174738065),(1314,14315123785353289572356),(1315,1031427681043259561),(1317,9445872504003733766317),(1318,71939609694265668510605484),(1319,9298140912781171499132),(1320,118211795648564),(1321,138555109916880),(1322,1720444884227702831),(1323,8195039380925048233427537897537589),(1324,1720550988039290927),(1325,13577375657532561162287),(1326,136351724003460),(1327,26642366473),(1328,9187519006130528698534),(1329,1044962122310992038),(1330,1121522215793655977),(1331,69219194500201975647608994),(1332,139105000169660),(1333,1121523313090568342),(1334,981902380739707084),(1335,9335097462319832473769),(1336,1121518367436087458),(1337,136354073288849),(1338,16644825292),(1339,1121527164602982598),(1340,8781695141208057848015),(1341,9445872502350774812829),(1342,999899184713875598),(1343,138554371514557),(1344,1860056472676524094),(1345,1715941284600668222),(1346,70126147164364328347664516),(1347,67103352950414751847989380),(1348,15090008667725433880620),(1349,38388006967745190941876272),(1350,1153058409173942441),(1351,1657394489444892719),(1352,1612358493171146839),(1353,32039855025576994484183044),(1354,117661972742198),(1355,75264155684703895750516887),(1356,623993417214851902772849442952),(1357,1135007721545826428),(1358,1135037410843009172),(1359,309517049787042102961060036652),(1360,16644710605),(1361,140754133106773),(1362,824256600089084054),(1363,1153058409173934249),(1364,4686036006804967432279),(1365,572019281995980887),(1366,1481746407194722384),(1367,837766848812695697),(1368,86321596039229),(1369,238052790689814),(1371,1076487318427582614),(1372,38387564223370526038982704),(1373,1121523316176773159),(1374,999903581216817175),(1375,71335183677961894102442152),(1376,101167352012950),(1377,7047480483959836647565),(1378,4685981958109129048105),(1379,69826370789398),(1380,140754133057740),(1381,5132024103121443089840328007811204),(1382,1878069771674361924),(1383,1153060609606844625),(1384,5132024103121443089840328007811207),(1385,229256563884092),(1386,77380587431177754084917405),(1387,1040432131183337622),(1388,16040706239),(1390,572019280922140720),(1391,279256165802967060),(1392,4685743240939995267092),(1393,1720444884026351671),(1394,1130507972356915350),(1395,1711436585461579853),(1396,1842034377115516977),(1397,1878069771674361941),(1399,8818367923833254756502),(1400,93090977724882706120196102),(1401,1153060608130375884),(1402,70126220964835477874401430),(1403,508962286787174420),(1408,122060287893649),(1409,1040432681274671254),(1411,47455910003196924232007813),(1416,626460531585038723286136234129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752696,get4 s2752696 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752696 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4409a84490855 0x96406386548267 0x8c408081330527 0x40600880ad08ae) (w 0xc0c053842b086d 0x3944e0827d0f52 0x22ac25f896d05d6 0x11240568101064e)) (q (w 0x4409a8231083a 0x2b618183b6814f 0xf9405684090025 0x29c07289c1079a) (w 0x40620e8231097e 0x115413e838d15b1 0x4ce076818f079a 0x40215bc0c912d9))) (q (q (w 0x4cc15b85c50182 0x4060538231083a 0x4ce0ad82bd04b1 0x764526818b15dd) (w 0xade05381350462 0xf9415b813309ad 0x30411889c110ca 0x2932175c41d1072)) (q (w 0xf0e14c81d9113e 0x12aa175c0e105d5 0x11541f2c4d70692 0xa7c40b82e9031e) (w 0x56c12c82bb03ea 0x8c420e81c9039a 0xa7e17580a7026a 0xedc3df80e705d1)))) (q (q (q (w 0x4d415b84d70686 0x107411884bf05d6 0xd1a174c01108ae 0x96413e815f01ce) (w 0x74c14c829d0956 0x29c09a845505d2 0x107411884bf05d6 0xa64341825885d3)) (q (w 0xba4223818f149a 0xbac0538011053e 0xa6620e8231097e 0x76425382c3076d) (w 0x13442698133149a 0x12fc05381350532 0x95214cc41d0462 0x12fc14c88190786))) (q (q (w 0x29c09a8231083a 0x1a643ec87028533 0xa2c3dc8292853f 0x4d40538231121e) (w 0x4422b81010e0a 0x2b641c6838314a6 0x10740c784550432 0x1f8c0088457014e)) (q (w 0x32414c41018462 0x40617581010cc6 0xada145c0ed1129 0x198a149c2b50576) (w 0x20ea14cc0bd0186 0x4422b86550462 0x57c0ad886c8577 0x1952174c01108ae))))) (q (q (q (q (w 0xaec17482590526 0xa4e00884570462 0x18dc039895d0d19 0x195428080eb14ba) (w 0xa4c00884570202 0x11cc01784368527 0x11402584b3012e 0x195422a82990926)) (q (w 0x18dc0b483930272 0x17d428283451442 0x34407985230a7e 0x19439a8227083a) (w 0x1bc2025c0af0d4a 0x1dc19f809b0616 0x11543ea84ab1276 0x30c14c818f00fe))) (q (q (w 0x12c31b865515ae 0x115c118841d0526 0x404053801108b2 0x122419f81d68097) (w 0x86415f87d50956 0x63c22a823104fa 0x2304061829905d2 0x1c14053841d0caa)) (q (w 0x115c37a804b0742 0x12fa053c0110202 0x29c09982b709a6 0x3ac0258231083a) (w 0x115c37a83a10e0a 0x1a62008c1010022 0x29e34b804b8742 0x1bd2080c2c30861)))) (q (q (q (w 0xda44a54133864a 0x74c26b41d786d6 0x115c0d34293905a 0x95411a866c834f) (w 0x98215bc25b02be 0x3c419b40dd81ba 0xb9c0f084de8577 0x3e409241e18562)) (q (w 0xbae22c83ae85d3 0x20fa192c4030ad9 0x13fc2144345818e 0xd3e1cd834e868f) (w 0x29821b5c4670909 0xbdc49743af883a 0x17440fb81ac8787 0x10a61ff841683ef))) (q (q (w 0x3dc215c0090cc5 0x554542444781f6 0x2262242c41d1322 0xe8437544e98392) (w 0xafc08745138df6 0xa3e14782608a7b 0x266a2b6c2d112b1 0x214c422459d850a)) (q (w 0x106c1ce8a328b43 0x17161e988750832 0x26dc33787630ef1 0xe8437683d50702) (w 0x171627f85c50dfa 0x1a0e20d8875069d 0x12a21efc3df0ec9 0xc8c09383910432)))))) (q (q (q (q (q (w 0x1cc29e44a981d2 0x1bc646086630532 0x104a3aec0f70241 0x1c7a3d4c39b0802) (w 0x13fc38745c58b8a 0x18ca3dbc3d30e1f 0xd6457345c58b8a 0xcdc0d783348f7f)) (q (w 0x1f562018a70835f 0x1c1a0efc99703bd 0x18742b484031386 0x266c39b8721128a) (w 0x1f661f983d505a2 0x77c16883f3040d 0x81e40d80f283bf 0x25ca40bc3a10ded))) (q (q (w 0xf5440b482b81a2 0x36c36a898b1073 0x165a41dc7070d4e 0x186c406846f107a) (w 0x1e4c2ee87e10bde 0x1cfc54884950bbe 0x1cdc18b87150e5a 0x20ec22d845d0e42)) (q (w 0x1c1a2cbc7070d4e 0xb441de483b902e 0x1a8454484f8877b 0x1dac2ee861b06be) (w 0x262c0ed845d0e2a 0xfdc1de86d50f9a 0xc5c4aa85ef08de 0x1254383868b0e5a)))) (q (q (q (w 0x1dae4cd87210e7e 0x1cda41ec2d11159 0x1a9c41d83d50ed6 0x31458345978b2e) (w 0x168c034865700e6 0x1b5407380e10c72 0x1c8424a846f077a 0x34435383d51336)) (q (w 0x1c1c39f87370b2e 0x10f21dec707102e 0xdfc0688311107a 0x12541e987d9078e) (w 0x1b521bfc7370e7e 0x266c390837f064a 0xdfe35383bd07a6 0x165e1e9831111e1))) (q (q (w 0x11dc1ca805d0f61 0x28944068809066a 0x17642ef87490fc2 0x165c36a4477887a) (w 0xdfc37b88b108ee 0x117438a873f092a 0x1c843968737099e 0x1a9c1de83d31336)) (q (w 0xf2433f861c8b2f 0xc442cb82d112f2 0xdfc37b88b108ee 0x1cdc39f84950e5a) (w 0x1c84267845d0e2a 0x1a9c1de83d31336 0x100c3458a7086ff 0x11de4ba8412877b))))) (q (q (q (q (w 0x1a2c44e85978fca 0x1cc152810c8bbf 0x1e0c32b874d0222 0x177c06882610ac2) (w 0xef437b889d00d2 0x1afc20183d30d16 0x1b5439f82d1050a 0x18e4353837f0506)) (q (w 0x1c8409682ac877b 0x13542d189fd11ba 0xec43e0896305de 0xe4c1ce839b1462) (w 0x1054209876d0986 0x18742b2858f07aa 0x265c31c86570ad2 0xb441de870703be))) (q (q (w 0x1a9c1bf82830daa 0x1cfc1de8707102e 0xa944d5809a825b 0x1e44d9810f0232) (w 0x28c431c8657073a 0x1dfc1ff8405015e 0xb444e285710a3e 0x235a0efc12d0e7e)) (q (w 0xa943fa437f8b1a 0x195c2bd80c705ce 0x1940ca83390b26 0x77e0ef8976877b) (w 0xbbc2efca1b0cad 0xe8437b81df077a 0x1cdc168822710f2 0xef6096852d0e42)))) (q (q (q (w 0x4b40ca85df050d 0x1dfa2efc2ef04ba 0x1ff451482650332 0xce42c985690a4e) (w 0x77c2ef806501b6 0xa1c11e8737044e 0x97409681950dee 0x89c4f7419985a2)) (q (w 0x21e429f87150e6e 0x1944e187210aca 0x6641de86bf0a5a 0x20e4168812d0742) (w 0x195a0efc73f0333 0xa1c0cc870712a6 0x1cfc096819504ba 0x141428c8538877b))) (q (q (w 0x25cc31e83b28a33 0xf5429c89ef0ff6 0x29c229fc12d00ca 0x1c5429f88e307e6) (w 0x14640b8872110f2 0x6643838737044e 0x4b434583bd0e7e 0xf4c42d419987aa)) (q (w 0x4b438a88d70726 0x1bdc0ef87070fc2 0x57c14341998332 0xef643c889d06a6) (w 0x1c840b8849512b1 0xc4419a82ef077a 0x1a2c06884030796 0xf4c032825d032a))))))) (q (q (q (q (q (q (w 0x1f84096873705a2 0x6640ef87070e7e 0x14142af82648a33 0xef448c87da8a7f) (w 0x14fc0b481710e42 0x89c0cc85190806 0x65434587e10e6e 0xb441e9806504ba)) (q (w 0x4b40ef87070e7e 0x1c04415828e8333 0x78c201889d002e 0x89c2828a2105ce) (w 0xf4c345872d0e6e 0x159c46285410af2 0x1c1c39f82d10332 0x1c1a0ccc12d03be))) (q (q (w 0xf5441d41df8742 0xf0c29d41e387a6 0x114372428f9442 0x201414c88a110d6) (w 0x200c31c8657020a 0x1a2c14781390ff2 0x1d1c3fd82310502 0x4b411381990daa)) (q (w 0xa0439b84cf08be 0x1b540ca87470ff6 0x1c540f1812d0332 0x14660f78946877b) (w 0x65414082311006 0x4b40f181990daa 0x1cfa2afc3bd0dee 0x1444256836f06be)))) (q (q (q (w 0x289c30483390fd6 0x247c1dc870705de 0x1d243ac87e10bf6 0x14ec29c85410ffa) (w 0x1afc05880b513de 0x19439682270abe 0x1bdc096871503c6 0x12b639b80af077a)) (q (w 0x168a2a0caf70259 0x133c064845f12b6 0xa0411889150abe 0x4b40ca85410ff6) (w 0x78c1de86f70e2a 0x1cdc25681990daa 0xb240b4872e877b 0x2a6c3a084ad84f2))) (q (q (w 0x4439f891b0e42 0xef411382810462 0x150609681990daa 0x12b611384ad04ed) (w 0x884153835b06d5 0x17bc173879d0966 0xb2454085710b12 0x76403f81db024e)) (q (w 0x12b411c82370b46 0x18e41f983f50426 0x1c8451a849508de 0x19434588790e7e) (w 0x78c1de8227083e 0x2a6c2a086bf025a 0x18e2110c1990daa 0xa9e23783f31192))))) (q (q (q (q (w 0x58424883030869 0x115c1d781c91372 0x9a42d182a70e42 0x65425e823904ce) (w 0x88454d8541025a 0x8860cc86d5077a 0x115c57a818f075d 0x2a041c9886e8473)) (q (w 0xa9c1f982c90826 0x8e4390849508de 0x88432b84ed0b46 0x4b40f183bd044e) (w 0x1cfc0cc86d51536 0x4b43958656825b 0x6ba096c1e3077a 0xc9438342218a06))) (q (q (w 0x4b60cc86d5025a 0x23f41918a4f0255 0x11dc2d142398806 0x278c11780770472) (w 0x3ac20187e50796 0x1b540f1868b0c72 0x1bdc0ef86570332 0x209c10a412d825a)) (q (w 0x4b609687368333 0x77e2b4857b0f09 0x6ca0f1c12d0e75 0x854498833f0006) (w 0xa042674239883a 0xbc0a881ac84cf 0x10740fb894b0866 0xe8c1d282f0835b)))) (q (q (q (w 0x8c413c42a7875a 0xc8e201889c85e3 0xe5c1ca803d0f61 0x12dc28280f3120a) (w 0x89c290853b0be2 0x1c0c0328aeb08ea 0x2892192c6ff007b 0xafc1adc4f308e6)) (q (w 0xdae3a386b10c96 0xdbc1aa83a307e1 0x16c446b87eb075a 0x13fc1b585d30fc2) (w 0xf5c17b86ff0e0e 0x1092192c3250756 0xb6413a81691222 0x8c440188190272))) (q (q (w 0x9821b5c6710502 0x131c516856901de 0x1bfc05b80650ffa 0x1b1c1b58704877b) (w 0x1ac403282f7077a 0x273a1dec0af0e8e 0x1c141b586c701ae 0x19417b80af077a)) (q (w 0x1ff42b487470d62 0x242a01ec6ff007a 0xa5a1b5c3811122 0x13fc38242978746) (w 0xa6403f831b06d6 0x18bc32582bf1016 0x65419280f301a2 0x107c3a386b100ca)))))) (q (q (q (q (q (w 0xc9601e87070a4e 0x2bc1b5c80b0c95 0x65401e8707064a 0xf620f87470d62) (w 0x2bc05c836b0d61 0x1ec2192c41f032a 0xeb40a1836f06aa 0x16cc14788d70fd6)) (q (w 0xe401e82270b26 0x1ac440587030532 0x107c0ca86ff0e8e 0x192c383832505ee) (w 0x108423a8398851f 0xdbc49e856b0b4e 0x175446b87eb0746 0x1bfc147803d0b26))) (q (q (w 0xcb442c403d85ee 0x25ac26f428f8ffe 0x131a192c2a9059a 0x17d421384b70662) (w 0x182c30687fd0b9e 0x11d43ee813d0c22 0x9ec2618752827b 0x46c08a87e3031e)) (q (w 0xa9436f810d0bee 0x46e1ee83ee822b 0x1ac456e871b06aa 0x89c35b86af14a2) (w 0x5f2198c5f908ea 0x14d440786d901b2 0xbe418c817c81b3 0x36427a892d01ba)))) (q (q (q (w 0x17a448285051082 0x15a43fe87510b6a 0x17ec2f885ef0be6 0x12742a485350662) (w 0x89c192813d0d6e 0x294435885f908ea 0xb8442040d98d5e 0x28042a185f10ea2)) (q (w 0x1b042fc822701b2 0x143c05d89ac81b3 0x296c2a5851d0752 0x149c3fe85f5120a) (w 0x211435886110c1a 0x1b0409e83250682 0x89c2fc84750d6e 0x235a05dc0d90d5e))) (q (q (w 0x11d425b85f30bd2 0x1043d840d98bf2 0x162c48285050fd6 0x2bac06ec2270a76) (w 0x3641cb839502fb 0x17e420f86b70fda 0x10fa05dc0bb044e 0x165206cc49902da)) (q (w 0x170439983750f7e 0x1b6c4fb819703aa 0x11d435b813d11aa 0x89c2fc80bb0876) (w 0x17e423a8ab905be 0x2ee36082270176 0x20b410d82190249 0x5a43ed844f0ade))))) (q (q (q (q (w 0x14fc321841d08ae 0x1aec05d82270d66 0x14b435a80db09b2 0x1b0440783f305a2) (w 0xc3209ec6ab0ff6 0x14c02886b50fb6 0x169418d83d90762 0xeac1ea8413073a)) (q (w 0xeca028c07f0006 0x1461ea8051068a 0x1b0402883f3101d 0x189c32183a10d5e) (w 0xc141dc416d8d56 0xc661a285f7060b 0x11bc35a811505cd 0x1fc04d821d136a))) (q (q (w 0x106c30e857b0632 0x1b041ce807909f6 0x5b43fd8757080a 0x189c1ea876d07e6) (w 0x4540288626822b 0x24641a941158c86 0x28840b481390fb6 0x1942f487bb033e)) (q (w 0x45608a874482db 0x262c18cc9b10d81 0x11ac360433188ba 0xcc435987fb0d86) (w 0xcc635a811513c2 0xcc408a89d50631 0x28f4021431993c2 0x189c1c98433157e)))) (q (q (q (w 0x89c25984b508e6 0x10e34880bb0d66 0x190a198c3d50e89 0x189c35783f300a2) (w 0x1b0435a83a108de 0x209c19f882480a3 0x29dc227818f04da 0x17cc32180430926)) (q (w 0x115c20e822702da 0xeec34880bb0d66 0x14443c813d0592 0xc6434880bb0d66) (w 0x14635d81150662 0x144358840310e1 0xd4a05dc6bb0d82 0x1fa43ff815d060e))) (q (q (w 0x29dc3c087e50642 0x124c20189d9113a 0x107414385f30086 0x2ec22b887902da) (w 0x198434882270c86 0x14435886bb07a6 0x55c47b81ac8087 0xf4c22e84d9113a)) (q (w 0x1e3c14740bb883a 0x4562d2839d0736 0x104a05bc0b70a95 0x198420180bb022a) (w 0x10c36083410ff6 0x189c02886b107a6 0x269c2c540438c86 0x169442c83111012)))))))) (q (q (q (q (q (q (q (w 0x1acc20184130726 0x1aec1e980430c4e 0x1b041a086af0ff6 0xeca021c0510d62) (w 0x17fc26e405192de 0x2ce059855c8177 0x1102055c0ab097d 0x143208ac2631246)) (q (w 0x10c35e413d859e 0xa3e1c588768087 0x1ba218cc3590fe5 0xb541484331807a) (w 0x13b4073859e85ab 0xffc20287888683 0x24e0498390868b 0x114106c39b0419))) (q (q (w 0x24a1b5c59f001e 0x1d7c38940938092 0xe060398079061a 0x3fa1a2c0790689) (w 0x1e240ec859f09aa 0x19d4042808300fe 0xd14039807900ee 0x3dc1b581d881ff)) (q (w 0x494174812701f6 0x1e403b867501fe 0x27207fc34500e6 0x271c10580930736) (w 0x24e33a82d903b2 0x3a4105c3a10df5 0x24c0e9829b05d3 0x482049c67505b2)))) (q (q (q (w 0x24c3c480fb05d2 0xd141c086eb00f2 0x82a049c07701fe 0x167c07b812101c6) (w 0x1cc1c086eb0126 0xa741f34093868a 0x20c08b878903b2 0xd1407f8093010a)) (q (w 0x24e33a807700f2 0x20bc1bc84af1211 0x184427d84f905ce 0x1e0c28b87590ae6) (w 0x77c12040e38aa6 0x100c10540ff8a2e 0x77e20186fa822f 0x198a14ec3cf0489))) (q (q (w 0x1f0205fc0c5017e 0xaac12142e987fe 0x39607286628557 0x2c508434581da) (w 0x23dc0fb86448017 0x854207882714e2 0x6ac3148385013e 0x25ec33283af030e)) (q (w 0x10cc0f685d10392 0x115c20e8a6f02a2 0x12420d5c879050a 0x10741a984330606) (w 0x24ac36341ed88ae 0x1e843088a710fba 0x92c123895f0a2e 0x1b3433283b3015e))))) (q (q (q (q (w 0x74c24981390da2 0x107422b844f105a 0x10c15781a30fb6 0x1b5c36a8879050a) (w 0x20bc3b382468497 0x1db4065810086d7 0x1b1c4f4866d07c6 0x113c1c4824b00ae)) (q (w 0x115c20e81a30fb6 0xbac3688879050a 0x19b405484be8197 0x15c36389e9123e) (w 0x32c21981ed09ce 0x25ec22b841d05d6 0x1b440d58879050a 0xd9c27f84908153))) (q (q (w 0x115c20e83530866 0x25ea065c1ab12f6 0xc8c36341ab89fe 0x145c30887dd1256) (w 0x6ac36a82af048e 0x55c0d1844f0926 0x1b143fb80cb0272 0x107436886d70152)) (q (w 0x10c366866508ae 0x21e2054c879050a 0x6ae05480cb850e 0xd4c128824d021d) (w 0x92e2e8849106ce 0x944126802f021d 0x115c20e84310866 0x281c55b42eb90f2)))) (q (q (q (w 0x7240c883af0956 0x115c20e82eb0496 0x6ac32288790152 0x2a446886448153) (w 0x2a64bd84ff0356 0x2a520d5c23b0fa1 0x2a4125c3d507a6 0x10cc0af89b88153)) (q (w 0xcfc3da84910616 0x11340e4818d104e 0x63620e8191089e 0x86c175c053024d) (w 0xe244168ad91422 0xe0622b84848647 0xe6612180b10a8d 0x26e21deca9714d5))) (q (q (w 0x18041de43d98922 0xa0c0c289c91376 0x5921eec457083a 0xc0cc426d84da) (w 0x1ed40f98161067e 0x115c20e894b06a6 0x20bc0b6860a8333 0xdaa1f1c043044e)) (q (w 0x10c3798a3f055e 0xabc05c836a87cf 0xf9c1f1812c86d7 0x7cc0b08035025a) (w 0x252c23983530272 0xdac34b43e38022 0x11cc021812d07c6 0x7cc0b080350272)))))) (q (q (q (q (q (w 0xd61a980111296 0xdae27f83d310e9 0x7cc0b084870012 0xc841a980111296) (w 0x9b443c4035806a 0x1144226821507a6 0xd622b841d006a 0x135a0f9c3070011)) (q (w 0x12fc4dc81cd09fe 0xb0c0f9830b06ce 0x25ec43c82690fca 0x113c07580350022) (w 0x107422b844d0642 0x20b41e4426d87a6 0x115c20e89b90392 0x72441643078022))) (q (q (w 0xd9c27f83d9042a 0xf4c4bd8165060e 0x107401a80eb04da 0xd6054801108ae) (w 0xebc1f28269097d 0xf640b2c1c9039a 0x115c43c841d09fe 0x9b61b3897b0022)) (q (w 0x13fc13681651371 0x115c43c897b083a 0x440cc41658022 0xf640e6812e84db) (w 0x9a4413833f0692 0x594227844d031e 0x25ec43c84ff04da 0x4be0088457083a)))) (q (q (q (w 0x596138826f024d 0xf640e684d7097e 0xcfc1a4838b070e 0x63c22680111422) (w 0x4bc20e8457089e 0xf940b2895e84d3 0xe341c783d9039a 0x114410a818b067e)) (q (w 0x5960088457083a 0x7244dc836707b1 0x10740cc8165105a 0xd4134801108ae) (w 0x2aec19a41658152 0x11b429d858b053e 0x43a0c5c69900ca 0xa9433d864b13fe))) (q (q (w 0x1ba4177802f0316 0x1e0c55882468317 0xc40d0853b0c96 0xd4c5158139135e) (w 0x1ba405c80650316 0x1c0c34c822707aa 0x4bc0b2805709fe 0x10c22b841d006a)) (q (w 0x2a41ee80a90022 0x19e41e083bc8063 0xa0c13a827b097a 0xd622d898b030a) (w 0x9c034810b0c3d 0x384089814f05da 0xa0c25e89a901ce 0x116c01a813503d6))))) (q (q (q (q (w 0x86441686790153 0x1232089c45b006a 0x44c4f281bd008a 0x12f44d48185026a) (w 0xd410c882d0cf2 0x3f201ac28308b6 0xa0c09a80a913ca 0x275c029845b030a)) (q (w 0x61401a8787089e 0x92c01ac45b0506 0x1b243f884208153 0x3f417186c481fb) (w 0x184430585170b9e 0x1b5423a82af105e 0xa1402184c909fe 0x1b2436880a91336))) (q (q (w 0xd6018845b006a 0xa9417789131081 0x191406388eb0772 0x2a61ea86c908ea) (w 0xc43688035050e 0x230c127867a81fb 0x1b1c27f823f053a 0xc401a85d7050e)) (q (w 0x28ba07ec0fd0daa 0xf4c20c887510c6 0x216a089c6290d8e 0x53e517812f873a) (w 0x104c3f583930b19 0x53c42c83fd0622 0x13fc36a847502ce 0x1fc41e986290226)))) (q (q (q (w 0x1b2436880350d26 0x1b1c07e86c50062 0x53e11e82868227 0x3f436283a10225) (w 0xbdc366817c81fb 0xe541cb86930d92 0x5964ef8a948227 0xeac01881130daa)) (q (w 0x5961d581648227 0x59436a847506fd 0x1a4c01886c90226 0x44e07e86d1006a) (w 0x1b444b080a90085 0x155c36a80350d26 0x1b2407e81130d8a 0xac42a640a98062))) (q (q (w 0x44e157879a81fb 0x1f4a0b2c4750172 0xabc42086110a2e 0x59434b83d51052) (w 0x130c443417d92c2 0x1f8c13d812b097a 0x106c56f82c90c62 0x1db4336818f0682)) (q (w 0x2bc1b0836907aa 0x1d7c4b183b3061a 0x61615783d5044e 0x45e1a28117078d) (w 0x45c20180eb0b2d 0x61437583a10df6 0xf4c10541178c62 0x1a6c0c286eb022e))))))) (q (q (q (q (q (q (w 0x2a401a803102fa 0x26fc0638518822f 0x5f6118828107aa 0x95409c82a51099) (w 0x61611882811006 0x6140c5c95b0531 0x1a5c140869b0462 0x1b9430a417d82fa)) (q (w 0xb2439385750f76 0x22cc152880510d6 0x200c12a86230272 0x62c14081350462) (w 0x10c140823102fa 0xd40548031022e 0x8c4140895a822f 0x3240f7880282fb))) (q (q (w 0xf5448a817d0cda 0x192c1d080a082fb 0xf2c22482f0830b 0xf4c1da840301d6) (w 0x45c140817d030a 0x19320bec0a90062 0xd4018864112c2 0x45e0be8043022e)) (q (w 0xf4c0bec6830c59 0x13fc57b80b90dd2 0x1bea0c2c0570086 0x15c27f818503a2) (w 0x106c1ce8a38830b 0xf4c1b586250832 0xc427f8185014e 0x61608b812d006a)))) (q (q (q (w 0x22dc098c1310c91 0xc40c2828113be 0x4b427f80a9006a 0x1d1c3744185822e) (w 0x180a0c5c0a70df6 0x72c34c86fb13b6 0x175c34080af0086 0x13fc0c283d5047e)) (q (w 0x2a40188117025a 0x72c3794117806a 0x1c4402b87030e8e 0x1d1c02141858086) (w 0x63e37986a30e22 0x26c04f807f00d5 0x258c186836106d2 0x87430a83d50762))) (q (q (w 0x1c440a0853b1442 0x18ac021818f0d46 0x10c0c2812d055e 0x198a0a0c6a30e22) (w 0x201440a877d12b6 0x8c409a86531272 0xc408b81410502 0x1ba2018c0a9006a)) (q (w 0x1d1c38b40358142 0x201408740a18d52 0x45e1d087088153 0x2820a0c2271401) (w 0x2620c2c195083e 0xd8c1a981610052 0xf644dc81d706ce 0x20b40e4820f0436))))) (q (q (q (q (w 0x107422b81a70472 0x97426c81850e2e 0x65411e83ab0062 0x236c00281aa8053) (w 0x129c4dc84871596 0x1620e81c903a6 0x12ac498833f15a1 0x69c002841d105a)) (q (w 0xeac018825d08ae 0x654014873f0142 0x13fc2644005847a 0x23dc2018a668053) (w 0x1c5c32c841d035a 0xf4c014812d02ca 0x8f408b83ab0d1e 0x1ce400286a908b6))) (q (q (w 0xe5c2e680dc800b 0x1b7423a837f072a 0x26a04cc7310e2e 0x11cc31d894b005e) (w 0x12d4259821b0726 0x124c4da85f3105a 0x69c0b6823902ce 0x97439f809908ae)) (q (w 0x167435482270756 0x10c01883d30e72 0x106a04cc117000a 0x13cc239837f0726) (w 0x25ec38b8659057e 0x1674354809909fe 0x10c08b83d30e72 0x8fc37c4005800a)))) (q (q (q (w 0x1437c89a3000a 0x25840e5873e8133 0x59c1fe82c30e2e 0xf5439c868f14e2) (w 0x1437c80990086 0x1c5c2eb842c8143 0x1c240658117832a 0xc412e81950142)) (q (w 0x1437c83d50e72 0x5ea050c0990086 0xb3c031805d0752 0x36c29980f304c6) (w 0x1d3c29287d50e12 0xabc12185530ab6 0x1aa422d88230e7e 0x1a3c21d80af0142))) (q (q (w 0x26402180050df2 0x1be41ea83b30062 0xf441d84099800a 0x2643af86f88143) (w 0xc140044005800a 0x107406a83808013 0xb444c7409988b6 0x25ec2f682868197)) (q (w 0x97427f823f0aae 0x129206ac3d50062 0x16820bdc2d1059e 0x89c1688543093a) (w 0x7242558190830b 0x87c15c8482831f 0x165425185e50382 0x13e41ed835d06f2)))))) (q (q (q (q (q (w 0x27320ccc4df0ee2 0x239c0cc41a7942a 0x3fc308861d09c2 0xcac1a940ff855e) (w 0x6ae0fe82e68333 0x1c020d6c2f70d2d 0x9440f641bd920a 0x1541d781c90766)) (q (w 0x4d448a841d0542 0x15622b802910f2 0x29dc4c083830825 0x115c1508055042a) (w 0x15609a8915083a 0x6f628282a90379 0x193445a8841044e 0xb4432886530c82))) (q (q (w 0x15a43fe8751118a 0xb4430e86170af6 0x4b41f987710383 0x104c018800501aa) (w 0x10c468859d00aa 0x1dfc40d86ce83a3 0x1441c986410c96 0x140e0877107e6)) (q (w 0xc01880d5025a 0xee40578777026a 0xc46881d10f16 0x146021859d00aa) (w 0x245402888d30cc5 0x89c46540518086 0x3e007842a80ab 0x36c2b389890009)))) (q (q (q (w 0x5bc50440d58062 0xea400041c1944e 0xc411381c10003 0x23cc40989048383) (w 0x70623a82270382 0x504130839502f5 0x17d450282b10d9e 0x1d44569874f0b1e)) (q (w 0x1dfc290851f0a46 0xc406d843b0382 0x149406a414188ea 0x617d800081ab) (w 0x40b7819b0009 0x36c0a080d50efe 0x637586ef0062 0xeec057880b0261))) (q (q (w 0x50406a877e8283 0x3563798001025a 0x10c2ce80510742 0x1bea0a0c4570062) (w 0x4c007417b8662 0x6143a880dc801f 0xdfc234849b072e 0xbdc16884750a86)) (q (w 0x1c3c0964013844e 0x3a009c0310026 0x37643188750832 0x34419a8ab30b25) (w 0xff442c83c70622 0x4bc494418580ca 0x4c31a81850f52 0x4e018800505ee))))) (q (q (q (q (w 0x4be2008b010c61 0x30c0c2c4470211 0x22742be80930006 0x18c409a864d0806) (w 0x4e0bd8013025e 0xc06180730309 0x1924201889d0afa 0x4c3168167026a)) (q (w 0x24e22b817b0027 0x24a097c4750d11 0x24e02180510282 0x162c1ca801f0665) (w 0x1d943b8401f8be2 0xfac5758617003e 0x11d4002812f07d2 0xc378812d0283))) (q (q (w 0x19043128403113a 0x1a7c09a80310776 0x1440d686a30d2e 0x167422b80930d36) (w 0x24c34b804b0086 0x12e021859d00a2 0x10740c6865b0365 0xfcc2be862c8127)) (q (w 0x1ba4000880f0126 0x29c018825d0de6 0x14401481e30b3a 0x60258043000a) (w 0x5b4249861912f1 0x89c018825d031a 0x61d0800082db 0x40bd816d0e05)))) (q (q (q (w 0xa42ce8051014e 0x60258043000a 0x29e0af81f306a5 0xa4c26b81d30321) (w 0x6cc11a834312be 0x97411c841d0cc6 0x63c248416d8062 0x57c05384330686)) (q (w 0x10740b3898502da 0x29e2ce803104ba 0x167432083bb0025 0x424039839e8027) (w 0xda0afc003088e 0xd94036810f049a 0x104c0af857d06c2 0x59c20180130532))) (q (q (w 0xc05384cf0b3a 0x4c2018a868027 0x409a892701d2 0x1dbc02180510096) (w 0x12c26484ff0002 0x4e1bc87648003 0xde22b841d0331 0x9244af82930471)) (q (w 0xa140498343006e 0x12e018825d08ae 0x1f0c243824d09e5 0x129c2688a6c80a3) (w 0xd4c12688c709de 0x12c45180510616 0xc412e819d0006 0xa1422b8591083a))))))))) (q (q (q (q (q (q (q (q (w 0x10c00084c5108e 0x8e4191818c8097 0x253c27f840d0132 0x10c018825d0096) (w 0x41e984570002 0x14622d878c8097 0x1c0a036c3d30001 0xe8437f82f70282)) (q (w 0x14434c40938062 0x4b427f83a1007a 0x12c10580430126 0x65406a405180da) (w 0x24e01886e90086 0x23a45028a8f034d 0x15943a487510bea 0xfdc1fa82610ac2))) (q (q (w 0x4b4168880f08ea 0x1e3427f86f3000a 0x36c049869708b6 0x14437786e90dd6) (w 0x10c018804b00da 0x4ba000c00107aa 0xb2455e404b85ee 0x1ab2028c25f04c6)) (q (w 0x18bc2778acf1622 0x4c40e78617055a 0x1ba417b818b0ce2 0xb4411e80570df6) (w 0x62c22d87a502d2 0x8f402b84ff07aa 0x73a036c0310002 0x13fc1ea86e905ee)))) (q (q (q (w 0x411e80570df6 0x1b6002806d0ac2 0x85414a800b0475 0x29b426884ef12be) (w 0xc412e8847071a 0x1b427f8457083a 0x4a2005c001047a 0x14c4f8804f15b2)) (q (w 0x134405582151422 0x1074018825d14da 0x411e806d08ae 0x27b4028404f8016) (w 0x142029c38b0712 0x1f6c2268169071e 0x1d342a9874f00a6 0x97405584ef054a))) (q (q (w 0x1ba422b841d0062 0x146000823d00ae 0x129c2278181050d 0x13c02884d303b2) (w 0x19c4018825d0016 0x107427f8a4b129e 0x8f402b806d08ae 0x185c156400b8002)) (q (w 0x68c152851505a2 0xdc4dc84f309d6 0x292c002800b090e 0x2e422b841d0062) (w 0x411e80570dd2 0xf5403684ff129e 0xbcc2cc400b87a6 0x6fc266404f8a12))))) (q (q (q (q (w 0x8f4018825d0992 0x2e27f800b0002 0x22742a983f311c5 0x29c2028c0170ce6) (w 0x15e2018053826a 0x120402880d70aa1 0x18444c488c503fe 0x1c4407f874f0eb2)) (q (w 0x2b844c785530a2e 0x4d421d80b90e9a 0x2aca028c2d1055e 0x23a4036c61101de) (w 0xb4402886f3131e 0x2c0968031055e 0x14600283d30002 0x142049c2af0195))) (q (q (w 0x18440f0405180ae 0x1e0c28b80e30ae6 0xabc3a683eb07d2 0x249c331409985a2) (w 0x115c1e9841d130a 0x5a44c68610814f 0xac2398a9909be 0x55c1a980370866)) (q (w 0x2c01882af014e 0x115c002841d0002 0x1441e98879050e 0x8f4018825d025a) (w 0x1201bc00b0002 0x1c1c37f87ef0132 0x107c00080310016 0x1c0a028c0370dd2)))) (q (q (q (w 0x1ba402886fb02ca 0x2c01b87070002 0x2104036898e80a3 0xabc018800505a2) (w 0x2c38387030002 0x2c451d406d806e 0xb44249898f09f2 0x1401c89f1032a)) (q (w 0x1cac43c85c7050e 0x1b437d841d08ae 0x1441ea876d0e06 0xc411e825d055e) (w 0x2c01b87070c96 0xea408140378002 0x152445c8563027e 0x36c3a7826302d6))) (q (q (w 0x2b1c25787ac8073 0x36c15788cb132e 0x1401b80310002 0x4b2028c00b025a) (w 0x79426f400b8016 0x144392406d8566 0xe62118038814f 0x128c417835d09c1)) (q (w 0xfd41fb82010ea2 0x265c4078ac70ac2 0x10ec06d82af1196 0x29c02880310002) (w 0x601b800b000a 0x2102002c2850085 0x5143a5400b8eb6 0x4f2018c22508f2)))))) (q (q (q (q (q (w 0x1e9c08740378596 0xac42b809f0106 0x219a028c0730066 0x18743aa40a787e6) (w 0x32e1a18af28157 0x35623a847b0039 0x38e17f81470d09 0x3ca07fc6e70085)) (q (w 0x2da081c063016a 0x204205bc17502ee 0x1dc41b80950092 0x31446c4129851e) (w 0x4f618b803e825f 0x10a0a0c9530085 0x207c0214147818e 0x5b611a804282cf))) (q (q (w 0x28e20c2c8150085 0x62e20187e50afa 0xb72054c0c70151 0x1bd2063c3d7143e) (w 0xe740a4418d89fe 0x1bb400083d68293 0x1ba437983f308de 0x63420b84030df2)) (q (w 0x102c03d8148831f 0x63420d407b831e 0x52603d83ff0292 0x1ec0a4818d0829) (w 0x52630884e080f7 0x10a0a6c14d0085 0x95c021418d84a6 0x5660ac8042831f)))) (q (q (q (w 0x10a0c8c7410085 0x96402141998502 0x67612d80428337 0x10a067c23d019d) (w 0x2f402140c38186 0x3060608042817b 0x10a0d1c24f0085 0x54c02140c98192)) (q (w 0x69e118804282a7 0x10a0d6c2330085 0x55402141b3856a 0x56e0ad804282ab) (w 0x5820dfc23d0519 0xafc0214161847a 0x74615e80428383 0x10a0e9c7f90085))) (q (q (w 0x1f2402141d7903a 0x7b63e7804283cb 0x10a0f7c8050085 0x215402141f39006) (w 0x7fe43e804283fb 0x10a105c7b90085 0x226c02142199142 0x8c64458042843f)) (q (w 0x10a119c88f0085 0x2304021423591a2 0x8ee43080428473 0x10a123c8ef0085) (w 0x23d4021424991d6 0x93631080428497 0x10a127c37b0085 0x197c02142518f66))))) (q (q (q (q (w 0x9562df804284a7 0x10a12bc77d0085 0x10bc0214259948e 0x98e405804284b7) (w 0x10a134c8a30085 0xadc021426d8532 0x9c648d804284df 0x7da008c0110085)) (q (w 0x14f402141f7847a 0xa061788042847b 0x10a142c6f10085 0x2a4021426784ce) (w 0x1bd400086ec8087 0x16e06b805a8153 0x4e27c801309f5 0xa1e07380e10b8d))) (q (q (w 0x185c4628ae31281 0xbdc07181cf0ac2 0x15b40ba86ff0172 0xf5433740e385a2) (w 0xc407186e9039f 0x28c3838495083e 0x155c434814e81c7 0x1c14051870704ba)) (q (w 0xa5c19c414f8df6 0x14c44a0801b075a 0x17a4462880115e2 0x5dc2b485170b56) (w 0x187430b861902e2 0x29ec0fd875512b2 0x1ba405c81b10c96 0x1bfc07186fb029e)))) (q (q (q (w 0x1c1c16884950ce2 0x1c1c38284ff0146 0xf3c3bc401b8146 0x6c61198434829f) (w 0x143a07ec2a901f9 0x52a02fc70100be 0x52e23a847d0a5e 0x51615981450ccd)) (q (w 0xf320fdc0f70cc5 0xdda119c3c9081a 0x704124428d8276 0xb24541882e8527) (w 0x5a413c827b034e 0x11d424a82df087e 0x2e005875484f7 0x291214ac1710ad9))) (q (q (w 0x82c0e94037806e 0xa66022827c852f 0xf3c4be812f0c81 0x4be1e783b30806) (w 0x145c49586110fbd 0x17d44bb84b0853b 0xb4c4fd84df0c1a 0x1a8427c857f07ee)) (q (w 0xf5409786990f32 0x1a94000869d092a 0x18642ed8a90853f 0x1a64000869d053e) (w 0xa7e35186a5025e 0xa7c32082af0469 0xa7e35486a507aa 0xf5414f89670259))))))) (q (q (q (q (q (q (w 0x29c34e429f8d4a 0x4bc34c86a50002 0x2162053c6a3053e 0x104c51c80e91022) (w 0x1ea4201857d0316 0x1a64352862507a6 0x5e2097c43b08de 0x56c0eb418b8082)) (q (w 0x12cc0f382e6853f 0x4bc35141e7844a 0x4352412f8d52 0x4be097869d0543) (w 0xab603980c3021d 0xcb2158c3950961 0xace1e988590f1e 0x104c1ce839b1472))) (q (q (w 0xfcc35283d30c4a 0x1a5a097c12f0542 0x4bc34c80a70742 0x41a482b2814f) (w 0xa861478126825f 0x2de15388f9016d 0xace24a88df1349 0x24ca15ac47508e1)) (q (w 0x451942b7880a 0xe0c53c42b98c8e 0x17e02f854a857b 0xe84316807b0c91) (w 0xafe168870880f7 0x4e43aa82c510b9 0x29a425d818d0e06 0x1ec37482bf0e12)))) (q (q (q (w 0x400285571106 0x4e600285570a26 0x195215fc74906b5 0x4e4099813904a6) (w 0x4e427f81328273 0x94c149865484a7 0x155a09cc13909fe 0x19540988253800a)) (q (w 0x73a09cc1390382 0x15a405541cf89fe 0xb0e16880ab932e 0x1c7c39a82c58e7a) (w 0x1c220e7c1cf1202 0x1bf4071c70301c6 0x1bec382800109fe 0x38a0e7c139039e))) (q (q (w 0x4cc000888309fe 0x4e40e7851300f6 0xec433d824480f7 0x1c14000887a81c7) (w 0x14b444141cf8bae 0x73c099817b0002 0x2a920bdc07b014e 0x29a0e7c0ed0312)) (q (w 0x704098424584b2 0xb2e3a884dc84b3 0x56c14382d904ed 0x19c40d381d3030a) (w 0x1c0a0c2c2590332 0x74e00086fd0f2a 0x6642ab818508bd 0x61627f800103fa))))) (q (q (q (q (w 0x225c50e8975050d 0x20c0e48671082e 0xa6403541fd85b6 0x25c04d80510352) (w 0x1e41ce89e706da 0x7f41ff800f090e 0x19c453d808305b6 0x18bc32582b70002)) (q (w 0x14418741a989fe 0xe74239836d07aa 0x3c3a5807910c6 0x6a437d89db0196) (w 0x192c3848495056e 0x1bf427f81850c5e 0x1c0c05382270002 0x32e0e9870880a3))) (q (q (w 0x14602886c7014e 0x74416c418584a6 0x1b1c3aa8617057e 0x1bec0c286e900f6) (w 0x1bf433882c9151a 0x1438487030002 0x69414b407b80a2 0x19dc0d3827502fe)) (q (w 0x2a3409c417f800a 0x1ec0bf86c7000a 0x13e203dc67100a2 0x13fc03d41398ed2) (w 0x5e410181aa80f7 0x10fc46a86a10082 0x11b42b985d90c2e 0x155c37d86e90062)))) (q (q (q (w 0x6c3638283154e 0x1440ca86ff09fe 0x1bf43818709092a 0x106152807b0002) (w 0x272c56a8363126d 0x2abc15b84f3001e 0x1344269862f0c96 0x13fc3638aa714d2)) (q (w 0x1c2403d80410036 0x437e870300a2 0x554053401b8ce2 0x14648e88ce8083) (w 0x29a03dca65014d 0x53412a41558376 0x1bf20a6c2a5055e 0x1d64009417f8002))) (q (q (w 0x3fc274894c830b 0x439a41a5834e 0xf601e86fa8353 0x1cc0ff8111020d) (w 0x4461ce815e820f 0x20c06180250736 0x38407382090cc6 0x960d382db04ea)) (q (w 0x7bc33180c3020d 0x9409a80e101ce 0x5a43ba8634804b 0x4b416c82a504ea) (w 0x7b40ac80ff0c62 0x18cc00380c3043e 0x39c07080010bfa 0x69c01286370c76)))))) (q (q (q (q (q (w 0x93c1d0862e800f 0x51c05e862d0bfa 0x1c31b81e50186 0x229c5618094804b) (w 0x198c023804d0306 0x7bc0eb80bd0186 0x79456082790432 0x9400381a702ce)) (q (w 0x56412b86e2808f 0x1a1c16d82d903de 0x146c0c6404d8322 0x7bc12888dd106e) (w 0x29cc0c882db05b2 0x134001807f0636 0x1c01280470d0e 0xa9414f4003834e))) (q (q (w 0x194c13d8ac50c9a 0x29c09686590c9e 0x9e406681830aae 0xb2416c865503ca) (w 0x39c0d38895001a 0x1e07381910006 0xa941648ac50ca5 0x193c0d380ff034a)) (q (w 0x8640c9400d814e 0x32012c1a704f2 0x155c098400d8002 0x940068014808f) (w 0xf54324400d8002 0x11ac32683a114ca 0x4b400683170ca6 0x4327864b008e)))) (q (q (q (w 0x19343ba8652801b 0x4b44e48169029a 0xf4c14080250f9a 0x193c00680eb13be) (w 0x1954000863f0cb2 0xfe2001c003000e 0x66432a40078676 0x124063400d8006)) (q (w 0xa1403b84130256 0x50445f863714e6 0x7340e481990806 0x290a00ac003001a) (w 0x9631b8133028e 0x7240018199002a 0x282c13e4015801a 0x9b401280e70806))) (q (q (w 0x960e481a704c6 0x56c25c84611041 0x5401282a30022 0xc0cc827f0392) (w 0x121c2784011801a 0x22c0c4800f15ca 0x4cc0a3884310fe 0x5616c80e70382)) (q (w 0x5600a82930265 0x91c085802d03f5 0x960e0826d047a 0x5420181cf0fd1) (w 0x440d3802501ce 0x34001819904fe 0x1dc0844011826a 0xd3404680c3045e))))) (q (q (q (q (w 0x100c11c80eb01f6 0x3dc05e810a802b 0x4941358120804b 0xb6403e80428093) (w 0x239438b404d85b6 0x9f203ec73f0e72 0x257408c809b0412 0x1e44d9804d0086)) (q (w 0x69c20b8429001e 0x3415b8147026a 0xc0cc80110a02 0xffc03f80488087) (w 0x57c007866301f6 0x13b415b8043073a 0x664280800d028e 0x52021c0110006))) (q (q (w 0xffc346804900fe 0xf5a00ac19901f6 0x3c431839d1482 0xadc09a8199002a) (w 0x6640088501001a 0x66431b80430006 0x22bc27840038006 0x460758286801b)) (q (w 0x11a004c0c50011 0x119c260401593be 0x11e25082d68087 0x832024c00108c5) (w 0xabc28a404d810e 0x22e233814a810f 0x29a044c0890951 0x1174053408d845a)))) (q (q (q (w 0x2f622c80a68137 0x29a061c283014d 0x1a405340c78456 0x19e03380a680d3) (w 0x29a066c153014d 0x60405340e184fe 0x41e0c380a681ff 0x29a085c151014d)) (q (w 0x60c053411982ae 0x1600280a6824b 0x29a095c1b7014d 0x6e4053414b836a) (w 0x5360ca8192814f 0x5820a8c19502c5 0x6542304153832a 0x56e0ca845e82af))) (q (q (w 0x6fa035c19500d5 0x10421a4161832a 0x3c444683b682c7 0x3140af4167815e) (w 0x27c03f839d0cc6 0x27a04ac095070a 0x1d603a808d00d2 0x60639480010e31)) (q (w 0x1ba20c1c49f0879 0x1e432a41878806 0xf54181836d0313 0x8c1104191873a) (w 0xea428281a102e6 0x1e7403283170f76 0x1c7c452873c8327 0x17a40c941958e6a)))))))) (q (q (q (q (q (q (w 0x64c2f981948327 0x6442398735044e 0x1c1438f841f0756 0x18dc1ea83031186) (w 0x62431b419187aa 0x29cc31b418987aa 0x6540c4836c832b 0x6261a183d50606)) (q (w 0x720cac4970561 0x14442cc8583072a 0x76031805d14be 0x26841528147021d) (w 0xe540ccc3ef09ca 0x1ca41d5801d066e 0xeac0ca8198834b 0xea40d241998e52))) (q (q (w 0xc5c0cc85f30bd2 0x1b4c424803e8333 0x8407980d101b6 0x166429b8581035e) (w 0x740ca83350b2a 0x149c2f485f50752 0x1844302860b0c1a 0x1a1c39483ab0332)) (q (w 0x31c49b401d862e 0x18dc1d3801c8043 0x1744245873b0caa 0xd440c48473090e) (w 0x644382871f083e 0xc0c46183d50e6a 0x1cec47d8112803b 0x4040b18473090e)))) (q (q (q (w 0xd0c181833f017a 0x31452e403f883a 0xdb424581f71606 0x195431b839d00f2) (w 0x1c14480803f02c2 0x741ea83031186 0xb60168152818b 0x40621b836d03e2)) (q (w 0x147c3c182ab0071 0x7dc057877f0a42 0x1b4c32a8aa10202 0x1ca4480873b018a) (w 0x7401f841d0e0a 0x761ea83031186 0x741db81470ca9 0x1aa00ec30307aa))) (q (q (w 0xa841e54027804e 0xfe24a829c8073 0x1ae24a83571149 0x3161118a2d04bd) (w 0xd7c3508a130a99 0x1e4c2ee85ef0c36 0xfdc24a8a910062 0x128427c403188de)) (q (w 0x4fc144411385a6 0x2340fc406180c2 0x10ca09fc10b00ee 0xa020a9c4890216) (w 0x3b6070812501da 0x9820c4cae90679 0x1a404b419181a2 0x1714390407380e6))))) (q (q (q (q (w 0x1e4040800e812f 0x3a040c97f013a 0x20404ec39d0736 0x71c07a8290832b) (w 0x3d6114854f0a52 0x4fa095c1690255 0x210401b413f8912 0x7ac0a54037855e)) (q (w 0x6b40c6419984e6 0x1dc046809e834b 0x6ae23982ca813f 0x41c03380e9142d) (w 0x8c447b4107864e 0x6de136826e836b 0x1eaa0dcc1e9106d 0x644b841bb835a))) (q (q (w 0x19c03486628033 0x4a60948a1e80d3 0x5320dfc409045d 0x6fc007414d9152) (w 0x4d42438489117e 0x19f4016800c837f 0x13c408784b9005e 0x19c0928a16801b)) (q (w 0x19e05e8432805b 0x9da087c09b0995 0x4d416c81d9046e 0x736204844a838f) (w 0x5f61e984ff02f9 0x72a0e7c15b0051 0x4d453880a1039a 0x61c46640a182fa)))) (q (q (q (w 0xf4c1dd80a30d8a 0x15c05486f30df2 0x4fa050c0a1025a 0x4a4117413f8582) (w 0x154a094c135080e 0xe544fd417d830a 0x61624a82170c26 0xe541ba84651379)) (q (w 0x1d320c2c1850eca 0x1c9436882d102fa 0x274314417d855e 0xeec0be80a3025e) (w 0x24841e984030826 0x1b2c05c809282fb 0x4490817d0e3a 0x18ec09789248127))) (q (q (w 0x24c1e984030826 0x1edc09683e907d6 0x170417340938142 0xdcc35085950312) (w 0x15cc2c585d90c2e 0xd3a050c4950a2a 0x18dc37a834b117e 0x18da0e5c09302fb)) (q (w 0x3761e7850101ba 0x72e04981cb0dea 0x23dc13c81e90299 0x252452188bb0972) (w 0x8bc10982c100ee 0x1b4c31b80eb037e 0xeac21d879502ae 0x4d43a387130e6a)))))) (q (q (q (w 0x5740f482c6829b 0x112441084310c6e 0xa2c13c8233004e 0x122453d88bb001a) (w 0x3ac58182130582 0x4d420e840302c2 0x8444e3845482af 0x484093829b01f2)) (q (w 0x100c074807f064e 0xcc07b80ce8243 0x1e4080800d021a 0x9c511400d890e) (w 0x129c55b8a4311da 0x3c19080850722 0x18dc5398121001a 0x55c3698ae1054a))) (q (q (w 0x22fc0a6871f083a 0x58405c83ab0806 0x1d1c3898735044e 0x24c0e5800d826a) (w 0x23b43ae8662804f 0x214044803380e6 0x33c03a81d880e7 0x290c08680f701f2)) (w 0x3c03c80210f8a 0x4d445f8a7300e6 0xeac31b840300e7 0x1d604980270396))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,1499188),(2,136901613223976),(3,1576312102153994317),(4,8043753310768690602117),(5,38388006967746293205024828),(6,626472621212025612769086054441),(7,14631420108),(8,100615448461398),(9,115457101723622852707057726),(10,139104932528284),(12,102769615554113014088409093),(13,139104932773974),(14,125908645748941),(15,1873559574641500228),(16,936844939492425768),(18,103364630306868),(19,76472490897711957134450729),(20,139104932921560),(22,7305734894393895215144),(23,14228693133),(24,38387564214363326784397365),(25,5030587292070494330946820464754728),(26,9187505487084369928276),(27,517249969199435351318421823299412314857476),(28,8486502191785355755670),(30,1026938368556703785),(31,6267579042081445952145536282230837),(32,125905154768936),(33,33853944789819433645621292),(35,69825901027375),(36,8781690635959162945719),(37,563012082607030357),(38,932341339865022599),(39,262473817026211139638289022980),(40,1400676113659125801),(41,136904097587413),(42,4685981934469159133206),(43,16711868629),(45,1261038134985129991),(47,49183585923077543432724233529443106820),(48,2213848006016427524101),(51,8707903660214080274472),(52,80274080735272),(53,61147063979169079613377076153140248620),(54,1711537191580508205),(55,1860056472676393039),(57,42041865973799191482166376709981904936),(58,76473044561259441764933685),(61,1121522215793655848),(62,1603420021110849604),(64,65894131807251809006846087),(67,229256563433492),(69,309519165997400627436425879556),(70,97318390079528),(73,136903626825781),(74,64381793855538364893200520),(75,15436054630),(76,314474552821509701708244508725),(77,136904835899432),(78,14631444625),(79,7674624743720103247912),(80,172882219891467662214904072831226417086484),(81,4686036006804967055413),(82,155037179535383),(83,8560081975006121230376),(84,14227914836),(85,4685981958110806786103),(86,125908377247892),(89,2150190459326983540579384336490500),(91,4237604392511168497802850775393496257739939846),(93,563009333827960917),(94,128108608659496),(95,117108525670534),(96,117107988783156),(97,136901614297128),(98,122112945239815046927032358),(99,97318524297256),(100,117107988668468),(101,1121513960731238441),(102,90718635196456),(106,812186593374793230411278975046),(108,1612350795918204969),(110,138555109859541),(111,224853684822022),(112,101717106917416),(113,9445872501803837989052),(114,968374535333134468),(118,968374534258720808),(122,567609599366224611813841965900194596061202),(126,1842040974185308206),(127,127005338427432),(129,153935184838661),(131,1040449721154461736),(133,125905692565544),(135,1153058409173942312),(136,7711666850655426977925),(137,210015244574767),(138,108210298836752332747104294),(139,68916630598524944521797673),(140,125905155432488),(141,477432693429747788),(142,11073994836),(143,15827815377532200001548),(146,100616522227752),(148,69521315270119999340257425),(149,8560118009300697546791),(150,16913473660),(151,16711901399),(152,14363033756),(153,16644751572),(154,163),(155,9445872504553489498325),(156,4685981961960506916926),(158,124832438024648248009343016),(159,9335083920729994043432),(160,118211795460148),(162,563012082606710829),(163,117108525670452),(164,237502900961340),(165,6789194543930004275240),(167,1031444175865422030),(168,1026915284114505769),(169,9335097462319832473640),(170,8560118003803140194344),(172,828757449729155124),(173,128108541542441),(175,7711666876494554235013),(176,136351857418281),(177,8560320698773867495464),(178,563012082606972981),(179,180334201798677),(182,12013690932),(188,262460819745340580137078677510),(189,139103523487799),(190,1139547059596271700),(191,136903559790678),(192,876646),(193,1612358492499861574),(194,1416267480067650669642025676360051899263991849),(195,122609774280788),(196,34156065519223753127968817),(197,262464748901864310168371920935),(198,846777896962129972),(199,828760198978109492),(200,170434436251703),(201,127243242994126701935853609),(202,8043573135993176391815),(203,38388006967746293205286953),(204,3874408231249658874001166062125096),(205,846774597487591476),(206,846777896022474804),(209,103916265185332),(210,846779546632224820),(211,12282388532),(212,1892464),(213,229264080216156),(214,12550823988),(215,99143871148965503038455812),(216,70126147029240944149037108),(217,103916399468596),(218,574473397053855650222317936692),(219,69217939977457887135801396),(220,7674624748118955139214),(221,124259512311860),(222,49183971407716159712440243665362034706),(224,139100905775156),(227,828762948428464278),(229,968360237789249589),(231,9335174024063388155945),(234,115154353777909426801123369),(236,102266259734690),(238,1387137825576951828),(239,125359291662422),(240,1711543788650348589),(241,2064508),(242,828762946817654836),(243,13578244852260778000429),(247,851275997957562420),(249,1121496923536261172),(258,59243416400319521383055493),(259,180871139328008),(261,1139514621251829812),(265,999900284628361366),(266,1044962122311254214),(279,67103315912816914985099409),(282,118761551274036),(284,118208037281844),(285,1032498819066385770107799896116),(287,16711852180),(290,1031427681042202664),(292,1026937825646583860),(293,1139542110049198132),(294,1121500773101920308),(301,1139527816062410804),(307,1121523865061089332),(308,9335097462319832473652),(310,86321663098932),(312,8449568153646620778548),(326,10920963413135516311560),(327,15436669071),(330,572017632728244265),(334,6267579042081445970161584059154485),(339,102762605791365006471888902),(341,1387177408666705940),(342,846763051340308532),(345,115465624614849587759161447),(346,38388006967746293205213246),(347,17181565073),(348,119860593524838),(349,180325276237845),(350,1044962122311278799),(353,572019281995948087),(354,1116954836907778103),(362,15385156547615750807578),(364,105015642783906),(367,13245334270803194994789),(369,1387227446780592181),(372,16779010205),(373,999908531435061383),(378,15238487854838012633143),(380,180326148710470),(382,1878069770868924493),(389,116561924366468),(390,125358017388676),(396,208915598516293),(397,120407060562062),(398,56630687752199),(399,812187196989031196101783388166),(402,572025879401029680),(404,126458200178887),(406,126457663250566),(414,1837526928123871308),(419,1139547610292068540),(440,180326282944580),(441,1612468993418453060),(446,128452427041132916653998094),(460,93090977729386306016182278),(481,229254953082916),(495,477433793075593292),(503,3911128627875431432268),(546,38388006967746293205008432),(553,31133566489221897969254408),(565,4686036006804967432262),(567,572019281996005463),(568,38387564223370526039121982),(576,208915598712877),(583,463918595073040422),(584,138554371571884),(597,16040706222),(625,4612140932571850973225),(630,117110270566547),(638,1000371008844342418965220769836),(642,162730942472230),(643,216055242866692),(645,563000534983155732),(647,222652312633348),(651,3547445),(659,3547417),(661,3350811),(662,56630687752233),(665,3210012724991399206932),(666,3252519),(674,1860020734991491098),(677,1819512527466643500),(682,537330359618613449152261136518),(683,139104932765880),(684,4685981958108994789424),(692,3547447),(693,1769972933713313868),(701,3547457),(702,122060287877265),(703,14093884491596093415511),(704,3252549),(706,14462706768234515324934),(711,3481929),(714,1824016129241759820),(716,1783483732595425356),(717,3318111),(725,3416405),(726,3449173),(727,2924885),(730,3383639),(732,3449175),(736,1819524075560099884),(738,16980426854),(740,1711436583985127484),(749,3449191),(753,1261054626384470024),(755,4021867640762514702414),(756,3449161),(757,14056914439506230026321),(762,3481969),(771,1715933587817988144),(789,1878056573977665577),(814,1711436585461522509),(817,9798992004),(820,1603336998385688581),(821,1261054628465025046),(823,140752790946005),(831,238054401359927),(842,210560637919254),(848,210015244632123),(860,13577375657530682368048),(871,180325276221481),(878,125352781979717),(880,486444290462498884),(896,262460819782225059435908317188),(903,139104932790487),(909,1657386792527724585),(915,1441214007326769193),(917,1031443076219117701),(929,1771072098453525004296),(932,3416421),(934,169330495422517),(935,3383607),(936,3416445),(938,1720444884228038718),(940,3383679),(943,16711852228),(944,38388006967749042118557776),(945,77380587557302186171629781),(946,3911137635074820390988),(950,118761551274131),(952,210015244501047),(953,3137857),(954,38388006967746293205008422),(956,1031444175932530894),(957,32039854985043497118449708),(961,3416373),(965,125358352932996),(968,4649056940368151035980),(969,3383655),(970,572019281995685929),(971,4685981958109665935398),(972,1720444884228038750),(974,1477237308465381417),(975,68725651185684),(977,3121463),(978,170432825581606),(983,572008833883758630),(984,3911092592480805240836),(989,3449129),(990,1463728159052120140),(992,137453853434013),(994,1139514621251829917),(995,100615448461438),(997,572008833883758614),(1001,169333179719700),(1003,4685981958109129048112),(1006,208915598811181),(1007,1711436585461260333),(1011,180325276237865),(1015,68725651447861),(1016,1026920776303419446),(1022,3547433),(1027,229256563753020),(1030,180326685523973),(1031,69825297309751),(1041,139104932921557),(1043,117661570228358),(1047,208915598770229),(1048,1860047126156468231),(1049,117110606110867),(1050,8781695141208057888974),(1056,1711436585461653564),(1057,120409140994196),(1058,1711436585461653596),(1063,14228111447),(1064,14363033726),(1081,9298203974172413665476),(1087,9334836222201068494996),(1088,1860056472676524102),(1089,126458200227942),(1090,117655261208647),(1092,4612194984565083340848),(1097,1657394489444655145),(1099,67102135271651103778979985),(1102,999917878961782916),(1106,13577375657532561612848),(1114,1441220607819104301),(1118,136351858475049),(1119,139102919516317),(1122,170428463505427),(1125,571990141716267030),(1131,1477236208819634217),(1136,3137817),(1138,1603350194404761668),(1147,8560320698774942154901),(1148,208915598639163),(1152,139103723774005),(1153,122060287959187),(1154,1333121018260430853),(1158,216057591799814),(1163,1657386792661942317),(1174,314474552821487180410968842286),(1178,923341288241266833),(1183,7181353014),(1185,196820165517391),(1192,846783026873813153361980653572),(1194,227056533954630),(1195,4685981958110806933512),(1196,572017632728301606),(1200,563012082606710825),(1201,14497259653),(1202,1026939476592132293),(1203,139104932839640),(1204,118761148891286),(1211,14899937361),(1217,127008492937351),(1220,170432825581590),(1225,14698610896),(1226,14497210513),(1227,170432825843767),(1231,1657386792661942313),(1256,126452360929359),(1257,1571814550109012044),(1262,1035897189366685737),(1263,139104932782264),(1269,208915598762037),(1271,10920927384338698674184),(1273,1153057858948612181),(1274,1396172513494884393),(1276,999918978540380286),(1277,37783101318059662709833774),(1278,1477237308465479748),(1279,116561924366485),(1281,1387164214124453908),(1287,1477236208819552297),(1292,14610384314611744284750),(1294,999919526551462030),(1295,122060220711095),(1296,162730942472228),(1307,15680304481935450497072),(1322,1720444884227702831),(1323,8195039380925048233427537897537589),(1324,1720550988039290927),(1326,136351724003460),(1327,26642366473),(1329,1044962122310992038),(1337,136354073288849),(1338,16644825292),(1341,9445872502350774812829),(1342,999899184713875598),(1343,138554371514557),(1349,38388006967745190941876272),(1352,1612358493171146839),(1353,32039855025576994484183044),(1354,117661972742198),(1358,1135037410843009172),(1359,309517049787042102961060036652),(1361,140754133106773),(1364,4686036006804967432279),(1365,572019281995980887),(1366,1481746407194722384),(1372,38387564223370526038982704),(1378,4685981958109129048105),(1379,69826370789398),(1380,140754133057740),(1382,1878069771674361924),(1388,16040706239),(1390,572019280922140720),(1392,4685743240939995267092),(1397,1878069771674361941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752696 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x762019c4030065 0x3dc07c8069013e 0x1f140078079021a 0x29cc0198083010a) (w 0x18dc09a88bf020e 0x24c01380750067 0x27fc2248872804f 0x42403f832d04f2)) (q (w 0xc6c50f84b90976 0xadc1ce82e901f6 0x71c31b8a7300ee 0x100c07584170426) (w 0x1cd44b087130756 0x89c57086d30e76 0x2e40b087350a02 0x9c39d82af0396))) (q (q (w 0x2f447b40758126 0x42c25c81090252 0xba407d808d00ee 0x18dc3698a73045e) (w 0x105c0b287130132 0x72c1d587290806 0x140439a80750e76 0x1cf409a8093004e)) (q (w 0x9e04986550126 0x181a03ac4950271 0x1e623e87df03ba 0x20e1fe8401029d) (w 0x4ec3c182ab0ef5 0x2e433587430a42 0x136c121408580ca 0x148c3c185f50966)))) (q (q (q (w 0x287a044c0b90a42 0x4d40ec4093851e 0x33e09a81ee8133 0x82a07cc1350aa9) (w 0x4d416c4101826a 0x48609a8a7a8213 0x225a094c13510fd 0x4d444e4139826a)) (q (w 0x4d609a81988277 0x100c01980730c6d 0x19540be83ab0caa 0x1ce3f786f48067) (w 0x9c1d980af0a15 0x1ca057c3cf055e 0x9c019873b01ba 0x5f4006873c8067))) (q (q (w 0x1ca006c0330caa 0x3439d8027015e 0x3ac0498126801b 0x24e1e9800c8067) (w 0xbdc1d685af11c9 0x37604d84c8815f 0x49e049870f0019 0x211424a85eb0ec1)) (q (w 0x15c006414d88ea 0x1c2c02586ec829f 0x1c5c05c80ae82af 0x1fbc37640af8df2) (w 0x5863f786f882bb 0x5f605187ef0d89 0x1ec061815d02c2 0x1d6415941998002))))) (q (q (q (q (w 0x2bc27086050f26 0x40cc8157055e 0x49c0498027025a 0x1bca049c14f001a) (w 0x9c04980af8fde 0x53c0068127025a 0x55e061807a8127 0xca029c08300a5)) (q (w 0xabc56282c9030e 0x1fbc1dd815d02fa 0x4b405781610002 0x340498027024e) (w 0xbac413400d829e 0x85456c84ab0436 0x2202013c2bd106a 0x2ab417c4033862e))) (q (q (w 0x222041c35d06aa 0xfac3358085093a 0x274c1f6408587d2 0x11bc04183db07ee) (w 0x1c141d08729062e 0x1cec480871f092a 0x22639e800d0e0a 0xfcc1ed89f307dd)) (q (w 0x125418b846f0106 0x3438287290e3e 0x124c18880488107 0x9c05e84b10666) (w 0x1b4c53982e90972 0x17d44cb86cf0c6e 0x183456485690bd2 0x20bc32a86110c16)))) (q (q (q (w 0xd441ae835906aa 0x1ca41f983db07de 0x1cf426c85010e6a 0x252024c00d0e0a) (w 0x1a450e8091011e 0x1b3c31b82c914e6 0x2b243ac85e909f6 0x18143058a7509da)) (q (w 0xd641aa882f0caa 0x203c369835106ba 0x12408d800d0e0a 0x140404187290dea) (w 0x1cd439e808909b2 0x3426c85011546 0xe62024c7350112 0xdf41df803b0fce))) (q (q (w 0x343828313072a 0x16e42f487dd1082 0x185c30c861b0ea2 0x126c1fb829d09ee) (w 0x1ca404482af0092 0x34382873d0e6a 0xc2408c82048077 0x1a40738a5d017e)) (q (w 0x4fc09c404989da 0xfcc31b86550092 0x11bc09982c30da6 0x1cec480871f0e6a) (w 0x12639e800d0e0a 0x229414689550a71 0x89c0c985f300d6 0xc5c24a83a100ca)))))) (q (q (q (q (q (w 0x240438f846f07ee 0x12400687050e76 0x126389873d0e6a 0x89c4cf81930be5) (w 0x1ca4018804880d7 0x1c1439d89010e3e 0x2aac39e8735001a 0x1cd439d89010e3e)) (q (w 0xc600687050e7a 0xaac0c489fb1111 0x1ca420b839302ce 0x17a428b84d90a02) (w 0x1cc3ac8a590c16 0x18442bd860500de 0x1c14157873509c2 0x252024c73d001a))) (q (q (w 0x1c4c10e811f00e2 0x12e401380bd1112 0x105c034809d0f82 0x1364280865509da) (w 0x1cc2b489970da6 0x138430886370c1e 0x1cf40068705055e 0x1c6c39a839708f6)) (q (w 0x1cd4024847b072e 0xabc270860d0bea 0x2d45018712804f 0x25442ca84fd003a) (w 0x29cc1a882cd0836 0xfcc1ff8a7509f6 0x13642808729004e 0x1cc3ac85b50a2e)))) (q (q (q (w 0x184431b860500de 0x1c14157873509c2 0x1c141d3873d001a 0x2a4438f401d801a) (w 0x18143c98735003a 0xc4157803b09c2 0x7600687050e7a 0xbe2013c41d00cd)) (q (w 0x24343cf80870b16 0xe9c1fd87910b86 0x3d2018c317063a 0x1e0c3a880b100da) (w 0x2b1c2b085330402 0x36c4cb82d11196 0x179c26f403b855e 0x17242ca404989c2))) (q (q (w 0x183430d8a570cba 0x13e2033c2af0aee 0xd2036c2e70ee6 0x13fc061810f0aae) (w 0x192c161865880df 0x30c32280010c9e 0x560968653002a 0x56c3b1809d0835)) (q (w 0xf5427f861f0052 0x4b409880150002 0x196200ac01d001a 0x1c6000864f0146) (w 0x55c326846b0cb1 0x1ce1ea80010c9e 0xc5c03980710c89 0x4327800d0c96))))) (q (q (q (q (w 0xfc3a64071803a 0x193c15786510cb2 0x192c03886490002 0x194c00a801d001a) (w 0x2b742bf8048807f 0x64c30586190cb2 0x193c32982270ca2 0x258415783ab0002)) (q (w 0x54006864b0ca6 0x19a038c01d007e 0x2b741fa89fb146e 0x11bc56282d3059a) (w 0x193c32c8227055e 0x192432986510002 0x192c00a803f00e2 0x1c1a00ac01d001a))) (q (q (w 0x16040d7401b8036 0x16242cc810313de 0xfd41cb851f0a72 0x11bc56e895712aa) (w 0xfe0328317092a 0xf5427f80dd0cdd 0xf5427f813680cf 0x19c000882302b6)) (q (w 0x2142033c01d025a 0x1bcc03786c50586 0x19c09680010b8a 0x3400e801b0742) (w 0xfcc09c862c80df 0x1bbc01f846f01a2 0x4840e48851044e 0x17142968a95006a)))) (q (q (q (w 0x4b427f80150002 0x6c1d080670de6 0xfe037800d003a 0x12c406a83190f79) (w 0xfd418b849513fa 0x1624302846f07ee 0x181402440678bde 0xce1fa83f70066)) (q (w 0x154c2c482bb0fa5 0xc41ca849712aa 0xc02018c3170146 0xcd42c18145072e) (w 0x3c406f8037066e 0x98408187d30482 0x149c28b87510b1e 0x16f42db85bb0ad2))) (q (q (w 0xabc06d831d077e 0x28c3844037862e 0x74000800d0dfa 0x1e8c024406f807e) (w 0x203c1fa83f7132e 0xabc00087190e46 0x28c398803080e3 0x1812018c3ab00e2)) (q (w 0x1ce23489eb12aa 0xc5c0398031006d 0x7403783ab00e2 0xb340c54031807e) (w 0x11ac005877505a6 0x55c37d8709028a 0x3437f86fd0d8e 0x2e157801d0002))))))) (q (q (q (q (q (q (w 0x2104308851705c5 0x436581570e16 0x5e201bc2af07aa 0x110c08986a1122e) (w 0x1e4c3ac88310bea 0xc5c02480670c1a 0x11bc1fb83f5092a 0x1c340ab86cc80cf)) (q (w 0xfcc209839300ce 0x19e18b846f08d6 0x1c636b81570e2d 0xe4c37082ef0ebd) (w 0x1f1c016863a80e7 0x101419480090cc6 0x1db4000800d1326 0x104c00e86d707aa))) (q (q (w 0x1c423a831700e6 0xabc005803700ce 0xf5401880150756 0x2772018c03f003a) (w 0x89c03780db1196 0x7401f8001055e 0xffc3bc40378062 0x48c07d877880cf)) (q (w 0xb24008896900ce 0x1bec39582af158a 0x1bf4363870912c2 0x400a83d5001a) (w 0xc401f8037003a 0x1fc18d877880cf 0x18cc039c99500e3 0x1c2c395866301ce)))) (q (q (q (w 0x541ea876d0d96 0x258401b801d0002 0x1aa041c031007e 0x11bc1f984130726) (w 0x1c4331406b892a 0x18ec39589950f8e 0xeac4b0806b022e 0x1db41d5806b0dae)) (q (w 0x19c041896107aa 0xc400a803f006e 0xfd401d4031803a 0xde3928739101e) (w 0xf542be89650ebd 0x198c073802c8077 0xca401d83ff0012 0x1b440ab8635132a))) (q (q (w 0x41ea876d006e 0x54018800d0e06 0x18d2004c03f003a 0x14b436880e700e6) (w 0x198a016c7110e3a 0xb6388802d0e56 0xea41d38183009d 0x17640b9879d101a)) (q (w 0xb431584530b16 0xf543b680650e72 0xabc000871d0e4a 0x5401f88850012) (w 0x1c0c00e80010e3a 0xcda004c00d0062 0x145c03c402d840e 0x1e5c22185c10bc2))))) (q (q (q (q (w 0x4640aa8169092a 0x27c28781390022 0xb402c805d00c6 0x3ca008c395062a) (w 0x1d9452f879911c2 0xfac05c80111432 0x461d287ef07d2 0x7d421c82ef0141)) (q (w 0x27c03480f7021a 0x4e40ed810b00ee 0x1044384801101a2 0x2c061810f081a) (w 0x18bc04d806f0d8e 0x1fbc37d83eb07d2 0xfc157801502ca 0x7400086fd0dfe))) (q (q (w 0x3400486e90172 0x1be4019846e8017 0x7400086ed0dde 0x2c01f82af0012) (w 0x612005c00b0742 0xb4c16683eb07d2 0x1ba43eb80b90a16 0x2400686ff0dfa)) (q (w 0x2c113803f055e 0x212008c01d0002 0xfac1f480611526 0x1bb40ae80b915ba) (w 0x182c02440158e32 0x11bc56e819307ea 0x4400a83a10dde 0x258411382af0012)))) (q (q (q (w 0x74000800b007e 0x2c00687088017 0x2e004800b109e 0x24008c3a10de5) (w 0x26005800d0e06 0x18741f583e90025 0x210c49a800e8017 0x26400481ba801b)) (q (w 0x560048234801f 0x1ea00ec0090005 0x1952016c009000a 0x14c00480318282) (w 0x40452e82128067 0x69c070824504e2 0x11bc16183f30da6 0xde00487350e3e))) (q (q (w 0x3409480690099 0x70400a883301f2 0x18dc32a81470012 0x107405e816304d2) (w 0x1cec0198705006e 0x1952006c73d0012 0x1cec00e88bd04b6 0xd1a006c009001a)) (q (w 0x2411f85570346 0x24002810e806f 0x3401b81e28077 0x9c53f8434801b) (w 0x10400684d9017a 0x27420940378012 0x5b4060818e807f 0x9c01b8a9c8093)))))) (q (q (q (q (q (w 0x10400684d9083a 0x1c12013c009028e 0x122018c0090062 0xb1438f40378012) (w 0xc439a8655004e 0x29cc1528842804f 0x1404564863700aa 0x1cd40a380db09b2)) (q (w 0x51c056873d0012 0x240138031001a 0xc369400d8caa 0xb4001c009001a) (w 0xcc36380cb001b 0x9e00183d50006 0x32018c0090281 0x193a006c00307aa))) (q (q (w 0xc000852d046a 0x9c00183d50012 0x1ac36b4033801a 0xcc36586d107aa) (w 0x41d5841f001a 0xe00e80270006 0x97a006c1ab0865 0x692006c00d0ac2)) (q (w 0x672013c0090366 0x16c1534033836a 0x52430585270b5a 0xc019404989c2) (w 0x104002809b0012 0xe8400d40338012 0x13e004818c809b 0x562029c009031d)))) (q (q (q (w 0x240cd40558012 0x16e004819c80b3 0x30202ec009028d 0x240d140618012) (w 0x19e00480c880c7 0x6b2035c009034d 0x240e0406f8012 0x1ce00481e480e3)) (q (w 0x7ca03bc009019d 0x2411c40798012 0x20e004823a80f7 0x92a042c0090491) (w 0x2412640878012 0x23e00482668113 0x9b2048c00904b5 0x2415640938012))) (q (q (w 0x22e004808a812b 0x58a04fc0090361 0x2400240a18012 0x1060048040800b) (w 0x92051c0090199 0x2407040258012 0x2be00480ec815b 0xb9a004c009036d)) (q (w 0x18742bd8569018a 0x165419e80fd0026 0xb440b884a1093e 0x27d2058c3eb07d2) (w 0x166c00340b585a2 0x78426e854b0086 0x15c430e88f90ee2 0x15843a785690ea2))))) (q (q (q (q (w 0x10e29686e8800f 0x1cd405cc3d30059 0x12840588006817f 0x1cdc14a80b513a2) (w 0x100c39a83d312ce 0x1c9420f843b017e 0xb441dd80030de6 0x16c4c18092800f)) (q (w 0x1c0d4871c80b7 0xc00840078e72 0x1e36880070e06 0x1c7a058c00513bd) (w 0x2e416880070eaa 0x2fe03f8a7c816b 0x6440348663032a 0x1c445f807b012a))) (q (q (w 0x15a431b86550806 0x1cec16880b50c3a 0x2944c440b58172 0xcf415482d50a56) (w 0x176c4a140a58ef6 0xfa405b40c18c32 0x79c32e80c1014a 0x15a42d587510bea)) (q (w 0x186c0ba81770af6 0x1d544ac861d0c2e 0x1c24a872905a2 0x1c7c05a80030dea) (w 0x1bc02c40b58172 0x3c15c40598132 0x1134227832101fe 0x3fc02c400f8876)))) (q (q (q (w 0x83c0534059810e 0x54c007805914c6 0xac47b80b90e76 0x10421983670616) (w 0x107405e80a10006 0x15a4005400f816a 0x1ca416887a5001a 0x72453181690dea)) (q (w 0xd9c00784d90922 0x107405e84330142 0xc02080b9016a 0x1e5404b400b8776) (w 0x22006c00b000e 0x2620180071306 0x3e3ac82d114a9 0x2c45e80710011))) (q (q (w 0x40f186550002 0xe5435c4009801a 0xae06985e2801b 0x1663a8865d07bd) (w 0x8c0b78587063d 0x684282805f01fa 0x14ec2c58727116a 0x1dc424d80590ae6)) (q (w 0x1d6400788c509f2 0x1e5411382d10e9e 0x2a7c00c400f80ca 0x1414006816b0e02) (w 0x16a42f788b50056 0x3c2b8851f0a72 0x3e032822705a2 0x151405283e10ee1)))))))) (q (q (q (q (q (q (w 0x15cc24d874f0eb2 0x1c9c036847b0ae2 0x70c0e282a9064a 0x60416883bb001e) (w 0x243ca80030152 0x260058007044e 0x1c12005c21d0255 0xc099400f82fe)) (q (w 0x2c4ac40198012 0x3c24a855905a2 0x41404f400b800a 0x18cc03b8021005e) (w 0x10400182c30c9e 0xec01684110016 0x26c0028033054a 0x1c02080190002))) (q (q (w 0x1e54441400b8012 0x2400580190002 0x1cf4004c003000e 0x2c05c88508017) (w 0x452007c0090006 0x141429c874f0f26 0x89c000872302e2 0x1c007800b0806)) (q (w 0x277438440198012 0x6400580010012 0x2fc0404009801e 0x27404a866301d2) (w 0x1ec03488bf00e2 0x2e4369400b8806 0x259c36a400f8012 0x14ec17088068033)))) (q (q (q (w 0x11f40458a9f1442 0x861138893114a 0x3cc28287dd0165 0x17c429387fd0ea2) (w 0x198c00b80210bf6 0xb2401c80d101d2 0x19435087550226 0x5e11384950876)) (q (w 0x186c2fa8977133d 0x6424a8403002e 0x1c36983d31206 0xc362800f0d9a) (w 0x2436b80090806 0x1b2c00086d2800f 0xc54a8009000e 0x6f2001c01d0012))) (q (q (w 0x19c331400785ca 0x28c029400980c2 0xbf4009400f80ce 0xa9404140178746) (w 0xe9438087ae8033 0x1d441e188f90286 0x8616887710c2e 0x9dc33180550211)) (q (w 0x2b403580eb00f6 0x28c0724023815e 0x2bc049807900e6 0x494004402b800a) (w 0x292016c07304f2 0x17a42ed848106e6 0x185c30c85690ea2 0xfa41f580130c3a))))) (q (q (q (q (w 0xbe02382d105ee 0x99200cc019100d 0xf14068831100a2 0x22019c171078e) (w 0x1ac01640098112 0xe60018710805b 0x4ea01dc01d0da1 0x1061e7840312c6)) (q (w 0xcd446b836f0f61 0x18643a485e90cd2 0xfa41f580130c2e 0x122023c2f700ca) (w 0x162c003802106e2 0x11c00c84e30a76 0xb4406b80d301de 0x15844c4400785ee))) (q (q (w 0x1bd40038695002e 0x97445e82d10e52 0x141c0b88584800f 0x4a00bc905033e) (w 0x6423f86170746 0xb4417b802f0176 0xe400280230da2 0x1bcc000871d0e4a)) (q (w 0xf4c4b3812d0062 0x4e38187350806 0x1c7436882d10065 0x1cd420183d30002) (w 0x23a00cc0130e06 0x4c00c802182b6 0x1c0c39a83d30002 0x1b4a009c6530006)))) (q (q (q (w 0xc0bd401982f6 0xc0bd8a948047 0x18c071402f825a 0x104c1f987ca8067) (w 0x1741dc89630f16 0x4c06d82d10ca6 0xec001873507aa 0x1e54008c0130022)) (q (w 0x2b3201cc64f0027 0x1d5403a8617065e 0x1fc0dc403b88d6 0x16c331809d02a2) (w 0x960128095117e 0x78c31b800b0ca9 0x195420180248017 0xb443938637054a))) (q (q (w 0xc00880130e3e 0x5bc00b8a0e8027 0x104282800d0dea 0x17a43dd85f5118a) (w 0x15c42ba85770e9e 0x89c45e80650026 0x1b4c0f182d10016 0x2e00180110e26)) (q (w 0x105c04981110cc5 0x100c083807b056e 0x140431b84710e3e 0x44389847509b2) (w 0xc01886f505a2 0x1b4c32a8031000e 0x74001800b0e26 0x4b40e780b0800f)))))) (q (q (q (q (q (w 0x2e00183d30002 0x1a006c2b50021 0xfc318401380ae 0xf2a00bc00303be) (w 0x1d54188861d0cfe 0x44054818708d6 0xb44003800b07a6 0x36168800c804b)) (q (w 0x343198403007d 0xf4c0978001004a 0x2a7a006c0070016 0x250c16982cd044a) (w 0xb7c238814d1572 0x24fc36586c50fe2 0x4c00b8475001a 0xf4c0008011025e))) (q (q (w 0x7400180070016 0x1c0118706800f 0x3600387048017 0x34000803b0df9) (w 0x1bec008800b08ea 0x1b1c00182d1000e 0x1c2a003c01d000e 0x4005c2d10156)) (q (w 0x1c00887130d92 0x1400c400d8006 0x4e00180070776 0xeec00985570031) (w 0x42009c003000e 0xc3200bc0071552 0x105c1ce83b702be 0x203c31b83f3056e)))) (q (q (q (w 0x1954001800700ba 0x6600986d30a02 0x193a011c3d50029 0x401181e3002e) (w 0x4e00680130032 0xf5411f84ff0065 0x195200cc003117a 0x4c00c85570122)) (q (w 0x400a80388033 0xc64496401587aa 0x65c22281d501b2 0x1b2c24a82df1572) (w 0x11d400080150d9a 0x89c00c81e3001a 0x5600980070022 0x2a2c15280850ca9))) (q (q (w 0x640f180150da6 0x440068013044e 0xeec099400d8006 0xba009c00d000e) (w 0x4200ac0070776 0xc00380010016 0x2c00b88828017 0x2e00080070776)) (q (w 0x2c3648aa90d95 0x5400080070022 0x74001800d0026 0x4d2005c73d000f) (w 0xdc0278663008a 0x1962006c0ad00d6 0x9c32c40118062 0x52c063808d0132))))) (q (q (q (q (w 0x123c31d816900d2 0xdc0208709062e 0x1b5c39186f9023a 0x1c00580050002) (w 0x134058812c8027 0x5e00980158016 0x27e200cc0070e71 0x1c2409783d30806)) (q (w 0x172c31d858b05ea 0x1c5c36e807d15d6 0x1c00084d90e46 0x4c00c80170006) (w 0x4e00386d70016 0x3c03c800d0011 0x1437c811d005a 0x1c005801300d6))) (q (q (w 0x4f2004c015000b 0x14d438485c307f6 0xfac50c802b0ad6 0x19642e5801f07d2) (w 0x11d44728aeb0096 0x1c5c36e87390012 0x2c00087310e46 0x1c002801304ba)) (q (w 0xf4c01440058006 0x1c22004c12d0036 0x1be2006c0070022 0x1b5a006c00d000e) (w 0x56c1ea89dd011e 0xc00280070002 0xd402186c4801f 0x341dd800f0152)))) (q (q (w 0x3600180050016 0x56c29d8acd0011 0x1b5c0b882f70a0a 0x439187170776) (w 0xc0058739044e 0x84003800d000a 0x14005800107a6 0x34002803d0006)) (w 0xe8400640018006 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h16 h28 h32 h36 h41 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2752696 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1133 21),(R u112 Z2413 112),Z3866⟩,⟨Z333,Z1424,Z2771,(R Z4009 u120 120)⟩,⟨(R Z669 u69 69),(R Z1737 u33 33),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4128⟩,⟨Z969,(R u101 Z1986 101),Z3635,Z969⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1191 32),(R (R (R Z2562 u49 49) u52 52) u58 58),(R Z3898 u8 8)⟩,⟨Z406,(R u85 Z1493 85),Z2824,Z4029⟩,⟨(R (R u79 Z772 79) u80 80),Z1808,Z3433,Z4152⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 (R u41 Z2067 41) 57),Z3677,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3943 u14 14)⟩,⟨Z495,Z1546,Z3095,(R Z4049 u127 127)⟩,⟨Z898,(R u101 Z1890 101),Z3514,Z898⟩,⟨(R u21 Z1044 21),Z2205,Z3746,(R u21 Z1044 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2698 u100 100) u120 120),Z3984⟩,⟨(R u79 Z550 79),(R u32 (R u16 Z1609 16) 32),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4096 u120 120)⟩,⟨Z930,(R u101 Z1932 101),Z3574,Z930⟩,⟨(R u21 Z1080 21),(R u37 Z2291 37),Z3792,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R u79 Z2426 79),Z3875⟩,⟨(R u79 Z344 79),(R (R Z1443 u76 76) u96 96),Z2797,Z4013⟩,⟨(R (R Z719 u80 80) u110 110),Z1758,Z3321,(R Z4132 u127 127)⟩,⟨Z979,(R u101 Z1996 101),Z3652,Z979⟩⟩,⟨⟨(R u65 Z64 65),(R Z1205 u8 8),Z2579,(R Z3902 u8 8)⟩,⟨(R u65 Z440 65),(R u32 Z1504 32),(R (R Z2854 u120 120) u127 127),(R Z4033 u127 127)⟩,⟨(R u79 Z776 79),(R Z1812 u100 100),Z3443,(R Z4156 u60 60)⟩,⟨Z1021,(R u57 (R u41 Z2080 41) 57),Z3707,Z1021⟩⟩,⟨⟨(R u65 Z118 65),Z1316,Z2630,(R Z3950 u14 14)⟩,⟨Z505,Z1553,(R (R Z3099 u122 122) u123 123),Z4057⟩,⟨Z906,(R u101 Z1895 101),Z3521,Z906⟩,⟨(R u85 Z1060 85),(R (R Z2220 u105 105) u123 123),Z3763,(R u85 Z1060 85)⟩⟩,⟨⟨Z179,Z1369,(R u37 (R u21 Z2716 21) 37),Z3992⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1692 65) 101),Z3193,Z4114⟩,⟨Z936,(R u101 Z1938 101),Z3579,Z936⟩,⟨(R u85 Z1103 85),Z2335,Z3820,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1166 85),(R u112 Z2478 112),Z3879⟩,⟨Z389,(R (R Z1470 u25 25) u61 61),(R Z2803 u120 120),Z4017⟩,⟨(R u79 Z761 79),Z1765,Z3327,(R Z4144 u120 120)⟩,⟨Z983,Z2009,Z3658,Z983⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R Z2588 u122 122),(R Z3910 u8 8)⟩,⟨(R u12 Z462 12),(R u32 Z1515 32),(R (R Z2880 u52 52) u64 64),Z4040⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),Z3495,(R Z4160 u127 127)⟩,⟨Z1033,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3713,Z1033⟩⟩,⟨⟨(R u65 Z128 65),Z1328,(R Z2644 u123 123),(R Z3955 u14 14)⟩,⟨Z512,(R u32 Z1560 32),(R u121 Z3137 121),(R Z4061 u120 120)⟩,⟨Z922,Z1905,Z3547,Z922⟩,⟨(R u85 Z1065 85),Z2252,Z3780,(R u85 Z1065 85)⟩⟩,⟨⟨Z247,Z1381,(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨(R u16 (R u12 Z576 12) 16),(R u36 Z1723 36),(R (R Z3209 u110 110) u122 122),Z4119⟩,⟨Z945,(R u37 Z1960 37),Z3614,Z945⟩,⟨(R u85 Z1108 85),(R (R Z2353 u14 14) u48 48),Z3827,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1170 85),(R u112 (R Z2486 u80 80) 112),Z3883⟩,⟨Z402,(R u85 Z1482 85),Z2813,Z4024⟩,⟨(R u79 Z765 79),(R u36 Z1774 36),Z3341,Z4148⟩,⟨(R Z1010 u28 28),(R (R Z2035 u8 8) u48 48),Z3665,(R Z1010 u28 28)⟩⟩,⟨⟨Z88,(R u121 Z1277 121),(R Z2593 u122 122),(R Z3916 u8 8)⟩,⟨(R u12 Z475 12),Z1536,(R u121 Z2939 121),Z4045⟩,⟨Z883,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3508,(R (R Z4164 u120 120) u127 127)⟩,⟨Z1038,(R (R Z2169 u110 110) u122 122),Z3719,Z1038⟩⟩,⟨⟨Z141,(R Z1339 u122 122),Z2677,(R (R Z3960 u14 14) u127 127)⟩,⟨(R u12 Z521 12),(R u79 Z1591 79),Z3158,Z4082⟩,⟨Z926,(R u37 Z1910 37),Z3568,Z926⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2276,Z3786,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,(R Z1391 u123 123),Z2766,Z4004⟩,⟨(R u79 Z647 79),(R u36 Z1727 36),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4123 u127 127)⟩,⟨Z957,(R u37 Z1972 37),Z3618,Z957⟩,⟨Z1128,(R (R Z2404 u15 15) u48 48),Z3831,Z1128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1140 21),(R u112 (R u79 Z2415 79) 112),Z3868⟩,⟨(R u79 Z334 79),Z1429,Z2776,(R Z4010 u120 120)⟩,⟨Z703,Z1755,Z3317,(R Z4129 u120 120)⟩,⟨Z970,(R u101 Z1987 101),Z3641,Z970⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1193 32),(R (R (R Z2563 u49 49) u52 52) u58 58),(R Z3899 u8 8)⟩,⟨(R u1 Z408 1),Z1496,Z2829,(R Z4030 u120 120)⟩,⟨(R (R u79 Z773 79) u80 80),Z1809,Z3436,(R Z4153 u127 127)⟩,⟨Z1017,(R u57 (R u41 Z2070 41) 57),Z3680,Z1017⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2619 u52 52) u59 59),(R Z3944 u14 14)⟩,⟨Z502,(R Z1547 u96 96),Z3096,Z4052⟩,⟨Z899,(R u101 Z1891 101),Z3515,Z899⟩,⟨(R u21 Z1046 21),Z2214,Z3752,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R Z2699 u100 100) u120 120),Z3985⟩,⟨(R u79 Z551 79),(R u32 (R u16 Z1614 16) 32),(R (R Z3183 u58 58) u61 61),(R Z4098 u60 60)⟩,⟨Z932,(R u101 Z1934 101),Z3575,Z932⟩,⟨(R u21 Z1081 21),(R u101 Z2316 101),Z3810,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),(R u112 Z2466 112),Z3876⟩,⟨(R u79 Z346 79),(R (R Z1445 u76 76) u96 96),Z2798,Z4014⟩,⟨(R (R Z720 u80 80) u110 110),(R Z1760 u100 100),Z3322,Z4141⟩,⟨Z980,(R u101 Z1997 101),Z3653,Z980⟩⟩,⟨⟨(R u65 Z65 65),Z1214,Z2580,(R Z3905 u8 8)⟩,⟨(R u65 Z449 65),Z1507,(R (R Z2856 u120 120) u127 127),Z4034⟩,⟨Z830,(R Z1813 u100 100),Z3449,(R Z4157 u60 60)⟩,⟨Z1023,Z2117,Z3708,Z1023⟩⟩,⟨⟨(R u65 Z125 65),Z1317,Z2636,(R Z3951 u14 14)⟩,⟨(R Z506 u76 76),(R u32 Z1554 32),(R (R Z3100 u122 122) u123 123),Z4058⟩,⟨Z908,(R u101 Z1896 101),Z3524,Z908⟩,⟨(R u85 Z1061 85),(R Z2221 u123 123),Z3775,(R u85 Z1061 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1373,(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R u79 Z557 79),(R u101 (R u65 Z1698 65) 101),(R (R Z3205 u110 110) u122 122),Z4116⟩,⟨Z941,(R u101 Z1941 101),Z3589,Z941⟩,⟨(R u85 Z1104 85),Z2346,Z3823,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),(R u112 (R (R Z2483 u80 80) u110 110) 112),Z3880⟩,⟨Z392,(R u85 Z1475 85),Z2806,Z4018⟩,⟨(R u79 Z762 79),(R u36 Z1770 36),Z3328,(R Z4145 u60 60)⟩,⟨Z985,Z2011,Z3660,Z985⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),(R Z2589 u122 122),(R Z3911 u8 8)⟩,⟨(R u12 Z463 12),Z1518,(R (R Z2881 u52 52) u64 64),Z4042⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3500,(R Z4161 u127 127)⟩,⟨Z1035,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3715,Z1035⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u122 122),(R Z2645 u123 123),(R (R Z3957 u14 14) u120 120)⟩,⟨(R u12 Z515 12),(R u32 Z1562 32),(R u121 Z3138 121),(R Z4062 u60 60)⟩,⟨Z923,(R u37 Z1906 37),Z3563,Z923⟩,⟨(R u85 Z1066 85),(R u112 Z2255 112),Z3782,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,Z1384,Z2753,Z4001⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1724 36),(R (R Z3210 u110 110) u122 122),(R Z4120 u120 120)⟩,⟨Z946,(R u37 Z1961 37),Z3615,Z946⟩,⟨(R u85 Z1109 85),Z2382,Z3828,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1171 85),(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3884⟩,⟨(R Z403 u80 80),(R u85 Z1487 85),Z2814,Z4026⟩,⟨(R u79 Z766 79),Z1782,Z3417,Z4149⟩,⟨(R (R Z1011 u28 28) u52 52),(R u112 Z2046 112),Z3666,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z99 1),Z1282,Z2594,(R (R Z3917 u8 8) u127 127)⟩,⟨(R Z484 u14 14),Z1543,(R u121 Z2941 121),(R Z4046 u120 120)⟩,⟨Z894,(R u37 Z1875 37),Z3509,(R Z4165 u60 60)⟩,⟨Z1039,Z2170,Z3721,Z1039⟩⟩,⟨⟨(R u12 Z149 12),(R Z1340 u122 122),Z2682,Z3981⟩,⟨(R u12 Z522 12),(R u79 Z1596 79),Z3178,Z4084⟩,⟨Z927,(R u37 Z1911 37),Z3569,Z927⟩,⟨Z1076,(R u37 Z2278 37),Z3787,Z1076⟩⟩,⟨⟨Z290,(R Z1392 u123 123),Z2767,Z4006⟩,⟨(R u79 Z648 79),(R u36 Z1728 36),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4125⟩,⟨Z959,(R u37 Z1974 37),Z3619,Z959⟩,⟨Z1129,(R (R Z2406 u15 15) u48 48),Z3832,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R u112 (R u79 Z2417 79) 112),Z3873⟩,⟨(R u79 Z335 79),Z1435,Z2778,(R Z4011 u60 60)⟩,⟨Z714,Z1756,Z3318,(R Z4130 u60 60)⟩,⟨Z971,(R u101 Z1988 101),Z3644,Z971⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1197 32),(R (R (R Z2565 u49 49) u52 52) u58 58),(R Z3900 u8 8)⟩,⟨(R u1 Z417 1),Z1500,Z2832,(R Z4031 u60 60)⟩,⟨(R (R u79 Z774 79) u80 80),Z1810,Z3437,(R Z4154 u120 120)⟩,⟨Z1019,(R u57 (R u41 Z2074 41) 57),Z3684,Z1019⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2626,(R Z3945 u14 14)⟩,⟨Z503,(R Z1548 u96 96),Z3097,Z4054⟩,⟨Z901,(R u101 Z1892 101),Z3517,Z901⟩,⟨(R u21 Z1050 21),(R (R Z2217 u105 105) u123 123),Z3755,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z1366 u28 28) u59 59),Z2700,Z3986⟩,⟨Z554,(R u32 (R u16 Z1620 16) 32),(R (R Z3184 u58 58) u64 64),Z4100⟩,⟨Z933,(R u101 Z1935 101),Z3577,Z933⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),Z3816,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1158 85),(R u112 Z2467 112),Z3877⟩,⟨(R Z349 u69 69),(R (R Z1446 u76 76) u96 96),Z2799,(R Z4015 u127 127)⟩,⟨(R (R Z721 u80 80) u110 110),(R Z1761 u100 100),Z3323,Z4142⟩,⟨Z981,(R u101 Z1998 101),Z3654,Z981⟩⟩,⟨⟨(R u65 Z67 65),Z1220,Z2583,(R Z3907 u8 8)⟩,⟨(R Z455 u105 105),(R u32 Z1511 32),Z2862,Z4037⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z3488,Z4158⟩,⟨Z1026,(R (R Z2143 u44 44) u58 58),Z3710,Z1026⟩⟩,⟨⟨(R u65 Z126 65),Z1325,(R Z2641 u123 123),(R Z3953 u14 14)⟩,⟨(R Z507 u76 76),(R u32 Z1557 32),(R (R Z3101 u122 122) u123 123),Z4059⟩,⟨Z920,(R u101 Z1898 101),Z3525,Z920⟩,⟨(R u85 Z1062 85),(R (R Z2222 u105 105) u123 123),Z3776,(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1375,(R u101 (R u85 Z2742 85) 101),Z3996⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R Z3206 u122 122),Z4117⟩,⟨Z943,(R Z1957 u110 110),Z3591,Z943⟩,⟨(R u85 Z1106 85),(R Z2350 u48 48),Z3825,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),(R u112 (R (R Z2484 u80 80) u110 110) 112),Z3881⟩,⟨(R Z400 u80 80),(R u85 Z1478 85),Z2811,Z4021⟩,⟨(R u79 Z763 79),(R u36 Z1771 36),Z3331,Z4146⟩,⟨Z989,(R u36 Z2017 36),Z3661,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R Z2591 u122 122),(R (R Z3914 u8 8) u120 120)⟩,⟨(R u12 Z473 12),Z1532,(R (R Z2884 u52 52) u64 64),Z4043⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3501,(R (R Z4162 u60 60) u120 120)⟩,⟨Z1036,(R (R Z2167 u105 105) u122 122),Z3716,Z1036⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u122 122),(R Z2646 u123 123),(R (R Z3958 u14 14) u60 60)⟩,⟨(R u12 Z516 12),Z1566,(R u121 Z3150 121),Z4063⟩,⟨Z924,(R u37 Z1907 37),Z3564,Z924⟩,⟨(R u85 Z1068 85),(R u112 Z2261 112),Z3783,(R u85 Z1068 85)⟩⟩,⟨⟨Z285,(R Z1389 u123 123),Z2764,Z4002⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1725 36),Z3231,(R Z4121 u60 60)⟩,⟨Z954,(R u37 Z1969 37),Z3616,Z954⟩,⟨(R u85 Z1111 85),Z2394,Z3829,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,(R u121 Z2516 121),Z3886⟩,⟨(R Z404 u80 80),(R u85 Z1488 85),Z2815,Z4027⟩,⟨(R u79 Z770 79),Z1785,Z3418,(R Z4150 u120 120)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u112 Z2052 112),Z3668,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R (R (R Z2615 u49 49) u52 52) u59 59),(R Z3941 u14 14)⟩,⟨Z491,Z1544,(R u121 Z2943 121),(R Z4047 u60 60)⟩,⟨Z896,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3510,(R (R Z4166 u60 60) u127 127)⟩,⟨Z1040,(R u41 Z2181 41),Z3724,Z1040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1341,Z2688,Z3982⟩,⟨Z528,(R (R Z1601 u96 96) u127 127),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4088⟩,⟨Z928,(R u37 Z1913 37),Z3570,Z928⟩,⟨(R u21 Z1077 21),(R u41 (R u37 Z2281 37) 41),Z3789,(R u21 Z1077 21)⟩⟩,⟨⟨Z293,(R Z1393 u123 123),Z2768,Z4007⟩,⟨Z650,Z1729,(R (R Z3236 u59 59) u64 64),Z4126⟩,⟨Z962,Z1983,Z3620,Z962⟩,⟨(R u21 Z1130 21),(R u112 Z2409 112),Z3854,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1144 21),(R u79 Z2421 79),Z3874⟩,⟨Z336,(R (R Z1441 u76 76) u96 96),Z2796,(R Z4012 u60 60)⟩,⟨(R Z718 u80 80),Z1757,Z3319,Z4131⟩,⟨Z972,(R u101 Z1995 101),Z3651,Z972⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1200 32),(R (R Z2567 u52 52) u58 58),(R Z3901 u8 8)⟩,⟨(R u65 Z434 65),(R u32 Z1501 32),Z2851,Z4032⟩,⟨(R (R u79 Z775 79) u80 80),Z1811,Z3439,(R Z4155 u120 120)⟩,⟨Z1020,(R u57 (R u41 Z2076 41) 57),Z3690,Z1020⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1314 u28 28) u58 58),Z2627,(R Z3948 u14 14)⟩,⟨Z504,(R Z1550 u96 96),Z3098,Z4055⟩,⟨Z903,(R u101 Z1894 101),Z3519,Z903⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2219 u105 105) u123 123),Z3756,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,Z1368,(R u37 (R u21 Z2710 21) 37),Z3990⟩,⟨(R u79 Z555 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3186,(R Z4102 u127 127)⟩,⟨Z934,(R u101 Z1937 101),Z3578,Z934⟩,⟨(R u21 Z1085 21),(R (R Z2325 u105 105) u110 110),Z3817,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),(R u112 Z2469 112),Z3878⟩,⟨Z383,(R u21 Z1449 21),(R Z2802 u120 120),(R Z4016 u127 127)⟩,⟨(R (R Z723 u80 80) u110 110),(R Z1762 u100 100),Z3325,Z4143⟩,⟨Z982,(R u101 Z2000 101),Z3656,Z982⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1230 u96 96) u120 120),Z2586,(R Z3908 u8 8)⟩,⟨Z459,(R u32 Z1513 32),Z2863,Z4039⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),Z3491,Z4159⟩,⟨Z1029,Z2158,Z3712,Z1029⟩⟩,⟨⟨(R u65 Z127 65),Z1326,(R Z2642 u123 123),(R Z3954 u14 14)⟩,⟨(R Z509 u76 76),(R u32 Z1558 32),(R (R Z3102 u122 122) u123 123),Z4060⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z3546,Z921⟩,⟨(R u85 Z1064 85),(R u112 Z2250 112),Z3778,(R u85 Z1064 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1378,(R u101 (R u85 Z2745 85) 101),Z3997⟩,⟨(R u16 (R u12 Z566 12) 16),Z1712,(R (R Z3207 u110 110) u122 122),Z4118⟩,⟨Z944,(R u37 Z1959 37),Z3613,Z944⟩,⟨(R u85 Z1107 85),(R (R Z2351 u14 14) u48 48),Z3826,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3882⟩,⟨(R Z401 u80 80),(R u85 Z1481 85),Z2812,Z4023⟩,⟨(R u79 Z764 79),(R u36 Z1773 36),Z3339,(R Z4147 u127 127)⟩,⟨Z990,(R u36 Z2023 36),Z3663,Z990⟩⟩,⟨⟨Z87,(R u121 Z1274 121),(R Z2592 u122 122),(R (R Z3915 u8 8) u60 60)⟩,⟨(R u12 Z474 12),Z1533,(R (R Z2885 u52 52) u64 64),Z4044⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3505,(R Z4163 u120 120)⟩,⟨Z1037,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3718,Z1037⟩⟩,⟨⟨Z139,(R Z1338 u122 122),Z2675,(R Z3959 u14 14)⟩,⟨(R u12 Z520 12),Z1571,(R Z3155 u127 127),(R Z4064 u127 127)⟩,⟨Z925,(R u37 Z1908 37),Z3566,Z925⟩,⟨(R u85 Z1069 85),(R (R Z2273 u76 76) u100 100),Z3784,(R u85 Z1069 85)⟩⟩,⟨⟨Z287,(R Z1390 u123 123),Z2765,Z4003⟩,⟨(R u79 Z645 79),(R u36 Z1726 36),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4122⟩,⟨Z956,(R u37 Z1970 37),Z3617,Z956⟩,⟨(R u85 Z1112 85),Z2399,Z3830,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1187 32),Z2541,(R (R Z3896 u8 8) u14 14)⟩,⟨(R Z405 u80 80),(R u85 Z1490 85),Z2823,Z4028⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1791 u33 33),Z3432,(R Z4151 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2060 u100 100) u120 120),Z3670,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),Z1305,(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3942 u14 14)⟩,⟨Z492,Z1545,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4048⟩,⟨Z897,(R u101 Z1889 101),Z3512,(R Z4167 u127 127)⟩,⟨Z1041,(R (R Z2195 u44 44) u59 59),Z3742,Z1041⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2696 u100 100) u120 120),Z3983⟩,⟨Z532,(R u32 Z1608 32),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4090⟩,⟨Z929,Z1931,Z3572,Z929⟩,⟨(R u21 Z1078 21),(R u41 (R u37 Z2287 37) 41),Z3791,(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1422,Z2770,Z4008⟩,⟨Z651,Z1732,(R u112 Z3302 112),Z4127⟩,⟨Z967,(R u101 Z1985 101),Z3632,Z967⟩,⟨(R u21 Z1131 21),(R u112 (R u79 Z2412 79) 112),Z3861,(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
