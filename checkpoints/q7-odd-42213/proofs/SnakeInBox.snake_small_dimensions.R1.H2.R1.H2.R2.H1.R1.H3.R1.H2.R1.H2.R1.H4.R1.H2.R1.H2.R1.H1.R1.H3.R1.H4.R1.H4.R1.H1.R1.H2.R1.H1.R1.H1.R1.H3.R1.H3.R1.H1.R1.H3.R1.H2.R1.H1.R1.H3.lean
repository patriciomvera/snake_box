import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2696382 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 15101305051) (lf 3244399)) (node (lf 13758734477) (lf 9076653868811560468630) (lf 1892455) (lf 100066832859176)) (node (lf 14698373275) (lf 118211393151111) (lf 1974385) (lf 16107995248)) (node (lf 56628540203047) (lf 7584096337) (lf 9445881521099734106334) (lf 56628540203047))) (node (node (lf 2483200005) (lf 7583703057) (lf 69825498701915) (lf 123154966773776)) (node (lf 7674638256168252850312) (lf 16980091067) (lf 9076870067985174806694) (lf 1867956)) (node (lf 12819112091) (lf 1679555) (lf 9445818464106941382832) (lf 12819112091)) (node (lf 1384489) (lf 14295916691) (lf 3227907) (lf 1384489))) (node (node (lf 4764917767) (lf 12148170899) (lf 140202699612375) (lf 1867800)) (node (lf 117110136283283) (lf 12819292335) (lf 132507057823949) (lf 1736899)) (node (lf 2214797329) (lf 15906513101) (lf 16577781975) (lf 2214797329)) (node (lf 1433773) (lf 6308945990) (lf 3227943) (lf 1433773))) (node (node (lf 2751537157) (lf 34638307581975) (lf 141302345441489) (lf 14362001443)) (node (lf 118209782145171) (lf 125908377247941) (lf 13503521126143398363182) (lf 17047388286)) (node (lf 1351717) (lf 14027448519) (lf 139104127525053) (lf 1351717)) (node (lf 11611185293) (lf 123709622509781) (lf 3227975) (lf 11611185293)))) (node (node (node (lf 1204357) (lf 16040452239) (lf 123709890928845) (lf 3252619)) (node (lf 11745239183) (lf 4228358203) (lf 6912786470) (lf 123156577386536)) (node (lf 10403094669) (lf 1035941177349128326) (lf 62129789599792) (lf 131956831289446)) (node (lf 100617059377319) (lf 132506252353743) (lf 9445881518900173848766) (lf 100617059377319))) (node (node (lf 11074084997) (lf 132503030849681) (lf 69825364451415) (lf 131951059927056)) (node (lf 10134659219) (lf 16980091053) (lf 132506789388457) (lf 2064564)) (node (lf 12819062935) (lf 1925327) (lf 2023635) (lf 12819062935)) (node (lf 26391030824968) (lf 8043744303020015894674) (lf 3318163) (lf 26391030824968))) (node (node (lf 11208351879) (lf 6863008549520194945170) (lf 14967038159) (lf 2064408)) (node (lf 117110136283269) (lf 1144019321196298414) (lf 139104127590605) (lf 15436636262)) (node (lf 1297089471455625232) (lf 15906611405) (lf 16980599003) (lf 1297089471455625232)) (node (lf 1925307) (lf 122610110881991) (lf 3195179) (lf 1925307))) (node (node (lf 2751668233) (lf 34088551759894) (lf 9445746397716005126304) (lf 1867939)) (node (lf 118209782145159) (lf 954875284410613892) (lf 132507192058031) (lf 15772336214)) (node (lf 125905692598437) (lf 16040714439) (lf 1139548160517701820) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 1794139) (lf 3244363) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 62125695688745) (lf 15101305037) (lf 9663963152)) (node (lf 13892968591) (lf 16845889723) (lf 128108608413863) (lf 131952670539816)) (node (lf 14832328845) (lf 5436399625) (lf 141303419347177) (lf 2064619)) (node (lf 127005875314855) (lf 123709085556881) (lf 141304358904033) (lf 127005875314855))) (node (node (lf 13221601413) (lf 132503030800529) (lf 140202833862875) (lf 1335320)) (node (lf 12013723795) (lf 4228309039) (lf 1941739) (lf 117659958689846)) (node (lf 12819030159) (lf 1679437) (lf 2056371) (lf 12819030159)) (node (lf 101716705222821) (lf 119311307415701) (lf 3227925) (lf 101716705222821))) (node (node (lf 13356032135) (lf 103916265447589) (lf 1843297) (lf 1474595)) (node (lf 30238247673863) (lf 4161142816) (lf 9298240007368016167084) (lf 17047249022)) (node (lf 15100813457) (lf 5436465223) (lf 16846119099) (lf 15100813457)) (node (lf 4094042157) (lf 122609976631495) (lf 3211569) (lf 4094042157))) (node (node (lf 92368641532038) (lf 101717107859607) (lf 130307766132901) (lf 1925283)) (node (lf 17593863946260) (lf 5839118407) (lf 140203773452495) (lf 15302656096)) (node (lf 99517413499013) (lf 8781650092566125265038) (lf 8523726942) (lf 99517413499013)) (node (lf 7449485359) (lf 16846151899) (lf 3178845) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 7583703085) (lf 16980353237) (lf 100065222246416)) (node (lf 6493974569610265067656) (lf 1548349) (lf 9076870068535266394278) (lf 1597620)) (node (lf 990895282853200020) (lf 5369266184) (lf 9445818464107210014928) (lf 17047715966)) (node (lf 127005338427527) (lf 1080987069898670224) (lf 141304157569248) (lf 127005338427527))) (node (node (lf 7231862348606289805445) (lf 1080961229026295952) (lf 15101321431) (lf 1597464)) (node (lf 1220629) (lf 11732696719070832541742) (lf 1941613) (lf 15772074038)) (node (lf 999903581619568782) (lf 6241755205) (lf 1126035161941164210) (lf 999903581619568782)) (node (lf 8560118005452542083208) (lf 990909030104334484) (lf 3178789) (lf 8560118005452542083208))) (node (node (lf 1677795335) (lf 828761849185206420) (lf 53332622835744) (lf 1597475)) (node (lf 47832446984199) (lf 1728707) (lf 69826572574823) (lf 15436775526)) (node (lf 1351843) (lf 7449731143) (lf 139105067180253) (lf 1351843)) (node (lf 11879686309) (lf 9076798002144061571222) (lf 3178821) (lf 11879686309))) (node (node (lf 11611021453) (lf 9076653869361651925158) (lf 1062977070778040484) (lf 2064547)) (node (lf 1269907) (lf 6912794631) (lf 9372026984762366017710) (lf 16913268832)) (node (lf 8412490009117514285188) (lf 62128917192783) (lf 141304358985967) (lf 8412490009117514285188)) (node (lf 11879702695) (lf 1810525) (lf 3244383) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 139103053766869) (lf 3285391)) (node (lf 9731956871) (lf 101717107974313) (lf 61029808136231) (lf 13087604776)) (node (lf 10805797013) (lf 127007486173319) (lf 62129856716849) (lf 2064612)) (node (lf 88858040197222780681601030) (lf 6510223377) (lf 9445881521099734106302) (lf 88858040197222780681601030))) (node (node (lf 4630683653) (lf 91882494582086001678942224) (lf 53332690001999) (lf 15302000656)) (node (lf 7674638256168252833928) (lf 12685058221) (lf 132506789404901) (lf 15436513382)) (node (lf 12819112087) (lf 1794253) (lf 9445818463007429755056) (lf 12819112087)) (node (lf 26391030841380) (lf 14698602707) (lf 3252619) (lf 26391030841380))) (node (node (lf 4765048839) (lf 12550856883) (lf 14967070935) (lf 15435874328)) (node (lf 12147925125) (lf 140200551833775) (lf 132507057823917) (lf 14362894422)) (node (lf 53328528744465) (lf 14832738501) (lf 16577781943) (lf 53328528744465)) (node (lf 1925293) (lf 6308945942) (lf 3309863) (lf 1925293))) (node (node (lf 22541666230281) (lf 4161200166) (lf 9445746397716005191888) (lf 14362632278)) (node (lf 12282159239) (lf 117111747289221) (lf 13503584176538181550126) (lf 123159664394326)) (node (lf 1315075282931302404) (lf 14966989007) (lf 1153060609606910172) (lf 1315075282931302404)) (node (lf 15906218149) (lf 14564376788) (lf 3293511) (lf 15906218149)))) (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 139103322218709) (lf 3187075)) (node (lf 13892722831) (lf 12819341499) (lf 60480052314150) (lf 15302197288)) (node (lf 12684845205) (lf 1035945575395639430) (lf 62129655382064) (lf 16913317990)) (node (lf 96218610196615) (lf 123709085573265) (lf 9408965512754617893054) (lf 96218610196615))) (node (node (lf 13221568645) (lf 97318390276241) (lf 69825364418639) (lf 16912613392)) (node (lf 10403094675) (lf 1564735) (lf 128108541542568) (lf 17047126142)) (node (lf 14966546583) (lf 1794243) (lf 2023603) (lf 14966546583)) (node (lf 97318121824421) (lf 117112149942421) (lf 3326211) (lf 97318121824421))) (node (node (lf 13355835527) (lf 101716973740181) (lf 17114587351) (lf 17046683672)) (node (lf 1237015) (lf 4228259873) (lf 139104127590573) (lf 1925315)) (node (lf 1319057) (lf 15906480269) (lf 16980598971) (lf 1319057)) (node (lf 1053944579064430754) (lf 135804250415303) (lf 3244331) (lf 1053944579064430754))) (node (node (lf 92918464454791) (lf 105015777091751) (lf 9445746397715736690848) (lf 15435874339)) (node (lf 18143619768341) (lf 1026932878448541828) (lf 140203907735759) (lf 131955757547606)) (node (lf 99517145063557) (lf 13893165199) (lf 1153060608667254972) (lf 99517145063557)) (node (lf 1433647) (lf 6376104027) (lf 3260747) (lf 1433647)))) (node (node (node (lf 1597575) (lf 7583703087) (lf 16980386013) (lf 10939924496)) (node (lf 927837190414786694) (lf 12550824091) (lf 131407143526599) (lf 16912810024)) (node (lf 14832607387) (lf 5369282628) (lf 141303419347121) (lf 17047576702)) (node (lf 127004935774343) (lf 132505178579089) (lf 141304224686305) (lf 127004935774343))) (node (node (lf 11074183301) (lf 797232803100295312) (lf 15101321435) (lf 11274616856)) (node (lf 14161207443) (lf 8523341879) (lf 1958123) (lf 123157516910646)) (node (lf 855771900466610318) (lf 5436448837) (lf 1859795) (lf 855771900466610318)) (node (lf 128105521225897) (lf 990910679573217476) (lf 3277079) (lf 128105521225897))) (node (node (lf 7305658333200028598407) (lf 101716973625493) (lf 53332690051153) (lf 1474723)) (node (lf 47830433718279) (lf 4026925088) (lf 8855504637150434525356) (lf 14363033686)) (node (lf 1335331) (lf 6376005711) (lf 9372081034554964132026) (lf 1335331)) (node (lf 7315267629) (lf 122609976533143) (lf 3178813) (lf 7315267629))) (node (node (lf 92368641532036) (lf 135802102669463) (lf 128108474179749) (lf 16107044899)) (node (lf 13745371906056) (lf 6912860231) (lf 140203773452463) (lf 126458870415456)) (node (lf 125906229502117) (lf 1712209) (lf 8523726910) (lf 125906229502117)) (node (lf 4228243495) (lf 14698569883) (lf 3244381) (lf 4228243495)))) (node (node (node (lf 1089541) (lf 3288670225) (lf 16980353229) (lf 13087408144)) (node (lf 7674566190327676371080) (lf 173726931304492) (lf 8781695141208057757862) (lf 1736884)) (node (lf 990895282853200012) (lf 647245) (lf 9445818464107210014896) (lf 990895282853200012)) (node (lf 127005875298439) (lf 1080987069898653840) (lf 3162371) (lf 127005875298439))) (node (node (lf 1105927) (lf 1080961228892078224) (lf 140202833862863) (lf 1736728)) (node (lf 151734014066692) (lf 12819325111) (lf 62129722466349) (lf 131953610063926)) (node (lf 999903581619536014) (lf 7315628109) (lf 17114783975) (lf 999903581619536014)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3309861) (lf 8560118009301034123400))) (node (node (lf 2751537159) (lf 846776247694688404) (lf 53332488618016) (lf 1597603)) (node (lf 10256777044238822162438) (lf 1859779) (lf 62129856897103) (lf 1925332)) (node (lf 1368227) (lf 5302181903) (lf 139105067180221) (lf 1368227)) (node (lf 12685025453) (lf 9076770979996205891734) (lf 3227973) (lf 12685025453))) (node (node (lf 13758505101) (lf 9076653869361651925142) (lf 1044961022799544484) (lf 17046683683)) (node (lf 1532059) (lf 56630687948871) (lf 8855513644349823500462) (lf 139653010145376)) (node (lf 1368103) (lf 6510223437) (lf 140204578824415) (lf 1368103)) (node (lf 12819243183) (lf 191321265094732) (lf 3318163) (lf 12819243183))))) (node (node (node (node (lf 1161947396767268868) (lf 12819226767) (lf 14832853205) (lf 3309935)) (node (lf 96216999387271) (lf 12416630952) (lf 7382818886) (lf 14228455464)) (node (lf 12684894363) (lf 127008023044231) (lf 62129789829200) (lf 17047519358)) (node (lf 88859811084653856798556166) (lf 7583965201) (lf 9445881521099733975230) (lf 88859811084653856798556166))) (node (node (lf 4630814725) (lf 97318524493969) (lf 69825498701911) (lf 126453501706256)) (node (lf 1204243) (lf 139100905971885) (lf 128108608659625) (lf 1925300)) (node (lf 14966595735) (lf 1695939) (lf 2056439) (lf 14966595735)) (node (lf 22542538801160) (lf 14430134419) (lf 3260675) (lf 22542538801160))) (node (node (lf 11208302727) (lf 12282388627) (lf 17114587355) (lf 1925144)) (node (lf 14295408773) (lf 17114325175) (lf 139104396091597) (lf 15033983072)) (node (lf 6509830169) (lf 15906480325) (lf 16577650871) (lf 6509830169)) (node (lf 1532079) (lf 5839044630) (lf 3326247) (lf 1532079))) (node (node (lf 1677860873) (lf 4161200150) (lf 8302034753247350751392) (lf 15033172003)) (node (lf 14429642887) (lf 125907840311429) (lf 140203907735783) (lf 15302574166)) (node (lf 99517413531813) (lf 16040730831) (lf 1153060609606910140) (lf 99517413531813)) (node (lf 15906349229) (lf 15034163414) (lf 3162443) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 1450033) (lf 15101305045) (lf 3219847)) (node (lf 11745222791) (lf 16845873339) (lf 131407277777095) (lf 126455112319016)) (node (lf 14832328853) (lf 5436399685) (lf 141303419363565) (lf 139653412798566)) (node (lf 127005338443943) (lf 132505178595473) (lf 141304359002353) (lf 127005338443943))) (node (node (lf 10000375941) (lf 132503030833321) (lf 12913288357382577635406) (lf 139647641436176)) (node (lf 12013707411) (lf 4228341815) (lf 131957033582760) (lf 13087719478)) (node (lf 12819062927) (lf 1925339) (lf 2056419) (lf 12819062927)) (node (lf 101716705222823) (lf 121510599237829) (lf 3350935) (lf 101716705222823))) (node (node (lf 11208417415) (lf 103915996995749) (lf 17114587343) (lf 11274616867)) (node (lf 30238247673875) (lf 4161241136) (lf 130307497500845) (lf 16107724912)) (node (lf 1843361) (lf 8707854109071898083468) (lf 17114816731) (lf 1843361)) (node (lf 1417261) (lf 119311441649815) (lf 3309867) (lf 1417261))) (node (node (lf 92918464454789) (lf 105015777091735) (lf 9445746396616225063072) (lf 15436374118)) (node (lf 13745439023113) (lf 1026937276495052932) (lf 140203907735727) (lf 16913186902)) (node (lf 125906229469349) (lf 16040845519) (lf 2089087) (lf 125906229469349)) (node (lf 3288719399) (lf 14967087323) (lf 3293515) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 3288703017) (lf 139103053717709) (lf 92368640737296)) (node (lf 1187857) (lf 16845856923) (lf 131407143297191) (lf 139649252048936)) (node (lf 846764701211852940) (lf 4698177544) (lf 141303419314353) (lf 16913399920)) (node (lf 100617059360903) (lf 132506252353681) (lf 141304291885296) (lf 100617059360903))) (node (node (lf 13221666949) (lf 1080961229026328744) (lf 123710025162959) (lf 1474584)) (node (lf 14161240211) (lf 8523341871) (lf 1925347) (lf 15302311990)) (node (lf 999887088542466190) (lf 6241787981) (lf 1859763) (lf 999887088542466190)) (node (lf 8560118009301034123428) (lf 990910679573217428) (lf 3293463) (lf 8560118009301034123428))) (node (node (lf 1122313) (lf 846777897163571364) (lf 53332689952801) (lf 12214255651)) (node (lf 47832447000599) (lf 1614019) (lf 9298240007368015970476) (lf 15034122336)) (node (lf 303139) (lf 7449747535) (lf 141304224768221) (lf 303139)) (node (lf 4094009381) (lf 9076798002144061571270) (lf 3326271) (lf 4094009381))) (node (node (lf 9731940485) (lf 135802505322663) (lf 130307497435301) (lf 16107462768)) (node (lf 17593863946248) (lf 6912925767) (lf 131407143362735) (lf 15772418144)) (node (lf 125906229436549) (lf 6510223439) (lf 8523595838) (lf 125906229436549)) (node (lf 7449468967) (lf 16846119067) (lf 3277149) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 7583703081) (lf 1826911) (lf 14228258832)) (node (lf 7674638247921714299016) (lf 12685107381) (lf 9076843046387410583718) (lf 14362771542)) (node (lf 990895282450497676) (lf 181425459019852) (lf 8892402629997261095088) (lf 990895282450497676)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 3187075) (lf 6715398561535624495238))) (node (node (lf 2617319431) (lf 12282405043) (lf 15101321423) (lf 14362001432)) (node (lf 12147925139) (lf 140200551866551) (lf 200118431744044) (lf 16912924726)) (node (lf 999903581216882830) (lf 14027432133) (lf 17114783959) (lf 999903581216882830)) (node (lf 385069) (lf 1761367) (lf 3326245) (lf 385069))) (node (node (lf 22541666164741) (lf 846777897163456660) (lf 141302345490649) (lf 1736739)) (node (lf 12282159251) (lf 1613893) (lf 69826572574799) (lf 16107864176)) (node (lf 1466531) (lf 7449862223) (lf 141304224653501) (lf 1466531)) (node (lf 15906250925) (lf 9076798002144061472918) (lf 3293509) (lf 15906250925))) (node (node (lf 11610988677) (lf 9076626847213796245654) (lf 1062975421309026468) (lf 17046986878)) (node (lf 1794203) (lf 12027736550504854511622) (lf 9372026984762365821102) (lf 15436906598)) (node (lf 56628540153895) (lf 7583965261) (lf 140204578824383) (lf 56628540153895)) (node (lf 16040468655) (lf 123709890978005) (lf 3309933) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 16980353243) (lf 3342703)) (node (lf 113809185431687) (lf 12416614568) (lf 7382818854) (lf 117659019165736)) (node (lf 14832378011) (lf 963883583311200390) (lf 62129789829168) (lf 15772467302)) (node (lf 88859811120685952352403462) (lf 62128917192721) (lf 9445881521099197104318) (lf 88859811120685952352403462))) (node (node (lf 10000343173) (lf 132503030849705) (lf 69825498701903) (lf 15771762704)) (node (lf 1543675923) (lf 16980091061) (lf 132506789404841) (lf 16107602032)) (node (lf 10403111055) (lf 1794255) (lf 2023651) (lf 10403111055)) (node (lf 26391030841352) (lf 14698569875) (lf 3293443) (lf 26391030841352))) (node (node (lf 13355786375) (lf 12550824083) (lf 140202699579599) (lf 16107044888)) (node (lf 14295670933) (lf 17114325167) (lf 139104396091565) (lf 1867971)) (node (lf 6509830161) (lf 13758931085) (lf 17114833147) (lf 6509830161)) (node (lf 1925295) (lf 51682885550102) (lf 3162411) (lf 1925295))) (node (node (lf 2751602697) (lf 3691298838) (lf 9445746397716005191840) (lf 15033720928)) (node (lf 14429905047) (lf 125908377182341) (lf 132507192058063) (lf 126458199326806)) (node (lf 95119098552453) (lf 14966972615) (lf 1153060609606779068) (lf 95119098552453)) (node (lf 15906218125) (lf 15034163412) (lf 3195211) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 139103322218701) (lf 9663873040)) (node (lf 13892706439) (lf 12819325083) (lf 131407277777063) (lf 15771959336)) (node (lf 12684845197) (lf 4765294601) (lf 132507192107185) (lf 16108052592)) (node (lf 100616656707719) (lf 132506252353741) (lf 141304359002337) (lf 100616656707719))) (node (node (lf 11074117765) (lf 132503030833297) (lf 123710025195735) (lf 286744)) (node (lf 14161191059) (lf 8523341883) (lf 131957033566376) (lf 14228570166)) (node (lf 14966546575) (lf 1053962173398220994) (lf 2056403) (lf 14966546575)) (node (lf 128104984289447) (lf 121510599237781) (lf 3178773) (lf 128104984289447))) (node (node (lf 13355901063) (lf 99517816152213) (lf 9371954918371161194702) (lf 11275624488)) (node (lf 47830433718291) (lf 4161241120) (lf 139104127393965) (lf 2064579)) (node (lf 15100813457) (lf 1695823) (lf 17114816699) (lf 15100813457)) (node (lf 3288703013) (lf 135804250415255) (lf 3326251) (lf 3288703013))) (node (node (lf 92368171745412) (lf 135802505339063) (lf 15504023779) (lf 1925155)) (node (lf 18143619751945) (lf 1630279) (lf 132507191861423) (lf 139652339056726)) (node (lf 125905424130181) (lf 16040714383) (lf 69826438225983) (lf 125905424130181)) (node (lf 4228259887) (lf 16846135515) (lf 3342667) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 62125695672361) (lf 14832804045) (lf 12080775184)) (node (lf 97316511015053) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 12215287862)) (node (lf 990879889287708812) (lf 5369282568) (lf 132506789224625) (lf 139654083887216)) (node (lf 127005875364007) (lf 1080978823360118928) (lf 141304291786976) (lf 127005875364007))) (node (node (lf 13221798021) (lf 1080961229026328720) (lf 140202833862871) (lf 12214255640)) (node (lf 7748434236364146507923) (lf 69823216705591) (lf 2056427) (lf 126456051843126)) (node (lf 999903581619568790) (lf 7315529805) (lf 1728691) (lf 999903581619568790)) (node (lf 8560081976655523119240) (lf 972894631594852500) (lf 3326241) (lf 8560081976655523119240))) (node (node (lf 22541666164743) (lf 846777897163571348) (lf 53332622934048) (lf 12215148598)) (node (lf 47832446984211) (lf 1630403) (lf 1957999) (lf 1867988)) (node (lf 319523) (lf 6375989319) (lf 141304224768189) (lf 319523)) (node (lf 7315365933) (lf 8191327264458147414166) (lf 3350935) (lf 7315365933))) (node (node (lf 95117487743109) (lf 7010591510958326464662) (lf 1062977070778040516) (lf 2064419)) (node (lf 17593863929864) (lf 5839052807) (lf 140203773255855) (lf 131956428636256)) (node (lf 6641602578041397330052) (lf 7583965263) (lf 69826371108926) (lf 6641602578041397330052)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3211615) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 53332690034775) (lf 117657408552976)) (node (lf 7674638256168252850316) (lf 139100906021045) (lf 9076870068535266164902) (lf 15033860192)) (node (lf 990895282853150860) (lf 1695949) (lf 9445818464107209818288) (lf 990895282853150860)) (node (lf 8486285992611741450374) (lf 14698586323) (lf 3195139) (lf 8486285992611741450374))) (node (node (lf 2617434119) (lf 12550840499) (lf 17114603743) (lf 15033171992)) (node (lf 14295408787) (lf 17114325179) (lf 139104396091621) (lf 139650191573046)) (node (lf 1318945) (lf 14832771277) (lf 17114783927) (lf 1318945)) (node (lf 1342104577880981538) (lf 52232641372183) (lf 3211559) (lf 1342104577880981538))) (node (node (lf 1677795333) (lf 1499191) (lf 141302345474265) (lf 1736867)) (node (lf 14429642899) (lf 178125984538628) (lf 69826572574767) (lf 2064596)) (node (lf 1859747) (lf 4058707078566841466894) (lf 141304224522429) (lf 1859747)) (node (lf 12684992677) (lf 9076798001593970114710) (lf 3342661) (lf 12684992677))) (node (node (lf 13758472325) (lf 9076653869361651826838) (lf 1062977070777794724) (lf 12080971816)) (node (lf 14698111123) (lf 127008023109831) (lf 9372022478413690945710) (lf 1925348)) (node (lf 56627600613383) (lf 62128917192781) (lf 140203773386943) (lf 56627600613383)) (node (lf 12819226791) (lf 139103322218715) (lf 3342701) (lf 12819226791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9fa38dc2f50781 0x97213bc2770a56 0x9fe06181710546 0x126238ec23d04f5) (w 0x3c238fc52b0a6a 0x13642b9472181aa 0x5b40b284d28e47 0x14dc1d5834504b6)) (q (w 0x10f4219832e8e4b 0x1ca629783b48e4f 0x151c2b1472b8ac6 0x1cbe29e83d88e5b) (w 0xf5e1eb852907b9 0x1a9c35484bf0d41 0x1b7c25f86d687bb 0x18342f347318dba))) (q (q (w 0x1cd62a385668e67 0x163c2a382a50acd 0x1ce616282768e6f 0x1cee29f82c504f5) (w 0x72a39ec5470ac9 0x1cfe0b2816d0dfe 0xacc2ba474182b2 0x1d160c980528e87)) (q (w 0x95a3a3c58f0e69 0x12e42b447498a56 0x12fc2b5474b87f2 0x16a62d485b48e9b) (w 0xc742e685fb0bd9 0x63c13e45b5837e 0xd6e1ad83c08e9f 0x173e0df85ad0b9d)))) (q (q (q (w 0x9ea3a8c39d0769 0xa9c2b347538a7e 0x1d5e20c83b48eab 0x72a3acc41d08b1) (w 0x13142b5475b83b2 0x623afc41b0ebb 0xacc168476181f2 0x10642a387548ec7)) (q (w 0x1d9e07c80b68ecb 0x95a3b4c0bf048a 0x62413b476b854e 0x1dae11e876a8edb) (w 0xaf40e5476f818e 0x14a429b827c857b 0x1dce2a483f68ee3 0x6fa3bac40f08c5))) (q (q (w 0x102c3a345cd8b9a 0x1dde20987548e8f 0xe9e1d380ff07ed 0x1de6263822d0a45) (w 0x98a3bdc54504f9 0x884169477d8566 0x14e42aa83b48eff 0x1e062a885388aab)) (q (w 0x16023c1c2dd0625 0x19c30747858a8e 0x11ec0f184d48f0f 0xa940e541e388ee) (w 0x14c42c54789853e 0x1e3621283c08f17 0x1e3e07e840707ed 0x11e23c8c23f0395))))) (q (q (q (q (w 0xaa40e547938992 0xa3c16447958542 0x16aa3cbc13b026a 0x90405b45ab8b5a) (w 0xaec0ef81ca8b5b 0x8f438e825904ae 0x1e6e12185388f33 0x47a3cec2430395)) (q (w 0x152429c479f8186 0x1e8e1c0845a8f43 0x1e9629081dd0a31 0x3d23d3c54f0395) (w 0xdcc22d47a98196 0x168c2d080048f57 0x168e07d81368b43 0xc523c0c3a30f01))) (q (q (w 0x173c30347ad80d2 0x1ec606580f08f5f 0x9ea3d9c3730a39 0x1e760ad81970f3a) (w 0x14e23dac23d04a9 0x72c3ce82430522 0x72a3dbc19702b6 0xe0418b47b9831a)) (q (w 0xb7423d47bb80d2 0x172c0df47bd82c2 0x17a62f4831c8b97 0x1efe151829d0395) (w 0x11143e0c0fd07ed 0x77c12b47c38a9a 0x1a403286148f8b 0x1f2626584788f8f)))) (q (q (q (w 0x166e2ce859b0009 0x1e9a1e3c0cb078d 0x34407a459d896e 0x1f2e07e832e8f4f) (w 0x1eba3e6c5470b05 0x15d40fb84e1055e 0xfe41da47af8ae2 0x140c22c47cf8172)) (q (w 0x1f46173847a8a07 0x4623e9c2c50b15 0x1e404f47d581f2 0x46403a87608faf) (w 0x1d861d883ad023e 0xeea3ecc22f013d 0x109434a47db85ce 0x91429c47dd8d0e))) (q (q (w 0x2fc3b347df8742 0x1da61d087688ecf 0x4623f0c2bf0b15 0xe741ec47e381fa) (w 0xa5414985388fcb 0xc7439985f68527 0x153c3f04295885a 0x1cce10d82d28bef)) (q (w 0x4ec09b836b0f95 0x11e23e5c2d70e4e 0xeea3f0c47b068a 0xd8423247e785ba) (w 0x1fae03481a68fd3 0x159429881d904a9 0x24409c47ed83ba 0x1fc604480a08fdf)))))) (q (q (q (q (q (w 0x47a3f9c4d90ae1 0x13cc0e547f580f2 0x1fe621a83d48fef 0x1fee1d1842f07a9) (w 0x151407083a507b5 0x1ffe21f85848ffb 0x2006027805104f9 0x1262401c36909f9)) (q (w 0x1a94393480588de 0x10e423547278d32 0xe2421a846a900f 0xf6c248827c9013) (w 0x20361c283189017 0x9e2407c0890415 0x135c2b84811832e 0x205607d82969027))) (q (q (w 0x4623f2c3e10fc9 0x12fc2b2481781f6 0x206e17a83c49033 0x12723adc1fb0eb5) (w 0x1504250481d808e 0x16ae2d58004903f 0x1272410c53b0931 0x208e23784a30a82)) (q (w 0x9f2412c0670631 0x22409d48278336 0xaf616182bc9053 0x9e2415c17504b1) (w 0xb0c2c1882d8406 0x9f2417c53f0a8e 0x20c611e871d03fe 0x20ce292854b0396)))) (q (q (q (w 0x96241ac5430e39 0x10dc39747c58f8a 0x20de26c85068e5f 0x20e610e821b0c51) (w 0x4ea41dc28d0a71 0x20f616082770402 0x1e6241fc02f023d 0x20bc3c447999062)) (q (w 0x12404c482f847a 0xe143074841808a 0x211620583b49087 0x1672423c46f092d) (w 0x21262c4858509da 0x16740e582bf0b09 0x161c29285889097 0xbc0f081788b0f))) (q (q (w 0x574124458982b2 0x154e25b85528493 0x13ea27fc4b309fd 0x12cc27c44fb8966) (w 0xc2616b830889f3 0xea2183c2d7060d 0xb5417443a985b2 0xbae16a82ea85d3)) (q (w 0x672176c2d505d9 0x56c0cf419d82b6 0xc2e16b830a833f 0x134a27ec4b309f9) (w 0x12c426a44d38962 0x134625884d089ab 0x5da0bcc15902f1 0x5643ad417782b2))))) (q (q (q (q (w 0x200e25988028eb7 0x61a0c1c1570305 0x55c0c2418782ae 0x58e0aa8162830b) (w 0x1e723f6c2a50fd9 0x5343e5479d8a86 0x1c9625887248f97 0x1eda1adc42b06b5)) (q (w 0xb543b047b78a86 0x169e2d380048ec3 0x122cfc59f0009 0x171c0df40058b4a) (w 0x6fe2e481be8b4b 0xc722e3c5e50639 0x17ac18e45c98bce 0x179e2f6831c8bcb))) (q (q (w 0x169218ec5ef0639 0x182c2e345a58c16 0x167e306859e8b8f 0x17220dfc60d037d) (w 0x18242d845c98c1a 0x170630485c08b63 0x17822edc6090bb5 0x180c00245e18c12)) (q (w 0x179630185e4800b 0x178a2eec5fb0bb9 0x17ec2d345e38bf6 0x179e2fd85e68b4f) (w 0x16f22eac5d70ba9 0x175c2e245bd8bae 0x16de2eb85b68b8b 0x622ebc6cb0031)))) (q (q (q (w 0xb6400c4325864a 0xb5616a801885b3 0x622f5c6590031 0xb6c00c42d785ae) (w 0xc86190801885b7 0x62195c32b0031 0x1b1c00c45ed8d06 0x17ee36080188bdf)) (q (w 0x62301c6cf0031 0x1b3400c46098da2 0x183636180188c17 0x6232cc6ad0031) (w 0x18e400c46838d92 0x1ab636280188c73 0x6234cc6990031 0x5c19740198c36))) (q (q (w 0x186e32d832e802f 0xcba006c00d065d 0x19c430d40138026 0x175e33885d6865f) (w 0xb6a2f5c1530bd5 0x193c2f642db82be 0x17be33485ee8bdb 0x180a2fdc65f0bf5)) (q (w 0x19f430446038cf2 0x182e33a860a8c13 0x1962306c6630c19 0x19b4341461b8cae) (w 0x18e631886388cb3 0x1a6232dc6670d59 0x184c00c46718ca6 0x184e3ce82768033))))))) (q (q (q (q (q (q (w 0x5e2341c14b0ec1 0x5e612c87c50052 0x64434cc5430939 0x13041c785188d5b) (w 0x1b0e0f285668d83 0xd1429786c589a6 0x1b1e39583b50776 0x1a8a364c2bd0ea5)) (q (w 0x136435146cb85ea 0x88416846cd8d4e 0x1b460b582588d9f 0x1cae3b8818f05b1) (w 0x118a362c6c50ac5 0x64424c44638712 0x6a23b0c4e50ea7 0x210413e477180c6))) (q (q (w 0x15ca3cec54501d2 0x14b425087c589ae 0x1e8e0a287a29083 0xc62426c03304a9) (w 0x10741ef484f8702 0x214e2a3858490a3 0xa6a42ac4d70a0d 0x168214dc5a50ba6)) (q (w 0x1a407b45a5819a 0x215e21085748ba7 0xde61bc837f0639 0x36a42cc0bd0bf5) (w 0x142a002c0050b66 0x20522d9c45b0e96 0x9840d3474b847e 0x874169426181ea)))) (q (q (q (w 0x55c0aa81a290b7 0x110c1d1878e90bb 0x37c05b478f8a92 0x2f407c8241074a) (w 0x179c2fe84bc90bf 0x218606682648bfb 0x214a130c06904c1 0x134a431c53d0896)) (q (w 0x112c2c548658692 0x21a61c085b290cf 0xfea435c54b0acd 0x15a22f8c5c70be2) (w 0x1a40d4486d8832 0xed2438c16110df 0x159a439c419018e 0x4c30448758692))) (q (q (w 0x141243bc713001a 0x1e404c48798972 0x3442d2487b8106 0x21f603480f48b4b) (w 0xed243fc3810a11 0xc417548818172 0x31c08f83b9068e 0x221629e858a9107)) (q (w 0x220a443c0850141 0x47c2c4825b0a6e 0x7bc0f885729113 0x96c11e82849117) (w 0x16bc05d488d84ba 0xb0440745af8b36 0x223e2c68784901f 0x180a448c2c510a5))))) (q (q (q (q (w 0x9a2449c0e901c2 0x6920f6c1ef03da 0x556034815702aa 0x115a44ac1611119) (w 0x1a40d24897828a 0x226e27285209133 0x22762a280e70501 0x223244fc17b1131)) (q (w 0x14c42b348a1854e 0xfac14a48a384b6 0x229e1ce83b8914b 0xb3a454c2a70ad1) (w 0x1a418b48ab8532 0x36e2d480da915b 0x109c22c83550ae1 0x16a605385ae86ab))) (q (q (w 0xc62457c03705a9 0x65c14048b18706 0x22d606085ee9167 0xe74153814b1105) (w 0x1e9e02b87a6916f 0x22da45cc0210349 0x188c36b87030832 0x13942cc48b78436)) (q (w 0x229a45dc5850b16 0x2e42e948bd85ba 0x23060648602917f 0x2252461c19b0501) (w 0x225607b81a90172 0xee2462c37508b1 0x15d2463c39d018e 0x56445748c98556)))) (q (q (q (w 0x22560d08894915f 0x1cf2465c4270ae9 0x27a466c2a5098e 0xdc2467c08b071a) (w 0x22c1c684e705fe 0x163439a48d18892 0xa64034889491a7 0x225645b814505a6)) (q (w 0x22de10782150b99 0xb42450c0c71141 0x65c24c48d5856a 0x163446648d789d2) (w 0x225644a86e491b3 0x5c00680130c19 0x14b42c548db8dd2 0x233415e858491bb))) (q (q (w 0xf7a466c5470b1a 0x152c2b448df873a 0x125c10181ca91c3 0x131c296854b093a) (w 0x27a471c56b0ace 0x13a424f48e580ea 0x1e24263856491cf 0xb7418a48e98396)) (q (w 0x23b600682ea91d7 0x179a424c2c71091 0x17a2477c4270842 0x10b2210c4270842) (w 0x5c43b442d87d6 0x112c37048778e26 0x23ce1c1845891e3 0x23d60ae815904a9)))))) (q (q (q (q (q (w 0xf7a47bc53104b1 0x127247cc0cb05de 0x45247dc3df0a66 0x27a2c4c25b0b12) (w 0x4c30548fd8452 0xb5a47fc70f002e 0x11241ea49018182 0x213642682569207)) (q (w 0x154a482c20709f5 0xe9416c490787de 0x242e03d811e9213 0x243626284150e59) (w 0x243e1148089013d 0x244627682c70b05 0x95a408c2c11021 0x262489c0c70f7e))) (q (q (w 0x19445849158106 0x1a2c14186b49163 0x7b60f682d0922f 0x96a48cc15704cd) (w 0xd14175491b818e 0x247e05e861a923b 0x1d82490c18904f1 0xf4c1834761894e)) (q (w 0x23ca1e9c04f06ce 0xacc16749238286 0x249e0658276924b 0x4dc09a82050125) (w 0xf02049c3270866 0x102c1dd4205883a 0x24ae25f85629253 0xc1a413c543104d)))) (q (q (q (w 0x11440e492d86c2 0x24be0ca8276903b 0x1212498c38108b1 0x15a2179c4db05e6) (w 0x5cc23c49338996 0x11bc23c49358986 0x20b6103882c926f 0x24e606e80e30bd9)) (q (w 0x67a49dc39d07b5 0xe04285493d809a 0x33c06985aa927f 0xd7a4a0c31d0786) (w 0xbc626e82f106b6 0x20321adc3e10ea1 0x102c2b5435f80ca 0x2036061882a8ea3))) (q (q (w 0x45a49dc0e91275 0x98a092c1250256 0x3541e2412b82ae 0x251623785389287) (w 0x251e1d980350769 0x97412b8241115d 0x252e0a280f09293 0x161a4a4c9490771)) (q (w 0x82409d494d89da 0x25460a78464929f 0x164c4a9c39508d1 0x255e048813a92ab) (w 0x256629d84e50b01 0x161a3f4c4350fd1 0x2576275895b8876 0xee24afc54107b5))))) (q (q (q (q (w 0x10f44ab496188ea 0x258e21f858692af 0x2596275844d0b0d 0x259e1da8343076d) (w 0xf624b4c21b05a1 0xf7a4b5c3d5009e 0x12fc23c496d81ca 0x25c6174847a92df)) (q (w 0x119a4b9c04d07b5 0x19407a4975829a 0x1604482858492ef 0x25e620c83ba920b) (w 0xf7a4bdc17b04d1 0x14bc2b3497d8602 0x1494297896a92ff 0x18e03180f69303))) (q (q (w 0x13524c1c1fb0a3d 0x11bc23d498583ce 0x262621e8464930f 0xb324c5c42f0ee5) (w 0xd942c3498d8566 0x534232436386c6 0xacc132498f8822 0x8841c285089323)) (q (w 0x26560f284d49327 0x1d324cbc21d0a11 0x22ac4364999854e 0x266e277851a9157) (w 0x12624cec30907a9 0x51c367499f833a 0x268e16282809343 0xa024d2c5930e99)))) (q (q (q (w 0x16342b149a78a8a 0x1f4a4d4c547097e 0x102c1d947d38a7e 0x26b62c7872c9357) (w 0x64413e49af8816 0x26ce11e82589363 0x95a4d1c53f1345 0x5b44d949b58506)) (q (w 0x1e2c4d149b78506 0x1224242817b09ae 0x3400b85fa8f17 0x1d2a4dcc6db0026) (w 0x16743df874b857e 0x26ee11782290396 0xf5c1ec83051211 0x20c3a249098a82))) (q (q (w 0x1ec08b4745860a 0x7f427e49bd8822 0x27062a18278937f 0xc1a4e1c53b092d) (w 0x271624c849b0a82 0x127a3cdc5430f35 0x5da4e3c4e50a76 0x11bc35649c9806e)) (q (w 0x72c3ca88e09397 0x4c00b863891c3 0x16b24e6c645001a 0x262a4e7c3a10182) (w 0x72a4c5c3ff0746 0xb0415d87891266 0x14a42c787fe93a3 0xa2c0e549d38a5e)))))))) (q (q (q (q (q (q (q (w 0x27562b3856303ca 0x23fe387800d11fd 0x1b40b3822b036d 0x2766266847c93af) (w 0x13ea4e5c4a51395 0x17aa4edc20906de 0x32436849dd8186 0x1d3e074874e8da3)) (q (w 0x193242ec21d10b9 0x39c13e415582aa 0x1dbe141876e93bf 0x18bc0aa865d0cee) (w 0x19762a1881082ab 0x6e60b580270371 0x20460c482c104ed 0x19ea402c1971009))) (q (q (w 0x10dc42949e18efa 0x4ac33d82ab0a7a 0x27824f1c1570efa 0x55432a81570b1e) (w 0x99c06a866093c3 0x18bc4f0815713c6 0x1f224f0c1550caa 0xacc32a49e382e6)) (q (w 0x55432a812b02aa 0x4ac155886293cb 0x139429d87cc90c7 0x354431866093cf) (w 0x55c3be82670cf6 0x218e0aa86550c5e 0xfe425c82990ad1 0x51c22d850b05a6)))) (q (q (q (w 0x1e424f4c221070e 0x54c12e825702ca 0x2ac14b47918cde 0x59412785eb0396) (w 0x93e337815302d6 0x17ac24684950371 0x95429b824107be 0x1d120dcc791049e)) (q (w 0x1e240dc424f80d6 0x121c33584f3049e 0x14f4225858b09ae 0x55c31780d50cc2) (w 0x2464065866f02a6 0x4ac42e864d0556 0x55432a89e90c22 0x218c2a3858d0ce6))) (q (q (w 0xf7a0dcc9e10cca 0x2772249c5390926 0x92e1258493074a 0x124c0b583a50bd5) (w 0x12544eb449384b6 0xf7c2f581cb091a 0x124c29b8241047e 0x13cc12787890496)) (q (w 0x162c26b84870cd6 0x354330853d0896 0x27a430881b90c5e 0x4ac42e82ab0c9a) (w 0x151c33989190196 0x19bc0a981570b1a 0x278433281550caa 0x279433d412b90c6))))) (q (q (q (q (w 0xd14174412b8256 0x4ae095867682a7 0xc1a0aac18d11cd 0x6e624c815786d2) (w 0x79c269424b8d5a 0x10642b3448d8696 0x17ae29783b88927 0x1fc2249c5470925)) (q (w 0xcd41fd4611844a 0x193621288968c5f 0x205232ac5431009 0x32c1e146618486) (w 0xb4a332c42504ee 0xf84422466b828a 0xe043c1466f873a 0x154c29c4673914e))) (q (q (w 0x4ac328467781fa 0x194620e89308257 0x279a33dc34b1309 0x14ec3b047458b1a) (w 0x1e0e2a2893a8ec3 0x93a3a7c5450e9d 0x5444de424f81ca 0x55625381548f23)) (q (w 0x21023f8c53f1199 0x150c40548058a4a 0xbc621582f09017 0x1ca215c53b1175) (w 0x8ea038c071000e 0xe62039c2390382 0x127a11cc39b063e 0xbc211dc49b0a4e)))) (q (q (q (w 0x104c4cc42f186ee 0x228c29789608733 0xa9c20c85670ad6 0xdc48e439b818e) (w 0x228c2b5852f0772 0x106406382a70eaa 0x126e0348786806f 0x15ac24fc48d023d)) (q (w 0x5fc02b81a48f0f 0x21062c78784902b 0x15aa42ec59112a5 0x33c1e24863868a) (w 0x119a466c2f51177 0x14fc44848e787c6 0x246614482629123 0x121249dc1f1090d))) (q (q (w 0x354079448585ea 0x151c29f853892a7 0x2406064890092c3 0x138a4c2c0d704cd) (w 0x73c0b141f583ea 0xe041c18628937b 0x2786279858a93bb 0x14ec25084b30fed)) (q (w 0x279620985688fef 0x279e29e843707bd 0x27ae1c7841108d1 0x17f24f6c3e11355) (w 0x27be282850903a6 0x1fba4dac23d1369 0x10a42b847ef858e 0x27c60a781348ae3)))))) (q (q (q (q (q (w 0x27ce1c8838b0019 0xee24fac58f1121 0xcd422b49f78a66 0x4ac3d749f988b2) (w 0x166e095859a8f5f 0x16aa2cfc12b0b3d 0x4ac2d045ab8256 0x169e09585a68b43)) (q (w 0x173a2e6c12b0b99 0x4ac2e545cf8256 0x6fe09581be8b97 0x16d2002c12b0009) (w 0x4ac45b45b58256 0xa6e095829a916f 0x16a22d7c12b0b5d 0x4ac2d245a98256))) (q (q (w 0x4ae09589408b4b 0x6124a0c0bf0bd9 0x17d24fdc5a70b86 0x18022f2c62f0bca) (w 0xd6417b84e10b42 0x12621acc71b0f1a 0x17d62378191094a 0x60a300c20d0f65)) (q (w 0x196a317c5cb0b82 0x1bd400b800d0026 0x218e1a188628f67 0x191a4fec5310ac5) (w 0x79408f48439086 0x56c3dc41e783ce 0x27fe14187b48f73 0x15040c983050939)))) (q (q (q (w 0x108c20f85e89403 0x7c60f884e09407 0x1b42270c5431361 0x3241dc46d18506) (w 0x28160c884a09363 0x281e25884b70ac9 0xc1a504c17b0941 0x150c3a94a0b808e)) (q (w 0x283625184988ea7 0x12cc24c8051092d 0x1a44a94a0f896a 0x25b6182896c9423) (w 0x69a509c3070941 0x102c3964a1582fa 0x9e449e827a942f 0xe742a28538927b))) (q (q (w 0x286611e84b5096e 0x1a3a50dc2ef0475 0x12640bd81910fd6 0x287625a84b30a86) (w 0x128414082ef078d 0xd417443c78a86 0x11e44e48476943f 0x288606b83c29393)) (q (w 0x6741068a1d0c89 0x283e24c81c7141e 0xe5428c85930e21 0x8d450ec4b30962) (w 0x288e0e381c30466 0x2896027804b0f2d 0x289e0d380690c89 0x134024814b0275))))) (q (q (q (q (w 0x1504164819d089e 0x125c11d89c30a86 0xcb419481c90966 0x70c1198a23096a) (w 0x52c5124a29838e 0x10943a14a2b838e 0x5ec51589c4945b 0x12cc1de877d089e)) (q (w 0x288c25a832d0652 0x1c4c51481c30466 0x267a511c1c70d72 0x288c3748541060a) (w 0x28a425a81c70966 0x267c2a18a0e933f 0x289a4cfc4b3096a 0x267c29d849902f6))) (q (q (w 0x1a3c10684b50966 0x283e0a28644933f 0x1bfa511c40d08d1 0x8d44cf8a298946) (w 0x1bfa4cfc1c70386 0x28be4cf8a2b894a 0x71c37f874108f1 0x72625a84b10392)) (q (w 0x1d0625a84b30ea5 0x97406180bd0bad 0x162c15582cd0532 0x83425984b70a76) (w 0x267c0d581ad0326 0x1d4e3be8712835b 0x27120d6c17b035a 0xacc168813f144a)))) (q (q (q (w 0x126411d853b0e26 0xca40e384b3035a 0x1a9412f820d096a 0x27b20d6c99f1456) (w 0x17d437f49c5873a 0x6b435c84b30a86 0x8f435241ad933e 0x6b4177820493db)) (q (w 0x6b2102c3050dd2 0x12640bd87530896 0x28bc2a084b3096a 0x6cc4f6880a944b) (w 0xf4451286b90e82 0xf4c10283070792 0x6b60d6899f0652 0x12d425985431409))) (q (q (w 0x12cc517823a840b 0x6bc4e1875287a3 0x81435c83d102f6 0x6b44cf84b50966) (w 0x81638d86e8835b 0xacc0d687230e0d 0x189c0a0864487a3 0xb441e8870f0462)) (q (w 0x1c3a1e8c20d0566 0x1c1c31382310e46 0x206c3834231835a 0x72435243d3835a) (w 0xacc43387128393 0x202e11e82788e83 0x250a40dc0cb1035 0xaac3a0486785ea))))))) (q (q (q (q (q (q (w 0x1c4a3a0c4b3096e 0x1d063a082b30a7a 0x10824cfc0e704ed 0x287437a44218b42) (w 0x71c0e18233046a 0x5f43be4a058392 0x29c0108004943b 0x6a407a80f702fe)) (q (w 0x5140348a15034e 0x8341de8645144b 0x1c1c0e4868f140a 0x109438d4a2b835a) (w 0x281451586e9145f 0xa02502c1ad0e0e 0x3d44f682ab0196 0x8340a2806905a2))) (q (q (w 0x1a3c50287130a7e 0x1462515c6450392 0x12c425983950b22 0x12c423c86fe9463) (w 0xaac1314a33896a 0x68c0b08a32946b 0x83451586b902fa 0x1bd40d687070d1e)) (q (w 0x8d450287131462 0x71c0e181c90466 0x14f420e8204940b 0x12cc25b85830b0e) (w 0x28ae0a282d0840b 0x8160d682050e0d 0xb3414c8a070e21 0x8341028a078556)))) (q (q (q (w 0xa6443686da840b 0x12c425b859905a6 0x14545078451041a 0x1c42102ca05040a) (w 0x283e10286f50b1e 0x12c425b84130ac5 0x81437a8a0f0e22 0xacc4cf86b8840b)) (q (w 0xf44389499f8556 0x14ac12a43d1840a 0x5f41028752941f 0x6b438383d10d1e) (w 0x12ac40c871087a3 0x8d428a81ad096e 0xa6450281c70386 0xa1a3a9c20d059a))) (q (q (w 0x267c0738281047a 0x81438987530556 0x1d4e1e886b90a8a 0x1d4c0d989ed13bd) (w 0xf4435c8545140a 0x1ed4438868e8ea7 0xb340a082990462 0x9dc155864505a2)) (q (w 0x267e1028713041a 0x32c3a983d30dd1 0x281c140499f933e 0x6b4383820d1036) (w 0x70c0d982350a2a 0x1d4c374899f038e 0xf8c23549df940a 0x281411a85170a2a))))) (q (q (q (q (w 0x70c1198753029e 0x107438d4a07838e 0x6b43838a071463 0x288a503c7530dd2) (w 0x6b43838a071462 0x281411a85150a2e 0x8cc3a986e9029e 0x175a28ac1c70386)) (q (w 0x20c04b82990f3e 0x4ec16983f901f2 0x113c0a2864d026e 0x9cc28a814b0dea) (w 0x8cc32289df04de 0x71c0e1899f0366 0x2814106832d0652 0x1d4c37482050e26))) (q (q (w 0xaac49340978d4a 0x25411882348467 0x1c4c0e181c7046e 0xf4435c4095840a) (w 0x27b435c4097812e 0x6b4383868f143a 0x25e04b82050e26 0x281404b84a90dfd)) (q (w 0xf4c49386b8835b 0x6b404a82ab0566 0x1d4c37482050e26 0x25650280970366) (w 0x11e204bc05112e5 0x12d425881af0356 0x1a3a0d5c6ff012a 0x5ec10681ab144e)))) (q (q (q (w 0x173c3034095812a 0x6b621289308357 0x16ba0d7c04b0611 0x17c2d241c38046) (w 0xce0198176838f 0xb7a102c0230b51 0x1192118c5ab0bbe 0x103411bc43907c2)) (q (w 0xbd421483c084df 0x91406e87668653 0xe54313432d8742 0xf460a281410dea) (w 0x12c425b82af1155 0xc6419c845a87a7 0x22dc512444f86f6 0xbe406d44b591de))) (q (q (w 0xb3c18a88b70566 0xee414c82dd05a6 0x12d422b83f90ad2 0x1ba436d839d07a6) (w 0x1c4c25884b7145e 0x3dc05380b90b1a 0x1a3c034844f01ea 0x164c37a8645028a)) (q (w 0x1c1a06dc70f0e22 0x36e38780db1452 0x116402080230841 0x14741b988ad0632) (w 0x3dc053844f01b6 0x1bd40a2806901ea 0x12cc2c685930e26 0x191438780950962)))))) (q (q (q (q (q (w 0xa6a06dc68f0e22 0x6a414481d5056a 0xbe610d82d305a2 0xbe43898a170db5) (w 0x1c441ca86270936 0x36c28f83d10d1e 0x1c3c04a84b10966 0x24ac37f42f98c8a)) (q (w 0xbe437a845b07f2 0x36c28f837307a2 0x25425884b3096e 0x25638886450e1e) (w 0x36e37f84a90391 0x17c02c859f0ba1 0x36c38741c98446 0xabc2b94095812a))) (q (q (w 0x12dc15389e481b7 0x1c4437a86a50962 0xbe603480f28447 0xc621e8c17d1131) (w 0x87449f43d380d2 0x12ce10e850a8843 0x16aa25ac21d0599 0x99a28ac0cf01a6)) (q (w 0xed228bc0d502fa 0x137c2e5451f87ca 0x1746141871c8b57 0x24c22ebc04f060d) (w 0x2541118645028a 0x14240e985048c4f 0x1a3e1fc87a283a7 0xf413346f58ad2)))) (q (q (q (w 0x17c43d146ff81aa 0x107c21180950c8a 0xfe445446278c4e 0x12c425b837f08b6) (w 0x88c32281450c4e 0x1bd2313c0950e22 0x12dc3a082cf0532 0x19140a280950962)) (q (w 0x189c3748a190d72 0x1a9411187110db6 0x6fe0df85be812b 0x88e1a983570625) (w 0x161a0dfc1bf0309 0xabc2e643578b32 0x1f6a258c8ef056a 0x1c6c3d744b7818a))) (q (q (w 0x19160a389688c4f 0xd4e1ae83530a11 0x27d2352c1410d9d 0x163c42946b9887e) (w 0x124100819e8d9f 0x268c16280498276 0x164c3bb46db829a 0x1b6e21f86da8dd3)) (q (w 0x161a37ac43f10b9 0xe62383c2c50b22 0x8f44d143998b26 0x61a387c6bd0e32) (w 0x26f40d34711837a 0x1ae43554713834a 0x1d0634b86a90d3e 0x116a3a9c14501ed))))) (q (q (q (q (w 0xb1c3e64767828a 0x20ca3cfc53b09e6 0x66c24e47cd812a 0x1494464827a8fb7) (w 0x22a600e88b89067 0x22ae00e80210351 0x1acc3bbc58f0eed 0x54437a48b78a8e)) (q (w 0x22e614485748deb 0x128c272846f1385 0x249e29f828091df 0x84610b82110b95) (w 0x224210bc4130de1 0x56c13c493f8b1a 0x1394506496982ba 0x1a9a4b9c53b08de))) (q (q (w 0x16ea4cfc69f0b26 0x14b423b45bb8bba 0x14ec27988408bbb 0x27b6251847693bf) (w 0x1a9a06bc0d704c9 0x1a8435586a312e6 0x12260be848893eb 0x1a9c4f6c46f13d9)) (q (w 0xf7635086a307ba 0x184a0e5c0950395 0x2543db4613812a 0x1e6604a87988f6f) (w 0x1efa3cac0950f29 0x2540f147bf812a 0x1f2e04a87ca83c7 0xaf23adc0950eb5)))) (q (q (q (w 0x2543c442bd812a 0x212e04a884a8f13 0x1b22417c095105d 0x25400646c9812a) (w 0x4e04a8012801b 0x1fc200bc095002d 0x25447147f1812a 0x23a604a88e891c7)) (q (w 0x244a476c09511d9 0x2544e84913812a 0x275604a89d493a3 0x23824ddc0951375) (w 0x2544f948e1812a 0x25604a87b893e7 0x19b219ac3350625 0x19a433e867512e6))) (q (q (w 0xbdc1e247b982b6 0x3433840d981b2 0x281e0718276940b 0x134a0a4c14905a5) (w 0x234c2b4834b03ce 0x22dc35f44d3823e 0x283600b8602916f 0x134e153854709a5)) (q (w 0x3400b80130cb1 0x286616289c0942f 0x281600b80131409 0x289600680170bd9) (w 0x1e244a6c2c71299 0x28a616381ca944f 0x28324c3c4a5130d 0x17ba506c00d0026))))))))) (q (q (q (q (q (q (q (q (w 0x56412c4a2f81ba 0xb1c2c34a3182ba 0x28de0a684689467 0x278629d82c713c1) (w 0x28e600a800b0c35 0x3e40e5807d0c35 0x28e408f811901f6 0x163451388d29473)) (q (w 0x289e0b6898691a7 0x262490c2bd1241 0x47c0938795044a 0x1cd251dc075022e) (w 0x72a39ac58f0f2a 0x28e251ec227045a 0x72a51cc6570f2a 0x46403c8a3f81f6))) (q (q (w 0x1a02520c795023e 0x27fa521c6930d72 0xaec0e54a4582da 0x2340294a478582) (w 0x79c2b4418b8316 0x2f4061863883cf 0x292e22287b29493 0x129c272822d0a35)) (q (w 0x146e0098a24845b 0x72a270c23d09c1 0x61240bc795102e 0x261406b81f383e6) (w 0x281e0c78a06944b 0x72a526c2ab0275 0x38c32d4a4f852e 0x5945234a5181ba)))) (q (q (q (w 0x17d2529c78913fe 0x17d62a189cb1006 0x28e60c681931471 0x29562c9838908d1) (w 0x168e52385a30395 0xb04523879503cd 0x79e29685350502 0x126440182c1129d)) (q (w 0x12fc2ee494f8d5a 0x268a2eec92b0952 0x127252bc0f10196 0x276c09c41b98372) (w 0x1f260b487c894b3 0x1d2a52dc4e90931 0x29523a5c1cb0b3a 0x1ac43d4a5d887a))) (q (q (w 0x297e2c9892a90f7 0x298625f84a908f1 0x4ea531c4cb0395 0xd0c1744a6583f6) (w 0x11ec0a9847894cf 0x17c26f89fa94d3 0xd40a944df8ae6 0x1cfa0a9c47b08f2)) (q (w 0x1cfe12b825d047e 0x5a43dc22b10f5 0x96a535c4010822 0x13dc2c54a6d8546) (w 0x29c60a0897694df 0x212a539c41312e9 0x14ec42048499092 0x11bc530484b89e2))))) (q (q (q (q (w 0x3d4032861694eb 0x126253bc13f02a2 0x135c11d485590aa 0x4ec4ed858a94f3) (w 0x200640082d693b7 0x29ee06e80e30c05 0xa023bfc1410efd 0x6442fa8a7d8582)) (q (w 0x29fe21f89748beb 0x29e2540c0fd022d 0xe1c2844a7985de 0x8ac11281ca870f) (w 0x17d62a185f49507 0x47a39ac4130e69 0x296c0e54a858532 0x291c14085350486))) (q (q (w 0xe0c18b4a878a86 0x5543ca88e29513 0x238e3ca856682ab 0x2a2e0ac8a610ce9) (w 0x13d41b6836f0f2d 0x18e0a1806286df 0x29d2546c4f30931 0x131c1164a7582da)) (q (w 0x72c04a8a8c845b 0x139c43b4a8d8a76 0x131c0e54a8f89ca 0x152c46b856b1523) (w 0x72a549c5670a5a 0x38c1834a95857e 0x65c52e823b150e 0xfda54bc795029a)))) (q (q (q (w 0x19840e541018202 0x146627785188cc3 0x2a662a484070ad1 0x28a253cc17b14f1) (w 0x235c0e54a29857e 0x2a5a54dc52d0a96 0x2a5e3ca82a909d2 0x24da54eca470275)) (q (w 0x291c30949378946 0x298e2a58a628c27 0x15a42658a470cc1 0x15e02b80f48cc3) (w 0x15aa362c3410d89 0x298e3ca856714c6 0x29f2362c6c50ac5 0x77c23e4a7d832e))) (q (q (w 0x2a862b78508953f 0x150c52388b311c1 0x26264c484fc9167 0xea253ec54314f9) (w 0xa5c1f9c0b507e6 0x69a14bc2430f36 0x8245094aa380b6 0x1b42552c091011a)) (q (w 0xa0c27046d1847a 0x1fbe22687ee89c3 0x2a2a137c14d04dd 0x150c46b4a8b82be) (w 0x23ee2a088fa91af 0x1cfa3a5c7bf0e95 0x28c43cc473f91ea 0xdbe278836e8f33)))))) (q (q (q (q (q (w 0x24ea518c2011549 0x14c441941818302 0xe0018a249067 0x79a49dc1911471) (w 0x2c51d41e78a4e 0x5562538154944b 0x11d44a480071239 0x14c42b485370772)) (q (w 0x31c12e841904ae 0xe6c01b491d854e 0xe6e0a5887a806f 0x79a330c7950cc1) (w 0x52c51241e782be 0x214c4ef89d490f7 0x23a615f88e890a7 0x2a424a4c15b0f11))) (q (q (w 0x1e542b3856b0a96 0x152c3e481ca93bf 0x3da512c6610a5a 0x253a51cc14100ca) (w 0xa024a7c1910a86 0x168a51dc5250a62 0x234a414ca471052 0x23a43a24a91887e)) (q (w 0x2a962c685470f3e 0x138a39ec8750e79 0x3f409b41ab8356 0x21d60a080f489c7) (w 0x83c10a88b90535 0x22e60a28a2b059e 0x29be22682c714dd 0x1e5a553c38b08d1)))) (q (q (q (w 0x1e2439f479794ca 0x299627a83068e7f 0x1e341318a790aed 0xcf41744a79884a) (w 0x29e61598a789553 0x11bc49b81df1391 0x1d1411682bc83bf 0x57c3b0422d8b1a)) (q (w 0xaac2bb422d845a 0x8ec29a84d70502 0xf0c17780cb093a 0x1d8621285430f1a) (w 0xb4c10687ab0a45 0x1e3607186088a47 0x72a3d5c6571549 0x2082435c78910d6))) (q (q (w 0x56c0af867d09ca 0x5c00682da9043 0x14b42b34aab8026 0x2a5e54b8a92955b) (w 0x61a557c0dd0ce1 0xe2c232403d807a 0x2fc1d08756830f 0x151c361872c9563)) (q (w 0x2ace06582f88d87 0x2ad60ae815b04f9 0x51455bc5d30cfd 0x2aee0cb81ca9573) (w 0x235255ccab90c69 0xe2c511420f841e 0xaac3528615029e 0x1a4428d827b083a))))) (q (q (q (q (w 0x133c29885491066 0x102c3a88567098e 0x1a9a46ac6b90d2a 0x11a426383730966) (w 0x20cc13e841d0f6e 0x159c25c852f0a62 0x102c2a18751155a 0x12bc40e80988ea3)) (q (w 0x14d42b4866103ba 0x20c13e87b78a62 0x164c06286710336 0xaa403c8751023e) (w 0x184c30b81c10ed2 0x1a7c3a081410816 0x2ae40658ab50d36 0x150c55b813f050e))) (q (q (w 0x150c55a86128ea3 0x1d4062811e9067 0xbe63a882f8957b 0x235413e85930f6d) (w 0x3142f6819b0106 0x7041548079023e 0x193c2a186130ed2 0x27cc04d46138816)) (q (w 0x45c3a8c0fd024e 0x3cc03a80c500aa 0x185430980cb1272 0x1a1434481410816) (w 0x4fc1438ab905f2 0x4ea17cc697156e 0x1ede21e86138116 0x23561ff840f1371)))) (q (q (q (w 0x11f255bc3e308d9 0x18d255cc4c905c2 0x7ec0e542f985f2 0x1ab453e8802957f) (w 0x159c55685310932 0x92a556c1910a86 0x17aa125c1910a86 0x127c08f85690062)) (q (w 0x2b06205814d018a 0x2a1a43dc0c510f5 0x11641b987790f62 0x1a7c3558145084a) (w 0x8b611681910ca6 0x295a3bcc1450359 0x105436181cb0486 0x1e7c2268445140a))) (q (q (w 0x5143bc86ab1122 0x1a6c329869f0d4e 0x1aaa116c22d0322 0x6442c6869f0ec2) (w 0x11bc0b787d08d87 0x275c1cd867082df 0x91454689e90c2e 0x1ec44d185350486)) (q (w 0x194c34f86a7028a 0x64436185970a8e 0x2a5a116c2f9045a 0x102c32985430b26) (w 0xd1408583b88d87 0x1ab410487cb0266 0x14d429b871f13fa 0xaa43ca8a4714fa))))))) (q (q (q (q (q (q (w 0x2ab42058191029a 0x1ab635c840b0ca6 0x19c402a887b0c2d 0x38c06e80f30282) (w 0x185a3bcc0cb0f62 0x2b0435286710736 0xa042fa82ab148e 0x1ae432981910a86)) (q (w 0x26aa2fac7690d4e 0x253c22e8727068a 0x14c429a85370ad2 0x53435c840b0bea) (w 0x4cc08588448beb 0x1c7c4a7820908ba 0x291c45985350a6e 0x17d42ae82a90f2a))) (q (q (w 0x102c3298191029a 0x1b0c3bc86ad0d72 0xbe434d83bd0816 0x5343a8422d845a) (w 0x1294350455d80ea 0xbaa116c22d05f2 0x10fc42942f9867a 0x17d62a3853b0b1e)) (q (w 0x29f2116c22d0d2d 0x8b431a46ad81c6 0x35c26f8952845b 0x3544a182f704d2) (w 0x135c50d894285ef 0x137e06a897b0ae6 0xacc17b86a7094e 0x17d217bc1a10902)))) (q (q (q (w 0x3544a5869f0826 0x8b417b86ab0ca6 0x1b0e05f867085ef 0x8b417b8a110cfd) (w 0x2fe05f87d4845b 0x29e217bc38b1371 0x1d462b68597094e 0x238a116c22d0c69)) (q (w 0x27cc17547798832 0x1e7e19e8361072e 0x25447683650941 0x11a4154833d0f3e) (w 0x14bc2a483b90f0e 0x1e1c36282a10a5a 0xc1a150c40b08d2 0x13c4a746c58026))) (q (q (w 0x129423789cb0496 0x12641b486c48f0f 0xee404a82e1093a 0x1494297854b0a92) (w 0x1b1a362c4a508de 0xef4363c3e50832 0x1484071892c8f3f 0xaa411384e9150e)) (q (w 0x129c549815513be 0x55620c81910a86 0x14b42988813078d 0xbbc1e043c79192) (w 0x53c4aa45219396 0x4c00b82d48f97 0x1f5617382e1065e 0x23b400b82d90771))))) (q (q (q (q (w 0x204e1978013001a 0x284a429c19713bd 0x20cc52e853501c6 0x7042a1814d0cba) (w 0x1e7a274c4e9032e 0x11440c88761094a 0x1d860c887608f3f 0xf1c33282c10ef1)) (q (w 0x298c363487b884a 0x11441de887b032e 0xaa441946c78832 0xf1c1e185670196) (w 0x20ce0ad88528553 0x147a429c145059d 0x129c3b0451f8a6e 0x11843f383188ec3))) (q (q (w 0xbac2f5487b86e6 0x127c08f808113ca 0x5343ca88171582 0x79c518813a85d7) (w 0x12720f3c0f50196 0x14d438f80e314ca 0x150c0cb865d107a 0x66c07180529193)) (q (w 0xb540388303011e 0xee403e80790faa 0x14bc2a4811f017e 0x14e3308795102e) (w 0x38c1dc82e705a9 0x197441e8537048a 0x2324175405380a6 0x14e0a68053095e)))) (q (q (q (w 0x14dc3ea865d05d5 0x10f421987570776 0x15a203ec05308ba 0x296c24c87950a1a) (w 0x24ea047c52f0a66 0x14a404786190296 0x11441f287571246 0x23e20c8657094e)) (q (w 0x15c442b82b506b1 0x4ae21283750256 0x17ea1acc14d14a9 0x46408f807501f2) (w 0x213c1f287e68cbb 0x1e1c150475780d2 0x29f2150c14d0a86 0xd2c1dc81250a6e))) (q (q (w 0xf1c1758563068a 0xa8420e87270a42 0x194c2b683bd0322 0x1faa150c69b0816) (w 0x1074154834b82f6 0xa1c33f8053043a 0x2e41de86a70542 0x102c34b8653045a)) (q (w 0xa1c27440538d36 0x102c02989df02aa 0x1a5c329869b077a 0x8b405c879e80a7) (w 0x1b1a150c69b0d2e 0x8b405c82a1050e 0x1a7c34b86530d36 0x147c4e042a180a6)))))) (q (q (q (q (q (w 0x20cc0aa82c1050e 0x14c20c82a113be 0x1a6c11680b9077a 0x15a029c6970ca6) (w 0x1ac557405781a6 0x224308882911ca 0x50443d8617044a 0x53432980b901de)) (q (w 0x23b449440d38382 0x11841c5839101fa 0x185c04486110272 0x79c0a6805500ca) (w 0x1e1c17582c101a6 0x6440a6840b0a86 0x22ca069c0b90ca6 0xd1429b81c1024a))) (q (q (w 0x24a442282eb068e 0x107422e87270a42 0x15b405c83bd01a6 0x34e34d840b0ca6) (w 0x102c069828700f9 0x8b405c83bd0b2e 0x1a5c329869b0ada 0x33c095407d80a6)) (q (w 0x51403488a901ea 0x27e4155866502f6 0xa1c33f88b908b2 0x267c21281450ec2) (w 0x8b4029807d0a02 0xe7c3e040538d2e 0x264203ec4190a92 0x17d2029c05301aa)))) (q (q (q (w 0xb1c10540d38832 0x13cc0c682250112 0x2812077c14b1482 0x11142268155882a) (w 0x1d144ac891113aa 0x14ec2a386530b1a 0x19fc077861683cf 0x1a7c2a3875713d2)) (q (w 0x79c353865301a6 0x8b405c83bd0832 0x14e02986ab0d36 0x26a069c40302a9) (w 0xf0a018c0310056 0x12ec2d540ef8852 0x8441be850b0a12 0x52c52041558bd2))) (q (q (w 0x14e029863483cf 0x77a108c0830135 0x14e20efc4bf0946 0x57c197822d873e) (w 0xb1c4ea428782ba 0x14b440c42a18a8e 0x17742a487d48553 0x100c4e642eb9256)) (q (w 0x11f401983b8878f 0x10a621889588067 0x72a218c44d1299 0x152c3e48a3d1336) (w 0x13a625484bf0a5a 0xbaa1acc43d06b1 0xc0c250450989d2 0x6a20ccc4f50332))))) (q (q (q (q (w 0x3ca28fc8390936 0x10ec42545218172 0x177601b869e8b57 0x17d64b284311529) (w 0x1a82308c1450c69 0xdc31a4665806e 0x1c9e06386348d8f 0x151c4b2843111d1)) (q (w 0x26a44cc86aa8863 0x1d5e38d86a28e8b 0x1d14212874d03be 0x77e3328419006e) (w 0x1772332c2290395 0xab434041df83be 0x8641bf88910b6a 0x7be0f786910d2a))) (q (q (w 0x1a9a3a2c1450c65 0x124c38b4761806e 0x16d40fb85068f0f 0x12e421041f78bfa) (w 0x8d2210c4190ad6 0x22042e941db83b6 0x28ca2dac64707ca 0x1d94353479f89ee)) (q (w 0x189a3b2c1df0e2e 0x1094169821506aa 0x191a313c6910532 0x1d9431387e7828a) (w 0x21e4396462783be 0x7bc26b845b07f2 0x1074211841f0b0e 0xb4c16782ab1262)))) (q (q (q (w 0x189c14c81df0d2a 0x189c14c885b035a 0x7bc01b861083df 0x159c29785b483df) (w 0x1a441de845707f2 0x77c0f78787084a 0x1a520efc1df0fce 0x77c0f784210926)) (q (w 0x10843a281ac8927 0x17740f781df0926 0x106406384d2835b 0x106424f886c83bf) (w 0x31c153888883df 0x86e10d87708843 0x1eba210c4190841 0x4ac38d88ab042a))) (q (q (w 0x51422c83550ba6 0x4ae21283c3019e 0x52c0b0821b0c45 0x31c1538421111a) (w 0x85634586410d42 0x12b210dc1df0d41 0x58423e847f08de 0x142c0d482dd0972)) (q (w 0x19e10f8067104a 0x87e251819b0475 0x12dc38d85ed0d1a 0x1da422883bd07ca) (w 0xf0426b80cb05de 0x179434085710786 0x163434a8355145a 0x85422881ad0d22)))))))) (q (q (q (q (q (q (q (w 0xdd42f8435587f2 0x18e2210c9f908b2 0x190c26b8637043e 0x15c43a18ab1096e) (w 0xb5210fc64b0e36 0x2ac425b87d50332 0xeec0f3846f0a86 0x18b438687b90d7e)) (q (w 0xe0c38d812b0172 0xfe44fc84590ba6 0x87c1e180d508ae 0xfe422883bd07ca) (w 0x10841e082ef07d2 0xb4a095c58d08ae 0x21b403d82991072 0x23fc3ea84c9069a))) (q (q (w 0x1aec29f866114de 0x17941f483c301aa 0x19d4323854706ea 0x6b41aa812b0b2e) (w 0xfe44fc821508a2 0x24c422c837308ae 0x2e44f088168257 0x264078868d00f2)) (q (w 0xc4c10683bf05ea 0xcec19c80550a16 0x17b42f88083089e 0x2ac425b87a30702) (w 0x27a430a814b07ca 0x151c2c684190d22 0xef432786330fba 0x107410a8451035a)))) (q (q (q (w 0x87e095841f0846 0x2e41df88eb0775 0xf9403485d301ea 0x192c1aac451077a) (w 0xefe2c68419084a 0xefc20c83550c8d 0x141c0be81f486ab 0x175430282b90346)) (q (w 0x179c0de81d503ae 0xdfc14481f706f2 0xb4414c85470b66 0x140410e885b0b2e) (w 0x108c20f821f06aa 0x11440d6812b084a 0x1c6c0cc86428257 0x14a4299839f139a))) (q (q (w 0x79c1dd83b505c2 0x106425b86390c62 0xef41f287271562 0x5140a3860f08a2) (w 0x18d20dec12b042a 0x12cc25c886d054e 0x192c2a3858d0c8e 0x6f421284550c66)) (q (w 0x11440d6812b028a 0x6f600982d88257 0x20641fc82990a45 0x151c4d4858d03eb) (w 0x7c16f41f7897e 0x7da00fc3170626 0x176c50141f78952 0x8561898339003e))))) (q (q (q (q (w 0x87e282833b0be1 0x106443987250775 0x190a15cc3e5018e 0x24c438d8647154a) (w 0xf1a1aac6350c62 0x163448688d30862 0xae4436437f8c62 0xdfc1dfc2a70573)) (q (w 0xef431a8355083a 0xd562a3812b08a2 0xdfe00e8a210b5d 0x253401b86530ef1) (w 0x1a9a1e3c5470b1a 0x11441de83c7077e 0x1bfc1bf841d0a8e 0xd5406a894b01ea))) (q (q (w 0x14c365437f8256 0x87c22d43c7878a 0x14041df83c6843f 0xef41aa80d506fe) (w 0xd562a3812b08a2 0x106415389a90571 0x4fc0a2863503be 0x11441de854706aa)) (q (w 0x1d4401b41df8256 0xf04241864300a6 0x109415982630aee 0x77c09584510c96) (w 0x17241988a8e84c7 0xc25385bf0476 0x5ec17788cd0e1a 0xdc4c285971286)))) (q (q (q (w 0x107c03e86ab0b5e 0x741e1841d0846 0x252c51680f50dfe 0x77c131814501aa) (w 0xe09581a108a2 0xa0c15289210f11 0x4aa0efc53f047a 0x18d400186370ede)) (q (w 0xae61d881e684c7 0x87a1aac0530ead 0x1a9c1c0841f0846 0x151c2c5858d09ae) (w 0x1aac29f82c51122 0x109420e80030d2e 0x163401b435586aa 0x14fc2e8437f86aa))) (q (q (w 0x32c1bf86bb058a 0x4ac00183550786 0x252413b437f9262 0xa6442982ab0eda) (w 0x29142f743bf8506 0x144428981bb031e 0x159c2b480550b2e 0x3040b287cd01ee)) (q (w 0x26d43da88f50172 0x114414186d1077e 0x4ac0fb86b48377 0x8543d141f78006) (w 0x7dc35d838105ea 0x7de13180030e36 0x77c42982ab12d1 0x77e141853f0532)))))) (q (q (q (q (q (w 0x2e40b287b10d91 0x77c4da87b511ea 0xd540fb8283047a 0x1e320efc2630256) (w 0x291c50341f781ba 0x3040b28325042b 0x10544da87b510ee 0x7dc0dd83bf0806)) (q (w 0x19f435f82830da2 0x4ac38d842503be 0x6ee1aa82630006 0x1aec01b80c7011d) (w 0x1adc1aa812b077a 0x23e13180030376 0x23c2808597006d 0x23e1aa845106fe))) (q (q (w 0x186420c80c703cd 0x151c4f086bb13d2 0x107421286bf0f56 0xc32b86b7011e) (w 0xd543b781bb06aa 0xe13181450256 0x151c25f81f51351 0x8fc3928538811f)) (q (w 0x151c29d8a8d053e 0x6ee4fc85f08257 0x1cfa0efca07145d 0xa0c0c4818f116a) (w 0x38c16c41f58da2 0x98e2c9803683ef 0x1a7a1aac2f50f59 0x31c4bc437f8006)))) (q (q (q (w 0xf94034831505ba 0x1a241de82f50c7e 0xc379837f0006 0xce54f803286ff) (w 0x152401983590fa9 0x269452f852d0a5e 0xdfc20586a1097e 0xce1bf8593006e)) (q (w 0x290a1acc0030c7d 0x136424243bf9286 0xf1e0a784688787 0x8c60bf80250461) (w 0xefc20fc3c30d29 0x1d021dfc2f50d22 0xefc28b86a70786 0xcc1bf86350006))) (q (q (w 0x107c34843bf806e 0x6a41be82308787 0x1a41aa88ad0fd6 0x192c118c2f5119a) (w 0x20a220fc717043a 0x117416c851f01c6 0x24a40f0802f02c2 0x2fc08f888d0772)) (q (w 0x1a9c15380c7029a 0x1aec323835505ba 0x107c50e840b0cea 0x522210c58f0786) (w 0xc742fe85b703ae 0x264c2b88997066e 0xbc426c88370462 0xf0c20f8421043a))))) (q (q (q (q (w 0xcc1df858f0006 0x75e321814986fe 0x6a40b088a10d45 0x1c2410e81d700d2) (w 0xce01981490d1a 0x5262c782a113a5 0x292a0ebc39f0f85 0x151c333866114de)) (q (w 0x38c14042318a7e 0xcde1598572863b 0x32431c437f89b2 0x1db4060873e877f) (w 0x1b445038a510cb6 0x294a1e1c6670506 0x199c1e1841f8582 0x108600186f08787))) (q (q (w 0x10c621082630d41 0x1a9a22ac0230629 0x9da249c6bb0ede 0x1b440fa841f03be) (w 0x19a435a86a1122e 0xcc0d0864110ce 0x102c2848a5e83bf 0x7d62c985011516)) (q (w 0x8642e484bb106d 0xfc0c1862f0b7e 0xbd417883c50916 0xad415784d90ae2) (w 0xf1c42141838e46 0x161c26b850506e6 0x21ac32382c7087e 0x26bc2c787370972)))) (q (q (q (w 0x18d4318840b0c96 0x18e215ac64706fe 0xa0c06082a5042a 0x18dc4db86d1148a) (w 0x7d43188635056a 0xad60ef803306b2 0x14d40d981b10f25 0x1f4c493820b0462)) (q (w 0x1984528808d0e72 0x63c24284d7058a 0xf9455884b70cb6 0x219c3598667077a) (w 0x6c600184190a8e 0x23410584d70909 0x12a451282270582 0x60c37b41b3831e))) (q (q (w 0x2ac425b865b0366 0x199c0d083bd07ca 0x1bec00186b30832 0x6c600188670362) (w 0x22da0d9c3c30d65 0xc43387410ede 0x219c0c18492844f 0x6c40fa81a1044e)) (q (w 0x60e15a803303be 0x14bc44141b18c86 0x31c0efc14d03de 0x7d62058263054e) (w 0x3040b282150cb1 0x20443c4873f13fe 0x35435b86d10506 0x1a8a10ac66d0196))))))) (q (q (q (q (q (q (w 0xc0c186f303ea 0x11a41b28a1683eb 0xa840a687c30b0e 0x163c3368149087e) (w 0x102c0fa89af0992 0x1c3400181830de6 0x264435b41498306 0x52435182150ede)) (q (w 0xce0c180330362 0x52612f82851239 0x137a0c1c0530065 0x24e453e41b18566) (w 0x8561a2856883eb 0x2282113c19b0639 0x92c32b423182b2 0x77a125c01102be))) (q (q (w 0x60c21082a70816 0x150c40541df8862 0x77a131c1910506 0x96a0efc183018e) (w 0xad62b482a188ea 0x228443684750775 0x15542978419054e 0x5243598543047a)) (q (w 0x77c23783bd07ca 0xc0c181ad0066 0x6ca0d6c183018e 0x18fc09586fb0362) (w 0x29d40b68a2708f2 0x6b425287c90306 0x77c23780030cce 0xb9c23e40038066)))) (q (q (q (w 0x5260a481828257 0x7d2095c1750255 0x18e20d6c681047a 0xa9c0c141b38d5a) (w 0x1f7c46182d883eb 0x152c15d879b1272 0x6b42a1823d0396 0xcc0ef846f0d02)) (q (w 0x167c05281b2835b 0x12040f5803d0b7e 0x11c442a403d8c6e 0x72c2a585690972) (w 0x18402d817b007a 0x150c11e81a90346 0x11bc3238637043a 0x58420589a50066))) (q (q (w 0x77c0b98175035a 0x38c305403d8306 0x291c0a78281017e 0x5ec35d8543047a) (w 0x1a40d481a5043a 0x5d40d6851f007a 0x2694446816102e6 0x60c205814903ea)) (q (w 0x31c01981df0006 0xf60c182310306 0x6da02dc21d0ec5 0x72c40e871f03fa) (w 0xa9c15a4061812a 0x8fc03082d48293 0x522030c52b0482 0xc20583bd0d8a))))) (q (q (q (q (w 0x60c0b68a2700c2 0xf4252816f0f92 0x31c01981df08de 0x16ac14340618306) (w 0x6c433e85470a76 0xef403086310496 0x11bc0b68ab9094a 0x77c001803d0306)) (q (w 0x51c47940038066 0x12541b484fa8067 0x14bc51d83df0406 0xf629f85850b0e) (w 0x20aa030c2830369 0xf841ea41498192 0x139c4234183873a 0x61e21e8186835b))) (q (q (w 0x6720d9c22f0395 0x6d624c849700a2 0xc5a0efc3ff12e9 0x239a0f5c0f511f2) (w 0x1f41ff814d0f1e 0x7d610382c880fb 0x8c60ae815f0a71 0x17ea125c0510501)) (q (w 0x10cc03e42878006 0x12840ad8aba80fb 0x14f442042b588de 0xcbc16a89c485e3) (w 0x27cc4dc8013002e 0x10bc0ef431d8722 0x109c26e857683bf 0x75e20281d686b3)))) (q (q (q (w 0x270a185c3cd0615 0x3c21e1c4f105fe 0x1b3a00ec0f5003a 0x165a1e3c53d086e) (w 0x107e2b585690a8e 0x146477805112e5 0x2da1adc0c706b5 0x9161d2824501c2)) (q (w 0x1086295853707a9 0xf5616b82d907a9 0x12f2033c38500cd 0x1cca213c5cf0bfe) (w 0xc36a44318282 0x56c0af849c88e3 0x111c2208a0488eb 0x1a74001869a890b))) (q (q (w 0x124e26c86588917 0x127e0af815b103d 0x8c2259c4bf126d 0x440dc4231873a) (w 0xcd20dcc15f02b6 0x151c11843358672 0xbc621b82f08463 0xce60af815908f1)) (q (w 0x11f2118c53d0461 0x12fc23e44b78992 0xc2225dc15f02b2 0x5643f044bd86c2) (w 0x12e423e44df82be 0x18320afc15f02b2 0x16641438547110a 0x135c2b7867d0b0e)))))) (q (q (q (q (q (w 0x107400880150016 0x8c432f44fb8556 0xa1c306867d0a0f 0x19e400880150016) (w 0x141410c833b0962 0x114428084fb10fe 0x1e8c0a289310702 0x71c07b44b18c62)) (q (w 0x27fc05c891f01e2 0x5742f4865304b6 0x18c40ac80110016 0x57c2f741c78532) (w 0xd74111850505ba 0xe04008800b002a 0x127c249867c82bf 0x87c177823109ae))) (q (q (w 0x57c0e383350bf6 0x193c33c82870c1a 0x1e8c1f58a2b043a 0x2c00a82cf1262) (w 0x18c40a283810022 0x574063825882bf 0x12c40af41c782b2 0x87e15b857282bf)) (q (w 0x119a118c4370fc9 0xff423342b7867e 0xd6e206835a8927 0x57e0af86670cbe) (w 0x57c33182870cf1 0x19c400880150016 0x57e00880150016 0x17ea24fc0e71051)))) (q (q (q (w 0x180c0af82d5138a 0x1ecc0a289cc8963 0xc84192832b0962 0x60c2fd44b182be) (w 0x14f40af82d7086e 0x24c4065885089f7 0xb5445380b901e2 0x1a3c0af82d905ae)) (q (w 0x13ec3d9853d0962 0x57c1958321064a 0xf7a27dc5fb0c72 0x57c16c82d70ca2) (w 0x15dc28187b28a13 0x1962281c41d0872 0x140c1ef85410e46 0xacc16882650196))) (q (q (w 0xc8419282d70656 0x1824258815f05b2 0x14243d944fb89f6 0xcac07383df0872) (w 0xb64190832505ae 0x186c2a284b102be 0x1e408a44b189f6 0x140e143860289f7)) (q (w 0xc8419284b111b6 0x25aa284c15f0656 0xfd400b450b885e 0x144623782ff0a72) (w 0x144e07a820501ed 0x223423d84a31329 0x26dc17381750256 0xe84149451f88de))))) (q (q (q (q (w 0x15341164523939e 0x170c3888162845b 0x33c2cd85a70b72 0x3d401f802101aa) (w 0x1a43f581a901ee 0xd0c10a4021843a 0x35c2d740cf8a5a 0x14c42ab825681af)) (q (w 0x6b617f81ac8353 0x11da10ac21d10fd 0xd9c3ea43438982 0xe7448483db07da) (w 0xdb41eb43db8a82 0x14c405b43ed86d2 0x3d205bc3a701fe 0x7aa01fc059007e))) (q (q (w 0x101400640ff80d2 0xbfc3fc43a7882e 0x1d640f545558a82 0xb7a186c30f061a) (w 0x110c3ea430f8666 0x155e2c8889a8667 0x15be1c8838b1409 0x242407280df07a9)) (q (w 0x15c64fd891887ab 0x140435386cd0429 0xdac0d742158cfe 0xdae1828782835f) (w 0x19da2bbc0fd1409 0x112c355459f8526 0xf641f885388b6b 0x14e2056c0a9015a)))) (q (q (q (w 0xedc1f783db0162 0x15041ce80ad076a 0x15040d640ad88de 0x1f5426089ec8163) (w 0x1f5422180b6835b 0x2de1ce83b1075a 0x9221d8c0090159 0x1e0c29c84fd038a)) (q (w 0xc141f884850942 0x15041ce809712d6 0x10144a340978646 0x194c1d880970ce2) (w 0xeca04bc46f073a 0x25c50287d5082e 0xbfc4814097873a 0x25e2a0839d012e))) (q (q (w 0x1a442781450619 0xe7433f87bb0a82 0x18d41f0869f0d4e 0x112c27e4249812e) (w 0x127424b818d06da 0x129423785410792 0xcc43c08a04861b 0x176404a801f048e)) (q (w 0x16426b859b0932 0xe0418b850500be 0x5a417780a50d4e 0x2dc23b84b9130e) (w 0xe742a083df05fe 0xf8434f830d01be 0x28040b786710c6a 0x924252846f012e)))))))))) (q (q (q (q (w 0x25606f80b6803f 0x2c4280848107ba 0x128c500816f0ce2 0xf7204bc46f003e) (w 0x120404b80ad0faa 0x5bc33880b10a02 0x11bc00f84a31402 0x2541d840978ca6)) (q (w 0x130423d8a05012b 0x11bc32989c902ee 0x25c00f84a30162 0x2543ea40ad8012) (w 0x194c05684c308ee 0x7c25180b108de 0x6943de8314812b 0x23bc0bd82ef00d2))) (q (q (w 0x11bc24086ab13ea 0xf72056c4a30a02 0x172a05bc5010902 0x87c2f081cf1116) (w 0xbf40d381a50d2e 0xd440bd819b09ae 0xc541e98823092e 0x19c401d830500d2)) (q (w 0xef405b82dd05ce 0x128c23785410902 0x25c33f80ad012a 0x15141ef401f803e) (w 0x1642d0403b81ce 0x184422d409580be 0x1a7a04bc3f906e6 0xc1a04bc0970826)))) (q (q (q (w 0x21d2056c8ef00a2 0x162a05bc0650196 0x25c354416f94b2 0x15a42868566812f) (w 0x110c2248a0482ef 0x91e06f8670839f 0x111c124c53d111d 0x128c058430d89d6)) (q (w 0xd460a5849e8163 0x19fa1d8c30512bd 0x154035820d142a 0x20c0a58211013e) (w 0xecc30b8347067a 0xf5c20e81cf1246 0x1e0c34b839d01ca 0xf260a28924876f))) (w 0x91a1ecc0c50d85 0x1064354424781ca 0x1edc39d076a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16980287575),(2,3173083187703512612868),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,17593863946245),(15,8523427204580276338713),(16,4169423575651857989657),(24,7674732831760427630725),(25,6510329873),(27,140754468642997),(29,999917328870719671),(30,633902377990552206066352316566),(31,21442624430087),(36,69521425837986203972141206),(40,1148550411634647175),(41,139103724535895),(43,391835709717291015),(45,572019278774345760),(48,70124449861227770748911780),(49,436871705521192977),(51,8855468572061812989969),(56,11275468937),(57,131953274978448),(62,140754468741339),(71,633902378470253129724186075168),(73,68010157747887788702957702),(74,218254735982601),(75,14832771252),(86,9408924972111030304974),(88,1085494519158989007),(91,10133643281),(95,990909028627644563),(103,1139535514053419196),(105,1139532216055480500),(107,3210012722240338051076),(108,5838921735),(109,8523726907),(119,69825095983126),(127,609133602644441458769637146649),(128,9224371956933029675195),(146,1004423673317326988),(149,8707894651364685815941),(164,8449568153646822473861),(169,8560320698774942154901),(170,119688342123799251673104425),(171,131406002446470),(175,1335409),(177,160531650748420),(183,5172633493308612027649046307143834),(187,9335178533711067709628),(188,68915560935102388437680265),(192,56628540219439),(193,9076811516241478590662),(194,10847144907794660253702),(195,8302025743848468381841),(197,7305698876042572267655),(204,9076838540037728886919),(206,819750800968704134),(207,1035923583082487942),(212,9482766002593493065876),(213,38085258954455229361668140),(214,72846304058987637320040653),(215,15436669071),(216,8560329651539981819929),(217,8892168410377152118929),(218,609138438975003871658447847592),(220,1108013067185864867),(221,3579091739797956968480),(222,65894242622850079749456004),(223,30829748429675369062522886),(225,37934560591878),(227,117110337872035),(228,2271751207637107473953484406128649),(229,102266259734690),(231,122609976574132),(233,62129789599789),(235,17114554581),(237,1080967826297438376),(239,9445872500154771898583),(241,76171182117838041390874820),(243,9335043388883439091857),(245,609133602644441458769033109512),(246,279253416621113366),(247,626473226597592426628607377556),(248,13503521126143398363185),(249,10847144917140509089798),(250,1144045709810942134),(251,7785350246907816067204),(258,37934694834182),(263,69822142816288),(264,7674566190327542120583),(266,8486313014206820917345),(267,139103523545184),(269,1148557008502956192),(271,69826370822199),(273,6375989316),(275,9076838520244908998791),(278,9408947487359716991154),(280,9408947486809692741782),(281,828762947890700311),(283,8302025743299115614368),(284,131956429430928),(285,1071984270166769830),(290,968374535534575763),(291,118209580818564),(292,9408979020804720935127),(293,74356280566225577106915463),(295,1040449722765156487),(304,2324537477657939673113),(305,1040435979809628329),(311,123709488275664),(315,855785096552431766),(319,101167217877125),(323,1139490979067232343),(329,1108009767241474203),(330,4649007398023202455628),(331,5071174397523272421231499501068471),(333,33538997338156),(336,71637304308265030409142420),(340,9445872508951536099516),(346,609138438938101360918879723692),(347,77379554490087315038904480),(348,626464158805327526727714619537),(350,1148522920622260386),(362,887298196832829572),(363,896305396087570564),(364,950348591616016516),(365,124804368744580),(372,116561924366468),(373,633901773564567414846898421929),(374,125358554259588),(376,1148557009174143191),(377,7584145487),(379,8302016734450324963473),(380,125358352932996),(387,117661570228358),(388,126457663250566),(389,1035947224662728838),(390,1148557009375387855),(391,178126320082948),(398,76472860107361394892587153),(400,923326993851793540),(402,932334193106534532),(404,69825901322327),(405,986377388634980484),(406,14295687315),(407,119860593524899),(409,8449613206687674122437),(410,6241755206),(411,8523726903),(412,129757943210147),(417,8892375604550803497156),(421,91812442480665),(424,8191322743263783567505),(425,62128782958640),(426,463918594938707993),(427,77078319240440526988361918),(428,572019281593229374),(429,123709488275637),(431,62126970576913),(433,1153061706366836926),(437,8523368657785120546951),(439,8818584112558756855958),(444,1837530776884428881),(447,69826572509239),(451,508967237542346769),(460,1139543212245655733),(461,95119098388615),(467,121510330744965),(468,981902380739747986),(472,8523368657784918950023),(475,36558151416938174763995639320020787225),(479,7859128208856238309400),(481,9408884439714182652111),(483,1148557008301646014),(484,572010483016982553),(488,463901000940683289),(489,43985028849689),(490,74357461301979627019059332),(491,999917878962077846),(492,117110069174406),(493,972895731307675796),(502,1076479072627450006),(505,117661972979867),(527,9335133494965008302268),(528,999917878962077875),(531,490934144717930540),(532,77380661420846272550281435),(533,77078319285472674971369662),(534,12913288357382778961998),(536,32988100501521),(551,53331481591816),(554,38484316323845),(561,77380144799411771899838671),(568,139103254085719),(570,1108013067185733795),(580,56629546901545),(581,16980295860),(582,131957302001805),(585,77379554490088964776173728),(589,9664012297),(600,968354193227153521),(601,1139543212379906212),(602,62126568210473),(603,9335083949870273822884),(605,1139543212245418147),(606,126457864577158),(616,1135039063399366828),(617,77078356079875580388180116),(618,1135039063399170220),(623,127558718431395),(624,1040432131384615062),(625,999919526551486614),(628,633901773933556344464017268898),(636,1144046262788341934),(637,6936754982421592703121),(638,1144046262788145326),(639,1144045712428351662),(641,80273342496855),(643,140204712845475),(644,80273342496881),(645,74357239927539943622721671),(648,40878446674046132131719805835955888275),(649,310765968152395782),(650,1842020078028251140),(651,463918594066292761),(652,77380144848956864553672879),(653,981897982156013608),(655,5111739217637233197269572685824133),(656,81915294171144),(657,74357276793990548076806291),(681,1144052860663316666),(682,8523409190731657134287),(683,77077913376038260135559344),(686,8301732974134400450693),(695,1013429776953016465),(696,2068956826090948387987620001529860),(699,113263389343899),(707,1153061708313116862),(708,564557484106178380711456882836),(717,213856219611140),(718,1148555905367113890),(719,76776087812551869449257115),(720,218254266122244),(721,67102135280663800927486102),(722,1787959290313760772),(723,222652312633348),(724,12645793054724),(725,1148557008704381135),(726,7748447747163028619411),(727,11546080100356),(728,3252501),(729,626473224678613065226743316512),(730,122609976377470),(733,2662693),(734,3350821),(736,3252519),(738,3350823),(739,213861052039244),(740,216060075294796),(741,217707194990636),(742,222105241501740),(744,9076653868811761819798),(745,22542136057876),(747,117661570228375),(750,1153060607861891168),(753,3318087),(756,217709342736460),(757,1130524467044843668),(758,756685010740740136),(759,125354124558468),(760,51133331128396),(762,9445881516149313994914),(763,1148553160883421371),(765,116558031536260),(768,8892402629997260054577),(769,138548264091780),(772,1143994578694602878),(773,1080944183911415920),(774,963850593599782998),(777,8191286718314249896081),(781,819735405523927094),(796,80273342496792),(802,53330475032593),(806,572010485164728345),(810,8781695141208258961583),(813,1008886589873487968),(814,66498742345056558267900038),(816,76473782494107423305220258),(818,8892168410377017901201),(821,53330340872217),(823,1139534415213011092),(824,98965845491844),(825,66498853138104391790501958),(829,138554573168781),(833,65592084914381524554621062),(839,121503618965529),(844,8560329705973257527462),(850,62126567923729),(860,140204712927415),(864,77380144857964065217847501),(867,140754468642840),(868,77075810226508334890238102),(870,1080990366486749295),(872,959367338091946117),(877,77077507516117049700319382),(884,1139548160853287093),(890,1148550411231920273),(899,9408924975959052632247),(903,9297974255951700541494),(905,1315073633730756612),(910,9076653869361651949718),(912,391843406298685460),(913,69826572509246),(915,14295408664),(916,1130524467246309524),(917,522466313918402277334697787524),(919,9408852906269715611798),(920,15906537584),(922,1148557008301310114),(925,1148519072331612310),(926,9445881522749269713084),(929,8523595831),(931,1148557008301629628),(932,1112492474403037332),(933,1148517422460141730),(934,9445872508951536042172),(935,7932928714643804070023),(937,53327991832584),(938,1153060609606779061),(941,105015844151461),(942,9445872508950931939516),(943,1153060609002676412),(944,1153060608935633008),(945,69822679744544),(947,53332488618009),(948,117110270509203),(949,1139511873076895892),(953,9335052421375286984858),(954,77380587521269540660576461),(955,1148557009979449525),(957,7932928714643804045462),(958,8523276326),(959,62126433706001),(960,9076816018191838306482),(962,9445881522749001547998),(964,1139514621721690274),(965,631423777164660393164420210758),(967,16980336855),(968,1013422626436186257),(970,139100905914530),(971,76774980719650129333895310),(972,9076626847213997441172),(974,4361173682034490242070852326752391),(975,1153061707239252143),(976,9335160511064878760114),(977,62128917282841),(978,9445818464106941382829),(979,247720521641435143),(980,83015275585544),(982,38487470710809),(985,1008926177124515936),(986,846777897297813668),(987,8301967182756507205777),(991,103915996954786),(992,1126021967399051474),(994,16040058942),(995,92368640614409),(997,9335137992517187502225),(999,972894631594008597),(1000,8560320698775009263749),(1001,1148555359906676919),(1002,1031444175731146949),(1003,7674638263316085088398),(1004,72845455256526777146785932),(1005,74357498236005667501957255),(1009,990912327162527892),(1012,68010194893611054185111712),(1013,26391030841369),(1014,9445872477612233072813),(1015,1148531716178313370),(1016,77078356138423475190014114),(1017,69826572509278),(1018,8117414164280642797713),(1019,631419243840446821342454792354),(1021,9076811514592278274246),(1022,972895730301067411),(1023,9445881521099733999806),(1024,609126650177158998776142250116),(1025,1144046262788087982),(1026,9261305965378909757502),(1027,9445746394417134698656),(1028,77380144799408473029337248),(1030,1031425481885761669),(1031,8781474434586324025489),(1033,68916889267328125742186644),(1034,463893304023654407),(1035,76472675441738631538278548),(1037,10134282327),(1038,9076843046387410083975),(1040,1085495069048594558),(1041,8892371100950437871782),(1043,8523224525002509566087),(1044,67102135271651103980306577),(1046,9076874545743393079471),(1047,633902378470018916152197423266),(1048,9076626847213997645974),(1050,8523251547150365401238),(1051,572019282331623472),(1052,131951059410985),(1053,9076816013242291151026),(1055,8117414159882596286597),(1058,9335065929974743187604),(1060,77380661402831873436385442),(1062,846777897163571333),(1063,62128917086216),(1065,53330475188249),(1067,69825498669118),(1068,954862636805177476),(1069,62126433837088),(1070,77077913344508114605703313),(1071,14429888659),(1072,34088551653395),(1073,1153060606586691772),(1074,1080994217999442092),(1075,56630687752217),(1076,76473782309401008938549280),(1078,1139548160517644476),(1079,26391030824985),(1080,90712930852889),(1081,1139529467276443829),(1086,22542136057878),(1088,990910679573217301),(1089,68916889244808477129744544),(1090,9408965508355497582782),(1091,62870636662092568298848391),(1093,8523227183),(1094,846776247023599764),(1097,1135025315879510148),(1098,8412530502476195242009),(1099,53332622934041),(1100,22542538801177),(1102,968378385771675814),(1103,91811972677657),(1105,77380587498732848476881044),(1106,4649007399672469897292),(1107,990910129817288852),(1108,22542538678277),(1109,26391030702085),(1110,43985163067417),(1111,108312969494662),(1112,53330877554705),(1117,47833453633555),(1118,990910129816895557),(1119,81916367994905),(1120,9298118379386046660742),(1122,53332622827552),(1123,990910129817288885),(1125,69825498570814),(1126,56630687506451),(1127,8892262985418631422092),(1128,1085494518219399313),(1130,1139534415615656142),(1131,8892375605650314944687),(1132,1148557009375109293),(1133,981902380337037398),(1134,9408947493957323702462),(1135,9076798001594171441302),(1136,9335115471767049961634),(1138,7674638256168252850309),(1139,77379554490089514397761696),(1141,13221019656),(1143,1148550411634647238),(1144,122609976639614),(1147,1130504673687797908),(1149,70126220933327874010955926),(1150,72845455265533976401526924),(1152,7859209291242790887558),(1154,633902378359595187678180262094),(1155,1144052860663341242),(1157,8117490733720645304465),(1158,9445881522748665798861),(1159,8892267488468502978700),(1161,7859141737249454276770),(1162,6493974569610130817159),(1164,33539064520742),(1165,959370086871089316),(1166,139102516609205),(1169,53332622385169),(1173,9445872513900143747292),(1175,7010591510958125006983),(1176,62128917299232),(1177,9335178527112722612397),(1178,8892375604550803300525),(1179,1085497268072390820),(1182,609136019573626447386241253544),(1183,1148557009375445175),(1184,7859069662060277170216),(1185,47833453879321),(1186,9224480049372071608498),(1187,990910679573217413),(1192,8302034753247350751377),(1193,391843405828882440),(1194,76473450434700800018350225),(1195,8301967182757513920662),(1196,9445881521099398504670),(1197,9445881514501254799550),(1198,9445881516150522241214),(1200,9408979012556504359090),(1201,1153061708313141438),(1203,972894631594926228),(1204,1107989974287311011),(1205,9076798002144061571207),(1206,9076838537839242788999),(1207,9335137996365948010660),(1208,70126147164364328817426564),(1209,1148550411634647206),(1211,17593863946257),(1214,74357129229057803783684231),(1215,1153060607593439420),(1216,1130525566757953671),(1217,77380144857966262831538351),(1220,5152326322788001017932495130575008),(1221,1139534415481462938),(1222,69823015346224),(1223,1013431976446263501),(1224,8523276310),(1225,7584202769),(1226,1135039063399170237),(1227,62129789599785),(1230,609136020754362200886062203014),(1232,62128917037073),(1233,1148518522240155798),(1235,7932955736241568268438),(1236,1148557009375502556),(1238,1148557009039925468),(1240,8117526774614708363397),(1241,828762948898160788),(1244,119860996194508),(1245,9408924944619749523601),(1246,160531986292740),(1247,1144046262788145329),(1248,8523251547150365376678),(1250,1139534415213011140),(1251,9408924972660920205478),(1253,1040457421293019305),(1254,119860593524760),(1255,959366236768223379),(1256,626473226191728016115015000226),(1258,77380587633858430155210914),(1260,8449626711987856973988),(1261,5172633493308612027649046307143830),(1262,131951059804241),(1264,1148555359436914863),(1265,9335097462319832539309),(1267,9408852905719624155286),(1268,1139548152262303761),(1269,9445818456959444689056),(1270,1085497268072390852),(1271,4169459606100762017868),(1272,8302034716959037333646),(1273,1013429776952729733),(1275,1022438075987951764),(1279,846777347407683748),(1281,1783478785128718412),(1282,119860593524916),(1284,9076870067985174806567),(1285,117661570228361),(1286,138553096519884),(1287,1112492474403037348),(1288,391843406902665236),(1290,463901001410486280),(1291,1035947774888738918),(1292,9408879910273146044582),(1294,69825901027369),(1295,116561924366485),(1297,9445746397715535364256),(1300,140200551743650),(1301,53330475089945),(1302,69825498636343),(1306,12818243622),(1307,1153045214564942032),(1308,1677885457),(1309,1130507972356915350),(1311,95669055668379),(1314,1031427681043259561),(1315,105015642783906),(1316,99515802632216),(1318,999887088273965119),(1319,619027450555899340452879679642),(1320,1008906931979452512),(1322,76473450434700800018735264),(1325,74357830281905344559308966),(1326,9335137992517053178016),(1328,9335137994716478775460),(1331,121510263562372),(1332,8560320698774942154884),(1333,123709890871443),(1334,815249400700108948),(1335,1148555360443424943),(1336,1677901841),(1337,1153060607929073880),(1339,1013408883009593366),(1341,138550747259012),(1342,1040432131183337622),(1343,1153061707440685272),(1344,990912325283381388),(1345,837766848812695697),(1346,990879888884990013),(1348,53331011706888),(1349,1139536611148849264),(1352,77078356138425126940483746),(1356,139104060399804),(1357,5132071149981424160061995609325730),(1358,67102135271651103980306574),(1360,4685981953712290521136),(1361,26391030841351),(1363,77379554490089513927573649),(1364,116562259910788),(1365,124809201172684),(1369,83015879565332),(1370,1107986675685154966),(1371,77379554481079016473886880),(1372,9335083949870810767524),(1374,8117526762517664243845),(1375,860289795288826018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696382,get4 s2696382 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696382 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xedc0a580470421 0xe741ec83b10d46 0x22c430b83db0c6a 0xecc16e833d068e) (w 0x105c31a839d0d3e 0x185c2b7826e868f 0xc8c1a380b91472 0xf621a3c63507b6)) (q (w 0xd1e1ed834701ca 0x28141d8c4050f81 0xf5c4c08301076f 0xe741ec81cf01ca) (w 0xf5a1a3c34707b6 0xf6e18982ef01ca 0xe6c0c58a3f0269 0x62e0a580e50106))) (q (q (w 0x1a0c1eec2990791 0x1a7c31a8653114e 0xec34b834707c2 0x62c1f8c3d9073a) (w 0xfe43b3418b8ca6 0x15445886170316 0x19fc18982ef0632 0x18d41f0869f07a6)) (q (w 0x59c01c4485868e 0xe6c03c83d90ce2 0x194c1a880e70ed2 0xe6e2028a8082cf) (w 0x26c04b83610315 0x1541cd8a050116 0x18d403286170296 0x19c4180818a812f)))) (q (q (q (w 0x22c09a80f90222 0x1d4123814b00aa 0x127e31a80650c2e 0x127c5028405114d) (w 0x25e24282dd012e 0x20c18085770269 0xebc1ec818b01ca 0x19430b814b012e)) (q (w 0x1d4c1a3863500aa 0xd1c1f0869f0c6a 0x22c51a813a812f 0xec43518a0502fa) (w 0xf7c34b85250a82 0x185c09f80cb0076 0x18c2e980f305de 0x25c33f8069115a))) (q (q (w 0xf8434f8635073a 0x3ec0fa4063868e 0xf2c09a813b06e2 0x22c0a58545079e) (w 0x1d402a809a812f 0x52c065824701e6 0x6ce48781b28317 0xc04338807511ca)) (q (w 0x4d41ef80f901f6 0x194c04580970316 0xd1c2b68635073a 0x62c09a41f58296) (w 0x1e41cd418b8296 0x20c04483d90396 0x3f41d885510316 0x194c0a581f5140a))))) (q (q (q (q (w 0x1a9c1b98635073a 0x18c1c186170702 0x18e1a383e10d3e 0x25da0c5c1d105a1) (w 0x264434b41f58286 0xe7406583cd0076 0x22c2bb4247868e 0x214a1d7c13b026e)) (q (w 0xd441d68079150a 0xaac430869702ce 0x21f433f8653075e 0x3d402c85af00aa) (w 0x7d430b8145003a 0xf8434f80b9048e 0x52c0318635068e 0xf8434f81f50c2e))) (q (q (w 0x144a0b3c635068e 0xe0c45883170082 0xaac42b85e883eb 0x16c40a583af06ea) (w 0x402080bb062e 0xeda000c0a701da 0xbbc1ef8525012e 0x144c18c831506e6)) (q (w 0x113c0fa86170002 0x91c0b380ed01d6 0x15b431a839d00c6 0x61a383e10d3e) (w 0x1a82020c0f70c69 0x18e31a801f803e 0x3ec3538a830429 0x84404c81350726)))) (q (q (q (w 0xc2402580470296 0x1a7c32983cd00c6 0x1ec18f834707c2 0xd644f7404b8002) (w 0x215c35386cd0702 0xe4c0d9809e80c7 0x4ec07d82ab00c6 0x194c0728083026a)) (q (w 0xfc40a5807b0662 0x105c1a383e10d3e 0x18d400f804b0002 0xfe445e88b08003) (w 0xe0c02080b908b6 0x430b814300ca 0xd1c1f0869f0c6a 0x7e041809e8003))) (q (q (w 0x131448782b90699 0x194c354814b00f6 0x18d4491861707f2 0xdcc00081cf083a) (w 0xf8434f83810d4e 0x1a7c31a8897068e 0x420e834707c2 0x1040a284588083)) (q (w 0xf8434f8001083a 0x2412000c635068e 0xb9c45340418a9a 0x18e00085b48097) (w 0x1e1204bc58d1219 0x151c2c289d5040e 0x14141ae85f081d7 0x214c14c85690972)))))) (q (q (q (q (q (w 0x151c19883f90556 0x1aa449883eb0702 0x52c085813682cf 0x229c05c80f10196) (w 0x107c452822305ba 0x162c26b85050972 0x27a4498861702ce 0x14f41de84510702)) (q (w 0x151c198806307f2 0x435580970d4e 0x1a7c0a286350d52 0x194c35480eb0b1e) (w 0x4355853d0c6a 0x3aa0b3c06307f2 0x18c35481b38b1a 0x4355853d07f2))) (q (q (w 0x75c35541cf8ca6 0x3944be41f58002 0x1aac29e839d042b 0x1a82111c0630002) (w 0x16bc05284b10096 0x16402f80cb01e2 0x73c353838103d6 0x1aac29e8145073a)) (q (w 0x1a7c11183d90002 0x18c0b381f5140a 0x17c2052c63507f2 0xf7c1778223866a) (w 0x51449883eb014a 0x1aac29e839d0d3e 0x73c35386350002 0x7d4502834f00c6)))) (q (q (q (w 0x32c53b40a582ce 0xf8439781830fd2 0xe740fa8a05014a 0x59c00086ab0a7a) (w 0x18e1fc80630c6a 0x2afa052c2b30c89 0x81c27e4167851e 0x69c26b8a08839f)) (q (w 0x3ca0fac21d132e 0x9c42d642478f8e 0xa0215cc23d04ae 0x65c32a8317840e) (w 0x55c34c43198a86 0x55e1d2800f08de 0x8f4145826b04ad 0x20d41288a6884d7))) (q (q (w 0x14bc004846f052e 0x2ce05983a50742 0x2cc13581570931 0x2ce2378543015e) (w 0xa041b480e1060d 0xa4400786990932 0x11bc11e80b30a72 0x94c0a9400f8a86)) (q (w 0xae406080a9106a 0xa4c1468291001e 0x11bc2a180b30a72 0x2f412d400f847a) (w 0x72c0b9847903ca 0x5411e846f032e 0x130c0e740b3801e 0x72c129857d08f2))))) (q (q (q (q (w 0xc64140827d0a72 0x5411e80a9015e 0x126434c8369001e 0x2be2a1846f0166) (w 0x5cc23c81e504b5 0x72c06e83188167 0x5400780af0166 0x20ea007c23d08de)) (q (w 0xc9c12d81cb0752 0x11e418381530986 0x11da057c00702ea 0x12fc54d817714ce) (w 0xc0c18c84fd0f12 0x66c34c8499009e 0x11bc4f1823d0a86 0x19d20abc00f0bf6))) (q (q (w 0x19e40ac815f0966 0x13d4183869882ef 0x96c3c481970caa 0x55c003817502a6) (w 0x1b7c0abc23d08de 0xa7c0e5417782ee 0xb94059825b09aa 0x2bc23d847902a6)) (q (w 0x56c0cd82d702ea 0x150c24c84970caa 0x2be007823d08de 0xaf41f98789149d) (w 0x55c4b0854709e6 0x2bc11e846f13c6 0x11e40ba82e882af 0xea419184d503c6)))) (q (q (q (w 0x11bc2a1859d0a72 0x13940ab800f047a 0x54c0594157815e 0x78e11e846f02e6) (w 0x55e0f1815702ed 0x13d418c85d70d31 0x8f42378157032e 0x4a057c65f015e)) (q (w 0x14e41cf87d50686 0xc1c02782810522 0x24d40e5823d092a 0x2bc0dc846f11ae) (w 0x18e20abc4e70a86 0x5840ba85ed1132 0x7960cd817b02ef 0x9ae23d87d105a9))) (q (q (w 0x66c13589cb03c9 0x11bc0078157093a 0x55e2a180af0372 0x66c16b817504d5) (w 0x3c2378499092e 0x7962a180af0372 0x5d4145c5090c15 0x11ea14bc26b0527)) (q (w 0x14e40b980b30756 0xa04401857d057a 0x66c34c804f0632 0x3c11e846f052e) (w 0x7942a180af0372 0x18e2057c1e502ae 0x17b416b8823113e 0xa5c0b0816d02ea))))))) (q (q (q (q (q (q (w 0x11bc057800f04d6 0x1eb403085ec8167 0x143c17782dd0c62 0xce423a847b0932) (w 0x5640ad815f0cea 0x11bc00780b30016 0xc143ed40618a86 0x139c26a40b38a86)) (q (w 0x96c23c800d053e 0xb5401a88af05ca 0x5dc23d415788de 0x78c0e5878102ae) (w 0x125c23a817b032e 0x8f42a1849d1396 0x2bc0598061001e 0x156c26a415788de))) (q (q (w 0x72c29c819714b6 0x96c00687810746 0x11ec23c815305ca 0x150c0f182d702ea) (w 0x2cc030800f047a 0x2bc0ab82ff08de 0x56426f8970801f 0x2cc030800f0016)) (q (w 0x19d2007c46f015e 0x2f4122406182be 0xc1416b83a50a22 0x8f400784a300c2) (w 0xaf42a940af8a86 0xc8c14884cd0992 0x11f40b98a468167 0x1842a480170166)))) (q (q (q (w 0x2be19180ae82a7 0xb0c2ce817308f9 0x2bc00b85530166 0xa443d682dd02a6) (w 0xe944d385390c8e 0x11bc2a182d701c2 0x12441778061047a 0x129434882ff060a)) (q (w 0x1c52057c00f0946 0x1e820a9c00f0946 0xb9425b41578746 0x54c0ab8159801a) (w 0x11bc2a180af02ea 0x562057c2ff047a 0x30c01c415382ea 0x5de0b98a6c82b3))) (q (q (w 0xc3a0dcc99508f9 0x940ea81630b76 0x1eb4166886f115a 0x3844d382ab043a) (w 0x54c36f4163847a 0xddc2ec85c707d2 0x1eb4456830f06fa 0x58c16b801b08de)) (q (w 0xbfc05786850c76 0x128c03084a5060a 0x6e007849105de 0xc3c2ef85150789) (w 0x1eb443788ad004a 0x1b4c177863b043a 0x6c00784a50d0a 0x94415381b88037))))) (q (q (q (q (w 0x3f421989f0804b 0x128c00d86dc815f 0x37416b401b801e 0x5cc5238281009e) (w 0x920b1c23d02ea 0xc7c06e82d705ce 0x9e4140804f060e 0x6c11e846f0582)) (q (w 0x128c03084910a86 0x128c03087bf001e 0x58c48d4025801e 0x128c0308491047a) (w 0x9400d8543001e 0x58e0b1847c804b 0x4ac1f783490019 0x2cc0b141b98096))) (q (q (w 0x273c4d3851105c2 0x14e40dc82d701c2 0xc1417f839d1202 0x150c248801b004a) (w 0x128c030823d08de 0x112c2a9401b801e 0xe7417083b9082a 0x112400b402587ea)) (q (w 0x148c1ef83f5004a 0x14e400d80e1139e 0x150c237823d073a 0x2ce258860a804b) (w 0x96c2ac83491329 0x58e02581750256 0x269c1b6857b039d 0x3a40cd83df0942)))) (q (q (q (w 0x3240b141b98a86 0x2cc060802482c7 0xe7429c81b902c6 0x128c11e846f0a86) (w 0x96a012c01b001e 0xc5a059c173054a 0x150c0e582b5032e 0x3c2518061047a)) (q (w 0x148c0bb81638036 0x11bc2a180c1047a 0x153c3fb41b981ba 0x5de11e817683c7) (w 0xee428f80e305a9 0x58c2a989070646 0x8f429c81b900c2 0x3c251854308de))) (q (q (w 0x5d4071832483cb 0xa4427e825b0502 0x78c0f281c5051a 0x3c25180610942) (w 0x8f429c81b90036 0x96a0f1c54308de 0x66c15a828d0526 0x128c0bb81e3091e)) (q (w 0x14e40dc801b001e 0x5de2a1846f047a 0x1f5446d84150771 0xc15a81cb09ea) (w 0x5dc2a4854b0166 0x6c00784a300c2 0x11bc11e8539004a 0x53451141778a86)))))) (q (q (q (q (q (w 0xd041dd83e5024a 0x16544ca867b082e 0x54c55c81bc83c7 0x184128847d03c6) (w 0x15a20dec39f0faa 0x5d40fb41e3882a 0x20b427a81bd04b6 0xad40b181cb09e6)) (q (w 0x18411e846f0a86 0x9400d800f0946 0x89a0dec1770372 0x5cc4ec41e58a86) (w 0x13f415e81e483ef 0x150c0cd84a1044f 0x3c2518061047a 0x6f40e2831f0036))) (q (q (w 0x91623782e103ee 0xb640ba829d04b5 0x8f40bb81bd048a 0x6e400784a300c2) (w 0x5de23782e103ee 0x18411e81c5044d 0x7140718162838b 0x324190819b0942)) (q (w 0x128c030854302ee 0xc7c0dc801b001e 0x5de23782e103ee 0x716009822d039d) (w 0xe0409f8a230df5 0xc4cb80210b2a 0x15cc37786950e2e 0x7141b684f106ca)))) (q (q (q (w 0x129411e84810556 0x128426b81770946 0x6c23785430336 0x8f40f2800f004a) (w 0x18f40018648838b 0x6f2012c025038a 0x147c12d84cb053e 0xa2c06481750256)) (q (w 0x8f42378177004a 0x960dc800f0946 0x209a064c0c30515 0xa6442d412b81d2) (w 0x6e601286de82ef 0x1972064c0bd0191 0x1b5407182a70826 0x19c09f81450c3a))) (q (q (w 0x2e436e86d30042 0x39c342863b1566 0x3c25284a30902 0x1282033c1b9004a) (w 0x29f44d184131312 0x1fac36a837302f6 0x87409f814503ea 0x1b74369802100d2)) (q (w 0xf8c31d85430902 0x7da010c685047a 0x58c00b82a510c6 0xf9c2a5845d086a) (w 0xe943fe853907be 0x94033802102ae 0x3c25184a50036 0x150c237823d0372))))) (q (q (q (q (w 0x12840e7828082c7 0x55c0a9828b0336 0x6c01280670042 0x6e400784a3094a) (w 0x58c2a1846f047a 0x159422f8568837b 0x7142658a46838b 0x123c27a82810f12)) (q (w 0xf7c2978061047a 0x6f421a83d70a86 0x940dc80670042 0x129400d846f0946) (w 0x20e40d341f5801e 0xe2c04e41a78936 0x28e430a409d8116 0x9c04e81a70c66))) (q (q (w 0x96c11a80b9005a 0xa2c0e281750996 0x5ec0cb819b0f12 0xf5c29781f50942) (w 0x84030843507be 0x129400d802500ce 0x8f40dc800f0946 0x6f40b1854308de)) (q (w 0x5d4064825a804f 0x65c0cd87890516 0x9c1f383ed0942 0x19c0108061037a) (w 0x128c252801b004a 0x11bc11e81b9001e 0xa02013c1630a86 0xa2c0cd84a10afe)))) (q (q (q (w 0x840ab844702a6 0x129400d802500ce 0x8f40dc800f0946 0x9c0b1854308de) (w 0xf5c3bb83e6805b 0x840138547005a 0x6c01281b900ce 0x11bc00784a3094a)) (q (w 0xff4204851a801f 0x8606083be8037 0x5414385070c19 0x2172012c0110016) (w 0x9433c402782a2 0x7402180d6805b 0x3544a1872104d2 0x19e29e8230803b))) (q (q (w 0x27613281f304cd 0x2a2a06bc0fb0271 0x2084030415382be 0x57e25d806082af) (w 0xc2a0b1c40b11a9 0x53c3db4197809e 0x6e620987ca834f 0x13a20dec3a30a15)) (q (w 0xe2c18e415382a6 0x7ce2a083d4838b 0x19720fac14b1051 0xac40f641f78296) (w 0x89e0d8871883db 0x8b62008433146d 0x147424c81f90369 0x16442a68428836b)))))))) (q (q (q (q (q (q (q (w 0xb601682bc8463 0x14b42ce81f90931 0x3414542358a76 0x9ae07e80f9048b) (w 0xa4620982a7023d 0x25aa144c28904c9 0x6d2149c53d086e 0x15040ba816d1552)) (q (w 0x128c4f6893708de 0x10e415b8806836b 0xa7e1ca88fc853b 0x8da15ac0030db1) (w 0x1b642098151038a 0x1b9c3c782b50dce 0x10e40dc42b7856a 0xdc410384f88373))) (q (q (w 0xae607283010276 0xa2c06480750521 0x1b9a161c15110be 0xb3621c82b5856a) (w 0xacc35b42e594e6 0xf5c32180e70d4a 0x1e3c2328a1706c2 0xadc3128413029a)) (q (w 0x1c342c98709056a 0x285a15bc2e50b1e 0xad415b8435085e 0xcf44e286d8856f) (w 0xad415b82cd131e 0xad41f086d8856f 0x3a44d342b7856e 0x1a4c0018684859b)))) (q (q (q (w 0xba6219849285cb 0x11aa181c4111419 0x1d8a183c467067e 0xfda185c1410442) (w 0x5ba187c0fd0802 0x16120b7c54d01fa 0x1dea18bc54d088a 0xcd422d4319847a)) (q (w 0x181c17e81f106f2 0x170c2e285c90bc6 0x36c46581850b7e 0x215c516829b1232) (w 0x222c4c880d103a2 0x5141e482b30ec6 0x61620c88c681b7 0xef40e8c48b0d51))) (q (q (w 0xbf618487fa83e3 0x24f2184c2e30775 0x8bc332431d905a 0xcc603c87d88647) (w 0x119219cc0010d35 0x39c01e4341872a 0xd0e2a38598807b 0x634d800103a1)) (q (w 0x34e0d9830d01a5 0x1a9a1a3c53f0f15 0x18c22b40d381a6 0x1a7c31a81450d36) (w 0x34a1a4c1f10d3a 0x14f434f86530f46 0xd2420e80010d56 0x7c434e80630c6a))))) (q (q (q (q (w 0x122a000c69b0d52 0x122a031c00105e2 0x10344a840d38672 0x106193804083e3) (w 0xf1c03182070e69 0x1aac00086530d52 0x635480d303a2 0x18e1ff840f11b5)) (q (w 0x21f2069c0c11181 0x16840aa41d181aa 0x11bc251893482ab 0x4e4087890e840f) (w 0x1c1a19cc0890296 0xc36b434989ca 0xd662c98774869f 0x1021aec4050fc5))) (q (q (w 0x10cc18740418882 0x3a4070828a861f 0xdd623886e286db 0x138a1a7c34f0dc9) (w 0x2fc2844379888a 0xe44236437d957a 0xe9644a80008743 0xea620884010019)) (q (w 0x26e21d6c7bf023d 0x21621d7c4070836 0x30412d43b18186 0xe9c18440c18482) (w 0x48408e4241801a 0x47620b8081023e 0x48615982b10355 0x15a20d5c4f112b5)))) (q (q (q (w 0x100c1cf8945049a 0xb1c09c424d8a92 0x1efc27d43098112 0x2f407c83090e96) (w 0x45403c874a873f 0x82404f41158612 0xa82104c9bf09fa 0x912150c5370756)) (q (w 0x29ac20082458026 0x5c12243ab8822 0x5460a883a0848b 0x9ac08b8075072d) (w 0x106c1224007800e 0x1054122426b880e 0x2ac16a43978806 0x2ae1d9894707ee))) (q (q (w 0x99a1d0c17b138d 0x10e437241bf837e 0x76c1d5811e876f 0xc405180890116) (w 0x1d40a580350056 0x18543e38a888057 0xe8c22181008063 0x76e14685528203)) (q (w 0x2146c7d50765 0xf944b343bf909a 0xf262268612878b 0xa141e5c91d0001) (w 0x284472806e879f 0x26402384bc80df 0xf560d780790fae 0xf6655e80bf0bd9)))))) (q (q (q (q (q (w 0x1bc04487950d25 0x52c327845906e6 0x231c000406f841a 0x114c18982dd07d3) (w 0xf6414c82d300de 0xfe401881450296 0x1be342830505de 0x1bc169c2e50d0d)) (q (w 0x3dc01180ba80df 0x280c2d88095062a 0xe6c40940bb9176 0x1d44d8804b05c6) (w 0x217c1ce85ed074e 0x2ec34382ff060a 0xdec22b8685018e 0x52c0a2806f08b6))) (q (q (w 0x12e00082ef0062 0x7d2037c0c51281 0xf340f382850382 0x106443980c7123a) (w 0xc43278001073a 0xb94343869305de 0x35a05dc41d0d0a 0x28ac28d82ab06ce)) (q (w 0x26c106832300f6 0x1540a5878f0142 0xc402581af0c9e 0xb94343869305de) (w 0x11641b989310d22 0x1a12018c1450176 0x3dc16e80b9114e 0x115c1fc8031062a)))) (q (q (q (w 0xbbc17286870176 0xd6c0004031828a 0x2ee06380008097 0x27b206bc38f06b1) (w 0x160a1acc4bf0faa 0x21221adc4ed1306 0x108c462439b8896 0x4f4081813a879b)) (q (w 0xf66224851a8207 0x952063c0c70759 0x279c1628537050a 0xec2978568875b) (w 0xf8c1d682c90b2a 0xeb655082d08593 0x1e521f6c9eb1371 0x26e43af807b121e))) (q (q (w 0xe542c98a5d045a 0xfbe209814f0cbe 0xfc61d880830fad 0x1d6c0b384cf0591) (w 0x27c035804703f6 0x4b407d81290422 0xa9c148811b0192 0x197c0a784130002)) (q (w 0x23ea023c45d00f6 0xdbc0cd800f095e 0x39415c8371049e 0x22c1f182c30602) (w 0x117400080471372 0x4ec0a7858f08c2 0xb0c234808301ca 0x53c21c878f038a))))) (q (q (q (q (w 0xbda023c3ef0826 0x11c1f141298722 0x3240fb40478002 0x11a421c83e2825b) (w 0x3c4a986ae82cf 0x282c022823b095e 0x84431d805500d6 0xa9c148812d0172)) (q (w 0x8243f986d900a6 0x4a412286d300f6 0x10fc21984390dc2 0x61c1f786dd083a) (w 0x14e0a78413008e 0x1abc25088670db1 0x2744027804d039e 0x123405781390c76))) (q (q (w 0x4b408d8a990106 0xfbc32f8001054e 0x119c2c78549030e 0x14cc294878f0da6) (w 0x119409480fd0ee6 0x14c0a78413008e 0x1361518000808f 0x2029c1710001)) (q (w 0x954000405582ca 0x4b612c8000815f 0x20b2c27f0001 0x95c00041718e3a) (w 0x73e12d8000838b 0x20fbc25d0001 0x2f400040c38186 0x7ee1298000817b)))) (q (q (q (w 0x20b5c16b0001 0x8f400042098506 0x8f611f80008477 0x20b6c16d0001) (w 0x5d4000417382e6 0x8fe128800082eb 0x2127c2a70001 0x1dac0004251854a)) (q (w 0x9563aa800084a7 0x212bc7b50001 0x1efc00042598f32 0x9763f6800084b7) (w 0x213fc82f0001 0x21cc00042839062 0xa9642f80008547 0x20bcc1790001))) (q (q (w 0x236400042a78fe2 0xb0e44680008573 0x2164c8830001 0x244c00042f79146) (w 0xdbe2c480008603 0x21f7c80d0001 0x26ec00043f39366 0xe661cc800087eb)) (q (w 0x201bc0370001 0x1b4400043f79202 0x10264d88000880f 0x2208c9ff0001) (w 0x17440004429941e 0x111e3748000888b 0x2227c70f0001 0x138400044539492))))))) (q (q (q (q (q (q (w 0x11763a5800088af 0x222fca450001 0x1d24000446589a6 0x11b6548800088cf) (w 0x2131c2630001 0x6a400041c7838e 0x5660ac80008353 0x214bc2970001)) (q (w 0x8400040b38166 0x32606480008043 0x20a4c1490001 0x6d4000400f801e) (w 0xa461488000836b 0x218cc3190001 0x614000447191ee 0x3060608000830b))) (q (q (w 0x2069c0d30001 0x81c00043b18762 0x9361268000840f 0x21cfc39f0001) (w 0xa840004115822a 0x31e06380008543 0x912000c3f10001 0x161a1f8c405082e)) (q (w 0xd0e29d858b0686 0x11d612d87f508b9 0xa361f0839d0519 0x96a23bc53d11bd) (w 0x27aa08ac1150612 0x3e41454309829a 0x8b421f83ec88fb 0x11042c043ed8b22)))) (q (q (q (w 0xe92242c53d0a9a 0x14ac096448b801e 0x3cc05c812c891b 0x3ce1eb84210196) (w 0x10640f7852f0591 0xdd20f7c24f0176 0x13c12544218816 0x130c0b9847e809f)) (q (w 0x123e29388dc8497 0x12462af85190f29 0xbee21182fb0781 0xf0629780bb0789) (w 0x3c4123813f0681 0x32c1f0839d1102 0xf161c4826e8683 0x10e41e2801b0681))) (q (q (w 0xdcc4a843418c66 0xc5418987c7078b 0xbbc20683b305ba 0x18cc1f0839d07ae) (w 0xf6a1a0c4390682 0x14941d980ab05ba 0x25ac03740ab873a 0xdcc1c882450156)) (q (w 0x3c4123813f046e 0x6c1f0839d0c9e 0x1852037c4390172 0xb741af8313078a) (w 0x32c1eb82ef0766 0xf841ce843900de 0xd04319801b0d22 0xf841ce801b076a))))) (q (q (q (q (w 0xf8442286928037 0xe2c0f8406f873a 0xf843198a390c2a 0x1bc05c801b086a) (w 0x1be2c8895c8037 0x73a00dc01b05a5 0x7c602680ab80a6 0x8de1fa8075119d)) (q (w 0x242a123c44307b1 0xec1e742d3882e 0xee41718031048e 0x6c344839d018a) (w 0x1a1c34986330832 0x8bc47040c585ca 0xdcc04f890f098a 0x24c422c807b0d22))) (q (q (w 0xc401d841d048e 0xcb40a585ed0106 0x31420c839d0c9e 0x1a1c3498633028a) (w 0xc600d868905ca 0x7aa062c3cf0d25 0xe74123c923083a 0x18cc3e38545028a)) (q (w 0x18541c182e50d0e 0x6c34480c50062 0x1d4061811e8037 0x3162c984688063) (w 0xb3a172c3770a09 0x6c342418b8316 0x164c127856a8037 0xd06207875c8627)))) (q (q (q (w 0x2a9a1afc0030c75 0x13241224373887a 0xece023861c86ef 0x18ec00180d514e2) (w 0x21942b343c58006 0x38431c43cf8aca 0xd7c32440e18e9e 0x115c20380e086bf)) (q (w 0x2732070c23b0412 0x110c3ca84c703c6 0x183c4688a7d148e 0xf7c402863f0c8a) (w 0xb3418283e10556 0x18c40cd80e906d6 0x6c1ce85450476 0xcb431c40e181c2))) (q (q (w 0x6120cdc64701c2 0x1e540e782cd915e 0x8400480e714fa 0x8ec31880e10336) (w 0xcb416640098c8e 0x840e7835f0c7a 0x269a070c24f0476 0x66e07481950582)) (q (w 0x147445384730955 0x27341c984c5082a 0x110c106849b09fe 0xf7c0d181a50892) (w 0x151444e804f02f6 0x58400d80e9073a 0x2cc320419b8336 0x93c0e7819b148e)))))) (q (q (q (q (q (w 0x24323823b0c62 0x151412c82090c96 0xd7c31e80e101d2 0x165c36340098e4e) (w 0x1404393866f01c3 0x261af863d0012 0x166a0cdc45f0035 0xbaa066c0cd01a2)) (q (w 0x187a0a9c92b02a6 0xa640a7863d0862 0x8362c9840b0e9a 0xb3620589a9069d) (w 0x187c3a1841d12a9 0x83431e82cf0282 0x54c3a6801b0532 0xb3437782b3069e))) (q (q (w 0x54e2c9840b0d62 0x2ada106c593006d 0x152452e88db071e 0x18a166c5931256) (w 0x31410682cd087a 0x297446d4063871e 0x164c495854900c6 0x1e7a031c14d0826)) (q (w 0x31611b84750b32 0x6a106c5350389 0x14dc057416d82da 0xbae29881c4859b) (w 0x35424c817b04cd 0x9a417783a084cf 0x99c24782ab1286 0x99e29d84e501aa)))) (q (q (q (w 0xdae22484430f65 0x25a413c818904b5 0x2621d0c2090476 0x2240c481f902f2) (w 0x5941f7807508ba 0x38c06e84530c72 0x14fc11d873b04f2 0x20c0cf43d9858a)) (q (w 0x112c1a8813b0382 0xe4c2cc419f858a 0x80c0fc809f0b06 0x105c1e080c70112) (w 0x18f431d80030407 0xf244e6807b033e 0x14fc11d828106f2 0x9021c9c2c50c62))) (q (q (w 0x203c27b824187ca 0xe9c09243c183ae 0xa404d43a7889a 0x16640898363039e) (w 0x49c1208237018a 0xc0eb83a7022a 0x114c31c80750c76 0x39c07180dd0c7a)) (q (w 0xb141ec82090726 0x8ec22881470c1e 0x18f204dc631027e 0x31632180e71036) (w 0x31422280490501 0x4fc11d843f058a 0x12604d863f0a7e 0x9e08f80270191))))) (q (q (q (q (w 0x1cea04dc23b0db5 0x26e11d809b0412 0xdd403d82030da9 0xf24222819f0f66) (w 0x188416289a306f2 0x4fc11d809b0cce 0x1240a281410a7e 0x9c41f786f08137)) (q (w 0xd5a062ca510476 0x30c1e083f503fa 0x96c0554127858a 0xe9c093819f88ba) (w 0x8ec06283750daa 0x294403a80c30cce 0x1042062c62101ce 0x9e40c4845d00aa))) (q (q (w 0x8ec10483a112d2 0xfb2093c2c50a7e 0x1bc37a8395081a 0x7f616280190516) (w 0x1bc18483170019 0xf8a101c43f0b22 0xc1c234833d0812 0x67a11bc00d0752)) (q (w 0x258c297823709ee 0x30c005843f0ffe 0x82c2ae8072833f 0x5d422e836f0122) (w 0x2c0e780530052 0x65c1b840298186 0x1cc08989f3030e 0x96c048820b0fde)))) (q (q (q (w 0x2c21f85790052 0x96c02982c28053 0x2c0148a6f08ba 0x80c0b7819f0186) (w 0x1342014c13f087e 0xb8c4fb834d052e 0x30c005898f07c6 0x1c401c405380fe)) (q (w 0x12b40298391067a 0x13411f807f0186 0x341d4807f023e 0x1ae411d82710052) (w 0x80c0b780c3024e 0x39c07180dd03fa 0x26c062843f0a7e 0x4fc0248141028a))) (q (q (w 0x102430e4029858a 0x5e445781130aba 0x14bc23882eb0272 0x24f41f787d30402) (w 0x30c0148279063a 0x38c06e812703fa 0x14fc11d843f058a 0x5040a2809b018a)) (q (w 0x11d2014c13f0092 0x27cc01585eb13c2 0x1b7c315840d03ae 0x7940648061087e) (w 0xd2416282630476 0x19040a086b9087e 0x79406e83490516 0x4fc11d843f058a))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2015c029001e 0xac0078039828a 0xa400786410052 0x3e4055828a8057) (w 0x4dc2d1825b0192 0x268c21f815b0692 0x8ec16281e514fa 0x126014802b027e)) (q (w 0x11d44e684170c75 0x114c0a3860f0792 0xe409f83790c7e 0x79453e89a302b6) (w 0x3c11d8049058a 0x24ba015c0290056 0x123416088af01c6 0x71c180832d0772))) (q (q (w 0x14a411d840d0176 0xe412986de8073 0x14e07183b08093 0x842038c35f0c79) (w 0x4cc00981090722 0xc3c13a8045034e 0x11604185290a4a 0x10a43ad81290001)) (q (w 0x9dc52382bb009a 0x440a0861d008a 0x12402983b100e2 0x14a42a2830f0072) (w 0x1b7a000c13f0a4a 0x50401cc61d008e 0x227c00d404580e2 0xb040b083a104f2)))) (q (q (q (w 0x71c180812d038a 0x8ec03880450176 0x126c0d240458002 0x5843ad81e10f3a) (w 0x1cac16c82570036 0x96c0b288010076 0xa0c0bd8a470576 0xa9455a831902e2)) (q (w 0x402280e70872 0x1882000c13f0476 0x18fa022c60f028a 0x972023c141028e) (w 0x1e74324822f0b2e 0x1bda024c23b0c72 0x1e74379822f0e46 0x51437d865b0256))) (q (q (w 0x291c0b280790092 0xa9455a81710556 0x4fc11d854501ce 0x402380450056) (w 0x5141ba86f88093 0x6000804900e2 0xe2c1c883ab000d 0x30c03a88e5053e)) (q (w 0x131c18940498112 0x2431d40718826 0x7ba004c02b0c92 0xeca039c0bb0166) (w 0x1c403980090282 0x78a038c23b027e 0x6541228a3b0992 0x2ec1ae881712ae))))) (q (q (q (q (w 0x38c209824f0766 0x7bc1d94073948e 0xbc23e407380e6 0x32414882c30232) (w 0xbe0398413049e 0x152426280371371 0x111c189859314ba 0x82409f8071005e)) (q (w 0x104c00481410002 0x640dc8662805f 0x2c0088061050e 0x240a0802f002a) (w 0xd4403c81168033 0x3f419580930186 0x10e415280e70802 0x1c61a5889c805f))) (q (q (w 0x1ce07c80bd0231 0xec402980830265 0x7a029c1190176 0x1fe05d83b10212) (w 0x24607181a70025 0xb5416c83b90bf5 0x1fc08f807b0122 0x14c07e80fb0646)) (q (w 0x14e0398031072a 0x8bc08f807f0235 0xe540298a4700f2 0xb64139853880a7) (w 0x2aac0ed8133002e 0x10cc087807b0026 0x22414f8049087a 0x96c52382290672)))) (q (q (q (w 0x1261ca823b009a 0x1ce09c826d0269 0x124029840d0dbd 0xac09f80010032) (w 0x291c04080c68093 0x12431540538582 0x19e400c80090282 0x1f5438140498032)) (q (w 0x7e414085290772 0x31c092812f013e 0x91403d879100a6 0x18411d8469045a) (w 0x4fc20683730176 0x12401580190b2a 0x10cc041807280a7 0x1c122828b01fa))) (q (q (w 0xcb41b980530722 0x165409f840d0176 0xac00c80010092 0x1cc041802e800f) (w 0xbe07e843311ce 0x9140a8839102cd 0xbe03083ab005e 0x27c1a881d90585)) (q (w 0x44c088810d07c6 0xdcc1c5807308d6 0x4fc017843d0116 0xac2ca80610412) (w 0x1c00080190092 0x240a080190c56 0x1bcc00786f0800f 0xbe37b84d90033)))))) (q (q (q (q (q (w 0x15cc1b5808b1499 0x107c073841b04d6 0xbc37c824f06ea 0x504022813f0972) (w 0x514003802b0df6 0x20dc00c402f8012 0x6c37b821d005e 0x1c01586fb0412)) (q (w 0x6600481450002 0x1be2017c2ab00e1 0x21bc0b081cf049e 0x82400d823b0176) (w 0x51400080070daa 0xb2c2ba40498012 0x1c01586fb0092 0x79a015c009028a))) (q (q (w 0x233c0fd87b30836 0x131c03c822f03d2 0xdd43c783510382 0x107437c8667049e) (w 0x504022813f0056 0x240a28001000e 0x164c1a040018032 0x262a3873c800f)) (q (w 0x6635880030d5d 0xcba015c419075d 0x3ca024c42f086a 0xf841708049050a) (w 0x180a029c25f115e 0x22bc16d828b12de 0x1514029861a80e3 0x1243d682ef0306)))) (q (q (q (w 0x6c03482dd05c2 0xb5403886310952 0xbb2024c5fb0516 0x12602482f904de) (w 0x1832029c0030c05 0x196a024c0490a06 0xb543188049028a 0x2e412781ce8093)) (q (w 0x2984318801b0ba6 0x5742f786790092 0xb6c14588af05aa 0x1240af85ee8093) (w 0x1240c240718c06 0x126029860d0c06 0x402029c01500e1 0x11c02240718aa2))) (q (q (w 0x10629e8040808b 0xdca023c31f0359 0x14f41cd4073829e 0x206030829680ff) (w 0xe7a048c14b06f9 0x52c08a4015802a 0x26e0a584748127 0x6a04fc5610921)) (q (w 0x15400d40ab8456 0x2f6254801a80ab 0x6a062c4a50035 0x89400d40c7894e) (w 0x1b6036801a81bb 0x6a035c06b0035 0x82400d40e382d6 0x3e60c4801a81e7))))) (q (q (q (q (w 0x6a07dc18d0035 0x64400d40fd8326 0x4260b4801a8203 0x6a086c18f0035) (w 0x6840ce401b836e 0x4460d08284821f 0x124192832b1371 0x11ea024c0530642)) (q (w 0x7fc087411382da 0x45605e8112821f 0x13940ab82d7092d 0x31c30482db0516) (w 0x46e29d81178516 0x182208fc04b0bf5 0x81407a411b8236 0x1a400080570ba6))) (q (q (w 0x2ac03680a2824b 0x30c0f840a380ee 0x13cc1a141278a62 0xb8423f4129858e) (w 0x136c172412b8982 0x4ce1fe8244825f 0x90c13b80f90395 0xfca09bc6c9057a)) (q (w 0x1ac48a413982da 0x1e5419f835a8283 0x151c26280090ac6 0x51e27687948013) (w 0x2e005801100a5 0x463ea8417114d 0x296a029c2f50911 0x121a0a8c0c701f6)))) (q (q (q (w 0x5c08f415782fa 0x103c1ff800d0026 0x57621a846282b7 0x5b404f82a912dd) (w 0x6d204fc00b017a 0x11fa0afc4bf001e 0x26720b3c0bd02da 0x5a629e84370526)) (q (w 0x8d20b5c4a30d81 0x5be27285570f4a 0x5c638585170d79 0x60c2c3836902d1) (w 0x5e621b839d07c2 0xfdc1da89670265 0x4c00680488267 0x6f417e400d802e))) (q (q (w 0xba4404800c8027 0x24da00bc3e1053a 0x95a084c1090986 0x3a418c418780aa) (w 0x61a074c0f3021a 0x17ba0c3c0f304a2 0x66c1df81c50152 0x9e407c8795021a)) (q (w 0x8ec0c38137005a 0x1664357853f01e6 0x66c1e740a980c2 0xf209bc27f030e) (w 0x4da01ec44b058a 0x4de07980610a8e 0x2a605486af0dbe 0x109a0c4c9930c41))))))) (q (q (q (q (q (q (w 0x135c28281d30676 0xaac15682b10b16 0xcd414a418d883a 0xf5c25c82ef025e) (w 0x99414c80cb0ad2 0xef429e818d10a6 0x10741fc83810ada 0x151c0a2893107d6)) (q (w 0xbd417d8222831f 0xfac36f818f0da6 0x1b743d181451262 0xf9c054863b0db2) (w 0x2f404740a98daa 0x431b408f8b1a 0x1434442418f828a 0x92c296807f1452))) (q (q (w 0x2f4225811302ce 0x1b7c04786d680ff 0x1b54054863b028a 0x2a615b870a811f) (w 0x42c04680e50269 0x236030825b0192 0x28403d80870489 0xe2c122407b803e)) (q (w 0x279a043c07b0722 0x276c09d852f035e 0x72a085c53d086e 0x7c0508079010a) (w 0xc9c020801308c2 0x14f4030806b010e 0x24c036855c8027 0xa9421b80e5023e)))) (q (q (q (w 0x534072810a803f 0x7c08540418192 0x10044f980a2803f 0x184020801e810b) (w 0xe2c051401f829a 0x10dc013811f0756 0x2ac009404180f2 0x7c51482bf0082)) (q (w 0x4e030814d054a 0x4c00f804d1451 0x1874155801e8083 0x1dfc020861c803f) (w 0x23c36e80610c76 0x7c05b810a8083 0x4c30e401f8556 0x18ec0a6801f0d4a))) (q (q (w 0x1b7404780410532 0xf1409b86ae8027 0x4c36f86d30b1e 0x56c2b54013811e) (w 0x7e2c8830d098e 0x340e5828f1315 0xc34003801f09da 0x26e2003c3c705e2)) (q (w 0x29fc23584010712 0x10fc2c8814d0612 0x56c075401f87c6 0xbc40a380068083) (w 0x197c04780130dbe 0x1e0478013003e 0xdda009c221070d 0x414330841f09ee))))) (q (q (q (q (w 0x112c3e9878f020e 0x166401e401f8a8e 0xd4c1568120807b 0xf0c1c7800c809b) (w 0x10dc4ac852d02de 0x32043c2310b22 0xc342c68009090a 0x81c0a8845c8013)) (q (w 0x2782047c53b08de 0x24e29d81510a5a 0x4040c3802d1381 0x2862050c23b01e6) (w 0x28e11d80f30202 0x14ec2c785ab0081 0x28c0034041886e 0xcc02680128147))) (q (q (w 0xdb2009c2211342 0x270413e82bd02ca 0x197c11d80f30202 0x26a019c0070a76) (w 0x1b403a8159006a 0x4c0f983f90c3a 0x1c24083e70f46 0x1540e6863b0daa)) (q (w 0x23c4094865f08ba 0x1c2b680330d5e 0x8640df40138dba 0x16cc06c81ed055a) (w 0x18ec06a8145003a 0x1b5436e8381049e 0x1abc2a384810da6 0x4e00980070142)))) (q (q (q (w 0xb1c04480dd0415 0x1b7a00ec4f301f6 0x10436f40138026 0xce00380130cbe) (w 0x50401380850235 0x117412d80ab00f2 0x53c21f856d002a 0x354538861d003a)) (q (w 0x4c003865f0c76 0x28c35780330da6 0x4c04786d68027 0x2a8a003c65f000e) (w 0x13244d6401382fe 0x30c41f81ce802b 0xa2c1f3896a803b 0x23423889e0804f))) (q (q (w 0xb344f3403384b6 0x32429083050196 0x53421b803303ee 0x5141308a2a8067) (w 0x10614c8868806b 0x8ec000802f05a1 0x1b74357863b043a 0xd431d402f800e)) (q (w 0x1c01786dd043a 0x16e438940358daa 0x13645480cd01da 0x28540b080330db1) (w 0x197c10e811110de 0x1b74017803504be 0xbe31d800700d2 0x1b7c2a380410cd5)))))) (q (q (q (q (q (w 0x1c10e863b028a 0x1ae4019c6d50dba 0xd41e286ae806b 0x1b7c019802f0da6) (w 0x1744558952805f 0x25cc028810e8067 0x1534220842a806b 0xd40da84c1001a)) (q (w 0x1b7a020c4e50162 0x23c4357802f127e 0x135c0ab40518ada 0x1c01786df0492) (w 0x1b64028856d11e2 0x23340e185d280a3 0x18ec02bc05706aa 0x1b4c36c86af0052))) (q (q (w 0x1b62014c00700a2 0x1b4c003802900a6 0x3c36b402980a2 0x18ea028c6af0052) (w 0x14412f8041074a 0xbc27286d30012 0x1b5432f80290a76 0x5140e84009800e)) (q (w 0x1b5400380090c76 0x17d40b1400780a2 0x164432f82b908da 0x1e00386df005e) (w 0x1644118816b0019 0x854048400989ca 0xe7429e8a6f0f2a 0xa52014c4190a8e)))) (q (q (q (w 0x135c282833b05e6 0x1061f58381005f 0x28a412889330d69 0xfe420e8041110a) (w 0x18dc0c787a31262 0x15b435d86b30d6e 0x1062a38061077a 0xa6c19a84831231)) (q (w 0x12e409785050be2 0xb4414c8213083e 0xfac0c682cf0316 0x151c498845b07f2) (w 0xa43ea40518702 0x14e10d818503ae 0x27a43078051027e 0x18429e86470c86))) (q (q (w 0x27202ec0070a8e 0x74c2e585c10b4a 0xab4158858b09ae 0x15c42e640758556) (w 0x28ac0c585a70426 0x17c03a886110a6 0xe0402881eb00b2 0x151c003839d0a7a)) (q (w 0x13dc1224051828a 0x26c0eb886d068a 0x1840c280bb049e 0x19431480598a8e) (w 0x14f422d81eb07f2 0x16202fc007073a 0x1ea423b40598832 0x277203ac2ef0622))))) (q (q (q (q (w 0xaac2c5805f00b2 0x51400385470a7a 0x17e03281c880b3 0x17c07b81c30629) (w 0x32c06883df05de 0x28ac0c5818104ca 0x144384805910c2 0xe7429e805d028a)) (q (w 0x112c2cc8041000e 0xa43ea846480b3 0x2ec20c81d70296 0x194014c621030a) (w 0x1841ce853d03d6 0xa202ec44b0dee 0x184003805d070a 0x112014c44b0dee))) (q (q (w 0x112c014813f00a6 0x1c02c86f70c7e 0x1a029c59900c2 0x1f5a02cc053006e) (w 0x22c1b28a290156 0x18448285850b02 0x1ac036828a80bb 0x16602c864880d7)) (q (w 0x161a020c0410d79 0xfac2b682ab005e 0xc6c1fd402f883a 0x2542f985f9085a) (w 0x24c41f5856d10c2 0xbc3854079828a 0x7ac020805100f2 0x1e8c1c08931083a)))) (q (q (q (w 0x1c1ce853d077a 0xbe02c814500a6 0xbc38a8761000d 0x2ec0e7402f80a6) (w 0x18fc01486f88083 0x151c37c4029805e 0xa409f804500ba 0x14c29e802f0896)) (q (w 0xe5c08186728053 0x1f4c17781af06d2 0xe7416280e70076 0x1c02017c0070a8e) (w 0x276c0d7813d003e 0xbc16280e70076 0x1c1ce853d0a8e 0xa401e802900c2))) (q (q (w 0x52c0c4401f8896 0x39c3e989db09ae 0x151c37b853d058a 0x112c00f8029007a) (w 0x6cc201800c803f 0xa629e8097061a 0x122012c007004a 0x3410a802f854a)) (q (w 0x1fc173812b03ae 0x14f4381816d017a 0x7c0128007073a 0x16a403a8454804b) (w 0x14f407a80f703d6 0x9ba01ec007073a 0x5a429e818306c2 0x1c00f83e1073a)))))))) (q (q (q (q (q (q (w 0x45c1718244803f 0xa940eb83f107d2 0x14f44b6853d0ada 0x116003801f073a) (w 0x1b403b80ab0131 0x37c1b881170472 0x85409181311452 0xbfc1ef84f10ada)) (q (w 0x13c41a1800b0a7a 0x1c00f839d008a 0x60c2aa8132808b 0xe7429e83e10526) (w 0x1c00f80450016 0x960058024803f 0x10ac1e1811d0019 0x1240e781270a6a))) (q (q (w 0x25b415281d704b6 0x2ec005853d073a 0x24c2fb81cb00aa 0x14f401284e5018e) (w 0x2c003801f0052 0x4b40718892804b 0x3cc11d80d304b2 0x48c0bc404581d2)) (q (w 0x2c063808680a3 0x1644033801700a2 0x1c29e801f004a 0xe040a280fe802f) (w 0x14f435d8637003f 0xf5401d4025873a 0x14e0bb85b280a3 0x192402ac1110795)))) (q (q (q (w 0xf202cc017000e 0x5c03481450f4e 0x1c02c8025007b 0xf435e4025802e) (w 0x1c01280290c92 0x402940258016 0x191c2a38381043a 0xb41a3403d8c92)) (q (w 0x2e403a80cb0166 0x42e980ff01ea 0x122c00f87150e12 0xef401e83a500d2) (w 0x8ec003839d0a7a 0x26f440a401f802e 0x177c2cd85bd0026 0x1eb401182df0bb2))) (q (q (w 0xdec07a8075014e 0x438585d301fe 0xa432480690916 0xe7429e83bd003e) (w 0x940058017000e 0x5c02a80068027 0x1200fc0130df2 0x1fac45580a7007e)) (q (w 0x410e85d301ea 0x1a412f82a70dee 0x7c31f86f90016 0x1600983bd002e) (w 0x112c002804b000d 0xcc42248a9c800b 0x52c073838d0116 0x31423c40138016))))) (q (q (q (q (w 0x7e2248332802f 0xe8c221805106a1 0x32011c00b0296 0x32012c38b0722) (w 0x10e40a6830914aa 0x57400640298b26 0xf62c980d703be 0xa3201fc54112d9)) (q (w 0x32028c42f086a 0x32029c417080a 0x2c0e540118022 0x176005879480b3) (w 0x2382030c00b04b5 0x2c52340678016 0x1d600581f480db 0x5ba03bc00b03cd))) (q (q (w 0x14401e400b8016 0x1d201ec3e10816 0x8e2218023045e 0x1da00bc46f002d) (w 0x14b44b740758832 0x1e9401640779256 0x1c2a016c06f09d6 0xe0c123406f856a)) (q (w 0x1e3c01440798286 0x1c4023800c8053 0x4240a8805300b2 0x1bb2023c0b108de) (w 0x1bca029c719000a 0x150402340718152 0x1960328078808f 0x51432683cd0375)))) (q (q (q (w 0x6435e4079884a 0x1fe05883588033 0xe240d5802d0069 0xb62c880ad0946) (w 0x1b8201ac06d1139 0x18c3754085800e 0x10ec0058958810f 0x262c880090712)) (q (w 0x2e1ae82d30019 0x21b2044c597006d 0x120c475408b849e 0x1df408a805f043e) (w 0x218429a888b0536 0xa640e787630316 0x14043248145059e 0x2ec0b680530566))) (q (q (w 0x11e37680470e16 0x52c00581990e15 0x18ac1e8804900b2 0x5840b98175047a) (w 0x714233820d014a 0xb3c14c82a503ee 0x11c2e981110172 0x19240a2825f0566)) (q (w 0x42005c0530dda 0x39c00780130046 0x174c03280b90c56 0x2c35e8545008a) (w 0x1bb41ce8649028a 0xacc39180da8017 0x1af42a280448023 0x24c41d6821d0022)))))) (q (q (q (q (w 0x14c00587150702 0x2e32481450dda 0xef4037832900f1 0x19245168019001e) (w 0x99a008c00b077a 0x2b447783670946 0xef4324886700de 0x4e00887190016)) (q (w 0x8ec39d814914f5 0x3cc09287ac8047 0x3c03782f50046 0xef432480130032) (w 0x4e00887190016 0x11632488670015 0x1e8c07882a10f9d 0x44c1a283e5132a))) (q (q (w 0x1bc23780c5002e 0x514228816d008a 0x3540098715077a 0x5140e886490016) (w 0x113a022c00b0c92 0x5d40d18a7b02f6 0x87414c804102c2 0x8ec01180f310b6)) (q (w 0x4c38a80450032 0x2c1de80110e32 0x1bb2005c649028a 0x4600586f90096) (w 0x2f443381b100dd 0x4e3248011077a 0xdfc03780c50361 0x441de80130e2a)))) (q (q (q (w 0x219c03740138c92 0x2c37c80bd0012 0x1c643248011077a 0x207400d40098026) (w 0x774060808101fa 0x44c1a284d5132a 0x11bc06280170a76 0x1c64004886700de)) (q (w 0xef4324816d0026 0xb411340098022 0x2c37c81710946 0x97c3248011077a) (w 0x10c0aa40138012 0x218413484dd0512 0xcdc4c680ef1286 0x87401980d50566))) (q (q (w 0x7dc4f08060802f 0x28440b080b908e2 0x219c21f806f10de 0x1c5410e80170e32) (w 0x97c00481110026 0x441de800b0df2 0x43411940098c92 0x2e406982cf01e2)) (q (w 0x3cc0cd81390532 0xef400480190002 0x1bc02b86490022 0x2400c800f0002) (w 0x263248011077a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1499169),(1,16980287575),(2,2089175),(3,2089172),(4,16913309909),(6,14631420108),(7,15504023735),(10,9408979014206778736845),(12,14362787894),(14,990895284061208709),(15,1031446924644491461),(16,117107988676632),(18,123709689569425),(19,4990067041425205128001418431709316),(20,1139543211977179351),(21,16980353230),(23,14429503620),(24,990895282853126277),(26,968374537145385126),(27,17181941973),(28,15101231120),(29,999917328870719671),(30,9335137994716412043477),(31,1040453574143393927),(36,9798992004),(37,15101255893),(38,2029326516585171705877),(39,9076694405056833142919),(40,8449622218285445210325),(41,16912466006),(42,139102516592681),(43,463918593126694937),(44,12483674284),(45,572019278774345760),(46,16980091054),(48,1548462),(49,9335137994716412035158),(51,1139540462862188716),(53,1080944184649654312),(54,12819292332),(56,15435874400),(57,1153045214430617745),(58,1139527815391248529),(59,77380587593332633129156772),(61,594277112988789785409853915271),(62,140754468741339),(63,76473450461726245939503317),(66,1736830),(67,9335083949321121300566),(68,1144053409680982229),(69,139105000063189),(72,8117526762516657520753),(79,633901773564567415396318699560),(87,103366442500260),(88,1085494519158989007),(89,1139536611752910996),(93,1745045),(94,132506789388328),(95,990909028627644563),(97,1220741),(100,16107348102),(103,1139535514053419196),(110,97318524297256),(112,9372085532106606419992),(116,118209782013992),(121,12416639016),(124,100617059360808),(136,12416630825),(156,1031425482019733544),(169,76473450434696401502257238),(175,76473450493252543580922068),(177,139103322218702),(178,12349448325),(179,1085497267937902632),(182,15369281576),(185,15369347237),(194,139102651064516),(205,125906699345960),(212,1157564209300963476),(231,103366039732372),(251,103366442385556),(259,132506655170733),(263,69822142816288),(267,139103523545184),(281,828762947890700311),(285,1499315),(286,1532083),(294,626472017524212379006812201125),(295,2072765),(298,140754468946140),(315,855785096552431766),(333,33538997338156),(337,139102718173394),(338,1761427),(356,8412706206641659805856),(379,9445872497403912028308),(385,1135030815988334798),(389,572019278774214673),(423,16980410582),(447,69826572509239),(460,139104396026081),(475,125359426887766),(482,139103321120823),(489,43985028849689),(494,851250155071397913),(527,9335133494965008302268),(528,1139532216122646624),(601,1139543212379906212),(602,62126568210473),(719,76776087812551869449257115),(745,22542136057876),(750,1153060607861891168),(768,8892402629997260054577),(823,1139534415213011092),(839,121503618965529),(850,62126567923729),(915,14295408664),(916,1130524467246309524),(920,15906537584),(931,1148557008301629628),(958,8523276326),(959,62126433706001),(967,16980336855),(971,76774980719650129333895310),(994,16040058942),(1002,1031444175731146949),(1041,8892371100950437871782),(1063,62128917086216),(1069,62126433837088),(1079,26391030824985),(1080,90712930852889),(1086,22542136057878),(1091,62870636662092568298848391),(1102,968378385771675814),(1103,91811972677657),(1112,53330877554705),(1119,81916367994905),(1205,9076798002144061571207),(1207,9335137996365948010660),(1215,1153060607593439420),(1294,69825901027369),(1295,116561924366485),(1302,69825498636343),(1325,74357830281905344559308966),(1356,139104060399804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696382 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x2f44b7852d0115 0x382005c16d097e 0x46001863d000a 0xdfc4b585410c85) (w 0x102c1f0802100a2 0x192c1ce80110cde 0x191c001863d000a 0x4e004800b0023)) (q (w 0x3cc07480210271 0xc31e80130c6e 0x114404440138012 0x12c2cb85dc802f) (w 0x2c00280170037 0x14cc151400b8012 0x54c05e896f07ca 0x24001800b02da))) (q (q (w 0x14dc0e7401784be 0x8605d824f0546 0x221a011c45107ca 0x84035846101ba) (w 0x1d40a680bf0122 0x187c05d824f006e 0x8600186eb0616 0x1dfc00680730c3d)) (q (w 0x163c00a829900fa 0x108401086ef0e8e 0x1bac0b680230dc6 0x4c00480170006) (w 0x8cc07840158016 0x2e400080f9059e 0x66c09c829900ba 0x2c00a801901e6)))) (q (q (q (w 0x12ca005c0090026 0x12fc2a0807f049a 0x5612f80548027 0x7c01d804f005d) (w 0x1b42a2839d05ce 0x8ec05981850476 0x4c50e8642802f 0x4600880050c96)) (q (w 0x4431b8727002d 0x21f2008c00b0012 0x152009c5d3009a 0x5142e980b9002e) (w 0x5e004800b0022 0x11cc1e9860110dd 0xb743ea84ef02c2 0x61454c8067039e))) (q (q (w 0x2cc25f8419049e 0x8ec00085d30172 0x5c01e80150d66 0x46004800b0022) (w 0x5c00480050035 0x1ca404540118022 0x5142e980b90832 0x12fc001863d0016)) (q (w 0x114400883e50012 0x106405d83ba802f 0xf94034884f05ba 0x2c00b86eb08a2) (w 0x2400180110c7a 0x2c00a8008802f 0x93c43881ce802b 0x5400c823b0176))))) (q (q (q (q (w 0x5c3718087043a 0xc00580110c7a 0x2f403b40098012 0x18ea005c16d0b26) (w 0xf7437040118012 0x33c50f4015800e 0x59c29a8015039e 0x2436f873112de)) (q (w 0x1abc05e816d0a02 0x1b8200ac0110012 0x5e3578007145a 0x15ac2b488bf0351) (w 0x1cc436f8145049e 0x4a00cc0090a02 0x1b4c05886d902fa 0x240a28017002a))) (q (q (w 0x1b7c00c802b0022 0x4400480150222 0x9a009c0090d5e 0x1324061800d0892) (w 0x107c4bf82f70a4a 0xa943c7824f04aa 0x1b7c22885970012 0x1a3c0b68009000e)) (q (w 0x1b7402d80090dba 0x2400386d30dc2 0x5c00986af028a 0x57a003c0090022) (w 0x167a006c0090f8a 0x7408c8049016a 0xc1402c8061047a 0x81c237882314b6)))) (q (q (q (w 0x1b52009c5410946 0x27a00ac0070012 0x164c00581630712 0x2e00a80090dbe) (w 0x4c18280c30091 0x5ec3be40139046 0x1c4152814d0026 0xc0a009c56d0732)) (q (w 0x2c400680130802 0x2874159800700e2 0x1c1cc8052800f 0x1e00a800b077a) (w 0x2436f83c500c5 0xfa003c007002a 0x7dc05780c90a6e 0x2400386dc8017))) (q (q (w 0x1aba003c0090d5e 0xc2c01c400d8012 0x440038009002a 0x4e0418796800f) (w 0x1e00480070109 0x124072801300f5 0x93c20980250062 0x10e4152806b0f1e)) (q (w 0x1c0064013829e 0x9dc07c8060800f 0x3c406582cf0556 0x4e405c819b0532) (w 0x44003800101e6 0x8ec45f81ce801b 0x2431d8007001a 0x5cc44f8034802b)))))) (q (q (q (q (w 0x1c006823b02c2 0x5c1278014802f 0x1c00480010c76 0xa6a00ac0090dbe) (w 0x5ec0d181d5055e 0x5e16882ab113a 0x5600a80090da5 0x400480570db1)) (q (w 0x4400a8007001e 0x263208007801a 0x188a006c0070e05 0x52c16e80071162) (w 0x106412781850592 0x240068007073a 0x1c37280070dae 0x1b2007c0070de2))) (q (q (w 0xa9413d804902ca 0x3cc2a2823b01ce 0xc006401181d2 0xe00386d7001e) (w 0x36003834f0e05 0x1c22882170051 0x1c38086e50006 0x32007c0070e06)) (q (w 0x3e0078015877a 0x1c35a86fd06fe 0x1a9400986228033 0x15b435a87030566) (w 0x1c00785010006 0x21c400540138012 0x6425a83b70532 0x87400485010006)))) (q (q (w 0x4441598007001e 0xe00386b50026 0x874107801710b5 0x411d800f0022) (w 0x5400386e50006 0x1c14002800c8003 0x1000e 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2696382 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),(R u78 Z2359 78),Z3821⟩,⟨(R u78 Z293 78),Z1393,Z2594,Z4018⟩,⟨(R u78 Z654 78),Z1809,Z2859,(R Z4144 u50 50)⟩,⟨Z954,(R u36 Z2028 36),Z3258,Z954⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1202 32),Z2385,Z3909⟩,⟨Z404,(R u78 Z1536 78),Z2646,(R (R Z4042 u26 26) u50 50)⟩,⟨(R u79 Z753 79),(R u101 Z1890 101),Z2910,(R u79 Z753 79)⟩,⟨Z989,(R u121 Z2100 121),Z3321,Z989⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),Z2420,(R (R Z3932 u50 50) u76 76)⟩,⟨Z495,(R u79 Z1596 79),Z2791,(R Z4082 u42 42)⟩,⟨(R u32 Z794 32),(R u101 Z1934 101),(R u121 Z3039 121),(R u32 Z794 32)⟩,⟨(R u85 Z1060 85),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3501,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1358,Z2478,Z3997⟩,⟨Z554,Z1755,(R Z2829 u53 53),(R Z4123 u42 42)⟩,⟨Z883,(R u101 Z1985 101),Z3204,Z883⟩,⟨(R u85 Z1108 85),Z2250,Z3645,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),Z2366,Z3854⟩,⟨(R u79 Z334 79),(R u21 Z1449 21),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4025⟩,⟨(R u78 Z702 78),(R Z1814 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4150⟩,⟨Z967,Z2045,Z3262,Z967⟩⟩,⟨⟨(R u65 Z64 65),Z1218,Z2394,Z3914⟩,⟨(R u65 Z434 65),(R u78 Z1546 78),Z2686,(R (R Z4048 u26 26) u62 62)⟩,⟨(R u79 Z762 79),(R u101 Z1896 101),(R u121 Z2937 121),(R u79 Z762 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2112,Z3326,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),Z1282,(R u79 Z2426 79),(R (R Z3938 u62 62) u76 76)⟩,⟨Z505,(R Z1601 u96 96),Z2796,Z4090⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1939 101),(R u121 Z3137 121),(R (R Z799 u14 14) u15 15)⟩,⟨(R u85 Z1073 85),Z2201,Z3519,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2485,(R Z4002 u50 50)⟩,⟨Z558,(R Z1760 u100 100),Z2839,Z4128⟩,⟨Z922,(R u101 Z1996 101),(R Z3209 u122 122),Z922⟩,⟨Z1128,Z2276,Z3665,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1189,(R u78 Z2370 78),Z3898⟩,⟨(R u79 Z346 79),(R u85 Z1488 85),Z2630,Z4030⟩,⟨(R u78 Z706 78),(R u36 Z1825 36),Z2896,(R Z4159 u62 62)⟩,⟨Z971,Z2052,Z3298,Z971⟩⟩,⟨⟨(R u65 Z68 65),Z1227,Z2411,(R Z3921 u76 76)⟩,⟨(R u65 Z446 65),(R u32 Z1558 32),(R u101 (R u85 Z2736 85) 101),Z4055⟩,⟨(R u79 Z767 79),Z1905,(R u121 Z2941 121),(R u79 Z767 79)⟩,⟨Z1026,Z2158,Z3415,Z1026⟩⟩,⟨⟨(R u65 Z130 65),Z1325,Z2435,(R Z3983 u26 26)⟩,⟨Z520,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2801,Z4102⟩,⟨(R u78 Z818 78),(R u37 Z1959 37),(R u121 Z3150 121),(R u78 Z818 78)⟩,⟨(R u21 Z1078 21),Z2207,Z3546,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1375,Z2580,Z4008⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1770 36),Z2849,(R Z4133 u50 50)⟩,⟨Z926,Z2009,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z926⟩,⟨(R u21 Z1133 21),(R u101 Z2316 101),Z3742,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1197 32),(R u78 Z2374 78),Z3902⟩,⟨Z400,Z1500,Z2642,(R Z4037 u26 26)⟩,⟨(R u78 Z720 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2906,(R Z4167 u62 62)⟩,⟨Z981,(R Z2062 u100 100),(R (R Z3316 u96 96) u124 124),Z981⟩⟩,⟨⟨Z87,(R Z1233 u96 96),(R u79 Z2415 79),(R Z3927 u76 76)⟩,⟨Z459,(R Z1579 u15 15),Z2753,Z4060⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),(R u79 Z774 79)⟩,⟨Z1039,(R Z2168 u122 122),Z3488,Z1039⟩⟩,⟨⟨(R u36 Z150 36),(R Z1338 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3990⟩,⟨Z532,(R u101 (R u65 Z1703 65) 101),Z2811,(R Z4117 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),Z3192,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1103 85),Z2219,Z3632,(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1389,(R Z2589 u122 122),(R Z4014 u62 62)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1775 36),Z2854,(R Z4139 u62 62)⟩,⟨Z932,Z2019,Z3239,Z932⟩,⟨(R u85 Z1156 85),Z2329,Z3753,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2361,Z3823⟩,⟨(R u79 Z331 79),Z1422,Z2613,Z4021⟩,⟨(R u78 Z698 78),Z1810,Z2869,(R (R Z4146 u50 50) u62 62)⟩,⟨Z957,(R u36 Z2029 36),Z3259,Z957⟩⟩,⟨⟨(R u1 Z44 1),Z1205,Z2387,(R Z3910 u50 50)⟩,⟨Z405,(R u78 Z1543 78),Z2674,(R Z4043 u26 26)⟩,⟨(R u79 Z756 79),(R u101 Z1891 101),Z2911,(R u79 Z756 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u121 Z2102 121),Z3322,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1274 121),(R u79 Z2421 79),(R Z3933 u76 76)⟩,⟨(R u78 Z502 78),Z1597,Z2792,Z4084⟩,⟨Z795,(R u101 Z1936 101),(R u121 Z3040 121),Z795⟩,⟨(R u85 Z1064 85),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3505,(R u85 Z1064 85)⟩⟩,⟨⟨Z158,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2482,Z3998⟩,⟨(R u79 Z555 79),Z1756,(R Z2832 u53 53),Z4124⟩,⟨(R (R Z908 u26 26) u50 50),(R u101 Z1986 101),(R Z3205 u122 122),(R (R Z908 u26 26) u50 50)⟩,⟨(R u85 Z1109 85),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3649,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1180,Z2367,Z3866⟩,⟨(R u79 Z335 79),(R u85 Z1475 85),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4026 u50 50)⟩,⟨(R u78 Z703 78),(R Z1815 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4152 u62 62)⟩,⟨Z968,Z2046,Z3263,Z968⟩⟩,⟨⟨(R u65 Z65 65),Z1220,Z2399,(R Z3916 u62 62)⟩,⟨(R u65 Z437 65),Z1553,(R (R Z2697 u100 100) u124 124),(R Z4049 u26 26)⟩,⟨(R u79 Z763 79),(R u101 Z1898 101),(R u121 Z2938 121),(R u79 Z763 79)⟩,⟨Z1016,Z2152,Z3327,Z1016⟩⟩,⟨⟨(R u65 Z127 65),Z1317,(R u79 Z2427 79),(R Z3939 u76 76)⟩,⟨Z512,(R u32 Z1614 32),Z2797,Z4094⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1941 101),(R u121 Z3138 121),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2204,Z3521,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z173,Z1372,Z2486,Z4003⟩,⟨Z566,(R Z1761 u100 100),Z2840,Z4129⟩,⟨Z923,(R u101 Z1997 101),(R Z3210 u122 122),Z923⟩,⟨Z1129,(R u37 Z2278 37),Z3666,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1191 32),(R u78 Z2371 78),Z3899⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),Z2632,(R Z4032 u62 62)⟩,⟨(R u78 Z707 78),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2900,Z4161⟩,⟨Z972,Z2053,Z3304,Z972⟩⟩,⟨⟨(R u65 Z69 65),(R Z1229 u96 96),(R u79 Z2412 79),(R Z3922 u76 76)⟩,⟨(R u65 Z447 65),(R u32 Z1560 32),(R u101 (R u85 Z2742 85) 101),Z4056⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),(R u121 Z2942 121),(R u79 Z771 79)⟩,⟨Z1033,(R Z2164 u122 122),Z3427,Z1033⟩⟩,⟨⟨Z139,Z1328,Z2437,(R Z3984 u26 26)⟩,⟨Z521,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2802,(R Z4114 u42 42)⟩,⟨Z830,(R u37 Z1960 37),Z3155,Z830⟩,⟨(R u21 Z1080 21),Z2214,Z3598,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1377,Z2583,Z4009⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1771 36),Z2850,Z4134⟩,⟨Z927,Z2011,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z927⟩,⟨(R u21 Z1140 21),(R u101 Z2320 101),Z3745,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1199 32),(R u78 Z2375 78),Z3905⟩,⟨Z401,(R (R (R Z1525 u14 14) u26 26) u62 62),Z2643,(R (R Z4039 u26 26) u42 42)⟩,⟨(R u78 Z721 78),(R u37 Z1873 37),Z2907,(R u78 Z721 78)⟩,⟨Z982,(R Z2063 u100 100),Z3317,Z982⟩⟩,⟨⟨Z88,(R Z1234 u96 96),Z2416,(R (R Z3929 u42 42) u76 76)⟩,⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R u79 Z1591 79),Z2769,Z4061⟩,⟨(R u79 Z775 79),(R u37 Z1913 37),(R u121 Z3036 121),(R u79 Z775 79)⟩,⟨Z1040,(R Z2169 u122 122),Z3495,Z1040⟩⟩,⟨⟨(R u36 Z151 36),(R Z1339 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3992⟩,⟨(R Z538 u15 15),(R u101 (R u65 Z1704 65) 101),Z2812,(R Z4119 u42 42)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1971 37),Z3193,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1104 85),Z2220,Z3635,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1390,(R Z2591 u122 122),Z4015⟩,⟨(R u79 (R u78 Z647 78) 79),Z1782,Z2855,Z4140⟩,⟨Z936,(R u36 Z2022 36),Z3251,Z936⟩,⟨(R u85 Z1157 85),(R (R (R Z2354 u14 14) u42 42) u62 62),Z3756,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1169 85),(R u78 Z2362 78),Z3824⟩,⟨Z332,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),(R Z4023 u42 42)⟩,⟨(R u78 Z700 78),Z1811,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4147 u50 50)⟩,⟨Z959,(R u36 Z2030 36),Z3260,Z959⟩⟩,⟨⟨(R u1 Z45 1),Z1214,Z2388,Z3911⟩,⟨Z406,Z1544,Z2677,(R Z4045 u26 26)⟩,⟨(R u79 Z757 79),(R u101 Z1894 101),(R u121 Z2935 121),(R u79 Z757 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u121 Z2106 121),Z3323,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1277 121),(R u79 Z2424 79),(R Z3935 u76 76)⟩,⟨(R u78 Z503 78),(R u79 Z1598 79),Z2793,Z4086⟩,⟨(R u32 Z796 32),(R u101 Z1937 101),(R u121 Z3041 121),(R u32 Z796 32)⟩,⟨(R u85 Z1066 85),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3506,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2483,Z3999⟩,⟨(R u79 Z556 79),Z1757,Z2837,(R Z4125 u50 50)⟩,⟨Z920,(R u101 Z1987 101),(R Z3206 u122 122),Z920⟩,⟨(R u85 Z1111 85),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3661,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u78 Z2368 78),Z3868⟩,⟨(R u79 Z343 79),(R u85 Z1482 85),Z2626,Z4027⟩,⟨(R u78 Z704 78),(R u36 Z1819 36),Z2887,Z4153⟩,⟨Z969,Z2047,Z3292,Z969⟩⟩,⟨⟨(R u65 Z66 65),Z1221,(R Z2408 u15 15),Z3917⟩,⟨(R u65 Z440 65),(R u32 Z1554 32),(R (R Z2698 u100 100) u124 124),Z4052⟩,⟨(R u79 Z764 79),(R u101 Z1901 101),(R u121 Z2939 121),(R u79 Z764 79)⟩,⟨Z1020,Z2154,Z3328,Z1020⟩⟩,⟨⟨(R u65 Z128 65),Z1319,(R u79 Z2428 79),Z3981⟩,⟨Z515,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2798,Z4096⟩,⟨(R u79 (R u78 Z807 78) 79),Z1957,(R u121 Z3143 121),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1076,Z2205,Z3524,Z1076⟩⟩,⟨⟨Z179,Z1373,Z2487,Z4004⟩,⟨Z567,(R Z1762 u100 100),Z2841,(R Z4131 u62 62)⟩,⟨Z924,(R u101 Z1998 101),Z3211,Z924⟩,⟨(R u21 Z1130 21),(R u101 Z2304 101),Z3668,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1193 32),Z2372,Z3900⟩,⟨Z353,(R u85 Z1493 85),Z2639,Z4033⟩,⟨(R u78 Z718 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2903,(R Z4163 u62 62)⟩,⟨Z979,Z2057,(R (R Z3312 u96 96) u124 124),Z979⟩⟩,⟨⟨(R u65 Z70 65),(R Z1230 u96 96),Z2413,(R (R Z3923 u26 26) u76 76)⟩,⟨(R u65 Z450 65),(R u32 Z1562 32),(R u101 (R u85 Z2745 85) 101),(R Z4057 u50 50)⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),(R u121 Z2943 121),(R u79 Z772 79)⟩,⟨Z1037,(R Z2166 u122 122),Z3428,Z1037⟩⟩,⟨⟨Z141,(R Z1336 u122 122),Z2444,Z3985⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),Z2803,(R Z4115 u42 42)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z3187,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),Z2217,Z3612,(R u21 Z1081 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1385,Z2586,Z4010⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1773 36),Z2851,Z4136⟩,⟨Z929,(R u36 Z2016 36),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z929⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),Z3746,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1200 32),Z2382,(R Z3907 u42 42)⟩,⟨Z402,(R u78 Z1532 78),Z2644,(R Z4040 u26 26)⟩,⟨(R u78 Z722 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2908,(R u78 Z722 78)⟩,⟨Z983,(R u121 Z2093 121),Z3318,Z983⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1265 121),(R u79 Z2417 79),(R Z3930 u76 76)⟩,⟨(R u78 Z491 78),Z1592,(R (R (R Z2778 u50 50) u53 53) u62 62),(R Z4063 u62 62)⟩,⟨(R u79 Z776 79),(R u101 Z1932 101),(R u121 Z3037 121),(R u79 Z776 79)⟩,⟨(R u21 Z1044 21),Z2170,Z3496,(R u21 Z1044 21)⟩⟩,⟨⟨Z155,(R Z1340 u122 122),Z2467,(R Z3995 u42 42)⟩,⟨(R u79 Z550 79),Z1712,Z2814,(R Z4120 u42 42)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1972 37),Z3199,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1106 85),Z2221,Z3639,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1391,(R Z2592 u122 122),Z4016⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1791 u33 33),Z2856,(R Z4141 u50 50)⟩,⟨Z945,(R u36 Z2023 36),Z3252,Z945⟩,⟨(R u85 Z1159 85),Z2356,Z3816,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R u78 Z2365 78),Z3825⟩,⟨Z333,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4024⟩,⟨(R u78 Z701 78),(R Z1813 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4149⟩,⟨Z962,Z2031,Z3261,Z962⟩⟩,⟨⟨(R u65 Z63 65),Z1215,Z2390,Z3913⟩,⟨(R u1 Z408 1),(R u78 Z1545 78),Z2680,(R Z4046 u26 26)⟩,⟨(R u79 Z761 79),(R u101 Z1895 101),(R u121 Z2936 121),(R u79 Z761 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2109 121),Z3325,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1280 121),Z2425,(R Z3936 u76 76)⟩,⟨(R u78 Z504 78),(R u79 Z1599 79),Z2794,(R Z4088 u50 50)⟩,⟨(R u32 Z797 32),(R u101 Z1938 101),(R u121 Z3132 121),(R u32 Z797 32)⟩,⟨(R u85 Z1068 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3517,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2484,Z4000⟩,⟨(R u79 Z557 79),Z1758,Z2838,Z4126⟩,⟨Z921,(R u101 Z1995 101),(R Z3207 u122 122),Z921⟩,⟨(R u85 Z1112 85),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3663,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2369,(R Z3895 u76 76)⟩,⟨(R u79 Z344 79),(R u85 Z1487 85),Z2627,Z4029⟩,⟨(R u78 Z705 78),(R u36 Z1822 36),Z2889,Z4155⟩,⟨Z970,Z2051,Z3293,Z970⟩⟩,⟨⟨(R u65 Z67 65),Z1224,Z2409,(R Z3920 u76 76)⟩,⟨(R u65 Z441 65),(R u32 Z1557 32),(R (R Z2699 u100 100) u124 124),(R Z4054 u42 42)⟩,⟨(R u79 Z765 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),(R u79 Z765 79)⟩,⟨Z1022,Z2156,Z3412,Z1022⟩⟩,⟨⟨(R u65 Z129 65),Z1322,Z2429,Z3982⟩,⟨Z516,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2799,(R Z4100 u62 62)⟩,⟨(R u79 Z812 79),Z1958,(R u121 Z3144 121),(R u79 Z812 79)⟩,⟨(R u21 Z1077 21),Z2206,Z3525,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1374,(R u121 Z2516 121),Z4006⟩,⟨Z576,Z1765,Z2842,Z4132⟩,⟨Z925,(R u101 Z2000 101),Z3231,Z925⟩,⟨(R u21 Z1131 21),(R u101 Z2310 101),Z3670,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1195,(R u78 Z2373 78),(R Z3901 u26 26)⟩,⟨Z382,Z1496,Z2641,(R Z4034 u26 26)⟩,⟨(R u78 Z719 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2904,Z4164⟩,⟨Z980,(R Z2060 u100 100),(R (R Z3315 u96 96) u124 124),Z980⟩⟩,⟨⟨(R u65 Z71 65),(R Z1232 u96 96),Z2414,(R Z3924 u76 76)⟩,⟨Z455,Z1566,(R u101 (R u85 Z2746 85) 101),Z4058⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),(R u121 Z2944 121),(R u79 Z773 79)⟩,⟨Z1038,(R Z2167 u122 122),Z3475,Z1038⟩⟩,⟨⟨Z149,(R Z1337 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3986⟩,⟨Z528,(R u101 (R u65 Z1698 65) 101),Z2806,(R (R Z4116 u42 42) u50 50)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),Z3188,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1085 21),Z2218,Z3613,(R u21 Z1085 21)⟩⟩,⟨⟨Z285,Z1388,(R Z2588 u122 122),(R Z4013 u62 62)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1774 36),Z2852,Z4137⟩,⟨Z930,(R u36 Z2017 36),(R (R (R Z3236 u59 59) u64 64) u191 191),Z930⟩,⟨(R u21 Z1144 21),Z2325,Z3752,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,Z2383,Z3908⟩,⟨Z403,Z1533,Z2645,(R Z4041 u26 26)⟩,⟨(R u78 Z723 78),(R u101 Z1889 101),Z2909,(R u78 Z723 78)⟩,⟨Z985,(R u121 Z2096 121),Z3319,Z985⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),(R u79 Z2418 79),(R Z3931 u76 76)⟩,⟨(R u78 Z492 78),(R u79 Z1595 79),Z2790,Z4064⟩,⟨Z777,(R u101 Z1933 101),(R u121 Z3038 121),Z777⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2188,Z3500,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u36 Z156 36),Z1341,Z2473,(R Z3996 u42 42)⟩,⟨(R u79 Z551 79),(R (R (R Z1737 u33 33) u42 42) u50 50),Z2815,(R (R Z4122 u42 42) u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1983 u167 167),Z3200,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1107 85),Z2222,Z3641,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1392,(R Z2593 u122 122),(R Z4017 u26 26)⟩,⟨(R u78 Z651 78),Z1808,Z2858,(R Z4143 u50 50)⟩,⟨Z946,Z2025,Z3257,Z946⟩,⟨(R u85 Z1166 85),Z2358,Z3817,(R u85 Z1166 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
