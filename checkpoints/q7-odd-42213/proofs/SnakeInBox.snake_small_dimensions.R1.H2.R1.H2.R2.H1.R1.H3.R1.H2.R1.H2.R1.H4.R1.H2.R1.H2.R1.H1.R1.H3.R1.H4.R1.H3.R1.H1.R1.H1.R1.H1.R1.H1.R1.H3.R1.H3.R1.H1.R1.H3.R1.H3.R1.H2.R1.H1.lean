import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (lf 155655) (lf 7583703057) (lf 121510330736797) (lf 3522845)) (node (lf 918828891648401540) (lf 17114325167) (lf 136904835916005) (lf 3539287)) (node (lf 12550643867) (lf 7315497029) (lf 1974385) (lf 85771570872336)) (node (lf 1368103) (lf 1531274456545771588) (lf 1153060609606910172) (lf 16913465468))) (node (node (lf 2483134469) (lf 12550840499) (lf 1843297) (lf 3375413)) (node (lf 1543675923) (lf 1859779) (lf 1958123) (lf 3342691)) (node (lf 8117288054694580748428) (lf 7449747535) (lf 9445818464106941382832) (lf 14362632278)) (node (lf 15637749925) (lf 135254360342726) (lf 9445881521099734106302) (lf 15637749925))) (node (node (lf 4764803079) (lf 170427658059798) (lf 8634112179769926238370) (lf 3408193)) (node (lf 10537312403) (lf 5839118407) (lf 139104396091597) (lf 3211631)) (node (lf 53328528777233) (lf 62128917192783) (lf 1859763) (lf 2031784)) (node (lf 12685025453) (lf 1810525) (lf 1157564759124410592) (lf 12685025453))) (node (node (lf 92918464454791) (lf 103915996946589) (lf 1892455) (lf 3293515)) (node (lf 1237139) (lf 180325276237832) (lf 69826438291535) (lf 3219847)) (node (lf 811043) (lf 1080987069898670284) (lf 114248139091603012690067514) (lf 15772336214)) (node (lf 7449468967) (lf 68725718491165) (lf 3547567) (lf 7449468967)))) (node (node (node (lf 1335429) (lf 132503030849681) (lf 9298167940976811278492) (lf 3309861)) (node (lf 13892722831) (lf 21475344432) (lf 136905372803301) (lf 3211615)) (node (lf 14698373275) (lf 14832771277) (lf 1657386792662171696) (lf 131951059927056)) (node (lf 96218610196615) (lf 1531274456545656852) (lf 1153060608667254972) (lf 96218610196615))) (node (node (lf 11074084997) (lf 1482805) (lf 1585320401457250336) (lf 3506485)) (node (lf 12013756563) (lf 6778691653) (lf 68727060930661) (lf 3457381)) (node (lf 12819112087) (lf 7449862223) (lf 1007667) (lf 16912769148)) (node (lf 10994736881380318609442) (lf 135254360244374) (lf 1148555360443678910) (lf 10994736881380318609442))) (node (node (lf 11208302727) (lf 2039977) (lf 59930162274341) (lf 3522881)) (node (lf 10537312389) (lf 56630687948871) (lf 130307497500845) (lf 3375473)) (node (lf 1319069) (lf 62128917192781) (lf 16712130775) (lf 14228676692)) (node (lf 11611185293) (lf 68725718605909) (lf 3162371) (lf 11611185293))) (node (node (lf 11342520453) (lf 851282596235411612) (lf 1612345298024710182) (lf 3440975)) (node (lf 14429642887) (lf 12175328519692063703106) (lf 110621361574202983892762670) (lf 3416479)) (node (lf 1859747) (lf 6107603027) (lf 17114816731) (lf 139652339056726)) (node (lf 12819243183) (lf 139103322218715) (lf 3326217) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 132503030800529) (lf 53332690001999) (lf 3309863)) (node (lf 26940249612297) (lf 21475229728) (lf 1117020816129425576) (lf 3375457)) (node (lf 51129237020685) (lf 15906480325) (lf 141303419363565) (lf 117658213859356)) (node (lf 1035923583082487970) (lf 990909030104334484) (lf 1720444884832075838) (lf 1035923583082487970))) (node (node (lf 13221601413) (lf 169328347856916) (lf 123709823778976) (lf 3424567)) (node (lf 29139004465171) (lf 55531042021381) (lf 68727060930605) (lf 3408231)) (node (lf 12819030159) (lf 16040730831) (lf 1666398938913718322) (lf 14228455508)) (node (lf 1925295) (lf 6376087635) (lf 141304358969585) (lf 1925295))) (node (node (lf 11208417415) (lf 12819341499) (lf 1603340847750348836) (lf 3424585)) (node (lf 14295408773) (lf 127008023044231) (lf 9298226494919463764140) (lf 3482023)) (node (lf 1843361) (lf 62128917192721) (lf 17249018089) (lf 2031811)) (node (lf 15906218125) (lf 68725987057749) (lf 3252619) (lf 15906218125))) (node (node (lf 24740957888517) (lf 1564735) (lf 127008828350631) (lf 3473749)) (node (lf 1319063) (lf 1925327) (lf 140203907735727) (lf 3539325)) (node (lf 10773348923200854310916) (lf 14430150867) (lf 1711436586065690716) (lf 138553766936676)) (node (lf 12819226767) (lf 139103053766813) (lf 3227925) (lf 12819226767)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 69825364418639) (lf 3309867)) (node (lf 7674638256168252850316) (lf 811075) (lf 909419) (lf 3490145)) (node (lf 10478164982626875768844) (lf 15906480269) (lf 9445818464107210014928) (lf 1376419)) (node (lf 11342766217) (lf 1540282755446358086) (lf 141304358953151) (lf 11342766217))) (node (node (lf 7231862348606289805445) (lf 4228276247) (lf 1153045214430625952) (lf 3359035)) (node (lf 46732801187861) (lf 125908377182341) (lf 110016824881924623630434348) (lf 3539303)) (node (lf 104464343285902) (lf 16040714383) (lf 2023603) (lf 15436415078)) (node (lf 3288702989) (lf 16846135515) (lf 141304224751841) (lf 3288702989))) (node (node (lf 1122313) (lf 9224227824150620029082) (lf 1062977070778040484) (lf 3162443)) (node (lf 1237015) (lf 5436399685) (lf 62129856897071) (lf 3391859)) (node (lf 123705863938193) (lf 132506252353741) (lf 8389615707) (lf 15772319828)) (node (lf 4228259887) (lf 68725987057693) (lf 3350935) (lf 4228259887))) (node (node (lf 95118293082253) (lf 1040447) (lf 8781695141208057757862) (lf 3408215)) (node (lf 87970997764232) (lf 6241787981) (lf 131407143362735) (lf 3441023)) (node (lf 125905424130181) (lf 14430134419) (lf 208915598770268) (lf 2031723)) (node (lf 3288719377) (lf 139103322218701) (lf 3293467) (lf 3288719377))))) (node (node (node (node (lf 9518817198302440767492) (lf 11216124826914795126800) (lf 139103053717661) (lf 3244321)) (node (lf 918828892453707908) (lf 139650796044462) (lf 128108608659625) (lf 3178845)) (node (lf 14698127515) (lf 7315628109) (lf 62129856946257) (lf 11275468816)) (node (lf 6912598055) (lf 1531274456545771540) (lf 1153060609606910140) (lf 17047683198))) (node (node (lf 2483200005) (lf 12148170899) (lf 53332690051105) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 1613893) (lf 1925347) (lf 3375461)) (node (lf 8117414157133615939732) (lf 6375989319) (lf 9445818463007429755056) (lf 1925283)) (node (lf 15637749897) (lf 118211594469526) (lf 1153061709118619838) (lf 15637749897))) (node (node (lf 2617434119) (lf 1396149972701069334) (lf 1876069) (lf 3440961)) (node (lf 12147925139) (lf 6912860231) (lf 139104396091565) (lf 3285391)) (node (lf 6509830173) (lf 6510223437) (lf 1126035161941164210) (lf 16912810108)) (node (lf 11879686285) (lf 53332555817045) (lf 1157564759124345056) (lf 11879686285))) (node (node (lf 11342520455) (lf 139100905971885) (lf 61029808136231) (lf 3342667)) (node (lf 14429642899) (lf 180325276221448) (lf 69826438291503) (lf 3277179)) (node (lf 1351843) (lf 1080978823360118928) (lf 17114833147) (lf 131955757547606)) (node (lf 4228243471) (lf 105181121531399715726917660) (lf 3383707) (lf 4228243471)))) (node (node (node (lf 1597573) (lf 97318390276241) (lf 9298154428528259072156) (lf 3326245)) (node (lf 11745222791) (lf 21475344416) (lf 132506789388457) (lf 3244383)) (node (lf 981886983818403986) (lf 15906513101) (lf 13577312605488510795824) (lf 16644177936)) (node (lf 127005338443943) (lf 120960574963908) (lf 2089087) (lf 127005338443943))) (node (node (lf 13221568645) (lf 29140480991253) (lf 1585320401323032608) (lf 3522869)) (node (lf 14161240211) (lf 5704818693) (lf 62129722662989) (lf 3506533)) (node (lf 10403111055) (lf 7449731087) (lf 811091) (lf 12080971828)) (node (lf 1433773) (lf 1108003719927611542) (lf 141304359002361) (lf 1433773))) (node (node (lf 13355786375) (lf 16644473000) (lf 1603340847750594628) (lf 3547567)) (node (lf 12147990677) (lf 56630687883271) (lf 139104127393965) (lf 3408241)) (node (lf 10805813393) (lf 7584096337) (lf 17114783975) (lf 14362894422)) (node (lf 15906218149) (lf 51133398294557) (lf 3187075) (lf 15906218149))) (node (node (lf 11342585993) (lf 1135011022429913260) (lf 1612349146650951718) (lf 3375445)) (node (lf 14429642899) (lf 1695949) (lf 140203907735783) (lf 3441021)) (node (lf 1351717) (lf 5704933395) (lf 17114816699) (lf 16644833376)) (node (lf 12819226791) (lf 123709890977949) (lf 3457297) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 1080961229026328744) (lf 69825498701911) (lf 3162411)) (node (lf 82209907429036952849055752) (lf 565315) (lf 1117024664621465768) (lf 3408225)) (node (lf 10477894764999764770828) (lf 13758931085) (lf 141303419363561) (lf 125354795368476)) (node (lf 1035923583015338118) (lf 120960574849172) (lf 1720444884831944766) (lf 1035923583015338118))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 140752589652128) (lf 3473719)) (node (lf 46732801122323) (lf 125908377247941) (lf 68726792429645) (lf 3424615)) (node (lf 87971266216078) (lf 14027448463) (lf 2056439) (lf 14362673238)) (node (lf 1053944579064430754) (lf 8255168603) (lf 141304358969569) (lf 1053944579064430754))) (node (node (lf 13355901063) (lf 12685107355) (lf 128108474425541) (lf 3457353)) (node (lf 14295670933) (lf 1035945575865442498) (lf 1957999) (lf 3506545)) (node (lf 15100813457) (lf 132506252353743) (lf 140754200477928) (lf 16913031292)) (node (lf 8707709976289488437388) (lf 53332555767837) (lf 3260675) (lf 8707709976289488437388))) (node (node (lf 86321394720901) (lf 516155) (lf 131407143297191) (lf 3490133)) (node (lf 1237129) (lf 1794243) (lf 132507191861423) (lf 3359103)) (node (lf 95119098552453) (lf 14698586323) (lf 208915598884972) (lf 15435915366)) (node (lf 16040583343) (lf 123709890928845) (lf 3293461) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 3557187603) (lf 12913153249393756520526) (lf 3326251)) (node (lf 7674638256168252850312) (lf 1614019) (lf 876643) (lf 3514795)) (node (lf 121506572230805) (lf 1695823) (lf 9445818464107210014896) (lf 548899)) (node (lf 15637749927) (lf 1540282755446358038) (lf 141304358887615) (lf 15637749927))) (node (node (lf 1105927) (lf 4228177943) (lf 6913040483) (lf 3440955)) (node (lf 46732801122309) (lf 954875284410613892) (lf 110016824868412175078228012) (lf 3178861)) (node (lf 104463940632718) (lf 1712209) (lf 2056419) (lf 1376363)) (node (lf 7315267629) (lf 14698569883) (lf 141304224686305) (lf 7315267629))) (node (node (lf 1140924423) (lf 103916399665309) (lf 1044961022799544484) (lf 3195211)) (node (lf 5838659603) (lf 180325276237892) (lf 69826572574799) (lf 3252619)) (node (lf 15100813457) (lf 123709085556881) (lf 8389615675) (lf 16644735060)) (node (lf 7449485359) (lf 68725718556749) (lf 3416479) (lf 7449485359))) (node (node (lf 112710479126669) (lf 8523341871) (lf 9076843046387410583718) (lf 3424599)) (node (lf 1269787) (lf 7315529805) (lf 140203773255855) (lf 3473791)) (node (lf 125906229502117) (lf 8043744303020015894674) (lf 141304224768221) (lf 2031851)) (node (lf 7583703087) (lf 123709890863261) (lf 3391773) (lf 7583703087))))) (node (node (node (node (lf 1106053) (lf 97318524493969) (lf 139103053652125) (lf 3178789)) (node (lf 9731956871) (lf 4228259873) (lf 136905372803303) (lf 3277149)) (node (lf 12550627475) (lf 100344827939109294114897932) (lf 62129856946225) (lf 117657408552976)) (node (lf 6912532487) (lf 1531270608053633044) (lf 1153060609606779068) (lf 6912532487))) (node (node (lf 4630683653) (lf 12550824083) (lf 1585320401457348688) (lf 3424565)) (node (lf 10134659219) (lf 5704884293) (lf 2056427) (lf 3391845)) (node (lf 8117414157133615939724) (lf 7449731143) (lf 1007715) (lf 2031651)) (node (lf 8560081976655523119240) (lf 135254360342678) (lf 1153061709118554302) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 1482921) (lf 59930162520101) (lf 3473729)) (node (lf 14295408787) (lf 6912925767) (lf 139104127590605) (lf 3309935)) (node (lf 6509830161) (lf 7583965261) (lf 17114800375) (lf 17047027838)) (node (lf 15906250925) (lf 68725987057755) (lf 1157564758855909600) (lf 15906250925))) (node (node (lf 9731907717) (lf 139100905971869) (lf 1612349146651181126) (lf 3391821)) (node (lf 1237127) (lf 647245) (lf 110620845065368920025317422) (lf 3375485)) (node (lf 1368227) (lf 1728595) (lf 16980599003) (lf 16644751446)) (node (lf 7449600047) (lf 105181121517887267174711324) (lf 3178761) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 53332690034775) (lf 3211559)) (node (lf 13892706439) (lf 175926021586976) (lf 136905372803241) (lf 3318163)) (node (lf 1286173) (lf 14027432077) (lf 1657386792661942320) (lf 11275567132)) (node (lf 127004935774343) (lf 120960574963860) (lf 69827243663455) (lf 127004935774343))) (node (node (lf 10000375941) (lf 1387137825643986964) (lf 141302345474257) (lf 3359031)) (node (lf 7748434236364146507923) (lf 6778560517) (lf 62129722662957) (lf 3539301)) (node (lf 12819062935) (lf 100949364644900102929432590) (lf 811059) (lf 1376323)) (node (lf 1532077) (lf 1794139) (lf 141304359002353) (lf 1532077))) (node (node (lf 11208351879) (lf 4228341787) (lf 1603340847750594596) (lf 3375433)) (node (lf 14295474325) (lf 127008023109831) (lf 8855504637150434525356) (lf 3441009)) (node (lf 15100813469) (lf 6510223377) (lf 17114783959) (lf 876611)) (node (lf 12684992653) (lf 68725718605853) (lf 3195139) (lf 12684992653))) (node (node (lf 1155085) (lf 1135011022429913244) (lf 131407277777095) (lf 3391829)) (node (lf 14429642887) (lf 1794253) (lf 132507192058063) (lf 3473789)) (node (lf 55528894341157) (lf 6107619411) (lf 9372081034554964132026) (lf 131956697071716)) (node (lf 11745419407) (lf 139103053766869) (lf 3490067) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 1466419) (lf 69825498701903) (lf 3195179)) (node (lf 6493974569610265067656) (lf 581699) (lf 1117024664621449384) (lf 3440993)) (node (lf 10478164982626875818004) (lf 15906611405) (lf 141303419363537) (lf 16644276252)) (node (lf 97318121824421) (lf 1761367) (lf 1720444884026638398) (lf 97318121824421))) (node (node (lf 13221666949) (lf 169328347742228) (lf 1153045214430625952) (lf 3506487)) (node (lf 29139004465157) (lf 117111747289221) (lf 68726792429613) (lf 3457383)) (node (lf 104464343318678) (lf 16040714439) (lf 2023651) (lf 15033761888)) (node (lf 1417261) (lf 6376087579) (lf 141304358904033) (lf 1417261))) (node (node (lf 13356032135) (lf 12819325083) (lf 130307766132933) (lf 3490121)) (node (lf 117108525670533) (lf 963883583311200390) (lf 69826572574823) (lf 3539313)) (node (lf 10805813393) (lf 123709085573265) (lf 2056315) (lf 125358553464916)) (node (lf 1433647) (lf 68725987057741) (lf 3293443) (lf 1433647))) (node (node (lf 95117487743109) (lf 8523341883) (lf 9076870068535266394310) (lf 3539285)) (node (lf 1319061) (lf 1053962173398220994) (lf 140203773452495) (lf 3383707)) (node (lf 125905692598437) (lf 14295916691) (lf 208915598884956) (lf 16644882534)) (node (lf 16040452239) (lf 139103322218709) (lf 3326229) (lf 16040452239)))) (node (node (node (lf 2483101701) (lf 483379) (lf 12913288357932669026382) (lf 3178801)) (node (lf 7674638256168252833928) (lf 1630403) (lf 1007723) (lf 3539297)) (node (lf 121508719730843) (lf 5436465223) (lf 8892402629997261095088) (lf 1597603)) (node (lf 128104984289445) (lf 1540278906820018198) (lf 140204578824383) (lf 128104984289445))) (node (node (lf 1543577607) (lf 170428463464486) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 10182836931262867980292) (lf 1026932878448541828) (lf 139104396091621) (lf 3309933)) (node (lf 1318945) (lf 6510223439) (lf 2056403) (lf 1925288)) (node (lf 7315234853) (lf 16846119067) (lf 141303956250849) (lf 7315234853))) (node (node (lf 1188959098322862084) (lf 139100906021045) (lf 1062975421309026468) (lf 3244363)) (node (lf 5838659591) (lf 1477224662940811272) (lf 69826572574767) (lf 3449251)) (node (lf 303139) (lf 132505178579089) (lf 8523833435) (lf 138552693194836)) (node (lf 4228243495) (lf 51132995575837) (lf 3449251) (lf 4228243495))) (node (node (lf 112711552868493) (lf 8523341883) (lf 9076870068535266164902) (lf 3473751)) (node (lf 1270064576834265106) (lf 5436448781) (lf 8855513644349823500462) (lf 3506559)) (node (lf 125906229436549) (lf 1744981) (lf 141304224653533) (lf 16912449643)) (node (lf 3288702993) (lf 139103322218653) (lf 3440925) (lf 3288702993))))) (node (node (node (node (lf 1204357) (lf 132503030849705) (lf 9298167940976811344076) (lf 3227941)) (node (lf 11745239183) (lf 175926021586976) (lf 132506789404841) (lf 3342685)) (node (lf 14698111123) (lf 14027432133) (lf 1657386792662171728) (lf 125353990062096)) (node (lf 10847144907794593103878) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 10847144907794593103878))) (node (node (lf 9463472261) (lf 837768498751226002) (lf 1585320401457348640) (lf 3473717)) (node (lf 12013723795) (lf 6778626117) (lf 1941613) (lf 3424613)) (node (lf 8117414157133615890572) (lf 5302181903) (lf 1007699) (lf 2031779)) (node (lf 483373) (lf 1108003719927611542) (lf 1153061708850118846) (lf 483373))) (node (node (lf 10134560903) (lf 2039989) (lf 55531981545509) (lf 3506497)) (node (lf 117108525670547) (lf 5839052807) (lf 139104127590573) (lf 3342703)) (node (lf 1297089471455658000) (lf 5436448785) (lf 16712130791) (lf 16644472884)) (node (lf 12684992677) (lf 53332555816989) (lf 1157563659344281824) (lf 12684992677))) (node (node (lf 92918464454789) (lf 139100905906333) (lf 1612349146651181094) (lf 3359055)) (node (lf 1761431) (lf 745551) (lf 110621361578709332567638062) (lf 3391869)) (node (lf 1466531) (lf 5839167571) (lf 16980598971) (lf 138552827412566)) (node (lf 11879702695) (lf 123709890978005) (lf 3211529) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 132503030833297) (lf 69825498701915) (lf 3227943)) (node (lf 927837190414786694) (lf 175926021586976) (lf 1080992019110461608) (lf 3342687)) (node (lf 51129505521685) (lf 14832738501) (lf 1657386792527724592) (lf 116558702215196)) (node (lf 783718705347707014) (lf 117112082825364) (lf 1720444884832075870) (lf 783718705347707014))) (node (node (lf 11074117765) (lf 169328347856932) (lf 140752589652176) (lf 3408183)) (node (lf 1220629) (lf 55531042086981) (lf 68727060930637) (lf 3359079)) (node (lf 12819062927) (lf 14027448519) (lf 679987) (lf 1597608)) (node (lf 1532079) (lf 6376104027) (lf 141304359002337) (lf 1532079))) (node (node (lf 13355835527) (lf 11585104751532957909018) (lf 1603336999258325028) (lf 3408201)) (node (lf 12147925125) (lf 118211393151111) (lf 9298240007368015970476) (lf 3457393)) (node (lf 1319057) (lf 7583965201) (lf 16577781975) (lf 2031683)) (node (lf 15906349229) (lf 53332555767885) (lf 3227907) (lf 15906349229))) (node (node (lf 42333143965709) (lf 1135011022027194524) (lf 128108608413863) (lf 3424597)) (node (lf 1237141) (lf 1794255) (lf 140203907735759) (lf 3506557)) (node (lf 55528894275589) (lf 5839151123) (lf 2072701) (lf 16644866148)) (node (lf 16040452263) (lf 121510733455517) (lf 3178773) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 434227) (lf 69825364451415) (lf 3244331)) (node (lf 7674566190327676371080) (lf 680003) (lf 893035) (lf 3473761)) (node (lf 10478164982626875817996) (lf 14832738445) (lf 141303419314353) (lf 1376291)) (node (lf 11879653543) (lf 52232641372183) (lf 14093884496544365527102) (lf 11879653543))) (node (node (lf 13221798021) (lf 12685058213) (lf 140752589553824) (lf 3522871)) (node (lf 46731190509573) (lf 125907840311429) (lf 110016382146554406048989228) (lf 3506535)) (node (lf 104464343318670) (lf 13893165199) (lf 2023635) (lf 15302197348)) (node (lf 3288703013) (lf 14832853203) (lf 141304224751857) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 1062977070778040516) (lf 3539273)) (node (lf 7822230220957683957892) (lf 1035941177349128326) (lf 62129856897103) (lf 3359091)) (node (lf 15100813469) (lf 132505178595473) (lf 8523849851) (lf 126458065109076)) (node (lf 3288719399) (lf 53332555702301) (lf 3326211) (lf 3288719399))) (node (node (lf 112709673787525) (lf 516143) (lf 9076870068535266394278) (lf 3359063)) (node (lf 1220745) (lf 1679437) (lf 140203773452463) (lf 3408255)) (node (lf 99517145063557) (lf 14698602707) (lf 1711436586065690716) (lf 16107044971)) (node (lf 1450033) (lf 123709890928797) (lf 3277079) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 417811) (lf 12913288357382577635406) (lf 3244337)) (node (lf 1204243) (lf 1728707) (lf 1941739) (lf 3228003)) (node (lf 6936696433977169445004) (lf 6376005711) (lf 9445818464107209818288) (lf 14228414548)) (node (lf 11342749833) (lf 1540282755446259734) (lf 1153061709118619886) (lf 11342749833))) (node (node (lf 2617319431) (lf 170428463464470) (lf 15504023779) (lf 3375425)) (node (lf 10182981046450943836164) (lf 1630279) (lf 132507057823949) (lf 3342701)) (node (lf 2214830097) (lf 7583965263) (lf 1859795) (lf 16107503728)) (node (lf 11879686309) (lf 1126020867820241050) (lf 1157564759124410608) (lf 11879686309))) (node (node (lf 9731907719) (lf 139100906021021) (lf 1062977070777794724) (lf 3260747)) (node (lf 1252047976952643590) (lf 180324605132808) (lf 62129856700463) (lf 3187075)) (node (lf 319523) (lf 132506252353681) (lf 8523833403) (lf 125358687682646)) (node (lf 3154436111) (lf 68725718556701) (lf 3514795) (lf 3154436111))) (node (node (lf 112710479093893) (lf 17114325179) (lf 132506789404901) (lf 3490135)) (node (lf 10537361555) (lf 6241755205) (lf 9372026984762365821102) (lf 3539327)) (node (lf 6641602578041397330052) (lf 51132995510293) (lf 141304224653501) (lf 16644964464)) (node (lf 7583703085) (lf 139103053717709) (lf 3490077) (lf 7583703085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe622b0c49d0ac1 0x10441cc4785858a 0x155c2c947878592 0x1e2e1b3839a8f13) (w 0x1e360e381c9023d 0x1a923c7c5270b25 0x1e4e36587918dd2 0xe82040c3130101)) (q (w 0x1bd433b47958a9a 0x18b23ccc64d0f2f 0x1ba4373479b8dea 0x23a3cfc6930f3b) (w 0x13542c847a183ea 0x14dc29e859e8f47 0x12f401a82bc8f4b 0x15942c0838b071a))) (q (q (w 0x14a411f47a786e6 0x177c37c86350b26 0x1ea633d867f0bba 0xe3401a80c7002d) (w 0x14f41c647ab8716 0x158c2c047ad8b02 0x89611282828f5f 0xe923d8c3670705)) (q (w 0x1ed607387b38a9a 0x1b943dbc6f50de5 0x38407280168f73 0xe8c29b83a88f77) (w 0xea63ce86ca8747 0x17ea3dec43b08c9 0x1f0634987bf8dd2 0x19aa3e1c0d30719)))) (q (q (q (w 0x17f23e2c6770dea 0x8b408c86250dba 0x1f1e37486408bfb 0x12f43d745fb8bf6) (w 0x1f2e370865a8f93 0x1a423e6c5630b09 0x1f4637987cf8dea 0x1f141c247d38852)) (q (w 0x178c36b85308fab 0x1f5e12387408daf 0x54407c4245848a 0x1f6e2d585528fb3) (w 0x19f23eec6dd0c49 0x19b23efc6b50da2 0x1f8e34987e18dd2 0xe643e7c7cf0ced))) (q (q (w 0x1f9e34d86988fcb 0x1fae21487e98c8e 0xa1c3f6c7c70c45 0x1fbe36e866e850f) (w 0x1fc61cc85270b1d 0x1fce39582490e8d 0x158c2c14245848a 0x1fde13c85928feb)) (q (w 0x1f323fcc6f50c7d 0x1e6c31f47fb8b5e 0x1c54124870c8ffb 0x78c0ef823c8fff) (w 0x78e0a4813283bf 0x8b2400c62d0479 0x34c395422d842e 0x1bd436448038e62))))) (q (q (q (q (w 0x1d1c069875a900b 0x202625e8588900f 0x19822ffc5df0bfd 0x6a417486190d1a) (w 0xc9c19587f09017 0x6a42ec861a864f 0x186e1b8838c8657 0x3e23f8c78f0731)) (q (w 0x100c1c6480d8292 0xfbc20082f4901f 0x204e37486229023 0x1d463938751002d) (w 0x205620284c10b11 0x205e339869b0c51 0x206610b83850466 0x206e35486d10ce1))) (q (q (w 0x1bca40ec7e30855 0x20741c447f98ff2 0x208634d8672903f 0x1aba411c15701f1) (w 0x9243a246af8dea 0x209e2ae8592904b 0x10ba414c565077d 0x14bc1c2482b87f2)) (q (w 0x186630c81a8905b 0x10da417c3f50ff5 0x9243b5483182a2 0x201437948338e6a) (w 0x20162ca850d0de7 0x5a41ac78f0735 0x1eea41bc0e901c6 0x20e607387210e96)))) (q (q (q (w 0xa2a41dc3d90231 0x1f74375483d8ffa 0x1eae40887aa907f 0x15d2408c6dd0dd5) (w 0xf642ba4841907e 0x1fb411848438aae 0x1d8c2d88768908b 0x15d42bc85570952)) (q (w 0x26c07981388ed3 0x211e09e81450e0a 0x1eac15a83b90811 0x89c2a1838f071a) (w 0x1eae07780e3106e 0xe9241bc79b0dc9 0x14f42d4484986e2 0x20dc11e484b8f6a))) (q (q (w 0x20de2ab82790aea 0xe34113857b0a85 0xdc442480ef01c6 0x213613c823c8af7) (w 0x8f2427c63f0515 0x1b9a428c279107a 0x214e14587c78f8e 0x8ba42ac8450521)) (q (w 0x14bc11848579082 0xba43e586c090b3 0x19fc3f8485b89ca 0x18d42ee85df0df2) (w 0x9e4209823d0c62 0x19ee36e867a8fe3 0x217e1cc885d8df2 0x1fc4294852f0fee)))))) (q (q (q (q (q (w 0x1b7432847f18826 0xb84431c69510c3 0x219e2b1859e90cb 0x18c637c86dd0c61) (w 0x173a434c593047a 0xc30b886b8db6 0x116c0e584ce90db 0x98c0d9486f88ae)) (q (w 0x21ac32e425d84ba 0x15d2435c2e90006 0x15d2438c5db0dce 0x21d621588738f3e) (w 0x113243bc217045d 0x104c1cc48798a4a 0x19b4374864e90f7 0x200243fc2db10fb))) (q (q (w 0xefa400c64d0bc6 0x1162440c10307e2 0x14b411e4883898a 0x221e10b823c910b) (w 0x222612f82670365 0xa0a445c7d10b25 0x223609c813304aa 0x2b22ebc5d90bad)) (q (w 0x14ac22542238446 0x176c33686a50702 0xe0415184568bb3 0x223e34d867e8d4b) (w 0x224e1cc88918c6a 0x15d244ac3bb0a85 0x19dc2f188978dca 0xf442ab83670732)))) (q (q (q (w 0x226613c88868bc7 0xe0a44dc5650a85 0x10aa44ec3d30172 0x1fa4145479f8f3e) (w 0x109a450c427113f 0xd9c1cc47e58fca 0x214e42985749147 0x8c4452c7ed0515)) (q (w 0x22a61a5842a914f 0x1462439c873084d 0x63a0e2c521038a 0x6ca28cc1e7032e) (w 0x1f1c2b948ab8ad6 0x22be4488240915b 0x1952458c4b10ae5 0x14142b946558d36))) (q (q (w 0x22ce10b88508a0b 0xe2245ac3510851 0xaa41c048b78552 0x22ee3f786ea9173) (w 0x19cc2ba85270705 0x18a42ee85df0dd6 0x173c00145df8c4a 0x19bc1c145cf8ba2)) (q (w 0x8c4375852f0bba 0x4d22e8c5df0aea 0x104c2f146258202 0x19be01b817e8bc7) (w 0xb6a45ec3010ae1 0x10ac34a85dd0ca2 0x18de2f086368bbb 0x18aa400c2791001))))) (q (q (q (q (w 0x21b40d445e18bc2 0x21b6431842a8c57 0x14a445fc5df0461 0x185e30b81a89183) (w 0xba2461c5250895 0x96c0d9465d8cba 0x1f1c2bc425b84c2 0xe042938574918b)) (q (w 0x231e2ed866d0dce 0x1a5c367c6d10d9d 0x232e215850f1193 0x23361a582a90bb9) (w 0xefa467c2a905b5 0x234e2b488d18206 0x207a46ac3d3103d 0x1e4432748d78696))) (q (q (w 0xaa432a82da91b3 0x194e368865291b7 0x2002054c0a9044d 0x20061a588cf042e) (w 0x49a46ec87d0709 0x40412c48df80e6 0x238e294859291c3 0xa472c3cf0701)) (q (w 0x109a2e4c5cb0b92 0x22bc1ce45cb87a6 0x22a2473c217115f 0x129445548e98d26) (w 0x129c29386a49157 0x1da42bc85750ebe 0x1682352c6e70cda 0x59428c47698ac6)))) (q (q (q (w 0x23ae1b3887a8a33 0x902476c29d05a9 0x116a477c39d0a5e 0x19dc47748f18572) (w 0x9e4429462d8c5a 0x20f444348ef8aae 0x23ce07f8122907b 0x23d611885290ae9)) (q (w 0x176e2ed86230dce 0x188e1cf87cf0851 0x1d12373c2b90725 0x16a247bc7330826) (w 0x22ac0d988f984fe 0x1bbc31488f491f7 0x26c03d836091eb 0x10aa47ec155012a))) (q (q (w 0x193446748ff8fd2 0x240e03280969203 0xdec2a149058062 0x220c3378456920f) (w 0xaec22d466f898a 0x150c113800702fe 0x242633782f50aca 0x26c04a830d06c1)) (q (w 0x24241bb82f49217 0x200439b466f8cde 0x19bc398873f0e8a 0x6ac0d781b10af6) (w 0x9242db85ab031e 0x5940c082cd0aa6 0x15414e82bf0a8e 0x914114847108de))))))) (q (q (q (q (q (q (w 0x19be3f887328af7 0x19ba3f8c06b0135 0x15ec15f81810492 0x154c2d588248af7) (w 0x15ee23785470af6 0x15ec337c2490e85 0xf4c40e889c8af7 0x2ac2a1480186ce)) (q (w 0x2e445f481d8216 0x2296452822e917f 0x2072484c4a90ae1 0xef444a481d8ada) (w 0x2a40a483bd903a 0x7b40f5813b0272 0x9240c781af0362 0x6c6114805502ca))) (q (q (w 0x6c240ec249031d 0x15ec2b784710a8e 0xe4c1e085708363 0x1eec37a82b90dca) (w 0x594209839f0cee 0x3642ab829d057e 0x225442388b2912b 0xcbc28e84a709a2)) (q (w 0xa740c082d505d6 0x3bc02a85190ade 0xb341b887aa89a3 0x6bc0f681eb09a2) (w 0x9240c785c30356 0x15414e854702ca 0x1084239847108de 0x6c4114857b0ade)))) (q (q (q (w 0x40c2b6890689a3 0x38409b8227077a 0x6bc0f681eb01ce 0x59412480f1031e) (w 0x151c26882290ade 0x15ec2388055053a 0x39c16a40f18362 0xa740d880f105e2)) (q (w 0x1092078c82500aa 0x1a6c47a41b18f9e 0xef644e80b90ce6 0x107c17487cb0d11) (w 0x13461e888a8883f 0xaec28cc0731205 0xcbc19b875f10de 0xd2c16a88cf05d6))) (q (q (w 0x50c0a287110e0a 0x193c34984d1027a 0x1d843b186a50dd2 0x15bc02a829d057e) (w 0x9aa268c3d106fa 0x4840e0826b84a6 0x19ce035870c8a3b 0x25c0f381c311f5)) (q (w 0x23e20e1c6730136 0x7ac40e456b8ad6 0x239a339c16500aa 0xcdc339813901b2) (w 0xa7415f818105aa 0x16c4268836700aa 0x3fc0994673827a 0x146400b87bb0d4b))))) (q (q (q (q (w 0x3c2382c32f066e 0x15ec23784710ce6 0x1c1614e87048ce7 0xef61b383d10779) (w 0x70c02a81650e09 0xcbc19b814f077a 0xa740b282d505e2 0x16c4268847300aa)) (q (w 0x151c237847101e2 0x80414641c38af6 0x115c1388707051b 0x129c2aa82a30b52) (w 0x19b42bc85750702 0x1a6c37486470dde 0x233421586990d26 0xa42178c3d10696))) (q (q (w 0x10ac34c869b0c8e 0xafc2a382f0877b 0x15ec239847108de 0xaa422b876c85e3) (w 0x15e41c084a70546 0x1a6c37486ef0cda 0xd3421586990d26 0x11c423782f10e12)) (q (w 0x19cc0e1857b07a2 0x3c42d884d106ce 0x70e23784710af6 0x90e12188910739) (w 0x52407a84090719 0x1bd41e0889685e3 0x364077862d071a 0xbac178813888e3)))) (q (q (q (w 0x15a4398847105aa 0x7ac2d4853d0aaa 0x604124818f03da 0xa7415f854702ca) (w 0x15bc210847300aa 0x70e2bd81c301e2 0x70c0f6c2490e65 0x63c0f5884a8387)) (q (w 0x70c02a81650492 0x914239854701e2 0x70e10887f081e3 0x9b613681ad04dd) (w 0x104c137c5570fed 0x11bc078855285ab 0x151c2a940f18a8e 0x1162237c46f05e3))) (q (q (w 0xa8c1c944718622 0x11ce29283c10896 0xe02268c32f0861 0x15ee15485791176) (w 0x22fa316c371071d 0x16cc419466d87be 0x11be078846f104a 0xa2a339c6f50d45)) (q (w 0x22ec2ba4699827a 0x2e41ef87b10e0b 0x119429285968e0f 0xe7429584648b2f) (w 0x1c46043809a8e13 0xe0a3b1c4d50b1d 0x1b7437c476d87be 0x120421f847a8f57)))))) (q (q (q (q (q (w 0x21f417147bb8a8e 0x1fc640886a68f97 0xe82228c4510ae6 0x1f141c1481186ee) (w 0x1f7c1ce481d8f16 0x138c405483388d6 0x14ac234484789c2 0x22463cc82de9097)) (q (w 0x142244ac6dd0d99 0x1adc23448a98f26 0x19fe33f852d0d36 0x90a35bc52508c9) (w 0x15da121c39d0cfe 0x1a9a33fc3871176 0x206c22546a78dba 0x1eae3d586b29037))) (q (q (w 0x10da35ac6d10d69 0xfec21c48b386a6 0x239e1f58432917f 0x114247cc4a90ae5) (w 0x1aa2228c2a90952 0x3441c646a98da2 0x194644a865091f7 0x160a44ac84b0739)) (q (w 0x19cc33b4907897a 0xb14154839d089e 0x12c23d46738876 0x15c41d4850e8cef) (w 0x243629d85a08753 0xa487c3190105 0xbc04e45d78bae 0x244e04381389223)))) (q (q (q (w 0x165248ac3df0ae9 0x192c32447f98ff2 0x245e1a7850e8c93 0x2466162843b08d1) (w 0x15d20dfc1bf0425 0x1b7435942138aae 0x1b761fa838c8d67 0x11d248dc0b90ed9)) (q (w 0xd9c40e491d887e 0x168c27888aa903b 0x9fc2d1491f8b4e 0x169a490c8ab0366) (w 0x1e822d2c5a50a66 0xc404045a78672 0x6460b281908103 0x15b2113c167044d))) (q (q (w 0x128427e44a5894a 0xb4e14e82d289fb 0x110216bc29d05ad 0xa7c1bd44418542) (w 0xaee14d82ba86f7 0x63a15ec29b0579 0x5940c9418f82ca 0x128625084fe8327)) (q (w 0x133a266c49f0999 0x58c0bf449f893e 0x2a612b80a882ff 0x12e212bc4970975) (w 0x125c25b44b9892e 0x57e0af8186896f 0x13a20c3c49909cd 0x126427244bb8932))))) (q (q (q (q (w 0x10f624d843c899f 0x14620aec15d02e1 0xbcc3d3417182aa 0xc9e20c832685e7) (w 0xa24dc499108d 0x173400144e58baa 0xe2e9800289cf 0x6a2051c5ed0145)) (q (w 0x18540d444e98c26 0x13fe31c824e8353 0xba2127c63b049d 0x196c17445198cb2) (w 0x173632f82e88adb 0xba22e9c66105d1 0x199418242e98cc6 0x1756333832c860b))) (q (q (w 0x10f2196c6690659 0x1a8421e45ed8d3e 0x14c636c8530887b 0x13fa2b0c6e30ac1) (w 0x1bd42ea44ff8dea 0xc1637483048bab 0x17aa298c6e90a61 0x1a6c05145eb8da2)) (q (w 0x180632586008147 0x1462274c6df09d1 0x1b8427345198dbe 0x6a637081a889cf) (w 0x17c22b6c6e10ad9 0x1b6c30345f18db6 0x183e36d860e8c0f 0xa2f6c6db0bd9)))) (q (q (q (w 0x1b0c2e640038d86 0x17ce34685f28b9b 0x13922fcc68d0bf1 0x1a342e944e58d1a) (w 0x182e31e860a8ba7 0x17d22f4c63d0bd1 0xa7c00b45f58c7a 0xa6e14d8016853f)) (q (w 0x5a14ec29d002d 0x1cbc00b42a18542 0x18563a480168c27 0x5a31cc753002d) (w 0x5417a40178e96 0x18ee38e82f4802b 0xbd2005c00b05e9 0x1c8c31d40118022))) (q (q (w 0x11060b4844085eb 0xa82054c1670151 0x58421e42a182d2 0x5860b085ec887b) (w 0x18522f6c7190c25 0x1ca431c46138e3e 0x5e39080168c2b 0x18aa179c2ed05e5)) (q (w 0x1d42315c21b0432 0x1dec0058011002a 0x18ee31b823e8c73 0x133431ec1cf0b09) (w 0x1966188853d0c97 0xfd43d6838d0726 0x31406885ec8cb7 0x80425489168cbf)))))))) (q (q (q (q (q (q (q (w 0xdbc16385ce8cc3 0xc12331c39b073e 0xf84153806f068e 0x192c2c0406f8966) (w 0x192e1a9842e860b 0xe4c3e183750535 0xe2c18883048ccb 0x199e1fa87af0ac6)) (q (w 0x1e742bc847311f1 0x198425486cb0f22 0x19a63d4878a88e7 0x252346c55f0fed) (w 0x21aa34dc1e903e2 0xb8a34fc36b06d2 0x21b417146a18696 0x1f8441682308d87))) (q (q (w 0x23042e846d19026 0x1b662b185a28ba3 0x209a36dc4d30a11 0xd2417446df881e) (w 0x12ac28346e18682 0x88611088e08dc7 0x1ba62b283771101 0x1bd62e986bd04ad)) (q (w 0x103c36f87d1084d 0x87c11f471d8786 0x1c861e183808e3f 0x1b62391c40f084d) (w 0xf1c39147298a9a 0xc4e18980828e47 0x1192397c3150b09 0x202a3a4c43b09aa)))) (q (q (q (w 0x109426d855f079e 0x1d2e36f85950b26 0x23e23a9c3490855 0x12742b847a18aae) (w 0x1f462ad85748f4f 0x209e07580ed0ea1 0x20b60ec81db0b21 0x125c28c86bb0971)) (q (w 0x1876274861c908f 0x1ca2435c5ad10cd 0x125c3d3486d8b5a 0x10c02284688f4f) (w 0x11a62e7861e808b 0x112a290c4eb0a41 0xc0c225461f8876 0x230621d80449103))) (q (q (w 0x163a470c4a70b01 0x245e20a84290642 0xa6a491c8c30ae5 0x6ec2bc4925806e) (w 0x16a427585c6924f 0x58c49249298b46 0x249615f83a282c7 0x1022495c55f0b21)) (q (w 0x219a496c38f061e 0x130c3fa492f89de 0x262131c2631263 0x1f32499c08906ae) (w 0x1af425b49358b5a 0x1b1c26749378ba6 0x2c00880169273 0xb8a00bc761002a))))) (q (q (q (q (w 0x164a3b0c42910c6 0x10aa431c63f0f6e 0x218c145486590ca 0x24ee1b4838090c7) (w 0x18e23fcc7f9051d 0x52c04b493d8aca 0xbbc04483570812 0x160e2b38582927f)) (q (w 0x1ca443381f31241 0x155c439426384c6 0x250e00582bc9283 0x25161c6838f061e) (w 0x214a4a3c281123d 0x22b4145485387b2 0x105420785d29293 0x1c861b487209297))) (q (q (w 0x109a4a6c6ff0b29 0x16ac3fa47e98fd2 0x129c1e085d8929f 0x25462b1894f0b0a) (w 0x109a4a9c3d1084d 0xd343b0495587b2 0xf4425485d892af 0x18fc3cd823e92b3)) (q (w 0x12c4462829092b7 0x11d40f7818e918b 0x1f8c1c4418f88f6 0x1106251844083df) (w 0x109c251c7e30705 0x257e0f984fc92bb 0x253a394c72910ce 0xde414f472f8e5e)))) (q (q (q (w 0x13041ff87ae92c3 0x13c414085a092c7 0x259604280948b43 0x259e2a285b10aa5) (w 0x25a615384b30895 0x80a4b5c3110579 0x60c11e461d8c3a 0x614120496d84ee)) (q (w 0xc8418e846492df 0x1b0636081868643 0x25c604d80270131 0x162c23a846f08ed) (w 0xcd416b446f8a8a 0x10a2236c46d12e7 0x9c0414975869a 0x172a013c0990136))) (q (q (w 0x7c404745cb8286 0x1bda047c1350266 0x3942f649778a62 0xfd41c9497981c2) (w 0x25f625e858092f7 0x19fa4bfc6fd0b29 0xe1a33fc5250a56 0x112c29386ab1042)) (q (w 0x167a2bbc67f0aee 0x39c1d2446d88da 0x2606253845e8cff 0x148a024c0490ced) (w 0x2e43864677897e 0x109c3e7839a9307 0x261e16287e4930b 0x1e242ab88710ded)))))) (q (q (q (q (q (w 0x149c439487187b2 0x262e1a8850e9313 0x263610083511195 0x263e2a483790749) (w 0x38407280650bd9 0x135c16184649323 0x265626a85949327 0x265e28688c90855)) (q (w 0x266643985271309 0x1e123cfc79f0af1 0x50c400484b9096 0x30406485ec9003) (w 0x11d407884769337 0x1354447897e81e3 0x1f1445c497f8f0a 0x178a4cfc785133b))) (q (q (w 0x151439c8745058a 0x10fc22b49a18a8e 0xb141cf49a38902 0x222e4458426934b) (w 0x151c240843f01e1 0xb0419385d4934f 0xc9e3db879709b6 0x1b622eac7df08c9)) (q (w 0x1abc38447df8a8a 0x206c1c247098f2e 0x26ae0e080949353 0x26124d6c43b0899) (w 0x249c14849af86da 0xebc1d88382924f 0x26c621f85428763 0x1ea24d9c2170461)))) (q (q (q (w 0x10ca3d4c41304f2 0x14142c849b582a2 0x1bdc37282890a0b 0x85c29886d70c82) (w 0x9e42ab8299052e 0x26e62dc89b4936f 0x8c22e5c4130b95 0x13c42d249bb902e)) (q (w 0x26fe0fa8138937b 0x54c21849c18b4a 0x152c275859e9387 0x271e1b887b4938b) (w 0x225a4e4c2090129 0x13bc2d249cb8dae 0x273e2da8830939b 0xe9a4e8c0b90461))) (q (q (w 0x72c0bf49d38a9e 0x275620185868397 0x8c24ebc63b0d01 0x53421949d98bc2) (w 0x27762b185a093b7 0xe924efc355086d 0x16ac2d149e18a92 0x27961ff861a93c7)) (q (w 0xe3a3efc5ab0fbd 0xe324f3c38d061e 0x256c145492d925a 0x151c242855293d3) (w 0x27b613c859093d7 0x154a4f7c48105e1 0xe924f8c5b30a8a 0xdc44f9c3a100a6))))) (q (q (q (q (w 0x27de18884cc93eb 0xb3e07682cf0745 0x154a4fac54913e9 0x141a4fcc5490b7a) (w 0x5fa3c9c44b0f26 0x9e411f49fb8992 0x8dc22c49fd842e 0x26e61fa89b8846f)) (q (w 0x25ec29b84550aa5 0x257c2d144558f5a 0x27fe2a2895f8b3e 0x203a500c0af0461) (w 0x28161b88a03819a 0x281e299853d13e5 0x10e2504c2170a61 0xdd41c64a0b82a2))) (q (q (w 0x160e25e8582941b 0x127a507c0af01f1 0x26ec1c24a1183a2 0x285619885a49427) (w 0xe2c50bc53d0b01 0x10c250cc3070616 0x143250dc3fb029a 0x27ca50ec201069e)) (q (w 0x9243a74a1f86ee 0x18dc4a64a218e5a 0x288e3e98594929b 0x272512c0cd0c35) (w 0x146a513c35d00f6 0x2772514c5230662 0x28ae2a689dd8b5a 0x18763a6871b0c39)))) (q (q (q (w 0x117a131c5ad04c5 0x13cc28d471b82d6 0x146e0a1828a89e7 0xe923a6c2d70741) (w 0x72c22b4a2d86ee 0x16b42c041cb88b6 0x2382517c563097a 0x14c2470c44b0782)) (q (w 0xfd41c54a318456 0xfd42d787ae9467 0x7260e4817e946b 0x4400580150c25) (w 0x9fc11046138eb2 0x6cc455825b0443 0x25823acc20f0412 0x153c1d183a505a2))) (q (q (w 0x20dc211886892c3 0x28de13c855710a2 0x5fa51cc54b08e9 0x115c0e38a3b806e) (w 0x160429d8a3d88b2 0x28fe2db84bd1012 0x290605980bb0bad 0x278e2b1828113c5)) (q (w 0x42a521c3d1118d 0x16bc2d1425584aa 0x6ca522c53d0a6e 0x16040e78a4784a2) (w 0x18ac1184a498b0a 0x292e2a688108c57 0x4ca406c0e51019 0x181c0ae425584aa))))))) (q (q (q (q (q (q (w 0x6f42bc4a4d8c2e 0x7d419c84fc949f 0x204c527822e94a3 0xaa42274a4f8f3a) (w 0x1c5e124871694a7 0x21ca339c3670ce5 0x56c04d487387b2 0x152c3b44a5586be)) (q (w 0xd2c2864a5789d6 0x296e18882ba94b3 0x29762d4853d0755 0x297e2ab84130b1d) (w 0x10aa3d8c3d10f61 0xcd44764a61869a 0x141a532c47714c7 0x7442664a6789a6))) (q (q (w 0x14f41c84a698632 0x29b62ae853094d7 0x245c18e852710f5 0xc0c17c850e922f) (w 0x29c640b838294df 0x10da512c3c11449 0x1b72539c15b06be 0x1c5c3924a7586e2)) (q (w 0x58614c81608e2f 0x284214cc2990879 0xdc44f043198632 0x1c962d68a56887b) (w 0x3c24f0c5b50c95 0xc2450c40f18a8e 0x26c62a389b09423 0xbca4f1c54d13c5)))) (q (q (q (w 0x158c39742f387da 0x199e2d786668e5f 0x1bd2332c0d30cc9 0x50c42946f5892e) (w 0x1ca62a6872890a7 0x231249fc2eb127d 0x106419348c583fe 0x24a62a58928864f)) (q (w 0x11f24a8c5ab12a1 0x1cba23cc4790a6a 0x122451f447d8b56 0xc9e19f83268e5f) (w 0xba2131c54d04c5 0xe1250cc3c3079e 0x29a40934a319462 0x175c14c86d6947f))) (q (q (w 0xb1c16280db0472 0x1edc1cc839b0f12 0x225c38b8a210f2e 0x8e61b382a90556) (w 0xd9c11c87050701 0x1c160b782328473 0x219a3e5c7cb0701 0x290450c48978b5e)) (q (w 0x295e38b88b9070a 0x14bc2ba88bb0ed9 0x1874234476d8a52 0x119a101c7170406) (w 0x12a43cf4469910a 0xb14232461d8696 0x35a534c43b110b 0x107206bc00d000a))))) (q (q (q (q (w 0xe7253bc56d0d12 0xddc1d54a79858a 0x5240854a7b8a9a 0x90209dc1390276) (w 0xe0253ec0db043e 0x1e743f083db117a 0x29fe0f084ba917b 0x1c5c2e485ef0179)) (q (w 0x228c18f82e0817b 0x13dc2d44a818582 0x2a1643c88f89507 0x219a51bc217146d) (w 0x1f3c3c54a878b56 0x2f23e7c3d1084a 0x22fa05ec0db01ba 0x7842864a8986b2))) (q (q (w 0x6ec37a4a8b83ae 0x1d8a37ac5070a1a 0x256c14447d38fa6 0x9e4546c21712b7) (w 0x7c40e68a46951f 0x4d40f181210246 0x8f402180de83e3 0x12c1d140df847e)) (q (w 0x19241444047808e 0xd6c1aa800a948f 0x2a4e26385809523 0x154a54ac53f0721) (w 0x126a54bc5490b6e 0x1c5c3a5449b8e2e 0x172638b85c88e97 0x139a001c7170005)))) (q (q (q (w 0x1c5c34f44e78e2e 0x175e38b85d68d3f 0x13922e7c7170b9d 0x1c5c30c44e58e2e) (w 0xcae38b832a8c33 0x13a230bc7170c2d 0x1c5c0d444e98e2e 0x198e38b86628353)) (q (w 0x18aa405c7171015 0x1c5c520462b8e2e 0x1c5e38b8a4c9483 0x293606080c90ea1) (w 0x2a66272861102bd 0x186254dc5cd0d09 0x13943044a9d89ca 0x15145434a9f82ba))) (q (q (w 0x20161a588049543 0xb6a551c5d705d1 0x2552552c33d0582 0x14a433649558286) (w 0x73c0934aa78e0e 0xeec0854aa983a2 0x11c07c40ab8156 0x8c54f43bb81d2)) (q (w 0xa6254fc22f0462 0x2aae16282c71482 0x2ab6208840d0cb9 0x2a8a267c1db099d) (w 0x12c4764aaf854a 0x2ac623f84768097 0x8e62ab84130471 0x2ace06d80dd1545)))))) (q (q (q (q (q (w 0x221255ac5570f45 0xb1416d452d8a5a 0x2ae60b58458956f 0x28ee22c8a3b08ad) (w 0xe6a55dc36f0a61 0x13c09d4abd81b6 0x4ea55fc00d00a6 0x1360068051009a)) (q (w 0xe7a31dc0d90c75 0x23ea560c4130f52 0x2212561c3f506e2 0x202a562c7a30a4a) (w 0x9243bd4ac784ee 0x1edc3c787848ef7 0x1fb4144478f8f2e 0x1cf63bd873c8fdb))) (q (q (w 0x22523bdc2c51095 0xe8a425c2cb01ba 0x1abc3bd489581ce 0xcac363477b8f2e) (w 0x136626c880a9593 0x1a4429286af1109 0x13541a584290fa6 0x28454f47d38826)) (q (w 0x61410b8231047e 0x155c44c88b111f2 0x1e7437f85e10c6e 0x22c613c8ab50dee) (w 0x1acc3c2852b1109 0x104c52f86f90cf6 0xd2c209842494bf 0x2b361b383809597)))) (q (q (q (w 0x236622588d905b5 0xe2c1c780cd0811 0x1fa63f482908813 0x2b3e25684ab1015) (w 0x1d8a45dc8bb1171 0x1acc442485f90be 0x1d8c42f86f90a56 0xb5a295c2c509aa)) (q (w 0xaa41c2404f809e 0xaa41e4893a90bf 0x8c0508a9c910b 0x2a76138828a9277) (w 0x173a568c2751255 0x156c2b94ad386de 0x1d8e2ab876295ab 0x186256bc1ff0511))) (q (q (w 0xf3c2154ad983f6 0x107e194841e95b7 0x2b760af81a90c19 0x2b7e13d82750c31) (w 0x22f235bc6b70f45 0xac1c94ae186ce 0x2b9606a86e695c7 0x49a573c05f1019)) (q (w 0x14942334ae98062 0xf541a1842a88cf 0x2bb606e85ce95d7 0x212a577c2730c2d) (w 0xc2fb484b830a 0x14bc44e400381be 0x37e2f087e113a2 0x14322fbc0bb0b9d))))) (q (q (q (q (w 0x1b62578c329063e 0x22041c04af38b5e 0x1a141f14881855e 0xb9c1f146858b9a) (w 0x175c44282e885cf 0x2bd625a8572910b 0x217a57bc2c71109 0x141c3bb4af98fc2)) (q (w 0x2bf650a836295f7 0x8d257fc2af11c9 0xa043b44b0182da 0x2a8a3b4c54b09ee) (w 0x141a581c2ab0582 0xba218ec31d064a 0x16542c983250aba 0x175c4428298864b))) (q (q (w 0x2c160428056910b 0x2c1e275843f1471 0xb0428c4b0988fe 0xf8e17f83e30d06) (w 0x1a0e1ed83c90cb9 0x141a173c2e505cd 0xb1c5814b0b88c6 0x29bc3424b0d854a)) (q (w 0xbe01781c894df 0x72657883af14dd 0xe72051c0db0145 0xa941c04a6f81b6) (w 0x10fc2758ab0961f 0x14ec22b4ab18a96 0x152c27b88969623 0x2c4e23f845689ef)))) (q (q (q (w 0x5fa38fc0db0e3d 0xc7c16d4b15898e 0x2c4e21f8b12863f 0x22220d9c73d0365) (w 0x1cf412d48898e7a 0x21be39e886e84b7 0x248212ec73d04b9 0x1cf400549218e7a)) (q (w 0x4639e80108017 0x98a00ac73d0029 0x1cf44a242638e7a 0x250e39e8942928b) (w 0x1d62524c73d1491 0x1cf454847598e7a 0x7c639e81f09523 0x141c28781db0975))) (q (q (w 0x1cf65108b0c83b7 0x29da58bc2770c31 0x5430a43dd87ba 0xc7e191831e9633) (w 0x2a7a58dc7c514f1 0x542f64b1d949e 0x16844904b1f8016 0x26f614089bc8b43)) (q (w 0x4e2590c2810365 0x394046825584aa 0x2c8e0398038811b 0x2c62592c529045d) (w 0xa2258cc00b0022 0x2c9e1178a9f036e 0x57a592cb250ae9 0x139413b861114f2))))))))) (q (q (q (q (q (q (q (q (w 0xe72594c23f0482 0x113a595c0dd058e 0x294409c4b2d8876 0x6cc2a5827f0b4a) (w 0xa044e04b2f9242 0x152c1408a829383 0x16a414088889507 0x2cc62b1853502d2)) (q (w 0x1692599c20100b9 0xb640ed4b3589a6 0x2cba0edc39d14f2 0x53c38042d99382) (w 0x22243e647018292 0x2cbe0a4870c8f9b 0x4ac44482050129 0x2cde0398121024e))) (q (q (w 0x1f3259cc0870129 0x8340d947cd8b5e 0x4040d94207840e 0x2224093812300f2) (w 0x1a3c52083848247 0xebc53b841d05fe 0x2cee302815c841b 0x15a43fc87f0709)) (q (w 0x22d20c4c1890116 0x3fc0f848b5828a 0x2cfe0b6822e967b 0x2d061fe89c10f99) (w 0xe227bc4f70f99 0x16bc5a0407f80fe 0x29fc13b88869687 0xff427b4a7f8976)))) (q (q (q (w 0x1864139888689ef 0x28740a34b4582be 0x2c7e0088b1e968f 0x57a5a4c2b11545) (w 0x29f438f8b4b83ba 0x2cf60708b3c969b 0x2cf25a7c1e102bd 0x2aba5a8c15107fa)) (q (w 0xa4e1498aaf8556 0x2cf25a9c4dd0b21 0xa645364b558026 0x1f8421d888096af) (w 0x133c1444b598f22 0xd4c21a44cf8b22 0x20b41444b5b8b76 0x2ec2e78682905b))) (q (q (w 0x2d761c283810166 0x25f424584bd1621 0x2d7e1e18b0c9623 0x2d3e4438b4f0b29) (w 0xaa455785d716ad 0x299423d4b578556 0x172c1e984a294cb 0x294409b44a386ce)) (q (w 0x23a63f088e88b97 0x3845b0c0e50ea1 0x2d961f5863896c7 0x10dc2198a8906a6) (w 0x18e25b4c5b516cf 0x8825b5c35506b6 0x2982110c1b31156 0x23a445c4a61828a))))) (q (q (q (q (w 0x104c3d4878a91d3 0x2dbe100870a96db 0x2dc61b38b1b1171 0x25f25b9c2c50ee9) (w 0x122c22c4b758b76 0x7a409c4b77897a 0x2dee06d8aae96f3 0x242245dc8bb0ae9)) (q (w 0xf4411c48c39186 0x88612d82208473 0x208435486ef1185 0x230e45c84a90ce2) (w 0x23a61e9814311d1 0xc142c0830b1415 0xb6c2068b7a9213 0xb143c2878714f2))) (q (q (w 0x1b525bdc3671656 0x13344a74b7d8c92 0x1f8c56544cd88fa 0xd2c25488d88fc7) (w 0x116401a8a5a91b3 0x614121403588b6 0x25dc49542438596 0x173a10ec55f043a)) (q (w 0xfec00a4977830a 0x206c1c04a5b87d6 0x2dfe5be828e9037 0x2e06193864d1549) (w 0x2a62470c8e10701 0xaa44614b839516 0x22e43e28b2a970b 0x1bbc2b847c586ce)))) (q (q (q (w 0xe0440d88210a4a 0x18e22b8c4b3055e 0x2ba415d4b8791a6 0x2e2627d85a895d3) (w 0x224659582c71121 0x276a437c2bb10dd 0x251c4904b8b87fa 0x1ad437e8596928f)) (q (w 0x13841cc867d111e 0x1dd22cbc2c90832 0x152c44b4b8d938a 0x120c01a489789ea) (w 0x2e3e1628775087e 0x2e325b2c3fb16c9 0x14b411f4b7196e2 0x1a0433e86370d6a))) (q (q (w 0x1f84518452d94f2 0xd9c53c86730cf2 0x113a518c43b0552 0x1e4429883850456) (w 0x2cac5ae422b8fc2 0x18d420c87e1111e 0x9e411f86690c5e 0x5bc40c4b8d842e)) (q (w 0xba42e78a411723 0x2e4e1e483db0d06 0xb04137885d1145 0x3745c9885d8832) (w 0xd9c5c64b9581b6 0x1e0c154874f171b 0xd9c5ca4b978b6a 0x9ec4164b958552)))))) (q (q (q (q (q (w 0x8d4580816f0c56 0x190437b86750bc2 0x22ec5ca8b96905b 0x1e0c2ab874f06ce) (w 0x1b444164b978b6a 0x2e5c122482d870a 0x2cc4424b978ede 0xe14225831d058e)) (q (w 0x1fbc35386cf073a 0x1b9437586ed0f2e 0x114447c8a3102de 0x12a42bd83db0552) (w 0xc7457b445186ce 0x1e5c41086cb073a 0x2ec35186ab0f22 0x14944d4844b0166))) (q (q (w 0xaa42bd83db08a2 0x172228c4a906ce 0x2e4c2f38a810cc2 0x2ec22384e71186) (w 0x21843678231045e 0x1bb42f087970dae 0x23e437886e50dd6 0x91410b83670e9e)) (q (w 0xcfc16088da888f 0x15ec2258b930d56 0x149425483670552 0x114406d80dd088e) (w 0x1dfc223c2450e9e 0x112e3c0876f172e 0x112a228c2c50e91 0xfc419444b8492)))) (q (q (q (w 0xb7c19f850316ba 0x15cc2ba837f05b6 0x19e43ce87e1058a 0xd9c53c867d0ca6) (w 0x1a9e4c98aae8a07 0x16a236bc4f511d9 0x1d423a4c13914a2 0x29e40b047ef81fe)) (q (w 0x105c298888f0cba 0x18bc31a82a50832 0xd9c11f8b8d0cd2 0x20ce13c8557042e) (w 0x1f8435a899316b9 0x19e433e8525030a 0xb1453c8503115e 0x1a9a442c21706ce))) (q (q (w 0x14942ac81850d6a 0x140c44288af0cfa 0x85c1b382c514f2 0x204c58e45038166) (w 0x1e2c1608a768d4f 0x18843cb8885873a 0x174411883db0792 0x287402e48c386ce)) (q (w 0x228c54083290bce 0xaac5818aaf09ce 0x194c3678821070a 0xd9c44248db8f2e) (w 0xb8c01f8b82910b 0x18dc32986cf0482 0xcec44286810cfa 0xf6c1e4837f0862))))) (q (q (q (q (w 0x1a2a442c4210782 0x2cac160841d0b9e 0x1a2e1b3839d0f16 0x8bc3e882770e2d) (w 0x17843ce8a4f047e 0x85c34086790c6e 0x2aac1d989ca8e2f 0x1c5c1ce878b0d16)) (q (w 0x1dfc28188850767 0x643c180b30b6a 0x3645b188331186 0x1d3c0a6842106ce) (w 0x91410b866d0e2a 0x19242f08b26910b 0x84c1e48aae9327 0x264c33a86f116ba))) (q (q (w 0x20cc06e80db10ba 0x26a610b836704f2 0x11dc23d8abf0dad 0x90411f818104e2) (w 0x40408186810c6e 0xf041e481f10d16 0x120c1d9854b072a 0x2cc05d8775087e)) (q (w 0xd9c4618503015e 0x85c33687150e4e 0x110c3a789a90f06 0x7fc57843b3848a) (w 0x1e5c3698a9f1146 0x195c32686550bc2 0xba419f82c105b6 0x91410b8a4106fe)))) (q (q (q (w 0x189c46d86288d17 0xf2434582310c42 0x91410b836707b6 0x11d43658a668daf) (w 0xd142a5843f0906 0xba43ba88c7095e 0xafc16082c5161a 0x1f7436644758e9e)) (q (w 0x1c2c0da8a1d153e 0x15c0c480850366 0x1fa02bc7270e9e 0x15c3a8807f856e) (w 0x6840cd848305a6 0x1ae20c4c4430346 0x13423582711326 0x1dd416980570302))) (q (q (w 0x2afa02bc0630e9e 0x63423b847b0b36 0x110c02b854b087e 0x1a40bc807e80af) (w 0x18e40c480570ea2 0x7c459e81010206 0x1074194831b16ca 0x1dfc0a687270842)) (q (w 0x2c7202bc7830b6a 0x1fe34086790bc2 0xe5423a80571145 0x1744520868f015e) (w 0x37406d86d700fe 0x1e0c2da877f0766 0x1c540a688851352 0x1d3c10b84210cda))))))) (q (q (q (q (q (q (w 0x51a02bc2450886 0x7fc462850f069e 0x17843678a9f0962 0x15642ba86f10dda) (w 0x2ec2e7860300ae 0x37406d86d70ba2 0x1e0c2da877f0766 0x10840a688851352)) (q (w 0x19b438a874f0886 0x112c3c08245042e 0x2a9417440578492 0x290c2ac8a410c9e) (w 0x15c415488bb0f8a 0x174403fc36707a2 0x1e041e8874f0ede 0x62602b876b048a))) (q (q (w 0xe7415f8b0716e5 0x3642e880bb0e2e 0x122c22183d106ce 0xd341628864831b) (w 0x2ac43858775028a 0x3e402c819900d6 0x1c540cdc76b0292 0x85c2e8866d015e)) (q (w 0x17041e88189031a 0x9143c085c70ed6 0x11142b9405780ae 0x204c3ce8531045e) (w 0x6365ca88ba8313 0x128a0d0c1451319 0xd9c4cf434f8172 0x224401f88ae883b)))) (q (q (q (w 0x1e643c5444b858e 0x173c50c8aad154a 0xf3c05980bb1482 0x2a941398ac68947) (w 0x5b431b8653047e 0xe1440c86750ce2 0x112c1e783c30946 0x15c61b382170552)) (q (w 0x22742e0c81713a1 0x92402b468f842e 0xaa43ea878480af 0x12bc58546b986ce) (w 0x1b2c37082e90482 0xb2c3538a410c5e 0x914059821707a2 0x1e664c986fe8d9b))) (q (q (w 0xe743c5840d0d99 0x174405d83670e2e 0x1f3c208824507a2 0x1bc414289928d9b) (w 0x2ab425785790a1e 0x1a4c365842b084a 0x1b3406e86a70b9e 0x174405d80b3042e)) (q (w 0x1b361a5824507a2 0x36c06e89930d01 0x85c13c8ac111d6 0x1a023e2c2c5048a) (w 0x85c53c87cf93b2 0x1e5c3298b7a8fab 0x15e240bc66b0ce2 0x20fe1ef89d1107e))))) (q (q (q (q (w 0x6c61a581b10f09 0xb143c285250ba9 0x135420985d58a56 0x8fc0c4862e90cb) (w 0x85c2ab83671066 0x6344d4418984f2 0x1d3c0c4855706ce 0x246a0c4c2450f02)) (q (w 0x170610b818d8b82 0x1dd42a584831239 0xcc422385030ede 0x2d943bf85d1065e) (w 0x20c42198b670782 0x6243c1874f00ae 0x1e042e0871502ae 0x3643b58367048a))) (q (q (w 0x189613f86248a07 0x40c419c3530c71 0x2a2439381f1086a 0x55c5b4488582ae) (w 0x137c19648918ed6 0x7ec0ef833f15e2 0x156430c865d08ea 0x1f4427285cf054a)) (q (w 0x2ec52083810aea 0x18bc36588210de2 0x18a42f087dd0bbe 0x37454f86d70d4e) (w 0x111c3b783b301b6 0x6cc0da88910efe 0x1d3c02b89c10c4a 0x85c0c487830e4e)))) (q (q (q (w 0x1e042e0871502ae 0x140c3b58367048a 0x2c1c23a877e80af 0xafc20685d70906) (w 0xe743c58b2b0eea 0x1fc3b7871714f2 0x8e42e887830166 0xd9c06c8b630032)) (q (w 0x6261e882450e9e 0x1dba0efc2390f05 0x1c54057807f0336 0x1d3c1b3868f0ba2) (w 0x6241e88421048a 0x11dc19a804a80ff 0x10fc07c819908f6 0x2bc0a4854b0906))) (q (q (w 0x1c5436685d10eea 0xd2c5c288010ede 0x6240ef807f0efe 0x9143a78367072a) (w 0x1ee416a404b87a2 0x12c02b407f8426 0xd6421c404b8f02 0x12e124804a80af)) (q (w 0x27420c4c2a91425 0x40c09041999026 0x77e1e88b848337 0x2a8a196c60f1559) (w 0x27fa164c2cb0592 0x1eac4ca43b38662 0xb1c52b444788a2 0x137e5528475919e)))))) (q (q (q (q (q (w 0x7260e48b3716dd 0x284a281cb47051d 0x177e10b82a906ce 0x1a82353c14512ad) (w 0x7416f46cd91ba 0x1c5e10b8a128daf 0x2abc20b855d0a55 0x14b406e80db0e2e)) (q (w 0x9e41b384d50b2e 0x1eae3068b4e8b2f 0x1884273879b0f6e 0x85c40c82330556) (w 0xfc170489184f2 0x6660cc862e807f 0x8c244ec3510a19 0x158413982431482))) (q (q (w 0x2d6429882e90b9a 0x12c2b783671026 0x90e21d8245042e 0x9cc2318acf0a11) (w 0x8fc4b68241073a 0x90c31786790d96 0x85c1b38411081a 0x2bfc4054243848a)) (q (w 0x2cfc546827304ee 0x158610b88130fc2 0x9dc2d48acf0db5 0x1b2c11f827104e6) (w 0x1dd42a585610c5e 0xd9c208840d0486 0x12c3c185630e9e 0xa32121c245042e)))) (q (q (q (w 0xf040e4428d828a 0x1b3c4e888b90e2a 0x18bc31988130fc2 0x3cc5b1823f0cd2) (w 0x15bc1b380d901de 0x85c393874f0096 0x1dac0a88279048a 0x1f84507838481df)) (q (w 0x3ce154876b02a2 0x726520834505d1 0x2cac1cb85df119e 0x18bc3278679047e) (w 0xd9c20c841701e6 0x9e412282170e9e 0x1e0c2dd877f01de 0xd163b5804b0b5e))) (q (q (w 0x1b3c0fd84dd0a05 0x1bfc37d8a990c92 0x180c13c87f710d2 0x1bdc5a745038b9e) (w 0x183407985618c5e 0x36c2ef80bb09ce 0xd14334844701ba 0x9e4122874f06ce)) (q (w 0x1e0c2dd877f01de 0x3be3b5804b0b5e 0x3dc0318b510ea1 0x1dac39380ef00d2) (w 0x2e450940ef8096 0xd9c15480ef0e2a 0x2c9a077c245042e 0x1e6c447863f1656))))) (q (q (q (q (w 0x85c1b3823f0c6a 0x914059881304f2 0xb6c328850681e7 0xc0c17c858d068b) (w 0xa6417483810a62 0x3741cb8a41155e 0x106410b836701e6 0x91405987e1082e)) (q (w 0xc0c17c834481e7 0x290455782e90702 0xb1426a852d01ba 0x9141b380b301e6) (w 0x1f8420b841904f2 0xe0c152868481e7 0xd9c3f080f3070a 0x105c20c804b0ade))) (q (q (w 0xb6c0e4871681e7 0x1c7c5958397155e 0x18bc3278679047e 0xd9c20c841701e6) (w 0x3ce13c8245042e 0x2a6437d86cf1515 0x183413c8899169e 0x2ccc28741c989ce)) (q (w 0x18cc32986cf05c6 0xe0418182f90392 0x1f8410b8b5705d2 0x2ec2e485e51482) (w 0xb0444981c88533 0x3741b38299067e 0x2ec13c866901b6 0x18342ae8561048a)))) (q (q (q (w 0x85c05d84e70a06 0x19a406d80dd048a 0x7261b3827912fe 0x220c22d857f15d1) (w 0x22440b5803508b2 0x1dd421f84830392 0x19a406e80db12fe 0xdf408683fd01e6)) (q (w 0x1dfc3a7824506ce 0x1e0c0a882790b76 0x3bc3b7876b0b5e 0xf2c1c140358096) (w 0x208438f8b2b155e 0x18a43cd8797064e 0x2e44e88a130c42 0x1dfc13c80350e2a))) (q (q (w 0x1dac2d785bb0f06 0x85c3a7804b06ce 0x1a9c3854035848a 0x1eaa077c05900d6) (w 0x5bc31b87b709ce 0xe1440c86750cd6 0x3bc07c80af0d72 0x1c540a4874f0552)) (q (w 0x104c13c83670d1e 0x2db406d80dd01b2 0xa8c50788188533 0x2ddc22b816b033e) (w 0x12f42458775087e 0x36414c876f0f8a 0x12c2c58b6d0b8a 0x1c540a484210e9e)))))))) (q (q (q (q (q (q (q (w 0xd9c12280350d1e 0x295c06e85708533 0xbe615483671172 0x90c0fd88171689) (w 0x139c27283970c1a 0x194c59f8b2b119e 0x19c431b85e10f2e 0x104417c86750cd6)) (q (w 0xd2c10b874f06ce 0x90e12280bb0166 0x3642b8899d0f15 0x2bc12180ef01f2) (w 0x1a3c38a81490e9e 0x284c1548367048a 0x91410b83670552 0x2abc251838085f3))) (q (q (w 0x2cc206841106ce 0x22bc329803e868b 0xfe59582c70cfa 0x18dc3678a7f1439) (w 0x19d4338881700ba 0xd1436385e50f96 0x29042e48aaf0946 0xd2c10b8367007e)) (q (w 0x2ec059840d0822 0x28643e54345848a 0x3e45208aaf00b2 0x2cc1a280d901ba) (w 0xd2c1228367015e 0x9121a2c40d0822 0x76a1e5c3670e2e 0x18d425386cf111e)))) (q (q (q (w 0x120c5a684570c66 0x1dd430786c5087e 0x2abc3ea8aad0ba6 0xfc1e582a3054a) (w 0x91410b874f06ce 0x1034208876f0696 0xe5c557887e83b7 0xd140ed80dd01b6)) (q (w 0x5243a78411081a 0xd9c122868f0e2a 0x1a2a0edc2f90696 0x1a4421283cf0786) (w 0xd9c3c5803f0f2e 0x914059834b042e 0xdfc4c081a08797 0x1ac077870b0546))) (q (q (w 0x36407c81a3033e 0x5243a780af0796 0xd9c122868f0e2a 0x1f3c3c5419f8ede) (w 0x2e3c45141a1842e 0x19ac0b580f90f2e 0xd9c1c2881901de 0x2d7c1c1444786fa)) (q (w 0x18a43cb88211146 0x36c22382310c42 0x76c0cf81a101b2 0x16b43bf82f90ede) (w 0x1c540a482990f06 0x12c1b380350d1e 0xd612282170e9e 0xe720cfc2af1691))))) (q (q (q (q (w 0x27441c2838307c6 0x18d440987e1111e 0x85c1b3823f0c5e 0x76e53686f68343) (w 0x18bc3658a7f0a0d 0xabc40d85d90876 0x286437082e90956 0xac45c842998d8e)) (q (w 0x6ca158ca410bae 0xc9217cc20b040a 0x1bfc1c088eb079e 0x18d431b87e1111e) (w 0x1e2a192c3670c5e 0x1fac14643e393ae 0x20b2223c351028a 0x67e10d819f0a52))) (q (q (w 0xd9c3c58af90cf1 0x22e4173820c8947 0x12c2b7824506ce 0x1e0c27b87751636) (w 0x1c9c3a7804b06ce 0x2a3a106c7150ed6 0x17426782e78402 0x1bfc44082e30a4a)) (q (w 0x1e445ac86530c7e 0x18cc3cd86370fc2 0x9e4174823f0c5e 0x17941068419082e) (w 0x29042e486870d8e 0xcec1548217007e 0x1c541fe8157086a 0xd9c05980b90176)))) (q (q (q (w 0xd43a7804b048a 0x85c0c4403f8ed6 0x9141b3803f0313 0xfa41fc8638807f) (w 0x22642288b82841b 0x1abc36987830efe 0x19545a188850c6e 0x37416d86570c9a)) (q (w 0x55c15484350676 0x2e405d871507fa 0x1c9c3a780af0166 0xfc0c4839701b2) (w 0x12c12283670ed6 0x2dc43bf403f806a 0x158c3a785710486 0xd402584130f06))) (q (q (w 0xb2c4574243848a 0x90c2ef44cf830a 0x25b40c34243848a 0x1dfc4e287750f7a) (w 0x18dc35782990f06 0xabc1c086750cd6 0x1d3c3638a1905d2 0x37406d82b1042e)) (q (w 0x1e0c2b18243072e 0xfc2098411081a 0x1d3c025824506ce 0x18dc4fe403f806a) (w 0x61e3c1878b0d02 0x2bba121c245007e 0x19cc1f185cf02da 0x7543ba82170896)))))) (q (q (q (q (q (w 0xaa412187cd09ee 0xfc393874f06ce 0x12c1fe80bb0166 0x1dac12280b90e2a) (w 0x61e0c382448487 0x90e01f82430945 0x72612280b90391 0x1e0c0e488850efd)) (q (w 0x2bc01f80350e9e 0x2e438a804b07fa 0x9143b5824301b2 0x3643938b428533) (w 0x1c5414c82af82ae 0x1dac02582450172 0x177c12242438486 0x262a121c2430533))) (q (q (w 0x152c36c42b18402 0x2ec27284cf0eea 0x85c3a783670166 0x178459f86190462) (w 0x1a04138827304ee 0x61c10b878b07c6 0xfc01a804b048a 0xaa407780f8830f)) (q (w 0x112e1398b1681df 0x52405780d901dd 0xa6412280b90e2a 0xfe01f8243030e) (w 0x1c52077c3fd0865 0x12c01a80b91716 0x6820c3c76b048a 0x2bf20d0c41704f2)))) (q (q (q (w 0x1f3459b84c50502 0x32421a87c90b02 0x90e034856307fa 0xec41c1832307b9) (w 0x18a43cb8821073a 0xa6638a89d10c42 0x1d3c1b38b630486 0x1e0c10b876b0e4e)) (q (w 0x1d3c2b781a102a2 0x1f321eec76b0ede 0x5444e0829907fa 0xf7410b81a10f06) (w 0x15bc1228367030e 0xfc01a87270e9e 0x24f20c3c76b0096 0x6865ad8b7506b2))) (q (q (w 0x22143c180f30efd 0x2e438a83fd055e 0x1dac06c874f015e 0x9140258035007e) (w 0x158c54940f3830e 0x1064588878305b2 0xec41c18aaf0782 0xa8c11886291042)) (q (w 0x36c0a880f31426 0x61c06c821701ba 0x1c9c3a7824506ce 0x12c01f876f006a) (w 0x90c38a40f38ed6 0x1e0c4e8815116c6 0xf8c34082790bc2 0x85c39380d90f16))))) (q (q (q (q (w 0x5445a08714830f 0x9e42f0878313a2 0x1c9c3c583e30d02 0x159c1034243842e) (w 0x12f40d08b750a46 0x7220d0c7270916 0x284a0e4c0f30e9e 0x120c0b5845b0546)) (q (w 0x165c3ba8891087e 0x1dbc3a783670533 0xa62157c245042e 0xd9c0d0877f0392) (w 0x36c06e82170e9e 0x1dac0c3824302a2 0x91401f876f01e6 0x27420e4c04b006a))) (q (q (w 0xff438a80b914e2 0x73c16c42438782 0x1e0c2b187fb0b02 0x54412181a10392) (w 0xd9c0798217030e 0x1dbc01a8727048a 0x3ce3b5804b007e 0x169429b84fb170d)) (q (w 0x131444482810b46 0x158c39385810b0a 0x241c5988b76830f 0x1dfa0d0c56309de) (w 0x2d8c0bc81a1068a 0xfc431c81490e9e 0xfc3b78187080a 0x104c3c1868f0e2a)))) (q (q (q (w 0x91407980350096 0x131c3fa41a186ce 0x270431288890366 0x6844dd83828393) (w 0x5240c383c10392 0x1e0c10b868f0e2a 0x12c12283670826 0xfc3b780350e4e)) (q (w 0x1e643fb41a181e6 0x9e410b897d0aaa 0xa660a48a0e8487 0x3641b3868f0e2a) (w 0x1dfc223870b00d6 0x2db406e80db0486 0x1d3c01a803f0ede 0x91407981a10096))) (q (q (w 0x90c3bf82af04f2 0x1dbc01a874f0096 0x36c06e81a1007e 0x90e079824516da) (w 0x97c444820709e5 0x160c1038a28855f 0x81e24584bd055e 0x1ac5b680d90531)) (q (w 0x81c3bf84470e16 0x1c9c01a803f0ede 0xfc431c82790342 0x1c540258243080a) (w 0x3cc12283670d1e 0xe0c4c986748533 0x36c12183c10532 0x1d3c5b6827901ba))))))) (q (q (q (q (q (q (w 0x9140798217007e 0xf2c40e424386ce 0x72410380d90efe 0xf0420283f10c72) (w 0x5241218783030e 0xd9c0d0868f0e2a 0x1c9c3a7804b048a 0x3cc01f876f006a)) (q (w 0x7600e8234806b 0x175201fc2490069 0x194c23a404b89aa 0xd9c33c867d0fc2) (w 0x155447040f38552 0x61e3f087910456 0x1ac453484d3150d 0xd9c21d82a9030e))) (q (q (w 0xaa40c341a18a8a 0x37426741878876 0x13e419c888c8393 0x12840f989be840f) (w 0x28643498aca8457 0xb1c52b8a410fc2 0xd2c5c080f310f6 0xe0a121c2a906ce)) (q (w 0x8aa14cc3670fc6 0x298c0c7422b840e 0xb663678a58855f 0x116a045c08b0365) (w 0x11ea1a2c457162a 0x130c0d9405180a2 0xf2e13f81b28763 0x253c39287690986)))) (q (q (q (w 0xf8e104871087bb 0x14cc29a8a3d120d 0x10d624485b7097a 0x164c2c782750935) (w 0x126e13f8b2088eb 0x2134269818108f1 0x21ec4718595057e 0x19ac31b87970f6e)) (q (w 0x128e13c84130cea 0x130e24285b705e1 0x154a267c13d1539 0x2c7a279c489086a) (w 0xf0418d85850aca 0x128c06e88b914ae 0x20541ee874516da 0x1cb438c873b0b6e))) (q (q (w 0xd9c347870d0552 0x2a64192884c87bb 0x9e45b680dd1482 0x2ec059874511ee) (w 0x222450981d513ba 0xe54230854707ba 0xaa439687190e76 0xd9c347870d042e)) (q (w 0x19e443d874483ab 0xd9c16281870342 0x1ce424281d48343 0x10da0eac5b70342) (w 0x193c16d81510676 0x27ac39c82c5030e 0xd9c15481d50e6a 0x1cda0c3c72b0b6e))))) (q (q (q (q (w 0x92c2db818709e6 0x75645489ac830f 0xaba115c22b134d 0x291c36a4325800a) (w 0xd9c15484de87bb 0x218434987e10696 0x86440544a38d2a 0x13d40d0873889bf)) (q (w 0xfc42638b1f0e6e 0x2224524847d129e 0x2a1c3ef81f31242 0x158c2a288010e1a) (w 0x1c6439f87450696 0x11f618583048343 0x2a1a263c25104d1 0x1cda1d9c8310766))) (q (q (w 0x6261b389ef0312 0x158c0d087350766 0x16021d9c7450a8a 0x2e2c386447d88fa) (w 0x68439a83b30172 0x6cc26585888343 0xaec1a243b39112 0x2742279c007068b)) (q (w 0xc9c48044f7842e 0x172193c2c1067e 0x17a40cf85e10e0a 0x28643c5803d0cea) (w 0x3cc3668385116a 0xd9c15484a3064e 0xa641e1834b0826 0x67e4f7873681e7)))) (q (q (q (w 0x1cec0c485970e71 0x6260d0873f0e5a 0x1cec39a8243033d 0x1c345c5873f0e5a) (w 0x2e2c39a419f8172 0x1c340cf873910ca 0x68439f81890172 0x3645b6418986ce)) (q (w 0x1cd43a28b2f0456 0x67e43287370e72 0x1cb439d836701e6 0x1cd42d58745069e) (w 0x3ce39f81890b72 0xd3c0798243033d 0x1cb439f87450e6a 0x6242dc85ab0e76))) (q (q (w 0x3ce0c3872b06ce 0x237a0c3c4d709b1 0x238c11841898192 0x18fc32087b71026) (w 0x1fb4118419f8512 0x8ae10b82790343 0x24ba121c0310625 0x16d453942998b5e)) (q (w 0xc9e14b869e8627 0x1db2051c21f0145 0x34046421f87be 0x81e27a8206811b) (w 0xb221a7c497159d 0x12640c342c9852a 0x7c60a481f0830f 0x872000c0011699)))))) (q (q (q (q (q (w 0x2459b421d84fa 0x28e1b780a284fb 0x2d52046c2ef0119 0x52c13e40c18182) (w 0x3ce12380f284fb 0x16142c485670761 0x92407943b19112 0xec64de83b081e7)) (q (w 0x3cc3bc80350e81 0x3ce56484ba806b 0x2482251c1030269 0x219c27784f105ea) (w 0xa3225dc5ab0a8a 0xa360a2835111fe 0x3e226bc2811711 0x2de444644d980ca))) (q (q (w 0x10cc459820c89e3 0x25344b644f982a2 0x1f6a271c27909c6 0x7ec19544fb8a8a) (w 0x69c54f450383fe 0x148e06c89fc834f 0x2c0411a816f0c55 0x14c62dc85528a5b)) (q (w 0x2c7a29ac3550861 0x203a2b0c3ed07fe 0xe4a2b8c0c706ea 0x15fe15c88f10066) (w 0x160e2b1863d0f5d 0x161603980d5024d 0x18e22c4c0890271 0x6ca2c6c3ed07fe)))) (q (q (q (w 0x7fc56f41e983d2 0x9f6033827c8b1f 0x163e145858f0521 0x2c122c9c3070579) (w 0x31c479459780c2 0x8d40db82908b9b 0x17660ff822a8bab 0xcbc1b18a910579)) (q (w 0x19643d645df860e 0x1796201880f0726 0xbd400880150535 0xe622f4c2b90566) (w 0x234214ac295052e 0xa5e201856506e6 0x18ae2dc89ef0cb5 0x27f43d486311069))) (q (q (w 0x18aa318c41304f2 0x132c0d9462b8986 0x18f627a8aa08997 0xc1c1858a170721) (w 0x17242f780be8ca3 0x17be00d85c99442 0x48a32cc36f1579 0x2a4421841238296)) (q (w 0x1c0a334c38d06e6 0x21404b46738402 0x15941b983be812f 0x157c1278b6b01f6) (w 0x1c2c0d480850136 0x7dc10081ff0c1a 0x226414481d702be 0x204c3ee879b0c82))))) (q (q (q (q (w 0xfd423089b30c42 0x85c01d877f0ef2 0x3d43a8878304f2 0x2bc06280d101ee) (w 0x3e40d18a6482bf 0xe5414f816502a2 0x1f620b2c53f0a6e 0x18c3ec41a380d2)) (q (w 0x1b741ba81a302ca 0x57e3a3824b02be 0x59606280d116c1 0x1d4433482e70e15) (w 0xfd40a887830efe 0x59436e837501b2 0x1dac3a3815f01ca 0x5961fa843282bf))) (q (q (w 0x57c0d1c1510b76 0x93e195893882bf 0x28ca0afc15f0ed5 0x284429e82e7857a) (w 0x3d424084391212 0x14c41fa85b901a2 0x157e26185470c56 0x157c306c2490e69)) (q (w 0xd43ad815f82be 0x18ac12487308c57 0x572315c03502be 0xdcc2a146698042) (w 0x59c0b482f50cfb 0x5a626384cc82cf 0x29240b382ef0975 0x258c2b185830fbe)))) (q (q (q (w 0x2c7a0b3c54513ba 0x59c1f68963139a 0x13362778aa08977 0x154a342c27f044d) (w 0x150c34284bb091a 0xa842a282f5053e 0x542b1800b0022 0x258c0b383ed099a)) (q (w 0x158c1408a4882cf 0x23ec4b5838a8543 0x12ee29985370b02 0x1ebc18283110725) (w 0x23ec17343058ac6 0x9c459a42e787ea 0x154c31e848e8623 0x8da266c5450492))) (q (q (w 0x25f4404872f0a76 0xb9a11bc489097a 0xfd423e8a110a7a 0xfd422a86dc85cf) (w 0xbd617a829e88ab 0xf2e4e689bd0795 0x16060d58209004d 0xd0c31ec3d70855)) (q (w 0x1a1e04480268d0b 0x9e04c81cd004d 0x12a04cc2090365 0x112a025c52b0a4e) (w 0x826148828b03fe 0xf92295c3490c79 0x28fc4ea43e59536 0x245c214463d8806)))))))))) (q (q (q (w 0x1602345c7b70f2e 0xcf42144581810e 0x1a7e01185c88d1f 0x2bb2353c5d30411) (w 0x29a43b946b181b6 0x126457d46b98932 0x78436046c7892e 0x1ae453489190ada)) (q (w 0x139c1b78a6e8adb 0xb8400f805d0bce 0x2884162884b05b6 0xb8629586a6803f) (w 0x115a1d8c5ad0761 0xa84522452b952a 0xdcc46942a18b5e 0x1394358896e8d73))) (q (q (w 0x1b06139844b0c2e 0x135435787b71589 0x69e10c81a68d9b 0x228236dc0a10b91) (w 0x1d14386814304f2 0x2292370c73511ee 0xe5437047118286 0x14dc25d8a030782)) (w 0x12ee3a084fb0aa6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1396277519539953683),(1,767548818697306953360269688836),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981902380337037398),(14,1387137823630499845),(15,108211479905693036934987792),(19,515044718533180521813973803150),(23,98967322140813),(26,16979255381),(31,92915846799445),(34,1612345298024325127),(35,14429528199),(36,9076843046387410083975),(37,572019281996005463),(38,981889184855023751),(39,126457663250575),(40,74357498236005667501695111),(43,9445818456959310471328),(55,15385147562957692182545),(63,572025878663102551),(64,108313439240333),(69,837764099563708551),(70,113810192171143),(71,7600779218981177393286),(75,7674566190327542120583),(76,8892168410377017901201),(81,1932092070642745363),(84,12081062043),(85,116010960257179),(94,26296571781038489540403204),(96,120957017759891),(107,954862087519248519),(111,15976758422209103831069),(119,1153060607928565917),(120,9187550532977523703905),(121,311994441502579288907440308268),(145,76472675441733133644497041),(157,8043636202331213807758),(174,1315106069726666756),(175,76776124638478873618284631),(176,218259904036963),(177,108312969494662),(178,1153060607929000096),(179,77380661434361470149894324),(180,5172640921855542095617425226956956),(184,936835043887792261),(191,810742502202318980),(195,279808000370424893023302664236),(196,8117414157133615865989),(198,4612068869479248314397),(199,74357498236005667501834374),(200,126455515512999),(201,126455515504774),(204,1400666216913584157),(205,8117553768722064375948),(207,4685896367175616561172),(208,279252317310943252),(209,139104395993301),(211,93090977756411202919088134),(212,1769972931565568044),(216,34155954870293305429254226),(217,102266259734690),(223,1080961229026295973),(225,8892267485169968095374),(226,9445818464106941382829),(228,463918595878305799),(229,70126147164355531113824388),(234,34156213174254881670037540),(237,14130777971496369930290),(239,4612194980717128228946),(241,86321998774414),(244,860289795288826018),(246,16711860310),(247,1589821251701473300),(248,8117297061893835505812),(257,2271773491464582780496249394085892),(259,1076487318427402390),(260,1819630178902294560),(262,1139547060267884750),(265,208915733127260),(270,572017632392921147),(271,562996686088282132),(272,9408654724793481052317),(273,7748447747163028619411),(274,1144019320726470803),(275,102266662445202),(277,69822545526804),(278,169328347742228),(283,77380587629366377950445736),(284,572025878663061589),(289,108313439338637),(290,52),(295,277332120402588641210264829996),(298,8043501077849718276238),(299,13429788191944442740780),(301,851279847053607069),(302,1139514621721690274),(305,9408979020803177095330),(309,1135011022027194523),(310,138551150149788),(311,210015244755038),(318,626464157034187868781952508037),(323,169878707634208),(326,508960090381336593),(329,32039855016569794759639046),(330,188022797295683),(331,139102919499933),(332,9408979023553701355727),(333,887298196832829572),(334,896305396087570564),(335,950348591616016516),(336,9408979012007419863202),(343,609138741206458775317888958598),(344,1657386792527863825),(349,116561924366468),(350,125358017388676),(356,262474421489161483201370275844),(359,14430101639),(361,126458200178887),(362,1720444885033295959),(363,126457663250566),(364,1914091971422199856),(368,58492522465415955934092620724577763357),(371,77380587588826834210037969),(372,15053020595190753755202),(376,140754200363239),(377,1153060609002791125),(378,65894242622850078675615876),(380,837766848812695697),(386,633902378470248623924932419732),(392,140754602025023),(393,140203907621009),(396,138554573168781),(398,1657386792527716423),(399,180326282944580),(400,1612345298024800335),(402,609138741206458775317888958597),(403,32039670540121858879045636),(405,1842030525603495980),(406,89162190343223924555874370),(418,5132024103121443089840328007811204),(423,279807395833728110513388732462),(445,981902380739747986),(465,14430027926),(468,37783433377477284535599152),(472,9408979020803512483997),(473,633901772789696058665725083805),(477,118208238616711),(478,436899746758918176),(485,9445881516149313994914),(494,24763678768),(497,8892267488468502978696),(498,2515281262251981731506388558430236),(516,76170591758968490735272132),(526,3800484194429753286741),(527,311994441502547770308997775426),(538,76473745681695617137934504),(542,136903627808918),(544,15436906723),(547,508960090515554321),(549,222108462866476),(552,13208440776058035019863),(554,77380587629359780612186260),(563,1612356293946564646),(564,13209264933140576059430),(566,77380661420849021463355526),(567,9408961004756541432034),(568,8560320698774472663204),(569,7858979576872180686865),(570,7748194942240954539450896461873196),(572,1071984270166769830),(574,77380587633869427754893521),(589,140200551743650),(591,1135039063399170220),(592,1144046262788145326),(593,986392782737481878),(594,1144052860663316666),(603,13429734148748914294828),(604,13429788193594314162220),(605,633901773232521520119522066519),(609,139104932995303),(611,860291444757594268),(613,9335119967121145446562),(614,77380661434361470082908367),(615,21476401313),(616,1013430876330582176),(619,1148555360443424943),(620,720658413684662405),(623,2150158270771006118239079124811820),(625,572013783833526319),(626,1823994134176776196),(627,1769950938648330244),(628,1751958533056086060),(632,1144011622869811342),(633,5132024103121443089840328007811219),(635,169330495365149),(636,1153060609472733409),(637,140204713124072),(638,1080995317645164718),(639,15237560078127449128986),(641,1842034377115516977),(642,945901042652929931547968520241),(652,14352044320389790793794),(653,175928370511901),(654,5111711970865893116038532394287244),(656,77380661380308928101482672),(657,170434436784181),(661,71335183677958597782306964),(662,762603104460553606615871422470),(664,1139547611433074913),(666,1013430876330262673),(687,1139547610426384597),(688,1139532216055480488),(693,140204243271867),(694,487322567291523635773375323645597236953154),(696,139102516387987),(699,940872212773703600151911235604),(701,4612172462718655832146),(703,8560320698775479427205),(704,72845455396146612939227281),(705,1153061709319733421),(706,66498779238544706290983045),(708,932349587208978577),(710,1139547059999383758),(711,14906410433264648798240),(713,125358352932996),(715,7305671852795540676743),(720,77380661420849022000005282),(722,140754603065534),(723,131401304367238),(736,562996688168853533),(740,3099179116718851145732),(741,8855513642148115513498),(742,8117526762517664342163),(743,1787965337157812228),(744,563000536660877332),(745,14942340130748496445506),(746,11807303344999421444116),(747,1842008532686258180),(748,572019278640160788),(749,1878069770264682516),(750,3579082725450534387744),(751,72543961905605138991079621),(752,3547445),(753,4686035998007800537158),(754,77380587588826833404272788),(756,1031444175731146949),(757,3481873),(758,92368775725188),(759,3099179116718851170310),(760,3252501),(761,3318037),(762,3350805),(763,119989023840511190087385094),(764,3318043),(765,2629917),(766,227796987340456418969676578828),(767,3514653),(768,3547421),(771,3252517),(773,3350821),(774,16711942240),(775,3252519),(777,981901280825409620),(778,1134987379439861884),(779,1783483730447679532),(780,1819512527466643500),(781,120960709206164),(782,4612194980717128286240),(783,1603340847884836932),(785,29319919505397767626555414),(786,1148520720055378070),(789,9372085527155850346583),(790,118211795779732),(792,572010484828905494),(795,3547447),(796,136354073264332),(797,238054401359922),(798,5132068672287477158941551637012628),(804,3547457),(805,1153054010859290831),(808,77380587498746594251612308),(809,3481929),(810,3514697),(812,188022797295635),(813,77380587588826834210037908),(814,14610298737421724516418),(815,117109263868038),(816,1657393389933207569),(817,119998505593084561080893444),(818,8117526758669507674244),(819,77078356133923176916361426),(820,1315106069726666765),(822,562996686222671901),(823,16913473660),(825,92368641335345),(827,77380144830940816776732848),(829,3449175),(830,9224480046622621474994),(831,16510542034),(833,119688268305299409180672066),(834,1585320400316006429),(835,515045625780947561594479673489),(837,1022644862607760090003017424928),(838,210015244501051),(839,1585320401457242144),(844,21476155454),(845,7047444454062500708488),(847,3099219652963989602310),(848,1477242806694608904),(850,720662262109593742),(851,792315781208162599688567537696),(852,3481957),(855,3383655),(856,1787976885251268612),(857,3449191),(858,3481959),(859,945894393560868001294238400574),(860,1148538865957118109),(864,421967749342211455522458737093282501902340),(865,3579082725450399875080),(867,202326246514768),(870,15237582624166085582910),(871,3481969),(872,1878047778421514260),(875,1477219165248200709),(876,1153061709319946430),(877,3099179117818564100100),(878,1139534415078768788),(879,1720444883154198590),(880,9371954913420002951260),(881,13577312605488041033805),(883,1031445275242299525),(884,139102919516317),(889,3137905),(890,61147003104704680988997221355635703874),(896,10804756496),(898,11363649242107861958661),(899,4612235505416387600413),(900,15237506057473788264470),(904,3578947602616963858461),(909,1062977070777794597),(910,4685909893919564873760),(911,170430141284371),(912,1531277205727518788),(913,12987079838376621506589),(914,1148557009375518910),(916,77380661434356521609388238),(919,76473745654667421699965096),(926,32039855025580842439712786),(932,631424986976148929154229993622),(933,34897276695312468453238693811207806528288683573292),(934,9076834030390989144198),(936,136349240836228),(937,12987016787981905797152),(940,77077913146324988097437841),(944,3579091732649654616072),(945,14093884498193834369118),(957,1860043277261791270),(962,1540287703718486098),(963,12618036870511105556559),(964,1720444885033271358),(966,6383316631413488566420),(967,15237582618667923464254),(968,3416421),(969,34156213174253781957345348),(970,140202162667718),(971,3383639),(973,3383607),(974,3416445),(975,4612172460519632535584),(976,1711437685778686053),(977,14093884496544566927422),(978,140754603065555),(979,208915598762076),(982,9445872506202152935572),(984,12544348973408069525524),(985,140202162667670),(986,17114521810),(987,3383679),(988,3137917),(989,1121523316177813670),(991,3416349),(992,2892061),(993,120960574963893),(995,3121473),(1000,208915598639163),(1001,4685981958111478079520),(1003,1482920),(1005,1148557009912512744),(1007,140204713124030),(1008,3416405),(1010,29319919527919614859722784),(1011,3514721),(1012,436900847075852320),(1014,20737146928),(1015,1116979029653635204),(1016,3121509),(1017,1474612),(1019,210015244730462),(1020,4685968442362444513312),(1022,2629943),(1023,1277980),(1025,92368976642100),(1026,38387564232374426289029168),(1027,136349441753140),(1029,262470492037476332793191841836),(1030,86321596006535),(1032,135254628819142),(1033,3416373),(1034,9445872508949925167261),(1039,29319845709414273399390228),(1040,3514709),(1041,1013396237888684168),(1042,17047691390),(1043,136353871487108),(1044,1139531666702352538),(1045,1153060607928959181),(1047,1148557008301629628),(1048,17181712592),(1049,9150670551779823460556),(1051,572025878327214118),(1052,10134519894),(1053,85838345315523856779345932),(1054,34088417542176),(1055,4612172453919945277469),(1056,169882936098908),(1057,1711437685778554909),(1058,176475173437460),(1059,307042983687519092713074475052),(1060,135254360367254),(1062,170432825540646),(1063,27649359904),(1064,69822344118304),(1065,563017030140674077),(1066,238718271262818324),(1067,4612235508163019161636),(1068,169330361147412),(1069,2271904730338006202848682145497134),(1070,572025877991956559),(1071,1531279404348096532),(1072,3449161),(1073,572024229194088480),(1075,1153061709319946478),(1076,4686022485557972975654),(1077,1148557009711145198),(1078,1148557009375387838),(1079,623994323909329235074583462020),(1080,4686035998008270110749),(1081,4612235510914549547037),(1082,4612235510914415722528),(1083,20669964324),(1084,1603349094557589540),(1086,2793801),(1091,170428463489062),(1092,1139514621251829917),(1093,38387896215219308503482400),(1094,1144009973602369678),(1095,3514711),(1098,1761478),(1099,1148557008704381135),(1100,170432825565222),(1101,9335160511064878760114),(1102,13577312605487772336145),(1103,23689936928),(1104,436900847075967008),(1106,279252317310844960),(1107,279252317310812180),(1109,1148555905367113890),(1110,176480005865580),(1112,4686036006804967145525),(1113,1153054010859184288),(1115,1531279404817883156),(1116,1531279404817883218),(1118,15385147574503101579341),(1119,9445746390018416705693),(1120,1612345298225651719),(1122,563012082002665504),(1123,1878069770264944708),(1124,3023201),(1125,34156139337732942207516704),(1126,34155881083315910609518624),(1130,29319587432472643843104788),(1131,34155733486841473364394004),(1132,37783101282035265012547652),(1138,12544222866021097775172),(1139,1153045214363123869),(1140,4169419077552741957661),(1142,117661570228358),(1143,69827377725472),(1144,8560320698775009263749),(1146,1927609366165757972),(1147,1144031964371361887),(1148,1711436586065731685),(1149,120960574963845),(1150,594278926303732229409510375560),(1153,7674566190327676371077),(1154,7674732831760427630725),(1157,594278926303732231058777817224),(1158,9445881518900173889726),(1159,1067447680156934276),(1160,62870636617056572025143429),(1161,855780147206471825),(1162,1711436586065502237),(1164,1612345298226176038),(1166,9076870068535266418886),(1167,77380661402831871288901794),(1169,14021128846213328445508),(1170,14429634631),(1171,14020966716625668907040),(1172,77078319285482021289984190),(1173,1720444884026376251),(1174,76170591758968490734878868),(1176,9445881522748665594029),(1177,8892262985418631422092),(1178,1148557009375428796),(1179,2271899778577775274351287710793772),(1181,2150098843603384418180325745795078),(1183,623994625845600194305648066696),(1184,4686035998008270356512),(1185,1026940575633998021),(1186,8412697199442405212308),(1187,9445881518900374765730),(1188,563017030878871584),(1189,122408425186410819356295234),(1191,1148557009912430780),(1192,1032519071120181582840877195332),(1193,12987070831177568526368),(1194,1585335794821480477),(1196,126035128889805808591347780),(1197,34088216297494),(1198,29319919527918515347783700),(1199,77380661420849021933371598),(1200,1040449722295435396),(1201,9445881522748665798861),(1202,6493974569610130817159),(1203,140204444623080),(1204,1603350193599430733),(1206,170431214927919),(1207,1396172512689307655),(1208,7674638256168252850309),(1209,131407076188294),(1210,1585320401456857105),(1211,14647178701573504253956),(1212,11275526276),(1213,1139534415078654100),(1214,9445872513900143747292),(1217,756690505009897493),(1218,29319919527919614859411478),(1219,31133418946815949248544800),(1220,4612122919274464043040),(1223,136903627292819),(1224,92369111359625),(1225,1072086299601879153838980743174),(1226,14093884491596093440062),(1227,34156213124709237045723168),(1228,37782510954696409709019158),(1229,92369514045574),(1232,75264745719256542029209685),(1233,1121526065091354820),(1234,1540287703718486038),(1235,1121527164602982497),(1237,57128128270896396512624776),(1239,29319919527921814218211350),(1240,9224493560170953719986),(1241,20669964308),(1242,17181712604),(1243,572025879736639541),(1244,139104932864213),(1246,140754603090095),(1249,123709823778961),(1250,1153061709118578919),(1251,17114521813),(1252,72844237712862870622011528),(1254,1153061708514320574),(1255,140203907621072),(1256,1387155418031472669),(1257,1040449725517054102),(1258,9335178530960543547549),(1260,238047824592916),(1261,140752589652125),(1262,1148557009711145135),(1263,1153045213557817489),(1264,1148550411231920335),(1265,1148557009912258735),(1266,1139528917520588948),(1267,117112082899092),(1268,34088216166422),(1269,140754200436967),(1270,210015244730478),(1271,140754200355045),(1272,140204444549345),(1273,135254360342663),(1274,136903627808903),(1275,1080994217999245484),(1276,1121528813937500375),(1277,71637304344289428509073540),(1278,170432825565206),(1280,169334790332466),(1281,139102516822173),(1282,139102651064477),(1283,16846086279),(1284,1878068121400131637),(1285,140752589652176),(1286,120960574455955),(1290,1153061706366836926),(1292,123314344747336099095494722),(1293,123709018448029),(1294,202317723713553),(1295,135254628819079),(1296,67),(1297,38387453493361538668937248),(1298,118211795460189),(1299,72845344589573134576918664),(1301,1148557009375387823),(1302,135254628819094),(1303,1148557009375502556),(1306,1148557009039925461),(1307,572025878662783014),(1308,9408911461862038323398),(1309,71335183677961894102401192),(1312,15089819494550180372486),(1313,1878069770600489028),(1316,77380587633858430155210914),(1317,140202431144134),(1318,136349979156614),(1319,15385147558008279416877),(1320,131957436235919),(1321,1603336999258464292),(1322,8892344050210917433480),(1324,1657386792662081584),(1325,1013431426018943123),(1326,77078097870491797090189462),(1327,4686036005155699957847),(1328,193520556802065),(1332,1612349146651205719),(1333,1130524467044843668),(1338,1139534415213011092),(1339,311992929976338370547801489474),(1340,1540287703248683030),(1341,1148538315932745878),(1342,170430141087763),(1343,110628150043578852197384245),(1345,140204511649967),(1346,114861087508182335874703396),(1349,1657386790648406055),(1355,1139547611097530583),(1356,30830043577577798159613956),(1358,21476401184),(1359,762601289780493551067883257862),(1360,140204713124078),(1361,262470492037476332790507159556),(1363,562997787881807901),(1364,8744747577974843482260),(1366,119687567288493311217205314),(1368,1148550411634647206),(1369,262470492369526738817313333252),(1370,14093884498193834369086),(1371,1477237308465479748),(1372,1062977070778040357),(1373,15385134050510213890067),(1375,981894132925939847),(1377,1139534415213011077),(1382,1531274456680013892),(1384,210015244632123),(1385,14647106653327127003140),(1386,208915598770235),(1387,175929444253741),(1388,14905478176593219559468),(1389,12986944723789992796192),(1390,32040297616812779986280454),(1392,15385147574503235821645),(1393,990909025943101573),(1394,1031445275242373253),(1395,86321596080263),(1397,1585335794821341216),(1399,1783483730783223852),(1401,1148557009711014078),(1402,1711436586065633325),(1410,7305658333200229924999),(1412,1148550411634647238),(1415,1531274456545771597),(1417,1085497268072390852),(1420,1135026966690889852),(1423,119860593524904),(1425,59243416400319521383055493),(1426,14020912673430140526628),(1427,6491133674458315069748234611212294),(1428,56830784582208637834622853012277739524),(1429,188022327492615),(1430,1603338098971279396),(1431,11275608092),(1436,6494042131851214160008),(1437,1747451633954234372),(1439,1387164214124494893),(1445,1324114369768120326),(1449,14093884496544566591535),(1457,16644235396),(1458,1117016417478754461),(1461,1117016417277452433),(1470,3023169),(1471,202864056467488),(1474,4612194980716792684626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc39f804b0e89 0x16dc1ca87350e72 0x12ee25d87410b56 0x124424785b702cd) (w 0x76c36f41678976 0xc6c55941db86da 0x187c58f816f054e 0x1cec25384c1089a)) (q (w 0x100c37042a78876 0x1eb2226c3950782 0x76c153844d1402 0x18c43c786210d46) (w 0x1cdc3a2843b04f2 0xe5439a873911ee 0xbcc3958a21042e 0x12ec248848f0b6e))) (q (q (w 0x104c025416782ce 0xfd41738a0a83b7 0xa9c2dc8740854f 0x59e3eb81670346) (w 0x92a179c279113d 0x130c3a0444d8452 0x5a436c449182ce 0x12442c18305019a)) (q (w 0x59c3a08547048e 0x5a4266856082d3 0x17920b4c7410922 0x5a43a24305819a) (w 0x50c179842882d3 0x1cfc386834b05e7 0x5a42098491060a 0x9e43a241698e6a)))) (q (q (q (w 0x1a74324828b060b 0xe5447b81430852 0x4ea25dc73f0696 0x7cc0fa863101b2) (w 0x97c444855101e2 0x14fc1b98b2f0c7a 0x33450185710a7a 0x1cac3a284bb0e1a)) (q (w 0x91c2d581670e32 0x1d040b484910e6a 0x4ec2af81668277 0x7d6153813a82d3) (w 0x7d409d816909f1 0xac024866483eb 0xae3e1853f0a6e 0x3940c785df0861))) (q (q (w 0xdcc0a8802b01f2 0x1f0c4bd85370a7e 0x1c9c1fa816701a6 0x5a40fa85bb092a) (w 0x7d42d7815f0276 0xae0b3813b0842 0x37454c816f045d 0x1784443871f047e)) (q (w 0x2562024c2170c6e 0xd2c36340d38552 0x12144b3413b8eee 0x59e1b883a082bf) (w 0xe0a0fac4ed1239 0x924395425f90b2 0xf342e442a7848e 0x28842e7865d0d06))))) (q (q (q (q (w 0x1edc3788504879b 0x8c411586210bc2 0x2ae2248c557042e 0x129c39b88a5087e) (w 0x84c2b988f9021e 0x10c54c410f8aae 0x1edc4fe889916a6 0x43c37886e50c6e)) (q (w 0x1ce424880b1016a 0x1d1439f85571162 0x1c3439a85b30b7a 0x15441248a210e86) (w 0x1cd2087c2a7042e 0x10f224ac30513e2 0x1254087443d81ce 0x12da087c5510492))) (q (q (w 0xf6430e44958602 0x12ee2d78728896f 0x26d2260cb7d0a15 0x6644fe44cd87d2) (w 0x7cc1414199842e 0x14163c8861e8507 0x184a2afc2a90c3d 0x165200bc017006a)) (q (w 0x1ae22e4c41509b6 0xb3451c45df87de 0x112c4ad45e589ea 0x18f62a68af28c3b) (w 0x15658480551561 0x199614e829f0741 0x95a35cc5bd13d5 0x1b8a35fc32b0d7e)))) (q (q (q (w 0x120422d43498692 0x72e24481ca88b7 0x4c363c2490bd9 0x2a62004c00f0012) (w 0x3e02180a10046 0x286a004c0090e4d 0xd6c218401386b6 0xe4c1e085788db3)) (q (w 0xb6a36fc2a30892 0xa190c3210586 0x1b8610b80b30176 0x153419b833914b9) (w 0x2cc2fb46e38272 0x23c19b81328bef 0xcbc16b408f8746 0x1ca65bf8a588e2f))) (q (q (w 0xe4a0f7c1ef0849 0xc24219472b87ee 0x1db61f384328ed3 0x2414f829d074d) (w 0xa742a48750853b 0x15d214ec3951072 0x85c4f447738792 0xf14208880a8eef)) (q (w 0x16cc4ed478b87aa 0x1b1e36387508f33 0x19f23d4c1510119 0x21f455b467d8ad2) (w 0x13323d5c3670702 0x8dc0b447ad8b5e 0x1ebe3ce8b2482d3 0x1ef634e86930bc2)))))) (q (q (q (q (q (w 0x1e2a3d7c8130f5d 0x10ac21481d904e6 0x19623c5c2910516 0x196a196c001065a) (w 0xb340fa445588aa 0x274199809483eb 0x196e0b588768667 0x188a3e2c1fd0895)) (q (w 0x15e2311c411067a 0x6ac25047c98de2 0x146028818e8f97 0x1f3620083ef0015) (w 0x15e23e7c3f300ad 0x52406047d58962 0x48413581268183 0x1f5e09f829084d7))) (q (q (w 0xe3222dc43f08b5 0xae459147d987de 0x1cae066872a8fbb 0x37e34e80df0d25) (w 0xf3413783290b21 0x8c05880430f6e 0x229c4f483e10c7e 0x2144477828b114a)) (q (w 0xf8613c8557042e 0x14823c6c78d02fd 0x104c4a045218b6a 0x1fae06480f88fc7) (w 0x2720c7c8ed031d 0x1e74491402d805a 0x2c3c40547f58f22 0x1edc3d1892b0a4e)))) (q (q (q (w 0x7ec34986910fc2 0x1c744cb842b03fe 0xd2c26a8a23082a 0x3b407586648e3b) (w 0x1acc234466592c2 0x1ac455644698c6e 0x151448680f08f47 0x1bfc23486f881e3)) (q (w 0x40408f44698b22 0x29605283a48ff7 0xee44b080a70a85 0x153c1b880a5071a) (w 0x153c0fa40a7887e 0x12fe25f8b1283eb 0x1c05348018bd2 0x202650f82d6800f))) (q (q (w 0x39c516480f9496 0x172e2e585a8902f 0xea23cac7a50f29 0xcbc3ca43a98952) (w 0x152440b47958662 0x1abc3db86b68f4b 0x61c23246b789aa 0x116022896e830f)) (q (w 0x13bc232c54d10d5 0x206615288e4902f 0x25a0fac47f03e9 0x734041409780be) (w 0x73616889d28107 0x13843c28ad30cb9 0x344571447f8826 0x12a428286ca9037))))) (q (q (q (q (w 0x33441145058cc2 0x208e2a783a4903b 0x66a416c0ed0399 0x15a44af419b87de) (w 0x20e62d68962906b 0x168c52481f310cd 0x21662d6884b8ac6 0xc5e18683170861)) (q (w 0x12a428387f50d95 0x1a2e209868a90cb 0x7a612881c103d1 0x21ca2b6c4610ad9) (w 0x230423f486b8286 0x1e141cf82ad06da 0x19ec3598969089e 0x104c37b86f90f22))) (q (q (w 0x21ce52f82c50876 0xdb423f82ad0dad 0x29a41cf89690086 0xb1443989190f0a) (w 0x19ec37b87910826 0x10ec37c86b310c2 0x11fe1bb889a855b 0x4233dc3ff0b0d)) (q (w 0x1cca33ec4f50cfa 0x87a359c731006a 0x115a10fc66d0172 0xd9c0c646d78bd2) (w 0x1e043368714831b 0x1d92336c75b0e8e 0x116a37cc75b006a 0x10fc2f486d713f6)))) (q (q (q (w 0xfcc58f47478902 0xbec405487387ce 0xa44145857903b2 0x212217dc9270fa2) (w 0x2d2c12048498a9a 0xb3444a487b847e 0xa240dd857290fb 0xf9c1f9863890ff)) (q (w 0x2206080813687cf 0x19420c4c1550311 0x16b449846518612 0x11562dc84549107) (w 0xeca442c9b71161 0x125c35f43b3880a 0x35606a87dc892f 0x93a332c54f0cc9))) (q (q (w 0xb04311424f8932 0xa5614a86628583 0xb82311ca210dc1 0x1e9c17d42e18286) (w 0x1ebc253871a85f7 0x1e74151837f0af2 0x9ac0e381268cc7 0x2aa4135402f805e)) (q (w 0x15a44e246bf8632 0x79c23b46e18b6a 0x79e2a5853b1156 0x3fc38dc00b0d8d) (w 0xebc2ba47a78206 0xd0c56d43af8ab2 0x293c22588a08fbb 0x9405e84e5042e))))))) (q (q (q (q (q (q (w 0x37406d87e10702 0x254c4ae89850d26 0xe205ec3d106ce 0xc1c1358127038e) (w 0xfdc3cc43818612 0x22461f589da8f33 0x27ca449c5af0865 0x31c506489b8a9a)) (q (w 0x228e24489f8818f 0x1d323b4c769086d 0x14f429982eb140e 0x22ae44489d49153) (w 0x7760ee81e508d5 0x10da0f2c1490945 0x1df401f446b8f2a 0xe9c31d86fe807f))) (q (q (w 0x14bc293836513da 0x134c4f6463b84f2 0xfac1df447788ee 0xd3c283477d8206) (w 0x14e0298138869f 0x172a360c96d0d81 0x3c22e5c5690206 0x168a078c5b109d6)) (q (w 0x1e1c2b648af8ad2 0x1d0a458c7970d5e 0x38c30a403f807e 0xdac149461581d2) (w 0xda61c4838306d2 0x38e07183790f65 0xe2442f8303064d 0x8043eb43038552)))) (q (q (q (w 0xe0e15a8392864f 0x22fa04cc20f0131 0xf7c477420f829a 0x11b62a8846c8f67) (w 0x101e17582ef080d 0x18fc32387e70d15 0x12de0a184b68d17 0xef60a183d90779)) (q (w 0x146a45ac3d11599 0x1a4c3ee48bb84f2 0xb0c2ee48bd917a 0xdb43f242c3867a) (w 0x1abc2b6436d881a 0x2bd43f8861e8bbb 0x104c1568475096a 0x158c2e342ad8aae))) (q (q (w 0x12d606484d888eb 0x10aa45fc14512e9 0x124a17dc3d905f6 0x115e22b845d02f2) (w 0xcb2249c27709d1 0x1ac42eb836f14f2 0x175e0a182fa865b 0x1faa460c1d1121d)) (q (w 0x39c332824b00d2 0x20d617788348fd7 0xd82027c337009d 0x26c04a830d011a) (w 0x8c2186c08500be 0xa1e05c8217050e 0x20aa19bc54b115d 0x1ac125482b8b76))))) (q (q (q (q (w 0x9dc577424b81f2 0x181c2f980bf0e3e 0x17ce011815d0c12 0x182640581fb126d) (w 0x1b7456180c50d8d 0xfcc1c148c386e2 0x1d9c01f875c87e7 0x2614293888a8ecf)) (q (w 0x1534516488b8826 0x21061ef8840919f 0x1c3a468c21b1575 0x127a387c3d107b2) (w 0x10fc22d84590566 0x732469c17f0902 0xa220e6c2d100a2 0x6ac51d42d1915a))) (q (q (w 0x130414848ad8942 0x109e3de84268983 0x2a3dec5b90999 0x14a42b948db856e) (w 0x237e1ad843891bb 0x8c2470c36703bd 0xd6c58f48dd91ba 0x2396253894e91c7)) (q (w 0x12a43c8879d1509 0xfec1f5800a91d7 0x83e1ac820e91df 0x23ce27682cd08f1) (w 0xfa43dc0d910f5 0x21ba47fc0350f62 0xbea0e5c2bb0396 0x93440542fb875e)))) (q (q (q (w 0x12d402f829e849b 0x2244d543af81f2 0xdc41c5486f84d6 0x2c3e683829203) (w 0x374163839e8707 0x12a42578608858f 0xe7e0ff85790fa2 0x27a445380230d61)) (q (w 0x182610b8a21114a 0x75e14481d70091 0x1b940c087b708ed 0x11de2ab8213106e) (w 0x3743e6c02309c9 0x8bc1188b3f0896 0x1784443824114fa 0x241e10b8a210c6e))) (q (q (w 0x188a484c5f71559 0x226411986238086 0x9e431b85e113fa 0x188c4fe4233842e) (w 0x28dc10986f10c6e 0x188c11e490d84f2 0x18dc311c217047e 0x245e06f842a921f)) (q (w 0x10940f7890f0d39 0x9dc07941ef8552 0x9e441240f384f2 0x246e27a85a49233) (w 0x24761938b7d0cc1 0x544490c769163d 0x9c42d983371236 0xcde12489190e6a)))))) (q (q (q (q (q (w 0x13655f804d0f75 0x4e400284b50b4d 0x1fd23ddc0e70cca 0x1c4a48cc4a90552) (w 0x1c32389c75513a2 0x1904409873113a2 0x3d43398455051e 0x85c09e815b02ae)) (q (w 0x19cc4ef892081eb 0x16e405c822b0f7a 0xfd41738438851f 0xa3c07787fe85cf) (w 0x3d417385b90e62 0x27bc26188250e7e 0x5a077c5b9054e 0x2c0088015053a))) (q (q (w 0x16e442583f907ea 0x3bc3d688970a8e 0x216c1da84fe81df 0x1cfa07ac329049e) (w 0x93e124860d0d72 0x11640878157005d 0x1cdc21f848113de 0x15d43d084a70782)) (q (w 0x19bc12385570ae6 0x8bc5a9800e805f 0x17843db89fd1132 0xbc37886e50c6e) (w 0x1fcc10b8491015e 0x28842308557048e 0x1834077866f049e 0x3e1248009066e)))) (q (q (q (w 0x21cc47789830e61 0xeec4ef84330bda 0x8c439980af01c6 0x7ec09e85e10092) (w 0xb444a486f10ce6 0x12a410b8a2111f2 0x7ec021893a805f 0x221c11f822f0462)) (q (w 0x18dc2f0828915ae 0x38e10b8a210c92 0x1c0a087c15b0865 0x15e41e0810f0cc2) (w 0x156c07186d50de2 0x1cec39b84a9005e 0x91c3f989ef08c2 0x93c00788250b66))) (q (q (w 0xcdc00480ef0cde 0xa6a007c60d0492 0x240447d80c5105a 0x89a017c3710c36) (w 0x2c1a240e3835a 0x734052829a81df 0xdc4480861b0afe 0x120421f82490a8e)) (q (w 0x43e1b987d8814b 0x12a43fa86df11d5 0x53c04b415b8f3a 0x93e1248736812f) (w 0xa3e1b385c1054d 0x170c46980e30cf9 0xaec12385530a22 0x9242a3845b08b2))))) (q (q (q (q (w 0x269c240843f0842 0xb52071c00d001e 0x8bc41286210f6e 0x1fcc0e5867d042e) (w 0x151c0d6817b044e 0x120421f856f0492 0x5ac006800f134e 0x5fe123817e8397)) (q (w 0x15bc12480e30396 0x5fe124817e81c7 0x26c4252859d0099 0x5ec11386d706f6) (w 0x10fc0bf81ad0992 0x3400789a70902 0x116a026c2ed05d6 0xabc071804d08e2))) (q (q (w 0x10fc2b782490a8e 0xc9400789a70902 0x151c21f8481134e 0x92439b800f0492) (w 0x1164409865a809b 0x142c14884a70c82 0x1cca071c6730696 0x2092026c249009a)) (q (w 0x3c138827901e2 0x238400740f1890a 0x1f220bdc04d03da 0x8c438685e107b2) (w 0x2b720bfc0af019a 0x8f437880dd15aa 0x1e2c1428049047e 0x1b2c28781ff03f6)))) (q (q (q (w 0x56c320862f0d26 0x5ec398817f0696 0x288423084a90e76 0x7b4026800f0492) (w 0x56e12387f3042e 0x1cfa0bdc8790ae5 0x75a0adc24902b6 0xb5451b86ff0c92)) (q (w 0x57c412417f9442 0x3c230817f035b 0xa9c07881ed009a 0x12a439b404d82b6) (w 0x5fe004866482b7 0x12d438641cb809a 0x3c0a1813d0492 0x92407381cb0e06))) (q (q (w 0x75e0078145009a 0x7b607384b50cc9 0x1c4a11ec2490e7d 0x130432084a91026) (w 0x524339834b0522 0x4543864285829e 0x3e405788f50bfe 0x169c38780fb00ca)) (q (w 0xa1409c87bb026a 0x154423784d30b36 0x39c00782490012 0x14fc4e38005042e) (w 0xbc2142c04d0f6a 0x1fcc2a3828508da 0xe8c3da853d000a 0x38a142c04d01ce)))))))) (q (q (q (q (q (q (q (w 0x3e4313814f0d9e 0x5ac0198029045e 0x269c46d84d308b6 0xe8c16682850902) (w 0x3c12487b50a7e 0x85c02680e70f4a 0x56c4a440298fe6 0x170c13c855713de)) (q (w 0x8f40e58029104a 0x15bc1248421048e 0x1c32014c1d7001e 0x134004870303da) (w 0xa2c0a2813d0a36 0x92401480f1001e 0x56e0af802881c7 0x2cfc17b81e101e9))) (q (q (w 0x204c58f87890b22 0x190447987a50f6e 0x38c0c0873b0c7e 0x56c4128557146e) (w 0x118412387f3042e 0x13400782491442 0xa407884850a02 0xf4436b873081c7)) (q (w 0x27bc3d284770a22 0x1cdc479843f134e 0x1fcc10b8a370302 0x3c1248547048e) (w 0x38c0148485009a 0x19ba014c029035a 0xa4127848109f6 0xd40158754809b)))) (q (q (q (w 0x23da078c75f01c7 0x53c33987f9112a 0x209413c8207027a 0x144269800f009a) (w 0x120419a8547087e 0x13b439f82490e6e 0x21f43af40518492 0x1444d3877101c6)) (q (w 0x14600780290492 0xdc42be83150811 0x108405285e90dae 0x120421f8009001e) (w 0x130c45640a593de 0x184c3ae84c501c7 0xa41248247014a 0x120421f8051009a))) (q (q (w 0x296007824f134e 0x92401486b30ecd 0x3d4123874681eb 0x2940c780050022) (w 0x10fc02882490a8e 0x38a052c24f0902 0x38e240843f048e 0x91c51d872f0f95)) (q (w 0x5c26289a3061e 0x13401482490ece 0x269c240843f00a2 0x2941be800f049e) (w 0x3d626280e2802f 0x12fc15b861512c1 0x108412480f50b86 0x269c02680290012))))) (q (q (q (q (w 0x2c6207ac9ef001e 0x5c12380f501de 0x10fc24080a506fa 0xa41248051049e) (w 0x1dc407887a5002f 0x26c2028c0290492 0x12841b981af044e 0xbbc2618565068a)) (q (w 0x1d0c240843f05da 0x269c0268029048e 0x63c002800d001e 0xbbc028843f0902) (w 0x362a38249002e 0x6bc01784f3044d 0x38c23f84a10afa 0x13400485470986))) (q (q (w 0x10fc00b82ed05de 0x91c124800f134e 0x14400689ef0902 0x58c05382ba814b) (w 0x144422c89a3006e 0x27bc0e680a50b86 0x12044d3800d06ee 0x5c1768051087e)) (q (w 0x10841248547009a 0x19ba006c009001e 0xaa439840178052 0xde2d5884a8053) (w 0x13600b84c30479 0x2a2c42f836b1531 0x2264311816f0086 0x288413c823313fa)))) (q (q (q (w 0x22244a840518c6e 0x1b4c028882513c6 0x195c32786550fc2 0xd2c398802905c6) (w 0x924004800f08c2 0x1640268395001a 0x52412380f90fe6 0x21ea028c01701ce)) (q (w 0x13941d386370c22 0xafc02080b70d3a 0x10ac297836506d6 0x23a4466881f0d86) (w 0x1c34014814307a6 0x151c230834b0e62 0x13400682491442 0x250a028c00f00a2))) (q (q (w 0xbc4f283ed10fa 0x110c00480510c5a 0x2352017c017001a 0x32433240518286) (w 0xa41a580510e1a 0x3400482490e62 0x3c026802f015e 0x31441686c6801f)) (q (w 0x3c1b880d1009b 0xac399400f805e 0x92400786b30886 0x4da006c017001a) (w 0x882007c0870502 0x5e007811f00f2 0x222a017c00b05e9 0x4438d405184f2)))))) (q (q (q (q (q (w 0xfec52d83eb014b 0x2de0ac88de814f 0x193c19f831d05b5 0x1cc1b140e38d96) (w 0x3be00287a70242 0x219a078c4db1445 0x4401740f589ea 0x10341e389ae8023)) (q (w 0x56e3248a9c805f 0x178435486f102f5 0x102a0afc22f0c4e 0xbac217843702ae) (w 0xfdc063416385de 0xde407583a482f7 0x85c13c88a681d7 0x12b40b681d4831f))) (q (q (w 0x1bfc56841ad83fe 0x17dc31186170c6e 0x1cd44f887448397 0x7561398492839b) (w 0x13a40c280a1034d 0x1e6c4b68887047e 0x18140ea82890c7e 0x8bc118802302ba)) (q (w 0xc4414440a1842e 0x204c36786410a1a 0x152440841a78c4e 0xaa40d380a083af) (w 0x126c3d58201036a 0xd5450a873f0e06 0xf0419d8b1f06a6 0x1cb44ed88310ed2)))) (q (q (q (w 0x22440ab87190e76 0x2c7a0d3c00d0e72 0x1da40f0c43706a6 0x69c3a288850e7e) (w 0x1ce401a866f1122 0x1cfa0d3c157001a 0x16cc2de8745110a 0x19bc0068739034e)) (q (w 0x19ba0d3c245006a 0x1c340f6c035051e 0xfec05b4207834e 0x2de4ef88e7163e) (w 0x1092110c2630fe5 0x24b2113c3410822 0x10ca11ec53d0ad2 0x93e21b835310e6))) (q (q (w 0x98e2c285cd0bd9 0x2da142c7b30e19 0xfe402b40b782b2 0x20aa02bc8b3163e) (w 0x205c58f828f86b2 0xa764b686168537 0x91e12388850fe5 0x2cbc05783bb05ad)) (q (w 0xe8c122821f0ba2 0xf44175800d01ce 0x197a157c7430e62 0xabc1b889e713ea) (w 0xade1e2836c855f 0x932166c4110d1d 0x76420684110372 0xa444aa883b022a))))) (q (q (q (q (w 0x190434985ff0516 0x4561ec85db11ea 0x31c0dcc80d0bd9 0x1c3406684010706) (w 0xbac39d872d022a 0x6e2126c2ed05ee 0xdd417682eb0706 0x261a0dcc0af13ce)) (q (w 0x175a168c5cf155a 0x1e5c324879d0d22 0xe7420886810cf2 0xb2c01e82b70fca) (w 0x1c341ec80b105a2 0x6c4f383650372 0x1cb402c824d015e 0x3439c82f70e76))) (q (q (w 0x173c10b81c88037 0x1cec39687e5155a 0x21aa01ec00d0e72 0xf41648559081a) (w 0x1cec1ec80b1016a 0x193201ec00d0e72 0x236415682df1162 0xb1439b82b70876)) (q (w 0x10041c982a30566 0x279c1b2803d0e1a 0xbdc39d872d015e 0xf600d800d0e72) (w 0x1d8432684110bb9 0x2364156834d05be 0x1cdc38182b70876 0xa8c159805f058a)))) (q (q (q (w 0xe0c06383930bda 0x93438680cd0802 0x1cb400d803d022a 0xbb417b82eb0e76) (w 0x6e399800d0e72 0x279c0638979075d 0x1c0c06684010706 0x4f40a181450e1a)) (q (w 0x1d0c38c82450036 0x6e15782ed05d6 0x1cdc52184890cc5 0x6c420e86790e7e) (w 0x7242fb8aad0f0a 0x1ce439d872d042e 0x17441b382f7001a 0x1d0c157873307a2))) (q (q (w 0xe200dc01b0e62 0x6c122403d82fa 0x2f40e489088037 0x87c2e88367042e) (w 0x3439c873b0e5a 0xbec4aa405987a2 0x1fcc065870d0286 0x1a4c37787870ba2)) (q (w 0x1f8441086490f2e 0xf4447f86750cd6 0x1ce43a1872d06ce 0x462063c0af001a) (w 0x1a4c2ff842b05fa 0x50c08a85db11ea 0x200c066870d07b2 0x1cec39680c70e62))))))) (q (q (q (q (q (q (w 0x197a063c0af0e86 0x456398837113e6 0x5f638681430509 0x233c0dcc2cf163d) (w 0x17b4074817d0e8a 0x1fcc06780cb0186 0x152408a83d10ba2 0x6c3a180c70e66)) (q (w 0x290c34940c3815e 0x31e3a182a50fba 0x39c4c783af0749 0x50c0a2870d0e06) (w 0x32e2a48719027a 0x4e2067c14f09b1 0x156449b4115953a 0x2cbc19388750f3e))) (q (q (w 0x1e7445c8927022a 0x1a7434986490fc2 0x33c381834d14c2 0xb3c1b2804f0bda) (w 0x263c18d83a5112a 0x1cb43d280e7163e 0xf442a4800d0e76 0x30c06580c70e86)) (q (w 0x2c7a063c7310036 0x203a08ac9cd115e 0x10f4063417d85de 0x9363f18744818f) (w 0x88a142c9890fc9 0x2342111c0ff12f2 0x202c0ae855b0876 0x2fc10d822f036e)))) (q (q (q (w 0x86e17485f50c16 0x1cb410d802310ed 0x86e00687390e76 0x7642ea84df0461) (w 0x86a156c28b0522 0xa2c14882ad03ba 0x193432485e10d5e 0xa8c16d86570c9e)) (q (w 0x1cc41ec83c10726 0x3439c82c507a2 0x1cec1ea872d078a 0x18220eec73f0696) (w 0x16c427785a504e2 0x2c7c18d865d03ba 0xf1439d872d0bbe 0x1c341e8873107aa))) (q (q (w 0x1e3c42741dd87b2 0x7743a288f7060a 0x914399800d0e72 0x1d0c06180c70036) (w 0x86e28e809483bb 0x2c7c40d803110dd 0xe4c08785ed04c6 0x1c0c11480c115ce)) (q (w 0x77409e8145048a 0xf441ec87310e1a 0x1d0c061801b0782 0x206c018821a83bb) (w 0xe4c13182290bda 0x2b9c09e82450182 0x51438181430e1a 0x264404a421b8186))))) (q (q (q (q (w 0x1e408e81c103c6 0x15541d48736823b 0x6fc39f85a901aa 0x24fc19d833103ee) (w 0x1940b8812d012a 0x47c07f85ed019e 0x10840d58079023a 0x86c0a1870d15ce)) (q (w 0x1fc3a285450112 0x4f4061874303ba 0x31c39981450e06 0x1bac4308ab6819f) (w 0xcec1c785750546 0x135c0b8853d0aaa 0x22042c481b312f2 0x1d142a280cf0936))) (q (q (w 0x77439c871900fe 0x1d0c06387330112 0x4f406181430e1a 0x1fe00681450e06) (w 0x1e4582832f012d 0x1d14140849b0322 0x25e402f81390472 0x4f400687190bda)) (q (w 0x1c0c04481430e1a 0xf439b4097828a 0x9ac3d588e10546 0xcec1ab81c10e7e) (w 0x1cc0c48171012a 0x101c060809700ca 0x1ce4044807f0e62 0x31c3998421001a)))) (q (q (q (w 0x4f40ee87430186 0x51438181430e1a 0x4dc0f48094807b 0x22bc2d885ca80ff) (w 0x94411c87450a8a 0x1c3400687190366 0x22bc28a85ca812f 0x25b410140cf8b52)) (q (w 0x9c4144839f0392 0x23dc2948545019e 0x1e1c21287d10aea 0x18bc33c86930dde) (w 0x22d446388210c82 0xe404e82a30676 0x25c0da81c70382 0x96c3f985d10166))) (q (q (w 0x47c1dc807f010e 0x6403280730242 0x1ce438c873b0e5a 0x40c1d68703001a) (w 0x25e39983670e1a 0x10742bd84b31559 0x73c15d845d0e6e 0x126c2fb8079023e)) (q (w 0x150411281c90ba2 0x2b43f9878d042a 0x21c1db85ed0446 0x79409981f1010a) (w 0x1cc41b3809712f2 0x1ce438c873b0e5a 0x514381813d001a 0x50c3868b1f0206)))))) (q (q (q (q (q (w 0xf458f810f0e66 0x6c3a181430e1a 0xf60ee80c70186 0x206453c80250f45) (w 0x1f843cb88b50f62 0x961b386930d22 0x1fcc2d08261002d 0x1c0c39f80590b62)) (q (w 0x10ac53087dd0696 0x26840868b2f0e32 0x1ce416285e30e8a 0x1d142b48025001a) (w 0x1cb416285e30fca 0x40c00687390e76 0x1ccc087873106ce 0x1d6428f4017963e))) (q (q (w 0x16419d87030fe6 0x22f4012842b14c2 0x126c2aa8aa9017a 0x13bc2d889cd0b3e) (w 0x1ce438c873b0e5a 0x4345978367001a 0x9421540598a8a 0x1cec39680bd0696)) (q (w 0x16439f800d0e72 0x23dc4a04025821a 0xdf420380250e8a 0xf400b87330842) (w 0x6c06180c703ba 0xb1414240258e86 0x17ca02cc00d0e72 0x1ebc2bc89270966)))) (q (q (q (w 0x192431b879d0bb6 0x25e215869d0d26 0x2b6122873b0686 0x231439f85b11399) (w 0x174c30482710896 0x23dc056840d155a 0x1ccc39d872d00b2 0x9408682450636)) (q (w 0x30c063801b002e 0x5e01e81dd0e86 0x156c304879b0539 0x214c0da863f0a52) (w 0x454138849b0a36 0x1c6439d85450b62 0x914126800d0e72 0x9638687330e7e))) (q (q (w 0x23dc3b187b91085 0x149c0d840598e8a 0x3439c879d0aea 0x2b43498954815b) (w 0x77401e80250e66 0x31c00b870d0036 0x2c44bb40ad8e86 0x3641208617016a)) (q (w 0x1d2410b82731366 0x23142808421047a 0x1ce438680590a8a 0x764138862f001a) (w 0xe7c37885e10516 0x1cec0568411081a 0x19cc399814f0e5a 0x5c01286410522))))) (q (q (q (q (w 0x30c06381dd007a 0x2ab202cc7430036 0x12a4257815d0c0e 0x176c3d78579016a) (w 0x87c39880590f3a 0x1cec39688c5015a 0x5c012870d0e66 0x6c06381dd007a)) (q (w 0x2c7a00bc2450e86 0x229a00dca2d0026 0x9642981430a52 0x161a01ec0d107e5) (w 0x14f41d7808103a2 0x304501872b024e 0x1661fa8151019a 0x9a2040c1770fe5))) (q (q (w 0x8a413640ad8452 0x30e13287f2817b 0x1fca054c2290151 0x1f0c3f940cf84ba) (w 0x35e11480d681ab 0x131a081c2290869 0x8a4315410f8452 0x476114866c822b)) (q (w 0x1afa08fc2290701 0x8a43f541218452 0x4b6114824a824f 0x1d5a0aec35d0139) (w 0x2c8a0b8c75b001a 0x11d42d241778192 0x15da0c4c54b0b52 0x6220c8c61f0fe2)))) (q (q (q (w 0xac400f41b189ea 0x6c43ba8ab70602 0x1de4353851b04e2 0x1e5c3bf834b0e9e) (w 0x50c160802f0d5e 0x1924348858d0ed6 0x1b3c34a88610d3a 0x1dfc1a5842b0d2e)) (q (w 0xf040a180510f06 0x43c50a401f8ed6 0x10bc2c184c50c72 0x16bc4178a350f5a) (w 0x43e06886e680a3 0x6c6409879d11b9 0x49a01fc035007d 0x1f8412f4127801a))) (q (q (w 0x39c1d541c19026 0x11a435a8466839f 0x9e444c84d50c66 0xf4448685d083a3) (w 0x7560ea8b3a83b3 0x2ec2f0890f10ee 0x796124876483bb 0x1ca20f4c2790e39)) (q (w 0x290a101c201028a 0x8561e885d10cc6 0x461ba83730021 0x204c08980210469) (w 0x5c3a040218f7e 0x1f7a10dc7350227 0x88e3a08143153a 0x1ce411187d30e89))))))))) (q (q (q (q (q (q (q (q (w 0x88e3a08143001a 0x896381833b1385 0x47e03d8065023d 0x8a6272868d0c31) (w 0x91211ec43d0e81 0x1d040068739110a 0x1d042de89b48483 0x21cc1a988308497)) (q (w 0x90439f85bd0496 0x16cc4da42418e82 0x92e3a082410e8a 0x190415388130141) (w 0x126c38187d7036a 0x28541aa86730886 0x93c21b873f091e 0x1c34125887302a2))) (q (q (w 0x1d140e685b30f32 0x1cb438c873b0482 0x1d04210800d0e72 0x2844dc866e8143) (w 0x16cc3a240a18e82 0xe3c2298440839b 0x2ac054865f0a86 0x158c0068133011a)) (q (w 0x151442585610672 0x13ec55085ab0e32 0x5c3ef827f048a 0x2363a080a10e6a) (w 0x53c38186731139 0x36432286cf011a 0x43412287770a36 0x134c3ef82710286)))) (q (q (q (w 0x212c2b084ef0e7e 0x2a842d587190a8a 0x1d040508735002e 0x154c244802a811b) (w 0x76c39f42418b6e 0x1bfc32482228497 0x1ccc0068739132a 0x8f447b8745002e)) (q (w 0x23418280a10e6a 0x5b411442238e82 0x63c38887b7016a 0x36c06e84e30c7e) (w 0x1ddc10b87370a36 0x1cfc12082a70206 0x1d1447b83050446 0x1cb439d8143011a))) (q (q (w 0x3439c823d0e66 0x1d040508735002e 0xde2a28036811b 0x1d1400681db0e71) (w 0x2343868403006e 0x1ccc3a08719002e 0x40e0508735047a 0x1ccc08181690e7d)) (q (w 0x2343868403047a 0x1d040508735002e 0x40c2db824a8207 0x1c3420180370e8a) (w 0x28439a8017011a 0x1d0400687390e32 0x264a046c23d0e66 0x1bfc0c286370e3e))))) (q (q (q (q (w 0xc1410b826f10d2 0x1c5c0eb40a1854e 0x6c2188b1f01da 0x15240ac85350026) (w 0x287439987410e06 0x1b3c26a84610096 0x1c341e887350df6 0x1bdc3ce821307be)) (q (w 0x4e04687310ec6 0x13542c583050b29 0xa9c0ee89b28037 0x1cc401f84430e76) (w 0x192456b85e1011a 0x162c00d86ff060a 0x8da009c0130e82 0x284399401b8b6e))) (q (q (w 0x5c2ab87351146 0x110c396801b0e86 0x1d04009873f0b16 0x228c06387348027) (w 0x1d0401b80168143 0x4c3a28719006f 0x16bc2a6884a818f 0x257c4548b1e81db)) (q (w 0x228c41a842f0f2a 0x11843a081038a9a 0x5a62d9874082b3 0x1cd4009874502b2) (w 0x81c3a04013818e 0x1ccc0acc08d0e62 0x31c39a801303bb 0x31e00687408027)))) (q (q (q (w 0x266a009c0130e72 0x50c38687a50372 0x286417b81e90196 0x1cb439d832b092e) (w 0x5c2b7808d0e62 0x7fc1ee8a588373 0xe8a0dcc4d50372 0xafc294823f01b2)) (q (w 0x18dc3db86b713da 0x6e428386d50d92 0x13542c58741060a 0x32a0dcc34b0e72) (w 0x1f741c481e9815e 0x10540dc4207854a 0x152440481d68447 0x162c18286b683af))) (q (q (w 0x1c0c0a986d88453 0x2c7c11486c9143a 0x135418d832303ae 0x14d447142298e72) (w 0x106c0a983ad0862 0x6a43448735072a 0x143428387030376 0x10ca0a9c73b143a)) (q (w 0x2ad43a185b90d32 0x1b243db86d50c92 0x54a0d4c58b060a 0x8a40d48a1d044a) (w 0x110c11187350e82 0x31c39c84d50026 0x6ee34c843082a7 0xd6c1aa81d7163d)))))) (q (q (q (q (q (w 0x1d0450e87030376 0x1bfc37d86490d9e 0x9d439c84d51256 0x1bd41e782068377) (w 0x1bf43f086cf0fce 0x15bc56886f70df6 0x103c20a8741002e 0x1cb40dd87350696)) (q (w 0x1ce426a808d0e62 0x75e15f88948377 0x7ec52c86c90d6e 0x1ce4103c4d504f6) (w 0x2874112850c8447 0x13543a081a903f6 0x54c11187350e72 0x4c06384430376))) (q (q (w 0x6e00d80a08027 0x286152834305b5 0x4c39f801b0e81 0x6e2a4867e8027) (w 0x1c6400980370e89 0x31c2d98102806f 0xdc39a80130e8a 0x77439a40138e82)) (q (w 0x4c3598741002e 0x1b343724013811a 0xfc2ab8915060a 0x3439c808d0e62) (w 0x13c12a40378b16 0x19fc073889506f2 0xdc39985490f4a 0xfa01bc00d0e1a)))) (q (q (q (w 0x7b439940c7954e 0x40e04687311146 0x56458f846b0e65 0x15142d98769106a) (w 0x40c39f80370e8a 0x1d040a8800d0e1a 0x1ce4123873e806f 0x1d0c3a0800d1146)) (q (w 0x40e01b801307fa 0x23439881a70e81 0x2c7c0b4846a82a7 0x55c00983fb07d6) (w 0x54c39981030e8a 0x15bc0894037806e 0x1d02081c0370e6a 0x9c44364159854e))) (q (q (w 0x19041a5851b0e7e 0x2e406f81c10856 0x37e04687310286 0x78c08d80cb0899) (w 0x10ac381808901ce 0x46e1a583c114c2 0x7cc283888911c9 0x1d043ef8aa109a6)) (q (w 0xd2c08d86970d9e 0x101458f88170e7e 0x56406f870d07e2 0x1cd400983c10e32) (w 0xfc3998743006e 0x46e04687310206 0x135456882070371 0x1edc3a0800d0e72))))) (q (q (q (q (w 0x1cc401f87330d22 0x70437b4169811a 0x135410381b915a2 0x340658739015e) (w 0x5a4215803f0e66 0xfc42028b1f0636 0xf0422181030e86 0x234398834b0026)) (q (w 0x46c3a280370e6a 0x122454b40138e82 0x1ccc009873f0e82 0x1d0c0468731007e) (w 0x50c0c740138206 0x1cc438680b90197 0xdc39a8013011a 0x4e122811b0e8a))) (q (q (w 0x1eba01bc239007d 0xf442bc8a430892 0x22fc02e41038f3a 0x139c32e85e7063e) (w 0xb6c02080b30bee 0xd2c39086a1079e 0x2dc12381cc8083 0x14c43a185050e06)) (q (w 0x152439b808d0052 0x1404006848f0e72 0x1d2a02ec7410026 0x63c34986f70846) (w 0x1cb439d81cb0da2 0x1ce426a81ad072a 0x1cdc0468731001a 0xd9410e40b78026)))) (q (q (q (w 0x1054207801b1016 0x60c0c280b703de 0x1cb439d830503a2 0x1e4c25581ad072a) (w 0x234398874509aa 0xd2c00687390876 0x5c3ed80130e6e 0x123c0ac805d0e6a)) (q (w 0x14043a0800d0a92 0x4c39b808d0052 0x251c44488828037 0x16c400b854d1456) (w 0x1d0400d873f0e32 0x1ab41ca823280bb 0x3439c843b089e 0x23439880130e6e))) (q (q (w 0x1cdc046802902b2 0x1743a287410026 0x1bdc48786d0816f 0x138c274868d0dfe) (w 0x12e435d86bd1296 0x75c050411b842e 0x1cb439d83050236 0x15bc0468731072a)) (q (w 0x5a63a2800d0e72 0x206415f84630c75 0x290429640a18142 0x226402280a105d2) (w 0x1cb439d821712da 0x10ec2a4808d0e62 0x4c39b800d0e72 0x1abc41083210e42))))))) (q (q (q (q (q (q (w 0x1a8c35586370bc2 0x5b40b4855f0d5a 0x1cc401480b702b2 0x10ec00d8113011a) (w 0x3439c80130e6e 0x28602e87450e82 0xb943ee81e90605 0xc1410b811b008a)) (q (w 0x2cb40de815902de 0x1e4435786970abe 0x193432986370fc2 0x10ec05086570c9e) (w 0x15bc3a0800d0e72 0x1cec02e87450226 0xa41ca87310e5a 0x6c0098737011a))) (q (q (w 0x15e2668056808b 0x16f40a6820f03c1 0x1cd43d2801b0e7e 0x1cca00dc741008a) (w 0x1acc10d801b02a6 0xa9a00dc08d0036 0x1cc401f8741043e 0x11600d870d011a)) (q (w 0x1cc402ec0b9054d 0x28600d870d011a 0x2de1e9814311ad 0x1d0c1ef84a90321) (w 0x28405b87350a62 0x1cdc39f8029091e 0x1c3404687310026 0x11439985490036)))) (q (q (q (w 0x274205bc00d0e72 0xe1c29785271082 0xa9c089c8f51042 0x6c38687310e86) (w 0x4c39b808d0052 0x46c0a880568237 0xa9a08dc0b70b7a 0x16f402b813d031e)) (q (w 0x1d0c14d8745016e 0x234398811b07be 0x1e9405b801b0e1a 0x1cc402e80450e66) (w 0x15e00d870d011a 0x1c8c3a280df0441 0x157c52981bd108e 0x1f841a186a90d26))) (q (q (w 0x28445b881f0ce2 0xf4c0a1856f0586 0xa402b8735002e 0x234398872d0e32) (w 0x114399801b0e1a 0x1cdc00687390876 0x1d0405b85010026 0x5e4d287648027)) (q (w 0x9e43ba86cd109d 0x199a00dc783022a 0x10843bf801b0542 0xd3a00dc72707ea) (w 0x10c437d833b15a2 0x105c0c186b50d92 0x114426a86cd0832 0x9e43ba804b03a2))))) (q (q (q (q (w 0xb9c2d78783022a 0x68c3bf801b027a 0x1dbc1fa84211442 0x6e12281e50492) (w 0x4c00d82490df1 0xa61fa88928037 0x212c028853701a9 0xfd42d7802902ae)) (q (w 0x23042b285868053 0x2541ad8b6b0106 0xb4c2cb40458136 0x11340228115032e) (w 0x1ea402f80850052 0x1dac38583f50036 0x1c9c09e8143027e 0x201c5b180c50ea2))) (q (q (w 0x3440668715006a 0x1e0a028c3950df2 0xd440380af031e 0xa400d405780a2) (w 0x229a014c6f90e4e 0x85c422405d842e 0x28bc1e085fc80bf 0x1dfc1968071036e)) (q (w 0xb8455682e91016 0x8c431487e70d0a 0x9dc10b8411081a 0x17c148805d04e6) (w 0x1e5c3cd874f0ef2 0x5c11d877a80e3 0x1741ca879700e2 0x202c1e3836c802f)))) (q (q (q (w 0x1a442ea8685059a 0x9cc02f80170c42 0x1d3c162805d04ee 0x103421440178ef2) (w 0x18fc34882cd05c2 0x53c186405d8696 0x7dc100870b00bf 0x6f412b40718efe)) (q (w 0x1af43628a7f0982 0xb3421583c70ba6 0x204c3f3822d0d0a 0x1c414886410c8e) (w 0x1dfc1a5805d0f36 0x110c00b877500aa 0x2bc3bc874f0ade 0x34406287510076))) (q (q (w 0x33438a8035100e 0x1dac2c580510df2 0x5e1ca80570052 0x18e43ba83ad0ad9) (w 0x16b44e687251072 0xb3414880710a02 0x1abc3f386410d0a 0x9c431086291026)) (q (w 0x5c3b788a70462 0x15c2c580290ed6 0x2bc3a7821700a2 0x1c5406880c50ea2) (w 0x201c1ca86f9019a 0x11340614017806a 0x1ea407c805900c6 0x43c2f4829f16c6)))))) (q (q (q (q (q (w 0xfd41c987270036 0x5c36e837306ea 0xaa014c3950df2 0xebc3a8810f04fa) (w 0x1c9c1c6857115ce 0x1461ca86f90806 0x1c2a02ac0c10ea1 0x50c0a2871500a2)) (q (w 0x5c09e80290ed6 0x100c13e801280a3 0x2d8c00b83950df2 0x24144e4836080af) (w 0xe4417782ed0486 0x6bc0d580ab0216 0x176121839280b3 0x1940a781370d36))) (q (q (w 0x16404381ab16c6 0xe5407080170df2 0x53c0148b6300ca 0x160202cc08700ae) (w 0x16341ff801f06ae 0x3641ca86f900b2 0x15c38a814f0052 0xd5c0e1801280b3)) (q (w 0x1be42c6801f0112 0x7e0a78029072a 0x1dc12180110721 0x145c295407180ea) (w 0xac4be82b9097a 0x20e04c82110ace 0xd7400580111051 0x25404e89330256)))) (q (q (q (w 0x2241ab8970811b 0x1c6041808d00e2 0x1765b1807500b9 0x2042b586310f05) (w 0x20639381bf05f2 0x11f417c856b0b89 0x20401c82b90056 0x1be439385370a7a)) (q (w 0x1fa041c76b072a 0x159c4fb858704a6 0xae401582f90416 0x25419880830722) (w 0x1be439380891206 0xae032814f072a 0xd84481812b1051 0x53c1c882b50016))) (q (q (w 0x65423d84fc8017 0x1fe0df8081033a 0x112c32281ff05b1 0x15ac3bb84d30d4e) (w 0x171406781c7015a 0x27418586510cf6 0xe43bf872700fe 0x174c1ca86f9056a)) (q (w 0xbc3bc874f05ee 0x443b582c10e2a 0x2c29b853d0a7e 0x1c402e802b11da) (w 0x15c38a8059003e 0x1c9c0a780650052 0x36402880170df2 0x2e1ca80e516c6))))) (q (q (q (q (w 0x1d42008c54d128d 0x254009806700c2 0x2c3b2401783ee 0x15643b9400b81ce) (w 0x1e041e88170803f 0x10aa014c461001a 0x1dd2015c3510282 0xbe3b287830096)) (q (w 0x11141e681c902c1 0x15cc109801f0cba 0x1e745708a0910ee 0x85c1b385571026) (w 0xb72025c0b30176 0xa4c0a383470122 0x105c1cb86030cba 0x27f459587f70d62))) (q (q (w 0x19e437b828b0512 0x12c320862f0c9e 0x1c1c1b380bb0166 0x12e42e82390aae) (w 0xe142b9887f0929 0x190437886bb10be 0x204c2f085191042 0x12441e483db0c52)) (q (w 0x217402585d11366 0x44a025c3670aae 0x53c2c440518172 0xf0c1e7841e80af) (w 0x166101828d088e 0x4a02ec8b5007d 0x14940c3406380c6 0x1fe04287ee80e3)))) (q (q (q (w 0xe2040c0230db5 0x16d42174083860e 0x2460aa84b4811b 0x3d204cc2eb1001) (w 0x15340be40a18a96 0x19603281768157 0x24a2056c953007d 0x126407940b7801a)) (q (w 0x3600681888187 0x1872010c0b50041 0x92400940cf842e 0x37e246801281ab) (w 0x4a070c20b0025 0x122c00940e582e6 0x3d6241801281e7 0x4a085c4870025))) (q (q (w 0x81400941138422 0x1ae03580128237 0x4a034c0690025 0x184009406780ce) (w 0x4de0c5801280c3 0x4a0a0c1750025 0x694009414d82f2 0x384033809c8027)) (q (w 0x44c0ae415380ea 0x14f402781ce82b3 0x39c2a687490272 0x2114104415d8292) (w 0x5600a80a482c3 0x19742e986b1019d 0x15d42bc8559095e 0x10fc0a688f0814b)))))))) (q (q (q (q (q (q (w 0xae431640cf81ea 0x5c649286b682d3 0x9e4025c04b007d 0x40404586c682e7) (w 0x22e09a813901fe 0x4061ce83230735 0x520bac06112c9 0x28442583f907d2)) (q (w 0xda2050c0090a9a 0xd4c0b14177830a 0x153444d874c82c7 0x14840e281e682f3) (w 0xcd40bc417d89d6 0x59e1b881670b4a 0x22cc3b687cf0029 0x18c03486c68307))) (q (q (w 0x62628182e8830f 0x752020c37f0081 0x25cc1d0418b8046 0x168c2d2853d140e) (w 0x99c00841918a9a 0x128c00a4195902a 0xa8c52141978dc6 0x18f4267846a833b)) (q (w 0x520d2c5af0976 0x22400a41a7851e 0x197425785788353 0xd820d6c683003e) (w 0x27419981d30616 0x16bc05041b980f2 0x17941ac80148143 0x16d44e2853b02fa)))) (q (q (q (w 0x38404e417d8dc2 0x161a0ddc14b00f2 0xf543a941bd8996 0x460048010837f) (w 0x16d414c84cd034d 0x19c36341a78a9a 0x14c16b406180c2 0x1ec0ac4053809e)) (q (w 0x2124094816680cf 0x1ee2da81830a9a 0x4a6004810b02f9 0x344363407b80f6) (w 0x5560aa8a2682cf 0x26a0bec0f30ced 0x5560a581550352 0x27b20c1c06b0226))) (q (q (w 0x520d4c49d0932 0x44c513815506ae 0x4d407f818682ab 0x7160a6845e8387) (w 0x6f20e3c219114d 0x105407841bd9112 0x8d4224849681e3 0x7fc0fd85070da2)) (q (w 0x1bec40285e10d9e 0x172426d86ff0dee 0x6240cf41cb8696 0x108c1e783c30396) (w 0x21c5268122833f 0x240fb801702ea 0x68606081a1002f 0x1cc03c849b0115))))) (q (q (q (q (w 0x1f9c020408b8012 0x191c3f088610083 0x72e05d86410c86 0x22c00b81a10512) (w 0x1c2c38080e70182 0x4341e0839500b2 0x3543bc8783042e 0x6f40cb40179442)) (q (w 0x39c0ae8a830c4a 0x158c00b82710292 0x241e080d50f06 0x202c26e8728802f) (w 0x1bcc0d440598312 0x176402c413b8276 0x174c2c781cb038e 0xd2c1e783c301e2))) (q (q (w 0x1a344ec86fe80b3 0x3c62118217033e 0x18d43f086530081 0x188c05d862f0c66) (w 0xe54510805901e2 0x15bc00b813b04f2 0x5c06a877e802f 0x1060a58154802f)) (q (w 0x9e414587fd0c45 0x37c54b4059831e 0x3c61ca805881bf 0x1c2c03586e902a9) (w 0x3c409dc13d028a 0x18e2078c01701be 0x16b440b86e9032a 0x5c06f80f10f06)))) (q (q (q (w 0x3cc3b740178012 0xcf42708a2281bf 0x60c38540f1882a 0x21620aac33b069a) (w 0x1d6a0c1c0090a9a 0x3200bc017140a 0x35400b418989ea 0xe3405780ca802f)) (q (w 0x153441383a4832b 0x6543c1837111f6 0x6563ad83710e2a 0x652026c3710099) (w 0x5c1e0871507a6 0x271c3ad401781aa 0xf645128714832b 0x5c3c083d10eb6))) (q (q (w 0xa8c432876e802f 0x67e07a8458832f 0x18e200bc0d5002d 0x5c204cc1f50132) (w 0x5c613c879b0a46 0x18436380330371 0x48c092817501fe 0x38413381ab0296)) (q (w 0x52019c00900f2 0x1df2030c35506b6 0x4961bb8a2d0a66 0x9c405787ed1365) (w 0x49c38b80530776 0x1c2c1ac877f0402 0x13440928b6b002a 0x55c44a80e70862)))))) (q (q (q (q (q (w 0x1ac03340538012 0x1dac1e0805280cf 0x52092c01701aa 0x16ec14784cd0c96) (w 0x52e06c8198824f 0x2bc05c8a750eb5 0x7dc022870a8333 0xa2c1448a1d027a)) (q (w 0x13c26a863f0d92 0xe8c3ba827902e2 0x2b0c0748047105a 0x1dfc3ad83711186) (w 0x35c38b4045824e 0x2dac516854f025a 0x4f409f84310e16 0xdf40a583a3031e))) (q (q (w 0x1c541e08199008a 0x5c06a876b024a 0x10c41af870a808f 0xf041f0813d027e) (w 0x1e0400b876b0ef2 0x3540928715008e 0x10cc09e83e081af 0x11c3c080d70b7e)) (q (w 0x1c543bc83c10b16 0x5c06a876b024a 0x5437080aa808f 0x23604689e106b2) (w 0x65206bc00901d9 0x1e0c06b878107be 0x1dac0928715008e 0x5e1e0801701aa)))) (q (q (q (w 0x1dba023c11b1671 0xfbc00a40d782fa 0x16340c140158802 0x240d940e9902e) (w 0x496004888881db 0x29220bec009123d 0x240f841838012 0x68600483b28333)) (q (w 0x1a091c0090245 0x2424d40078012 0x6ae00488588353 0xec20d9c0091155) (w 0x241e541bd8012 0x1ee03d87828013 0x132003c0070d8d 0x208a026c94511f6))) (q (q (w 0x5a20e3c0e706e2 0x18fc45d40d181a2 0x6520b4c77502e2 0x50c00b8195922e) (w 0x1e0c3bf876b0696 0x1c543bf876b02d2 0x1640e3875a82d3 0x1e0a0e5c143072a)) (q (w 0x50c00b81cb032a 0x1dac3bf834b0e2a 0x271c3c1416982d2 0x1d6c1fa8044832b) (w 0x5c43c0862109ee 0x5a43bf8715110a 0xafc15280708397 0x1f5448a87d1003e))))) (q (w 0x6943c0889500a2 0x178435786410de2 0x1d6c27b86211026 0x1dfc3a78017138e) (w 0x5a40e587830eea 0xfc7750e2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1396277519539953683),(1,767548818697306953360269688836),(3,69823915677937124003332228),(4,1153061708514320556),(5,139104865149073),(6,9408920472359827931326),(7,1148514122985586833),(8,1153061708514386092),(9,1044931881714614408),(10,121510330744989),(11,14429167669),(13,139103523578070),(14,1387137823630499845),(15,9150666050928773398581),(16,15384823265848149098501),(18,4612122901679660310548),(19,515044718533180521813973803150),(20,1135034113918247005),(21,12987016787981905403921),(22,62870636594532526574338181),(23,9372063008610239520862),(25,76473413536707950306107537),(26,16979255381),(27,69825498636373),(30,123709353992325),(31,8322211925),(32,1085487367500996744),(34,5132063715993553054950018136047669),(35,788217905451991176),(36,1072086905356173643451552145454),(37,38387305874368003976970293),(38,571997215039113016229119017166),(39,15436669071),(40,4612100396326914007069),(41,9150598491436804710453),(42,1117013664404127876),(43,113812205387921),(44,572004437380735008),(46,1531277205459083332),(47,8855446058464609181831),(48,123709689569425),(49,1122439),(50,882795697455374469),(51,1085480220876841105),(52,1122437),(53,1187977),(55,15385147562957692182545),(61,9150670551779622166654),(63,9150292210923317878916),(64,3099219652964123844614),(65,63173937978606307440132229),(69,9408560139853980901517),(70,1148550411231920343),(71,7932820612307949322374),(72,86321730297989),(75,170158797699034920685679810205770332766236),(76,74962293187207959471120597),(80,1148557008704381143),(81,1932092070642745363),(82,4237311747681774469810706184014048685703135236),(83,123709890871453),(84,12013756469),(85,140203169374423),(86,12986944728738264948768),(91,9408974522152426143934),(94,138551149953077),(96,14765236371),(97,4095636594410694066220),(99,47834460495901),(101,572010482547007508),(103,127008962683013),(104,125908511531141),(105,15385147569556373119061),(106,249),(107,77380403125878700283134052),(111,136355616989284),(112,11879686289),(113,1873559574641500228),(114,11611185285),(116,9408979024653212901589),(117,16510541971),(118,12483674284),(119,4868323061667661521313334088073349),(120,4685936918815461326880),(121,16175145189),(122,15638257893),(128,1540278906820091926),(129,15385147562959034818613),(133,16175145191),(135,125908847075461),(137,16174686353),(138,9372085527150213128245),(141,11879702673),(142,9298276022415903858738),(143,5111684741019994156289462507708469),(144,623994324093756107127457480757),(145,9335043388883103547537),(146,139100905914525),(147,139104395993308),(148,1148550411634614487),(150,9150305718973622263861),(155,15503581351),(157,76473708761171573470928929),(160,15369347237),(165,680113368425996317),(166,15369281669),(169,936843840987472005),(170,9150670547927438205009),(172,8892253969422276984968),(173,29059702816),(174,9408920467960707399837),(175,4612172462716038299684),(176,122105677222648905919102996),(177,9445868005351640170703),(178,1153060607929000096),(179,117107988775046),(180,9150666047630238515253),(184,15237978948630546800693),(185,4685950424117187985461),(186,792721505079361671),(187,841831267048722031688898895892),(188,1148544363246797006),(189,123709353599123),(190,9445881518900374913196),(191,15503908996),(193,9445872513898734149806),(195,1196169),(196,9408920468511067332798),(197,3911160138226731360277),(198,4612077878327770497053),(199,69822545395732),(200,1153061707776188606),(201,126455515504774),(202,136353871995006),(203,74961813418682474040246352),(204,990878240020283540),(205,8080633258976881049740),(206,1878109354898235477),(207,1062976521022226596),(208,9445872489157440684189),(209,139104395993301),(211,1148557009375469783),(212,17114325164),(213,1148557009711145180),(214,980563363679079550956805406786),(216,1878069771338424340),(217,9335178530960543432861),(220,39881383598817348051967330852317307016),(221,936843840786145416),(222,1148557009375428765),(223,12987070839973862809632),(224,1878051627853062164),(225,855771900667936905),(226,1062977070777794693),(227,15503909077),(228,463918595878305799),(232,572019281995669542),(234,3911160138226731360260),(236,4686035998007733428277),(237,572019281996030039),(239,4612194980717128228946),(241,86321998774414),(257,508967237542461457),(260,1819630178902294560),(262,1139547060267884750),(265,208915733127260),(266,126039077015468333349904437),(275,12987016787981905879119),(277,69822545526804),(278,169328347742228),(290,52),(321,139654017310906),(323,3136225744847800369181),(326,508960090381336593),(329,32039855016569794759639046),(330,14648255077280829849604),(331,139102919499933),(350,125358017388676),(355,188022797295623),(359,14430101639),(362,1720444885033295959),(377,572010485298888733),(393,140203907621009),(395,123708816752781),(396,138554573168781),(403,175929443983377),(409,7637744768020833730696),(420,13577312605488041173069),(478,563003285104361501),(496,4686036002953320726557),(497,8892267488468502978696),(498,2515281262251981731506388558430236),(499,1117016417478811854),(531,37782510954696407427350560),(547,508960090515554321),(549,222108462866476),(555,614090803742624650714901151877),(562,1148557009375576279),(569,7858979576872180686865),(572,1071984270166769830),(591,1135039063399170220),(603,563012082607071261),(626,1823994134176776196),(632,1144011622869811342),(635,169330495365149),(636,1153060609472733409),(653,175928370511901),(696,139102516387987),(705,1153061709319733421),(708,932349587208978577),(710,1139547059999383758),(713,125358352932996),(722,140754603065534),(743,1787965337157812228),(744,563000536660877332),(745,14942340130748496445506),(749,1878069770264682516),(751,140202431127709),(752,3547445),(756,1031444175731146949),(757,3481873),(759,3099179116718851170310),(760,3252501),(763,14647097636781151133702),(764,3318043),(765,2629917),(768,3547421),(771,3252517),(775,3252519),(779,1783483730447679532),(785,11437368682001281228821),(786,1148520720055378070),(792,572010484828905494),(795,3547447),(796,136354073264332),(804,3547457),(812,188022797295635),(820,1315106069726666765),(833,119688268305299409180672066),(834,1585320400316006429),(835,515045625780947561594479673489),(837,11843381705806361255968),(845,7047444454062500708488),(847,3099219652963989602310),(850,720662262109593742),(851,792315781208162599688567537696),(856,1787976885251268612),(864,51509735027125421816706388805197905924),(867,9798992004),(870,15237582624166085582910),(871,3481969),(884,139102919516317),(890,61147003104704680988997221355635703874),(892,139104865665236),(898,11363649242107861958661),(900,15237506057473788264470),(917,123709353918621),(926,32039855025580842439712786),(932,631424986976148929154229993622),(936,136349240836228),(948,140752589529248),(950,1153045214363558048),(955,34088417493014),(967,15237582618667923464254),(968,3416421),(971,3383639),(973,3383607),(974,3416445),(975,4612172460519632535584),(980,123708950937735),(983,1878069770264682532),(992,2892061),(994,1819512527802212369),(995,3121473),(998,14942159957622517809158),(999,9445818456958840709280),(1008,3416405),(1011,3514721),(1012,436900847075852320),(1021,6936818032816577216652),(1029,262470492037476332793191841836),(1033,3416373),(1035,1148557009375387855),(1038,1013427024684040328),(1040,3514709),(1044,1139531666702352538),(1046,127008023134343),(1048,17181712592),(1049,9150670551779823460556),(1051,572025878327214118),(1052,1148557009375371469),(1054,34088417542176),(1055,4612172453919945277469),(1062,170432825540646),(1064,69822344118304),(1065,563017030140674077),(1066,238718271262818324),(1067,4612235508163019161636),(1072,3449161),(1073,572024229194088480),(1080,4686035998008270110749),(1082,4612235510914415722528),(1083,20669964324),(1088,855786744276295822),(1089,1148557009375166637),(1091,170428463489062),(1094,1144009973602369678),(1095,3514711),(1098,1761478),(1100,170432825565222),(1103,23689936928),(1104,436900847075967008),(1106,279252317310844960),(1107,279252317310812180),(1115,1531279404817883156),(1117,175930384064541),(1119,193520556818449),(1122,563012082002665504),(1124,3023201),(1125,34156139337732942207516704),(1145,8892375605649576943782),(1150,594278926303732229409510375560),(1155,15975357804924149080102),(1157,594278926303732231058777817224),(1160,62870636617056572025143429),(1161,855780147206471825),(1164,1878069771674361941),(1166,563012082606514193),(1178,1148557009375428796),(1194,1585335794821480477),(1204,1603350193599430733),(1208,7674638256168252850309),(1225,1072086299601879153838980743174),(1228,37782510954696409709019158),(1241,20669964308),(1246,140754603090095),(1251,17114521813),(1254,1153061708514320574),(1255,140203907621072),(1261,140752589652125),(1262,1148557009711145135),(1268,34088216166422),(1286,120960574455955),(1290,1153061706366836926),(1302,135254628819094),(1313,1878069770600489028),(1318,136349979156614),(1320,131957436235919),(1322,8892344050210917433480),(1328,193520556802065),(1333,1130524467044843668),(1339,311992929976338370547801489474),(1340,1540287703248683030),(1341,1148538315932745878),(1359,762601289780493551067883257862),(1361,262470492037476332790507159556),(1364,8744747577974843482260),(1366,119687567288493311217205314),(1371,1477237308465479748),(1386,208915598770235),(1388,14905478176593219559468),(1394,1031445275242373253),(1397,1585335794821341216),(1410,7305658333200229924999),(1427,6491133674458315069748234611212294),(1428,56830784582208637834622853012277739524),(1429,188022327492615),(1439,1387164214124494893),(1457,16644235396),(1458,1117016417478754461),(1461,1117016417277452433),(1474,4612194980716792684626)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x4b45b5802d02fd 0x4fc0fb870b00d6 0x63c1158a2d027a 0x71c3ad80b90296) (w 0x3d40e2402d8a9e 0xa8c15484a70ede 0x271c3ad8051107e 0x1e0c050817f0f02)) (q (w 0x7c10b8017005a 0x13200fc71502d2 0x1a016c3710b1a 0xdc4416809901a2) (w 0x2c405a8002800f 0x1e6c0658003842e 0x22ec428863f030a 0xe54074878304f2))) (q (q (w 0x50c10b801f0e9e 0xf840ca404d8e2a 0x1c60a1877900a3 0x1c54038804d0f01) (w 0x117c0a08010809b 0x22ec3c185ad097a 0xe2415181c10c82 0x208445b876f01e6)) (q (w 0x2e400b84f70c52 0x7c38a804d0eb6 0x1c610b811c8023 0x1e0a008c04d0022) (w 0x7c0d383f5008a 0xc4d9404586fa 0x1bc40c286370bc2 0x85c13c8213106e)))) (q (q (q (w 0x1143c0807b0007 0x1c543a78017072a 0x16ec27c4045803e 0xaa406b404d803e) (w 0xd94143838703ee 0x5e4138813f06b2 0x58c0c8870b0816 0x16d418980ab011a)) (q (w 0x1343c080030f06 0x2e427b86291042 0x5c1ca80450eb6 0x1dac00f87150e9e) (w 0x18e2001c7750022 0x274027830914f6 0x28b40164011812a 0x604073800711e6))) (q (q (w 0x1e0c02c88510eb6 0x1e10b854f072a 0x7c00384eb08c9 0x1c543b581430006) (w 0x1de40288780800f 0x1c438a876b0286 0xc00f810b000e 0xb60e38002800f)) (q (w 0x1e04479820d024d 0x1bc442682130302 0x13dc31085e10f36 0x1e0c10b802d0eb6) (w 0x5c001810b0252 0xe0038715003e 0x3fc1d5804f03c5 0x1d42003c0e706f2))))) (q (q (q (q (w 0x26c039832f160a 0x223427880ff0d36 0x52404480570266 0x21447e401f81ce) (w 0x4b40fb801f149a 0x1b24385850d00d6 0x7440b882030302 0xc0a480e704f2)) (q (w 0x1e0c26a876b0696 0x66200fc7750efe 0x4404a8a4d025e 0x22c070833302ea) (w 0x1c0c3828d0e16 0x57407382710352 0x1dfc00180170292 0x1e3b5801f0a9a))) (q (q (w 0x2264078862302ed 0x1a4c31b87e104f2 0x1ba40aa842b0d3a 0x3fc04740118276) (w 0x3e4096818700c6 0xc066814901ce 0x7640088780803f 0x5c1ca801f0eb6)) (q (w 0x1dd43c180030ef2 0x27740d086388023 0x153440b85ad0dd2 0x3e405785d0803f) (w 0x1d6c00f81870f02 0x39c4e3862501d6 0x153400180170292 0x1e3b580070022)))) (q (q (q (w 0x2d9407c82cf1499 0xc0ab805301ce 0x13c35281868023 0x55c07388950022) (w 0x3b2003c0070006 0x4602381250ff6 0x49407080e50371 0x5e03980470022)) (q (w 0xd8408f830900a9 0x38404581bb0666 0x1a407c401f949a 0xc0a4817f0192) (w 0x1dba001c0e7000e 0x215a003c103042a 0x1e740d6402d83aa 0x1ebc0c5828a808b))) (q (q (w 0x1a7434986490bb6 0xa026c8c50856 0x10fc0cf400381aa 0x14620181bc809f) (w 0x6b2029c9130245 0x208434986ef044e 0x1561e8805d1486 0x4e409a809100fd)) (q (w 0x2c1406086c680b3 0x4dc04d890b065e 0x53c03580170236 0x100c0668123010e) (w 0x36438582f30e2a 0xd2c31884470eea 0x1e0c13c841303b6 0xc3b287810df2)))))) (q (q (q (q (q (w 0x2a8a00bc4210efe 0x1a2c1a180b50aba 0x22ec179818f10c6 0x36c13c84130286) (w 0x22fa02ec63101ba 0xb72031c145113e 0x1884326822d0bde 0x1a613c82c50f1e)) (q (w 0xafc16d89930cad 0x5ac034877508f2 0xaf422180f30026 0xcec1b983910546) (w 0x10414181eb00e6 0x14c0d7804707c6 0x44c091806700d6 0x85c20980630e16))) (q (q (w 0x36400b803f04f2 0x100c31880dd01b6 0x5243c086f9019a 0x1d3c3bc805d0e2a) (w 0x5e3c180030eca 0x26cc11780dd0101 0x1bfc01b85e10c62 0x9e400b82d510e2)) (q (w 0x1d943c18413042e 0x3140b340178006 0x50c1008854806f 0x94c4144053842e) (w 0x14dc4e680ed0c72 0x24d40d581830b06 0x16b44de88390ac6 0x27340ad869c80bb)))) (q (q (q (w 0x1741e0858d14c2 0x16c2e740638b5a 0x1a140888aad0126 0x191c2f587e70056) (w 0xa4405880b50c8a 0x18c3bf820100a6 0x1d9400b87790e9e 0xae1a681430006)) (q (w 0x1bc14580b503a9 0x202c32485db0f5e 0x7e434e86930ab6 0xef4530887503fa) (w 0x1d3c015878107b2 0x104420681430ef2 0xae1a680030eca 0x17c09c80e10351))) (q (q (w 0xd22029c14f010a 0x112a02dc6851192 0x1ac44098777167e 0x1a9c55685d30c82) (w 0x104420682170286 0x34138804880bf 0x232c34e84d303f6 0xf5c34284ab00b6)) (q (w 0x1dd4067876f00be 0x108400b87790e9e 0x1d94063875b0286 0x643bf834b0006) (w 0x4240a980ec801b 0xe4415a863906c2 0x4e409a8537010e 0x1260a780570e92))))) (q (q (q (q (w 0xccc01c82b506c1 0x3840a9807501ca 0x15c2c6804880b7 0x34230805b0352) (w 0xdc2b1806b029e 0xac385800b00a6 0x1d6c2108017021a 0x360018765018e)) (q (w 0x164c070807d0139 0xe4407686390bd2 0x16340438105020e 0x53c02b8139026a) (w 0xb72024c37500d6 0x173c15180b5003a 0x1a141e08aad0722 0x204c43087e70856))) (q (q (w 0xe5c32086430c8e 0x9c44f4828b01ba 0x1d4404f83750092 0xd2c0298037001a) (w 0x5c3bc874f0efe 0x85c0a1810d0842 0x1d6c015870b0016 0x360018765018e)) (q (w 0xd5c04480271105 0x20e402e858d0012 0x5c00681130b5a 0xac385814f021a) (w 0xc3b280c70eb6 0xd2c25b804c8013 0x562006c3d90286 0x129c3cf401d80ee)))) (q (q (q (w 0x1d4072833b03a6 0x424076402782a6 0x4e409a8639010e 0x1a1a024c14f00ae) (w 0x1f0408b404d86ae 0x25419d806d0856 0x14e07d812b12e2 0x144c28a89110025)) (q (w 0x96429c817d0b52 0x14c00780ed0326 0x13431c8569016e 0x7401381a90092) (w 0x53c0868421000a 0x44c3c083d900d6 0x45c2fd828a800b 0x4cc036827101f6))) (q (q (w 0x3e04281750272 0x3b431c807d02b1 0x4d40438105020e 0x1ac0a780570272) (w 0x2ab44b48a9e803b 0x2d42e788130f22 0x6d429280dd0c82 0x214c4f4828b004a)) (q (w 0x27c00e82710352 0x145b1800f0d8e 0xf64006877f0226 0x53c0048781017a) (w 0x1de43a7802b0e16 0x85c0a1810d002e 0xc3b280c70eb6 0x3f41e38118800b))))))) (q (q (q (q (q (q (w 0x8430382350cd2 0x139430b80b50e0a 0x17e413b827303fe 0x146c1488659058e) (w 0x178430087970412 0x1a7434986910c92 0x85c0a1834b0852 0x228413889cc8013)) (q (w 0x16b402e83c10b1a 0x17844838a9e801b 0x36c06e823b036e 0x22843f484270d3a) (w 0x1e041ec89551332 0x14004877f001a 0x50c00b87790e9e 0x1d94063875b042e))) (q (q (w 0x2c2c440058006 0x80417b870b0c72 0x1d3c10482910ba6 0x1dd2004c1490ef2) (w 0xbfc31c8ab70312 0x1f9c21583e505ee 0x1d3c321864710c2 0x1dfc1a584210ef2)) (q (w 0x10340048411081a 0xa5c01a856f0822 0x1be400b87650efe 0x2600287150006) (w 0x6a41408aa90365 0x100c2b180cd0012 0xc0a480170df2 0x1a9a004c0050e2a)))) (q (q (q (w 0x1c2431f8691037e 0x2944162813901b2 0x5243bc874f0eea 0x103400287150efe) (w 0x134c00187650822 0xe441598196801b 0x177c06680150c72 0x14f42aa88750052)) (q (w 0x134c00680b709ea 0x1438a80170b4a 0x10842e3877f0696 0x34c54f400d8f02) (w 0x10c06d80811026 0x1ddc45381b50c82 0x6a4145883d114a 0x243c0800d04e2))) (q (q (w 0x85c00280170e9e 0x2600187650efe 0xcc066808b0021 0x52437c84030016) (w 0x11c076400b80d6 0x4e45b1805b00e6 0x33403581491102 0x29ac15a86c6801b)) (q (w 0x5431c80b70182 0x34042808914a2 0x171c2d285df019a 0x19e459585f6801b) (w 0x194151819d00aa 0x1643b78b63029a 0x1d6c1b381df0ba2 0x5243bc874f001a))))) (q (q (q (q (w 0x1d943bf800b0f02 0x108400b80050e2a 0x4c400f400f8006 0x1e40708175012a) (w 0x2c00780118352 0x514211870b00d6 0x52400b84210012 0x2600287150006)) (q (w 0x26cc43b87cd0411 0x17843cb8659058e 0x10a434e86910c92 0xc3b287790e9e) (w 0x26004877f0696 0x3400783d10eb5 0x514385800b0f02 0x5c00287150012))) (q (q (w 0x52400880030842 0x514385800b00d6 0x5c00287150012 0x1be2004c0030842) (w 0x1f14148400b80a2 0x29e4000400d8516 0x8c35880bf06de 0x1e5c40989b310ee)) (q (w 0x3431f86410f36 0x2ab42e985f10c1e 0x25a000c411081a 0x1ac020400d87aa) (w 0x1964163869e801f 0x17843cb89b310ee 0x4214869d0d22 0x554006800f0e16)))) (q (q (q (w 0x1de43a7837d0bbe 0x240028715002e 0x37a000c0030eca 0x1e00480070206) (w 0x2bac2fb8aad0159 0x1c33c86931656 0x1d6c1b383d10ba2 0x1d943bc874f0002)) (q (w 0x5c00587810006 0xc00480050e2a 0x2cac06c8b288003 0x2cc3178679025a) (w 0x174405d8007015e 0x1d6c1b3803f07a2 0x5c3a7800f0bbe 0x2400287150eca))) (q (q (w 0x1c2c09e82170006 0x292000c001028a 0x10da002c2910f8e 0xf8409f870b00c2) (w 0x1de43b681650f02 0x43b5871502a2 0x141c18086f4800f 0x1b24218833b156e)) (q (w 0x1b3420b84190c9a 0x110c3ba802f09aa 0x15bc1fa801b022a 0x12c3ad80070b7e) (w 0x5443bf87790e9e 0x43b580030eca 0x12003c78304f2 0x9c445388c5016a)))))) (q (q (q (q (q (w 0xc6c50a813f0402 0x18e41e087810e16 0x10cc418816516d6 0x1de43a7876d0ed2) (w 0x1d6c0a8877f042e 0x1dac0018765018e 0x114c00940098002 0x150c07081410302)) (q (w 0x9c42cc81a9110e 0xefc09c838b0152 0x184042856906e6 0x1e6c32083270e16) (w 0xdc4d986211026 0x54421880f9015e 0x43b5810f16c6 0x61c07b8a0c8017))) (q (q (w 0x14fc22b400b8016 0x53401c838f0632 0x3e45b180cf0572 0x1405a85da801b) (w 0x80419388c50c82 0x34035870b027e 0xf9c18d87a9006e 0x1de43a7800b0782)) (q (w 0x31c3ad81510efe 0x242d787810eca 0x1dac00380030e2a 0x2b5456c40058002) (w 0x28c378850f09ca 0xec31485e10d96 0x2bc01b89b30362 0xdcc1df80fb071a)))) (q (q (q (w 0x10c419d80610ad2 0x57c0b7816d02a2 0x30a005c2170952 0x142405882730d82) (w 0x1b3c0fb89b30512 0x26c32486370bc2 0xc6c04486f10dda 0xf041f3842d0af2)) (q (w 0x5b40b7806b0016 0x12a448e815f0e16 0x85c3bc874f0ede 0x31c3ad81510efe) (w 0x242d787810eca 0x1dac00380030e2a 0x2072002c0050002 0x15c4572818716c6))) (q (q (w 0xc21985bf0036 0x1dac00283f702ae 0x11cc3b740078002 0x61c5b5800d0e16) (w 0x16bc06084310f02 0x55c3bf85df13b6 0x334000876b07ee 0x2c9a003c005000e)) (q (w 0x18fc1188b2b0166 0x18d43cd8813111e 0xd9c10b823f0c5e 0x264c37881ac8013) (w 0x85c00480dd0d62 0x29dc14a4009807e 0xf6c1e486830f2e 0xfc4d985d10c42))))) (q (q (q (q (w 0x17dc02286788017 0xd9c10b81c914f2 0x13c3ba400d807e 0x1dfc18d800b001a) (w 0x1de4000874f02e6 0x1c3ad80030eca 0x18843cb8100801f 0x2e1b389b30016)) (q (w 0x2cac0b785f70d62 0x19e4071815f0d06 0xaa448c84a9170a 0x1dfc10b80010ede) (w 0x1d940b9803f06ce 0x463a787790006 0x142c14484b10895 0xe640a383290402))) (q (q (w 0xa4c39e860302c2 0x2c06d86b109ca 0x208432083850556 0x204c1e487970d9e) (w 0xec31086270c52 0x2bc52689b30ba2 0xd9c08682170002 0xc3b28173007e)) (q (w 0x20a005c74f0ef2 0x53400780ef062e 0x3e406c8b630032 0x61c19d800b0242) (w 0x55c3bf80c10862 0x43b586f9000a 0xc003875b0022 0x4e0e180f88017)))) (q (q (q (w 0x16a40da85550059 0x3c2a584f5093e 0x2d8c006814d0eea 0x24138801301b2) (w 0xc6c05780b30176 0xf0405383fb0ba2 0x1e0c00884430016 0x1d6c37c803f02e6)) (q (w 0x1d943bc874f000e 0x55c001877f042e 0x16000876b000a 0x273c3e7876d1065) (w 0x10c2003c1510b6a 0x1ac52a808907ce 0x4fc385835f0226 0x1e04003878307c2))) (q (q (w 0x143bc81510346 0x10c2003c0010ed6 0xf4018819b1066 0x33439583f702ae) (w 0x20740bd81868013 0x43b5800916c6 0x1e00280070e2a 0x16d44ed816316c9)) (q (w 0x5cc0c687830e2a 0x1c3ad86f9007e 0x1dac3b287790e9e 0x1410b80030002) (w 0x24501aa 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h20 h27 h28 h30 h32 h36 h44 h52 h58 h59 h64 h76 h79 h92 h100 h108 h111 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1202 32),Z2373,Z3458⟩,⟨(R Z296 u69 69),(R u79 Z1599 79),Z2675,Z3724⟩,⟨(R u79 Z647 79),(R u37 Z1911 37),Z2859,Z3896⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122),(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z41 1),(R u121 Z1268 121),Z2435,Z3563⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),Z3774⟩,⟨Z719,(R u37 Z1961 37),Z2910,Z3998⟩,⟨(R u92 Z1030 92),(R (R Z2217 u108 108) u111 111),Z3259,(R u92 Z1030 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2537,Z3615⟩,⟨(R u76 Z486 76),(R u36 Z1770 36),Z2793,Z3820⟩,⟨Z792,Z2019,(R u121 Z2943 121),(R (R Z4031 u20 20) u60 60)⟩,⟨(R u85 Z1104 85),Z2329,(R Z3313 u96 96),(R u85 Z1104 85)⟩⟩,⟨⟨Z173,Z1543,Z2594,Z3668⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2823,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2058 u100 100),Z3129,Z4128⟩,⟨(R u21 Z1142 21),Z2349,Z3339,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1218,Z2379,Z3495⟩,⟨(R u79 Z335 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2684,Z3752⟩,⟨(R u79 Z660 79),(R u101 Z1933 101),(R (R Z2881 u52 52) u64 64),Z3914⟩,⟨Z968,(R (R Z2143 u44 44) u58 58),(R Z3210 u122 122),Z968⟩⟩,⟨⟨(R u65 Z64 65),Z1288,(R (R Z2460 u44 44) u64 64),Z3569⟩,⟨(R u65 Z449 65),(R u36 Z1726 36),Z2764,Z3780⟩,⟨(R u79 Z756 79),(R u37 Z1972 37),(R u57 Z2925 57),Z4014⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2221 u108 108) u111 111),(R Z3263 u111 111),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u92 (R u76 Z1440 76) 92),Z2560,Z3619⟩,⟨(R u76 Z496 76),Z1782,Z2798,Z3826⟩,⟨(R u79 (R u76 Z804 76) 79),Z2025,(R u121 Z3028 121),Z4082⟩,⟨(R u85 Z1108 85),Z2335,Z3317,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1547 u96 96),(R (R Z2618 u52 52) u59 59),Z3683⟩,⟨(R u76 Z547 76),(R u37 (R Z1888 u5 5) 37),Z2832,Z3875⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2070 57),(R u121 Z3143 121),Z4132⟩,⟨(R u85 Z1157 85),Z2358,Z3359,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1227,Z2387,Z3505⟩,⟨Z370,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2697 u100 100),Z3758⟩,⟨Z689,(R u101 Z1937 101),Z2887,Z3951⟩,⟨(R Z984 u91 91),(R Z2168 u122 122),(R (R Z3233 u59 59) u64 64),(R Z984 u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2483 u108 108) u111 111),Z3575⟩,⟨Z465,Z1732,Z2768,Z3786⟩,⟨(R u79 Z767 79),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4023 u20 20)⟩,⟨(R u85 Z1068 85),(R u37 Z2287 37),Z3295,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3654⟩,⟨(R u76 Z500 76),Z1811,Z2804,Z3830⟩,⟨(R u79 (R u76 Z810 76) 79),Z2031,(R u92 Z3096 92),(R Z4098 u60 60)⟩,⟨(R u85 Z1112 85),Z2341,Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨Z264,Z1553,Z2636,Z3712⟩,⟨(R u92 (R u76 Z597 76) 92),(R u101 Z1896 101),Z2841,Z3879⟩,⟨(R Z906 u20 20),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64),Z4146⟩,⟨(R u85 Z1169 85),Z2365,Z3415,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),Z2399,Z3524⟩,⟨Z403,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3762⟩,⟨(R Z697 u30 30),(R u101 Z1941 101),Z2906,(R Z3982 u20 20)⟩,⟨(R u92 Z1023 92),(R (R Z2191 u44 44) u59 59),Z3244,(R u92 Z1023 92)⟩⟩,⟨⟨Z87,(R u27 Z1353 27),(R Z2487 u108 108),Z3589⟩,⟨Z478,Z1758,Z2777,Z3792⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z2000 101),(R u121 Z2938 121),(R Z4027 u20 20)⟩,⟨(R u21 Z1079 21),(R u101 Z2310 101),Z3302,(R u21 Z1079 21)⟩⟩,⟨⟨Z141,Z1496,(R Z2589 u122 122),Z3661⟩,⟨Z512,(R u36 Z1819 36),Z2813,Z3835⟩,⟨Z818,Z2051,(R u57 Z3111 57),Z4119⟩,⟨(R u21 Z1131 21),Z2345,Z3328,(R u21 Z1131 21)⟩⟩,⟨⟨Z287,(R u32 (R u27 Z1560 27) 32),Z2643,Z3718⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1907 37),Z2851,Z3883⟩,⟨Z925,(R u121 Z2106 121),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4156 u60 60)⟩,⟨(R u32 Z1190 32),Z2369,Z3447,(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1205 u20 20),Z2374,Z3471⟩,⟨(R Z298 u69 69),(R (R Z1601 u91 91) u96 96),Z2677,Z3742⟩,⟨(R u79 Z648 79),(R u37 Z1913 37),Z2862,(R Z3900 u20 20)⟩,⟨(R u27 Z954 27),(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122),(R Z4166 u60 60)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2439,Z3564⟩,⟨Z429,Z1712,(R u101 (R u85 Z2745 85) 101),Z3775⟩,⟨Z720,(R u37 Z1969 37),Z2911,Z4008⟩,⟨(R u92 Z1035 92),(R (R Z2218 u108 108) u111 111),(R Z3260 u111 111),(R u92 Z1035 92)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u27 Z1367 27) u59 59),Z2541,Z3616⟩,⟨(R u76 Z488 76),(R u36 Z1771 36),Z2794,Z3823⟩,⟨(R u32 Z793 32),(R u36 Z2022 36),(R (R u121 Z2945 121) u122 122),(R Z4032 u20 20)⟩,⟨(R u85 Z1105 85),Z2330,(R Z3314 u96 96),(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1544,Z2613,Z3670⟩,⟨(R u76 Z542 76),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2824,Z3870⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z2060 u100 100),(R u121 Z3132 121),Z4129⟩,⟨(R u21 Z1143 21),Z2353,Z3341,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1220,Z2380,Z3496⟩,⟨(R u79 Z343 79),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2686,Z3753⟩,⟨(R Z669 u69 69),(R u101 Z1934 101),(R Z2883 u64 64),(R Z3915 u60 60)⟩,⟨Z969,(R (R Z2164 u108 108) u122 122),Z3211,Z969⟩⟩,⟨⟨(R u65 Z65 65),Z1296,(R (R Z2461 u44 44) u64 64),Z3570⟩,⟨(R u65 Z450 65),(R u36 Z1727 36),Z2765,Z3782⟩,⟨(R u79 Z761 79),(R u37 Z1974 37),(R u57 Z2926 57),(R Z4017 u20 20)⟩,⟨(R u85 Z1060 85),(R Z2222 u111 111),Z3291,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u92 (R Z1442 u91 91) 92) u96 96),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨(R u76 Z497 76),Z1785,Z2799,Z3827⟩,⟨(R u79 Z805 79),(R u36 Z2028 36),(R u121 Z3036 121),Z4084⟩,⟨(R u85 Z1109 85),Z2336,Z3318,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1548 u96 96),(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨(R u79 Z551 79),(R u101 Z1889 101),Z2837,Z3876⟩,⟨Z883,(R u57 Z2074 57),(R u121 Z3144 121),(R Z4138 u60 60)⟩,⟨(R u85 Z1166 85),Z2359,Z3395,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1230 u96 96),Z2388,Z3517⟩,⟨Z379,(R u37 (R u1 Z1666 1) 37),(R Z2698 u100 100),Z3759⟩,⟨(R Z692 u30 30),(R u101 Z1938 101),Z2890,Z3953⟩,⟨(R Z988 u91 91),(R (R Z2169 u108 108) u122 122),(R (R Z3234 u59 59) u64 64),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),(R (R Z2484 u108 108) u111 111),Z3577⟩,⟨Z469,Z1755,Z2770,Z3787⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1988 101),(R u121 Z2935 121),(R Z4024 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2290 37),Z3296,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z2570,Z3656⟩,⟨(R u76 Z501 76),(R Z1812 u100 100),Z2806,Z3831⟩,⟨(R u79 Z812 79),Z2045,(R (R Z3099 u108 108) u122 122),Z4100⟩,⟨Z1128,Z2342,Z3323,Z1128⟩⟩,⟨⟨Z284,(R u32 (R u27 Z1554 27) 32),Z2639,Z3713⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z1898 101),Z2842,Z3880⟩,⟨Z921,(R u121 Z2096 121),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4148⟩,⟨(R u85 Z1170 85),Z2366,Z3418,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1245 57),(R Z2404 u15 15),Z3525⟩,⟨Z404,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3763⟩,⟨Z704,Z1958,Z2907,Z3989⟩,⟨(R u92 Z1024 92),(R (R Z2193 u44 44) u59 59),Z3246,(R u92 Z1024 92)⟩⟩,⟨⟨Z88,(R u27 Z1358 27),(R u57 Z2490 57),Z3593⟩,⟨Z479,(R Z1760 u100 100),Z2778,Z3810⟩,⟨(R (R u79 Z776 79) u111 111),Z2011,(R u121 Z2939 121),(R Z4028 u20 20)⟩,⟨(R u21 Z1080 21),(R u101 Z2320 101),Z3304,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1532,(R Z2591 u122 122),Z3663⟩,⟨(R u27 Z528 27),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2814,Z3854⟩,⟨(R u76 Z821 76),Z2052,(R u57 Z3112 57),(R Z4121 u60 60)⟩,⟨(R u21 Z1133 21),Z2346,Z3331,(R u21 Z1133 21)⟩⟩,⟨⟨Z288,(R u32 Z1562 32),Z2644,Z3719⟩,⟨Z618,(R u37 Z1908 37),Z2852,Z3884⟩,⟨Z927,Z2112,Z3187,(R Z4157 u60 60)⟩,⟨(R u32 Z1191 32),Z2370,Z3452,(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1214,Z2375,Z3488⟩,⟨(R u79 Z331 79),(R u32 Z1614 32),Z2678,Z3746⟩,⟨(R u79 Z656 79),Z1931,Z2863,Z3908⟩,⟨(R u27 Z956 27),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122),(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1280 121),(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨(R u65 Z434 65),(R u36 Z1723 36),(R u101 (R u85 Z2746 85) 101),Z3776⟩,⟨Z721,(R u37 Z1970 37),(R u57 Z2923 57),(R Z4011 u60 60)⟩,⟨Z1038,(R (R Z2219 u108 108) u111 111),(R Z3261 u111 111),Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R u92 (R u76 Z1434 76) 92),Z2548,Z3617⟩,⟨(R u76 Z489 76),(R u36 Z1773 36),Z2796,Z3824⟩,⟨(R u32 Z797 32),(R u36 Z2023 36),(R u121 Z3026 121),(R Z4033 u20 20)⟩,⟨(R u85 Z1106 85),Z2332,(R Z3315 u96 96),(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1545,(R (R Z2615 u52 52) u59 59),Z3672⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1873 37),Z2829,Z3873⟩,⟨(R u85 (R u65 Z868 65) 85),Z2064,(R u121 Z3137 121),(R Z4130 u60 60)⟩,⟨(R u21 Z1144 21),Z2354,Z3351,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2383,Z3500⟩,⟨(R u79 Z344 79),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z2691,Z3756⟩,⟨Z671,(R u101 Z1935 101),(R (R Z2884 u52 52) u64 64),(R Z3943 u20 20)⟩,⟨Z972,(R (R Z2166 u108 108) u122 122),Z3225,Z972⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1309 u28 28) u30 30),Z2475,Z3572⟩,⟨Z455,(R u36 Z1728 36),Z2766,Z3783⟩,⟨(R u79 Z762 79),Z1983,(R u57 Z2927 57),(R Z4020 u20 20)⟩,⟨(R u85 Z1062 85),Z2276,Z3292,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1461 21),(R (R Z2563 u52 52) u58 58),Z3652⟩,⟨(R u76 Z498 76),Z1808,Z2802,Z3828⟩,⟨(R u79 Z807 79),(R u36 Z2029 36),(R u121 Z3037 121),Z4091⟩,⟨(R u85 Z1110 85),Z2339,Z3319,(R u85 Z1110 85)⟩⟩,⟨⟨Z247,(R Z1549 u96 96),Z2626,Z3708⟩,⟨(R u79 Z556 79),(R u101 Z1891 101),Z2838,Z3877⟩,⟨Z901,(R u57 Z2076 57),Z3155,Z4144⟩,⟨(R u85 Z1167 85),Z2361,Z3408,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1235,Z2390,Z3519⟩,⟨Z400,(R u37 (R u1 Z1672 1) 37),(R Z2699 u100 100),Z3760⟩,⟨(R Z694 u30 30),(R u101 Z1939 101),Z2893,(R Z3958 u60 60)⟩,⟨Z1016,Z2170,(R (R Z3236 u59 59) u64 64),Z1016⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2485 u111 111),Z3578⟩,⟨Z476,Z1756,Z2771,Z3789⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1996 101),(R u121 Z2936 121),(R Z4025 u20 20)⟩,⟨Z1076,(R u37 Z2291 37),Z3298,Z1076⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1487 85),Z2579,Z3658⟩,⟨Z503,(R Z1813 u100 100),Z2811,Z3832⟩,⟨(R u76 Z814 76),Z2046,Z3105,Z4116⟩,⟨Z1129,Z2343,Z3325,Z1129⟩⟩,⟨⟨Z285,(R u32 Z1557 32),Z2641,Z3715⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 (R Z1904 u69 69) 101),Z2849,Z3881⟩,⟨Z922,(R u121 Z2100 121),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4151 u60 60)⟩,⟨(R u85 Z1171 85),Z2367,Z3420,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1248 27) 57),(R Z2406 u15 15),Z3545⟩,⟨Z405,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3764⟩,⟨Z707,(R u37 Z1959 37),Z2908,Z3992⟩,⟨Z1028,(R (R Z2194 u44 44) u59 59),Z3252,Z1028⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2511,Z3613⟩,⟨(R Z480 u12 12),(R Z1761 u100 100),Z2790,Z3816⟩,⟨Z777,(R u36 Z2016 36),(R u121 Z2940 121),(R Z4029 u20 20)⟩,⟨(R u21 Z1083 21),(R u101 Z2322 101),Z3307,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1533,(R Z2592 u122 122),Z3665⟩,⟨(R u27 Z532 27),(R (R u36 Z1840 36) u44 44),Z2815,Z3861⟩,⟨(R u21 (R u1 Z836 1) 21),Z2053,(R u57 Z3117 57),Z4122⟩,⟨(R u21 Z1140 21),Z2347,Z3333,(R u21 Z1140 21)⟩⟩,⟨⟨Z289,(R u27 Z1566 27),Z2645,Z3721⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1909 37),Z2855,Z3885⟩,⟨Z929,Z2117,Z3198,Z4158⟩,⟨(R u32 Z1196 32),Z2371,Z3454,(R u32 Z1196 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1215,Z2376,Z3491⟩,⟨(R u79 Z334 79),(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2680,Z3749⟩,⟨(R u79 Z657 79),(R u101 Z1932 101),(R (R Z2880 u52 52) u64 64),Z3910⟩,⟨(R Z959 u20 20),(R Z2142 u58 58),(R Z3209 u122 122),(R Z959 u20 20)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1282 u91 91),(R (R Z2458 u44 44) u64 64),Z3568⟩,⟨(R u65 Z446 65),(R u36 Z1724 36),Z2753,Z3778⟩,⟨Z723,(R u37 Z1971 37),(R u57 Z2924 57),(R Z4012 u60 60)⟩,⟨(R u21 Z1046 21),(R Z2220 u108 108),(R Z3262 u111 111),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u92 (R u76 Z1436 76) 92),Z2551,Z3618⟩,⟨Z492,(R u36 Z1774 36),Z2797,Z3825⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z2024 36),(R u121 Z3027 121),(R Z4047 u60 60)⟩,⟨(R u85 Z1107 85),Z2333,(R Z3316 u96 96),(R u85 Z1107 85)⟩⟩,⟨⟨Z179,Z1546,(R (R Z2616 u52 52) u59 59),Z3680⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1879 37),Z2830,Z3874⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2067 57),(R u121 Z3138 121),Z4131⟩,⟨(R u85 Z1156 85),Z2356,Z3352,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1224,Z2385,Z3501⟩,⟨(R Z349 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2696 u100 100),Z3757⟩,⟨Z684,(R u101 Z1936 101),(R (R Z2885 u52 52) u64 64),Z3950⟩,⟨(R Z983 u91 91),(R (R Z2167 u108 108) u122 122),(R (R Z3232 u59 59) u64 64),(R Z983 u91 91)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2482 u108 108) u111 111),Z3574⟩,⟨Z459,Z1729,Z2767,Z3784⟩,⟨(R u79 Z764 79),(R u101 Z1985 101),(R u57 Z2928 57),(R Z4021 u20 20)⟩,⟨(R u85 Z1066 85),(R u37 Z2278 37),Z3293,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1470 u30 30),(R (R Z2565 u52 52) u58 58),Z3653⟩,⟨(R u76 Z499 76),Z1809,Z2803,Z3829⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z2030 36),(R u121 Z3039 121),(R Z4097 u60 60)⟩,⟨(R u85 Z1111 85),Z2340,Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨Z262,(R Z1552 u96 96),Z2630,Z3710⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1895 101),Z2840,Z3878⟩,⟨Z903,(R u57 Z2080 57),Z3158,(R Z4145 u60 60)⟩,⟨(R u85 Z1168 85),Z2362,Z3412,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u27 Z1239 27) 57),Z2394,Z3521⟩,⟨Z401,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3761⟩,⟨(R Z695 u30 30),(R u101 Z1940 101),Z2903,(R Z3981 u20 20)⟩,⟨(R u92 Z1020 92),Z2188,(R Z3237 u59 59),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u92 Z1325 92),(R (R Z2486 u108 108) u111 111),Z3579⟩,⟨Z477,Z1757,Z2776,Z3791⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z1997 101),(R u121 Z2937 121),(R Z4026 u20 20)⟩,⟨(R u21 Z1077 21),(R u101 Z2307 101),Z3301,(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R u85 Z1490 85),(R Z2588 u122 122),Z3660⟩,⟨Z510,(R Z1814 u100 100),Z2812,Z3833⟩,⟨(R u76 Z816 76),Z2047,(R u57 Z3106 57),Z4117⟩,⟨(R u21 Z1130 21),Z2344,Z3327,(R u21 Z1130 21)⟩⟩,⟨⟨Z286,(R u32 (R u27 Z1558 27) 32),Z2642,Z3716⟩,⟨(R u92 (R u76 Z605 76) 92),Z1905,Z2850,Z3882⟩,⟨Z923,(R u121 Z2102 121),(R (R Z3183 u30 30) u58 58),Z4154⟩,⟨Z1182,Z2368,Z3427,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1251 27) 57),(R Z2408 u15 15),Z3547⟩,⟨Z406,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3769⟩,⟨Z718,(R u37 Z1960 37),Z2909,Z3996⟩,⟨(R u92 Z1029 92),(R (R Z2195 u44 44) u59 59),(R Z3258 u111 111),(R u92 Z1029 92)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u121 Z2516 121),Z3614⟩,⟨(R Z481 u12 12),Z1765,Z2791,Z3817⟩,⟨(R u32 Z791 32),(R u36 Z2017 36),(R u121 Z2942 121),(R Z4030 u20 20)⟩,⟨(R u85 Z1103 85),(R Z2325 u111 111),(R Z3312 u96 96),(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1536,(R Z2593 u122 122),Z3666⟩,⟨(R (R Z534 u12 12) u15 15),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2816,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),Z2057,(R u57 Z3118 57),Z4125⟩,⟨(R u21 Z1141 21),Z2348,Z3337,(R u21 Z1141 21)⟩⟩,⟨⟨Z291,(R u79 Z1595 79),Z2674,Z3722⟩,⟨(R u79 Z645 79),(R u37 Z1910 37),Z2856,Z3886⟩,⟨Z930,Z2135,Z3199,(R Z4162 u60 60)⟩,⟨(R u32 Z1197 32),Z2372,Z3456,(R u32 Z1197 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
