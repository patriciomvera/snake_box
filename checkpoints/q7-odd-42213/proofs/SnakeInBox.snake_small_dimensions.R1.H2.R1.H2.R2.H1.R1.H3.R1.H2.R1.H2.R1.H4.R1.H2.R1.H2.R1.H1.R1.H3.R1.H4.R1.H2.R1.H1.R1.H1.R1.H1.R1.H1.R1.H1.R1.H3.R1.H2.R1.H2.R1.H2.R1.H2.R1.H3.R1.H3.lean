import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2694588 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 56631493189671) (lf 3391845)) (node (lf 148439304364038) (lf 94905178124558541550665754) (lf 1974385) (lf 12080889908)) (node (lf 12617728148) (lf 180325276221448) (lf 8255168575) (lf 126456051843126)) (node (lf 8486322024707295297670) (lf 1769620) (lf 3440943) (lf 8486322024707295297670))) (node (node (lf 2483101701) (lf 97318390276241) (lf 136905372803241) (lf 3375473)) (node (lf 10134659219) (lf 16980091061) (lf 8892402629997261095088) (lf 12214255651)) (node (lf 1368227) (lf 1679437) (lf 3227907) (lf 125358687682646)) (node (lf 128105521160329) (lf 1794139) (lf 3359035) (lf 128105521160329))) (node (node (lf 2617319431) (lf 1387141674136125460) (lf 68727060930605) (lf 3187075)) (node (lf 5838659603) (lf 499761) (lf 1761463) (lf 16107462768)) (node (lf 125906229469349) (lf 6375989319) (lf 3358995) (lf 15772450916)) (node (lf 1532067) (lf 123710025195735) (lf 3490121) (lf 1532067))) (node (node (lf 2751537159) (lf 105015777091751) (lf 9298240007368015970476) (lf 11275468840)) (node (lf 153933104447496) (lf 6912925767) (lf 8389615707) (lf 138549740404776)) (node (lf 88858040197222780681601030) (lf 7583965261) (lf 3309861) (lf 138554572243056)) (node (lf 8707709976289488437388) (lf 13060772241828668530722) (lf 3424599) (lf 8707709976289488437388)))) (node (node (node (lf 1106053) (lf 1450033) (lf 1612345298024710182) (lf 3408231)) (node (lf 113810124972175) (lf 1548349) (lf 1657386792662171728) (lf 1835166)) (node (lf 122606218076303) (lf 876635) (lf 210014908956734) (lf 136351656640566)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3227955) (lf 10920688686960707141640))) (node (node (lf 4630814725) (lf 797232803100295312) (lf 1925227) (lf 3482023)) (node (lf 3556941843) (lf 516155) (lf 1007715) (lf 14362001443)) (node (lf 29139809902597) (lf 6241755205) (lf 3318163) (lf 131955757547606)) (node (lf 8560118005452542083208) (lf 6376087635) (lf 3408193) (lf 8560118005452542083208))) (node (node (lf 4764917767) (lf 101716973625493) (lf 59930162339885) (lf 3416479)) (node (lf 47832446984211) (lf 1613893) (lf 3080313) (lf 16912769148)) (node (lf 125906229436549) (lf 7449731087) (lf 3293463) (lf 15435915366)) (node (lf 3288703013) (lf 123710025097375) (lf 3260747) (lf 3288703013))) (node (node (lf 73733) (lf 12282290327) (lf 62129856897103) (lf 14362476630)) (node (lf 10671579283) (lf 56630687883271) (lf 2072701) (lf 15033860148)) (node (lf 88859811120685952352403462) (lf 132505178595473) (lf 3309863) (lf 88859811120685952352403462)) (node (lf 7449485359) (lf 1603340847750594596) (lf 3440987) (lf 7449485359)))) (node (node (node (lf 1204359) (lf 3288703017) (lf 136904835916005) (lf 3539303)) (node (lf 792713258540826760) (lf 4094074925) (lf 141303419363565) (lf 1925278)) (node (lf 999903581552459918) (lf 1794253) (lf 141304224686305) (lf 15302418532)) (node (lf 1333091880732491784) (lf 1540282755446358038) (lf 3473717) (lf 1333091880732491784))) (node (node (lf 11074117765) (lf 3557187603) (lf 1007723) (lf 3252619)) (node (lf 1220755) (lf 4228341815) (lf 811059) (lf 15301640227)) (node (lf 55528894341157) (lf 15906513101) (lf 3449251) (lf 15436873830)) (node (lf 483373) (lf 14899962010) (lf 3178821) (lf 483373))) (node (node (lf 11208302727) (lf 101167217803412) (lf 132507057823949) (lf 3359103)) (node (lf 118208171532435) (lf 1459221259950268420) (lf 3080313) (lf 117659019165736)) (node (lf 1368103) (lf 16040730831) (lf 3522841) (lf 138553901154406)) (node (lf 7315234853) (lf 141302345441489) (lf 3457359) (lf 7315234853))) (node (node (lf 92368171745412) (lf 136901614297257) (lf 7449927759) (lf 1179755)) (node (lf 14698373275) (lf 963883583311200390) (lf 1711436586065559612) (lf 15772057652)) (node (lf 100616656707719) (lf 132506252353681) (lf 3424553) (lf 100616656707719)) (node (lf 4228243471) (lf 130307766132933) (lf 3211615) (lf 4228243471)))) (node (node (node (lf 1597587) (lf 11216124826914795126824) (lf 136904835915945) (lf 3342701)) (node (lf 936845489248239752) (lf 12685107381) (lf 141303419314353) (lf 11274616867)) (node (lf 319523) (lf 1925327) (lf 141303889133792) (lf 16107724912)) (node (lf 101716705222821) (lf 15101272279) (lf 3424567) (lf 101716705222821))) (node (node (lf 13221798021) (lf 1482805) (lf 68727060930661) (lf 3449251)) (node (lf 1482901) (lf 105015844192430) (lf 2040023) (lf 1925155)) (node (lf 88255274378863047984037892) (lf 1062963875027648652) (lf 3383707) (lf 16644833400)) (node (lf 1925293) (lf 1826911) (lf 3375433) (lf 1925293))) (node (node (lf 11208417415) (lf 1396149973036711974) (lf 139104127590605) (lf 3473791)) (node (lf 188437) (lf 1026932878448541828) (lf 16711884985) (lf 11275165736)) (node (lf 56628540153895) (lf 16040845519) (lf 3293467) (lf 16644923512)) (node (lf 11611185293) (lf 140752589668560) (lf 3293521) (lf 11611185293))) (node (node (lf 11611021453) (lf 136351858475176) (lf 132507192058031) (lf 16912613500)) (node (lf 12684845197) (lf 180325276237892) (lf 140754468831420) (lf 13087719478)) (node (lf 127005875364007) (lf 5839151123) (lf 3195179) (lf 127005875364007)) (node (lf 12819243183) (lf 127558718357668) (lf 3342687) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 61029808136231) (lf 3424613)) (node (lf 148439304617999) (lf 12685107355) (lf 62129856946257) (lf 12215107638)) (node (lf 12617728140) (lf 745549) (lf 7449862207) (lf 12214689846)) (node (lf 1384489) (lf 14497120404) (lf 3457327) (lf 1384489))) (node (node (lf 4630585349) (lf 132503030833321) (lf 1080992019110461608) (lf 3408241)) (node (lf 10403094675) (lf 16980091053) (lf 9445818464107209818288) (lf 12215148598)) (node (lf 1351717) (lf 5436448837) (lf 3252619) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 6376104027) (lf 3391803) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 1387137825643986964) (lf 62129722466349) (lf 3219847)) (node (lf 3691175943) (lf 175926021685296) (lf 136354878636214) (lf 16643981347)) (node (lf 125905424130181) (lf 7449731143) (lf 3490067) (lf 131956697071716)) (node (lf 1925307) (lf 123710025195679) (lf 3162443) (lf 1925307))) (node (node (lf 73735) (lf 105015777091735) (lf 9298226494919463764140) (lf 12080775220)) (node (lf 155035032051730) (lf 5839052807) (lf 8389615675) (lf 100067638165556)) (node (lf 88859811120685952419553314) (lf 1513271052884099148) (lf 3326245) (lf 138555109113976)) (node (lf 1433647) (lf 1876069) (lf 3473751) (lf 1433647)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 1612349146650951718) (lf 3424615)) (node (lf 113811198713999) (lf 4094124085) (lf 1657386792662171696) (lf 15302115428)) (node (lf 855771350710796430) (lf 1486246157188972620) (lf 210014103650366) (lf 138550679928886)) (node (lf 1333091880732508196) (lf 52232641470535) (lf 3375413) (lf 1333091880732508196))) (node (node (lf 10000343173) (lf 1080961229026328744) (lf 893035) (lf 3506545)) (node (lf 3556941829) (lf 4228309039) (lf 1007699) (lf 14362632278)) (node (lf 55528894308389) (lf 7315497029) (lf 3326211) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 8255168603) (lf 3506497) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 103915996881045) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 47832446984199) (lf 6778626117) (lf 3080313) (lf 98967321215016)) (node (lf 6641602578041397330052) (lf 100949364644900102929432590) (lf 3375385) (lf 15772467302)) (node (lf 4094042157) (lf 122610245099679) (lf 3293515) (lf 4094042157))) (node (node (lf 335881) (lf 855785096552431766) (lf 62129856897071) (lf 1835152)) (node (lf 12550660251) (lf 118211393151111) (lf 68727732019293) (lf 125356405981236)) (node (lf 100617059377319) (lf 132506252353741) (lf 3326247) (lf 100617059377319)) (node (lf 4228243495) (lf 13134568224772871192612) (lf 3178845) (lf 4228243495)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 128108608659625) (lf 3178861)) (node (lf 936828446616682632) (lf 8389107765) (lf 132507192107217) (lf 16107421808)) (node (lf 999903581552427150) (lf 1925325) (lf 141303956250849) (lf 15436636262)) (node (lf 97318121824421) (lf 1540278906820018198) (lf 3522869) (lf 97318121824421))) (node (node (lf 13221601413) (lf 3959873587) (lf 1941739) (lf 3375481)) (node (lf 12147925139) (lf 4228309039) (lf 679987) (lf 15302156388)) (node (lf 55528357404677) (lf 15906480325) (lf 3482023) (lf 1835115)) (node (lf 10994736881380318609442) (lf 1567320846287716428) (lf 3227973) (lf 10994736881380318609442))) (node (node (lf 13355786375) (lf 103366241058964) (lf 132507057823917) (lf 3383707)) (node (lf 100615985488007) (lf 15369609413) (lf 17249018089) (lf 15033761832)) (node (lf 30239724216359) (lf 14027448463) (lf 3195163) (lf 16107044971)) (node (lf 7315365933) (lf 1153045214564909264) (lf 3178833) (lf 7315365933))) (node (node (lf 9731940485) (lf 136901614280873) (lf 7449927727) (lf 1925264)) (node (lf 981886983952621714) (lf 1035945575395639430) (lf 14020088513050138345532) (lf 131953475846196)) (node (lf 127005875314855) (lf 1080987069898670284) (lf 3457321) (lf 127005875314855)) (node (lf 7449600047) (lf 130307497435301) (lf 3244383) (lf 7449600047)))) (node (node (node (lf 873787397950718084) (lf 97318524493969) (lf 136905372803301) (lf 3211631)) (node (lf 1204243) (lf 16980091067) (lf 132506789224625) (lf 11275624488)) (node (lf 417827) (lf 1794243) (lf 3162371) (lf 16644595832)) (node (lf 128104984289445) (lf 16711885015) (lf 3473719) (lf 128104984289445))) (node (node (lf 7231862348606289805445) (lf 33538661834789) (lf 62129722662989) (lf 3473785)) (node (lf 12147925125) (lf 4228358193) (lf 2039991) (lf 1335403)) (node (lf 99517413531813) (lf 5436465223) (lf 3457287) (lf 16913268860)) (node (lf 1433763) (lf 6376087639) (lf 3408201) (lf 1433763))) (node (node (lf 13355901063) (lf 1396149973036711958) (lf 139104127590573) (lf 3539327)) (node (lf 1543675913) (lf 1630279) (lf 141303956054201) (lf 15771959336)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 3326235) (lf 16912449643)) (node (lf 15906218149) (lf 1153045214564909264) (lf 3227987) (lf 15906218149))) (node (node (lf 13758505101) (lf 136351858458792) (lf 132507191861423) (lf 1294371)) (node (lf 12684796045) (lf 1477224662940811272) (lf 17181941948) (lf 117659958689846)) (node (lf 6715398561535624495238) (lf 1522266157846519826) (lf 3244331) (lf 6715398561535624495238)) (node (lf 11879702671) (lf 129757741613220) (lf 3514795) (lf 11879702671))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 1612349146651181126) (lf 3457381)) (node (lf 87420906365063) (lf 12819325083) (lf 62129856946225) (lf 1597598)) (node (lf 12617678988) (lf 876621) (lf 210014909087838) (lf 15772074038)) (node (lf 26940786663461) (lf 1605780) (lf 3211569) (lf 26940786663461))) (node (node (lf 2483200005) (lf 132503030833297) (lf 1117020816129425576) (lf 3441009)) (node (lf 84672462880915) (lf 1135011022429913260) (lf 9445818464106941382832) (lf 1597475)) (node (lf 29140078370853) (lf 6241787981) (lf 3260675) (lf 14362173526)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 1543626759) (lf 1387141674136010772) (lf 68726792429645) (lf 3375485)) (node (lf 5838659591) (lf 1614019) (lf 2039929) (lf 16644333688)) (node (lf 99517413499013) (lf 5302181903) (lf 3522835) (lf 136354743648356)) (node (lf 1053944579064430754) (lf 123710025162959) (lf 3195211) (lf 1053944579064430754))) (node (node (lf 2751537159) (lf 12416639127) (lf 1957999) (lf 12214992950)) (node (lf 155037179535378) (lf 6912794631) (lf 1007707) (lf 13087703092)) (node (lf 88859811084653856798556166) (lf 132506252353743) (lf 3211559) (lf 88859811084653856798556166)) (node (lf 3288719399) (lf 59930162274341) (lf 3490135) (lf 3288719399)))) (node (node (node (lf 1335429) (lf 62125695688745) (lf 1071984270166769830) (lf 3457383)) (node (lf 96217938911367) (lf 8389107771) (lf 1657386792661942320) (lf 15436333158)) (node (lf 999886538786652302) (lf 1695949) (lf 141304224751857) (lf 14362894422)) (node (lf 1333088032240467976) (lf 52232641372183) (lf 3391797) (lf 1333088032240467976))) (node (node (lf 11074084997) (lf 3691421747) (lf 909419) (lf 3359091)) (node (lf 1243022085866012676) (lf 516151) (lf 1007667) (lf 1835043)) (node (lf 55528088969221) (lf 7315628109) (lf 3350935) (lf 138552827412566)) (node (lf 8560118009301034107016) (lf 6376087579) (lf 3522881) (lf 8560118009301034107016))) (node (node (lf 79187223900077411688054791) (lf 103366442524836) (lf 110016824868412175078228012) (lf 3473789)) (node (lf 10256777044238822162438) (lf 5167947781) (lf 3080313) (lf 100066832859176)) (node (lf 8412490009117514285188) (lf 14027448519) (lf 3408153) (lf 131956831289446)) (node (lf 7315267629) (lf 122609976598687) (lf 3342667) (lf 7315267629))) (node (node (lf 92918464454791) (lf 101717107974313) (lf 7584211023) (lf 15302000740)) (node (lf 14698143899) (lf 127008023044231) (lf 1711436586065690716) (lf 126455917625396)) (node (lf 96218610196615) (lf 123709085556881) (lf 3375401) (lf 96218610196615)) (node (lf 3154436111) (lf 1603336999258325028) (lf 3277149) (lf 3154436111)))) (node (node (node (lf 1597575) (lf 7583703085) (lf 136905372803303) (lf 3244397)) (node (lf 936845489248256140) (lf 8389107757) (lf 132507057660081) (lf 16644292728)) (node (lf 1335331) (lf 1695939) (lf 141304157634800) (lf 1597547)) (node (lf 101716705222823) (lf 1540282755446259734) (lf 3359031) (lf 101716705222823))) (node (node (lf 11074183301) (lf 3691405331) (lf 1958123) (lf 3408249)) (node (lf 12147925125) (lf 105015911309471) (lf 1666398938913718322) (lf 15435874339)) (node (lf 55528894275589) (lf 13758931085) (lf 3514795) (lf 1925344)) (node (lf 1433773) (lf 191321265094732) (lf 3293509) (lf 1433773))) (node (node (lf 11208351879) (lf 846777897163456660) (lf 139104396091597) (lf 3408255)) (node (lf 118208171532423) (lf 13758931077) (lf 17249018041) (lf 125355600674856)) (node (lf 56628003282983) (lf 16040714439) (lf 3244315) (lf 16108052592)) (node (lf 11879686309) (lf 123709958062288) (lf 3211601) (lf 11879686309))) (node (node (lf 95117487743109) (lf 101717040857256) (lf 110620845065368920025317422) (lf 16107307120)) (node (lf 10403094669) (lf 5436399685) (lf 1711436585126035516) (lf 136351522422836)) (node (lf 127004935774343) (lf 1080978823360118928) (lf 3522857) (lf 127004935774343)) (node (lf 91277957943850287122137102) (lf 129757943210180) (lf 3293535) (lf 91277957943850287122137102)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 132506789388457) (lf 3285391)) (node (lf 1543675923) (lf 12685058221) (lf 9445818464107210014928) (lf 12080021539)) (node (lf 811043) (lf 1925339) (lf 3187075) (lf 16913031292)) (node (lf 101716168319113) (lf 16711950553) (lf 3506487) (lf 101716168319113))) (node (node (lf 1105927) (lf 33538661720085) (lf 62129722662957) (lf 3506553)) (node (lf 1237015) (lf 516157) (lf 1892567) (lf 1925283)) (node (lf 125905692598437) (lf 6376005711) (lf 3244303) (lf 126459138850916)) (node (lf 1532079) (lf 6376054863) (lf 3424585) (lf 1532079))) (node (node (lf 7305658333200028598407) (lf 1396146124410372118) (lf 130307497500845) (lf 1294480)) (node (lf 188425) (lf 5839118407) (lf 1153058409375531192) (lf 131952670539816)) (node (lf 56628540203047) (lf 1712209) (lf 3178789) (lf 16913358972)) (node (lf 15906349229) (lf 140752589619408) (lf 3359063) (lf 15906349229))) (node (node (lf 11610988677) (lf 4228358203) (lf 1080995317913796814) (lf 1335454)) (node (lf 103364428988556) (lf 180324605132808) (lf 16980476092) (lf 15033876534)) (node (lf 8486322024707362447522) (lf 14564237461) (lf 3309867) (lf 8486322024707362447522)) (node (lf 16040468655) (lf 1062977070777794724) (lf 3195235) (lf 16040468655))))) (node (node (node (node (lf 1161947396767268868) (lf 8781505959783715618958) (lf 1612349146651181094) (lf 3359079)) (node (lf 96217938927759) (lf 104466222637210) (lf 62129856716849) (lf 14362591318)) (node (lf 105014032031887) (lf 745551) (lf 210014909087806) (lf 131953610063926)) (node (lf 26940786663433) (lf 14497120404) (lf 3195187) (lf 26940786663433))) (node (node (lf 4630683653) (lf 132503030800529) (lf 1117024664621465768) (lf 3457393)) (node (lf 1220629) (lf 1564735) (lf 9445818463007429755056) (lf 1597603)) (node (lf 55528357437477) (lf 7315529805) (lf 3293443) (lf 15772336214)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 3375425) (lf 8560081976655523119240))) (node (node (lf 2617434119) (lf 103916265447573) (lf 68726792429613) (lf 3391869)) (node (lf 5838921751) (lf 1630403) (lf 3080313) (lf 16912449571)) (node (lf 125906229502117) (lf 7449862223) (lf 3277077) (lf 138553766936676)) (node (lf 1417261) (lf 123710025162911) (lf 3244363) (lf 1417261))) (node (node (lf 2751537157) (lf 12819292327) (lf 7584211047) (lf 1597584)) (node (lf 155037179789339) (lf 56630687948871) (lf 1007675) (lf 117659824472116)) (node (lf 88859811120682653817520134) (lf 123709085573265) (lf 3227943) (lf 88859811120682653817520134)) (node (lf 4228259887) (lf 1603340847750594628) (lf 3539287) (lf 4228259887)))) (node (node (node (lf 1597573) (lf 7583703087) (lf 132506789404901) (lf 3506535)) (node (lf 113811198828687) (lf 68723570860085) (lf 1657386792527724592) (lf 1294443)) (node (lf 999903581552459926) (lf 1679555) (lf 141304224751841) (lf 1835203)) (node (lf 1333091880732508168) (lf 1540282755446358086) (lf 3424565) (lf 1333091880732508168))) (node (node (lf 13221568645) (lf 3959857203) (lf 876643) (lf 3391859)) (node (lf 12147925139) (lf 516143) (lf 811091) (lf 1835171)) (node (lf 29140078338053) (lf 14027432133) (lf 3416479) (lf 15302656100)) (node (lf 385069) (lf 104576584825608357357961242) (lf 3547567) (lf 385069))) (node (node (lf 10134560903) (lf 103366442524820) (lf 139104396091621) (lf 3539325)) (node (lf 100615985488019) (lf 6778560517) (lf 3080313) (lf 13087604776)) (node (lf 8412526040113556504708) (lf 14966989007) (lf 3490073) (lf 136354877866086)) (node (lf 4094009381) (lf 141302345490649) (lf 3359055) (lf 4094009381))) (node (node (lf 92918464454789) (lf 136901614297269) (lf 7584210991) (lf 15436218470)) (node (lf 14698111123) (lf 1035945575865442498) (lf 1711436586065690684) (lf 12080472116)) (node (lf 127005338443943) (lf 132505178579089) (lf 3408169) (lf 127005338443943)) (node (lf 7449468967) (lf 1603340847750348836) (lf 3293533) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 7583703081) (lf 132506789404841) (lf 3309933)) (node (lf 936845489248256136) (lf 68723570810925) (lf 141303419314385) (lf 16912728188)) (node (lf 303139) (lf 1794255) (lf 141304157634784) (lf 1925315)) (node (lf 128104984289447) (lf 999917878962077846) (lf 3408183) (lf 128104984289447))) (node (node (lf 13221666949) (lf 92484965266054652776169490) (lf 1941613) (lf 3424633)) (node (lf 1220741) (lf 105015642808479) (lf 2040039) (lf 15436374118)) (node (lf 88253503491431971867082756) (lf 15906480269) (lf 3547567) (lf 16107962480)) (node (lf 1417379) (lf 191323345494092) (lf 3342661) (lf 1417379))) (node (node (lf 13355835527) (lf 1499191) (lf 139104396091565) (lf 3441023)) (node (lf 118209782210711) (lf 15369543813) (lf 16712016057) (lf 126455112319016)) (node (lf 30239321546759) (lf 13893165199) (lf 3277083) (lf 16643981419)) (node (lf 12684992677) (lf 140752589668568) (lf 3244369) (lf 12684992677))) (node (node (lf 112709673787525) (lf 136351858475188) (lf 132507192058063) (lf 16644178040)) (node (lf 12684845205) (lf 5436399625) (lf 17181941996) (lf 138550545711156)) (node (lf 100617059360903) (lf 6107619411) (lf 3162411) (lf 100617059360903)) (node (lf 11879702695) (lf 129757943210148) (lf 3318163) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 132503030849681) (lf 136904835899561) (lf 3342703)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 9445818464107210014896) (lf 12080930868)) (node (lf 1351843) (lf 1053962173398220994) (lf 3195139) (lf 15034138710)) (node (lf 128105521225897) (lf 136354476007638) (lf 3522871) (lf 128105521225897))) (node (node (lf 1543577607) (lf 1387141674136125476) (lf 68727060930637) (lf 3539321)) (node (lf 3691175955) (lf 516145) (lf 1892535) (lf 16107044899)) (node (lf 99517145063557) (lf 7449747535) (lf 3326223) (lf 15301697636)) (node (lf 1925295) (lf 1576312102422495310) (lf 3457353) (lf 1925295))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 8855504637150434525356) (lf 1335440)) (node (lf 172041) (lf 6912860231) (lf 1024123) (lf 136350717116456)) (node (lf 56628540137479) (lf 7583965263) (lf 3227941) (lf 136355548954736)) (node (lf 15906218125) (lf 6913040483) (lf 3408215) (lf 15906218125))) (node (node (lf 13758472325) (lf 4094124083) (lf 1076488969238724782) (lf 11275583528)) (node (lf 10335977612) (lf 180325276237832) (lf 140754468831420) (lf 125356540198966)) (node (lf 8486285992611741450374) (lf 1769668) (lf 3326251) (lf 8486285992611741450374)) (node (lf 11745419407) (lf 1892455) (lf 3375461) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9523b2c2e1071d 0x51605a8145053a 0x142212ac4df0a11 0x16c1ad47678956) (w 0x7f407983c90226 0x1802079c1bd03f2 0x180631181fd8c92 0x16522eec6530bb9)) (q (w 0x192432347698ca6 0xacc0a982588ed7 0x15742bd81390366 0x146c290851d0a46) (w 0x119c283476d800e 0x1dc6256825a8edf 0x195c2ce87738a12 0x17842f285310a6a))) (q (q (w 0xf241e1831e8a63 0x1dd625983908a6b 0x19423bbc22d04b5 0x1dac31147798ca6) (w 0x1012311c48909da 0x194c319477b87be 0x16a23bec4cb0ca2 0x190c2e2477f8c92)) (q (w 0x14e431684b48f03 0x163e31c858e8c5b 0x1e0e30686290bc5 0x16323c2c7690b15) (w 0x137c282477f8efe 0x1e2600f82428f0f 0xe3c3c5c4ab0a09 0x1e3e31a84cc8f1b)))) (q (q (q (w 0x137c28347918a5e 0x5043a081c48f27 0x14223cac11f0276 0x1e6626f8797855a) (w 0x17c42a9c6430aa5 0x1e463c8858c8f37 0x7b412c479d8486 0x8b412141ed83e2)) (q (w 0x1e7e329862083e3 0x15223d0c44f09fd 0x17dc2e545298a52 0x15260d9830b0afa) (w 0x1e323d1c0b3049d 0x13ea1a2c3450692 0x14b42bf43498512 0x192431a457f8366))) (q (q (w 0x1d9c1c7478d8b1a 0x1e9e25883ec8f4b 0x142a3d4c2a109f5 0x19242c647ab88ce) (w 0x1b1438d801a8f5b 0x1ebe074801a8e37 0x9aa3d8c2a1049d 0x2e43d847b382d6)) (q (w 0x1ede21b84fe8f6b 0x181a3dcc6390c6d 0x12b428447bb8ca6 0x1efe1e3867e8f7b) (w 0x19422bec57d0365 0x1e7e28386518f3e 0x189c26485330c75 0xd561aa847e8a67))))) (q (q (q (q (w 0x1012077c0ef0761 0xf7c23385390c0e 0x1f0e3b383908f83 0x1a1633e86850035) (w 0x192a2c7c58f0c95 0x137c27847c58c72 0x1f2626f84ee8f8f 0x1da432247cb886e)) (q (w 0x1f3e15682588f9b 0x186a29cc5390b2a 0x11d42cac30b0f02 0x178631c85e08fa3) (w 0x16f23e9c38f0cae 0x18e42cc47d58c72 0x14823ebc6570b33 0x1f66003857b0c62))) (q (q (w 0x8fa2b8c6390ae1 0x18c42e347db845a 0x1f7e25483e88fbb 0x9623f0c0ed0761) (w 0x8b412c47e38962 0xa6c15181c48fcb 0x43414282b88fcf 0x14b429542858226)) (q (w 0x14b62fd85e48a57 0x137c27645e58b3a 0x1fae15687e48fd3 0x1fb637f84390e0d) (w 0x63a3f7c0c704bd 0x179412e47f1842e 0x1fce22084ee8bcb 0x17ec2e047f58526)))) (q (q (q (w 0x1fde24284ee8b83 0xbfa2a8c5370aa1 0x148400347f980d6 0xd7425245218a46) (w 0x1fee075810e8a47 0x187a3fec06b05f9 0xcac27647ff8afe 0x15d629b85749003)) (q (w 0x7122cfc5370b3d 0x14dc2c9480382de 0x164e3ec81b28a6f 0x6ca3ecc1470499) (w 0x171c185457b8af6 0xa7414c81c48b8f 0x189e3148626900b 0x201e2c686490a99))) (q (q (w 0x93a404c1fd0add 0xa24126480b83ae 0x16fe31485be901b 0xfda407c06b0cc1) (w 0x1ef43e7481188b6 0x147428d80069027 0x1476035818c8a37 0xe4a2b9c6290ae5)) (q (w 0x3b418f45e58bca 0xbc616382f0902b 0x7cc23a82a90ffd 0x90a3ffc5050a12) (w 0x8b412e4817900e 0x206e05383809033 0x63240ec2d707f1 0x3a4080481f8256)))))) (q (q (q (q (q (w 0x208e03c80949043 0x191c12084ad09e1 0x1eba297c52f0b1a 0xdf4082810100e6) (w 0x191e11280948b1b 0x207a3d7c2d7070d 0x3a4052482580d6 0x13ca414c0b1104f)) (q (w 0x12b412044f389be 0x20b6329856c9057 0x17c2417c0ed0201 0xa922f8c30b0f02) (w 0x194424542838506 0x1e1412042a58a0a 0x43c1ab88148f03 0xd5e16385350226))) (q (q (w 0x1e161fc833307ed 0xfa240ac2c9070d 0x20ce12188318962 0x122a41ac06b031d) (w 0x12bc202479f8f3e 0xe741bf48378726 0x20ee04380969073 0x195a41ec4670a09)) (q (w 0x12a4276483f8c72 0x11cc2a4484187ce 0x18e4312484388e2 0x211e305848b108b) (w 0xac415983bb0a91 0x141419e83270882 0x195c246848b0a0e 0x182c32986390c42)))) (q (q (q (w 0x137c0ac840b0c0e 0x1884246484988ce 0x10e442384069097 0x122a423c3df08ce) (w 0x119c20246018c02 0x213e233848a909b 0x180a428c4a90809 0x20fc30546038c72)) (q (w 0x1bc429a8680907f 0x18a430645358dca 0xd941e283da8c1b 0x21561e083d690a7) (w 0x13ba303c82d0c0d 0x18a4302482d8872 0x16f642285bc8c0b 0x18da42bc087040d))) (q (q (w 0x1f1626384f10f8a 0x1774319485989be 0x216e17084c7072a 0x95242ec0eb050d) (w 0x3ac080485f8efa 0x218e233840690c3 0x102a295c52b000d 0x21c089486585c2)) (q (w 0x5260a4825090cf 0x131a434c3df080d 0x202c128486b8c66 0x18de42286369017) (w 0x21160a882a704d5 0x16b2436c2170ce9 0xdc404c45ad8b5e 0x21c61ef840890df))))) (q (q (q (q (w 0x18e4305487385c2 0x18e61f884f68c17 0x1f7618587dd0b65 0x47c01881d90299) (w 0x5f6090817c90eb 0x11f223fc43508fd 0xb1c177447d886a 0xb6616282d885df)) (q (w 0x6020bdc12102f5 0x4840bf41818242 0xb1e16382f282ff 0x1182179c43308bd) (w 0x10cc231445f8866 0x53608f814c88c3 0x53a0a5c11f0295 0x10d41aa414f823e))) (q (q (w 0x1136215844c86ab 0x59a225c42b0895 0x4640b041678232 0x5a608c816882c3) (w 0x5920b1c11902c5 0x46c11b41658232 0x4de08b8136846f 0xf82231c42d08e9)) (q (w 0x45c09c43e1885e 0xd161de83448273 0x3ca23ac42d1085 0xb142c640f383f6) (w 0x163608b876c83f7 0x1a293c527000d 0x1494003451f8a3e 0x13629d804c800f)))) (q (q (q (w 0x27a292c541013d 0x151404f453b8a86 0x15062bb81b2813f 0x7d20d9c5790365) (w 0x16040fa45438b06 0x15162c4823683eb 0xa0211bc587046d 0x168c14045778b42)) (q (w 0x15e62e1830a8503 0xc2a2c0c5c50615 0x172c18545838b92 0xc2e2e6830a8b0f) (w 0xd2a2c4c5cf0695 0x176c1bd434b8ba2 0xebe2f483ae86f7 0x12d21f0c5fd07c1))) (q (q (w 0x194c29244b58c5e 0x15de32985768a4b 0xa022c4c6530b11 0x192425a42818c92) (w 0x136314804c896b 0xd2a2a1c6290a85 0x17ec2a7434b8c52 0x14ee2fd853a8a9f)) (q (w 0x150204fc5af013d 0x19042bc45418c82 0x147e321851e8af3 0x8da0d9c6430365) (w 0x190c2c042378c86 0xf8632183e08b03 0x159a2afc6310abd 0x18c42d945678c62))))))) (q (q (q (q (q (q (w 0x151631885448b43 0x1a1bdc63106f5 0x18742c140078c3a 0x15662fb85588b07) (w 0x17622d1c5f70b69 0x17dc2f745af8bee 0x16d62fb85f48b67 0x161a293c5f70a4d)) (q (w 0x169429f45878bee 0x158e2d285628a7f 0x15aa2adc5a50ab5 0x1c5c00d456b8b4a) (w 0xc5618a801a8b4b 0x6a162c2c50035 0x1c5400d45c38d4a 0xc3e187801a8b8b))) (q (q (w 0x6a18dc31b0035 0x1c4400d45c98d9e 0x173638e801a8b97 0x6a2e7c7190035) (w 0x1be400d45d18e1a 0x176e389801a8bb3 0x6a2f4c70f0035 0x199c00d45ef8dca)) (q (w 0x6600c831e8037 0xc7a2fac6a7063d 0x5418f400f801e 0xc7e35e85f4802b) (w 0x170a2d2c6bd0b49 0x1aec2e245c3822a 0xf8608e83e08b8b 0x172a2e4c69b0b91)))) (q (q (q (w 0x1b242e645cb8d66 0x173e36085ce8b9b 0x17622e8c6ab0ba1 0x1adc2ed45d98d46) (w 0x17a635785e88bb7 0x6a2f7c69f0bdd 0x44079401b8cbe 0x3ce09588328023)) (q (w 0x8fa2fac43707f5 0x164a2fbc12b0f4e 0x4a42fdc231045e 0x5322fec2450482) (w 0x1876128880b005a 0x17de3d681fd0bed 0x3c00a80190e35 0x20c411f46298eb2))) (q (q (w 0x192c29b86030c5f 0x4ac21c84ef0c9e 0x196c2cf825a8c07 0xbcc0ee84fa8c63) (w 0x13243c682408c83 0x1522324c22d0c87 0xfb421581cd0656 0xb84376465387d2)) (q (w 0xde417185208cbf 0x942333c391072a 0x190427b46a5827e 0x164430283e88c83) (w 0x4ac301823f0952 0xb241c246a78872 0x180c25686a68d7b 0x1a9e01a824c8c07))))) (q (q (q (q (w 0x1b3e0aa815b0b25 0xc2a372c0bf0a41 0x10b424546f98876 0x45c0c5470d8856) (w 0xf2c3f0470f8232 0x3a406880a48e23 0x185c22640a5815e 0x8d412d40d18b0e)) (q (w 0x18ea389c0bf046b 0x134626887158ae6 0x151a38bc4b304b5 0x7540a64007800e) (w 0x1c66035819083ab 0x2e41c0471d8246 0x1e361ef884c8edb 0x972418c4ad04b1))) (q (q (w 0x1e4048483382ae 0x10b42444843810a 0xfa4358484d8856 0x1b9243bc117023a) (w 0x2b407046e58186 0x21ee233848890f3 0xf9a3b9c7790ee5 0x13bc3ad487d8872)) (q (w 0x20b243fc42b0862 0xcc16c488189be 0x2e40828385066a 0xcd621884ec8067) (w 0x94a441c4e309e1 0x1fa243ac10510ea 0x7a428348858ed6 0x794418888783ce)))) (q (q (q (w 0x15e42e9483183ce 0x215e15b88568ba7 0x1022444c42f07d1 0x10ac19a488b8962) (w 0x46408b818c866b 0x223e1468882911b 0x210622283231081 0x1022003c0070159)) (q (w 0x181431d40ad8092 0x2b602380ac8c0b 0xfba448c3df07cd 0x94a1f7c329065a) (w 0x10b428248938542 0x1ac44648958862 0xaa42738508912f 0x226e1ef80ac9133))) (q (q (w 0xb12444c42b1111 0x542e5489d8072 0x64244fc00f0032 0x63a450c12d00ce) (w 0x1c540c848a389a2 0x170431e4715899e 0x229e2678301114b 0x2272454c0b90709)) (q (w 0x139c283489d823e 0x22b6306863a9157 0x22be04483690129 0x22c62c386170895) (w 0x224a459c61f08c5 0x542e848938172 0x22d63938019001e 0x1dca45bc0b910e9)))))) (q (q (q (q (q (w 0x181c0c747738ed2 0x22ee16782fc9173 0x25245ec2a70ecd 0x3c16c48bf80e6) (w 0x230e2cf86109183 0x14e60c685390ad9 0x1022409c7791025 0x22e61ef81591172)) (q (w 0x96a462c21f0129 0x1dca463c5a70ed2 0x1a9c1274773855a 0x23260ac88468d4f) (w 0x252465c07b0209 0x233e10f88cd810e 0x234605c8805049d 0x2322469c0850121))) (q (q (w 0x158c09b48c9842e 0x158e05c8252826f 0x2356165844507cd 0x96246bc33305b1) (w 0x97246cc2ab02ba 0x149c37288db82be 0x101246ec57d0af6 0xbe246fc33f0676)) (q (w 0xa4c27748e185b6 0x239605e826a91c7 0x188e23384df0c45 0xa9623384df0549) (w 0x1e7e21c84df0f3d 0x13da473c51109ed 0x10dc1fe48e9889e 0x5de0bb826a91d7)))) (q (q (q (w 0x23b623482df0809 0x536128880b0299 0x14aa405c46d0a09 0xc2c33380c1018a) (w 0xd142c448ef8b8e 0x177423682dd068b 0x1e0c20245898ef2 0x21f2479c39511e3)) (q (w 0x1e0c204487d87be 0x194632884888f07 0xe0247ac2c906fd 0x1eec41b48f78732) (w 0x7dc0bf48378bba 0x23ee2dc82fe91f3 0x1f6241fc83f0a0d 0x2d40a447d9853a))) (q (q (w 0x23fe1ef83e891fb 0x240626f877d0a0d 0x18ca481c0c70725 0x241e26589058ed2) (w 0x242e116890984b6 0x96a486c22d0481 0xa4c301490f855a 0xdfc01b83808c07)) (q (w 0x166c3068408806f 0x1fde3fb85069223 0x1816264860507cd 0x1444489c37107b1) (w 0x23e0478112922b 0x229626588a505f9 0xf6a047c3c9011d 0xe741c043db86ce))))) (q (q (q (q (w 0x246623c84a0922f 0x243a48dc44f07ed 0x31c12e491d845a 0x113c22a82d8923f) (w 0x18442cf87ce9243 0x242625689089247 0x117a492c4671201 0xf041d8492783be)) (q (w 0x24ae15682c29253 0x40a496c32f06fd 0xa543f9492f80f6 0x24c6063891c8fe7) (w 0x1232499c1dd08bd 0xa4c11f4935842e 0xdbc03d8098926f 0x24ee0a887ce9273))) (q (q (w 0x24f627e8437091d 0x5a23d0c5110f41 0x9b4127493f8ace 0x9b40a082509283) (w 0x25163ba825c9287 0x127a4a3c07b01fd 0x13fc3f38479043a 0x252e25e82f09293)) (q (w 0xe8c185494d881a 0xacc2a4494f865a 0xe40a549518562 0x254e1fa81d70073) (w 0x101420481ef02c1 0x255e21c860492ab 0x13f24acc0b904a1 0xa4c226495b8fce)))) (q (q (q (w 0x1dd412d444d8256 0x17743b480c712bb 0x17ee2fd824092bf 0x157c06588330271) (w 0x25862be857b0a4e 0xa5c11f81d109e9 0x1ab24b1c76b0f5a 0x46c49b4965873a)) (q (w 0x15cc4464937822e 0x259e15b867a911b 0x25a62e180d30cf5 0x25ae35c81151009) (w 0x47408c82e10811 0x1c3c404887692db 0x1a6435882170872 0x1ad2387c4190822))) (q (q (w 0x104c20e86bf10c6 0x47408c88970d32 0x18cc3dd863f0aea 0x1a9605d86a49013) (w 0x1ad44b684c10d51 0x10e434c86bf082e 0x1eec358889710ee 0x18cc404857503fa)) (q (w 0x1b0c263863f0c6a 0x134444b48098976 0x20243da86c689a3 0x9b43da480984da) (w 0x2024268869890ef 0x101a404c4bb0d86 0x6a244bc4c9115a 0x9a44b4813f0056)))))))) (q (q (q (q (q (q (q (w 0x28613688090142 0x9a6136896b0499 0x5ac13581f90349 0x284136880904d2) (w 0x5ac4b3826a83f3 0x5c405185c284d3 0x19ec15a826b050e 0x92c09d8269038a)) (q (w 0x45405081f9006a 0x170a050c26d0d72 0xadc13580cf01a6 0x94409f896b02d6) (w 0x19ec050826d049e 0x4564b686b48143 0x1b0a0fcc78b0721 0x28434c84bb09a2))) (q (q (w 0x92e48387ce8143 0x1a84134c11b0232 0x4643e742878142 0x241412e44d18236) (w 0x92c36145c3899a 0x1a8408d81190a1e 0x259426e424b8142 0x46c08c85388cf7)) (q (w 0x19ec1398699022e 0x1b0c05086a10496 0x9cc34c806b050e 0xa1c361824b0cf6) (w 0x1da408d87ce8497 0x464035818d0ada 0x14e605086a1022e 0x7f41f682c91071)))) (q (q (q (w 0x1ad435488730c12 0x107c20c84b90d62 0x1b0c12585390d32 0x47408b8119050e) (w 0x22342cd424b8d5a 0x51c408428780d6 0x1ac619582f88a73 0x1afa134c2690d85)) (q (w 0x141a35cc4150e1e 0x1a82387c2ad0fae 0x452268c0a109a2 0x12dc35a41158d72) (w 0x144c35f84670d73 0x137c15685070cf6 0x167c306865b022a 0x28435084d10b36))) (q (q (w 0x12e4354824b0d8e 0x31c143825c822b 0x46408a82730d32 0x1aa405086a10236) (w 0x46448f41158972 0x464431424b8236 0x454356411d823a 0x28605086a104d2)) (q (w 0x456206834d1299 0x28434e87ad126d 0x1ad2143c78f04d3 0x25b435c411d823a) (w 0xa1c36182690c12 0xa1e14487b684d3 0xd3619b81df05e5 0x1a7408b811b0f39))))) (q (q (q (q (w 0x1da43f544d18142 0xa2405382450b16 0x12ec27d83810d42 0x45c08c850f073a) (w 0x9a436380a10d3a 0x19ee14484fc8233 0x8fa08cc1190d59 0x86c41d46998f22)) (q (w 0xd3e1a783dc8d6b 0x144435f84bf0239 0x1a8431987bb0692 0x9a4363859f0496) (w 0x132c31f8537047e 0x28434e811b022e 0x28635681190d86 0x45e05084b90d51))) (q (q (w 0x129a08cc9070fc9 0x1ab208dc45506d6 0xe0405086a90732 0x45c36184d1014e) (w 0x45e19b89268143 0x4208ec42b129d 0x10ac0684011862e 0x92e0e7844c81a3)) (q (w 0x2522134c3bd0b11 0xc94420444d882e 0x9a61af826889a3 0x164a1a6c34d0209) (w 0x79c13e809d015a 0x9740c58243047e 0x167c2ba85370fca 0x16260508159045a)))) (q (q (q (w 0x16240c581cb047d 0x56411685750a6e 0x162611685370f12 0x25122c9c1350485) (w 0x148a34ec7690bba 0x3041c9452388ca 0x1aa617086a186f2 0x79c356c7e3080d)) (q (w 0xb8420241e783d2 0xbe235fc3df0d73 0x1b0e31e85c10d7a 0x227a363c0c701c1) (w 0x3041c847898e82 0x1e3e17083928f17 0x12bc165843b07cd 0x1e7616c83848f23))) (q (q (w 0x81423d82ef00b9 0x10e43ef882c840b 0x3c00c801a85df 0xf5a3dbc673002a) (w 0xdac1ec434f869e 0x7940f7848c8fbf 0x2026255880a8fc7 0x13c2405c39906fd)) (q (w 0x231c1614841852a 0x1522431c2ad045a 0xfb41f4832b087a 0xeec282488d8142) (w 0x2424283489f89ca 0xeec1de8548915b 0x16b416148c78142 0xd9c00749058c9e)))))) (q (q (q (q (q (w 0x2843ff490786da 0x212605088488fff 0x17f223ac0a108e9 0x28436745fd8142) (w 0x194e05086528d9f 0x147a28dc0a10a35 0x284295451f8142 0x148605085208a57)) (q (w 0x15f2293c0a10a4d 0x2842bf457d8142 0x15ee050857a8aff 0x6ca2a0c0a10a81) (w 0x28433341b38142 0x152605085488ccf 0x1b92003c0a1000d 0x28446e46e58142))) (q (q (w 0x23be05088ee91bb 0x17ea48fc0a112a1 0x2844b045fb8142 0x149c2b481648143) (w 0x17b62c185ec924f 0x58249bc5270af9 0x15824a2c5270ad2 0x5822b0c1390a4e)) (q (w 0x142a4a4c57b0ace 0x542f4494f877a 0x254639a8019001e 0x90a4b0c52b0615) (w 0xb40d249658256 0x77408249678356 0x48440141dd83be 0x15e42f583b49007)))) (q (q (q (w 0x904012856092d3 0xcf42444561847e 0x18cc3bc846d0a0a 0xe3a4b5c63b0c4e) (w 0x1a624b6c3bd05ba 0x9b4126496f8262 0x25ce0f4846292e3 0xe12352c26d0d49)) (q (w 0x15c432b40bb8176 0x564283818b12eb 0x96a4bbc4df08ce 0x13e24bcc22d018e) (w 0x14c17844f98866 0x25f6095819092f7 0x1d724bfc4cd0eb1 0x5643f2498189f2))) (q (q (w 0x261626f876e9307 0x1a423cfc4670f3d 0x130445a498781ae 0xbf40ac82e10e0a) (w 0x18f42ba85c1031e 0xc6418984cd0c7e 0x11042a44313863a 0x262625886b8863b)) (q (w 0x9aa4c5c159031d 0x1d724c3c705130e 0x97a4c6c755108e 0xb8417c498f8a06) (w 0x264e16d840c9323 0x1d724cac0c70d39 0x10cc27b499789fa 0xfdc01c83f49333))))) (q (q (q (q (w 0x127201cc4330372 0x10d439a851306e2 0xee41ea499b8866 0x1de425f87050f32) (w 0x14443ae84cb0c66 0x10d42198371093a 0x8a4115899b0eb2 0xa124cec1bf0372)) (q (w 0x16402a86910772 0x12fc382817b0f32 0x132c3198779081a 0xdc424e85110eba) (w 0x266c3ac84350866 0x6fc0dc82290456 0x16c02b828480b3 0x12f434882f100af))) (q (q (w 0xf3c18c81bf097e 0xdc424e8059133a 0x8a41158433086a 0x16639a81bf0372) (w 0x16e14482931301 0x18fc2d682091255 0x1d6425f87050992 0x6e41158059082a)) (q (w 0xf6439a417b837e 0x1d7415682550772 0x1de40bd828909f2 0x12fc38284c90c66) (w 0x105424c849b0eb2 0x6fc0dc822b00b2 0x5ee20c897e80b3 0x6fc3a0879507ed)))) (q (q (q (w 0x204a0e1c4330386 0xa1631f86330b3e 0x203449543cf8996 0x16410481950326) (w 0x240a20ac63f0b5a 0x167c063849b8e2e 0x13e631985dd0c7e 0x103434880571299)) (q (w 0xc640df8435082a 0xa4c4cb405784ae 0x10cc1618289082b 0x18fc37885ad0412) (w 0x15e15684cb00ae 0x1c5e14484330829 0x66c12684150de1 0x18fc2d682c30512))) (q (q (w 0x10cc02b819f02f6 0x15e15680590412 0x15e02b84b70eb1 0x15c0cdc4bf0e09) (w 0x17743bc87a480af 0x1d6415684cb0c66 0x1c9c25f8705096e 0xb6c02b83b905da)) (q (w 0x15940e781b285db 0x12a42728165111a 0x1e5c023846d08de 0x1dcc49588990a16) (w 0x82421482ad050a 0x15c1dc818307fe 0x18fc2d684130e82 0x18cc3bc863503fa))))))) (q (q (q (q (q (q (w 0x16420b875502f6 0x5ee15683ce80b3 0xbb618c82ed1295 0x1c1421a80590819) (w 0x5ec3ac4059897e 0x1c1402c8151096e 0xbb402b83b9097e 0x954144899680af)) (q (w 0xee410484330586 0x2524148896e80b3 0x226402c874103d6 0x1bc41fb8409015a) (w 0x6642d687bb0ef2 0x9ac31f863304da 0x12cc25780bd098e 0x10cc214838f072a))) (q (q (w 0xb8412b83b90306 0xe3c45e80570e96 0x131c31985dd0ef2 0x131439384c305c2) (w 0x5ee1dc80570e96 0x18cc2d6877900b1 0x1c1415684cb0c7e 0x152202cc17b0982)) (q (w 0xc9c0e988df11b2 0x22ac25684a909ca 0x119c3b7884f091a 0x15c3a582090852) (w 0xab43bc87bb0ed2 0x1d54113867282f7 0x824495817b82f6 0x18ec313863f0b5a)))) (q (q (q (w 0xbb625486b88333 0x1d5423383198ede 0x15c3a58673044e 0x1c9c1e7c7790f76) (w 0x10560cc87050982 0x1d2c23382e1106d 0x7442fd44c380ae 0x1bc42d28245003a)) (q (w 0x43c136808501d2 0x31406c826b0226 0x1d5442784c3017a 0x8242148673044e) (w 0x1a4415780570e96 0x1c9c20a82bd054e 0x189c0cc87050982 0x16431f863b0a6e))) (q (q (w 0x1dba02cc4cb0c66 0xab43824415855e 0x1e961c6825e8f2b 0xfa2406c0bd0f1d) (w 0x18ca409c1cf03a6 0x131c31d862702f6 0x16b410482ad0586 0x1d620bdc4c70c7e)) (q (w 0x1d92446c059073a 0x1d9e2ee87790ece 0xb0a446c88d0e69 0x1e7c3ae477f8efe) (w 0x1c9a45ec50f0eaa 0x218c063894b8972 0x1c1410486f10e2e 0x22f628988bc929b))))) (q (q (q (q (w 0x9cc0e184dd0e6a 0x12ec38282ad129a 0x223402b874b0412 0x1b3a02cc0590eb2) (w 0x1cd2446c22f0462 0x266c114494d8a26 0x6fc0dc80590456 0xd8c1ef88de8453)) (q (w 0x14841fe85d70e82 0x48c01482c90646 0x63c0c882fd02b6 0x10cc03586a90ff2) (w 0x15c3a582e10412 0x25be26087048baf 0x15d4104806b1316 0x15c3a584c90c7e))) (q (q (w 0x175c393497f8eb2 0x177431f857512fe 0x18f42e086330f76 0x120411487590992) (w 0x1b6c0df81b90456 0x222c3e7405980b2 0x1eec31f859f02b2 0xa542a442298c66)) (q (w 0x1c1403588b88baf 0x1d0436d82090976 0x6e411582e10836 0x15c3a58059037e) (w 0xab44c3488b9296 0x143c4cc48b9854e 0x122c39a84390eba 0x82435c87bb0c42)))) (q (q (q (w 0x119c20f874107be 0x16444584210eaa 0x222e4a580570e96 0x5ee445817b0eb1) (w 0xa2437881230499 0x15d449589830316 0x133c31f85ad0b3e 0x222c3ac82ad0412)) (q (w 0x1d2c0bd86db02b2 0x67c13c417b80ae 0x222c02c825702f6 0x1b6a4bfc96f02f7) (w 0xa241e7824d0e3a 0x18cc2d685750586 0x9ac15384cf0c7e 0x1c9c44587590412))) (q (q (w 0x89c212471d92fe 0x19cc26188fd0eaa 0x18cc06980cf0b4a 0x16402b84cf0d22) (w 0x25fc393888b0eb2 0xc4a38ec71d017a 0x2e41c282c900d6 0x1b6c02b874b0412)) (q (w 0x1c740cf888b0eb2 0xb5c3a0431380b2 0x90409580a7070a 0x20342d284b3047e) (w 0x9ec13580d3019e 0xa9c33982270db6 0x16b4104805b0586 0x18cc2ee863f0a6e)))))) (q (q (q (q (q (w 0x15c3a586f10992 0x1d644bf87270d22 0xc4c02c84991116 0x126615388e48627) (w 0x8ac0cf83cf0986 0x132431983130eaa 0x1d6402c81bf0372 0x1664bf87271116)) (q (w 0x16602c817b0e09 0x8a4142859f0f49 0x5ee0ac82ad0c7e 0x13040be419f899e) (w 0x65c0c983f68453 0x1bc20c9c0590866 0x1c5c0918261049a 0x62c02a81130512))) (q (q (w 0x1b6c0bf817d0586 0x1a4405e83b90a06 0x12bc3c7838f0326 0x21cc204840b0e82) (w 0x54410481bf05c2 0x18fc2ba85ad00b2 0x133c31987bb0bba 0x1c1202ac0570e96)) (q (w 0x6fc11484c10332 0x15c267863300b2 0x13fa02ac0550e4e 0x48c11f41998a22) (w 0x8ae23585488453 0x15c0df84bb0301 0x60602c80550eb2 0x1d64130c39d09b9)))) (q (q (q (w 0x1640ca819700aa 0x1d6410482ad117a 0x1c140cb81c300aa 0x1d2c02c818102e2) (w 0x218a0c0c73500ae 0x12ec02d8705018e 0x1d640c086f10412 0x1543ac894b00aa)) (q (w 0x144c287898c80b7 0x8240c987410e6a 0x1d640a880570e96 0x16e02d805900aa) (w 0x6fc02d84bb02f9 0x1543ac805700b2 0x15e21983f680ab 0x16621984f70eb9))) (q (q (w 0x8b412080a7122d 0x9cc37882930e0a 0x16e25d80590e6a 0x162c3b489791295) (w 0xab413986f100b6 0x15a02dc4bb0e0a 0x211c4bb87410246 0x12dc10b874b02b2)) (q (w 0x164156805b0db6 0x10d402a849f0eaa 0x98425d87050866 0x143c39a40598e6a) (w 0x6920bec05900b7 0x2742b041818246 0x8b44c1824104b6 0x1fac3f9882d02be))))) (q (q (q (q (w 0x14dc2cf84df0526 0x261432a876b0cb6 0x149c2b4409d855a 0xfa20cac9550327) (w 0x1e7c10b86db0302 0x7f402a83df0872 0x60626f876f0caa 0x1bc436d814100ad)) (q (w 0x60404e81590e82 0x196c2cf825f02a2 0x1cd428987550ede 0x1c1439382ad018e) (w 0x12dc25d84b90e96 0x5f43ae805909be 0x101a02bc05909aa 0x7f430588ff030a))) (q (q (w 0x5f6170878c80b3 0x20b424582bb0edd 0x18343b586210cb2 0x119c21c86090f76) (w 0x1afc4a5418189be 0x26643ae84670302 0x107c3a084210eaa 0x16c02b84190e96)) (q (w 0xbd4244405b8db6 0x19640fe862707ce 0x54445c89850caa 0x1e3435f88690e4e) (w 0x16c3ae84390302 0x1d043aa83df08ce 0x106420f84210e96 0x19ca02dc0570db6)))) (q (q (q (w 0x128c39a819786e2 0x10cc3aa8435037f 0x70e3aa894d00aa 0x98621e843b0a91) (w 0x1e6429887750c61 0xaee15680c7050b 0x108a189c35d07a9 0x16c0c18057096e)) (q (w 0x21221e7c1c30902 0x1c14393875d05c2 0x134c25d84b91332 0x16c0e182170852) (w 0x16e02b84110e96 0xf3a0e1c7d31079 0x6043c6405b80b6 0x12bc30586b88303))) (q (q (w 0x119c41e81c30cae 0x4ac11f41c385c2 0x16c26b8056879f 0x16e482882c80af) (w 0x5644c289751069 0x9021f3c217055a 0x2ac2c944118512 0xa3c14b86ce8847)) (q (w 0x90c11f801d0152 0x6e4091814b031a 0x11ae37886db0852 0xb42261c22f047d) (w 0x1282269c52b0b6e 0x1542198435032e 0xf1c1cc83d489af 0x18c06f85fa8a63))))))))) (q (q (q (q (q (q (q (q (w 0x1afc17f847300d2 0x10a4298872705c2 0x170431987bb0a6e 0x1dac27784470c7a) (w 0xa4c31f869109be 0x15c3ac84cb0c6a 0xe8c1d287648c63 0x237c29889690e4e)) (q (w 0xa4c42c86910c62 0x1eec2ee87350852 0x7f41ef88d50c66 0x15c3ac84cb0c6a) (w 0x1c5e1dd89608c63 0x14c439382e10d85 0x1d6426586910172 0xe3a38ec6f100ae))) (q (q (w 0x1e7e17083770776 0x17542c085310e4e 0x1c7446f83630d22 0x1d041ef88d50c62) (w 0x125c20b841d0e96 0x18d40fe842909ae 0x132c31987bb0bba 0x15c3ac87550e6a)) (q (w 0x135e2a08612892f 0x7411782110d9d 0x52c235818d0322 0xbf416483fb0246) (w 0x14c439382e10d52 0x10cc21481b90472 0x177431f85370aea 0x132c31e85c10c66)))) (q (q (q (w 0x1b6c03580570eb2 0x25a442c41b98d22 0xb8435e82fc88d7 0x1bc405c85310e4e) (w 0xffc21286910372 0x1d64265863d0b82 0x65c250806b00ae 0x1d5402a87350db6)) (q (w 0x6420dcc433086a 0x1c9a2eac1270422 0x221c298885f118e 0x6441f7822f057e) (w 0xa4c0958859047e 0x7f429b84df0852 0x175431987790c6a 0x132c31f857500d6))) (q (q (w 0xfbe34880570eb2 0x170418082c91151 0x1d64265806b0c7a 0x1d041f786f100ae) (w 0x154250874b081e 0x1d540cb8433086a 0x174c1b143ef8e6a 0xd8c1dd85d28c63)) (q (w 0x14122e9c4290ffe 0x1c9c2e9833f067a 0x1a441f784d10a62 0x1d2c20787410baa) (w 0x1ac0cb84a10372 0x1dac3bc84970db6 0x18d4319857503fa 0x1cd426f84cb0c7e))))) (q (q (q (q (w 0x1d5402a8433086a 0x20a20cbc0570eb2 0xba443841b9819e 0x65c0df43ef82b6) (w 0x1d5402a8433086a 0x1d542888734832f 0x10d40df81970eba 0x65e3aa80550866)) (q (w 0xe3a0dfc2a91155 0x13f221ac33b1012 0x10cc01c84978542 0x125e21984968073) (w 0x109c144892b0335 0x4ac3a0803909fa 0x1ac0c884970de2 0x15d42d684810866))) (q (q (w 0x15c3ac84cf0c7e 0xe60cb86db042e 0x18cc3bc87990335 0x66e02b8759099e) (w 0xa3446384bd0e4d 0x10fc23785030586 0x16b4214848f091a 0x85c31d86270c7e)) (q (w 0x18d43b584df0fe6 0x15c3ac8197099e 0x1c761ae83d88ba7 0x66e0cd83b90ba6) (w 0x20f424683b90e39 0x1de40cd874b08ce 0x133c31d86270c66 0x1b6c10b80570eb2)))) (q (q (q (w 0x1d7428a84df032e 0x65c39a84810072 0x56428e403980ae 0xcf4236848c8337) (w 0x174e19289688a3b 0x1bc236dc06b0601 0x7ac0c74755892e 0x15ec0ab85208f4b)) (q (w 0x202610b848e8fa7 0x13b2406c2170585 0x14aa414c4e10746 0x13ba423c0c1018a) (w 0x1d2a424c4e3051e 0x22e6233888b897e 0x189c0cb88bd891a 0x15c3ac84cf0c76))) (q (q (w 0x139441e888a91cb 0x91247ec779032e 0x152447780ab025e 0x239421a83610852) (w 0x65c15e84970de2 0x18fc29b82a9055e 0x18cc47e87790bba 0x1c1402b8759099e)) (q (w 0x22e43824435855a 0x18cc3bc895f0a16 0x15c3ac81970996 0x22f221ac75d086a) (w 0x1bc039809906ba 0x19cc07480850b4a 0x65c02a810f0226 0x189c1e380d70072)))))) (q (q (q (q (q (w 0x15c3ac84cb0c76 0xa9c15687050d22 0x19ee33d82c29173 0x10cc267863f0b5a) (w 0x15ea45ec0570eb2 0x22e445e48e588de 0x1d7439a84350e4e 0x3144a48406886b)) (q (w 0x119c41e81f90952 0x10a415488b99116 0x1eec2ee8183032e 0xe426586330ef2) (w 0x22f612b80570eb2 0x22e247ec2ad0e0a 0x60c0cb84291132 0x1c143bc87bb0bba))) (q (q (w 0xe4265863312be 0x83c47e80570eb2 0x25ba45cc197042a 0x12f43a548fd855a) (w 0x18cc3bc850b08ce 0x65c02b87590996 0x72c2a4474b91fa 0x22e43a5872691fb)) (q (w 0x1fcc45e4435886a 0xaec26f82af0e0a 0x65c26586350ed6 0x95421a80570eb2) (w 0x10d426586330ef2 0x20f23a5c0570eb2 0x217c21a48b989be 0x1c9a21ac0570eb2)))) (q (q (q (w 0x1d2e3ca874b0982 0x10d23cac2150585 0x73424444358e96 0xb8c290474b891a) (w 0x3640558393117b 0x8fc12284b30462 0x1bc42e3854903a2 0x12342458497064e)) (q (w 0x14dc0cb8429057e 0x189c31985dd0c7e 0x15c3ac84cf0c76 0xaa421984fd0512) (w 0xeec1de8503055e 0x3942bb4905886a 0x15242ab84e7045e 0xbfa2abc4290b06))) (q (q (w 0xa022bbc36105c6 0x15ec07284e7045e 0x155c2bb85210aaa 0x10a405580df0152) (w 0x10d41dd83bd032e 0x1bc421984fd0512 0x1dbc4454555892e 0x1bc42aa8241095a)) (q (w 0xb0c10a820f092e 0x10cc27e8289120a 0x16b431a875d032e 0x18cc3bc863f0a6e) (w 0x1d64267863d0b82 0x25e43aa449780ae 0x167c24b8705055a 0x15c3ac84cf0c7e))))) (q (q (q (q (w 0x1b446944978eba 0x19cc07d80b10b4a 0xe0401c80550d22 0x1c9c1cc84fd006e) (w 0x1cd43ae8433092e 0x1d0409182ee80ab 0x25044a182510512 0x65c02a803904da)) (q (w 0x159207dc76b03fa 0x59411982ef8366 0x96c237804b0867 0x13e44c2890104be) (w 0x10a426f82ad0fe6 0x65c02a80390306 0x18fc2cf80570eb2 0x18cc3bc86350ed6))) (q (q (w 0x3ee05c80fa8073 0x3ec38280c70071 0x15c3ac84cf0c6a 0x25a201cc7270de2) (w 0xeec42c84ef087e 0x10d421484df077a 0x1c9c26786350ed6 0xa4c02b8759032e)) (q (w 0x122201cc03900aa 0x1dac21f84ed064a 0x3ee31d86270c6a 0x120428a839907ad) (w 0x1cd427484350772 0x15c0cb80550072 0x15617781648073 0x15e15782a90af9)))) (q (q (q (w 0x119c0cbc8510edd 0x10a605b87ae85df 0x101a21ac15104bd 0x7cc20344978952) (w 0x61411f455583d6 0x167c29b82c30fca 0xab448541858b5a 0xf7c2c4818c8aaf)) (q (w 0x31407045778256 0x149c02b458980c2 0x14ac17483928b4b 0xeec44c4673908e) (w 0xe9c31646918616 0xd0e1a18786874f 0xd0a378c3bd071e 0xa8443a43438682))) (q (q (w 0x1c9e22384ee8e0b 0x6340c881e502d1 0xe4c025818c8e6b 0x141a030c0c500c2) (w 0x100c12f4741855a 0x14aa3acc8ad0eab 0x238a3aec30b05c6 0x9123d7c42b0862)) (q (w 0x1c9a428c2910262 0x85c3864727852a 0x21d649f857a8e1b 0x7e00f80250321) (w 0x912445c5650e69 0x242e09289058522 0x64249fc4e50615 0x11bc2854941839a))))))) (q (q (q (q (q (q (w 0x8b4092858c9287 0x21402e458d8256 0x139c13e850880bb 0x84c106857a9297) (w 0x130e14784c28427 0xbf24a6c03f05fd 0x1c1a032c2e300ca 0xfd24afc6fd0a22)) (q (w 0x32411a4961881e 0x71601c81c48193 0x201211ac0390fcd 0xe41ab47e78072) (w 0x3e01c800e86af 0x6200ac0390029 0xe446040198072 0x230601c88d0900b))) (q (q (w 0x256a226c0390899 0xe448348d18072 0xe601c8802920f 0xe4a401c32505f1) (w 0x17ba4adc0cb05c6 0x34c135496f801e 0x3c00c85d892eb 0x199448a870692ef)) (q (w 0x260600c85cc92ff 0x3c00c80150bb5 0x6400a896e9307 0x2556056895492df) (w 0x13d201dc0730075 0x104c1fc44f58526 0x3c00a8980930f 0x15840e482c29303)))) (q (q (q (w 0xa442be498d847e 0xf7c1f649978516 0x1e403d82f29333 0x17624cdc10509fa) (w 0x17624cec017001a 0x3ac07481c500fa 0x1f64ce81050202 0x2424c3c141130d)) (q (w 0x8d403e499d810e 0x3ac0e2407d8d46 0x4140808079133f 0x5044b849a1846a) (w 0xadc15a81c49347 0x75e0eb84fe856b 0x26961488131047d 0x7124bbc01512ed))) (q (q (w 0x25d2430c23510c2 0x34c2f4497582e2 0x11bc28349a7819e 0xe4c01f82fc9353) (w 0x170431985dd05c6 0x4ec15a403f8c7a 0xadc3d9413b92e2 0x5d420981a892e3)) (q (w 0x4ee150813a9357 0x25ba4d6c3250601 0x1f24d7c3c30792 0x103203ec16f02ea) (w 0x74411f49b18926 0x141c24282c29367 0xa4c27787f500ae 0x15c48049b589be))))) (q (q (q (q (w 0x141c4b982c2936f 0x14441b283d892e7 0xad43fd81c49373 0x26ee44382c28ff7) (w 0x1ada4dec46f0915 0x33c38d49bf897e 0x270e34a89c181a6 0x18a24e2c13d1021)) (q (w 0x240a4e3c36706da 0xdc41ee47838f06 0x18a24e5c5111393 0xf244dc49cd8792) (w 0x210e0368842939f 0x23ee13482dd11f5 0xfda4e8c51111d1 0x13724e9c44f083a))) (q (q (w 0x6924eac4210a26 0x26f24ebc16f0436 0x11bc49349d9910e 0x149a4edc50700d2) (w 0x210a4eec5e9007a 0x3e408848438442 0xc7621f831c93bf 0x122a4f0c009029d)) (q (w 0x249a4f1c48f067e 0xee415d49e583c6 0x18344c4825a93cf 0x1e3c2f385e30b3e) (w 0x179e15789ba8bc7 0x3824c4c20f1379 0x26f606289bb80c6 0x23ca4f4c4650819)))) (q (q (q (w 0x23aa479c3bd05ce 0x3a438d48eb8592 0x16b429b898c93d7 0x27be2c389b493db) (w 0x173241fc83f10d1 0x4124f8c0cf01a6 0x135c22549f3822e 0x1d9425488f089af)) (q (w 0xf72478c1c305c2 0x3b407f49f586d6 0x27a616d89e893ef 0x27e61dd84e50385) (w 0x4e22dec5bd0911 0x27ee12082430522 0x27f6110821b0389 0x123a478c46711e1))) (q (q (w 0x274c36049ff8582 0x4a42c64a01823e 0x280e25b87308b1b 0x1cd40c885670425) (w 0x281e1e18976940b 0x3ce122828701e5 0x129a143c80701c1 0x87c41d44a788aa)) (q (w 0x20ee42e81c4900f 0x11d24f4c15113d1 0x282628485050552 0xfda505c2b50225) (w 0x180447f4a0d881e 0x283e29389968c03 0xad441d4a1182a6 0x13da41dc4fd08b6)))))) (q (q (q (q (q (w 0xc9c0684a1388b2 0x2856198864081a3 0x13da50bc23509f5 0x34449a4a15942a) (w 0x116c0eb88109433 0x20461d680e683af 0xd7c134846d1095 0x8ae234822a9097)) (q (w 0x8fa50dc07b0671 0x1dfc1204a1d824a 0x15f250fc22d055a 0xe6401b4a21824a) (w 0x46e288811a9447 0x98218ec42b0639 0x10b411542618856 0x81623c82048457))) (q (q (w 0x23ea0f3c15d03cd 0x5cc03e48fb86be 0x5ce44a87fe80fb 0x13741f8803705b1) (w 0x13dc1ce837f0666 0x80410243f18a1e 0x81611a883a8403 0x12323ffc06b0d8d)) (q (w 0xf0c4e640d181a2 0x27360e9848a9077 0x1fee15a88670ff5 0x1792433c1290485) (w 0x1e0e06387830962 0xf62512c36707b1 0x125c3b74a279076 0x20ae15e882a9453)))) (q (q (q (w 0x2832515c3c307ad 0x113c226495392a6 0x280628884811402 0x28b60d8828b0ac1) (w 0x4ac3d681fd01e5 0x12fc25b870881e7 0x91409a85fa945f 0x3141c84a3190a2)) (q (w 0x149c4d489969467 0x24b45158788946b 0x28de1ee834f0d16 0xf5c340892d135d) (w 0x24b61ce850f07ba 0x1c2413a83f10df9 0x254c3d049af897e 0xf524a9c40f089e))) (q (q (w 0x12fc3844a3986ce 0x28f625b86f49477 0x129251fc0b10701 0x8bc12144a588f2) (w 0x4a439a4a05940a 0x14dc2ba8a048e6b 0x1cc05b8104940b 0x290e03586cc9483)) (q (w 0x17f44cb81290a4d 0x285c38381e3140a 0xffc07986ff12a6 0x242c38186a30c6a) (w 0x18fc29b86cd0dc6 0x1f8c193824a948b 0x15c0b482c31312 0x147c29386190aca))))) (q (q (q (q (w 0x28140c78129108e 0x304522895f042e 0x16244858a4301c2 0x1b3437187030dfa) (w 0x15d42a885ad097e 0x18ec313863f0a6e 0x5a61ff89af0996 0x257e1e480890225)) (q (w 0x6944b381db029d 0x76e1078a30829f 0x13f24b3c3610911 0x26be05b834d869a) (w 0x215a40ec1431039 0xcac4634a058436 0x1ef44d483ed07d2 0xfb625684b10476))) (q (q (w 0x26244a7889f0df1 0x211c290857b08de 0x214414583ed0b26 0xb0a37cc0c50182) (w 0x76e06286f903b6 0x7f431f85370b5a 0x189c31987790c6a 0xfb237cc4cb0c76)) (q (w 0xfb61228243045e 0x285c11383710949 0x265c51844a58a22 0x83c23781f49487) (w 0x14f40b380811486 0x1ee429385210ad2 0x24f2040c63f0a6e 0xe4c12082f70582)))) (q (q (q (w 0xffc04083790462 0x189c2ee863f0a6e 0x59e31982690c76 0x7d615782bd1461) (w 0x2040b382310821 0xfb4070802100c6 0x18d40fe83ff0df2 0x14dc42885510ef2)) (q (w 0x131c31982690c7e 0xddc27283ae8043 0xc2c21d89668103 0xb3c3d34167913e) (w 0x59a1d7c1350b26 0x4c429585fb08de 0xfb612082450462 0x199c1bb87910b8d))) (q (q (w 0xcbc16c44118722 0x18c0fa80208877 0x1c0c0c180e10043 0x18fc2a885370dfe) (w 0x105c38384cb0826 0x3142d286f88a7b 0x1c1c381853d0182 0x18d40fe83af082e)) (q (w 0x104c37f853710a2 0x8229ec4cb0c7e 0x38429b87030306 0x199425286ff0e0e) (w 0x18fc2a8853d0d46 0x8c451a40218996 0x91412182bd095a 0xb1405888608b27)))))))) (q (q (q (q (q (q (q (w 0x48c1fc89d71356 0x844e2881d0b26 0x1294383806900c6 0x1a8c070805f0cca) (w 0x18cc3bc85370e06 0x18fc2a886830a7a 0x46c4bb40218996 0x25fc4e782270786)) (q (w 0x149c02b86f90e0e 0x7f438183af0cca 0x31406086830c6a 0x132c31f853710a2) (w 0xa9c42e411b8dfe 0x8540e282350586 0x27ec09c89d70476 0x146c2c9855d0246))) (q (q (w 0x4e64e283e30306 0x231c1db80e30101 0xd842ac85b30b0e 0x10dc4c4848f132e) (w 0xa4414582c109fa 0x1762040c4e90512 0x218403680e38162 0x91409189d70352)) (q (w 0x1a0c38186a30102 0x38c03e43b78e0e 0x199434183b702ea 0x14dc3dc863304d2) (w 0x2714060863b0c4e 0x132c31f811b103a 0x2804383853d0042 0x1b8c29e80210236)))) (q (q (q (w 0x12fc26282770dfa 0x902010c169145e 0x31c2ab40e3845e 0x3244ed86c68237) (w 0x15443bc82e304be 0x18fc31984f90b3e 0x5a60638909098e 0x132c232899309f1)) (q (w 0xede0638779115a 0x105c34f84a50cc5 0x1da421a83b68a7b 0x14f437443b7818e) (w 0x46c15681690de6 0x21aa0b4c18307fe 0x5a40104435876e 0x14f64f481f882d3))) (q (q (w 0x1b2a2abc0b10bdd 0x18fc2a8811b0ffe 0x5a601081690996 0x2344075892f05e5) (w 0xbce110821b038a 0x1c6c2aec0b11041 0x26bc17981a302ea 0x90412182890246)) (q (w 0x1b1413b86770d2a 0x68e20c84170826 0xbcc38d809b0271 0x29040d481ad02ea) (w 0x90412182890246 0x1b14252875f0eae 0x9dc33b8695096e 0x169c32d81a3096e))))) (q (q (q (q (w 0x165c3b4859f0f5a 0x8b40b48257123a 0x8406380e100be 0x31c070806300d2) (w 0x1da448e409b8042 0x31c04d81398a96 0x12dc39c409b8042 0x5a451e81690136)) (q (w 0x16742a787fe8137 0x5d6063891d0dbe 0x1b4c3ff80c70271 0x95c13a817507e2) (w 0x4e60b4809b0042 0x95c13a83f10dd1 0x26c09c81690dea 0x85450f40218042))) (q (q (w 0x5bc50b409b8522 0x25ec20641398242 0x26e424a8493034e 0xbc20b4c41707b2) (w 0x26c44dc816913c2 0x1bfa0b4c41707b2 0x12fc3834175897e 0x9dc02981aa8347)) (q (w 0x82425f840d022a 0x68c244848f08ca 0x28ec265863b0c4e 0x13dc21b829b0072) (w 0x75c1ec835d09f6 0xe0201cc1750826 0x4561c48053873e 0x13dc32083330709)))) (q (q (q (w 0x6ae1f181a9814e 0x12fc34183c9140d 0x6ac0d480391426 0x12fc34140398042) (w 0xf0c25f89768357 0x13ec15189cf02d2 0xe240d584f708aa 0x45401c81391402)) (q (w 0x1b3201cc021014e 0x4ac3174139897e 0xa2421b81750272 0x14dc0fe84fb09ee) (w 0x254c265863f0c6a 0x1af436d41699476 0xd7431e85c1014e 0xb120bac13907b2))) (q (q (w 0xb4c18f80150032 0xf0c1c281ad85ae 0x29c0ba81ab0792 0x5d60d48a3b0996) (w 0x285a0d4c8050709 0x5a40ba417982f2 0x29c02941698042 0x841c4803902d2)) (q (w 0x14e10e814e8073 0xc02090c12102f1 0x53e1ae83d1102a 0xc0417f82cb0eb9) (w 0x5d611a834c82d3 0x20c0b182e30099 0xc2c29f856b0a56 0x1ad4336816906c2)))))) (q (q (q (q (q (w 0x1e72026c18303c6 0x1bc04a808380f6 0x199402680870436 0x29c0ba80df029e) (w 0x170431d80a90156 0x1c0c06c86a30c7a 0xef41dd86830996 0xb6c1ad404d8e0e)) (q (w 0x44400c83930406 0x8fc07480ef0966 0x25409185d900f6 0x1ad410d89d700da) (w 0x2040a78665010e 0x1c0c05480a701be 0x21841de83b90d06 0x134209881d138a))) (q (q (w 0x14dc3dc80a707fe 0x18f42e086330bba 0x364351863b0c4e 0x1a0c265863f0e0e) (w 0x1bfc209840c809b 0x7e420882db08ca 0x1f40268269072a 0x9dc38380d90d06)) (q (w 0x17743bc84bf0e06 0x132c31a863303fa 0xe428c80ab014e 0x122a026ca3b0042) (w 0x19428188c70656 0x15c2bd85270cce 0x49416182af0552 0x85c06f8191047a)))) (q (q (q (w 0x1c0c38386cd01b2 0x17742e08627097e 0x18f431d85ad0aea 0x2ac265863f0c66) (w 0x13451d80210152 0x1342888114809b 0xe601c8021014e 0xb42026c51f1115)) (q (w 0x12fc371407d8b62 0x156c07240398072 0xc2c14584e70502 0x26940f18361118e) (w 0x1d5c3a2817502d2 0xeec3d6875f0d8a 0x8a44eb40ef877a 0x104c4e288610102))) (q (q (w 0x1b143ab822d01de 0x16fc2cb87ad0b32 0x1a541de859b0c4e 0x1d7c0638677123a) (w 0x271c35a805f055a 0x1ce44d083b90fc2 0x1f0c36286950cee 0x196c2ce852d055a)) (q (w 0x46c063891d0b3e 0x6240ab8a1081df 0x218c2b9823d01be 0x1b7c48e82170b36) (w 0x3bc08d87570ebe 0x2a405580c7014e 0x11340b7805281df 0x105c2888a01142e))))) (q (q (q (q (w 0x4ac1a4823e80a7 0x14c36f89530e8a 0x165c3d687390a22 0x3bc08d86c5123a) (w 0xfaa029c0c7045a 0x1bac1308027004a 0x104c2588233124e 0x97c06489a90776)) (q (w 0xedc13482e304b6 0x167c0fe87790ee6 0x18fc31a863309f2 0xab448483ff098e) (w 0x1a077c183018e 0x97c064801f02ae 0x85c31f859f0aea 0x1bcc07786cb0996))) (q (q (w 0x10d2003c2ad018e 0x6ca077c2ad082e 0x118c035861b0baa 0x103c11981530dd6) (w 0x96c12f88ad077a 0x15d43bc8773076e 0x132c31f86330b3e 0x1c24080ef0d96)) (q (w 0x14c37a86ef055a 0x95c01083ff04ee 0x282003c039018e 0x1bf2010c12b024a) (w 0x12dc00340398976 0x29042ae89dc800f 0x14e3998289132e 0x82050c7d70f85)))) (q (q (q (w 0x31c3414021845a 0x140c130848a81df 0x58e15782a9057e 0x5e61dd83770721) (w 0x123c246844311c9 0x6262e3821306c2 0x6ae15981530fc9 0xe441bb86670311)) (q (w 0x7e6042809283af 0x1af2101c0cb1065 0x3cc2fb8213814e 0x8a62bf88b281e7) (w 0x170a178c77f079d 0xe3a179c22d02b2 0x31c179432b895e 0x167c2ee895c87d7))) (q (q (w 0x1066266863f0c66 0x13dc01b88d706fd 0x21cc303881e889b 0x113626c844c8927) (w 0x179412e84af1221 0x17ea24ac7830966 0xd2407944a5937a 0x1afc29187f881e7)) (q (w 0x1b2c21286ed0cbe 0x3cc31a43498dd6 0x13660ac8872884b 0x91409883af0949) (w 0x148e1e187e0894b 0x1252163c2c706b5 0x12560ac835b818e 0xd6e0ac82e106b5))))))) (q (q (q (q (q (q (w 0x1ffa29fc78112f1 0x91c27d455b902e 0x15ce22683f08ad7 0xdfa2c9c39d146d) (w 0x5642bb45998c72 0x26944a445778aea 0x16fe44d84b30b37 0x1afc42d876508e6)) (q (w 0x177431f853710e6 0x1de444c88950f76 0x1ba22e1c4cb0c66 0x87c0e245e58f52) (w 0x18be17087fc8bef 0x12ac47846398592 0x190636b81c38386 0x1af623482e70ef5))) (q (q (w 0x246237cc70d0ea5 0x2e4382421f843e 0x14140f984628e0b 0x16c628d85b08ebb) (w 0x1dce17088f505f9 0xb8425789550729 0x119c44f477f8eca 0x10b435f87488f03)) (q (w 0xbe401182d08f07 0x2a4295479185fe 0xe2c202479d8156 0x15dc37447a7895e) (w 0x1cc436986fd0e5e 0x136437545778e66 0x136636586e30dda 0x18fc2cf89310d99)))) (q (q (q (w 0x1cf41f586fe8faf 0x144426c87d7084a 0x18fc31987bb0aee 0x67c37e43eb8992) (w 0x1ea2212c7310da6 0xfac21284d98a22 0x113c473842487d7 0xc8c31843eb87d6)) (q (w 0x15de17e82ff084b 0x1dca3ebc3bd0776 0x13141c4839f00d6 0x1b4c264863d0b82) (w 0x26e40d448058e62 0x29c1dc87e10fbe 0xa2425285c30cfe 0x18fc29b85510a22))) (q (q (w 0x1b2c36c863503fa 0x1b5435f887303de 0x13ec26786330f76 0xfac28882570dae) (w 0x237c2bb43eb900a 0x1f5c3b284af06ee 0x15de170806b0ff2 0x144424080f30e7e)) (q (w 0x18cc3dd85dd0c6a 0x170e267863d0b82 0xb3c16182a90d9d 0x21c42ea87fd0412) (w 0x1bac1a4806b0d52 0x13142e186ef0cbe 0x18fc2ba85ad0a22 0x170431987bb0bba))))) (q (q (q (q (w 0x201426783eb0c7a 0x3cc39e43498512 0x13ea2e1c5110dda 0x14441f585c30692) (w 0x274440284cf0c6a 0x14ac3484349900a 0x175416788df0d9e 0xf7c1f788730f06)) (q (w 0x1ea41a443eb8646 0x1b521a4c8050a22 0x131c31987bb02fa 0xee40e145c38dba) (w 0xd242e145d587ae 0x15d41f587428b87 0x18cc3bc87bb0c7e 0x5f416843eb8992))) (q (q (w 0x56c014852b0b6e 0xfac10b818f0322 0x1aa431787f90646 0x18fc2ba82e100d6) (w 0x170431987bb0bba 0xd242e184c90c7a 0x170e0e8871887d7 0x213c24683270b01)) (q (w 0x25240b082150aca 0x1dbc15482af055a 0x102c44f84a9008e 0x9a423386b9106e) (w 0x1eec17086d90dba 0xa426946918ef2 0x20d40c8836102b6 0x1aa4035862f0ff2)))) (q (q (q (w 0x17742bb44d385c2 0x1be431e85c10f76 0x18cc31d86270d22 0x85c2694577899e) (w 0x170431386910aee 0x18f431d85750bba 0xf8c267863f0c66 0x1bb21f5c34907d6)) (q (w 0x1ac0c8812b0e0a 0x1b5c3a682170e7a 0xfac267863f0aea 0x23ac36d44d38692) (w 0x2f40eb45779012 0xaa4157826b118e 0x75e10b884b054e 0x8f407080c10101))) (q (q (w 0x24c438081d70586 0x9ec3768129024a 0x1ac10b884b0e92 0x11641fe40818dae) (w 0xf241e181ad1306 0xd84449808083af 0x6440a881230aee 0x189c269806b106a)) (q (w 0x15442ba85dd0b82 0x18ec3dc85ad0b3e 0x133c31f86330c7a 0xfac36b874d042e) (w 0x2061a484c5084e 0xd2635f850310b5 0x12d42b282310a3d 0xfae2aa850102c2)))))) (q (q (q (q (w 0xf7c17089550691 0x109e0e4884e87fb 0x25241308215109d 0x1af4434889f05d2) (w 0x1eec3bc86270f1a 0xaa423386330c76 0x1d6427c44d3855e 0x167c06382ad0a03)) (q (w 0x15de31987790c7e 0x141417484ad0b35 0xabc15488690ef6 0xe542df838e8b37) (w 0x177431f85370806 0x21422dfc6330f76 0xba41f589490156 0x140c434877b0f4e))) (q (q (w 0x1a4615782a907be 0x25d42f480b30f61 0x19aa059c26d0d4a 0x29c25283af00a6) (w 0x1aa435f84730702 0x15442628389073e 0x18d40fe863f0a6e 0x1ccc31987bb0bba)) (q (w 0x24da029c4cf0d12 0x11cc4d2889b0182 0x142c44c87bd0f86 0x1eec2ee863f0a6e) (w 0x1ef421186330ef2 0x18cc3bc863f0a6e 0x1abc09d80b28847 0x2cc02986e88167)))) (q (q (q (w 0x1cbc34485770dfa 0x26942d24053899e 0x2ce1c8877506f2 0x4ee29380d91485) (w 0x102417480b30182 0x14dc44a859b0b7e 0x1de43dd85dd0c7e 0xf7c26785770c66)) (q (w 0x1afa059c2af0552 0x2ac0fa44a58a06 0x2254059800103eb 0x1eec31f8537094a) (w 0x129626786330ef2 0x18cc3bc88950845 0x166e48a865c8847 0x166c1b587e10f6d))) (q (q (w 0xee448a89b907b2 0x129428884cf0846 0xff444d8192894b 0x22ea0c9c6a90692) (w 0xb840c9834980d2 0x18f42e087bb0306 0x64e26786330bba 0x1d9c1dc89150cc5)) (q (w 0x64c31985110f52 0x133c2bb8183094a 0x9020c9c08100a6 0x6cc28f82910156) (w 0x1dfc06284b30aca 0x18fc29b885b0eca 0x18cc2ee86a90f76 0x3fd899e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,139103724535895),(7,119860593524869),(8,68009752131199995640766599),(10,119860593524871),(12,119860593524883),(13,80274013601924),(15,1333091880732368901),(16,421967749017621098016838501415330152333316),(25,15302361269),(27,1769605),(28,16711942198),(29,7231862348606625349765),(31,1697904893777969159),(38,6003845798770920023015486570676228),(41,76472970814822140240257111),(42,262474118076930293647676858374),(43,222108462866476),(44,8539926918379562255679575762018345),(45,37783433377473434231472176),(46,59847953106111429574983815),(48,103374078441400680801665031),(50,1477228511097069575),(62,1747451636101980164),(64,1139537160837210199),(65,1026902088632868996),(71,8301967182757513912470),(77,508936998019768340),(78,563012082740944949),(79,130869245464505973024653331),(80,12618973617584331014166),(82,118209647992979),(86,1612345298024325127),(89,2454426608218790234637296436838404),(93,13154820229),(100,1396163717401862163),(104,61147003104704681321083656176239247404),(113,1387141674538803220),(119,100066162040855),(121,15385737618073372237865),(125,13909408048608216727629),(138,136354475442263),(139,138554573168781),(140,544969643463712806),(141,66526292402229),(142,1837528577726980174),(144,1153060608331407527),(155,15089670863666976956420),(156,127004867739688),(157,6247244631740375498513460335001604),(162,101167217877125),(164,1031425481885515909),(165,810742502202318980),(166,8412544059460069523588),(167,12102221661166785167368),(176,10846928735012546469894),(177,111225344823622337638809663),(178,10847144907794660253702),(179,8276169015705240427661283792969806),(180,54500498012690629842802972243997556740),(185,115456917283210310982418476),(186,9335133490563605872788),(187,7010591510958125006983),(188,188022595969046),(189,1697913690206429225),(190,1612350795918647383),(191,1035923583082487942),(192,563012082741321798),(194,130868507639794965915516969),(196,980559736458867315306297507881),(201,626470506145563361655533641815),(202,7261357683376656168054850616082436),(203,115465624150921100168577086),(204,1139543212715417788),(205,1333122118241820708),(207,544992185599582249),(209,131956898398262),(212,1026940575633997972),(213,1396146124611772457),(214,125908712800453),(217,1769972931565568044),(220,12282224787),(223,25636487227),(225,62129319952471),(226,102266259734690),(234,1026918033095172228),(235,5132024103423785283765667001262182),(237,34897455413007102669280750973878858113750692716564),(238,15906218132),(243,13209264929289064030255),(246,1396146124410445839),(248,1387138925356941332),(250,93091199274968273414832133),(252,7674561686727914750087),(253,65591494578024475350147206),(254,3416421),(256,72846599139315178533879943),(257,11437373169107428777991),(258,9335083926228693172383),(265,565269),(271,72846488539946319787450513),(276,277332120402588641210264829996),(277,34156250045217882449068076),(282,139100905914530),(283,14499402080404399087634),(293,110016271317446433922424869),(298,210015110283326),(304,34156176249234388490338350),(308,227056735150159),(320,126035017979635242799349786),(321,1135011022027194523),(322,4612109404625277739030),(323,169876023050248),(338,4612194984565821653040),(346,860288145685758111),(349,68725785681975),(354,887298196832829572),(355,589328980125787105439928926342),(364,125358017388676),(374,1612356293946564695),(375,14094924823110015828030),(376,30527664611779644701933609),(377,4464575966839457521686),(389,1837526928123871308),(391,923326993851793540),(393,123709958062161),(394,932334193106534532),(396,115465624150921100168716350),(397,986377388634980484),(398,37783101318059662709833774),(399,119860593524899),(405,1540285504695230534),(410,208915598762076),(417,210015110160455),(418,8377581055865370199753447348756550),(420,180326685523973),(421,128452427041132916653998094),(422,1139542662422429844),(423,140752589619407),(426,131407076188334),(427,8301953676907440758934),(429,56630687752233),(445,1787978535861379090),(467,15237452008780970213426),(471,13135468944695324999685),(475,124830151204858703735406647),(487,11363649245956354228265),(493,9445746397715736682641),(496,216060880781411),(499,563012082740944937),(501,38094378396539814428632836568517978798084811964420),(502,34897455347638490348993175048872957716204928155652),(503,13208332683068834127879),(504,139104932864184),(510,20106723626708900714279007904422281256),(520,59157582676319694354885823031039672324),(522,1720442135448969263),(524,4464535452035601326102),(529,113945058982873229133594677),(530,4132548103554900541509),(531,13577312604388663336997),(532,15369699461),(537,2150187974379703077300932383662086),(538,8560329648241446993975),(541,125358352932996),(549,13429734148748914294828),(550,1153060609539735737),(559,1135039063399170220),(560,1135037413527748780),(561,13503521126143398363182),(565,37783396452454043180695612),(570,4095641104608263618604),(574,131957436235982),(575,131407076245678),(585,31133566489221897969254408),(586,463918595073040425),(587,1612356293946564646),(588,828762947890700311),(589,103374594950228149008785430),(595,77380587593332631719747760),(602,1878068121400131634),(609,1387177408666705956),(616,14021128846212858519629),(617,7646748227065892949748493582778408),(619,277331515939669825596911108140),(620,139104395993269),(633,1711436585126035516),(634,1711436585126035509),(636,1697904892972613687),(640,7748813969080774874793317218312214),(653,213856219611140),(654,1657386791655301168),(655,216055242866692),(656,218254266122244),(657,15101288607),(658,124824616366432827151122451),(659,222652312633348),(660,3318039),(661,224851335888900),(662,3514711),(663,15385147558008749203476),(664,123709488234655),(665,3022969),(666,1013432525396541492),(667,3547445),(668,1139538264442970285),(669,129660319644891343849947155),(670,7748727289708029658852625431715862),(671,26296424243129542303432724),(672,1751958533056086060),(673,128452426897000134244352014),(674,14646976032994075500562),(676,32039854985043497118449708),(679,3514649),(680,3547417),(681,3219739),(682,1612345298024652847),(683,810729855536627764),(684,3318043),(685,26296165957184563393626132),(686,12617769107),(687,3252517),(688,6247229764068414440926157362839558),(689,12617949348),(691,3252519),(693,1153060605244383381),(696,3449129),(697,1153060609539735777),(698,3547433),(699,1697923586885083191),(700,1751958535203831884),(701,1783483730447679532),(702,1819512527466643500),(703,1842030525603495980),(704,1769972933713313868),(705,1806001730732277836),(707,1824016129241759820),(708,1261055727171174407),(710,6287809437951800097015480319098886),(711,3121461),(713,1153058409107169380),(714,1652879343401680972),(716,1153060608466002136),(719,3547447),(720,3252549),(721,3318085),(722,3910993494593413103620),(726,3547457),(727,3318097),(728,178671847522308),(729,3318109),(730,3318111),(734,1481746407194722384),(736,3514697),(737,1333125416306974761),(738,80273342496875),(739,1783483732595425356),(740,756685010740740136),(741,1026900988382969956),(742,1134987379439861884),(743,1080944183911415920),(744,963850593599782998),(745,477432693832425550),(746,9445746394410288734295),(747,309517049676330112222100930606),(748,819735405523927094),(749,1035908187637710950),(750,3383639),(752,3449175),(753,33249260460539738191224854),(754,140754468732980),(755,1720550987703746607),(756,123155101302916),(758,1571814550109012044),(759,810728206269186100),(760,1580821749363753036),(762,125907236061293),(763,8892168410377017901201),(765,6247244619348885847475056300572676),(766,6247244619348885847475057709973510),(768,34156213174254881670037540),(769,563012082606710825),(770,544994935318528068),(771,2941225),(773,3449191),(774,3481959),(782,8412544059460069523593),(785,4612194984565821636688),(787,3481969),(788,1117012568181407864),(790,1860053722890649650),(791,1477237308465381417),(792,4132548103554900541516),(795,3088753),(796,1477288986585784361),(800,8486258940772507901992),(801,544968543817842708),(803,8892267487367984693388),(804,544968543952085012),(808,1724940787072729168),(809,7220787912409933663545093641322532),(815,1035926876180766772),(819,14648255077280829849604),(825,123625283092460846325055492),(829,1441290984817672240),(834,86871217586308),(840,4650192709420493737073301971153363722022854696),(844,544968543817842724),(846,15237433991081509568534),(848,188022327394323),(850,100617462030469),(851,103366442524805),(852,188023401275411),(854,108210298332287599078989862),(856,1477240606530576454),(858,7674633757517367353480),(860,1612349146651181143),(863,1612349146651205719),(865,207267874603078),(867,1261055728110698504),(871,262474420308376188456381071364),(877,180325276221481),(882,218256749289476),(888,14094852772111974023247),(898,139103523217576),(902,202317723689001),(903,170982246301751),(904,14698602655),(905,170428463505427),(906,544961945942654984),(907,262472003526801257100560351236),(908,162730942472228),(909,1116972980930379896),(910,140752589668433),(915,1711436586065633325),(922,6004321182253595136336352428212229),(928,210014909087799),(933,1657386792661942317),(938,93695846661227923003334678),(942,945896811228035281817214500927),(946,1540287703718486098),(947,1860043277261791294),(948,3383607),(949,3416445),(950,1769653),(951,1720442135448969278),(952,1396183508611162134),(953,1477299431946248200),(955,1396149973036736534),(956,3383679),(957,1612349146651205702),(958,3137657),(960,1720437186975457367),(962,127558718431396),(963,210015110414430),(964,1026940575633997924),(965,1540282755446358035),(966,1612350795918647366),(967,1540287703248683030),(968,12102523333613684621382),(969,210015110414398),(970,1441214007326769197),(971,210014908956727),(972,210015110283319),(973,2875675),(974,224853684822022),(975,188023401308247),(976,1139543212245655740),(977,103366442524819),(978,10920756244804012417032),(979,13208364209366274596947),(980,17181941941),(981,1720437186975481918),(982,3416373),(983,208915598762037),(985,7010591510958125162646),(986,16980050101),(989,3383655),(990,210013029646387),(991,1013432526134640680),(992,1860048775424024646),(994,563017031751532604),(995,208915598639164),(996,208915598770236),(997,208923115102268),(998,3121463),(999,170427993702438),(1000,277332120402588647808677019694),(1001,2150079035656061487387155575750660),(1002,3449161),(1004,125906430894253),(1005,1387141674270367780),(1006,1463728159052120140),(1007,1153054010859307213),(1008,14899962015),(1009,1657386790648406055),(1010,1396149973036736550),(1011,103915996954786),(1012,208915598770268),(1013,170427993727014),(1014,8855464076159572877366),(1015,1396163717401862182),(1016,1333127614860410888),(1017,1711436586065731629),(1018,14020088513050473570349),(1019,945901042579129439503023308849),(1020,180325276237865),(1021,67102135271651103913197713),(1023,1261055728110870548),(1024,14020088513049064480837),(1025,1477231810236170308),(1027,8892267488468435869832),(1028,1657386792527724585),(1029,15101255876),(1030,1441214007326769193),(1031,11275468809),(1032,155037515333659),(1033,1603336999258267693),(1036,1396146124611698710),(1037,1769493),(1039,10920927384338228887560),(1041,936845491127328910),(1042,1333121018595975206),(1043,87421241950355),(1044,1711436585126060123),(1045,1387176309423513620),(1046,14020088513050473963580),(1047,120409141010580),(1048,1720545485649223727),(1050,162730942472230),(1051,15237506057473788264470),(1052,16711950532),(1053,9150598493085333971064),(1054,1720442135448969310),(1055,4501501006575768682534),(1056,1711436586065559597),(1057,779215654939140231),(1058,828762946816958503),(1059,224855966539780),(1060,1711436585125765173),(1061,62128246087728),(1062,202317723689040),(1063,1657386792527913008),(1064,1387164214124453908),(1065,9445818456959042117839),(1066,1153045214363582679),(1067,71937838568131166416920721),(1068,68727597662268),(1069,544992186069606422),(1070,104466222637215),(1071,68727597678654),(1072,9334836222201068511380),(1073,270246217769156630),(1074,1612349146651090982),(1075,11363433067675876753413),(1076,1612349146651205670),(1077,3375225),(1078,131951059410985),(1079,8892344050210917417096),(1080,1612345298226036774),(1082,262474118076966323544475885574),(1083,139100503318697),(1084,84634990209952006361120772),(1085,1657386792527913040),(1086,13134644792563942072388),(1087,208924121587772),(1088,1711436585461653564),(1089,1711436584052031547),(1090,229256563884124),(1091,210014908588079),(1092,195720251220004),(1094,262474420123940274566078980100),(1095,208915598639163),(1096,1603340847884836932),(1097,16980025508),(1098,25636462686),(1099,544996034964373542),(1100,25636356155),(1101,1612345298225651719),(1102,108312969494662),(1103,210014103625815),(1104,1333121018260430853),(1105,544961945942671368),(1106,66525151657992),(1107,66525822746632),(1108,1605813),(1109,210014103388219),(1110,14093857468346309992470),(1111,8892262985418564313228),(1112,277331515939669833294834925612),(1114,981902380337037398),(1115,125356943515816),(1116,1720443784716410974),(1118,1787976885586771972),(1119,936845489248256133),(1120,101167217885346),(1121,2941239),(1122,8892267488467496321164),(1123,32040039493016630860300332),(1124,4612194981816908046377),(1125,112712559526033),(1126,7674638264415529607308),(1127,8892267488468435869836),(1129,6493970066010503446663),(1130,1603350193599430733),(1132,1396172513025081391),(1133,11437445226701466550279),(1134,51509735027116656698627264127892078596),(1135,1612345298024800335),(1136,180333262274628),(1137,1711436586065690677),(1139,139104396083425),(1140,140754468872421),(1142,1612350795918622799),(1143,846783026873813153361980653572),(1145,4058747620859629395990),(1147,15101255828),(1148,1035925232349929606),(1149,62128246087688),(1150,262470492037476330044412796974),(1151,1603340847884836900),(1152,68727597809726),(1153,1540278906820018231),(1154,1387137825308442644),(1155,1013429776952729733),(1157,1387137825308483604),(1158,1387141674270367764),(1159,170427993702422),(1161,1153054010859307153),(1162,1139543211977195665),(1163,16711950484),(1165,1139543212447015076),(1166,170427993726998),(1167,32039854985043497454067756),(1168,1139543212782297220),(1169,197366028582950),(1170,563016481458937918),(1171,30829305680793252013326340),(1172,123709756727450),(1173,175925887426608),(1174,1139547610023362612),(1176,170430141227061),(1177,1135039063399170237),(1178,1657386792661942313),(1179,32038674249289996760563716),(1180,1085480221950484616),(1181,170435509936178),(1183,1837536275046449228),(1184,10920963408737201324040),(1185,1720437186371239983),(1186,16322195845417701916852228),(1187,112710277824657),(1188,262460819745340580137078677510),(1189,210013029638203),(1190,1477224662940442631),(1191,1720435536634175550),(1192,123159933731020),(1194,886453927976544622506294968343),(1195,4612231016111485501508),(1196,12349513892),(1197,1540278906819895303),(1199,8301967182756440096913),(1200,1085497268072390852),(1201,15385147558008279416877),(1202,11363649242107862130708),(1204,477432693832400972),(1205,1697924137312157775),(1206,188022327492687),(1207,981897982156111924),(1208,6789226074075533926550),(1209,7748786737422262079492633850789948),(1210,7010591510957722427527),(1212,1396163717401862197),(1214,10920927384338698674184),(1216,1135026966690889852),(1217,1035947774888738918),(1218,1720443784716410942),(1219,1040457421158785193),(1220,202317723697199),(1221,10920936392637465042952),(1222,53175367061161308051770947012514693126),(1223,11437481277489053745174),(1224,1477237308465479748),(1226,1860038328989442086),(1227,1819512527668027438),(1228,1603338098971279396),(1229,9335133490564545282193),(1230,6494042131301458346120),(1231,783720904035393691),(1232,9334836216703308955793),(1233,1031427681043259561),(1234,1387164214124494893),(1235,1008906932516479108),(1236,1720442135448633391),(1238,1477231810236153864),(1239,1139542662422429829),(1241,11363685274753373192237),(1242,1000371018179327175831755505717),(1243,14905532228038575341612),(1244,1139543211977195727),(1245,153933104447495),(1246,153937466523655),(1247,12282257510),(1248,9150409306713055330424),(1249,1116993323036344440),(1251,9150598490336890331256),(1252,1153054010859258001),(1253,1139543211977146513),(1254,13577312605485356417069),(1255,1139543211977072799),(1256,139104396026081),(1257,1139543212245196964),(1258,9187564039927108141225),(1260,14094969864054763257903),(1263,8191210156570761609357),(1265,1657386792527716400),(1266,52894267924096489921495044),(1267,122603935817783),(1268,1044962114592628775),(1269,9150301218121834332280),(1270,8782530965129594421658007711662086),(1271,63478344906698528809865811883142512693),(1272,9297983259302731743356),(1273,1135039063399039124),(1274,1153054010859258061),(1275,120407194763404),(1276,62129319927895),(1277,762659319474213650280250245124),(1278,837766848812695697),(1279,1657386792527724605),(1281,16711942246),(1282,71937838563624268254666897),(1284,115456917242673516021121068),(1285,67102135271651103913197710),(1286,1085497268072390820),(1287,32038784961280735921094660),(1289,140754468774093),(1290,1153060608935755985),(1291,140754468323490),(1292,61147003104704681321083656176239214633),(1293,1062963875027648657),(1294,11363464594523139973161),(1296,122105418752059091603234853),(1297,15101255813),(1298,1153045214564835473),(1299,77380403053821106177958008),(1300,115465624150921100168511526),(1301,1153045214363582623),(1302,762601289522239134035681099782),(1304,762603104460526585018107199494),(1305,1540282755446358023),(1308,1013431976446255249),(1309,136354944974902),(1311,1769619),(1312,12617654405),(1313,1000348642941862224893879418886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2694588,get4 s2694588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2694588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff41dc89150cd9 0xaa439f84cf0aee 0x273c3c444a5855e 0x1d9c1dc87df0fc2) (w 0x1a2c3d486eb094a 0x18cc02985110326 0x14e0408183099e 0x21a43bd82e91289)) (q (w 0x31417483948327 0x166e1bc878a894b 0x65617086a90329 0x2ac42b84650325) (w 0x28c40b5821b0152 0x16fe0c18289046a 0x1a4405984a503e9 0x18d431f85370ea6))) (q (q (w 0x15dc31987bb0bba 0xe2c1f540b3899e 0x222444a82e9026a 0x119c269878d10d2) (w 0x1eec31a81fd0166 0x133c2bb86330ef2 0x16fc33a40b387be 0x18cc3dd863f0a6e)) (q (w 0x1c1c3608753099e 0xde4060809e83eb 0x4d411d80e70a4e 0x28c41f485590516) (w 0x13f405384371486 0x18fc29b81f5069a 0xf7c267863503fa 0x8d204fc6930ea6)))) (q (q (q (w 0x29c1a68675140a 0x11940a8804101c2 0x314174819310e2 0x60c04f80050002) (w 0x18cc3dd863f0aa2 0x1a4c38386c1099e 0x1eec23986be8083 0x15dc02084cf0c66)) (q (w 0x60c05984230776 0x18cc3dd817d099e 0x21dc3794041899e 0x1040be809f8e0e) (w 0x133c31987bb0aee 0x2541ac89de8083 0x215c043835d08fa 0xafc336848d0436))) (q (q (w 0x18ec313823502d6 0x15dc37f868b0d66 0xa9c3a18467099e 0x10dc15f884e8167) (w 0x18ec31380b309fa 0x14c02084cf0e86 0xba441b40b38102 0x2cc18c4193818a)) (q (w 0x1d0c23387790f76 0x133c31980810082 0xbb4283404180a6 0x14e23387bb0ef2) (w 0x8542c08443109d 0x11c0b089490aca 0xb8413488370816 0x1de4233889f0f76))))) (q (q (q (q (w 0x131c31b82af0552 0x119c3dd86b9085e 0x5862bb84ce8167 0x81c100819d13a5) (w 0x87415b808d0f66 0x7d60b88389040a 0x1cdc059c0b300a5 0x10a42f489a703ea)) (q (w 0x13141c4839f147e 0x1a2437e86af0306 0x7d6267863302c2 0x28b211dc5030729) (w 0x1fec33a42a7845e 0x2f425485050772 0x1eec3bc88370d72 0x6d438386c105c2))) (q (q (w 0x27b4148894885d3 0xbf2176c537054e 0xbb403180e10426 0x12cc25784730812) (w 0x216c3c788370a06 0x18f42e087bb0aa2 0xb8431f859f1262 0x133c31985dd0d52)) (q (w 0x1d9c15783fc8427 0x18fc2cf89310c66 0xba410242ed899e 0x2412174c7070d82) (w 0x6544a480ab025e 0xbf2097c2e10812 0x11d429382cd00d2 0x12c44f68291132e)))) (q (q (q (w 0xba42398503025e 0x31415382ed0776 0x2cc3a986930426 0x177429b82e10d52) (w 0x24c41f1863d0b82 0x18cc3dd863f0b3e 0x26cc427412f899e 0x4ba109c2150522)) (q (w 0x1040fa89d10306 0x2cc04f412f8102 0x133c319812f0aee 0x1040fa89d10306) (w 0x148c4c140418102 0x27e4e788e708aa 0xd8410a88ab118d 0x58c0b482c3090e))) (q (q (w 0x104406f81e30776 0x29c05480ab02ea 0x18d40fe85ad0d6e 0x18ec313863d0b82) (w 0x1d2404f874d04d2 0x18fc2ee87790d1a 0x1cf426386330e62 0x18c1f6412f8082)) (q (w 0x14dc09783af01c2 0x18ec313863503fa 0x1d2404f874d04d2 0x18fc2a887790d1a) (w 0x1cf426386330e62 0x266c337412f8082 0x1cc4346809f014e 0xee43fd41638082)))))) (q (q (q (q (q (w 0x19bc208884302d3 0x176c0698163075e 0x4bc14489af0aba 0x18d40fe85370d6e) (w 0x1d2404f874d04d2 0x1a342cf89310e02 0x204398863f0bba 0x10439e84c70c66)) (q (w 0x21441d785a4825f 0x31406080d903b6 0x7f429b85ad025e 0x1d3431d86270c6a) (w 0x1de43468749013e 0x1cf4263863f0c66 0xd3204fc0410e62 0x1bb426c82a10172))) (q (q (w 0x27e0208731013e 0x11f41a883c907b1 0xadc043821b040e 0x4be4e88a1702d6) (w 0x11f42ed80cf12bd 0x5ac15b820700da 0x21c10d86b5117e 0x19bc097814f1342)) (q (w 0x274435b80a701be 0x81c1b3847c825f 0xadc043821b0d6a 0x17c102814f82d6) (w 0x1adc09780e10cde 0x6740eb412f93a2 0x53c4b887fb0342 0x8144e886b7036a)))) (q (q (q (w 0x1adc09780bd0cde 0x1cc404089310e02 0x18fc2a8859f013e 0x1a34267863d0b82) (w 0x504449412f8082 0x20404f812f0dda 0x20600380418082 0x10404fc705000d)) (q (w 0x146420b83b6825f 0x21dc3d486fd055a 0x131426486330102 0xeda097c12f0082) (w 0x58e319814f855a 0x4be04084d9025d 0xd320bac2170e31 0x2e409780810542))) (q (q (w 0xfcc129412f8102 0x131408a419d89fa 0x67208ac0810172 0xa84040419d8542) (w 0x95c13c824f0343 0x1020ebc081098a 0x85c0d141db8272 0x15d40ed806b0322)) (q (w 0x94c09184cf0c7e 0x2040eb81a10f42 0x2e4020812f022a 0x53c43541158102) (w 0x2040ce89868343 0x2e4020812f022a 0xd6c36940418102 0x1eec0ca40818e62))))) (q (q (q (q (w 0x181c0c841158bba 0xe439c412f82fa 0x1b7a040c0810082 0x144402081958ae6) (w 0x3cc2dd8772833b 0x1ac288839d0b26 0x82423288568347 0x64435f8a170d2a)) (q (w 0x19dc2b7860902a2 0x1c2409580f30926 0xd6c0d186c50e8a 0x104288819d00d6) (w 0x1f042b640f38102 0x1d7c09582170322 0x1ac17080410e8a 0x65602081950ae6))) (q (q (w 0x85c095806b025d 0x143c3a286df0ebe 0x20402080f3032a 0x1d3c287857281e7) (w 0x3ce040804101e6 0x204079892d0de9 0x230c12d40818082 0x202079c4b30f4e)) (q (w 0x143439c412f8f52 0x4ba0cac041025e 0x1ed20cac1950a32 0x1b4c24a86fd04de) (w 0x1cc404082e1032a 0x161c02b867a8103 0xd841af8437087a 0x196449a848b113e)))) (q (q (q (w 0x1eec30685ad0c42 0x85c233817d0c22 0x1d1436f874f0ebe 0x4bc28785110eae) (w 0x1a040c0410102 0xab436640078472 0x20604f8080825f 0x4d40d9828b047d)) (q (w 0x26940b289270aca 0x1f94064825b0196 0x27e116859f0a6e 0x32e217842d112d) (w 0x1c920b2c5330911 0x10120cac7030982 0x13ba0cec42f085a 0x1f4a0d1c233063a))) (q (q (w 0xf2451c41d782a6 0x237c19e832a83b7 0x75c372825c83eb 0x81611680a90156) (w 0x81e159815d107d 0x1041cc87e10d0d 0x10435542cd87ae 0x207c0f2819085d3)) (q (w 0x202a176c12b00d6 0x6418f8319858a 0xcae1b68907002a 0xfa21a8c3c507b5) (w 0xa3446341338266 0x146427f4359852a 0x195402c8656876f 0xf7c45c8467054a))))))) (q (q (q (q (q (q (w 0x6b41bf40598872 0xf6e14b8a1c854b 0x1de448585e70bf9 0x18fc31985ad0a6e) (w 0xfae05c88f687d3 0x16a1f6c77d1061 0xb3202dc2ad09be 0x17041a442cd8786)) (q (w 0x8b429f43fd8c1e 0x108e14986988823 0xe3a217c0410dcd 0x200a221c3770746) (w 0xcb44b4447d8652 0x124e2f883be890f 0xfda24ac2ad1159 0x1dac3e444d3823e))) (q (q (w 0xbe226cc4c70c6a 0xfea299c8df05be 0x1522227c11f089e 0x126441b453f8682) (w 0x12663bc8467130a 0xfdc22f811f0f09 0x15be08f895888bf 0x6de08f81b708bd)) (q (w 0x22aa22fc5630d3d 0x221431a45638562 0x2a449b4577899e 0xf6c0ab828f0156) (w 0xbb440f87db12ca 0x4ac35d85750a6e 0xf720abc22d00d6 0x164e28782ed942a)))) (q (q (q (w 0x17622d2c56f0d3d 0x9cc13785c91192 0x5c25b85db0b4a 0x8e43648013001a) (w 0x16fe25d85d88b77 0x5c25b85db013a 0x16ec2f78013001a 0x4c00680170d92)) (q (w 0xa24149845e8b77 0xf9c2df445f823e 0x1acc0db841f0b92 0x176c24086c90b76) (w 0x4c0068017096e 0x12e42ea86aa836f 0x3400b84b70bb6 0x6dc1ce850f0026))) (q (q (w 0x12ec13a41b78d5e 0x16ee2fc83be87cf 0x26fa2f8c3eb0d5d 0x342e482790c5e) (w 0x24aa2fcc013002e 0x181e26f82ad0fee 0xb242fc826d0bb2 0x17041298289070a)) (q (w 0x15bc2d6876b0ef2 0x18d4319863d0172 0x10436484c70c7e 0x1c6c08f85f10d56) (w 0x4c00b800d036e 0x4c49885d88adf 0x28ca2f8c00d002e 0xed429383770776))))) (q (q (q (q (w 0x18262d980ab0152 0xfc1f480b3137d 0x95c08f83fb0592 0x20b4359859f0be2) (w 0x182412084b3086e 0x26d426f84ef087e 0x1f1c35d85ad0ef2 0x18cc2ee86350ed6)) (q (w 0x132c31f85370526 0x15bc2f780410d92 0x5c00681b70e36 0x13042ec403f8026) (w 0xc7c1b685308167 0x2f400d871112be 0x6ec2ec82b9123a 0x18fc2cf86af0382))) (q (q (w 0x17bc01f85d10992 0x340db871b0ade 0x17442608013002e 0x4c00b800d007e) (w 0x4c00b800d0d0a 0x6de06b87fa807f 0xc6c4a8803f0631 0x70601f830f062a)) (q (w 0x124a15cc77d0f55 0xe0a18cc36106be 0x17d43c443838736 0xfc162883887d3) (w 0xc6c187831512a2 0x12b43e2456f807e 0xfa447145f18c86 0x9142568123105a)))) (q (q (q (w 0x1ae21f4c2930c86 0xfa42f745f588ce 0xb141c280a70172 0x18d43b5863f0a6e) (w 0x22d402085cd098e 0xc6c18783150382 0x7062b7871b007e 0x1e1a1c9c4ab0725)) (q (w 0x4521f4c51d08da 0x156a08ac06900c6 0xd4c048455b845a 0x8b421140918132) (w 0x3fc141810486a7 0x108e19182d08507 0x15be289841b09b9 0x9122f7c42105d9))) (q (q (w 0x1bd231bc1cb0392 0xb4c1c3466d8996 0xdb41b3896e8cf7 0x1a46457847e8d0b) (w 0x1ab2253c36f094d 0x15ca34cc59f0c16 0x1ba437b850f07c6 0x23a42ea86f28ae7)) (q (w 0x1bdc28786e7073a 0x12e42b986eb0dd2 0x175625b86ec8ae7 0xf0434245738ae6) (w 0x126234fc3d707ba 0x13b224cc40b02a2 0x195a356c31d076a 0x1a66283865b0d32)))))) (q (q (q (q (q (w 0x3f2359c4650f0d 0x11444b040fd81d6 0x18c29046b5835a 0x10e440446bd80d2) (w 0x1b962d087908d97 0x8ac246820f0af6 0x1dac2e08627111e 0x132431a863d0c76)) (q (w 0x11041d0835d0dde 0x14a107c439087e 0xef42dc858700ae 0x1b9c16481c305f2) (w 0x1bbc1ce84b906fe 0x1bd2029c3a106ba 0x10fc2208053041e 0x119c4db420f8dd2))) (q (q (w 0x1b9c2c384b90dea 0x10fc107865f05be 0xffc1d086ef0882 0xdca107c35d0c46) (w 0x1204115c311062e 0x110421f80528c47 0xbe42e0862b10f6 0xd7425c86e70cbe)) (q (w 0xe741bf82c907fe 0x85409b40538c46 0x1b2c24780290616 0x23fc44888d511da) (w 0x18ec0fe87bb0c4e 0xf7c21c86350c66 0xd7437786eb0992 0x145434f41378742)))) (q (q (q (w 0xb244c886e70732 0xc5c1ba84e906ba 0x18f42e083110902 0x188e02986f50992) (w 0x1e4401180630b61 0x1aa44c8847d05fe 0xdfc1cc86e70cbe 0x18f42ee85c10c46)) (q (w 0x4dc1f184c90c66 0x14c37a83ff06ba 0xc4418b8373041e 0x1de40cb40538902) (w 0x59209bc4670f76 0xe0407b84fd086e 0x119c11583991252 0x1bd4217848106ba))) (q (q (w 0x14e02986f70ae6 0x25ba07bc0ad11b5 0x1d020b2c3cb079a 0x1fc19c41978ee2) (w 0x83e3ae850880ff 0x155a115c1fd10f9 0x252c2eb4317816e 0x137c284878703e6)) (q (w 0x1a1429886808aaf 0x175e18886e90cc6 0xe5c17587e112dd 0xc5c340816501aa) (w 0xe5a0b2c5d70702 0xe6437442eb91c2 0xb5c1c2416582ca 0x15c1968586862f))))) (q (q (q (q (w 0x141c27784f1077a 0x1de4327889f0f0e 0x175e26f858b0a6e 0x3820fac33b03e9) (w 0x12bc4aa4623901e 0x1eec2ee8395071e 0xb5403b83388c57 0x1a06057825280ef)) (q (w 0x22922e7c1c10b9d 0xfc360469f80d6 0x18fc2ba8718807f 0x3b41e1810c8d83) (w 0x51c14f82528d97 0x1b443f88728853f 0x2bc05a85ce8dd7 0x1ac436818e8df3))) (q (q (w 0x1b4c49a87368e0b 0x1d660d683f48e7f 0x12141a383a30fa1 0xb0c284850703d2) (w 0x18cc3bc863f0b5a 0x238c19684e910fe 0x1dac14987c709be 0x61c219475d8c6a)) (q (w 0xe34021825f04b6 0x18fc2cf88a708fa 0xca4264863d0b82 0xcb42ca4187864a) (w 0x137c42c84ef12e6 0x16b426f84f10746 0x1de431a876b0c7e 0x217c1a384c90c66)))) (q (q (q (w 0x12cc4ad44339202 0x14741b084928b2b 0x1fa40c3848e8a3b 0xa341ac831d06c2) (w 0xab423787f30c0e 0x137c3cb83470776 0x8a40f787ee830f 0x61c219828d052a)) (q (w 0x18fc2cf85ad0dde 0x18ec31386350ed6 0x137c3cb8347055a 0x131c31987790dc6) (w 0x61e21786f70dce 0xa5416181cd09dd 0x112c16782f8891f 0x10b42c38269067e))) (q (q (w 0x1fa419386b08ecf 0x170431a876b08fa 0x1482358c4c70c7a 0x15243b3833f129a) (w 0xe541c7837706f2 0x15ec46386190f0e 0x1de42ee857d0afe 0x9540f987868ecf)) (q (w 0x113e227803e8ee3 0xcaa3b9c50f09f5 0x10b4114432b86ce 0x1dd623888f28453) (w 0x452226c4d50899 0x22542ab411580d6 0x155e49586fa89ab 0xa0a3bec341123d)))))))) (q (q (q (q (q (q (q (w 0xf623bfc11703ba 0x3c2e747838786 0x1e2607680e90f0b 0x187c18583bb041d) (w 0x137c356461f927e 0x13c2356c5790bd6 0x412278c4e10746 0x9f412d478b8542)) (q (w 0xd6c398427f84fe 0x25e43be83908f2f 0x31c3b485dd1206 0x1df61b888c48723) (w 0xfc23d0c36d1305 0x215419543e787ce 0x14c434647a787ba 0x1ec602087230656))) (q (q (w 0x1c8c3d887110d19 0x130438047b18082 0x1e861b387a08f67 0x1e9c28787b10e9d) (w 0x5b40d347a78732 0xf9c1f989fd00da 0x285c2cc84f70536 0x2dc1bf831b0ee6)) (q (w 0x28fc1c087a1142a 0xe741ee87a91396 0x1c8c020874f0a1e 0xa6e33786b70f4e) (w 0xcf619f833d0f0d 0x102a19fc0410dc1 0xbf20f5c1eb03e6 0x1a5a1f3c2ff0846)))) (q (q (q (w 0x108e498872d078e 0x2822ccc4b10be9 0xab42ce852d0772 0x28637b8423018e) (w 0x31c211c4bb0e15 0x3cc2f147a18e5a 0x70c21180f3855a 0x12dc3a884670e5a)) (q (w 0x167c32c81968bc7 0x1e9e15686110c1a 0xe744ea85e30ec1 0x178e25c87a10dc2) (w 0xdb41b387e11301 0x19e434b839d07aa 0x12e439682730142 0x1b842f182710e16))) (q (q (w 0xd6c25b87508143 0x12e439640a18142 0x16c41f340a18142 0x28605084228b63) (w 0x1812211c1290a55 0xcdc23045e387be 0x204c3e441df83be 0xcde3b581fd088e)) (q (w 0x18cc3bc84d508d5 0x1bbc3588471098e 0xddc1c4842f0dee 0x111e25782e1080a) (w 0x15cc37a8165085d 0x211c43c44618dee 0x1da42ee849a88d7 0x1a1402985d48937))))) (q (q (q (q (w 0x279c029c39d07aa 0x15cc37186e90cc6 0x70c25f86ec89ab 0x198a26ac3b909aa) (w 0x17da029c4d500a6 0x27d429a44d5844a 0xe7402986f30a26 0x1bcc289839d07ae)) (q (w 0x594373405380a6 0x1594315405380a6 0x14e02986e88a6b 0x1e432345658cda) (w 0x17561b883d48ae7 0x1ac446389691081 0x141c1de82af0cbe 0x1bbc0df8787113e))) (q (q (w 0x10bc37b84df0dce 0x1dac02986f502ca 0x159431987790c6a 0x111c3b245f7897e) (w 0x1f1a223c0530dea 0xeec302c35912d2 0x1bbc32f86b1088e 0x14c37a842f0dee)) (q (w 0x11c423981650dce 0x1eec2fb84bf0dda 0x18d4319876b0bba 0xa438a44478aca) (w 0x167c3aa40238046 0x132c480863f09f2 0x1b9c21780c70dee 0x111c37180530dea)))) (q (q (q (w 0x1b8c37682ad02ca 0x30c4dd442f888e 0x10fc4ff84ee8acb 0x1de424a45f786c2) (w 0x2652323c4cd0c66 0x18fc2cf8633131e 0x5940c3465f818e 0xab421783ff1202)) (q (w 0x1bd422386e308c2 0xca4400405380a6 0x61e290818882cb 0x80a0c4c39910a9) (w 0x3e446742038b2a 0xf4a194c0870222 0x4404b43d38a22 0x115419c401186ce))) (q (q (w 0x2c42e7442f86de 0x36c0c640b1816e 0x15d429b858d03e2 0xac405f80c30b3e) (w 0x133408c82f30c7e 0x79c2a1444782b2 0xacc0f6847302ba 0x1186418854283cf)) (q (w 0x1d822a1c28f1219 0x13c135458d8082 0x744122404f80a2 0x1c8a2cac2970f92) (w 0x10438f46638082 0x1a1602087208cdb 0x158612080a90ac1 0x1cea371c4ad11c5)))))) (q (q (q (q (q (w 0xe7438f46e78142 0x1bb628688e88dd3 0x702377c58f11c5 0x28c2379ca410aba) (w 0xdb41ee46f5937a 0x1e8614a857e8def 0x12cc25586ef0481 0x1b8c12044ab8526)) (q (w 0x1bbe3f381048dc7 0x1ec60b982dd0ecd 0x9d204fc1e5013d 0x143c48b83f10ad6) (w 0x61611681848ad7 0x6bc10582f10895 0xd1c2c387d10c2e 0x1e6428383a3065a))) (q (q (w 0x196c3e3887f09de 0x8b426f81850c9e 0x6be27482ad0526 0x68a0ebc8a103ad) (w 0x1de43b5825b1352 0xb0c2d385a90ed2 0x75a0d1c2ad09be 0x14a0ebc835051a)) (q (w 0x85c0d142f18eda 0x6400a87848347 0x1bdc42a83510b4f 0x3fc039837486a3) (w 0x124a2d4c0090f12 0xd1c249461789ca 0x1db63f380528def 0xbc402984db0f51)))) (q (q (q (w 0x14a26dc0530f6a 0x28c16247858172 0x28e1bf80370762 0xec626f870f1239) (w 0x163e277858f1219 0x14921c8c4e10721 0x8433383791022 0x8142ac855b0252)) (q (w 0x54c2ee857b0afa 0x8b4063876904ba 0x1f62bc807c8043 0x24342c783910b15) (w 0xed419a42058956 0xa5c4d984ee84bb 0x8b41ed8020866b 0x9ce13980528043))) (q (q (w 0x85421e81310c01 0xde626a88be8263 0xbbe32d861105dd 0xe4621c843f0f21) (w 0x3821edc6a700a5 0x6a221ec0690156 0xe1418b82d513ee 0x1de40cb41a980e6)) (q (w 0xab431f86330b3e 0xc5e1f58052832f 0xf4a1f5c2930f09 0x2e437743d386d6) (w 0xe5435087168173 0x221c24644ab8d62 0x22042b0448d88de 0x137c3fa828f045e))))) (q (q (q (q (w 0x2a4073853a8a4b 0x15641dd838b0462 0x15ec2be86670a42 0x12ac17b848d0a4a) (w 0x18f403184df0fea 0x18d43b5863f0a6e 0x18ec31387790bba 0x39e266863304d2)) (q (w 0x213a17bc0410eb5 0xd84180438b83a2 0xa7402944ab82ca 0x9361268052853b) (w 0x14a128c25100a5 0x93c0294145828a 0x9be1378052849f 0x14a129c25300a5))) (q (q (w 0x2bc02940b5816a 0x91e1238052815f 0x14a124c24900a5 0x9b4029413f827e) (w 0xa6614c805284db 0x14a0a0c14100a5 0x8e413d4147828e 0x9d611c827484f7)) (q (w 0x52a13bc23904ed 0xa84029414b8472 0x5260a480528543 0x14a052c0a500a5) (w 0xcc029453b8c3a 0x156646080528067 0x14a2adc7d900a5 0x1a9402945798f52)))) (q (q (q (w 0x2ee05d80528b17 0x14a300c7a300a5 0x1ed402946119346 0x14e629c80528c3b) (w 0xa0a333c8b700a5 0x53402942838472 0xa7e14f8052829b 0x1dfa350c6f900a5)) (q (w 0x1e2c02942398472 0x1a9e45480528d4b 0x14a340c68100a5 0x1bdc12a40538172) (w 0xfa205cc4df0a0e 0x18ec31386330ef2 0xcf41a182fe87d3 0x1bbe1f483be8687))) (q (q (w 0x174237bc1250489 0x1b4237cc0d3019e 0xfec20981230e32 0x121439182d30eb2) (w 0x1e1c45c84370e42 0x1dac3bc87c91102 0x18fc31a86330aea 0x2ac4334485916a)) (q (w 0x113622684dc8e1f 0xf8c38f839d05d9 0x1c5e04e872d0902 0xee41ae86510f55) (w 0x10dc23383d707ba 0x1cb4156839d09ee 0x5742be477f813a 0x84c1d583bf0b6a))))))) (q (q (q (q (q (q (w 0x23b43a085630f56 0x14dc3dd87790c4e 0x46431f86330c76 0x8b4392872b099a) (w 0x1c7a0aec2ad08ce 0x4dc31942138efe 0x57426681190802 0x84a0aec2ad0e56)) (q (w 0x1cb438f815d0a1e 0x221c47e415d813a 0x25ac245882904fa 0x189c31a876b09b2) (w 0x1de43c389010c76 0x137c26480fb0c66 0xa6614c82528427 0x1db40fb81ff012d))) (q (q (w 0x7fe1cc82a483ef 0x1b8a200c28d0f41 0x191a371c7ad0ed6 0xd24225464788ce) (w 0x15f441486130a4e 0x8cc35884750a82 0x97c12d840302be 0x18d43b5890108e6)) (q (w 0x167c389863d0b82 0x18cc3bc82550c7e 0x13c4243415f8996 0x18d43b5885909b2) (w 0x14f41ca45418992 0x14f63bc85dd0d3a 0x14f2309c0e90b9d 0x18cc06384350a06)))) (q (q (q (w 0x17cc1df453d8996 0x18b428483a906f6 0x2484405437b8ef2 0x1c2a0ccc1991446) (w 0x9421d4c72d0982 0x2f417980e1014e 0x4944a042f3872e 0xa843c2834c8be7)) (q (w 0x27b41488054869b 0x112a153c537054e 0x248c24b462d865a 0xab434c469d895a) (w 0x7cc08c469982b2 0x4ac316411983de 0x14dc0d884c31092 0x6c631a876b0c7e))) (q (q (w 0x1f2419686d912d1 0x137c3e286350ed6 0x18cc3bc878708e2 0x6cc29a41f38996) (w 0x3ac0e281e306b2 0x58417086b10202 0x18cc33f869b0db2 0x51c14a828d0996)) (q (w 0xa4c14483eb04a6 0x1b320a3c6d5067e 0x18cc25f840f029e 0x1d5427c45358996) (w 0x167c06382ad0e82 0x18b631987790c7e 0x1b6435f81470a81 0x1de43c383bd0f76))))) (q (q (q (q (w 0x51e19f84cb0c66 0x7cc14a89490811 0x12941c784af06ee 0xaa40a3850305c2) (w 0x1eec2ee86d9055e 0x137c265862d0c66 0x1ac41ac4147867e 0xb841de84730a82)) (q (w 0x1b640a382551202 0xcfc26586330ef2 0xa4c29a8666828f 0x51c36b833f0512) (w 0xef419f86d90a82 0x206c2ea862283e7 0x15443df80bd0732 0xbe2204c4cf0c7e))) (q (q (w 0xb6c1bf82c90626 0x17041cc82f9872e 0x1efc20484cf0c7a 0xb2406a82ea872f) (w 0xdb42d3837f0146 0x1a6c311853106ba 0x28e1e380a70732 0xf1c05180bd05f1)) (q (w 0x18fc2a8867f0732 0xe5c267863d0b82 0x1982051c3990702 0x28c1e283991472) (w 0x137c3bc87b08147 0x51c25f86d685d7 0xbe605186d1025e 0x1de417c81f304a9)))) (q (q (q (w 0x1b4419f84cb0c66 0x1543f741f38146 0xf4366812f03c6 0x3ac2e484bf038a) (w 0x1574129803103b2 0xfac14981050202 0x1a6c36c8289051a 0x181c09c412f8dae)) (q (w 0x1fcc33f86d7025e 0x167c2d684df028e 0x18cc3bc86350ed6 0x1b4419f84cb0c7e) (w 0x28e0f986dd0146 0x1b4a097c07b119d 0x12e436f40a38146 0x193c3fa41398146))) (q (q (w 0x51e26f85370bae 0x28c36f839d05e1 0x189c189848883e7 0xabc18e84ef0c9a) (w 0x6fc2838781077a 0xe7409c86d1107a 0x12dc36b846709be 0x90217cc0a30dbe)) (q (w 0x182c2fa84b11036 0x7cc0a382f90cae 0x12dc36b86d908ce 0x1b7c1ce81390da2) (w 0xe741eb41f38146 0x1b7405186df0a26 0xa4c17841f383e6 0x28c36f839d03e6)))))) (q (q (q (q (q (w 0x28428783d683e7 0x28c36f839d03e6 0x12dc32041f38da6 0x7cc1dc80a30dbe) (w 0x1b7217cc1390da2 0x28c36f82f90dda 0xbe609c86d10102 0x1b4436689e703e5)) (q (w 0x12ec17c86e10272 0x122a051c0a30dbe 0xa4410a823f03a2 0x7ce02589488273) (w 0x41211fc2af1285 0x122217cc073016a 0x1f8c24b431386be 0x1de43dd8467091a))) (q (q (w 0xcfe31d86270c66 0xe5e44381e5092d 0xfae3f280470eed 0x13fa204c1231331) (w 0x2892245c5110542 0xeac1df448d8792 0x15e4288834c895f 0xe742f7844c89ff)) (q (w 0x167c17745038a1e 0xbbe3af82ad1262 0xe5433b83b91225 0x1444498859d0a5a) (w 0x1d3c06382e105de 0x1ca2177c503000e 0x1c8c22684210e2e 0x1cac25b850f073a)))) (q (q (q (w 0xbbe27f82ef0e42 0x1c4c1bd84e711b9 0x26642998135055a 0x18cc3dd863503fa) (w 0x14dc4d2863d0b82 0x8b446c83df0e4a 0x4d6266863f0b3e 0x1c943bb87130275)) (q (w 0x4d416782ad0277 0x167c07b88d90a6e 0x1eec11683df0c7e 0x1a1427f84cd0c66) (w 0x262439440f785de 0x13f427d84370a22 0xab43f583eb00aa 0x189c2cf82890516))) (q (q (w 0x18fc29b89a50c76 0x4d6392822d099a 0xab40f283eb0275 0x190c05587eb0aae) (w 0x60c12b80f7026a 0x14dc2cf85ad045a 0xbbc34284cd0c7e 0x3de177804109fe)) (q (w 0x95c040856b0e55 0x25f430e413581ee 0x1154251413b80d6 0xab428588b508ca) (w 0x245416689cf0772 0x1ca4334851106e2 0x1a1c09d8209042e 0x18fc31985750ef2))))) (q (q (q (q (w 0x9e405186850992 0x95c07b8135098a 0x70a040c0f70102 0x3ce063846701e6) (w 0x1db430083db0e35 0x9b44ba86c512e2 0x3dc2c589c081ef 0x1bc036871a81ef)) (q (w 0x2dc0d4413b8146 0x6fc15788c6816f 0x119c4c288b901f6 0x1dac3f986330ef2) (w 0x1b9207dc4df0c6a 0xd120d4c5c70c62 0x177419e8471077a 0x1de451441e58ef2))) (q (q (w 0x28a177c4670f76 0xab43ae43458c22 0x1bac06e87a686f7 0xbbc34c856d092e) (w 0x12dc391872908ce 0x19a2177c183055a 0x14341edc39d1392 0x564177444d8e3e)) (q (w 0x1c8c05184bb0df6 0x1872177c44d096e 0x141a24bc2ef04e6 0x9c41f844a38ca2) (w 0x57437d82ef0e3e 0x1ca425b8723092e 0x504051415d889a 0x1de419e86c28283)))) (q (q (q (w 0x206c48642ef8c66 0x27c3f2433d8f5a 0x9f4455409f8b3e 0xf341e5895084fb) (w 0x43c04289ea8797 0xd1c114410f8226 0x12b43de87410227 0x125e15789a8889b)) (q (w 0x25a227fc61d0d2d 0xb8419681e50886 0x93c14488590f92 0x18cc3c2876b0bba) (w 0x1a3434384cb0c6a 0x1a3c27f84bf0982 0x227406981768887 0x6e41c28251056e))) (q (q (w 0x5de3c285a50ab2 0x5407a836d03f1 0x99c028895f0216 0x110a028c0850a46) (w 0x12ec39c40f582ee 0xdb42d4417781ea 0x1cc45f877d06ce 0x24a133c087016a)) (q (w 0x2d40a480730a76 0x148c4e089c701ee 0x52615b80870976 0x1564221c4bb0d89) (w 0x12ec34a41498292 0x52607a81770292 0x52427fc4bb0ced 0x3d427f414981ea))))))))) (q (q (q (q (q (q (q (q (w 0x20ec03d81f889ff 0x15cc15a87fb009e 0x140e1b886c5010a 0x148c467807b0c51) (w 0x9ac4af80f702fe 0x14ce2818371097e 0x1db40a286010e35 0x14cc0a2c2b7056a)) (q (w 0x512299c6c50a06 0x99c38d41458d8a 0x3dc0bf88f9104e 0x1a840a284bf04d6) (w 0x7dc12740f78a66 0x13e135804f00a2 0x210c41181d50499 0xadc15a876d0ab6))) (q (q (w 0x21436589c7009e 0x1a5436280f70012 0x5dc0a484ff0976 0xc0c1df400981ea) (w 0x11140b285e2809f 0x11c41ac854080a3 0x137c283885f08e6 0x3d626586330ef2)) (q (w 0x15ec450859b0a41 0xabc15f82a9118e 0xfbc393805101ea 0x1dac31f857509be) (w 0x18cc3dd85dd0c6a 0x115c24540518996 0x1e1414f834c81ef 0x116427e40f781ee)))) (q (q (q (w 0x20bc430808f0b4e 0xad406982a10f0a 0xc4309408f869a 0x1a8435282530202) (w 0x15e2047c08f0542 0x23e07b808f0a22 0x6c35583c71229 0x4c01f86c50082)) (q (w 0x9bc0478017001a 0x41c081408f8012 0xad43b680790ae6 0x71207bc371056e) (w 0x15cc42e807b119e 0x270408780851076 0x3dc1b882f90e36 0x1df403d883a820f))) (q (q (w 0xdc43b68329010e 0x3a40578100821f 0x3dc0878107015f 0x1e1408040f78cee) (w 0x34c4af8014820f 0x43c1628384821f 0x3b43c2810500f6 0x2be05782f9020e)) (q (w 0x1e4082c7850209 0x42a057c0af056a 0x21c3be80f904ca 0x41e14e876d056a) (w 0x42e08882630219 0x2be0048107015d 0x12fc1c286390cdd 0x12fc33741078f0a))))) (q (q (q (q (w 0x18f42e08106821f 0x3dc05786690996 0x2413680a304de 0xb242fc40af862e) (w 0x3de4fb831f0672 0x25a4083c2dd05dd 0x3dc03d831f0742 0x1e1431e85c10d76)) (q (w 0x24a07bc26d04de 0x224085807101f2 0xcb421b80f70792 0x1dac12987c50f92) (w 0x132c31a878508be 0x1aac00d84df06e2 0x4c08f86c50d92 0xc5c0578017001a))) (q (q (w 0x23c004826f04da 0x226431788748037 0x1de42e081d1015f 0x18cc31e87151146) (w 0x1d1207bc42b099e 0x1d7c3b1874f00b2 0x2bc093874680b3 0x228c38a80f70f92)) (q (w 0x18f42e086330ef2 0x133c31a876b10fe 0x1ca4242872c815f 0xf402c84cf015e) (w 0xb2416a81ad058a 0x24c104805f070a 0xa240f184bf012a 0x251c46580530212)))) (q (q (q (w 0x1e0c1dc85a700f6 0xfc051825707b2 0xc5c24681b90f0a 0x9b4137808f0a2a) (w 0x42a01fc01b0012 0x173c07683c3010a 0xfc1b685a90b4e 0x14543c281b9091a)) (q (w 0x23c004826f0036 0x24d4201810e807f 0x120c26c40598ff2 0xee442f8787057a) (w 0x1c1402c835d07b2 0x1de431f85750a2a 0x189c31e85c10c66 0x23c33c84c90c76))) (q (q (w 0x6c33a826d0146 0x24137803f0cee 0xfe25f87308037 0xeda02cc73708ce) (w 0x231c249408f8542 0xfa415782bd09e2 0x1cec22089010f0e 0x6fc39f8327011e)) (q (w 0x85c399843700b2 0x18cc3bc86350ed6 0x1cdc264863b0c4e 0x28c00d826f0e72) (w 0xfa02cc00904da 0x18ec3138059109e 0x28c39b82170992 0x9bc00d873904da)))))) (q (q (q (q (q (w 0x1acc39d40598012 0x1db415084d510ae 0x48c0a882530532 0x15d43bc8719106a) (w 0x1e14266863f0c66 0x1ce4357826d0146 0x2400d866b04de 0xfcc333408f80b2)) (q (w 0x1e1435384fd04a6 0xafc42f873b0542 0x6c39c826d011e 0x2682047c00904de) (w 0x1e411281e10492 0x19b40db81b508ae 0x1abc13787390542 0x541b785728127))) (q (q (w 0x40c2f480ed010a 0x1e411288af05f2 0x1abc05281b7053a 0x19ac02c808f0772) (w 0x201c4cf40af8036 0x22402f85730216 0x48c4a8871506d2 0xb0412988cb105e)) (q (w 0xef42a087850512 0x24c39d80af0e3e 0x9b4051808f0772 0x1ce439986af0cd6) (w 0x164004826f0036 0x1a3c2e184d68037 0x187c18383b480b3 0x1c9c02b857f0b66)))) (q (q (q (w 0x1364196805900a2 0xaf415f82a910b2 0x15d426f868f055e 0x1de431a876b0c7e) (w 0x94a028c4c90c66 0xb0438c80598246 0x9541de85410512 0x1e1418b868700a2)) (q (w 0x1a3c344826d0146 0x18cc3bc863f0aea 0x9bc00d86950992 0x12fc34640518012) (w 0x1a2418b868701f6 0x6c34a84c90d1e 0x146004826f00a2 0x1a5c02083170d0d))) (q (q (w 0x6c344869500a2 0x1bea004c00904de 0x1a4073401b8082 0xf041e2831e80a3) (w 0x23c13c82f2811f 0x2274051839905a6 0x227c2e9408f84ae 0x103c21b853d0aee)) (q (w 0x18cc3bc86b7141a 0x9e40a64093899a 0xcec04985cb02ae 0x1ffc36d82fd014e) (w 0x18fc31e85510b82 0x1adc25b871b099a 0x17142e7835b00d6 0xb1444e82c90146))))) (q (q (q (q (w 0x1f22049c5d104ae 0xb14269843708be 0x1c6c26686350ed6 0x173c48d85cd0972) (w 0x23c2ec40af913a 0x18fc16d85510982 0x176c16484c70d3e 0x103c20e80a300d6)) (q (w 0x12e438d82c5015e 0x14c433e408f8b9e 0x23e047843b058a 0x4d436284bb0d45) (w 0x108424e40af8082 0x12dc289847f0126 0x23c16281bb0b9e 0x1adc20b814e81cf))) (q (q (w 0x17442ec85cf02c2 0x1c6c26386330126 0xcbc18685d901ce 0x174405785cd0666) (w 0x39e16982c5011e 0x22643b382e105d5 0xef42a040f78ef2 0x1c9c26c85e701ee)) (q (w 0x18fc2d684df08be 0x18cc3bc86350ed6 0x110c263863d0b82 0xc842e281c101ce) (w 0xb4c05785cd0b96 0x2be162808f0ba2 0x28c2ed82e10d3d 0x106c20e840f0e36)))) (q (q (q (w 0xb62073c2c90b9e 0x163c13940af815e 0x117c26f80a70126 0x173421b83810bb2) (w 0x106c48d84d30976 0x23c44e85cf0ade 0x1f2a049c0af058a 0x39c31a84d30ed6)) (q (w 0x1042e684cb08be 0xe7404940e7858a 0x23c2e880e70d8a 0x23e2f480af058a) (w 0x23c049c80b0bd1 0x176409a85e8815f 0x2bc17486c50976 0x39e2e6808f089e))) (q (q (w 0x3de1bf839d0bd1 0xc5404780410c52 0x1734073830f0636 0x39c04985d081cf) (w 0x35c37c4093811e 0x3e61e383ca81cf 0xde2084c30d0d69 0x10ac26b410b801a)) (q (w 0x4462398206821f 0x22c208fc42d0fa1 0x22c00841278856 0x22e0f483968023) (w 0x179a09ac2930dc5 0xb9c0f2414589be 0x53621080a28293 0x28a0a8c2210145))))))) (q (q (q (q (q (q (w 0x107c05141578446 0x6ee20e80a282ef 0x28a0eac4130145 0x9c405141e5882e) (w 0x81e11380a283ef 0x28a10ec21d0145 0x1bc051421b8436 0x1b603680a280df)) (q (w 0x28a09fc13f0145 0x5ac051422184da 0x5b60b680a282d7 0x28a0b7c16f0145) (w 0x50c051413d827a 0x5c60b880a28287 0x28a111c2730145 0x69c05141a5834a))) (q (q (w 0x5fe0c1817e8147 0x9e20a5c1830295 0x60c03841a78306 0x89e0c1827a80e3) (w 0x1f220c1c18304e9 0xfe2124c2970be6 0x6ec1fc42558282 0x9960dd825484c7)) (q (w 0x2ca07bc08f01ed 0x23c1c380a70c92 0x3dc38d85e90732 0x17c2059c0930526) (w 0x23c41c40f78526 0x28c4252817284cf 0x51437888c7021e 0x13ac19684b3045e)))) (q (q (q (w 0x1de4120824503a2 0x16b429b81350bba 0x132c31f86350c66 0x99c38d826d81ee) (w 0x17141498387014e 0x1744049808f0382 0xa4c13642678166 0x174404981c10b8a)) (q (w 0x99c1ce871b0166 0x15c07a875c84db 0x1dac3e387c9065a 0xfd207ac2930c6a) (w 0x7342e587190376 0x182407a872703a2 0x1f1c3e48437065a 0x15d43b585dd09be))) (q (q (w 0x132c31f86350c66 0x173c2e2826d0526 0xe7438d8093011e 0x17a405985d104ce) (w 0x53411184dc8167 0x17a41ce851306b6 0x12dc2ed80b30b9e 0xe0a07ac71b0b7e)) (q (w 0x3d42e8808f0f0a 0x113207ac0b30e36 0x96c12f823303de 0x12fc0a785d8839b) (w 0x2bc2e885cf03ca 0x8ec24d425b81ea 0x1ae417085dd018e 0x11aa11dc3df0f76))))) (q (q (q (q (w 0x1e7c2c1830b0a8e 0x8ec08a82ff11be 0xb8435488d50692 0x18fc2a880b30b8a) (w 0x1eec2ee863503fa 0x176c1ef863d0b82 0x24c266863304b6 0x45607a80af0ba2)) (q (w 0x8ee05980090bb1 0xab43a087270399 0x31c0cf81cd89be 0x1dac3bc81150476) (w 0x18fc31a86330b3e 0x174404981c1099a 0x4562e580f5015e 0xe120e0c0b30011))) (q (q (w 0x17643ff823b814e 0x133431f85510382 0x2bc2e8811504ca 0x173c04780b301ea) (w 0x2be103886e811f 0x10f4493411580e6 0x2620e0c04b05c2 0x1d603a815100de)) (q (w 0x1bc12dc1b90b99 0x99604c8095010a 0x3fa005c00b00e1 0x2c049802b01d6) (w 0x1b2404381c5010a 0x1b3c030804c8017 0x4ac2598231045e 0xa243a383cf104a)))) (q (q (q (w 0x1cb43ad81e107f6 0x14dc2ee81dd038e 0x133431f86330aea 0xb4017802b0176) (w 0x26402f8257003a 0x264132800b04b6 0x25404280a10ec6 0x760dd84a08017)) (q (w 0x712016c4710ef5 0x19da030c157043a 0x2f441b409380f6 0xdb41698a1a812b) (w 0x55e2db83e68177 0x6440ad80290b61 0x17842b886a9106a 0x646317806b05c2))) (q (q (w 0x96e3af884f0e9d 0x96a0c8c7d50321 0x1d7c10b81910c4a 0xf8c05d843708a2) (w 0xb4c405872b0e9e 0x2ee1ce8677073a 0x1144049c0930671 0x96e1ce82d306d6)) (q (w 0x24c132c9c70ced 0x24e188839d05a6 0x1fea133c4690625 0x9b638483b9017a) (w 0x171c2db835f0f21 0x1a403186bd0a56 0x13d4144810480d3 0xd7c082c96909e6)))))) (q (q (q (q (q (w 0x9c63ab806905fe 0x4163ab82670209 0x17743ea86a904e1 0xb8408286210c4a) (w 0x1c240b4862a820b 0x9c07080bd018e 0x171c2b485a107ce 0x1a413382fd0b0e)) (q (w 0x17743ea86270d52 0x1914325864d0aa2 0x1b143ab81050c9e 0x9b43c7406985c2) (w 0xb8436289030eca 0x14c10d88cc820b 0x4142ef876b11c6 0x19dc03484e106ee))) (q (q (w 0x45c22e87630d2a 0x994049843708b2 0x1b141f183110642 0x1d7c05d872b0e9e) (w 0xb4c405839d04b6 0x24e144824c80d3 0x138427a89e312d1 0x163c313864f042a)) (q (w 0x164429b8293040a 0x1d5c116823b0486 0x1d8c51d875f0e56 0xfe421b84590246) (w 0xc340ea875904aa 0xc4408482d30642 0x41625f80688177 0x52a08bc31104c9)))) (q (q (q (w 0xfec19c81d90062 0x1eb42a180208063 0x29c3ff854d0a96 0x1c2408b80310472) (w 0x1d5c0038763020a 0x2ec18881090e56 0xe74169880b00d2 0x1cb2018c2d30d4e)) (q (w 0xac038406989b2 0x2ac2fe85248057 0x14205dc28f0002 0x1ac4255838d00d6) (w 0x18f42e086350ed6 0x16b41dd89ef09be 0x1de431a876b0c7e 0x9a402086970d1e))) (q (q (w 0x1522028c4cb0c66 0x137c3fa88ef0176 0x2ec21f88e28177 0x9a42ee863f0a6e) (w 0x1dc431a876b09be 0x2ee26586330ef2 0x9142418029114d 0x148414988e30156)) (q (w 0x22643fa857b0d7a 0x166c05d8179018a 0x137c02887870ee2 0x14dc02086970d1e) (w 0x177431a876b0c7e 0x14626586330ef2 0x13205dc2910f29 0x384118888d008e))))) (q (q (q (q (w 0x15440958965075e 0x1ac31a81fd0a6e 0x13631f8575104a 0x132431f857502e9) (w 0x90a062c12b0e6e 0x382082c0a90462 0x152021c0430092 0x1de40e6404983de)) (q (w 0x18d4319859f0ed6 0x27439841098c7e 0x3444274117896e 0x181c21940d188ce) (w 0x27c4c6414b855a 0xfac16180c911b2 0x16b4155822d030a 0x7c204fc5370b3e))) (q (q (w 0x38a013c029004e 0x108c18540e3851e 0x5a618e843f0986 0x403285a105a1) (w 0x10e421f81690b8e 0x5a6196810e80cb 0x211c2bf83930829 0x188432c8167037e)) (q (w 0x183c3dd860d0a5a 0x119c170817d0262 0x234a098c1c3077a 0x54403c816780da) (w 0x3d60dc87fb01ea 0x5d615784730f25 0x1600280a90bf5 0x1af20e6c2870489)))) (q (q (q (w 0x155429f41d98d52 0x11d4283877b0f0e 0x19e2102c4df07be 0xd6c385423b86e2) (w 0x3c04742438ea2 0x27d4007c019002a 0x561cc88530312 0x6651583c9001d)) (q (w 0x4f403c815103c1 0x62625889fa827b 0xe9a126c7af0eb5 0xa6c3a8425b874a) (w 0x99e044800e84cb 0x39427182330501 0x8642c285530366 0x9c64e8808084db))) (q (q (w 0x9ce071810f0269 0xdca09ec45b0279 0x26404881e10662 0x54404c409180f2) (w 0xccc499409980f2 0x19c00f86c683c3 0x1f140e984ec803f 0x74e147888280cf)) (q (w 0x9d6036806f0b9d 0x1bc07f80e90165 0x81c49c807b00da 0x23c03d81668167) (w 0x28a05bc0b7001e 0x23a13cc1410376 0x3600b800d0026 0x25a009c5310d2d)))))))) (q (q (q (q (q (q (w 0x3a00bc93904ce 0x81c49c801706d2 0x10b43a0819484cf 0x464285427b8862) (w 0x20ac28542878566 0xf340db428f8a0a 0x116422d87110b4e 0xf345054291801a)) (q (w 0x35c1b480890ae6 0xfac507429d801a 0x167c0d582ad030a 0x1de431f827b030b) (w 0xa7405b41ab8c66 0x8a214ec1b9040e 0x5c402e429f83d2 0x7541fb405d80da))) (q (q (w 0xaae14d873082e3 0x24209ec2a30279 0x3a413a808f006a 0x6d44d0810302ce) (w 0x3403c81510546 0xd9c1b6800e806b 0x5628880148123 0x3a629887110655)) (q (w 0x12e439c86770d2a 0x5463f086288207 0xf1c3ef89b9001d 0x214c00741678a22) (w 0xa8e28883d310aa 0x128a162c21b1339 0xa5c37b42d388ce 0xa601482d0852f)))) (q (q (q (w 0x7fe1e083c503fd 0x1182168c2df077d 0x7b615981ed0fc6 0xf3405b821b142d) (w 0x343888035036e 0x2de388829c806b 0x8d20e2c00d0389 0x343b64235801a)) (q (w 0x7ee00681fa853b 0xad2159c00d0ab1 0x3450b42b5801a 0xb9e006886085ab) (w 0x2682174c00d0ff5 0x340db42eb801a 0x14e0068052836f 0x18207ac00d01e9))) (q (q (w 0x7fc151400d801a 0x3f40e240618732 0x63a07ec2c5046a 0x1d420aac1550116) (w 0x6b20c7c701035e 0x1eec24c41ad8a46 0x11f20ffc2e108ce 0x8d619683250b7a)) (q (w 0xe8c1de85ed0765 0x1d5c17081c3046a 0x1c3a784670e56 0xa8e081872b0ec6) (w 0x70c11a83a312d1 0x1d5c3a7846705c2 0x28ea11ac1030e56 0xb16327859f1262))))) (q (q (q (q (w 0xe8c4b4832d11c6 0x40c39584df0eae 0xbbc15d8a3a85df 0xa8c11a81030e56) (w 0x1fe42b042358ebe 0xe541c780450966 0x1cac16e835f0696 0x1f543f9882d0206)) (q (w 0x195c32c876b0bc2 0xef40a387870caa 0xa4c26f823508da 0x1cac3af87570546) (w 0x50c01d40458206 0x34c4e080b105ae 0xba20a1c1b904ea 0xee433b8143027a))) (q (q (w 0x70c34a80f30e12 0x1d8c003874f0ebe 0x15b209ec1030e56 0x71c2f982e9012a) (w 0x19dc31280d1109e 0x119c03582170322 0x1c241de83b905c2 0x1d3c0e1869501e6)) (q (w 0x40c3958763000e 0x2563a2875f027a 0x85c49a81910c49 0x1afc1fe813081a3) (w 0x119c3ab82e1012a 0x1cac3b180070e9e 0x1d3c4fc875f0206 0x1cac3af8763000e)))) (q (q (q (w 0xb143e340078206 0x256081872b0526 0x12c411381391291 0x7fc0df819310ca) (w 0x2543a784670bea 0x1eec29b875f0eae 0x1de40a2864d0c4e 0x24c438485ad0c8a)) (q (w 0x1143e3864f0b3e 0x40c39580070526 0xc6018867a800f 0x1161868365144d) (w 0x54204ac13b04cd 0x115447341319076 0x1ce428880450262 0x11634a8763000e))) (q (q (w 0x1dac054833504d9 0x165c20881e90f5a 0x24c415688630762 0x137c149822d018e) (w 0x6e43f080948263 0x5142bf413d800e 0x16ac071811d03a2 0x1eb429781350ef2)) (q (w 0x7342a6854b0a9e 0x3d208ec29301c2 0x1c2203ac2e900ea 0x1d5c1dd8131027a) (w 0x11408184810e56 0x1a5400386770772 0x4f61ad81ae81eb 0x137c3e3848709dd)))))) (q (q (q (q (q (w 0xba403989c28287 0x1dc03841478506 0x5c04480850c52 0x51c112882303ba) (w 0xee427480a70fc2 0x1c2439c867706e2 0x120402280f5027a 0x5e081872b000e)) (q (w 0xbc076807f0c51 0xac03881dd01fe 0x208c03c808910de 0xba4281802b844a) (w 0x1c2400b811d017a 0xef433b8371027a 0x1c240872b0eae 0xee402287390206))) (q (q (w 0x1a5407a822700d6 0x270409d8114802f 0x6e409d402f819e 0xbc03a883b1272) (w 0x1c2433b8371040e 0x40c003872b0576 0x1a5439c8017008a 0x1dc4095827280e3)) (q (w 0x1de414b8245065a 0x152c3d6852f026a 0xaa03ac2930a9a 0x4bc0bf402b86e2) (w 0xba425f826b1076 0xdc4281802b056a 0x1d603a80e080ef 0x3ac03a80a701fd)))) (q (q (q (w 0xac03988cf038a 0x1dc05e80d31382 0x1a54384867706e2 0x1c240872b0576) (w 0x5c02287390206 0xba2015c071044e 0x99c04c802f0786 0x1cac15d86950e12)) (q (w 0x17c00b80450206 0xac33b837100d6 0x1bf2003c0070e72 0x2864427401781e6) (w 0xae10b84670f02 0x195c42587810285 0x1cb2017c1910c96 0x12ec00b404582ba))) (q (q (w 0x86c05140179406 0x112038c17705aa 0x1cdc0818007002e 0xfcc13a8070802f) (w 0xf74509883906ea 0xb540b684f7069e 0xe7451f850f05da 0x60a038c9170162)) (q (w 0x28403883f10976 0x1f7200bc007002e 0x2644244839102ca 0xeec170846709be) (w 0x16e432281c3077a 0x34c04740718c42 0x7fc322814280eb 0x1bf40fb83bb077a))))) (q (q (w 0x1ccc00b8293022e 0x12dc39881030e3e 0x12dc39881c3000e 0x1cdc081871f000e) (w 0x85c301802e80ef 0x12dc39887330526 0x5c03b81030e3e 0x1c8a017c737000e)) (q (w 0x1c25b8103013a 0x1f340a14077802e 0xaec1dd83bd1262 0x27414984b70e92) (w 0x1de00b800700ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,762603102947862041928107450372),(3,16643981365),(4,1499188),(5,41875245939286879331379080837299535996),(6,132503634845736),(7,14631420108),(8,68009715093584563504480391),(9,1135030815585599612),(10,139104395993303),(11,131949717815349),(12,9445746398265492471967),(13,1139528365683712054),(14,72846562344935913623519272),(15,89470841220007243649720325),(16,8377397775155182643885397886017577),(17,544973491284549637),(19,1387146622072692741),(20,1459221259950268453),(21,63478101032507162443530908146923307049),(22,1612345298226110534),(23,131956428701749),(24,1031448023484498040),(25,15302361140),(26,42540427909025958441344233616799047720),(27,1769605),(28,16711942198),(29,7231862348606625349765),(31,15033884774),(32,16979533911),(33,153936392781831),(34,136903559970902),(36,274854729018971232707811794950),(38,933438829881882041356288073748),(39,1576312102153994317),(40,711635269162033205),(41,11678089268),(42,262474118076930293647676858374),(43,222108462866476),(44,103364025548837),(45,4612194980714644955184),(46,59848580295409935699730472),(48,1139543212245655767),(50,29964218050204044556094146530091462677651081469970),(51,14020088513051010760749),(52,9298122849997573242940),(54,79723788034088),(55,79723788017704),(56,124523971615290271304704080),(58,824246153117843588),(59,1080929888850337845),(62,32040223973969267557703684),(64,1139536065151549495),(65,1026902088632868996),(69,1720571877149515823),(71,9798992004),(72,123709689569425),(73,101166076108852),(74,614091105309676966509938671656),(76,936843839980765224),(77,508936998019768340),(78,563012082740944949),(79,130870131074873391208374319),(80,138555177050236),(82,118208171499572),(86,1612345298024325127),(87,8892344033168151609384),(88,16107348102),(89,72845344513005343035793448),(90,10000310324),(91,8892299018063873974312),(92,115457027936646557868851262),(93,1441214007326711853),(98,8855446028224347676713),(100,1396163717401862163),(101,66527634972710),(104,34156213151735233326481449),(113,1387177408666705940),(115,824246153117728854),(116,123709487833233),(119,100066162040855),(121,62129319895095),(123,563016480049242132),(124,122609976574111),(125,13909408043659944583255),(126,626449649555377076061946839080),(129,1761400),(130,169328347742227),(131,1697938431768453199),(132,113945870689156467240919062),(133,8892267494514810273925),(135,33853944789819433645621292),(136,549495786166476847),(137,33854018585813373099032620),(140,544996581498593327),(141,66526292402229),(143,33854018585810625662386222),(144,1153060608331407527),(147,33853944789827131569438764),(152,309518863655409393767008346152),(153,13134568224772871004165),(154,1878069771338424340),(155,1860048775423770686),(156,111232539107862523746336813),(157,9150242665829321605160),(159,90718635196456),(160,125905154768936),(161,14020088504252837249084),(162,1720550987905073199),(164,1860055372493676623),(165,7748821399743472791139370563764279),(166,136905372803112),(167,15238055566999353483319),(170,115465624975075979928346632),(171,15054020399805050716164),(175,2535600815799799987878025486499862),(176,66527366406199),(177,13909889993692265766967),(178,1711436586065436741),(179,9335137992516919025823),(180,33853944789828779494457388),(181,100617059360808),(182,96218475716648),(183,127005338427432),(184,1062976521021718568),(185,115456917283210310982418476),(186,210015110357039),(188,188022595969046),(189,1697913690206429225),(190,1612350795918647383),(192,563012082741321798),(194,130870130930754353902010372),(195,61146779980861834829728285065610313732),(196,762659319474420817512376729604),(199,76170812957712256078356521),(201,1860047126156468231),(202,7181353014),(203,207265324261398),(204,1139543211977138364),(205,1333122118241820708),(206,196819762864198),(207,544992185599582249),(208,1044962115263848503),(209,309519165296514429026660851734),(210,8560118009300832780328),(211,136351858475049),(212,812122519605318823023137620038),(213,113944431586386597074059268),(214,1031448023552008351),(216,933516806482952131245741875241),(217,1769972931565568044),(219,8191322743263783542929),(220,12282224787),(221,132506789388328),(223,25636487227),(224,5679290112049692235092119580229650),(225,62129319952471),(226,12483674284),(233,1711436584052023349),(234,128108608659496),(235,49183971407716159712440243665362034706),(236,1788117075467362313),(237,1013428677306998929),(239,138554371768461),(240,1135039063399112893),(242,132506789404712),(243,128461577598983638876569647),(245,1612345296145604655),(246,70622986067759815520636314615705649199),(248,1387138925356941332),(249,262464748901864310168371920935),(250,13209409044479287631951),(252,7674561686727914750087),(253,8006774240481301897350),(254,3416421),(256,72846599139315178533879943),(257,12618969110134265290759),(258,63477898210884890385217608871913668652),(259,132503030603816),(263,115465919339359775612452942),(265,4612231016112089563242),(269,97318524297256),(270,132503030849576),(271,72846488539946319787450513),(272,101717106917416),(273,136901613223976),(275,136351857418281),(276,33854018585804027250196524),(277,15385147569556507369540),(283,14499402080404399087634),(284,1135039063398711349),(285,1135039612349718652),(287,210014304976943),(289,9298194941127789568041),(291,103916265185332),(292,114858873898860501151326216),(293,110016271317446433922424869),(294,208924121587765),(295,103366442254388),(296,101166076821556),(297,103365100077108),(298,1044961020785098792),(301,1860040528415645746),(302,14021092817416242282572),(304,34156176249234388490338350),(305,1085493417432350760),(306,126458937704550),(307,8892312515667676954664),(308,227056735150159),(311,136901614297140),(312,1139543211977130039),(314,1080944184649654312),(315,136351858475061),(316,72846230033291969760231464),(317,25636462678),(318,210014103380027),(319,1396149423549374486),(320,126035017979635242799349786),(321,1135001674030612533),(322,4612109404625277739030),(323,14093857459549747191855),(327,14094699641478775742484),(328,626470204172367430312216748177),(332,102815344263220),(333,139103657795686),(334,12685000756),(335,33854018585804027250221100),(336,16980090932),(338,125908712882382),(339,4828255632155139728789619006806498950189826054),(341,16980426854),(345,12349456436),(346,105015642783903),(348,544997684231782462),(349,68725785681975),(355,589328980125787105439928926342),(358,9445872500154771431545),(360,12913184774591148113991),(361,4501514520123564228670),(362,17181941934),(364,125358017388676),(371,1139506374780379284),(372,8191178622027521245329),(373,1139506373907873937),(376,1769524),(379,68177841971287),(389,1837526928123871308),(395,15101255732),(396,4169441594451702759505),(398,37783101318059662709833774),(410,114859316620756203868667949),(411,1878069770869030957),(414,1878119795896279093),(415,1697919188838514735),(417,1720555385951739912),(418,1031427681042202664),(424,9445813953359414747281),(425,563016477566214180),(426,131407076188334),(427,8301953676907440758934),(428,37782843000590586591289390),(429,56630687752233),(445,1697925785840967733),(453,13577312601636193280037),(457,1540298698364862486),(468,138546787303478),(493,9445854494552758075478),(496,216060880781411),(499,12102523333613012975620),(500,1697925786579361840),(501,1396149973036736519),(502,1396182408629723183),(503,13208332683068834127879),(504,139104932864184),(512,1842040974185308206),(516,1603372183966228548),(524,4464535452035601326102),(530,4132548103554900541509),(531,13577312604388663336997),(532,15369699461),(535,9335137981520325779596),(537,37783396479484438648438844),(538,8560329648241446993975),(541,125358352932996),(547,4464589504026753015849),(549,13429734148748914294828),(561,13503521126143398363182),(570,4095641104608263618604),(578,7647008227118940146581081072255036),(582,1153045213557809297),(583,14020966716627682312237),(586,1720441585491435542),(587,210014909112367),(589,15237402456538739040278),(595,77380587593332631518183569),(597,114860054490519156277485576),(599,1576327495920828494),(602,1878068121400131634),(616,14021128846212858519629),(620,68727597793340),(621,16980582452),(632,1711436584253612092),(633,1711436585126035516),(636,1697904892972613687),(640,7748813969080774874793317218312214),(653,213856219611140),(654,911158024979581630674761293872),(655,216055242866692),(656,218254266122244),(659,222652312633348),(660,3318039),(662,3514711),(664,123709488234655),(667,3547445),(668,1139538264442904628),(674,14646976032994075500562),(676,32039854985043497118449708),(680,3547417),(681,3219739),(683,11806880077555700301872),(686,12617769107),(687,3252517),(689,210014103363639),(690,153935319040007),(691,3252519),(698,3547433),(699,68727597793372),(700,17181941812),(701,1783483730447679532),(702,1819512527466643500),(703,1842030525603495980),(704,1769972933713313868),(708,1261055727171174407),(710,1080932088410931287),(713,9335174029560946368728),(714,14020912673427523215380),(716,1612350795918532659),(717,188022797295635),(719,3547447),(721,3318085),(724,72543260843754245170823301),(726,3547457),(727,3318097),(729,3318109),(730,3318111),(733,1837520880809984078),(736,3514697),(739,1783483732595425356),(745,477432693832425550),(750,3383639),(754,140754468732980),(762,1612350795918622807),(763,14021182889409796513869),(766,6247244619348885847475057709973510),(769,563012082606710825),(770,7707625166437495612702158668529710),(771,115466436739913713262755895),(772,122416357227810220474277909),(773,3449191),(779,4538376475925625290828),(782,16980049972),(787,3481969),(791,1477237308465381417),(792,4132548103554900541516),(795,1387137825576951828),(801,544968543817842708),(803,544997684231462934),(804,544968543952085012),(809,7220787912409933663545093641322532),(815,1697918088252940326),(817,1139537163924217958),(822,139103255052409),(825,123625283092460846325055492),(832,103365100068916),(834,1139536064412590180),(840,596759340739570269703560634508),(844,549499634591391785),(846,554003234218762278),(847,66525151658025),(852,188023401275411),(854,7707625168553521625392433397710894),(856,68727597539398),(862,26642366473),(864,207261163397156),(869,1013430323353141390),(871,262474420308376188456381071364),(877,180325276221481),(883,16913473660),(884,136903762034774),(887,933512575242587984744850047024),(889,846764150851944561),(890,6247675436386975157466415852011540),(902,202317723689001),(903,1387137825644027909),(904,14698602655),(905,170428463505427),(908,162730942472228),(910,140752589668433),(915,1711436586065633325),(922,6004321182253595136336352428212229),(928,210014909087799),(933,1657386792661942317),(938,93695846661227923003334678),(942,1697925785841025077),(948,3383607),(949,3416445),(951,1720442135448969278),(953,139104932864188),(954,463924643528040470),(955,1396149973036736534),(956,3383679),(961,1153045214363517087),(962,1220660),(966,1612350795918647366),(969,210015110414398),(971,1035951065436446761),(972,210015110283319),(973,2875675),(974,224853684822022),(975,188023401308247),(978,10920756244804012417032),(981,1720437186975481918),(983,208915598762037),(984,2531968509808861649259167685872597715696934309228620136492),(985,126458266435638),(989,3383655),(994,563017031751532604),(996,208915598770236),(999,170427993702438),(1005,1387141674270367780),(1008,14899962015),(1009,1657386790648406055),(1012,208915598770268),(1013,170427993727014),(1014,8855464076159572877366),(1018,14020088513050473570349),(1020,180325276237865),(1023,1261055728110870548),(1028,1657386792527724585),(1029,15101255876),(1030,1441214007326769193),(1036,1396146124611698710),(1042,1333121018595975206),(1044,1711436585126060123),(1046,14020088513050473963580),(1047,120409141010580),(1050,162730942472230),(1051,15237506057473788264470),(1054,1720442135448969310),(1058,828762946816958503),(1062,202317723689040),(1063,1657386792527913008),(1064,1387164214124453908),(1067,71937838568131166416920721),(1068,68727597662268),(1069,544992186069606422),(1071,68727597678654),(1074,1612349146651090982),(1087,208924121587772),(1088,1711436585461653564),(1095,208915598639163),(1096,1603340847884836932),(1100,25636356155),(1101,1612345298225651719),(1103,210014103625815),(1104,1333121018260430853),(1107,66525822746632),(1110,14093857468346309992470),(1116,1720443784716410974),(1118,1787976885586771972),(1123,32040039493016630860300332),(1125,112712559526033),(1127,8892267488468435869836),(1130,1603350193599430733),(1134,51509735027116656698627264127892078596),(1137,1711436586065690677),(1140,140754468872421),(1147,15101255828),(1149,62128246087688),(1152,68727597809726),(1157,1387137825308483604),(1158,1387141674270367764),(1159,170427993702422),(1161,1153054010859307153),(1163,16711950484),(1165,1139543212447015076),(1166,170427993726998),(1170,563016481458937918),(1171,30829305680793252013326340),(1173,175925887426608),(1176,170430141227061),(1178,1657386792661942313),(1180,1085480221950484616),(1181,170435509936178),(1188,262460819745340580137078677510),(1191,1720435536634175550),(1195,4612231016111485501508),(1201,15385147558008279416877),(1204,477432693832400972),(1205,1697924137312157775),(1206,188022327492687),(1214,10920927384338698674184),(1218,1720443784716410942),(1221,10920936392637465042952),(1227,1819512527668027438),(1236,1720442135448633391),(1238,1477231810236153864),(1242,1000371018179327175831755505717),(1251,9150598490336890331256),(1253,1139543211977146513),(1254,13577312605485356417069),(1255,1139543211977072799),(1256,139104396026081),(1260,14094969864054763257903),(1266,52894267924096489921495044),(1268,1044962114592628775),(1272,9297983259302731743356),(1273,1135039063399039124),(1274,1153054010859258061),(1275,120407194763404),(1279,1657386792527724605),(1284,115456917242673516021121068),(1287,32038784961280735921094660),(1296,122105418752059091603234853),(1299,77380403053821106177958008),(1304,762603104460526585018107199494),(1311,1769619)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2694588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c08184bb0df5 0x12dc25d870080ff 0x6fc3a589488113 0x64c313840b02ea) (w 0x1c432687bb0ef2 0xeec23382e10286 0x1c0a038c1c3077a 0xf541ae80710976)) (q (w 0x1fc04481c30772 0xbc1ce80770526 0x1fa038c017000e 0x1b2c152407f80ee) (w 0x34c33781db010a 0x1cf4214808f0d1a 0xbc1ce8a3f0e02 0x180c03b8007096e))) (q (q (w 0x34203bc071002e 0x70c1dc83d506ba 0x180c044c39d08ce 0xbc00b807f00ee) (w 0x4c2017c00700e2 0x1d4c038c2bb0776 0x1fe25d870680ef 0xbc081872900ee)) (q (w 0x1fa00bc017000e 0x5c25b874d06b6 0x40c0178729000e 0x1cc4fb8266802f) (w 0x27d400c402f80de 0x1c7c28983da8033 0x1de0818017000e 0xf5a017c02f011d)))) (q (q (q (w 0xda416340198032 0x3c043806d08f6 0x129c3f082d504ce 0x19ac1dc86e7040e) (w 0xb841ca80710d12 0x5c0a684810206 0x1ccc25b8731018e 0x1dc498859d0a5a)) (q (w 0x20203fc6fd000e 0x28e00b810311d2 0xa4c498833d0b2d 0x1b9c03b8007073a) (w 0x28e03f80070146 0x2f61ce80190d05 0x1c00b807f0146 0x1c203fc0070976))) (q (q (w 0x120437386fd0e66 0x5c03f85130a1a 0x1c25d800700ee 0x661ce801880e3) (w 0x5c24082ab031d 0x1fe00384b700e2 0x1bf4051c5130179 0x1fc1ad8017017b)) (q (w 0x5e003807700e2 0x127a038c0190d19 0x89422980790d22 0x12ec00b4077836a) (w 0x144c00c4007800e 0x6602583e6802f 0x167c116811903d9 0x189c31987790c7e))))) (q (q (q (q (w 0x1fe00384cb0c76 0x1472067c0d90481 0xfb414387e30756 0x33c1458055092e) (w 0x24c43f583eb0176 0x1cdc39982ad121e 0x14dc2cf85ad045a 0x189c31987790c7e)) (q (w 0x2ee00384cb0c76 0x2a446e81d1084d 0x8b43ed8241004a 0x3460e589cc804b) (w 0x27428c84fb0e75 0x79c2b180250512 0x131439b873308ce 0x18fc29b859f045a))) (q (q (w 0x189c31987790f76 0x1c05d84cb0c76 0xb9403182fe804b 0x19b40dc8034813b) (w 0x9401f86fc806b 0x1c01a873a807f 0x16d437740358d12 0x22e44da84f1057e)) (q (w 0xd4149892501f6 0x1de401f85190cd6 0x18d431985ad0ed6 0x1bf439984c70c7e) (w 0x9400384c50e6e 0x247405f81aa804b 0x1c6409484bf0dfa 0x15d42cf8731042e)))) (q (q (q (w 0x1cdc01284cd0c7e 0xd6003873b0082 0x1314148851909ed 0x1bf43358689000e) (w 0x111c062872f0cda 0x1cec01a80070e66 0xdec2664035804a 0x11c2fe403f800e)) (q (w 0x85c1498145106a 0x15d42a885ad01c2 0x18cc3bc863f0a6e 0x1dac26f87f500d6) (w 0x1cdc39984cd0c6a 0x211441a40bb800e 0x35c11382170eba 0x133431f8575098a))) (q (q (w 0x1cdc003803f0dfa 0x149c00c818c81af 0x1f142be823d0b46 0x1dac31f857503a6) (w 0x133431e85c10c6a 0x35c3444019800e 0x8343d289a881af 0x640bc896881eb)) (q (w 0x2ec05580a901b2 0x31406b871f04d2 0x1dac25587f50bba 0x1ccc31e85c10c6a) (w 0x1ac39b84df01ea 0x18fc2ba86330ef2 0x19200cc007099a 0x1c7c13486a90f3e)))))) (q (q (q (q (q (w 0x119c37e82130982 0x137c07a8019088e 0x1ac39b8733006a 0x177431f85370aea) (w 0x18f42e086330ef2 0x660038025099a 0x1eca012c6630ea1 0x3743bb4035897a)) (q (w 0xb243248301057a 0x167c47b880b014e 0x131c31e85c10c7e 0x19601a8019000e) (w 0x26c11f889900a9 0x29c1dc85650f9e 0x167c11688f707aa 0x18cc3bc863f0aa2))) (q (q (w 0x26e1cc8007098e 0x26c29884c10d05 0x19600c806506ba 0x1fc14384e50631) (w 0x11c38982a7092e 0x1f3c156891d07c6 0x18fc2cf822d0102 0x1c26386330ef2)) (q (w 0x1cc07e40478e5a 0xba406980e70162 0x9d43f080910132 0x7e4058407f8372) (w 0x24403d809901fa 0x1fc1e483c3001e 0x11c37d81b904ea 0x19439686870cd2)))) (q (q (q (w 0x2fc0c240478032 0x1bea032c59f123a 0xa6c25e8065097e 0x15d410b87190252) (w 0x1de413d80470c7e 0x1c00c84c70c66 0x4a403283a88123 0x11c04882170e32)) (q (w 0x1de431f857504f6 0x11e00384c70c66 0xd441eb83c70cb9 0x1c26285150732) (w 0x1234242409189d2 0x16cc1da83a109e2 0x145442c86870cd2 0x137c14989b50bee))) (q (q (w 0x18fc2d684c50122 0x18cc3bc86350ed6 0x1c263863b0c4e 0x93400c804709d2) (w 0x18d43b5804709d2 0x1eaa023c007098e 0x125c1af83610c2e 0x18cc3bc833f055e)) (q (w 0x18dc1c582448123 0x26e05388f68133 0x18fc29b80d10132 0x1c263863b0c4e) (w 0x139416840b188ce 0x1de41568741026e 0x7cc20340bb88ce 0xaf43b740bf880a))))) (q (q (q (q (w 0x2fc25884a90c86 0xa3c2be85b50176 0x1eec31f8537037e 0x119c05dc6330ef2) (w 0x26c00384c70122 0x2ec263409b8162 0xf9a058c467000e 0x37c29382e50f1a)) (q (w 0x168c05880ab0152 0x18f42e087bb0afa 0x131c3198779037e 0x1fa058c467000e) (w 0x155c256883d0772 0x2c40688139042a 0x26c39686870cd2 0x14dc2d680190122))) (q (q (w 0x18ec31387790c7e 0x119c00384c70c66 0x34404c407f808e 0x1fd40ba80b08133) (w 0x1de431a876b09be 0x1fc00384c70c66 0x56c205407f808e 0x119c04c409b85ca)) (q (w 0x213c1b0824a8133 0x3340828217126a 0x15f42bf85290c32 0x38404c85fd04fa) (w 0x1de431f85370aa2 0x111c035863b0c4e 0x18cc3dd84670136 0x2c600384c70122)))) (q (q (q (w 0x85c0df8a210e31 0x2c405580a90a4e 0x1de431f85750122 0x18cc3dd84670136) (w 0x1fc0238007098e 0xd74298868e808f 0x640238725109a 0x1c263863b0c4e)) (q (w 0x46c25f870a808f 0x1fe0208389004a 0x1482048c007008e 0x252204dc5670e6a) (w 0x190c24b827d0056 0x21940c984b10952 0x5f413485f50132 0xbdc048816108ce))) (q (q (w 0x1de43dd863f0a6e 0x131c31d86270c66 0x229a015c007008e 0xed444f86bd0906) (w 0x168c2d9857b0052 0x18fc2d689b5028a 0x1ebc14986330ef2 0x1c26386350ed6)) (q (w 0x8c421f84390882 0x4d407b8241048a 0x14dc07186350526 0xa600384c70c7e) (w 0x266182830904b9 0xa602380290055 0x20dc3ce80db02ad 0xb84233817d0326))))))) (q (q (q (q (q (q (w 0x170431987bb0122 0x1c02384c70c7a 0xbf2015c0290156 0x1f603e85c7117a) (w 0x26d42fb860910b1 0x1dac31f85ad0526 0x18cc3bc85dd0c6a 0x1c263863b0c4e)) (q (w 0xf428d409189be 0xa242f586710de6 0x144048887f0132 0x2ac26386350ed6) (w 0xac00384e90152 0x1bfa014c0470052 0x1d32015c70102e2 0x1bd201ec029097a))) (q (q (w 0x48c0b88743028a 0x1d3409a8245086e 0x18fc29b85510b5a 0x132c31987790c6a) (w 0x1043b082930ea6 0xf9417e4047800e 0x18c0b888e30e86 0x70449382390726)) (q (w 0xd4c40c809f0246 0x15442cf874d018e 0x177431a876b0c7e 0x132c31e85c10c66) (w 0x1d4c02087610526 0x11c05480ab014e 0xa401e8729000e 0x1c1c25f874c808f)))) (q (q (q (w 0x6c2023c029008e 0x843ce81d30c32 0x15442cf87ff0406 0x18d43b5863f0a6e) (w 0x1c26586330bba 0x30404d86148043 0x384026832d0896 0x162407b890b026a)) (q (w 0x14dc2ba85510c6a 0x1ac00384cb0c7e 0xcb430440218042 0x216412487c900ae) (w 0x1dac31f85750eba 0x132c31985dd0c6a 0x1ac0108293000e 0x1ca40208761008e))) (q (q (w 0xa43a98007007a 0x19d407486928043 0x6601480190e52 0x11d42a481eb1201) (w 0x5243cf86b10b2a 0x38c17087bb0bba 0x258c102403d800e 0x25a403e84b303a6)) (q (w 0xc2c05581d90ce6 0x1e7c358803d0b8e 0x1dac31f85370292 0x17043bc87bb0c6a) (w 0x177435482e10c7a 0x1d8400384c70c66 0xa43a980190082 0x69200cc0070042))))) (q (q (q (q (w 0x48c33582071276 0x18fc29b859f03e2 0x7941168007099e 0xfac4f282ea8043) (w 0x1f3c156873b0d12 0x29c05580a90cd6 0x131439882770042 0x18fc2cf822d0032)) (q (w 0x8637e8007099e 0x640cc823b0025 0xa6138872c8027 0x4c48e8289019d) (w 0x18fc2cf822d0a6e 0x840148007099e 0x1c440b340138032 0x1bec00a870a808f))) (q (q (w 0x4e00c80210026 0x1c7c00982570069 0x8425f82648043 0x4e003807f0026) (w 0x12f4010c2650e61 0x1a1a01ac0070cda 0x82423c866910ae 0x1bec4be82d50242)) (q (w 0x12f44e880290e42 0x6401080350a22 0x133431f857500d6 0x192010c0070026) (w 0x14dc385822d0e1e 0x95c1d440358eb6 0x133431f8021006a 0x1c03f80070026)))) (q (q (q (w 0x1bf4010c03f0027 0xd4260871e806b 0x14c41b88664806b 0x8437d80190d06) (w 0x10c17e4021806a 0x8c41f286bd1462 0x904122857b021e 0x170429b85510b2a)) (q (w 0x18fc2d681450c7a 0x238c19686330ef2 0x132c31a876b09be 0xd6003829310b2) (w 0x8426084bf0e45 0x14dc07180348043 0x5e44b68142807f 0x15c19a80d90966))) (q (q (w 0x1d7415480350c12 0x18cc2ee863f0a6e 0xa4c42c832d0f5e 0x18d43b584df11c6) (w 0x120401080070996 0xa3a009c0130032 0xb7c2018363009e 0x1af4013830105fa)) (q (w 0x15ec46e85af0b6a 0x1c4c0e7828b132e 0xab40f8890d0fd6 0x167c31d822d03ce) (w 0x18f42e087bb0a6e 0x18fc319877904f6 0x2b2010c007098e 0x334000889b0312)))))) (q (q (q (q (q (w 0x14dc2a886bd01c2 0x131c31987bb0c7e 0x1a22000c55f000e 0x6433586fd016e) (w 0xa241d48199004f 0x40018005006b 0x642be857b0a52 0x4c263863f0a6e)) (q (w 0xd41614001800e 0x1eec2d6808b055e 0x6424080210c7e 0x4c26386330ef2) (w 0x8bc3214003800e 0x2002c0070516 0x18cc3bc827b0006 0x642408021098e))) (q (q (w 0x60038013000a 0x2cc03d837d085d 0xdc42468783001e 0x1a1c33485111396) (w 0x64000872d0e3e 0xe26086fc8003 0x6400180150751 0x1c7c4e886848007)) (q (w 0x442880030e5a 0x1c263863f0a6e 0x6424080130042 0xfac50780ce8003) (w 0x8b40f382ad121e 0xf9a001c0a90156 0x162d1852705ca 0x139c14083ad01c9)))) (q (q (q (w 0x154c0d9822f1132 0x8616182190b0a 0xf9c165802d06c5 0x149c172809d05fa) (w 0x9a016c5a30b5e 0x561d48019002a 0xb3405989cf001d 0x1c7c34386690a22)) (q (w 0x18ec00183a9002a 0x1eec31f85370b3e 0x131c319877904f6 0x4c00080a7000e) (w 0xfc31f40018032 0x15a00ac007098e 0x1eec06f8021005a 0x1de40ba863d0b82))) (q (q (w 0x18fc2d682930c66 0x18d400a80a90156 0x3e2010c007098e 0x1bf434481b70166) (w 0x29c47b80190cd6 0x1741008354804f 0x23c00e80e700da 0xa0c103837100e6)) (q (w 0x1bec33487210372 0x1c9c013871f0d0e 0xffc0018021038e 0x1eec29b859f0c76) (w 0x10dc31f84df09d2 0x18d43b582930f92 0x9ec0008015014e 0x1c26386330ef2))))) (q (q (q (q (w 0x600c84810026 0x1c2a001c0410e75 0xd5c02e40158036 0x1ec15a89f1011e) (w 0xdc4005807900e6 0x1a5c33c81b9040e 0xf400180150082 0x18d43b5863f0a6e)) (q (w 0xb840ce81610712 0x1c26386330f76 0xbfc1de84248017 0x36406f885b05fa) (w 0x1774240879f0016 0xb840ce863d0b82 0x1c26386330f76 0x600980190002))) (q (q (w 0x1c0ac80cb088d 0x49431b87188017 0xa3c25785068037 0xb042da88350806) (w 0xb7c2fe8997057a 0x65429b801b05ca 0x1de403581550016 0x18fc2ba86330f76)) (q (w 0x2b2010c007098e 0x1c2fe86430962 0x168c01183e6804f 0x8434f89970582) (w 0x9c026863d0b82 0x2c0ca877902aa 0x154407085750036 0x14dc31987bb00d6)))) (q (q (q (w 0x4c00384c70c7e 0x2094002401b8002 0x18fc2ba86cf0afa 0x1c263863d0b82) (w 0x1605480ab00d6 0xeb41df879b01c9 0x139c0df828108e2 0xa2c11788990552)) (q (w 0x49410887188043 0x5540ca8021000a 0x18fc2ba86350016 0x131c31987790f76) (w 0x6c054806b000e 0x18c2002c0010026 0x18bc19184810f3e 0x18f42e087f903ea))) (q (q (w 0x1eec170819d0bba 0x1400384c70c66 0x600c80130002 0x137c3bc88c70f61) (w 0x21640a282a9065a 0x163bc84330f92 0x2242003c9d10e51 0x25a2005c165088a)) (q (w 0xe3409b40138776 0x100c3a040198572 0x18cc3bc83428037 0x3a010c63d0b82) (w 0x1cb2011c82f1196 0x9e000873b062e 0x6ec0b084350049 0xb601382ad0712)))))))) (q (q (q (q (q (q (q (w 0x191c01281d50341 0x31c1c4802d0ec2 0x103c0b1402d804e 0x95c0138243099a) (w 0x12c0c34035805a 0x1c4c12f846d04fe 0x65c495817909f2 0x167c2d680c7055a)) (q (w 0x18ec31386330bba 0x154410b8575003e 0x1d8400fc4cf0c7e 0x9c3ad802d006a) (w 0xb40048014805b 0x9e00080270712 0xb60a081bb1235 0x14642f240358002))) (q (q (w 0x131418b803d8002 0x9c01a803f8002 0x5b40368278806b 0x9a021c001043a) (w 0xbc2016c001005a 0x23404b404d8002 0x13413a83d10436 0x15e4175855d0de6)) (q (w 0x1ca433487850542 0x1a1c38f80010082 0xd4013802d0082 0xd61508344805b) (w 0x1314027c1a70c39 0x22028c00104ae 0x17637e80578002 0x9c016806100a2)))) (q (q (q (w 0x14401f802680a3 0x48c36084ce807f 0x43c282a104a6 0xfc38f8007042e) (w 0x1e0138041005a 0x1c013c6e70ec5 0xfe0008578805b 0x12e4028c3170e71)) (q (w 0x1c22030c001000e 0x1d7c3a780f3006a 0x4201ac00113a2 0x40401182e704ea) (w 0xa84026855d03f6 0x1a5433b87850002 0xd40ea82550a72 0x184395873913a2))) (q (q (w 0x4600080070ec6 0x443b18057009d 0x1dca003c001000e 0x448b83f1048e) (w 0x1c111861c8023 0xe201ac001005a 0x12dc01a873106b6 0x1c0088061008a)) (q (w 0x119c34c4007805a 0xb618b87308023 0x8a40a980590315 0x123c144828d053e) (w 0x16b42ba876b0866 0x10b431f863502f6 0xab426f89010992 0x7841fc40358002))))) (q (q (q (q (w 0x1c27481d502e2 0xea01cc0010282 0x10c04782d700de 0x29414c8077038a) (w 0x40dd81410f0a 0x13a428b86890cd6 0x1c7c39b83ff000e 0x10e25e87308077)) (q (w 0x249201dc71f0076 0x1c7c0038043055a 0xe7c026403b8076 0x16ea01dc03b0712) (w 0x10dc03488290802 0x343348371003a 0x13a418b87850532 0x9ec31a876b0282))) (q (q (w 0x11c423281750f32 0x18cc3bc84df0e82 0x3600080070996 0x76144878504a5) (w 0x9ec0a0800d0866 0x132c3198779055a 0x1ca2006c001000e 0xec000800d062e)) (q (w 0x8cc1718048801b 0x126c247825f085a 0x5841568741121e 0x167c2d680c709be) (w 0x1de431a876b0c7e 0x1c01dc4cb0c66 0x74303400d801a 0x43b580070282)))) (q (q (q (w 0x1de431f85ad0c6a 0x27ca00ec4c70c66 0x1c27481710072 0xe600087850282) (w 0x9e2006c01d0019 0x402f8677040e 0x10e0068738803b 0x4006872b062e)) (q (w 0x1a044178094808b 0x50a024c0010f0a 0xef41dd80490512 0x19143ab8695050a) (w 0x31c170849b0cee 0x5041568045000e 0xbea027c001001a 0x19142dc84f30ba6))) (q (q (w 0x7420682db0936 0x1244144829d02de 0x1a5433b89130092 0xa141dc83bd0776) (w 0x5c413184370592 0x6ec156804f0e9e 0x31c3ab8141000e 0x4021800d008a)) (q (w 0xe4079874e803b 0x34022801d0ebe 0x1f140b484ee801b 0xb0412c84ad0466) (w 0x262c0e4820b057e 0x7603581590336 0x1dac00e802d0e45 0x18fc31a859f0aea)))))) (q (q (q (q (q (w 0x20d200ec0010992 0xa34160822902a6 0x52c3a08021091e 0x1de426f827b055a) (w 0x1ac2d685750ed6 0x132c31f86350c66 0x1c1f1801d07fe 0x4049892a803b)) (q (w 0x16b42ba87190246 0x7426682170c7e 0x760068257034e 0x1ffc05381070069) (w 0x1c265863f0aa2 0x84386801e8043 0x74265863b0c4e 0x5944d6401d801a))) (q (q (w 0x59436d402192d2 0x1fa40338127064e 0x74028402d89be 0xd600e872b0002) (w 0xe1415983f3043d 0x4207878504a2 0x95c0d3867706e2 0xd41ad874f0e72)) (q (w 0x20ba021c01d001a 0x19dc0d189c70512 0x23ec28a83bb144e 0x1e1406384e90576) (w 0x43af806b0d2a 0x10c39c87850062 0x740068035000e 0xc74404400d8002)))) (q (q (q (w 0xc600686fc803b 0xc400083170df5 0xa241294035801a 0xf8c01584370f92) (w 0x40a08785000e 0xb8435881a88057 0x1c0c1f1802b0f3e 0x18cc2ee86350ed6)) (q (w 0x1c265863d0b82 0x3ec01c87008057 0x1c0c083802b0902 0x43c280070996) (w 0xb2015c00d006a 0x170431a876b0042 0x137c03584cb0c7a 0xf8411b825a8043))) (q (q (w 0x83c0b9861b00ce 0x1e7c1dd859b1132 0xf8c26f81070042 0x177431a876b0e06) (w 0x1c26586330ef2 0x8600084810f0a 0x1a0c24681ad0709 0x1e1400384e90a2a)) (q (w 0x1994000800d0062 0x3401a802b0042 0x24384400780ae 0x1e0008007001a) (w 0x1c004c39b0099 0x88c3c28250801b 0x8600080070282 0x1c00686e90099))))) (q (q (q (q (w 0x1341ce8796801b 0x840068007096e 0xb600380bd0057 0xb438380890df9) (w 0xf8c010802b0e02 0x15c0068007096e 0x440ac869c800f 0x4128400d88ce)) (q (w 0x86000824e8023 0x1e12015c00104a5 0x4123402d8002 0xd600080b48063) (w 0xa7201cc0010541 0x405240438002 0x1260008544808b 0xaca019c0010065))) (q (q (w 0x418b404f8002 0x16600084da80a3 0x14a02fc0010c39 0x413740538002) (w 0x18e000822280c3 0x882032c001027d 0xa5408940018002 0x10cc42f8901051a)) (q (w 0x13941d1850880cf 0x19543b5848e80d3 0x100416180b90432 0x11c42c0830b0b0a) (w 0x1ae26f82ad08e6 0x1be480842d0171 0x1b408680ed04cd 0xca036c0d5010a)))) (q (q (q (w 0xba01cc0070072 0xbe022802d00da 0x50a022c2c103ad 0xd1c017804509e2) (w 0x1c9c3cc89010772 0x19ac01c873b09be 0x15d43b587790e26 0x18fc31a86330b3e)) (q (w 0x1cdc39982ad0996 0x1cbc37e87390e3e 0x42017c0070d12 0xba008c03500ca) (w 0xa24019402f80ae 0x1cec26f882d0067 0x132c31a876b007a 0xbc240872f0e72))) (q (q (w 0x2638f8009000e 0x40b582b704d5 0xd62c6875e805f 0x1c3a286850e8d) (w 0x1ce402c873a8073 0x422001c0090006 0xab424a849b0eaa 0x18fc2cf872f018e)) (q (w 0x2426586330ef2 0xddc329403d800e 0x12409688a1096a 0x172024c1fd0a4e) (w 0x97a01ec003007a 0x1da43bc849b0036 0x6e1568009018e 0x50c46a811106b1))))))) (q (q (q (q (q (q (w 0xef439783df0e66 0x191400482bb0776 0x12dc398801b0bfe 0x174003800309be) (w 0xf601e801b8e72 0x5944ab84b1121d 0x31c0bc827f0d5a 0x18fc2cf896b0e66)) (q (w 0x18d43b588810bba 0x10e4319877913b2 0x24263863b0c4e 0xc26f872f007a) (w 0xe00d805d000e 0x1c8400180470d15 0x1c3a380070e86 0x18c1ad86fe8013))) (q (q (w 0x12dc1f8873d00c2 0x1d1c00483890072 0xa004c0070006 0x144390401b80a2) (w 0x8a201ec0070006 0xef40f784030466 0x1d04247825f121e 0xab406382bb09f2)) (q (w 0x18fc2cf85ad09be 0x18cc3bc86350ed6 0x26004803d0996 0x13c0dc8075005d) (w 0x15c37f40118022 0x1372004c0070012 0xd6c017c063029a 0x1cf40018513073a)))) (q (q (q (w 0x243a28007096e 0xf60038743007a 0x1d1401e84bb0dfd 0x812004c0070012) (w 0x1de43dd806f0562 0x1dac26f800b0c66 0x18d41ef833703fa 0xa4001403d8992)) (q (w 0xb3c20440298036 0xa242be85270056 0x1a427880c3111e 0x5d4005806b02be) (w 0x1de40fe885f1202 0x1c4c392802d0c66 0x18d43b5848f0b3e 0x18fc2d684df055a))) (q (q (w 0x712015c0090992 0x404075866900f2 0x10cc0f1828900a6 0x1a1c01682ad00ce) (w 0x11427840478e4a 0x123c023803d0056 0x167c2ba876b0e26 0x217c31f86350b5a)) (q (w 0xab401484df0992 0xa600d87250012 0x1bea015c0010021 0xa600d802900ae) (w 0xa401ec01b0e51 0x3c07881008053 0x11e423b8043038a 0x24e40ef80790942))))) (q (q (q (q (w 0x81c1b881e5015e 0x6c343400f800e 0x6c014872b002e 0x13e200bc03d0006) (w 0xab432f81090806 0x242658683032e 0x1a5a014c01701de 0xa600b80290082)) (q (w 0x100c01281e5029d 0xab4456825f09f2 0x167c1c48015018e 0x9631987790c7e) (w 0x31c15685010211 0x18cc3bc863f0b3e 0xf600480170996 0x5d43cf86051411))) (q (q (w 0x137c39380170016 0xcc00240418012 0x5c01681070082 0x17740fe863f0b5a) (w 0x18f42e086330ef2 0x18d43b584df0e4e 0x1c38180090996 0x132c0128033807a)) (q (w 0x92020c001002e 0x9600b84cb00ae 0xca014c0570051 0x10401280290022) (w 0xa6288803e804b 0x17fc0a188d506b1 0xb841dd849b0c8a 0xf7c08882bb0eea)))) (q (q (q (w 0xab400b80c70eae 0x3a019c00909be 0xa2433b855d0276 0x1d8c3ab86450286) (w 0x1e4a007c003005a 0x1de424d825f13d2 0xef41dd800f0ed2 0xcc3a781e50576)) (q (w 0x3e34a82ad018e 0xc00b80290ec6 0x601280010e12 0xa60018029004d) (w 0x9401484e9001d 0xb4010400f802e 0x4434a40298512 0x94000800f0e12))) (q (q (w 0x1124099851e8003 0x47c23182290c36 0x12c0f784b10466 0x243c0bc825f0682) (w 0x1c4c27c84950832 0x54063819f055a 0x18fc2cf838900ae 0x1de42ee863503fa)) (q (w 0x5c00484c90c66 0x231c2cd8048801f 0x15d41ef800b0292 0x18d43b581fd0c7e) (w 0x2426486330bba 0x15f42bd801709be 0x2264009888e8023 0x5d400581490022)))))) (q (q (q (q (q (w 0x1de43dd81fd07de 0x1dac26f87270c66 0x5c00484c90c6a 0x82005c03d0e06) (w 0x18cc01680050512 0x18f42e0863f0b5a 0x18d43b584df0e4e 0x1c0c00480170992)) (q (w 0xf402b81a70016 0x26000800f000b 0x42c041400b8d2a 0x13c0de8087119e) (w 0x1c016867706e2 0x400181a70016 0xba000c0570012 0xc0008513073a))) (q (q (w 0x12dc1ad80708013 0x5c05180030a26 0x2600480030002 0x600484bb0001) (w 0xf4349802b0e0d 0x5c3af8035000a 0xc427d40058002 0x141ce85928013)) (q (w 0x2e00380010006 0x10ec1ea83b90509 0xab40168387006e 0x2841ce8017018e) (w 0x1c00280030016 0x1402b8706800b 0x1600680018002 0x1cf2005c0070101)))) (q (q (q (w 0x1600386ff000a 0xb4c32a82f50455 0x1cb2006c181130a 0x2e00d80030016) (w 0x1dac31384d113fd 0xa3414a854903fa 0x11bc23686350c76 0x15dc26484d90746)) (q (w 0x1c94395885f1202 0x40058439055a 0x3e003801b0e42 0x3c25b800d0e45) (w 0x400584df0872 0x1c156801b0e42 0x2e02b801b0df6 0x65c15680190c65))) (q (q (w 0x4233800b0992 0x3e02b8014801b 0x360058389001a 0x2c000846d129d) (w 0x249c13081328023 0x11bc258823300aa 0x65c487825f0096 0xbdc06384f902f2)) (q (w 0x177431a81fd001a 0x4431f859f0192 0x426486330ef2 0x131400583890072) (w 0x2c17b801f055a 0x2c1c4800f0002 0x3401d800a801b 0xa3438e801c801f))))) (q (q (q (q (w 0xeec2d68627101a 0x18ec1f4846f0772 0x85c480885f0c7e 0xc156800f099a) (w 0x424085150016 0x3e262800d09d2 0x1a0c332848d0045 0x1fb426c8289005a)) (q (w 0x120428a8003001e 0x131400684e90002 0x12006c057000e 0x1c0068745096e) (w 0x31c2cc890e800b 0x196c32b859f0c16 0x18c1f880a1130a 0x12dc156873d000a))) (q (q (w 0x400187450dfe 0x16003800d0016 0xe2403180810e11 0x1c001800d0016) (w 0x16a416c400f80be 0x12341ec836d070a 0x1a5415d86770772 0x342408003005a)) (q (w 0x1454003800b0002 0x3c01384810e12 0x132003c001001a 0x1c005c003073a) (w 0x245c2878008800f 0x1c02f8003034e 0x69c014805a8007 0xc013800b0e12)))) (w 0x40028007042e 0x57001a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2694588 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),Z2610,Z3776⟩,⟨(R (R (R Z322 u5 5) u8 8) u15 15),Z1470,Z2859,(R Z3964 u15 15)⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u63 Z3227 63),Z4058⟩,⟨Z988,(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3539,Z988⟩⟩,⟨⟨(R u1 Z38 1),Z1220,Z2691,Z3826⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),Z2908,Z3985⟩,⟨(R u85 (R u65 Z868 65) 85),Z1905,Z3321,Z4125⟩,⟨Z1035,Z2276,Z3589,Z1035⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1311 u28 28) u58 58),Z2768,Z3866⟩,⟨(R u12 Z516 12),(R u32 (R u16 Z1620 16) 32),(R u123 (R u121 Z3041 121) 123),Z4010⟩,⟨Z924,(R u37 Z1969 37),Z3401,Z4143⟩,⟨(R u85 Z1069 85),Z2409,Z3658,(R u85 Z1069 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1372,Z2803,(R Z3900 u8 8)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u36 Z1773 36),(R u57 Z3111 57),Z4032⟩,⟨Z957,(R u36 Z2023 36),Z3495,Z4163⟩,⟨Z1128,(R Z2511 u33 33),Z3719,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨Z335,Z1500,(R (R Z2880 u52 52) u64 64),(R (R Z3972 u15 15) u48 48)⟩,⟨Z765,(R u37 Z1885 37),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4062⟩,⟨(R Z1010 u28 28),Z2170,Z3557,(R Z1010 u28 28)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1229 u96 96),Z2700,Z3830⟩,⟨(R u12 Z462 12),(R u63 (R u32 Z1557 32) 63),(R u57 Z2923 57),Z3997⟩,⟨Z897,(R u37 Z1910 37),Z3326,Z4129⟩,⟨Z1039,(R u37 Z2287 37),Z3615,Z1039⟩⟩,⟨⟨(R u1 Z103 1),Z1328,Z2772,Z3875⟩,⟨Z528,Z1712,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4014⟩,⟨Z929,(R u37 Z1974 37),Z3428,Z4148⟩,⟨(R u21 Z1077 21),Z2417,Z3666,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u123 Z1387 123),Z2812,(R Z3908 u8 8)⟩,⟨(R u78 Z645 78),Z1785,Z3158,(R Z4041 u48 48)⟩,⟨Z962,Z2047,Z3505,Z962⟩,⟨(R u21 Z1133 21),(R (R Z2563 u52 52) u58 58),Z3737,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1193 32),Z2675,Z3792⟩,⟨(R Z400 u80 80),(R u32 Z1511 32),Z2887,(R Z3976 u15 15)⟩,⟨(R Z774 u80 80),(R u101 Z1891 101),Z3304,Z4088⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3568,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨(R u106 (R u78 Z492 78) 106),(R u63 Z1566 63),(R u57 Z2927 57),Z4001⟩,⟨Z901,(R u101 Z1934 101),Z3333,(R Z4134 u48 48)⟩,⟨(R u21 Z1046 21),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3632,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1338 u89 89) u122 122),Z2791,Z3880⟩,⟨Z551,(R (R Z1737 u33 33) u42 42),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4024⟩,⟨Z936,(R u101 Z1987 101),Z3439,Z4152⟩,⟨(R u21 Z1083 21),Z2478,Z3684,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1429,(R u63 Z2823 63),(R Z3912 u8 8)⟩,⟨(R u78 Z654 78),(R Z1813 u100 100),(R (R Z3181 u58 58) u64 64),Z4045⟩,⟨Z970,Z2057,Z3510,Z970⟩,⟨(R u21 Z1143 21),Z2579,Z3752,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1205 u8 8),Z2682,Z3817⟩,⟨(R Z405 u80 80),(R u78 Z1532 78),Z2903,Z3981⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R Z3315 u96 96) u127 127),Z4096⟩,⟨Z1026,(R u106 Z2250 106),Z3575,Z1026⟩⟩,⟨⟨(R u65 Z71 65),Z1288,Z2764,Z3861⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R Z1601 u96 96) u127 127),(R u123 (R u121 Z3028 121) 123),Z4006⟩,⟨Z906,(R Z1957 u110 110),Z3341,(R Z4138 u48 48)⟩,⟨(R u85 Z1064 85),Z2382,Z3652,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1363 u28 28) u59 59),Z2796,Z3884⟩,⟨(R u16 (R u12 Z566 12) 16),(R Z1761 u100 100),(R u123 Z3088 123),Z4028⟩,⟨Z945,(R u101 Z1998 101),Z3447,Z4157⟩,⟨(R u85 Z1108 85),(R (R Z2485 u80 80) u110 110),Z3694,(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1445 u76 76) u96 96),Z2839,(R Z3916 u8 8)⟩,⟨(R u78 Z705 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z4052⟩,⟨Z980,(R u57 Z2080 57),Z3519,Z980⟩,⟨(R u85 Z1157 85),(R (R Z2591 u113 113) u122 122),Z3757,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),Z2613,Z3778⟩,⟨(R (R (R Z324 u5 5) u8 8) u15 15),(R u85 Z1481 85),Z2862,(R Z3965 u15 15)⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u37 Z1875 37),(R u63 Z3231 63),Z4059⟩,⟨Z989,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3540,Z989⟩⟩,⟨⟨(R u1 Z39 1),Z1221,(R Z2696 u100 100),Z3827⟩,⟨(R u65 Z437 65),(R u78 Z1546 78),Z2909,Z3986⟩,⟨Z883,(R u37 Z1906 37),Z3322,Z4126⟩,⟨Z1036,(R u37 Z2278 37),Z3591,Z1036⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1312 u28 28) u58 58),Z2769,Z3868⟩,⟨(R u12 Z520 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u123 Z3050 123) u127 127),Z4011⟩,⟨Z925,(R u37 Z1970 37),Z3408,Z4144⟩,⟨(R u85 Z1073 85),Z2412,Z3661,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1373,Z2804,(R Z3901 u8 8)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1774 36),(R u57 Z3112 57),Z4034⟩,⟨Z958,(R (R Z2035 u8 8) u48 48),Z3496,Z4165⟩,⟨Z1129,Z2541,Z3721,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1187 32),(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨Z336,(R u32 Z1501 32),(R (R Z2881 u52 52) u64 64),(R Z3973 u15 15)⟩,⟨(R Z771 u80 80),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4063⟩,⟨(R (R Z1011 u28 28) u52 52),Z2181,Z3563,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1230 u96 96),(R u37 (R u21 Z2710 21) 37),Z3831⟩,⟨(R u12 Z473 12),(R u32 Z1558 32),(R u57 Z2924 57),Z3998⟩,⟨Z898,(R u37 Z1911 37),Z3327,Z4130⟩,⟨Z1040,(R u37 Z2290 37),Z3618,Z1040⟩⟩,⟨⟨(R u1 Z104 1),Z1331,Z2776,Z3876⟩,⟨Z532,(R u36 Z1724 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4017⟩,⟨Z930,Z1983,Z3432,Z4149⟩,⟨(R u21 Z1078 21),Z2421,Z3668,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1388 u89 89),Z2813,(R (R Z3909 u8 8) u48 48)⟩,⟨(R u78 Z647 78),Z1809,Z3166,Z4042⟩,⟨Z967,Z2051,Z3506,Z967⟩,⟨(R u21 Z1140 21),(R Z2564 u52 52),Z3742,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,Z2677,Z3810⟩,⟨(R Z401 u80 80),(R u32 Z1513 32),Z2888,(R Z3977 u15 15)⟩,⟨(R Z775 u80 80),(R u101 Z1892 101),Z3307,Z4090⟩,⟨Z1016,(R (R Z2194 u44 44) u59 59),Z3570,Z1016⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1248 57),(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨(R u106 Z495 106),(R u63 Z1571 63),(R u57 Z2928 57),Z4002⟩,⟨Z902,(R u101 Z1937 101),Z3335,(R Z4135 u48 48)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2350 u42 42) u48 48),Z3635,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1339 u89 89) u122 122),Z2792,Z3881⟩,⟨Z555,(R u106 Z1755 106),(R u123 Z3083 123),(R Z4025 u48 48)⟩,⟨Z941,(R u101 Z1988 101),Z3443,Z4154⟩,⟨(R u21 Z1085 21),(R Z2482 u110 110),Z3689,(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1435,(R u63 Z2824 63),(R Z3913 u8 8)⟩,⟨(R Z670 u69 69),(R Z1815 u100 100),(R Z3182 u64 64),Z4046⟩,⟨Z971,(R Z2058 u100 100),Z3512,Z971⟩,⟨(R u21 Z1144 21),Z2586,Z3753,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1214,Z2684,Z3820⟩,⟨Z406,(R u78 Z1536 78),Z2904,Z3982⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z3317,Z4098⟩,⟨Z1028,(R u106 Z2252 106),Z3577,Z1028⟩⟩,⟨⟨Z87,Z1293,Z2765,Z3862⟩,⟨(R u106 Z505 106),(R u32 Z1608 32),(R u123 (R u121 Z3029 121) 123),Z4007⟩,⟨Z920,(R u37 Z1959 37),Z3345,(R Z4139 u48 48)⟩,⟨(R u85 Z1065 85),(R u63 Z2394 63),Z3653,(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1364 u28 28) u59 59),Z2797,Z3886⟩,⟨(R u12 Z567 12),Z1765,Z3097,Z4029⟩,⟨Z946,Z2009,Z3449,Z4158⟩,⟨(R u85 Z1109 85),(R Z2486 u80 80),Z3701,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1446 u76 76) u96 96),Z2842,(R Z3961 u15 15)⟩,⟨(R u78 Z714 78),(R (R u36 Z1840 36) u44 44),(R (R (R Z3207 u110 110) u122 122) u125 125),Z4055⟩,⟨Z983,(R (R Z2086 u33 33) u42 42),Z3521,Z983⟩,⟨(R u85 Z1158 85),(R (R Z2592 u113 113) u122 122),Z3763,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨Z331,(R u85 Z1487 85),Z2863,(R Z3968 u15 15)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u37 Z1876 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4060⟩,⟨Z990,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3546,Z990⟩⟩,⟨⟨(R u1 Z43 1),Z1224,(R Z2697 u100 100),Z3828⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1548 u96 96),Z2910,Z3990⟩,⟨Z894,(R u37 Z1907 37),Z3323,Z4127⟩,⟨Z1037,(R u37 Z2281 37),Z3613,Z1037⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1314 u28 28) u58 58),Z2770,Z3873⟩,⟨(R u12 Z521 12),(R u101 (R u65 Z1692 65) 101),Z3052,Z4012⟩,⟨Z926,(R u37 Z1971 37),Z3410,Z4145⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2413,Z3663,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u123 Z1377 123),Z2806,(R Z3902 u8 8)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1775 36),(R u63 (R u57 Z3117 57) 63),Z4037⟩,⟨Z959,Z2045,Z3500,Z959⟩,⟨(R u21 Z1130 21),Z2560,Z3722,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1189,(R Z2643 u113 113),Z3789⟩,⟨Z343,(R u32 Z1504 32),(R (R Z2884 u52 52) u64 64),(R Z3974 u15 15)⟩,⟨(R Z772 u80 80),(R u101 Z1889 101),Z3301,Z4084⟩,⟨(R (R Z1013 u28 28) u52 52),Z2188,Z3564,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1239 57),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨(R (R Z484 u14 14) u42 42),(R u63 (R u32 Z1560 32) 63),(R u57 Z2925 57),(R Z3999 u48 48)⟩,⟨Z899,(R u37 Z1913 37),Z3328,Z4131⟩,⟨Z1041,(R u37 Z2291 37),Z3619,Z1041⟩⟩,⟨⟨Z113,(R (R Z1336 u89 89) u122 122),Z2778,Z3877⟩,⟨(R Z538 u15 15),(R u36 Z1725 36),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4018⟩,⟨Z932,(R u101 Z1985 101),Z3433,Z4150⟩,⟨(R u21 Z1080 21),Z2426,Z3670,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,Z1422,(R u63 Z2814 63),(R Z3910 u8 8)⟩,⟨(R u78 Z648 78),Z1811,(R (R Z3179 u58 58) u64 64),Z4043⟩,⟨Z968,Z2052,Z3508,Z968⟩,⟨(R u21 Z1141 21),(R (R Z2565 u52 52) u58 58),Z3746,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1197 32),Z2678,Z3813⟩,⟨(R Z403 u80 80),(R u32 Z1515 32),Z2901,(R Z3978 u15 15)⟩,⟨Z830,(R u101 Z1894 101),(R (R Z3312 u96 96) u127 127),Z4093⟩,⟨Z1020,(R (R Z2195 u44 44) u59 59),Z3572,Z1020⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1251 57),(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨(R u78 Z502 78),Z1591,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4003⟩,⟨Z903,(R u101 Z1938 101),Z3337,(R Z4136 u48 48)⟩,⟨(R u85 Z1060 85),(R (R (R Z2351 u14 14) u42 42) u48 48),Z3639,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1340 u122 122),Z2793,Z3882⟩,⟨Z556,(R u106 Z1756 106),(R u123 Z3085 123),Z4026⟩,⟨Z943,(R u101 Z1996 101),Z3445,Z4155⟩,⟨(R u85 Z1103 85),(R (R Z2483 u80 80) u110 110),Z3690,(R u85 Z1103 85)⟩⟩,⟨⟨Z285,(R (R Z1441 u76 76) u96 96),Z2829,(R Z3914 u8 8)⟩,⟨(R u78 Z702 78),(R u36 Z1819 36),(R (R Z3184 u58 58) u64 64),Z4047⟩,⟨Z972,(R Z2060 u100 100),Z3515,Z972⟩,⟨Z1154,(R (R Z2588 u113 113) u122 122),Z3755,Z1154⟩⟩⟩,⟨⟨⟨Z35,Z1215,Z2686,Z3823⟩,⟨(R u1 Z408 1),(R u78 Z1543 78),Z2906,Z3983⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),Z3318,Z4100⟩,⟨Z1029,(R u106 Z2261 106),Z3578,Z1029⟩⟩,⟨⟨Z88,Z1305,Z2766,Z3863⟩,⟨Z512,(R u32 (R u16 Z1609 16) 32),(R u123 (R u121 Z3039 121) 123),Z4008⟩,⟨Z922,(R u37 Z1960 37),Z3385,Z4141⟩,⟨(R u85 Z1066 85),(R u63 Z2399 63),Z3654,(R u85 Z1066 85)⟩⟩,⟨⟨Z139,(R (R Z1365 u28 28) u59 59),Z2798,(R (R Z3897 u8 8) u15 15)⟩,⟨(R u16 (R u12 Z570 12) 16),(R u36 Z1770 36),(R Z3104 u122 122),Z4030⟩,⟨Z954,Z2011,Z3488,Z4159⟩,⟨(R u85 Z1111 85),(R (R Z2487 u80 80) u110 110),Z3716,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u21 Z1449 21),(R Z2853 u127 127),(R Z3962 u15 15)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4056 u48 48)⟩,⟨Z984,(R u106 Z2158 106),Z3524,Z984⟩,⟨(R u85 Z1159 85),(R Z2593 u122 122),Z3767,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1180,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨Z334,(R (R Z1496 u89 89) u125 125),Z2869,(R Z3971 u15 15)⟩,⟨Z764,(R u37 Z1879 37),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4061⟩,⟨Z995,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3555,Z995⟩⟩,⟨⟨(R u1 Z44 1),Z1227,(R Z2698 u100 100),Z3829⟩,⟨Z459,Z1553,Z2911,Z3992⟩,⟨Z896,(R u37 Z1908 37),Z3325,Z4128⟩,⟨Z1038,(R u37 Z2284 37),Z3614,Z1038⟩⟩,⟨⟨(R u1 Z102 1),Z1326,Z2771,Z3874⟩,⟨(R u12 Z522 12),(R u101 (R u65 Z1698 65) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4013⟩,⟨Z927,(R u37 Z1972 37),Z3417,Z4146⟩,⟨Z1076,Z2415,Z3665,Z1076⟩⟩,⟨⟨(R u12 Z155 12),(R u123 Z1385 123),(R u63 Z2811 63),(R Z3905 u8 8)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1782,(R u63 (R u57 Z3118 57) 63),Z4040⟩,⟨Z960,Z2046,Z3501,Z960⟩,⟨(R u21 Z1131 21),(R (R Z2562 u52 52) u58 58),Z3724,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1191 32),Z2674,Z3791⟩,⟨Z346,Z1507,(R (R Z2885 u52 52) u64 64),(R Z3975 u15 15)⟩,⟨(R Z773 u80 80),(R u101 Z1890 101),Z3302,(R Z4086 u48 48)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3566,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨(R u78 Z491 78),(R u63 (R u32 Z1562 32) 63),(R u57 Z2926 57),(R Z4000 u48 48)⟩,⟨Z900,(R u101 Z1932 101),Z3331,(R Z4133 u48 48)⟩,⟨(R u21 Z1044 21),Z2299,Z3620,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1337 u89 89) u122 122),Z2790,Z3879⟩,⟨Z550,(R u36 Z1728 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4021⟩,⟨Z934,(R u101 Z1986 101),Z3437,Z4151⟩,⟨(R u21 Z1081 21),Z2467,Z3680,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,Z1424,(R u63 Z2815 63),(R Z3911 u8 8)⟩,⟨(R u78 Z651 78),(R Z1812 u100 100),(R (R Z3180 u58 58) u64 64),Z4044⟩,⟨Z969,Z2053,Z3509,Z969⟩,⟨(R u21 Z1142 21),(R (R Z2567 u52 52) u58 58),Z3747,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1200 32),Z2680,Z3816⟩,⟨(R Z404 u80 80),Z1518,Z2902,(R Z3979 u15 15)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R (R Z3313 u96 96) u127 127),Z4094⟩,⟨Z1022,(R Z2218 u105 105),Z3574,Z1022⟩⟩,⟨⟨(R u65 Z70 65),Z1256,Z2753,Z3860⟩,⟨(R u106 (R u78 Z503 78) 106),Z1596,(R u123 (R u121 Z3027 121) 123),Z4004⟩,⟨Z904,(R u101 Z1941 101),Z3339,(R Z4137 u48 48)⟩,⟨(R u85 Z1061 85),(R (R (R Z2355 u14 14) u42 42) u48 48),Z3641,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1341,Z2794,Z3883⟩,⟨Z557,(R u106 Z1758 106),(R u123 Z3087 123),Z4027⟩,⟨Z944,(R u101 Z1997 101),Z3446,Z4156⟩,⟨(R u85 Z1107 85),(R (R Z2484 u80 80) u110 110),Z3691,(R u85 Z1107 85)⟩⟩,⟨⟨Z286,(R (R Z1443 u76 76) u96 96),Z2838,(R Z3915 u8 8)⟩,⟨(R u78 Z703 78),(R u36 Z1825 36),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4048⟩,⟨Z979,(R u57 Z2076 57),Z3517,Z979⟩,⟨(R u85 Z1156 85),(R (R Z2589 u113 113) u122 122),Z3756,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1218,Z2688,Z3825⟩,⟨Z429,Z1544,Z2907,Z3984⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R Z1904 u69 69) 101),Z3319,(R Z4124 u48 48)⟩,⟨Z1033,(R (R Z2274 u76 76) u100 100),Z3579,Z1033⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1310 u28 28) u58 58),Z2767,Z3864⟩,⟨(R u12 Z515 12),(R u32 (R u16 Z1614 16) 32),(R u123 (R u121 Z3040 121) 123),Z4009⟩,⟨Z923,(R u37 Z1961 37),Z3390,Z4142⟩,⟨(R u85 Z1068 85),(R (R Z2404 u15 15) u48 48),Z3656,(R u85 Z1068 85)⟩⟩,⟨⟨Z141,(R (R Z1366 u28 28) u59 59),Z2802,(R Z3899 u8 8)⟩,⟨(R u16 (R u12 Z576 12) 16),(R u36 Z1771 36),(R u63 (R u57 Z3106 57) 63),Z4031⟩,⟨Z956,(R u36 Z2017 36),Z3491,Z4162⟩,⟨(R u85 Z1112 85),(R u57 Z2490 57),Z3718,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z291 78),(R u21 Z1452 21),(R Z2858 u127 127),(R Z3963 u15 15)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3210 u110 110) u122 122),Z4057⟩,⟨Z985,(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3525,Z985⟩,⟨(R u85 Z1167 85),Z2594,Z3775,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
