import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2753784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362632278) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 1794253) (lf 139104127393965)) (node (node (lf 10268778631) (lf 16913268832) (lf 10268778631) (lf 10268778631)) (lf 15906218125) (lf 6107603027) (lf 17114833147)) (node (lf 10182981044251920580612) (lf 4228177943) (lf 14967087323) (lf 3211553)) (node (lf 10403094669) (lf 140750106329264) (lf 53332488618016) (lf 3277149))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (lf 97318121824393) (lf 6241755149) (lf 1144045712696983726)) (node (lf 13758472325) (lf 12819226791) (lf 50583239802900) (lf 69827243663455)) (node (lf 14295670933) (lf 8254906427) (lf 14832853205) (lf 3162411)) (node (lf 122058542629006) (lf 15369543813) (lf 59930162274341) (lf 3342701))) (node (node (node (lf 1006706695) (lf 12080472116) (lf 1006706695) (lf 1006706695)) (lf 483375) (lf 6375989319) (lf 811059)) (node (lf 2951695233922430500872) (lf 11879702697) (lf 47834259308566) (lf 141304359002337)) (node (lf 118207768879239) (lf 1548461) (lf 69825498701911) (lf 3326269)) (node (lf 29140078370853) (lf 15503777927) (lf 61029808136231) (lf 116557896908816))) (node (node (node (lf 13355901063) (lf 126458065109076) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 1712209) (lf 1859763)) (node (lf 1812127763) (lf 29140480991253) (lf 15101272279) (lf 3227913)) (node (lf 119309428007063) (lf 17114325179) (lf 140202699612375) (lf 3342663)) (node (lf 125905692565637) (lf 14564335753) (lf 1925227) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 15302156388) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 1925327) (lf 8523735143)) (node (node (lf 92919001325701) (lf 15772450916) (lf 92919001325701) (lf 92919001325701)) (lf 3288719375) (lf 12470404365078758055954) (lf 17114816699)) (node (lf 117108257235091) (lf 4161060886) (lf 9224371956933029675162) (lf 3326241)) (node (lf 14832279693) (lf 1859779) (lf 1153045214564942040) (lf 3277151))) (node (node (node (lf 9463472261) (lf 125355600674856) (lf 9463472261) (lf 9463472261)) (lf 128105521225897) (lf 15906513101) (lf 7449976881)) (node (lf 9731956871) (lf 16040583343) (lf 9003002018649834406084) (lf 69827176546398)) (node (lf 1677910035) (lf 9224227824150620029082) (lf 15101305045) (lf 3309867)) (node (lf 158336117121048) (lf 8412670172895966150788) (lf 59380406452260) (lf 3285391))) (node (node (node (lf 1543626759) (lf 14228676692) (lf 1543626759) (lf 1543626759)) (lf 1433773) (lf 6375989263) (lf 2056437)) (node (lf 97316511015053) (lf 11879653521) (lf 135804250415255) (lf 141304291885280)) (node (lf 1253401) (lf 139100905971885) (lf 12913153249393756520526) (lf 3277119)) (node (lf 55528088969221) (lf 14564253893) (lf 60480052314150) (lf 126453501706256))) (node (node (node (lf 13745036271623) (lf 139652204838996) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 6510223437) (lf 16980549845)) (node (lf 10403094675) (lf 29140413874196) (lf 123709622493337) (lf 3211535)) (node (lf 972878684850667668) (lf 12819308721) (lf 14967038159) (lf 3260747)) (node (lf 8412526040113556504708) (lf 1044949476048404616) (lf 1007723) (lf 15771828248)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 1679437) (lf 8523735087)) (node (node (lf 11342585993) (lf 15772467302) (lf 11342585993) (lf 11342585993)) (lf 7449468967) (lf 14698602707) (lf 139104127525053)) (node (lf 10268876933) (lf 101716973658265) (lf 1567305453124927572) (lf 3309861)) (node (lf 120958896783500) (lf 55531042021381) (lf 1859683) (lf 3162467))) (node (node (node (lf 10000375941) (lf 16912810024) (lf 10000375941) (lf 10000375941)) (lf 8560118005452542083208) (lf 15906611405) (lf 7382859824)) (node (lf 13892722831) (lf 26941189333009) (lf 9003002017000365523092) (lf 572024230268092478)) (node (lf 5838675991) (lf 12685107381) (lf 139103053717709) (lf 3244337)) (node (lf 319523) (lf 1468229559387799623) (lf 8707908163813707907236) (lf 3187075))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 1433763) (lf 14966989007) (lf 2056439)) (node (lf 936845489248256140) (lf 3959857203) (lf 8191327264458147414166) (lf 3227907)) (node (lf 18143619751945) (lf 8523341883) (lf 140202833862875) (lf 3227973)) (node (lf 88255274414894044026257412) (lf 14027382921) (lf 8781695141208057757862) (lf 139647641436176))) (node (node (node (lf 22541666230281) (lf 14362173526) (lf 22541666230281) (lf 22541666230281)) (lf 12685025453) (lf 12396644407632502292496) (lf 16443416757)) (node (lf 29138736029715) (lf 9002857885867424759972) (lf 1794139) (lf 3211543)) (node (lf 155035032051730) (lf 17248526521) (lf 1843297) (lf 3244369)) (node (lf 2751782919) (lf 647245) (lf 2056427) (lf 11275624488)))) (node (node (node (node (lf 1089541) (lf 2064547) (lf 1089541) (lf 1089541)) (lf 26391030841352) (lf 6241755205) (lf 140203773452495)) (node (node (lf 9731940485) (lf 2064619) (lf 9731940485) (lf 9731940485)) (lf 11879702695) (lf 51132995625029) (lf 9445872513899808129212)) (node (lf 117108257235077) (lf 4228358203) (lf 123709890978005) (lf 3227943)) (node (lf 14966546575) (lf 15369609413) (lf 1876069) (lf 3342691))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 368675) (lf 1695823) (lf 1007715)) (node (lf 1187857) (lf 3288703017) (lf 52232641470487) (lf 9445881521099733975230)) (node (lf 10268893331) (lf 16980091067) (lf 1826911) (lf 3195197)) (node (lf 1368227) (lf 15503843527) (lf 1892455) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 1925307) (lf 13893165199) (lf 2056419)) (node (lf 1543675923) (lf 12550840499) (lf 9076798001593970114710) (lf 3326211)) (node (lf 17593863929864) (lf 17114325179) (lf 15101321431) (lf 3162439)) (node (lf 125906229469349) (lf 14027366537) (lf 15638257893) (lf 98966247473176))) (node (node (node (lf 84122371432583) (lf 125359358771296) (lf 84122371432583) (lf 84122371432583)) (lf 11611185293) (lf 14027432081) (lf 2056315)) (node (lf 46730922074117) (lf 9002857885867424645268) (lf 6241869851) (lf 3277083)) (node (lf 1532059) (lf 1153025970829459632) (lf 53332555735073) (lf 3277139)) (node (lf 6912532487) (lf 876635) (lf 7315497005) (lf 1597603))))) (node (node (node (node (node (lf 155655) (lf 15033172003) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 1925325) (lf 1067481769849749676)) (node (node (lf 11342520455) (lf 139653010145376) (lf 11342520455) (lf 11342520455)) (lf 8707709976289488437388) (lf 5704933395) (lf 16980599003)) (node (lf 10182981059645083369476) (lf 4161159206) (lf 16846135515) (lf 3244321)) (node (lf 14832328853) (lf 1614019) (lf 141302345490653) (lf 3293533))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 128104984289447) (lf 3984911095072614285324) (lf 1076488969238724782)) (node (lf 13758734477) (lf 11745419407) (lf 46734747664404) (lf 69827243663423)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 16980353243) (lf 3195179)) (node (lf 122058542596238) (lf 125908377247941) (lf 59380406698052) (lf 3162479))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 7449731143) (lf 679987)) (node (lf 2951695242168969052172) (lf 11879702673) (lf 51682885550102) (lf 17249067261)) (node (lf 14429642899) (lf 16980091053) (lf 69825498701903) (lf 3162431)) (node (lf 55528357437477) (lf 118211393151111) (lf 60480052543558) (lf 117657408552976))) (node (node (node (lf 13356032135) (lf 14227955796) (lf 13356032135) (lf 13356032135)) (lf 7315267629) (lf 6510223439) (lf 1728691)) (node (lf 3422740499) (lf 33538661720085) (lf 123709622509721) (lf 3326217)) (node (lf 119309428007061) (lf 17114325167) (lf 14967070935) (lf 3162443)) (node (lf 125906229436549) (lf 15638143113) (lf 893035) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 15435874339) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1794243) (lf 7449927759)) (node (node (lf 10268778629) (lf 16913301604) (lf 10268778629) (lf 10268778629)) (lf 7449485359) (lf 14430150867) (lf 141304224768189)) (node (lf 12147925139) (lf 34088216215574) (lf 1810525) (lf 3178789)) (node (lf 103364428988556) (lf 1613893) (lf 1153045214564942032) (lf 3293535))) (node (node (node (lf 10000343173) (lf 126455112319016) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 14832738501) (lf 7449747505)) (node (lf 96216999387271) (lf 16040452239) (lf 8117540287063797563540) (lf 69827176546366)) (node (lf 47830433718291) (lf 1548349) (lf 139103322218701) (lf 3326251)) (node (lf 158336117121040) (lf 1630279) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 7449731087) (lf 2007267)) (node (lf 114910844559503) (lf 797232803100295312) (lf 122609976631447) (lf 3162371)) (node (lf 18143619768341) (lf 16980091061) (lf 12913288357932669026382) (lf 3326271)) (node (lf 55528894341157) (lf 15637995717) (lf 135805189808295) (lf 9664552976))) (node (node (node (lf 22541666164743) (lf 123159664394326) (lf 22541666164743) (lf 22541666164743)) (lf 4094009357) (lf 53331750395921) (lf 16980549813)) (node (lf 10403111059) (lf 32988905898004) (lf 14564368537) (lf 3244303)) (node (lf 972878684850667656) (lf 17248542905) (lf 17114587351) (lf 3293515)) (node (lf 1368103) (lf 1044953874094915720) (lf 1941739) (lf 16912678936)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 216195324652584968) (lf 5436448837) (lf 69826438291535)) (node (node (lf 11342651529) (lf 16913317990) (lf 11342651529) (lf 11342651529)) (lf 4228243471) (lf 14430134419) (lf 9445872513900345131228)) (node (lf 12147957909) (lf 12416524441) (lf 1567305453124927564) (lf 3326245)) (node (lf 120958896734348) (lf 1459212463857246212) (lf 6913040483) (lf 3195235))) (node (node (node (lf 11074117765) (lf 139649252048936) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123400) (lf 14832738445) (lf 60480387940400)) (node (lf 11745222791) (lf 3288719401) (lf 9003002018649834291348) (lf 141304358887647)) (node (lf 5838659603) (lf 1548475) (lf 14832804045) (lf 3309873)) (node (lf 417827) (lf 1468220762757849094) (lf 9003056068993060733092) (lf 3219847))) (node (node (node (lf 2582715319200744800263) (lf 1597547) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1532079) (lf 16040730831) (lf 2023651)) (node (lf 936845489248256136) (lf 3557187603) (lf 9076798002144061571222) (lf 3252619)) (node (lf 17593863946260) (lf 8523341871) (lf 15101321435) (lf 3260741)) (node (lf 99517413531813) (lf 15638143175) (lf 9076843046387410583718) (lf 10200834072))) (node (node (node (lf 9739988966106397196292) (lf 15772336214) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686285) (lf 15101206735) (lf 17114783975)) (node (lf 46730922074131) (lf 9002857885867424759956) (lf 6376104027) (lf 3277079)) (node (lf 155037179535378) (lf 17248526513) (lf 53332690051153) (lf 3342673)) (node (lf 6912548903) (lf 745549) (lf 1941613) (lf 12080021539)))) (node (node (node (node (lf 1409359877) (lf 17046683683) (lf 1409359877) (lf 1409359877)) (lf 26391030824968) (lf 7315497029) (lf 140203773452463)) (node (node (lf 112709673787525) (lf 17046683755) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 46734814781461) (lf 9335178535360133824700)) (node (lf 117110136316053) (lf 4094124083) (lf 139103322218715) (lf 3260711)) (node (lf 104463940632718) (lf 13758931077) (lf 59930162520133) (lf 3195245))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 483373) (lf 5436465223) (lf 1007699)) (node (lf 26940249612301) (lf 3288702993) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 118207768879251) (lf 12685058221) (lf 53332690034775) (lf 3244349)) (node (lf 1466531) (lf 13893165191) (lf 61029808365639) (lf 92368640737296))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430754) (lf 16040845519) (lf 2056403)) (node (lf 1812111379) (lf 12148170899) (lf 123709622509781) (lf 3350935)) (node (lf 101715094462613) (lf 1564847) (lf 140202833862863) (lf 3211591)) (node (lf 125905424130181) (lf 15638143173) (lf 128108608659625) (lf 13087473688))) (node (node (node (lf 92918464454791) (lf 126458870415456) (lf 92918464454791) (lf 92918464454791)) (lf 15906218149) (lf 15101206673) (lf 8523833435)) (node (lf 46732801155093) (lf 4228276263) (lf 6376087635) (lf 3293467)) (node (lf 1794203) (lf 140750240579768) (lf 53332622934096) (lf 3293523)) (node (lf 88859811084653856798556166) (lf 1486246157188972620) (lf 13429720636300764741676) (lf 14227767331))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15033720928) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 783718705347707014) (lf 1695939) (lf 1135037413930401964)) (node (node (lf 84122371432581) (lf 126459138850916) (lf 84122371432581) (lf 84122371432581)) (lf 3288719399) (lf 6107619411) (lf 16980598971)) (node (lf 10268876947) (lf 4161159190) (lf 14832853147) (lf 3277089)) (node (lf 12684845197) (lf 1630403) (lf 9445746397716005191888) (lf 3342685))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 128104984289445) (lf 14027432133) (lf 1144045712696787118)) (node (lf 918828891648401540) (lf 16040452263) (lf 50583239688212) (lf 69827243532351)) (node (lf 7822230218758660702340) (lf 12819341499) (lf 123709890928845) (lf 3244331)) (node (lf 53328528744465) (lf 117111747289221) (lf 59380406698020) (lf 3211631))) (node (node (node (lf 2617319431) (lf 16912908340) (lf 2617319431) (lf 2617319431)) (lf 483363) (lf 5302181903) (lf 67076786634802)) (node (lf 2951695242168969052168) (lf 11879686313) (lf 122610110882003) (lf 17249067233)) (node (lf 14429642887) (lf 2072765) (lf 69825364451415) (lf 3211583)) (node (lf 29139809902597) (lf 127008023044231) (lf 60480052543526) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009381) (lf 53331750412305) (lf 9224480056518695862450)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 14564384921) (lf 3244301)) (node (lf 828746454143238280) (lf 12819341489) (lf 17114587355) (lf 3195211)) (node (lf 6641602578041397330052) (lf 1044953874766020804) (lf 909419) (lf 126454038577176)))) (node (node (node (node (lf 1204359) (lf 15436374118) (lf 1204359) (lf 1204359)) (lf 22542605918217) (lf 1925339) (lf 7449927727)) (node (node (lf 11342520453) (lf 139653278580836) (lf 11342520453) (lf 11342520453)) (lf 4228243495) (lf 14698586323) (lf 141304224653533)) (node (lf 14295408787) (lf 12416622761) (lf 53332555817045) (lf 3195173)) (node (lf 120956615032972) (lf 55531042086981) (lf 1153045214564909264) (lf 3318163))) (node (node (node (lf 11074084997) (lf 11275165736) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 15906480325) (lf 7315529777)) (node (lf 113809185431687) (lf 8781505959783715618958) (lf 9003002018649834406036) (lf 69827176415294)) (node (lf 1677910023) (lf 173726931304492) (lf 15101305037) (lf 3178801)) (node (lf 1335331) (lf 56630687948871) (lf 9003074085041039229124) (lf 3342703))) (node (node (node (lf 2617434119) (lf 15033983072) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 4058707078566841466894) (lf 2007251)) (node (lf 792713258540826760) (lf 1466419) (lf 118211661586583) (lf 3187075)) (node (lf 13745439023113) (lf 16980091053) (lf 12913288357382577635406) (lf 3350935)) (node (lf 55528894275589) (lf 14564335815) (lf 9076870068535266394310) (lf 15771762704))) (node (node (node (lf 13745036271621) (lf 125358687682646) (lf 13745036271621) (lf 13745036271621)) (lf 7315365933) (lf 5436448785) (lf 16443547861)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 15101272217) (lf 3178773)) (node (lf 972878684850651272) (lf 17248542897) (lf 17114587343) (lf 3342667)) (node (lf 3154452519) (lf 1044953874766020744) (lf 1958123) (lf 139648178307096)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 26391030841380) (lf 6241787981) (lf 69826438291503)) (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 14698569875) (lf 9445872513900345131196)) (node (lf 14295441557) (lf 101716906541208) (lf 1567303803656110156) (lf 3162407)) (node (lf 10403111055) (lf 1459221259950268420) (lf 13060772241828668530722) (lf 3228003))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034107016) (lf 15906480269) (lf 7382630448)) (node (lf 13892968591) (lf 3288719377) (lf 1761367) (lf 9445881521099734106334)) (node (lf 5838659591) (lf 16980091067) (lf 16980353237) (lf 3326257)) (node (lf 811043) (lf 1468229558850871302) (lf 9003074083391570215076) (lf 3342715))) (node (node (node (lf 10134560903) (lf 1925315) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 14966972615) (lf 2023635)) (node (lf 936845489248239752) (lf 483379) (lf 9076770979996205891734) (lf 3260675)) (node (lf 13745371906056) (lf 1432213954964701230) (lf 123710025162959) (lf 3293509)) (node (lf 125905692598437) (lf 14564253833) (lf 9076870068535266164902) (lf 10939990040))) (node (node (node (lf 9740061023700435124228) (lf 16913186902) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 14027448465) (lf 17114783959)) (node (lf 46732801122323) (lf 9002839869819446395028) (lf 6241869907) (lf 3195163)) (node (lf 155037179789339) (lf 17248493745) (lf 53332690051105) (lf 3162451)) (node (lf 56627600613383) (lf 745551) (lf 7315693645) (lf 12080930868)))) (node (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 5167947789) (lf 131407143362735)) (node (node (lf 11611021453) (lf 17047576702) (lf 11611021453) (lf 11611021453)) (lf 11879702671) (lf 51132995510293) (lf 9445872510601273245884)) (node (lf 12147925125) (lf 8254890043) (lf 15101305051) (lf 3309863)) (node (lf 122056126677134) (lf 15369674949) (lf 59930162520101) (lf 3260781))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876589) (lf 6376005711) (lf 1007667)) (node (lf 26940249612297) (lf 3288670225) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 10268893319) (lf 1548469) (lf 69825498701915) (lf 3277117)) (node (lf 1859747) (lf 15503909063) (lf 61029808365607) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 16040714383) (lf 2056371)) (node (lf 3422724115) (lf 12550824083) (lf 14564384981) (lf 3178761)) (node (lf 119307280507029) (lf 17114325167) (lf 15101321423) (lf 3227975)) (node (lf 99517413499013) (lf 14564237449) (lf 15638257833) (lf 116558433779736))) (node (node (node (lf 9731907719) (lf 15033262176) (lf 9731907719) (lf 9731907719)) (lf 12684992653) (lf 1728595) (lf 8523833403)) (node (lf 46732801122309) (lf 4228276247) (lf 8255168603) (lf 3326235)) (node (lf 14698111123) (lf 140750240579760) (lf 53332622934048) (lf 3178845)) (node (lf 96218610196615) (lf 1695949) (lf 139104127590605) (lf 14228414548))))) (node (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 1035920284480454790) (lf 1794255) (lf 1957999)) (node (node (lf 9731907717) (lf 15301697636) (lf 9731907717) (lf 9731907717)) (lf 4228259887) (lf 5839151123) (lf 17114816731)) (node (lf 99516071190675) (lf 3355754518) (lf 14967070875) (lf 3293473)) (node (lf 14832328845) (lf 1728707) (lf 1013431976714764496) (lf 3211615))) (node (node (node (lf 4630814725) (lf 123156577386536) (lf 4630814725) (lf 4630814725)) (lf 101716705222793) (lf 14832771277) (lf 7449976913)) (node (lf 1216014783430647814) (lf 12819226767) (lf 121510330785941) (lf 69826438225983)) (node (lf 1237015) (lf 12819325083) (lf 139103322218709) (lf 3260715)) (node (lf 158331889188880) (lf 125908377182341) (lf 55531914428452) (lf 3260783))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 10994736881380318609442) (lf 7449862223) (lf 2023669)) (node (lf 2951695242168969035784) (lf 11879686289) (lf 119311441748167) (lf 17249050849)) (node (lf 963853893275631750) (lf 12685058221) (lf 69825364418639) (lf 3244351)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 56631426072614) (lf 125353990062096))) (node (node (node (lf 1122313) (lf 16913170516) (lf 1122313) (lf 1122313)) (lf 3020201997) (lf 5436465169) (lf 16980549861)) (node (lf 10134659219) (lf 32988906012692) (lf 15101272277) (lf 3293453)) (node (lf 972861642219094152) (lf 17248542909) (lf 140202699579599) (lf 3244363)) (node (lf 8412490009117514285188) (lf 972891882010476680) (lf 876643) (lf 10201423896)))) (node (node (node (node (lf 1335431) (lf 876579) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 1053962173398220994) (lf 8523735119)) (node (node (lf 10268844169) (lf 15435915366) (lf 10268844169) (lf 10268844169)) (lf 3154436111) (lf 14295916691) (lf 139104664395965)) (node (lf 117110136283283) (lf 12416622745) (lf 53332555767885) (lf 3227941)) (node (lf 120958896783508) (lf 46734412128261) (lf 1153045214430691536) (lf 3342687))) (node (node (node (lf 13221568645) (lf 15771959336) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 13758931085) (lf 7382859856)) (node (lf 11745239183) (lf 1450033) (lf 9002984002601856041108) (lf 69826371108926)) (node (lf 47830433718279) (lf 173726931255340) (lf 16980386013) (lf 3211569)) (node (lf 303139) (lf 56630687883271) (lf 9003074085041039229092) (lf 3252619))) (node (node (node (lf 4764917767) (lf 15302418532) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 14027448519) (lf 2007219)) (node (lf 936828446616682632) (lf 434227) (lf 9076798002144061571270) (lf 3195139)) (node (lf 18143619768329) (lf 1564735) (lf 123710025195735) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 15638077639) (lf 9076870068535266394278) (lf 16912613392))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 11879686309) (lf 6510223377) (lf 16443547829)) (node (lf 1220629) (lf 6936804533563976614036) (lf 1008925627905638552) (lf 3326229)) (node (lf 1269787) (lf 12685090993) (lf 9371954918371161194702) (lf 3211601)) (node (lf 56628003282983) (lf 1044953874766004360) (lf 1925347) (lf 11274616867)))) (node (node (node (node (lf 873787397950718084) (lf 2064419) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542538801160) (lf 7315529805) (lf 110621361574202983892762670)) (node (node (lf 1207006484530044932) (lf 2064491) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 4058562945784431820814) (lf 1744981) (lf 9445872513900345000124)) (node (lf 99516071190661) (lf 1531963) (lf 1567305453124878412) (lf 3211559)) (node (lf 14966546583) (lf 14295867589) (lf 15504023779) (lf 3309923))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 385069) (lf 8707854109071898083468) (lf 7248412720)) (node (lf 927837190414786694) (lf 26941055115281) (lf 52232641470535) (lf 9445881521099734106302)) (node (lf 10256777027746147745798) (lf 139100906021045) (lf 16980353229) (lf 3178813)) (node (lf 1351843) (lf 14430101703) (lf 9003074085041038983332) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 2064579) (lf 11208302727) (lf 11208302727)) (lf 1532067) (lf 16040714439) (lf 2023603)) (node (lf 1204243) (lf 417811) (lf 9076798002144061472918) (lf 3293443)) (node (lf 17593863946248) (lf 1564859) (lf 140202833862871) (lf 3342661)) (node (lf 99517145063557) (lf 15637995657) (lf 9076870067985174806694) (lf 92369177608216))) (node (node (node (lf 9740061028098481635332) (lf 139652339056726) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12684992677) (lf 15101206733) (lf 16577781975)) (node (lf 29138736029701) (lf 9002857884217955877012) (lf 8255152219) (lf 3244315)) (node (lf 1269907) (lf 104466222612656) (lf 53332689952801) (lf 3227987)) (node (lf 6912598055) (lf 876623) (lf 7315693613) (lf 1597475)))) (node (node (node (node (lf 4630585349) (lf 98967321215016) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 7315628109) (lf 1144045712696983758)) (node (node (lf 13758505101) (lf 17047715966) (lf 13758505101) (lf 13758505101)) (lf 16040468655) (lf 50583239802948) (lf 2089087)) (node (lf 14295408773) (lf 4228341787) (lf 139103053766869) (lf 3326247)) (node (lf 122058542629014) (lf 14295801989) (lf 55531981545509) (lf 3309933))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 385059) (lf 7449747535) (lf 811091)) (node (lf 44533509529617) (lf 11215841098488869093392) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 14429659287) (lf 16980091061) (lf 53332690001999) (lf 3309885)) (node (lf 1351717) (lf 14430036103) (lf 56631493189671) (lf 13087408144))) (node (node (node (lf 11208417415) (lf 125358553464916) (lf 11208417415) (lf 11208417415)) (lf 3288703013) (lf 8781650092566125265038) (lf 1859795)) (node (lf 5570207763) (lf 1482805) (lf 119311441764505) (lf 3211529)) (node (lf 119307280507017) (lf 2089151) (lf 17114603743) (lf 3293511)) (node (lf 125906229502117) (lf 15638143185) (lf 15638241449) (lf 117657945423896))) (node (node (node (lf 92919001325703) (lf 15772418144) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 5839167571) (lf 13946306040904549089338)) (node (lf 10182836929063844724740) (lf 3422871575) (lf 4501428942933745877018) (lf 3178785)) (node (lf 12550627475) (lf 140750240546992) (lf 53332622835744) (lf 3244381)) (node (lf 127005338443943) (lf 1679555) (lf 139104127590573) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f233fc5e90cfd 0x54a450c3ad0a7e 0x193c17c48a381f6 0x7741a382ef85de) (w 0x75c17748a5823a 0x11fc25f48a7823a 0xd641ae825a9153 0xd7631d86ac86b3)) (q (w 0x1a62217c42f0149 0xb9a34cc69d0c92 0x22ae167869d81f6 0xcf4456c30f05e5) (w 0x19d42b384ce915f 0x16c432585b69163 0xd4c0f683028b63 0x1c2c39281cf048e))) (q (q (w 0x1b2c36886cd0da6 0xaac05b45b7800a 0x195c33085ce9167 0x22de0988152916b) (w 0x103a45cc63d0609 0x12fa45dc55d0aa6 0x193425548bd8c86 0x196c25644ab8966)) (q (w 0x22fe33486930967 0x1a4a460c2cf0609 0x1282461c6690d02 0x19d426948c588fe) (w 0x42c0c548c7827e 0x4f400b48c982ee 0x195426b48cb8272 0xe7c25744d189a2)))) (q (q (q (w 0x1c6e3d4871a89af 0x23361ab835b04b5 0x20da467c5930b85 0x1b0c34b48d189d6) (w 0x11fc25e48d38d02 0x235e3d9876491ab 0x1a5a3cec7a90f39 0x19ac46948d98d02)) (q (w 0xd2434b48db867e 0x217246ec6c10d02 0x1ae246fc4ed09d6 0x177c2d648e186be) (w 0x23961de85d291c7 0xba2473c3bd09a9 0x156426948e9859e 0x23b631d86a891d7))) (q (q (w 0xc343eb48ef897a 0xe5c25448f1861e 0x23d6276888291e7 0x96a47bc6810d29) (w 0x6dc0e981d91112 0x23ee1df84d091f3 0x1bd246cc6c111b1 0x195c17946f58f66)) (q (w 0x23fe089816491fb 0xc0a480c2c504b5 0x12aa147c293051e 0x10d434d4903872e) (w 0x142c2f9869a920b 0x24260f58302920f 0x242e1878313103d 0x24363358669106d))))) (q (q (q (q (w 0x1daa487c6790d59 0x91c1fd87290f1a 0x244e16d82f29223 0x23be222844b11dd) (w 0xbba48ac3bf002d 0xcfc34b491783a6 0xdfa48dc66b1233 0x1b6c395491d86be)) (q (w 0x193426a472b848e 0x248624584ac923f 0x68a491c47f0945 0xd641bc492586be) (w 0x96a493c33f03a6 0x15ac46349298d0a 0x44c08a8836918f 0x14d433484ac9257))) (q (q (w 0xfac21283ec925b 0x24c6137825a925f 0x12aa499c3bf09a9 0x24d61cb8533021a) (w 0x169a48ac3851229 0x6e411849378b26 0x17cc34c4939836e 0x24f62ac84d09277)) (q (w 0x128a49fc67b0d59 0x1ca412349418c86 0x250e2af858c8e53 0x8ca4a2c6090d5d) (w 0x246a4a3c5dd0402 0x5f428449498a5e 0x18242e1417d892a 0x157c49244958b26)))) (q (q (q (w 0x252e089816c924b 0x4fc400884b1195 0x21243fe88ca929b 0x253e1a283809197) (w 0x59a4a8c5331205 0x4440b64953811e 0x1154283856e92ab 0x16ca283c1a30336)) (q (w 0x190c1734957873a 0x256e34086b492b3 0x1c944aec7af0da1 0x9ec302495f800a) (w 0x96a4b0c5ad0b66 0x1d9a4b1c3370692 0x25761fd800512ba 0x1d9a4b2c2cf05c9))) (q (q (w 0x18e42d249678f5e 0x25ae2a084bc92d3 0x25b60bd85230a11 0xc0a4b7c5fd0b59) (w 0xd3412d4971859e 0x71c2d343398672 0x1b6636d86d8869b 0x1b6e24f863f0b45)) (q (w 0x244a4b9c0eb028d 0xd3c48749138216 0x25d60e38214921f 0x25de25080db02e1) (w 0x87e14c821f0409 0x130a4bcc68904b5 0xd04466497b8262 0x15fa4bec38106fe)))))) (q (q (q (q (q (w 0x1b44002497f88de 0x190c25046d18da6 0xa641be46d385d2 0x5e40cf49818542) (w 0x261603881569307 0x6424c3c1ff04b5 0x3ec474498982f2 0x257e4af82469317)) (q (w 0xc0a392c725048d 0x1d9c1fd498d8c82 0xd1c198825a8ecf 0x264632e82f6931f) (w 0x15944c9c17b0a11 0x9dc17949958d0e 0x266607d82e8932f 0xbda141c09d0505))) (q (q (w 0x17fc2d7499b859a 0x267e31e86ac933b 0x1b2e36686cb0009 0xdda366c177033d) (w 0x150446a49a18656 0x25e62f889789347 0x26960d781b31331 0x55a4d3c5390af9)) (q (w 0x1a0435b49a9825a 0x87e0dc821e9357 0x55a4d6c2cf060d 0xe9c2d949af80ce) (w 0x26ce07b81589363 0x3424dac177031d 0x10c425449b7813a 0x26ee1d384aa9373)))) (q (q (q (w 0x26f641285411065 0x25ce0d089730345 0x12b24dfc3610d7d 0x5ec0c749c18a6a) (w 0x27160bb819a9387 0x12824e3c0e90339 0x235c3c349c981de 0x272e2a688d787f6)) (q (w 0x2da4dfc689137d 0x24c0b649cd8546 0x274609384c0939f 0x161a4e9c6490d7d) (w 0x17cc31849d58ab2 0xba432085a493af 0x276e31f85c293b3 0xb0c4c749dd8982))) (q (q (w 0xd624efc37f06f6 0xcfc34a837b0bfe 0xb1c1ac49e18d02 0xbc24f1c37b0702) (w 0x9d434a865d04de 0x279e0ef88cc93cb 0x1aa24f4c0b50341 0x153c26749eb8c12)) (q (w 0x9bc17749ed8922 0x22644c749ef8702 0xd0412d49f1867e 0x157c35c49f38666) (w 0x27de2c985c493eb 0x93416c81e705e1 0x27e631f85c6849b 0xbd24fdc6090b89))))) (q (q (q (q (w 0x27f608b816d005a 0x163a4ffc6390b85 0x280e2958a0188ee 0x22ea502c5f30d29) (w 0x163245dc8351086 0x22c4aa4a078ab2 0x5ac01581689413 0x283608982ee9417)) (q (w 0x263c466829906fd 0xb1c46642998676 0xab2507c37b0702 0xa6446682c3015e) (w 0xa66507833b131e 0x3bc34b865d05e5 0x284624f84a30a16 0xca24fcc9f90981))) (q (q (w 0xb41774a1382f2 0x5e40c7402b8056 0xa8402f8204942b 0x285e30488608543) (w 0x24c250cc6c71291 0x1642e949318536 0xbe416c89309437 0x12ba17cc38105e6)) (q (w 0x19841784a1d8236 0x19cc2e94a1f8c96 0x192c33082f49443 0x289633b85d69447) (w 0x134236cc6d90009 0xaf43e84a278aae 0x28ae05480d29453 0xbd2516c3ab0979)))) (q (q (q (w 0x18243184997932e 0x28c60198192945f 0x1a52519c5930b8d 0x1a6a51ac5f30cf2) (w 0x1eda51bc5f30cf2 0x2c422f4a39857a 0x28f615e87ce9477 0x33251fc2bd0f81)) (q (w 0x1f1a520c05700b6 0x23341bf4a43857a 0x291e29384ac948b 0x2572524c29f12f1) (w 0x175a525c391071a 0xbc2574a4d8c0e 0x191c08c816d149f 0x259c3a84a518caa))) (q (q (w 0x16d24b3c39507f6 0x29563498a538cb2 0x25e412d83610d71 0x19742f5869494af) (w 0xcfc1bd82f305f2 0x1aec32886bc85f3 0xcc13c81e68d77 0x22ce22e88b28d7b)) (q (w 0x2732217c035085d 0x6e415049cd80b6 0x1af60db86bc8543 0x187a103c1b9040d) (w 0xe141e3461f8bda 0x188e2f68622878f 0xea2310c5ed0c41 0x6e410243a98706))))))) (q (q (q (q (q (q (w 0x18962f68624840b 0x1812301c5eb0c05 0x6dc0f346058bd6 0x7960db81e483cf) (w 0x24c20f4c1b703d1 0x44c4574931836e 0x17ee2f185fa915f 0x185a0fdc1b103f5)) (q (w 0x179c2ca46178bca 0x73e0d781ce8b2b 0x23720e8c1af03a1 0xc3c4a548dd8cd6) (w 0x251e04189469297 0x26724abc66d12ad 0x19b44d8499d8cce 0x28763388a1c9363))) (q (q (w 0x279252ac66714a9 0x95c12643498692 0x95e2a388ee849b 0x2782477c1b7124d) (w 0x19ac50849278cce 0x16de0d785b693c3 0x1236bc6d70009 0x1b5400246cf8d9e)) (q (w 0x1b563908246800b 0x91a390c723048d 0x1d8c1fd42478e4e 0x1c9e3b283fa8e47) (w 0xfea3b1c76907f5 0x1db41fd47658ed6 0x1da63bd848887f7 0x12223b5c7770911)))) (q (q (q (w 0x1dd4244476d8ef2 0x1dd63ca85948913 0x16523bbc7990b29 0x1e5c2ca47798f26) (w 0x16563c885948ef7 0x1d0a33fc7b50cfd 0x1ec438a47438f62 0x1d663d887588e2b)) (q (w 0x1b523c8c7b10f45 0x1ec439146d58f62 0x12263d884888e47 0x1c322cac7b10b29) (w 0x1ecc39c470d8f66 0x1e4e3d9879a8e73 0x1c82367c7b30d9d 0x1ecc39347218f66))) (q (q (w 0x1de63d987788e4f 0x1c3a370c7af0dc1 0x1ebc38c470f8f5e 0x1d463d787508e33) (w 0x1daa3aec7af0eb9 0x1ebc3ba476b8f5e 0x1e563d487a68eeb 0x123a9c7a90ea5)) (q (w 0x1ea412340058f52 0x1d8e3d48762848f 0x1bea373c78d0dcd 0x1e3438346fb8f1a) (w 0x1d563c687548e0f 0x1e0a3afc78d0ebd 0x1e343c547838f1a 0x1b5e3c686d68f17))))) (q (q (q (q (w 0x1da23b2c78d0ec9 0x1d343a547698f1a 0x1c4e3a687128e97 0x1c7a37ec74d0df9) (w 0x1d34371471f8e9a 0x1bbe3a686ee8dc7 0x1c223a0c74d0e81 0x1d3439a47098e9a)) (q (w 0x1d3642a80168e6b 0x5a202c405002d 0xe0c00b4387870e 0x1e363fb80168707) (w 0x5a3cbc853002d 0xe2400b4385870a 0xffe1ff80168713 0x5a205c40b002d))) (q (q (w 0x213c00b47999042 0x1e8e42480168f37 0x5a3d3c857002d 0x212c00b47a990b2) (w 0x1ec642880168f5f 0x5a3d9c7db002d 0x20d400b47b5909a 0x5e3df80168fb7)) (q (w 0x103a00ac015081d 0x2c20747bf8ff2 0x46008840e8017 0x1d32207c8150f7d) (w 0x6b43c6474d902a 0x1e5e40987968f1b 0x1dda1c4c1bd0711 0x6d43bd4777836a)))) (q (q (q (w 0x16560da85948ef7 0x1dd23bcc1b50ef1 0x1fc43cc4775836a 0x1e6e404879a8f33) (w 0x1e9a3d1c7fd0f45 0x20743d447a79032 0x1ebe40087ae8f53 0x1eca3d8c80d0f61)) (q (w 0x20143da47b38faa 0x1efe3fa87da8f6b 0xd2200bc7b9002d 0xc3447743498cd6) (w 0x1f6e36189268f73 0x16a23fbc1c713b1 0xe7c1c347f9838e 0x149c25684ab091e))) (q (q (w 0xb444af48218cd2 0xbac17381c505a6 0x15442ad8010906b 0x180c13f86969093) (w 0x12ac216865b1097 0x149c45f8669095a 0x8c413781e8909b 0x213e10085dd128e)) (q (w 0x2442428c2cf05cd 0x169c2f182630836 0x182441f48538b4a 0x212e425869290ab) (w 0x292242bc0710435 0xdec35c86bb04e2 0x19d42b5835f06fe 0x215e15e885690b3)))))) (q (q (q (q (q (w 0x12c245fc1c705c9 0xb3418248ef8716 0x251e01b82f0924f 0x96c126c24d05b2) (w 0xe041bd83490536 0x1d3c1c949d985f2 0xbbc35e819293cb 0x120c240895c9423)) (q (w 0x296623485809493 0x18fc17781bf0b4d 0x296e252849f01de 0x24a252ec53909b1) (w 0x24a634c869704ea 0x297e0f781f512bd 0x18c2530c6810d71 0x19ac4ec4a638c0e))) (q (q (w 0x9ec0f349d9867e 0x197417882f3006e 0x2762532c6990d2e 0x299e43287fd0412) (w 0xbca534c1eb0429 0x96a126c2d9049a 0x352535c2c70586 0x6fc35e821b00ce)) (q (w 0x4a43684a6d8412 0x54c037806b14df 0x29b417780ef02b2 0x14f43e0876714d6) (w 0x2964230846f08c6 0x21943fe85810afa 0xdda538c8630ff6 0xc145358a73869e)))) (q (q (q (w 0x86c038814d0f82 0xbbc17981bf059a 0x29d643287fd01de 0x34c153809d04b5) (w 0x29de104824d01aa 0x218432d83bd09b1 0x17cc29c86090d36 0x118431b857f0c6a)) (q (w 0x1f04535837714ee 0x54c0338071024e 0x29c42858a7502b2 0xcfc12688650ffa) (w 0x342538c2090cd6 0x142c054858108c2 0x9ec0ee869b0f46 0x1af432e82db119a))) (q (q (w 0x1ff433582ef05e6 0x29d619f837710ca 0x18ac31689690d55 0x190416a885292d3) (w 0x13cc2a1830314ef 0x83c4b485810afe 0x29d407781590422 0xacc51f8377069e)) (q (w 0x217c1048a71055e 0x3324b4c33f0ff6 0x1e8c0548a7180fa 0x233404e88a51192) (w 0x6943e08a6b06ee 0x21a443287fd12d2 0x299c19f824d0d86 0x1712452c2090cd6))))) (q (q (q (q (w 0x164c30488c983e6 0x29d633b886112d3 0x299c3618869114a 0x18942eb48a590be) (w 0x218405780b1077a 0x198418381eb03e6 0x29b406982f7059a 0xc1416a872a94cf)) (q (w 0x17d4353861107f6 0x18d427985430bee 0x11842c0857f0c6e 0x217c033814d14ce) (w 0x3bc43488630ff6 0x29ee1de85d694f3 0x198433e86ab0c0e 0x1b4417b88610e4a))) (q (q (w 0x7ac0f9830103da 0x3640df81c30392 0x55c10d8219025a 0x1fec42f80ef14f2) (w 0x1ca253cc86910c6 0xc041a882150386 0x14f449f4a7d86a6 0x118c23483fa927f)) (q (w 0x150c2fa83fa94ff 0x24fc53f857f0c6e 0x4a436c86d714fa 0x5640a9806f00d6) (w 0x254285819294fb 0x1c423780c70b02 0x29f40778a790f82 0x21a443187fb10be)))) (q (q (q (w 0x2a0633d84fe94f3 0x2a0e2bc857714fe 0x18d42ce86a30c89 0x36c06f8a830c6e) (w 0xd4439587290dae 0x7b417b82cd060a 0x6fc0e181c903e2 0x5440a5821b0432)) (q (w 0xc040aa40db81de 0x42c3d14a838432 0x34c53380990152 0x299e033814f01aa) (w 0x4a449f86d914fd 0x55454181c9009a 0x1184533821b0432 0x21a443187fb10be))) (q (q (w 0x392533c1a50f82 0x1b5c27a84f905ae 0x1ac0a7857b07f6 0x1a9c395872900de) (w 0x5ca27cc3511506 0xc8c18280e181c2 0x1be4197867d05aa 0x1d943b187370e52)) (q (w 0x184427c893f0e46 0x18d42fb85f50c1e 0x29e406d8a670c6e 0x1fec42f866b05be) (w 0x1aa2533c86910c6 0x2a1653f8a798cf6 0x1a6a543c5770c56 0x27c17b86030cba)))))))) (q (q (q (q (q (q (q (w 0x2a260c986bd013a 0x17d43174a8b8cd6 0x14f43538765151b 0x1ca4543857b0a86) (w 0x214a543c3510e56 0xb5410586ad0a86 0xc14184863d0c82 0x2a2c2858a87127e)) (q (w 0xacc10480ef0296 0x196c26a48538572 0x66c0c08a70951f 0x42c3d180a9028a) (w 0x1aba0c0ca8b023a 0xc22538c5770c56 0x1e8a107c155041e 0x5dc05480b10016))) (q (q (w 0x83c093819f0346 0x2a1c538857b0a72 0x60428585230a6e 0x219442f820910a6) (w 0xae415988630ff6 0x14f453c4a91947e 0x2a4e3158a7f14f3 0x14f43538a8d07f5)) (q (w 0x1cac549857f0a86 0x19f43954a9386a2 0x24fc3158a7f0d56 0x16042858180952b) (w 0x28fc5488a93152a 0x82453382b30572 0x21a443187fb10be 0x2a460f989f68303)))) (q (q (q (w 0xdd44348a750301 0x229442f836b0d86 0x160448386368303 0x6060c0885a86d7) (w 0x1a14483c2d91425 0x2a5e1be8a6b1527 0x217c4348a7514cd 0x2a5c1b4835f14cf)) (q (w 0x21943fe81a50f82 0x1ff454b4a75914a 0xc0410c4a9990ca 0x1f040388a9b82ae) (w 0x4a44ae4a9d9532 0x1084010804b0892 0x55c10c85810afe 0x1c423780c7018a))) (q (q (w 0x2a7449f8a990f82 0x21a45338a7d06d2 0x229443187fb10be 0x14e435a402194ea) (w 0x142c318857d0c0e 0x1a0447b86970be6 0x19ac53a80210cea 0x16942c88a7a8043)) (q (w 0x257a210c1eb0416 0xc0c0e488a585aa 0x18a42104a67842e 0x28d435544218c0e) (w 0x19dc2104a358c5e 0x108642f81f310c2 0x190453382110b49 0xc24181812d0252))))) (q (q (q (q (w 0x1fec42f86290842 0x108615c82b310c6 0x21a251aca951469 0xd3c2108a3506be) (w 0xabc43187fb06fa 0x19ac01082b90566 0x18d4353857e8043 0x216c0c080208843)) (q (w 0x292425040218696 0x6062bc846308d2 0x17dc2fa860f09f1 0x1ac0c086370c6a) (w 0xd4c06d8a8300de 0x19ec4bb84fe81b7 0x1cac37c8a7f0902 0x5440c044f9848e))) (q (q (w 0x19124bbc06f00d6 0x1b5c3518a358ef6 0xbec07986311492 0x8c13481f303e2) (w 0x25dc10d82191506 0x15dc231846909f2 0x299e1a883530af2 0xf1412d820300c9)) (q (w 0x97403380a9028a 0x42c3958a830f36 0xfec34280ef023a 0x143c286869b1516) (w 0x1a9c442857b0a16 0x18d42f986090c1e 0x22243e38a670c6e 0x19ac10480db1012)))) (q (q (q (w 0x299e1a88353034a 0x29d62f185e50c61 0x2a560d881af0429 0x257a533ca7514ce) (w 0x70c0e481f101e6 0x2a6610d82191506 0x1a0c2b1849112d9 0x124c0a180ec92db)) (q (w 0x42c0bb82db153b 0x143429e8a80953f 0x1b4437b876702e2 0x3e4079806b1492) (w 0xd441a98a7d1532 0x11a42318a75152a 0x2a7c3cd4a7d8842 0x34c0548a818132))) (q (q (w 0x118453e87c701aa 0x2a6c033842108de 0xdd41268a6a9543 0x202444487c71547) (w 0x19ac1048a7d1542 0x84533842108de 0xc7c19084fe9543 0x292436c8a9914fe)) (q (w 0x3e407981f103da 0x11a44bb8a830432 0x2a662bc857708c6 0x225432b866114f5) (w 0x6fc0f581f305ee 0x2a0c10d821901de 0x7cc3d586169507 0x168428682150eca)))))) (q (q (q (q (q (w 0x2a9652484a30942 0x4404f8a6b1481 0x196434287a90bae 0xef4545869b023a) (w 0x15ec44a850b0cee 0x2a9421c84470c16 0x2a0c037806b02a2 0x17cc2fa8607052a)) (q (w 0x2a7c54c86370c6a 0x8240d287d112da 0x227440e888d0cd6 0x2a0e361889b1036) (w 0xb6c12d80ab0f51 0x2ae44e881d05b2 0x1ea434180ad0021 0xbdc0c4810b0d36))) (q (q (w 0x27c04e86030156 0x29b406a80d30132 0x2ae230889d0cd6 0xa5455280ef1515) (w 0x18d4285850f088e 0x2ac2c0857f0c6e 0x226c40d888d0412 0x1ac03887d11546)) (q (w 0x2a0c54d806700de 0x227440e866b0412 0x2a0e0108aa10d86 0x18f4250814b0609) (w 0x15e42bb86ad06ba 0x52c49382f69543 0x17d44ae492781de 0x1e7c2fd495d8392)))) (q (q (q (w 0x106c2524aa78eca 0x4a44ae8aa70a1e 0x9a40f8892702aa 0x19ac10d8219037e) (w 0x15d4250495d952a 0xc1431e86430d5a 0x183c4ae814f02a2 0x29d455086370c6a)) (q (w 0x1204250495d927e 0x7c4524849e9553 0x86c10c81c90b42 0x3cc09686d89557) (w 0x2ab60ac815701f2 0x2abe09480f302a5 0x2ac6037806b0db1 0xfea556caaf155a))) (q (q (w 0x16042bf850f0a86 0x2ad65568ab394fe 0x2ade54a893f14ea 0x1b6416a81290609) (w 0x70c0f881ed0e56 0x2ae610d82190392 0x4a455dc2d70609 0x2af45588ab8957b)) (q (w 0x25764ae8ab69563 0x8255bc0ef0945 0x128255cca8312ba 0x29fc5368481124e) (w 0xc8a55fc4610af2 0x190c31d832f02e6 0x1cfc39486f907ea 0x1b5c00286170946))))) (q (q (q (q (w 0x7cc0f881ed124e 0x8640df81c90b42 0x2af433582df0436 0x1c92560cab10f5a) (w 0xc1418482d503da 0x1bc035814f0da2 0x18dc31a85f71582 0x6943e88aa3157e)) (q (w 0x227440e866b0412 0x2af4361888d1562 0x1f454f87a8957f 0x1f4455180ab010e) (w 0x2074335820908de 0xfea055c6c3113a 0x18d4287850d088e 0x2afc05585810afe))) (q (q (w 0x2ae4361888d1562 0x8453a8a951506 0x36e06d8a7c8157 0x21dc53ec95d10da) (w 0x19ac54a8a750156 0x127a055c6c30042 0x1d5c1ca8a838a1a 0x2ab406d8ab51492)) (q (w 0x118c54d806b00de 0x19ac533842108d2 0x143429e857c94cf 0x2a54533895c9537) (w 0x19ac53e802114ea 0x25760108a75152a 0x223433a856b14c1 0x227454b87d094cf)))) (q (q (q (w 0x17cc47b8a7d903a 0x6945338a990c6e 0x2982533c34f0cd6 0x14e453e8aa38cea) (w 0x29f653f850d0afa 0x160431b850b1275 0x29f65568a7c9573 0xd3c5338ab908de)) (q (w 0x60401384a494cf 0x8640df81f1124e 0x6062bc89770436 0x111c2a681511551) (w 0x17dc2bd878f1582 0x1a64446850b1562 0x18dc31a85f311ee 0x19122a6c66b0302))) (q (q (w 0x86c10c82ff0b3e 0x17dc394492782ae 0xb540f6820d0b4a 0x1b5c18283090c82) (w 0xe54493806b029a 0x128424f84fd01f2 0x29fc28684810afa 0x2ae455684690eae)) (q (w 0x299c2a6cabd0a9a 0x2a644d386ba924f 0x1a5c285854d069e 0x18c430386370d02) (w 0x21dc33588f70be6 0x29d44ae892710da 0x2ae0558021152a 0xc122a6c4310c05))))))) (q (q (q (q (q (q (w 0x292425149278c86 0x18d42fa85a10c1e 0x1ac0a889770c6e 0x257610a8219003a) (w 0x1a5a4d3c0670435 0x2a6c5594a678d0a 0x29662878a589553 0x12c45458281085d)) (q (w 0x14d4090869b0326 0x122c104865d0cd6 0x64c35e82f6885f 0x10bc33585350242) (w 0x484545442f8412 0x2a8a559c7c30a6a 0x2a8e361856b06be 0x694217c42f1565))) (q (q (w 0x13742564ab98412 0x19ac29a8121157f 0x1df428a4ac18916 0x2b162798ac38e46) (w 0x1a6a560cac10155 0x7cc2e34ac78a6a 0x2aca565c5931593 0xfea559c20908de)) (q (w 0x111c2798ab19562 0x18dc31a8421083e 0x29d454a85810afe 0x21b455c88771566) (w 0x2ace1af86ba8843 0x18c42be86070a72 0x23dc34b85f30a16 0x19ac21086c30d02)))) (q (q (q (w 0x2ae0558ac11572 0x1a5a210c1210959 0xedc4584ab98862 0x2b0629888f29163) (w 0x2aa566c4630b01 0x2a1c53840ab8696 0x28dc3544acf8af2 0x183c568c62f146f)) (q (w 0x143c286857507f6 0xd44543872b0a16 0x26406a4a87959e 0xf341ea87c90f62) (w 0xc0a569c3bd077e 0x82c53b4ad58c7a 0x13640938309060a 0x244253bc5390a86))) (q (q (w 0x15ec307867d0a1e 0x2b5e49f86af0d5a 0x83c569812709a5 0xef43e48853153e) (w 0xacc15e82af14ee 0x29de29c893f12d2 0x83c252812d1495 0x29dc33b87c910a6)) (q (w 0x24fc56b85750a86 0x19ac5678a87157a 0x25a415e82b90566 0xc1c0a782169497) (w 0x29de0d881b3035e 0xfec18481f10db1 0x12841c683910296 0x2b5c2ba8543093e))))) (q (q (q (q (w 0x2a1c23e8abd127e 0xacc3358a4b159e 0x1aa2525ca770572 0x17a42f2862f0aee) (w 0x292e5258acf8bc6 0x29c42bb835109f1 0x183c31744f98af2 0x143c28683fb0bf6)) (q (w 0x7c41834ad98f42 0x52c32186d115b7 0x129424f80f901e6 0x1a9c3b2862f0836) (w 0x2b642bd853d0a86 0xd4439587290e4a 0x35256ccacf14ee 0xefc1e683d51502))) (q (q (w 0x3e40f888a4879b 0x2af41078309060a 0x134c1e684d8841f 0xc0c0f988850cee) (w 0x52c250864308fa 0x14e42ba820f024e 0x1f1c27c8ad915ae 0xacc1578acf1496)) (q (w 0xf3653b82bd0572 0x227400580110f51 0x26404380d487ab 0xabc51487a9114b) (w 0x2a063618a609497 0x28a423a847907a9 0x2b762b58a8095b3 0x292c515c07d1455)))) (q (q (q (w 0x292e1578a2915b2 0x2b7256cc50b0941 0x25b454f8a4b0cea 0x2a7c1af8a4a95bb) (w 0x17cc3174adf92da 0x2b7656f8adc95c3 0x1b0c56fc35f06f9 0x2b72572c89b15c7)) (q (w 0x11d406a43cd879a 0x264043800b15bb 0xe341c88a4895cf 0x2ba609684a1094a) (w 0x2b5c10785750a86 0x19ac27c8a8710a6 0x21da27cc2b90566 0x1f0c27c885395c6))) (q (q (w 0xf343ff887110da 0x8405582bd055e 0x26c06a43cd8696 0x26e043800b08f2) (w 0x169c35284990c89 0x6bc0da88070606 0x18ba24cc1b10366 0x2ad427cc5e30bca)) (q (w 0x2a6c2c0857f0932 0x6d42d288068933 0x126c3224807835e 0x8440ab815905fa) (w 0x221c35585a50b46 0x201c55a85e90bce 0x2a6c24c862b0c5a 0x42c4b68a4a8423)))))) (q (q (q (q (q (w 0x142c4698a291516 0xbf633582090b02 0x1266361835f14f9 0x13c424c8a9f1495) (w 0xaf41578ae514fe 0xbf43168807155a 0xf3401080ab0422 0xabc108885285fb)) (q (w 0xf3401080ab05fa 0x4b453740218696 0x122c26e84d285fb 0x1266304862e879b) (w 0x2ac15e8209085d 0x23ea010c34b0042 0x52c57440ab828a 0x2b5c10785750a86))) (q (q (w 0x222c53882b90566 0xd3c4338a77159e 0x1a7c36482af06fa 0x844433420f8ae2) (w 0x62a107c33d041e 0x47404c80cd032a 0x2a7c0a287a7010e 0x5ec04d87a68423)) (q (w 0x68c0cf80a90162 0x15ac1af8a9f0422 0xabc44c8a3d113e 0x26e010820f067a) (w 0x183c353853d1561 0x29d454a86350af6 0x2a5454c8aa0841f 0x192c06d8ad6885f)))) (q (q (q (w 0x181c10785d70aea 0x18dc31a85f70bea 0x224c33b83bd085e 0x25744b481eb03da) (w 0x2a9206dca75152a 0x2aac037806b02a2 0x2a5431a857b088e 0x2aaa107c5f514ea)) (q (w 0x17d454a846312ee 0x2aac0a78308885f 0x83c22381ed052a 0x17d421786350af6) (w 0x6020a7ca75152a 0x18c454c860713a6 0x60653a8a950c6e 0x13641d58acb15a5))) (q (q (w 0x29ac32d821109a6 0x18d430389bf0d7e 0xd7c0c0814f0af2 0x36c44f86750ad6) (w 0x22643e7833d153e 0x36e0d288191116 0xc641aa82470e91 0x7b416a8728829f)) (q (w 0x16842cd82150c8a 0x1bc035849f0dae 0x29fc555848109fa 0x2a542be858108c6) (w 0x15fa0c0c5f714b2 0x29fc1fd8635088e 0x29b417b420f94ea 0x1afc53586490cba))))) (q (q (q (q (w 0xd7c3e78607137e 0x1184237863101de 0x16040c084a10a72 0x83c28684810afa) (w 0x2ab4554889f0cea 0x226452c833d155e 0x29d454a88191116 0x219c04d802101b6)) (q (w 0x25a4449409b8042 0x36e33a8677113e 0x24ca0c0c34f06f9 0xe7c3d3820f828a) (w 0x19c40908a9f095e 0x222c06d84dd0916 0x84616a864481b7 0x1afa217c56909a1))) (q (q (w 0x36c04d44f18cea 0x8601088750042 0x26e30681ef0b89 0x36e143828b0d55) (w 0x7be143828b0d5d 0x36a403c6c311ed 0x214e143828515aa 0x133a47dc0250b51)) (q (w 0x1d5a499c677077a 0x257601283930db2 0x40e36586ed0205 0x16924bbc1bf1335) (w 0xa14184499b8bce 0xa1c18149bf850e 0x6c40d7821693a7 0x29b602785c69497)))) (q (q (q (w 0x29be03780f902b1 0x2922538c5930b49 0x29de25084a5071a 0x29f622084470b85) (w 0xe4a536c04d14d9 0x15ac44f4a878826 0x2a661a783029517 0x168a550c32106a9)) (q (w 0x72447d4aa58b26 0x106420f85a891f7 0x1e0407985149553 0x2aae3b387630da2) (w 0x2ab617b865d0d2d 0x1aa2557c66b067e 0x1aa2558c5e90bca 0x19f43564ab58c72))) (q (q (w 0x225c46d889a9597 0x257624e895c959f 0xbba569c32f0645 0x107c2d14ad5867a) (w 0x2ab63358aac95c7 0xbda572c67110cd 0xef42e64ae98696 0x15fc21f86a895d7)) (q (w 0x178c4cd4aed8a86 0x2bbe2ce86449337 0xe0a081c0d90205 0x1ac4d44af18076) (w 0x2bce01182169353 0x2c00a80110f35 0x724037821a95eb 0x122c26e88e695ef))))))))) (q (q (q (q (q (q (q (q (w 0x2bee106830695f3 0x27c2572c66b15c9 0x2bc257ec33f1032 0x14e42684af1836e) (w 0x16a2580c12715ff 0x105c36d4b03837e 0xeac57f4b058826 0xc641824b07824e)) (q (w 0x178c2f385a29613 0x2c3633e86aa9617 0xe12587c2cd05e5 0x1d743b34b11802a) (w 0x2c00887ae9627 0x1afa58ac873002a 0x7ac10b4b178cb2 0x2c6e240849e9633))) (q (q (w 0x171a58ec6850d35 0x7cc2c98a910886 0x13742458932963f 0x2c8e3b083b29643) (w 0x1d92592c09901a1 0x1d9a593c5430a7a 0x2a0a594c5430a7a 0x541ea4a838902)) (q (w 0x65406743d5913a 0x2cae30b8630832b 0xa644ef82a9131d 0x11ac2c04299941e) (w 0x6dc178446b8a1e 0xeac26c498f8376 0x197c2e949df824e 0xcf44c74b2d89b2)))) (q (q (q (w 0xedc1df8b10965f 0x2cc608783849623 0x133a599c3bd09a1 0xfb259ac3b70ad2) (w 0xa941024b3780fa 0xf9259cc5d30b9a 0x12ba017c3ed005e 0x251c1794b3b821e)) (q (w 0xaa61548622928f 0x21c1cd847907cd 0x2ca43ae83b2967b 0x124c1c34b3f8a86) (w 0x2d0e04f81929683 0x33a5a2c0a90199 0x114c3124b47830e 0x6c40d983069693))) (q (q (w 0x29f653e857e9697 0x1e7a5a6c0510765 0xe1a3cfc3950eaa 0x7e41834b4f877e) (w 0x1c9436b82fd16a3 0x10ec2e14b538e52 0x29f653e8b55887e 0x12925abc561099d)) (q (w 0x79a5acc39101f2 0xcfc1794b5b873a 0x2d7e08982f296bb 0x15745b0c4730b19) (w 0x6260c480ce96c7 0x5ac08380810f31 0x45c0b64b6582d2 0xcec4f74b678116))))) (q (q (q (q (w 0xbe24f7c6c506b2 0x2da636382f98cd6 0x286a5b5c5270955 0x29343574a1b80ae) (w 0x2dbe36189aa96db 0x18da5b8c1271151 0x2041c34b7388de 0x2dde237858096eb)) (q (w 0x5aa5bcc2db0f31 0x2df603c8b7b827a 0xb2a5bfc1390f31 0x1540b64b81853e) (w 0xe7c5ad4b8382d2 0x2e1623083e896b7 0x2e1e365874f0729 0x23125c4c99703cd))) (q (q (w 0x17fc34d4b8b81de 0x184433e8910971b 0x12f435786ad0886 0x2e4624684b0971f) (w 0x1e6252ec47d14b9 0x1e625c9c1050222 0x2d6c2554b958216 0xccc535897c96b7)) (q (w 0xd1429a88d28667 0x2e661578630972f 0x12825cdc131097d 0x183c3544b9d81f6) (w 0x2e8624584a8973f 0x27ca199c333141d 0xd7c1bd86bb053e 0x29ac1bb4ba392fa)))) (q (q (q (w 0x139c1ce84a8974b 0x2d6e2738b5a974f 0x18d2490c4db1241 0x149c34c4ba988c2) (w 0x2e5608e8b949757 0x2eb627984fb0941 0x2ebe0d881b30605 0x12b25d8c1310981)) (q (w 0x19125d9c4a90072 0xaac0d14bb5859e 0xe7c2554bb78d76 0xd1434b4bb9823e) (w 0x27464e881a29777 0x19cc30c83b90b99 0xc440ec82ee977b 0x2f062758166977f))) (q (q (w 0x231a5e1c31d0421 0x2baa463c48b09be 0x2f1e2cb8bc58cee 0x13525e4c21d0b9d) (w 0xe742574bcb8cee 0x9ec0f24bcd8cda 0x2f461a28698979f 0x239a5e9c31302d1)) (q (w 0x199c5dd48e78cee 0xc341774bd58d86 0x16ac2584bd783b2 0x2f6e2ec8b3897b3) (w 0x2b1a5eec56d0d75 0xd0c34a4ac78cd2 0xc125efc6670d02 0x17fc5ef4be1869e)))))) (q (q (q (q (q (w 0x2f8e340894897bf 0x23aa523c669148d 0x59a475c305024e 0x2f9608881930052) (w 0x134a470c65b11c1 0x180a5f3c4cf00c2 0x116c3124be9885a 0x2fae2e985cd0406)) (q (w 0x1ae25f6c14509b1 0x16b2154c6b50552 0x19a45604bef873a 0x2fc624584dd1583) (w 0xc225f9c1a512fd 0xf0c26c4bf583d6 0x19a408a89c08787 0x2fe6466837697ef))) (q (q (w 0xbe25fdc08102cd 0x15a40554bfd861e 0x3006363858897ff 0x300e2ac84e10155) (w 0x2f5a602c4770b0d 0xcf40c74c07867a 0x302e2af858a9813 0x562606c0ef1245)) (q (w 0xe742554c0f80e2 0x123c2564c118236 0x305607781669827 0x16ca60bc48f1799) (w 0x15742c34c198b2e 0x2da61878b689837 0x2e5a48cc6c71231 0x196c3494b978cd2)))) (q (q (q (w 0x19a421284290952 0x307e04583e6983b 0x5a2610c49311cd 0x11441f34c238226) (w 0x309e1008230984b 0x1732608c4eb1821 0xe745d04c298782 0x30ae24884d29743)) (q (w 0x30b6248856309a5 0x197c2d98bcf0b59 0x42460b4bcf8c9a 0x30be040816a982f) (w 0x30c629386690951 0x230e29386c11185 0x30ce08d867105e9 0x5aa61ac66f05e9))) (q (q (w 0x30e62768c378126 0x79261dc5570d69 0x5fc1944c3d84f2 0x310607d88b6987f) (w 0x1e8a621c8bd060d 0x2194008800b002a 0x241e1b08906988b 0x311e08381170f45)) (q (w 0x134426983c51681 0x4443d14b418cee 0xa7c3124c49820a 0x76416c82f09897) (w 0x24061608900989b 0x1732627c47f0981 0x13cc1fd4c518ce6 0x19dc57c4c53883e))))) (q (q (q (q (w 0xd441a9891095f3 0x315e01d81e498ab 0xcb251dc4751475 0xa5418c82470e7a) (w 0x2166362885898b3 0x2c7612d83391639 0x316e07a80fd0db1 0x2c00880150f65)) (q (w 0x39c4e34c5d8fd2 0x195436089f4938f 0x11dc0084c5f8cb6 0x22f41824c6188e6) (w 0xc9412d4c638262 0x1a5c349827f064b 0xcc014822a98cb 0x2e863368ba08053))) (q (q (w 0x2d5e33a849116ad 0x5b2633c13d02cd 0x592634c09309d6 0x12744284c6b811e) (w 0x31be1a2869498db 0x1c3c09a8adb039d 0x31c639487250dae 0x188a639c4fd0cfd)) (q (w 0x130263ac2ab08ba 0x31de09a830700a2 0x202a63cc43b0769 0x6c42ec89fb93f6) (w 0xaf454a4c7b836a 0x31fe32680ec98fb 0x320635f8539097d 0x5aa476c8ed097d)))) (q (q (q (w 0xc1c525812700ce 0x320e0d981b10fde 0x24c183812702d5 0x320e0d981b11906) (w 0x14ac642c6030d29 0x13b41878c82990f 0xef42e3880a9907 0x13842ac84d10756)) (q (w 0x2d2c09381310ffe 0x320c3e981b50362 0x320e0ef899c9017 0xe041bd83491199) (w 0x322619f8811035a 0xdf2645c1311695 0x1fbc54a8c8d855e 0x2ebc1a7833f061a))) (q (q (w 0x122c26e8bcc991f 0x324e01087ee9923 0x322264ac34f175d 0x1892644c6c3191e) (w 0x32240d182ab08ba 0xa9463d85d28557 0x1f4c31287ef0042 0x202c401830f061a)) (q (w 0x19dc25a8c891036 0xc3464987d2991f 0x200c6478597061e 0x15a41de84b51016) (w 0x322c3e942ab8556 0x32541554c8f861e 0x2baa155cc8f0ffe 0xaac5e34aeb8b2e))))))) (q (q (q (q (q (q (w 0x31ec3ff8b4b024e 0x323c40588030042 0xc3c3e9830d0fde 0x6c44fd8c891036) (w 0xaae644881b036a 0x1db2405c50b0af5 0x2a4c480481b8ec6 0xcfc40881ad06ee)) (q (w 0x2a4e157837693f7 0xd3c4fd87ef152a 0xaae155833f175e 0x27ee35f865b09b1) (w 0x2e1254ac33b06b1 0x24c0b24b4b80ce 0x6cc1838127170b 0x19cc35c4bc78362))) (q (q (w 0x322609384d898f7 0x3132155c2ab102d 0xcc6186866f0662 0x18ba626c33d06ed) (w 0xe742584c8f8c0e 0x10a42d64c938cda 0x24c1898164992b 0xaac4d287f2992f)) (q (w 0x24ee195893a9933 0xaac3f981af11d1 0x10d414086029937 0x1a640c98667193b) (w 0xb941958c9f8d2e 0xaac3f981af0366 0x273e27689ce9943 0x326c07786c71941)))) (q (q (q (w 0x191433c88170a5e 0x328623f81b50366 0x5940338a930425 0x2ebc183834f024e) (w 0xcac0d781b30362 0x6cc5e387ef05ca 0x84e15587f3035e 0x31f45e3c1a70afd)) (q (w 0xd542a0867b14fe 0x1cfc3a087430e0e 0x1fbc5d7832d0e6e 0x203c122823f0472) (w 0x6bc17281b50c8a 0x11fc15587f31006 0xc4c0d98c991942 0x6d664c87d30426))) (q (q (w 0x6d60da80ef1935 0x12c2109c5350d2d 0xc4c1bd42398cb6 0x84e3408212847f) (w 0x3b2122c55f0b11 0x1e3416e848f02fe 0xddc044807f1202 0x20440d6831302ca)) (q (w 0x6b60338bc082ff 0xcac0bf87ef1496 0x6cc64d80ef05ca 0x1fcc0da87fb035e) (w 0xd3c09387d30556 0x6cc0d88baf060e 0x196c2758bf682ff 0x6d6228858e8363))))) (q (q (q (q (w 0x14523a1c67b0c89 0x322c0bf478d882a 0x10ec31d896a82ff 0x11842bf480395da) (w 0x3bc4e0480f8a72 0x270609d8c209023 0x2ebe0bf813f0ffd 0x239a4d2c9a50ff5)) (q (w 0x19a455f4bc189ca 0x308629a8abf8916 0x139426e89a50fa5 0xaac3f9817f0ffe) (w 0x20463348810934b 0x2f4a63ec0ef11d1 0x1f4c4748baf01de 0x1fcc4d281af1932))) (q (q (w 0x20441744c8b8556 0x1fcc4d281af0366 0x322c3fd848b0556 0x204640b817f0ffe) (w 0x19c4d28baf02cd 0x1fbc17480ef1496 0xaac3f981b31022 0x24b440b47ef835e)) (q (w 0x1f4c64c87fb0916 0x6cc17480ef0fde 0x26940bf87ff035e 0x2f7a0bfc2ab0fe6) (w 0x46c62341af8d86 0xaae26e8ba08367 0x27023e9c4eb182d 0x19b45d347ef89ca)))) (q (q (q (w 0x1fee2138c1c8fe7 0x314a3ffc66b1231 0x139c41048118bc6 0x1ee636187b8902f) (w 0x2a9a410c007109d 0x19ac532484f8bc6 0x238632a88e09233 0x17462e886530ba9)) (q (w 0x2c122eac0831041 0xd1454b4821882a 0x27060e388e8934b 0x292e286850f07f5) (w 0x2f621a6c5930699 0x1a5c34c8aad0cb6 0x2996090834b0a6a 0x196c13d8be90961))) (q (q (w 0x246c5568a978d32 0x19a429a81210696 0x2c1664e8192954f 0x29b44af4ba18d32) (w 0xb94143831901b2 0x25c4183821505d2 0x257e0bf81f3059e 0x257c10a826105c9)) (q (w 0xba24afc1f3059e 0x257e167895f0036 0x71c2c981f3042e 0x257a5d3ca910bca) (w 0x7cc10b8a910bca 0x1ddc322495f8b26 0x2f660e682e8975f 0x256a5c3c17f170d)))))) (q (q (q (q (q (w 0x7cc1834bdf8d82 0x30762168698982f 0xc0a623c47b0b1d 0x1712629c3190636) (w 0x26361458287131a 0x322e43d8a91104d 0x31ea64cc13102a9 0x2bd263dc6810d86)) (q (w 0x1b0c5e84af59112 0x2d7e1888b5e9937 0x152a64ec12b097d 0x1602650c7270f0e) (w 0x17d42d14ca38a16 0x2cc60918b30994b 0x329e09982d7060d 0x3fa654c2910c2d))) (q (q (w 0x32ae0bf86cb0dda 0x742656c3111709 0x41c0b441d184be 0x4c46214caf8276) (w 0x19c45c48c329963 0x75c56a4b898236 0x32d6187811b1967 0x59265bc4e902d9)) (q (w 0x59265cc30f0236 0x46c56a4cbb827a 0x2e0c1c14ad5861e 0xbcc33182db095e) (w 0x32d4187811b0ce2 0xcf456a81b709d6 0x2c00a801695ab 0x162265ac7cd0022)))) (q (q (q (w 0x4d465541b5836a 0x1a6a65ec1310266 0x13ec2bd4cbf8a5e 0xa4431a4cc189ea) (w 0x18ec5cf4cc3850a 0x11cc2ad858a973f 0x27d61af89f4998b 0x213a663c0fb0fed)) (q (w 0x3326317863504c6 0x27a2665c4fb0ed9 0x9f419249e986c6 0x6740c6818f054e) (w 0x13409b427d833e 0x244209bc3050606 0x169c2d2841b0bee 0xef44f642a782fe))) (q (q (w 0x151435443258cee 0x22e435549ed8cf6 0x33363b083b49173 0xe3c2514ccf8db2) (w 0xae41598246871f 0x6ac10c82d50e0a 0x1444d4806b18ee 0x3cc667817f1762)) (q (w 0x5fc23f8bb101f2 0x2b6656c8586999f 0x5fc2a285471221 0x1a76168869c99a3) (w 0x334e2bf84150af9 0x20d256bc17f15ad 0x5fc52f483582fe 0x1b2e0bf86ca94bf))))) (q (q (q (q (w 0x1b3a002c17f0009 0x5fc52446cf82fe 0x1b660bf86d89493 0x1b5a368c17f0da1) (w 0x5fc39446d782fe 0x1cae0bf872a8e53 0x1b52392c17f0e49 0x5fc39046d582fe)) (q (w 0x91e0bf82468e43 0x244253bc17f14ed 0x5fc4ae491182fe 0x2aae0bf8aaa92bb) (w 0x53a081c17f0205 0x5fc17e414f82fe 0x2d4e0bf8b5285fb 0x31625c7c17f171d))) (q (q (w 0x5fc62a4c5982fe 0x316e0bf8c5a98ab 0x7ea0bfc17f18e1 0x1e02638c6d70e3a) (w 0x2baa3c6c78d0ec6 0x1b5c3944aeb8bb2 0x21b40e3882499ab 0x336662d83fa99af)) (q (w 0x1d466dc6cb0db9 0x73c36b871099bb 0x33862a386ae99bf 0x5400580110f69) (w 0x1b641fd4ce390fe 0x14dc2918c5c99cb 0x33a632085c499cf 0x33b60f98ceb860e)))) (q (q (q (w 0x181c1be85f31731 0x19ac40386c31733 0x15b462e4cef867e 0x1b0c67786bb0a02) (w 0x19ac40388db0862 0x3072677c35f067e 0x191c3494c1d8856 0x64a678c6811356)) (q (w 0x261a679c28104fe 0x8c66f49878372 0xdf267ac2e505ce 0x2d9a13fc27f04ea) (w 0x13944a94cf7861e 0x33ee06c8caa99f3 0x33f629f853b0ecd 0x46467fc4eb0955))) (q (q (w 0x19841944d01873e 0x4c41824d038cb2 0x21ca683c2cf1a0b 0x1774684cbc5118a) (w 0x1b4a685c5ef0bda 0x342c4178d0d838e 0x3ac052818a9a1f 0x5b40b4874d011e)) (q (w 0x3ec3f48a091706 0x3446201824f01de 0x2262689c35f1139 0x1a5268ac50b0d32) (w 0x345e2f585f10cce 0x342268ac5eb1a29 0x345468788890bb2 0xda42f785ed1a22)))))))) (q (q (q (q (q (q (q (w 0x2fba684c36506da 0x17bc2f5866d0bb2 0x17c4334869497df 0x346e44c8d198bd6) (w 0xdb41b28d0910ca 0xd3c16788ea9a13 0x5a2475c64d0c8e 0xf242d84d1d822a)) (q (w 0x17b42e785cd043a 0x174268fc5ef0bd6 0x16bc2d6821d0792 0x17ac2f68d1f0c8e) (w 0x16c44444d1f8bde 0xf2410a81bf038e 0x17b42e785cd03d6 0x22621e4c5ef0bd6))) (q (q (w 0x348e3238d218d2a 0xf262f585f10792 0xa8407781650fd1 0x21942eb8d0f01f6) (w 0x1a54334850b0c8e 0xf8c57a88990d32 0x20bc1e485d907a6 0x102420185ed0be2)) (q (w 0xf262f785eb081a 0x59416781270615 0x3bc0f582210fd2 0x219468585cf01f6) (w 0x1a54334850b0c8e 0x17742f585f10d32 0xf2444c85ed0bde 0xd941b4834f055e)))) (q (q (q (w 0x592185c36d1a12 0x25c4093820d18fa 0xf2603382cf060a 0x34261b683651a35) (w 0x2f2250ec6631439 0x2f262f785ed044a 0x30a62f785ed1851 0x11fc685cbb118b9)) (q (w 0x164030887302d6 0x102420183ab078a 0xbc2687c865081a 0x4c40df8b15123e) (w 0x5ac62e8309042a 0x88c02b82a1105e 0xabc68785d703d6 0x103420484030bda))) (q (q (w 0x247e614834f0bde 0xbc4687c66b1131 0x88c4178215037e 0x349642182af03d6) (w 0x3494693c3d30bad 0x17bc2f68c29123e 0x5ac3f4491f9086 0x21cc62781270262)) (q (w 0xf5e1d583d7077a 0xf5c2eb82230409 0xf5e2f782550bda 0x21cc23f894b1a15) (w 0x8141d58221178a 0x17b41eb85cf0b9a 0x21941b485ef04aa 0x103418588431a12))))) (q (q (q (q (w 0x173a110c4090806 0x17bc2f683d79a4e 0x2ec408987e89297 0xeac5e2887308fe) (w 0x87411182ef0b9a 0x17b4110894b040a 0x247c43285ef04aa 0x210c1b483651a12)) (q (w 0x1d741da42218616 0x348c110430b8ece 0xd941b685eb0be2 0xd943278d208443) (w 0x8842f5836d0be2 0x191c32b89468443 0x17c43358694923f 0xdb444c89478bd6))) (q (q (w 0x7cc181494b86ca 0x342e27588649a13 0x3422692c1f30431 0x349e1a78d09859e) (w 0x1fc0b581271181 0xda41a78d27105e 0x252c42182211122 0x49c08281689a4f)) (q (w 0xda41a782cf060a 0x349c3a6894b1086 0x5ac073816c9a4f 0x282c0938be081cf) (w 0x210c1678d2706d2 0xebc66c4a0b9296 0xe3468989a3127e 0x345c24f88a115ea)))) (q (q (q (w 0xd3c2f088c51132 0x10246718d1508fe 0x2194276840d0806 0x139458a4be19a36) (w 0x1034204840317c2 0x884448836506da 0x252e505894b1086 0x2bd2505c1a516ed)) (q (w 0x1a6468b850b1a1a 0x17ac20684090806 0x22742d08a2e96ef 0x3ec369835f094a) (w 0x142c4328af51086 0x1a543348d17128e 0x17ac2f882af0d32 0x252c62e836506da))) (q (q (w 0x22442018409081a 0x552110c8990442 0x199c44c436581f6 0x5043a6436d9112) (w 0x2c8a073c0e702d6 0x17142e386d90c16 0x1ac251863f0906 0x248c58a80e718ba)) (q (w 0x19c20684090806 0x3444177884281cf 0xe8443280e701de 0xe2c417839d07b6) (w 0x6fc00e85af0b6a 0x17bc2f582150432 0x7cc41740e7905e 0x2224157836d01ce)))))) (q (q (q (q (q (w 0x2262073c37506e6 0x259a1b6c37b068a 0x138458a494b804a 0x2f8629e8c549647) (w 0xdbc66ccd171131 0x39c444822106da 0xdb6273858c81cf 0x210c187811305e9)) (q (w 0xabc10a81bf038e 0x7cc65887e91a23 0x195c33a853910e6 0x20bc35b86bb0c8e) (w 0x39c2f885ed0442 0x34560f98cb09a27 0x344e68986c31131 0x219442180fb16ed))) (q (q (w 0x2dde2f58bab128e 0xbc25d5c0710431 0x1a9c1844d17867a 0x22744b480e69a37) (w 0x248a073c82f1a26 0xe2c432887301f6 0xfb41f48d1909c2 0x344e24a83ab1132)) (q (w 0x21fc6898cd91111 0x182431a846108de 0x227469186b699b3 0x89c62e884319b2) (w 0xdd4114830d06de 0x17b42f882af0626 0xb2465a82210bd6 0x39c201840d0812)))) (q (q (q (w 0x2dbc3238c6e844f 0x17b411085eb0d86 0x22ba66cc8990be2 0x251a689c6470cae) (w 0x95444c8afd0d86 0x17ac2f88c6e9a47 0x119c4884c6f9132 0x19ec14685f50bee)) (q (w 0x1abc51786350cfa 0x199c57a89f70d52 0x178420684090806 0x142c5054d278c12) (w 0xdcc363869b19c6 0x17c41578d2718de 0x10241648cb50bd6 0x39c44c8403081a))) (q (q (w 0x18d2693ccd9113a 0x1b1c6718d2988de 0xb2465a82af1a57 0x1824201840d0812) (w 0x34b666c889d01ce 0x1d6c62a8d070765 0x1442fa85f70e4e 0x12544fb8a2f0882)) (q (w 0x2bd443280fb175a 0x19ac33386691086 0xabc6938d2d18de 0x100c20684090bc2) (w 0x336444e88990c12 0xdec347858e98df 0x1184237887f09da 0x3bc428468f8c6a))))) (q (q (q (q (w 0x11bc43f89cf1a4f 0xcac57e88430c6a 0x17c4157868f0d2a 0x32d411085eb04aa) (w 0x100c20684090592 0x39c44c8609044e 0x31bc3f48cd9113a 0xb2465a82af1a56)) (q (w 0x1824201840d0812 0x22640738cd9113a 0x1a9c5d4858c81cf 0x130c3218539060a) (w 0x1ada113c1311762 0x2dc4b9468f8ce6 0x102412a82050592 0x17c0d14ba98442))) (q (q (w 0x2ea466cc05b18df 0x7ac695cc430a72 0x4c411383ab0ba2 0x17bc5e28873055e) (w 0x39c448868f113a 0x31742f885ed0442 0x89e2018409081a 0x7ac696c3ab0ba1)) (q (w 0x15040988c430986 0x2f14439822719c6 0x10242068c5d0bde 0x2244347889d0806) (w 0x17c42f6822101ce 0x2194273887e844f 0x4c42618c4f0a82 0xeac5e288731a5f)))) (q (q (q (w 0x884347889d0bde 0x39c44885f10bda 0x21cc0988d2a9a63 0x17442e681eb0cee) (w 0x22442f782271a62 0x31742f6822101ce 0x89e2018409081a 0x310c102853919b1)) (q (w 0x88412a81eb0446 0x2eac4174d2b8262 0xcf465a837b061a 0x103420484030152) (w 0x1bc20b8ce4996b 0x864318863500d6 0x32d405b82c9105e 0xc1c35382cf1086))) (q (q (w 0x9541578ca70612 0x151c09885e10812 0x2244347889d0a8a 0x17c42f6822101ce) (w 0x21946678a76996b 0x1bc2ec84e715ea 0x178420684090806 0xbd2667c5711122)) (q (w 0x195c32382f706de 0x34ce1a8817e9a63 0x341c0e381c101e2 0x8c6988843059e) (w 0x86c64c81bf01de 0x7c40f6850b199e 0xb24065882f0b16 0x22742f082af0172))))))) (q (q (q (q (q (q (w 0x88407388910d1e 0x2192065c5f10bda 0x34de07d8d3589ce 0x20ba112c2250595) (w 0xba464c820d0bba 0x34de44882cf1a6e 0x34c40c183df0b15 0x32c1128d371086)) (q (w 0x151c0cf81a3196a 0x317412a824f0a72 0x22742018409081a 0x88407388910d1e) (w 0x89611385f10bda 0x32d609888a91a69 0x1541ef8b470b15 0x32c0d080eb028e))) (q (q (w 0x8942a38539096a 0x103462e8227196a 0x1a3c44e84030812 0x17b411080e71122) (w 0x177416540cb8be2 0x89612a824f01d7 0x333c31886d91021 0x854353806b003a)) (q (w 0x20bc65383090432 0x89405c82c90196 0x34ac2eb8cb50a8e 0x22742f782af0262) (w 0x88407388910d1e 0x317411385f10bda 0x2c8c2018409081a 0x32e2018409081a)))) (q (q (q (w 0x25d465880211085 0x17640d18af50a72 0x20bc102805f00b6 0x95415781eb0446) (w 0x88420684090806 0x3332112c0e71122 0x2e7c57b8b238db2 0x1444178af5090e)) (q (w 0x17742ec8c43097e 0x21cc09885411a5e 0x338c11285d70cee 0x22742f782af0196) (w 0x88407388910d1e 0x317411385f10bda 0xf4c2018409081a 0x149c44c40cb844e))) (q (q (w 0x21cc09888a910ca 0x16342c785390ab2 0x95412780eb08f6 0x317411380e71122) (w 0x32c2018409081a 0x3ae33b8a7a8197 0x39c44885ef0bda 0x1d6c57b86ce94f7)) (q (w 0x17641da882f15ea 0x121c02884430bba 0x12fc2618c4311da 0x29ec43981310a82) (w 0xabc0658ce3044a 0x39c448868f113a 0x31742f885ed0442 0x89c2018409081a))))) (q (q (q (q (w 0x142c46280208197 0x17c4363869b19c6 0x17ac20684090806 0x89e6878899044b) (w 0x3bc113812110c9 0x6fc0e3884305de 0x1024201840d15ea 0x17c4563889894f7)) (q (w 0x2ec44394b478bd6 0x296c1d583bd0936 0x284448f850b0bae 0x89c07782ef03ce) (w 0x2d1c432898b1086 0x2bd453d821503d6 0x17bc2f682af0bb2 0x39c448837506e6))) (q (q (w 0x100c204840d18ba 0x1774065824f105e 0x2262113c0e71122 0x130c2a0887f0d8e) (w 0x19cc1d5889d0262 0x21cc06585cf0ba2 0x17b42f78227178a 0x103462e80e71122)) (q (w 0x210a24dc4030812 0x79c1788215038e 0x103412782af15ea 0xdd41b984030812) (w 0x195c32381eb0196 0x126c12a8205000e 0x3034179491f905e 0x16b443281e50716)))) (q (q (q (w 0x1c48f8bef0b5e 0x93c3238657040a 0xdd41b985eb04aa 0x89c5e288730196) (w 0x39c44885ed0bde 0x30a410240cb8936 0x95424d80cb06e7 0x32e0738891044e)) (q (w 0x126e18386431761 0x7ac1d5891f8262 0x2f1443985cf0b9a 0x2ea253dc5ed0bde) (w 0x7ac1008c430a72 0x103462e80cb0262 0x2f1443984030812 0x22442f685ef044e))) (q (q (w 0x14e44b94b4781ce 0xeac1e084c3016e 0xb2412a8b470ba2 0x21cc11080cb0262) (w 0x17b42f78227178a 0x103462e80e71122 0x2f22065c4030812 0x17ac2d885ad0c8e)) (q (w 0x3bc0b642278bde 0x347c113838b0946 0x2fbc43283130126 0x89e07388910196) (w 0x226412a8afd128d 0x222432385ae8b63 0x7ac0df81c70b9e 0x17ac2f682190436)))))) (q (q (q (q (w 0x315c2d649478bde 0x17bc2f5824f0b5e 0x21cc23f886492e7 0x17b45e28bef044e) (w 0x89e07388910bde 0x31a40938c4f10c9 0xeac0f4803702ca 0xb7c12785d10462)) (q (w 0x2f1443980930626 0x1d325a3c5ed0bde 0x66c0b280e90222 0x7ac1678307024e) (w 0x24c2ea80b7168e 0x9541648313044e 0x39c44880cb0442 0xdca113c2df0812))) (q (q (w 0x6fc44485af0c8e 0x9540f5821512ea 0xdce2f7882f0bd6 0x5b41808c4f1a15) (w 0x17441d580670792 0x17bc2e7867710e6 0xdd469043c98bda 0x3bc172832b0792)) (q (w 0xb3c68889c1038e 0x22d4323897315ea 0x20bc4a383730b9e 0x17b42f882af044e) (w 0x17ac20684090806 0x32c07388910bde 0x3d4432422785be 0x34641e4c6cf06e7)))) (q (q (q (w 0x6c03988990dbe 0x20bc0e389c10436 0x251e2ec8888916b 0x20bc44881f1116a) (w 0x7141a98d32916b 0x25d41818ca70382 0x20bc2f088b5042a 0x3ac58a48b5859e)) (q (w 0xabc16580b9116a 0x100c12a85ed049e 0x22442f7840d0812 0xdbc347889d0292) (w 0x8842f685f106ea 0x89c06580e71122 0x1a3e4ba894686df 0xf2436f48b59122))) (q (w 0x6c0b6807309d6 0x19c10688e901de 0x22d40f880b90292 0xdbc12a824f0596) (w 0xabc07380cb044e 0xb9905e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(16,8412530502476195242009),(20,6789194545579405975685),(21,846777897163235461),(23,1044953874766020741),(77,56631425884201),(85,122060287959175),(92,8670766944147651076105),(101,15772033176),(109,69827176046639),(112,155037179535383),(115,15772033127),(117,1071983720075550886),(129,3099287204209620992004),(155,10256777048638680662034),(167,4649056922774018572332),(190,1126021967399051411),(191,17614299400529598587940015374877212676),(192,140750106263615),(196,8154397711225463095432),(202,7674543675628275728520),(214,959350843336982537),(215,140204712960173),(216,139105066983577),(217,815235655193903188),(218,1153045214430691535),(231,10773348923201055662084),(232,10773348927599706152964),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,69825296998447),(253,10847144907794660253702),(258,95668787273862),(259,126455112851590),(263,1108004270019068039),(264,67076786634811),(265,9445881522748867125436),(271,101716705206406),(272,15772147889),(274,349852314979581282430009900514313289015316),(275,129208186970165),(284,9261364524271848161428),(287,1153025970829336729),(290,1153061707440685272),(291,1806001728584532012),(294,73752887558569537844977832),(299,69824827482127),(318,70730351792705522560581780),(319,140753394712749),(321,8707709976289488437393),(327,3355828239),(332,9445786909219312910481),(336,105014636109975),(339,262473817321413092963657302052),(340,77380661420849021262217422),(341,125908847091925),(375,846777897163456660),(380,9445872477612232949908),(382,218254736023556),(389,32040297760945562395926534),(402,1040455223679320279),(408,125906632220841),(409,1153050159816654993),(412,1139539361270186146),(420,9445872477612233072813),(422,463926291520200745),(428,1148546560659128482),(430,69825297276990),(434,382835107062530056),(437,626473226744986171454265884704),(438,1153045214564884688),(441,1058462464221552659),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,382851053470777349),(468,1026937276964839556),(481,74357129229057803783684231),(483,1035945575865442438),(486,1108007568553975958),(490,1144034165945630846),(491,9076870067985174962342),(509,1837526928123871308),(511,923326993851793540),(514,932334193106534532),(517,986377388634980484),(519,119860593524899),(528,9003002018649834406069),(535,972895730905170070),(565,436895898266763281),(580,14351972260597132320786),(586,69825901404230),(588,69826236964944),(589,391851653038546966),(597,990910679573102740),(601,9261364524272049627284),(616,999917878962077846),(619,9002984002601855647877),(632,9408965508355497582782),(636,876624),(643,76775054650753708889129102),(678,130307430523052),(714,213861857525859),(728,17181794485),(731,21103644616109065685745928690177458180),(744,1071984270166769830),(746,8523422683936004055175),(765,1639370194458083372),(769,130307430383788),(770,138554371571884),(779,13503584176538181550126),(783,139654017630414),(784,139654017630382),(785,131407076245678),(786,139654017433774),(831,1837537925454839866),(839,71032989125458466867322918),(844,1153060608667254972),(846,382838957635182617),(861,1153061708313116862),(862,125355601207437),(869,213856219611140),(870,122058542596243),(871,216055242866692),(872,218254266122244),(873,414377898519330836),(874,1751958533056086060),(875,222652312633348),(876,224851335888900),(877,486444291267928132),(880,3252489),(881,3350793),(883,3318029),(887,3350805),(890,3219739),(893,3318043),(894,3350811),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(911,3350823),(912,1769972931565568044),(913,1751958535203831884),(914,1783483730447679532),(915,1769972933713313868),(916,1819512527466643500),(917,1842030525603495980),(922,3350833),(924,3219773),(928,3350845),(929,572011034853392434),(933,3350847),(934,129202415255684),(936,3252549),(937,3285317),(938,3318085),(940,3187015),(942,3252551),(943,3318087),(945,1806001730732277836),(946,1824016129241759820),(947,1783483732595425356),(948,14942268070955837972498),(949,14647120165776485146642),(950,14757800630218742456338),(954,218259904036963),(955,224307217989731),(956,216060880781411),(957,222108194734179),(961,3318109),(965,3318111),(966,32039965719555534494482508),(968,3187055),(969,3219821),(970,3285359),(971,80273342496875),(972,756685010740740136),(973,1026900988382969956),(974,3285357),(975,1643868844672458756),(977,954843394345042004),(979,138548264091780),(980,1143994578694602878),(983,963850593599782998),(984,1035908187637710950),(985,684627416702812184),(986,1008886589873487968),(988,77078356106875737340190885),(991,810728206269186100),(1001,125908376821907),(1005,77078356106902126156226722),(1015,127008022667411),(1017,1031448024491663570),(1019,486444288650321940),(1020,486444289657053225),(1021,9445872495206566863053),(1023,1139548159779504309),(1025,4685909891720273322016),(1027,1148557009576886460),(1029,121502545199184),(1031,122609573044256),(1032,1837528577726980174),(1035,9335065928322052685958),(1037,262470492332660276116754890770),(1040,55531042119757),(1050,262461424171356899304313880582),(1060,9408893443614701092999),(1061,77380587633871626778149068),(1062,77380587534781988810170516),(1063,4021840617514677665836),(1064,4026966036),(1065,8523227183),(1066,1035926878865449012),(1067,22542404493329),(1068,1148541614467514530),(1104,463924093772251215),(1105,382835107532316694),(1106,114361021636741),(1107,846777897163497605),(1108,51682885672982),(1109,46733271146521),(1110,9002857884217955786900),(1111,134152566751385),(1112,1148536666665402575),(1113,131401304367238),(1115,47830903496724),(1116,69826370846742),(1117,1013432525396541492),(1118,51682885394454),(1119,454896551270432809),(1120,4161183766),(1121,1148557009039925461),(1122,50583374045204),(1123,140202162692249),(1124,60480052543529),(1125,954847243776589908),(1126,128655679652002),(1127,60480052568134),(1128,977380085454241844),(1129,1148557009576755388),(1130,51682885673030),(1131,1580821749363753036),(1132,9408979022453115945148),(1133,140204712886453),(1134,9408979012007419617453),(1135,119307280056404),(1136,140754602934483),(1137,9003074083391570215081),(1138,9076843046387410722982),(1139,1040450275608510614),(1140,3557064724),(1141,9039918024795524423733),(1142,572017632124526614),(1143,9003002017000365129797),(1144,101716972601368),(1145,9003002018649834406093),(1146,1144033612632408160),(1147,9445881522748867313852),(1148,6863004042621361627236),(1149,486444287844851717),(1150,9113790554088039424148),(1151,828761847507370120),(1152,1053944579265732770),(1153,990910679573176468),(1154,76473782561661419192287373),(1155,1148555356550946997),(1156,11207688242),(1157,101715093651496),(1158,139104663273524),(1159,138001528119390),(1160,32039854985043497118449708),(1161,1098981675520925843),(1162,968383332164452484),(1163,6936804533563641110676),(1164,633901773084911518939671339176),(1165,1153060609606779061),(1166,140754602623152),(1167,47833453740057),(1168,9003024538847128756372),(1169,47834460618772),(1170,140202833264782),(1171,5570543638),(1172,5192923329947815094563755007525026),(1173,84122639433780),(1174,1139529467276443796),(1175,1044953874564694152),(1176,1053947328648847525),(1177,1040453574210543826),(1178,118761551667347),(1179,56631627382820),(1180,1044936279962443912),(1181,1153060607592603709),(1182,1013428677844189334),(1183,69825498669118),(1184,46733808001044),(1185,1153061707440652496),(1186,69825901346878),(1187,129208254521444),(1188,1153060609606820021),(1189,32040223973969267557703701),(1190,84122774044758),(1191,140754468405424),(1192,118761551667348),(1193,972861642219094161),(1194,972878684850552965),(1195,1044961022799683748),(1196,45633759518740),(1197,9445881522749001547998),(1198,3431436709216217350150),(1199,463926290513469476),(1200,623995532908949338447685451972),(1201,9335106447525834768546),(1202,4026966052),(1203,32040223973969267557703684),(1204,69825901404201),(1205,572010484829143110),(1206,16980336855),(1207,76473561146694288360972484),(1208,4161183782),(1210,454892702644117542),(1211,9002857884215941685285),(1212,1148555905367113890),(1213,51682885550105),(1214,1153050159816769698),(1215,53332622442513),(1216,140750106255527),(1217,122058542899350),(1218,184665178586136593),(1219,8634116660276118233255),(1220,120958897053836),(1221,46732801245209),(1222,56628137549862),(1223,1098981675520925859),(1224,9261364506677514371220),(1225,1126021967399051474),(1226,140202498285778),(1227,9002839869819446468756),(1228,382835108740366361),(1229,7181475876),(1230,9335097462319832473764),(1231,69825297104947),(1232,104465954111549),(1233,572010484829167686),(1234,77380587561784342771679377),(1235,75319768064036),(1236,22542136057863),(1237,9445881522749001547966),(1238,3557081110),(1239,75318694191126),(1240,8560320698775009263749),(1241,238708374114467845),(1242,120958896734355),(1243,936845491127328910),(1244,73753219726077949579468996),(1245,8449599696438547349637),(1246,9371909852130196578344),(1247,3288719382),(1248,55528894308372),(1249,120960977436820),(1250,104463672172686),(1251,122055791108238),(1252,81919790981202),(1253,38085074455495893823635532),(1254,113260906021007),(1255,1013411082570768532),(1256,8191210130727406026822),(1257,27491079413798),(1258,1013430876934693072),(1259,15905701936),(1260,633901773306308474421980233890),(1261,60480052420678),(1262,495452589698629654),(1263,9076798001593969074199),(1264,633901771609009859601386586180),(1265,77380661348759538299584657),(1266,1747442840008957956),(1267,8634107655826246508706),(1268,1148539964663128218),(1269,69827176489054),(1270,69826371084375),(1271,631420150497886517870617444500),(1272,103915996954786),(1273,128655545450658),(1274,1153061709118619873),(1275,60480052568102),(1276,463918595072901142),(1277,631423777755100336306609701014),(1278,73752444818694071368491141),(1279,67627347927110),(1280,1153045214430691533),(1281,1153060607929024717),(1282,9445872513900344737901),(1283,1153045214162247888),(1284,118759605084293),(1285,53332488167441),(1286,846777897163456665),(1287,9445786911418537492625),(1288,68916889132204192324452500),(1289,1126004373065261234),(1290,120958897053844),(1291,1035944471051493460),(1292,139104999973045),(1293,9076843046387410083975),(1294,7969952814327443906713),(1295,1022420481855627428),(1296,9408884439714182512806),(1297,1022418282630906004),(1298,8781690634858913120422),(1299,9408852906269715513494),(1300,1143993478645424169),(1301,114361021636743),(1302,109407715909714),(1303,69826236964912),(1304,990895283188695173),(1305,56631627399206),(1306,14905518706793661481010),(1307,626471412470813050467133530206),(1308,684626311486185496),(1309,1071978770998018193),(1310,138548129177641),(1311,954842291477291049),(1312,792725353370058887),(1313,1026899886588960809),(1314,9445786909218977448098),(1315,9335065929974743187604),(1316,32039670540121858879045636),(1317,15053020599040051159118),(1318,9076838540037124833391),(1319,73752444949314401467441285),(1320,9113664467042368168069),(1321,9261364533069014925476),(1322,77380587570812985120686244),(1323,633902378211967181993612247202),(1324,53332018831392),(1325,56826302738913760392159300),(1326,9076766467046702309459),(1327,262474420308376188456381071364),(1328,9445881522749001416894),(1329,16039903280),(1330,9445872510600803426485),(1331,9445872510600199241915),(1332,91812442480676),(1333,1053944579265675409),(1334,56631425687559),(1335,382828510462550021),(1336,59380540940324),(1337,103366442483775),(1338,876592),(1339,262473817100029646078455365636),(1340,69826371133531),(1341,1108014716520554521),(1342,463924644199129120),(1343,1837526928593731665),(1344,1148557009710989502),(1345,53332421550148),(1346,123315119569141137683497041),(1347,1459212464192790532),(1348,5132053813379933015035347532415121),(1349,138553432137854),(1350,60479918178381),(1351,9261373529272213880982),(1352,60480052568105),(1353,104466222612529),(1354,9408893424920721531042),(1355,42540427936266684414502681602747048084),(1356,12818202662),(1357,572010485097603104),(1358,968371786755506323),(1359,14429888659),(1360,1432213958991274030),(1361,17114833111),(1362,59380540940356),(1363,1153060608130326709),(1364,55531578957860),(1365,2150165702038093121361511979204612),(1366,77380587498732848476881044),(1367,9445872497403442266260),(1368,8523702366),(1369,140754603065566),(1370,69826371149918),(1371,81919321194564),(1372,77380587633871627382005948),(1373,4160929811),(1374,4160954387),(1375,1139531666433941652),(1376,1139529467276443853),(1377,3911128627875431432268),(1378,3911137636723953614924),(1379,1139548160517644476),(1380,56631426072617),(1381,69825297104955),(1382,53332488609824),(1383,120958426792043),(1384,626471412470813050467133407312),(1385,782414979353520586034732433434),(1386,117110136447129),(1387,2576128492272010140850147362717740),(1388,68010268680583492544380948),(1389,27490542338055),(1390,932341889620869256),(1391,140754602655920),(1392,15905701968),(1393,454917444675936324),(1394,16443154516),(1395,8634058123376835305605),(1396,9335151479123860553876),(1397,1108016365720871127),(1398,572024229395554336),(1399,4501496501875354517541),(1400,108312969494662),(1401,184668476852469765),(1402,1026940575633997924),(1403,454889953395154949),(1404,127008023158934),(1405,225202523840102409),(1406,12685058222),(1407,972895730300797023),(1408,972895730300346391),(1409,90716957876292),(1410,1067478470777864340),(1411,972895723387936791),(1412,33539064479766),(1413,7181475908),(1414,69826370846779),(1415,9002857885867424514099),(1416,70730204196258027511496836),(1417,1472735358306861132),(1418,981902380337037398),(1419,9408947493957323702462),(1420,91811972677640),(1421,50583642480708),(1422,626471413061316077540284399778),(1423,56631627472937),(1424,127008492937429),(1425,3763487110841554223108),(1426,936845489248256133),(1427,14942434715138039472204),(1428,14610393321811267543116),(1429,110621361560689984376537134),(1430,609136625549340423124380074134),(1431,134152768102563),(1432,7859209291242790887558),(1433,1040453574210543766),(1434,1108004270019068111),(1435,8560262142083242008711),(1436,74357498236005667501834374),(1437,73752444949314404689027219),(1438,972890232742617221),(1439,314468810091802617045861326854),(1440,69823657410009289765077124),(1441,990904630581035153),(1442,792713258406576263),(1444,139654017458350),(1445,1044943978355105801),(1446,1468220762757849127),(1447,7933050320628762165380),(1448,56628204453895),(1449,2150190451166439119284305637031940),(1450,56631426162767),(1451,1148538315999994054),(1452,454914145603756037),(1453,68010194880076613185478804),(1454,9335151480773329436820),(1455,9002857884217955917977),(1456,1153045214564909263),(1457,140752589619407),(1458,534845714237464595241421013032),(1459,972878686729740421),(1460,9335065910729866682516),(1461,9335065929974743072916),(1462,609136323133309965396133789758),(1463,1148557009711120574),(1464,83019436843093),(1465,59380137852945),(1466,7785255666367503343748),(1467,77380587566307184321306649),(1468,6678527591384127406120),(1469,972878684850552967),(1470,972878684850626695),(1471,6198795142531518595112),(1472,1076457629264707728),(1473,972878684850651271),(1474,828755250437603476),(1475,3689691126247949647876),(1476,564565040003244952883033219204),(1477,81919790997589),(1478,76473782561666368001245357),(1479,2576128491365168211194885511299116),(1480,9003002020299101733012),(1481,756688860038086696),(1482,815243901531111464),(1483,17114833109),(1484,1153052912152723644),(1485,51682885648409),(1486,414377900465627161),(1487,69825297277007),(1488,9445872501804106219668),(1489,9445881512302030028962),(1490,70729171056982813226320017),(1491,56631627259945),(1493,216195324652494865),(1494,52232909922324),(1495,15053092659383337893938),(1496,47834259308569),(1497,9003002018649834406021),(1498,67076786634805),(1499,9445881505702812704918),(1500,120960776315013),(1501,1153060609606975708),(1502,1148545463832297679),(1503,8449455562006065258644),(1504,1040449725516685462),(1505,53881573187643),(1506,1071984270166999255),(1507,10625761487302972080144),(1509,8523368657784919343254),(1510,1031443076219551892),(1511,70126147096801536703266948),(1512,140754468831452),(1513,972870438513459348),(1514,1148557009979482332),(1515,1031427680908943508),(1516,454892702778163205),(1517,74357461333510320827990150),(1518,1153061708312993982),(1519,9408979023553500029150),(1520,314468810091802612647814750252),(1521,1153061709319774389),(1522,8117540273316076634245),(1523,9076798002144061571207),(1524,130307430326444),(1525,628947897455209185317934907527),(1526,9076798001593970114695),(1527,129208120287445),(1528,139102651064525),(1529,53332622385169),(1530,11207688214),(1531,1139529467276443801),(1532,8633923004392898134178),(1533,972861642219094151),(1534,9445872475961690366100),(1535,118761685901447),(1536,1139534415682830552),(1537,15101255815),(1538,1013431976714764493),(1539,125906229469332),(1540,120958427021460),(1541,1153061707440685264),(1543,184665178586120209),(1544,1031445275242569881),(1545,9003002018649833898131),(1546,972861642218995733),(1547,56628204609558),(1548,9003056070092773687460),(1549,1013430876934635727),(1550,1153060606586691772),(1551,7969930297429825101957),(1552,139102651064468),(1553,972878686729740438),(1554,8228220748206714683528),(1555,70126220762165797121491079),(1556,1108014716520554631),(1557,9076798003793396162710),(1558,1108005919353659542),(1559,972878684850667655),(1560,9335065929974743187652),(1561,7859141737249454194841),(1562,8449437547608159846548),(1563,972878685924434070),(1564,1013411082570768534),(1565,77380661420849021799112919),(1566,810740302977540228),(1567,9224227824150620029075),(1568,391859900382445593),(1569,51682885287958),(1570,981901280825409620),(1571,1153045214430691473),(1572,954847243642388564),(1573,139654017433777),(1574,104465954152624),(1575,47834460635158),(1576,9408911461862038323398),(1577,4094124070),(1578,38387305887874955239481388),(1580,499957836982755372),(1581,1842018980395655174),(1582,981897982155882520),(1583,1148557008301613246),(1584,1053966022494265479),(1585,51682885484569),(1586,5192923331761572821935160869372066),(1587,972861642084778119),(1588,959367887042322580),(1589,828746454143238289),(1590,418881499220639797),(1591,999903582089232519),(1592,30829305680793252013326340),(1593,1837537925454880826),(1594,16040902799),(1595,47834259144711),(1596,1468229559052197894),(1597,1148557008704356542),(1598,9999654948),(1599,9039706321523815121043),(1600,631424986976139899957829845014),(1601,9335097462319832539309),(1602,633901773896676366565523292332),(1603,5192923331761572794916313897599148),(1604,9076798001593970114583),(1605,8486511172589284270176),(1606,140750240579633),(1607,16039903312),(1608,125908511531156),(1609,1031445275242807444),(1610,73753035317191154398240964),(1611,92919001432212),(1612,47830433693704),(1613,140204713017564),(1614,423386199231766547),(1615,9445872513898734125204),(1616,38085074460002242498510924),(1617,121502545084448),(1618,55531914502212),(1619,5838782483),(1620,13503584176538181550119),(1621,1918569481602930360324),(1622,815244451555491988),(1623,7969961814929628668051),(1624,51682885287961),(1625,828761848581095557),(1627,8301994201055266766984),(1628,959366236701114504),(1629,828746454008922247),(1630,391841756427231236),(1631,9335178535360133865660),(1632,53332421533776),(1633,5369094183),(1634,1153061707440685263),(1635,3984951630216428855321),(1636,4058734105662231003212),(1637,14757823148216879308818),(1640,314468810017979606455237853228),(1641,53332622811168),(1642,32038674249289996760563716),(1643,8412679160296561352741),(1644,122058542735495),(1645,145686498689028),(1646,1475820599486753849348),(1647,30224768984008543076139012),(1648,572017631654699070),(1649,1008926177124515936),(1650,32039854985043494433767428),(1651,1139532215585275928),(1652,60480052158502),(1653,60480052051990),(1654,60480052076566),(1655,1148557005348339736),(1656,77380661434355422500454590),(1657,130306893258900),(1658,247606143699950350403966746630),(1659,118759403757701),(1660,968358042591723665),(1661,1918569482702643314692),(1662,14610298741271156154444),(1663,990909029164458132),(1664,120960574496901),(1665,1022421581635739802),(1666,47832916967449),(1667,47832916992025),(1668,56629010014249),(1670,3726656680787848798228),(1673,16577372313),(1674,463922444504473625),(1675,1098979476296319140),(1677,572018181947047958),(1678,972894629849669782),(1681,17114685621),(1682,56628070391816),(1683,9999712309),(1684,60479649480721),(1686,1071984270166507591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753784,get4 s2753784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251a127c6a50c89 0xabc05c821b038e 0x89c41780e71122 0xdbe08881648173) (w 0x20bc05c81eb0d1d 0x89c0738891055e 0xf2609984be8173 0x2e2347c67316dd)) (q (w 0x39c44882270bba 0x235456a88648173 0x30a429c83ab040a 0x19cc35f8c510b9e) (w 0x17bc12a85ed0be2 0x11fc29c89d0844f 0x2b544e6886511aa 0x30a41d582050592))) (q (q (w 0x210c12a85cf0b9a 0x17b420485ef0172 0x32c11080e71122 0x18402e81a2916b) (w 0x41c09c816880bb 0x13b467b874d128f 0x345a4b9c30f00ba 0x95466c8205043a)) (q (w 0x2e4421830f0442 0x87632b86470196 0x13ac5288ad51711 0x338c4d1886517de) (w 0x8742e883ab12e6 0x100c204840d061e 0x210c113889d0bda 0x39c44880cb0172)))) (q (q (q (w 0x87645a86570442 0x89e5b389470709 0x89c276856f0439 0x173c339867710e6) (w 0x103420488150bda 0xc3c07388910bde 0x22d4439421d8196 0x224410e85cb077a)) (q (w 0xf4c113421d81ce 0x32c40a830f043a 0x87405c8842843b 0x235429c805c843b) (w 0xf1443983ab0442 0x1760738891043a 0x32c05c8cb91085 0x219410e806100b2))) (q (q (w 0x44c421405d80ba 0x15c0b280cb0172 0x1734111820500be 0x210c1878d130bae) (w 0x17bc12a85ed0172 0x17407388910196 0x15cc524849e80bb 0xe12030c5e10a86)) (q (w 0x1a4a01cc03901d2 0x2e62f585f10cd2 0x95444488f90b5d 0x32e2f785eb04b2) (w 0x7ac073c99f0605 0x4c44938bb0843b 0x88e04988fe8443 0x32e444866f0195))))) (q (q (q (q (w 0x89e51984bb0611 0x30ea111c3110445 0x9662f685f10cea 0xf4e272808f07d9) (w 0x27e2039ccdb00e5 0x3452201c3af026a 0x3052206c1f3044e 0x11fc45484a1024e)) (q (w 0x205609f84d08b97 0x22d6323865705e1 0x33a47cc4e509a1 0x156426748ff8132) (w 0x251e39587ac924f 0x15ea4b9c33d0701 0x17d448849a38a82 0xbf439249d18bee))) (q (q (w 0x294601b81e493f3 0x1d324bdc54112f5 0x1aa206bc0d70152 0x161a5a3c5430c26) (w 0x136e294855909b6 0x1ac06980d70db1 0x35e02e806700de 0x2e260e380fb05d5)) (q (w 0x169a5d4c0f302a9 0x28ca5e4c1c90722 0xfea0fac1f5075e 0x38c3684a338a8e) (w 0x3ec4cc876702a6 0x30362f08a6f1536 0x275260ac2fd02a5 0x2e7c25e49d589c2)))) (q (q (q (w 0xd2c65f4c298876 0x30ee2f585f10cd6 0x2dda628c67715d5 0x1b625bbc6c7068a) (w 0x54410d4c5783e2 0xe2c0df8923196b 0x2f142d685af10e6 0x17bc2f585ed0bb2)) (q (w 0x32fe5f788651973 0x1722666c2d70c89 0x2ddc44c4ccf83e6 0x2dde3f4882f10fe) (w 0x161a66dc07108e1 0x30ec4214d0b88f6 0x19ac34e88429877 0x142c286869b1222))) (q (q (w 0x17c430886270af6 0x17dc3f485eb0bc2 0x168465a4d0f8bea 0x15e431d849f0942) (w 0x343a65ac6350d52 0x1fa41a28cb50c1e 0x210c34e89109a1f 0x150431a80210c22)) (q (w 0x343c2bb853d0a86 0x17842cc85f70bea 0x3e44b34d0f8fd2 0x18ec33d849f0942) (w 0x11a423186270d52 0x34463f485e10af6 0x32fe65f86091121 0x142c68885770c6a)))))) (q (q (q (q (q (w 0x343c44486670d36 0x1fa42f585f1068a 0x35c14682189a1f 0x1abc33e88a51222) (w 0x189c53f87cd0d52 0x15fc4bf846108c6 0x1fa454d805d0bc2 0x210a689c5f50bee)) (q (w 0x344c2a080211712 0x1a6a5c4c7e90b32 0x15f42858d15868a 0xdaa68bc5eb0be2) (w 0x85268cc5f1068a 0x9a4030821b008a 0x3464234884f12ce 0x22243338d170a86))) (q (q (w 0x343c54d8a6f1712 0x18644c87e90bc2 0x18443138c5915ad 0x18413685e1196a) (w 0x3ec6864b898fd2 0x15d42a080211086 0x2e262cc87e91712 0x71c0ac806b1819)) (q (w 0x1504010884301f6 0x17d45c48d130a86 0xdaa5c4c7e90b32 0x213c2348635197e) (w 0x142c688853d0a86 0x2e2444486670d36 0x17c4030832b04da 0x18644c87e90bd6)))) (q (q (q (w 0xddc34d866b0629 0x2b5c2bd834f0a16 0x1742f585e10be2 0x1a7256bcb77068a) (w 0x8458688430632 0x14f42a185411222 0x1fa42cc85f50bc2 0x1c940f886d08d3b)) (q (w 0x1aac1a883071713 0x3cc07c86430c76 0x15d4252849f0296 0x107c2c04c0d8bc2) (w 0x1a74664841b181a 0x18b456b853d0a86 0x18415982b90c52 0x226441787e916ee))) (q (q (w 0x1a761a28ac680c3 0x226456bc5eb0be2 0x316629a82aa981b 0x1860308c0d10c9) (w 0x19ac112814b1151 0x331c42185b10042 0x89644c83450b32 0x89444486671971)) (q (w 0xbf40ab4c0d9132 0x29fc3b388a501ae 0x17846068a9b14de 0x183c517889100ba) (w 0x1f3423484610c62 0x35e3f4863708de 0x30360108cc71085 0x21cc33b8aeb1112))))) (q (q (q (q (w 0x28bc44880d70a82 0x244206bc7e90bda 0x18ac354867b0cfa 0x2bae2f0846908c6) (w 0x22241a286670d35 0x15fc2bd82250a16 0x1fa42f585f115d6 0x35c15c82b31132)) (q (w 0x2bae2cc8c0c844b 0x18bc3048c511121 0xd445864c0d8bda 0x11a43158911196b) (w 0x21cc5758889181a 0x89429e85430a82 0x178406b82b30572 0x2b5c43240d78fd2))) (q (q (w 0x18444c80d7044b 0x22a2030c82f16ee 0xd7c1bc40d78262 0x348c3618315068a) (w 0x18444e805d1132 0x4ac09786d880c3 0x2b5e1af86be86f3 0x2e2575c0d710c9)) (q (w 0x1b1c57580b98a4e 0x2bae44c887f0fd2 0x2194455832b06f9 0x1b1c2d880b91086) (w 0x22643f4805d069e 0x142c195869896ef 0xd744cf84a105ce 0x2274421886501f6)))) (q (q (q (w 0x1b1c12c85b10172 0x17ac575887316ee 0x96644c887f0fd2 0x29ea575c04d03f5) (w 0x98c3174a7b8bba 0x892606c63516ef 0x1fa409888991152 0x29ee33b8a7a9973)) (q (w 0x1c9265fc7e900c2 0x55413280750dc2 0x3ec5ec88e91156 0xd141bb830d1086) (w 0x82402e85e1034a 0x2aaa663c7e900c2 0x334c0a98a7d01f2 0x210a686c5e10afa))) (q (q (w 0x16bc06581bf1316 0x331c44486670bbe 0x1fa403085ef0bd6 0x331e28789108197) (w 0xc0402880cb1a19 0x18e433d85c50b86 0xd4430489eb0c7a 0x22443f4834f06a6)) (q (w 0x96465c8873197e 0x1b0c35b40cb9132 0x9662f685f10cea 0x96444e80cb0449) (w 0x22641a78cb910e6 0x32e665c88728197 0x1844a28a7b1121 0xd7c12c4a7b8fd2))))))) (q (q (q (q (q (q (w 0x32e453d8259913a 0x30ea065c0cb1132 0x1e042894a7b81f6 0x30ee2a387638ec6) (w 0x1d8a65cc4e70b0d 0x248c46284410832 0x178453d8c4f175a 0x4c443f88990196)) (q (w 0x1b1c05c49238fd2 0x21fc44c892310ca 0x1a5427088ea8173 0x16c4421834506fa) (w 0x1742f585f10d8e 0x21fc44c80b910e6 0x3e402386d08173 0x22dc5d8815701e6))) (q (q (w 0x178423f8cfd0262 0x210a2d8c7e90196 0x231444e80fb1a46 0x22de06587e90a82) (w 0x51406681870339 0x229c3a680a900f6 0x19ac1868a9f0d36 0x18402e85eb0be2)) (q (w 0x1861a280cb0a72 0x2ca462a82fd0609 0x32c2a187e90bc2 0x17ac33385b491d7) (w 0x111c4e549238bde 0xe342d088eb0c5e 0xe2c01389231112 0x2eb425281bf04ca)))) (q (q (q (w 0x3ec45588e9059e 0x22dc43980611086 0x6942bb85750f9a 0x2e43f480cb0bc2) (w 0x1843e648b79132 0x1a6c285858108de 0x9542f8866b15fa 0x962030c8990bd6)) (q (w 0x564132801d11d6 0x22ac47482cf175a 0x21cc030884301f6 0x32c45b8a590b62) (w 0x18605c87e91132 0x4c402380450935 0x226403082248173 0x32e18f817480c3))) (q (q (w 0x1b6455e82d701ca 0x1c5a112c3fb0dfa 0x105431b42598e42 0x126e20a862e863f) (w 0x224212cc25903f5 0x2940c940eb81d6 0x1b1c2978bd08b63 0x26ea3f4c5eb0f9b)) (q (w 0x4fc03048b7823e 0x21fc3f4889891d7 0x21fe18889ce8fd3 0x912491c6c51239) (w 0x2c4c63c42458a5e 0x11a423181f112d6 0x39c1ae8945127e 0xddc285834f0af6))))) (q (q (q (q (w 0x17c4335833f0d36 0x150402e85eb0bc2 0x26ee03087e9061e 0x15c402e86c912e5) (w 0x26ec030830f0fd2 0x88a4b9c82f113a 0x219445489bb824e 0x1504030897315aa)) (q (w 0x17124b9c7e9113a 0x18244f58a7b8c72 0x5fc5f7837295ab 0x8c0e381c11112) (w 0xb3c2f0885105ca 0x1b5439b832c86e7 0x85418088a897df 0x70456388650572))) (q (q (w 0x2fbc19585eb0be2 0x1784195837d0d92 0x1fa42a0857100ba 0xd441a789731086) (w 0x329a2f5c89d06a6 0x704448817f03e6 0xb941b98023038e 0xd4416785e110a2)) (q (w 0x25cc42185eb06a6 0x71c1534373913a 0x17442f085d91112 0x19f444883ab0886) (w 0x7ac0f6896b0c72 0x1abc49f86ad1a12 0x17b41b9897106ba 0x210c3f4889d0a82)))) (q (q (q (w 0x1b221b9c82f12e6 0x1741bb837f068a 0x18418987e90ae2 0x22442ee82328bd7) (w 0xd3c4b8894503d6 0xc4c44e805d0bd6 0x22742a080610126 0xdcc4b988430fd2)) (q (w 0x15ec285818e86e7 0x17c614a86348bd7 0x174361834506f9 0xdce1b9835f1132) (w 0x17123f4c1f90805 0x33e2432c28d052a 0x82c1724889827e 0x14379489192e2))) (q (q (w 0x36401186f3826e 0x23044b882e5009a 0x31324b9c2cf10a2 0x3136030830f00ba) (w 0x22c05b89c50e99 0x139467c81670102 0x956030840904aa 0x3bc1a7837310e6)) (q (w 0x3134421885111d6 0x10261b98873069e 0x184272830f02d1 0xdcc43980610226) (w 0x1841b98873027e 0xdcc0a489728e9b 0x1843a688430812 0x7ac0f980ea8813)))))) (q (q (q (q (q (w 0x2f4a075c5ef0bda 0xd4c36a45ed89ca 0xcb43618737113a 0xd3c1be85e11132) (w 0x314c204832b00ba 0xdcc43980eb12e2 0xb3c07782e90382 0x1786204874d1086)) (q (w 0x3ac4b8834f04a9 0x210c2f0837310e6 0x9b431b40eb8e9a 0x23ac075882e84ab) (w 0x30da075c37310e6 0xc4c43985e189ca 0xdce075837300c2 0xcac02e8a730609))) (q (q (w 0x49c07583130812 0x210c0308373059e 0x110c31a405d8e9a 0x1ac097815480c3) (w 0xdce028821881d7 0x18d2204c3b5008e 0x33ea2f7c447087a 0x22a425e874d809e)) (q (w 0x72410d482f88fe 0x1e242a548438036 0x102463c806090e7 0x12f402786d90ec2) (w 0x22a4099847f1152 0x22665c3849e80c3 0xde436c83af0981 0xe542798b1a913b)))) (q (q (q (w 0x127a475c75707f6 0x19124b9c38d15c6 0xfd428949c589ee 0x1b8e371807494e7) (w 0x1b64260806b06e5 0xe3424f437386f2 0x339261bc3fb15c7 0x7cc5488ca70bca)) (q (w 0x8344cd8726989b 0x2c8c1da8ca70eb6 0x10641c880b9189a 0x12842518c99175a) (w 0x22a423f8bb10882 0x11045914cbf8262 0x22ca67dc0f301f2 0x1aec0bd847b18c2))) (q (q (w 0x1b14492819f0b16 0xdea686c05d0abe 0x220419e889f0d8a 0x54c1bc8a4a9a1f) (w 0x11fc25085750a7e 0x344e03581549a23 0x130468bc051042d 0xd5268cc12f00d6)) (q (w 0x1a9c16a8d1f8e8a 0x2a4418386cf052a 0x22a40f981f5081a 0x32fc07980f90262) (w 0x1c846688d1e881b 0x8640e1828712e6 0x3464184864105aa 0x33ec0f88c7700d6))))) (q (q (q (q (w 0x11fc5d88cbf081a 0x225a035c1311152 0xcf416682f70cd6 0x179c4cd8645037e) (w 0x32fc077806b0bd2 0x1b1c48c440d88fe 0x2e41124919867e 0x32645d684190722)) (q (w 0x2ec422084a10946 0x89609888a908fe 0x9744bc8a1304b5 0x181c4fb81f70e52) (w 0x1b141be86bb053e 0x20cc16682d506be 0x13f42a288270c8a 0x25cc1fd86d70a76))) (q (q (w 0x20b42c9889d075e 0x11fc5d884410fe2 0x17409888a90a72 0x1b1c2978ba092e7) (w 0x31ee1af8c7a99f7 0x12d467d8827137a 0x25cc41588310a72 0x3bc07c80f3067a)) (q (w 0x20b409888a9044a 0x2e1a206c599081a 0x19e435449738256 0x11c43174d1f8d36) (w 0x178c2f287510ee2 0x1c42ba8967072a 0x5540a9844100de 0x2eb420c81310982)))) (q (q (q (w 0x103423f84a10946 0x74468c477181ae 0xdce38983730db2 0x1afa690c3f311d5) (w 0x74410b4c8f991e 0x2c8c38881f31a4a 0x33ec4454d238dae 0x25dc68c4d2b90f2)) (q (w 0x1a9c674497798ee 0x2c8c0f98309060e 0xcf4695866f12ee 0x11042798ce98a96) (w 0xb7c1b9878f0982 0x3e407980ef08fe 0xe541f98ce89a33 0x1e3c3ab84c10882))) (q (q (w 0x11fc24f82df06e6 0x3e407980ef1a32 0x85c0e8821886e7 0x269413a8b8083a3) (w 0x1b0c403837d0d76 0x2234445835f0cd6 0x33a602e833d1012 0x171468cc29506a9)) (q (w 0xc24183864105aa 0x1b3c591874503e6 0xcf4674866f12ee 0xdcc2a080ef0982) (w 0x3cc09884c10882 0x35c29c877101f2 0x2e1a1b9c40d08fe 0x7c5c347718832)))))))) (q (q (q (q (q (q (q (w 0x110400f896692ef 0x562674c4c102aa 0x12846888575003e 0x33a2688c47f0946) (w 0x103406b8bad0262 0x12842518419105a 0x66a697c37308fe 0x2eb4674419b82f2)) (q (w 0x128425184191152 0x34ce0988d3188fe 0x20cc2cb867317b5 0xfc1d785451056) (w 0x20a44168b8712ce 0x3cc07c84410756 0x4c4454847f0982 0x2f6e1b98d2f081a))) (q (q (w 0xbdc0bb81e30f31 0x1b6401f8c77059a 0x142c2798c0907f6 0x3e44168bdb093e) (w 0x11fc260844101e6 0x3bc19e81311152 0x1034414866f1a5e 0x12642a54bdb86e6)) (q (w 0x11043678b230f0e 0x194450c88308933 0x20ac2cb85d91672 0x12641d5803f075e) (w 0x3cc07c84130836 0x4c4454847f0982 0x34bc413840d1052 0x12665ed83f306e6)))) (q (q (q (w 0x162c0f1847b0149 0x1f343638aaf19e6 0x127c28581931062 0x209c5ed84110932) (w 0x3bc206882908fe 0xcf409888a90a72 0xdf224cc3731a5e 0x6bc4d286bb1702)) (q (w 0x1741af833d0d86 0x12644de883117b7 0x20a409888a90a72 0x12d420683730fe2) (w 0x10361308bee86e7 0x33a224cc0150f7d 0x3026075884112e6 0x17a42f382d30c89))) (q (q (w 0x33a60aa8d3112ee 0x302467480eb12e5 0x128c20c8bad01d6 0xdcc65f847f0942) (w 0xd1467d40eb81ae 0x3ec420806a92e7 0x11ec00580a480d7 0xa042fe868308e6)) (q (w 0x199c34b858b0326 0x1b1c29787cd068a 0x4424c4c0980ba 0xfd46904cbf8016) (w 0x20f4604884499d3 0x3bc07d883b00d6 0x35c29c837301d6 0x3e40378c9880d7))))) (q (q (q (q (w 0xc541bd406b80d6 0x21141af83450d86 0x52406b8541108e 0x3102075c06b06e6) (w 0x3ac07d84a10aea 0x1ae23f806b01ae 0x207c07d882d0449 0x20b4699806b06e6)) (q (w 0xdcc035881f01f6 0xdce0e1821481d7 0x1fb43f586c117c5 0x12625f1c7d90fc2) (w 0xd8c4d544998016 0x1afa620c6730c36 0x1ca267dc1a318ea 0x70c30a8d2185aa))) (q (q (w 0x164c5388a910c8a 0x34c6221862e9a5f 0x1d6c6978b2318f2 0x17cc09986cf0dae) (w 0x1ffc3f686990cf2 0x1fac3638cef067e 0x34be02787d90fc2 0x5ac08380810f4d)) (q (w 0x24642768cf702d2 0x18246454d35861e 0x2e3a69bc5b91917 0xae439483f506a2) (w 0x18436b8b2303de 0x236c4418d370266 0x13c0938d351102 0x1664454847f097a)))) (q (q (q (w 0x18240304b8f8722 0x1262030c3910c6a 0x18442388490aa2 0x118423d87bd057a) (w 0x3004501858f036a 0x20ec42284ed0d8e 0x22a40758d2f171e 0x1741c8847f097a)) (q (w 0x12661af8d0c80c3 0x2e3e3f088498fda 0xc3c089833d1421 0x106428580609423) (w 0x343623f84a30942 0x19140718c4d1645 0x17a41fb83f90bce 0x128c20c83911a1a))) (q (q (w 0x11fc25e804f0942 0x16ec3224d0d9152 0x13dc4f683b51a5f 0x26042eb4d3587ea) (w 0x27ac35487e50c0e 0x1a1434c85ff04b6 0x1b1c32886590cf2 0x12f41d5833f0ffe)) (q (w 0x34de02e87d508fe 0x1f8c3ec850b0fd6 0x22a409387e11092 0x212623f84a10a16) (w 0xed4322875f0ef5 0x85a69cc3f509ee 0x25dc0f98b87004e 0x254e27689529a77)))))) (q (q (q (q (q (w 0x338269ec2bd08e1 0xbfc69c830b0886 0x2e1c01382170602 0x13c0998d3b12ee) (w 0x22a423f84bd0832 0x1c443aa83949a73 0xcfc36383808eab 0x34fc491889e9a7f)) (q (w 0x236c4414923861e 0x248e49188811a83 0x350e276855f1801 0x248c41d8845108e) (w 0x2e1c013821b055e 0x142c69c813312ee 0x11fc25e804f0832 0x23d46114d399152))) (q (q (w 0xe0454a837e91eb 0x17418788f50d8a 0x17642cb8a2091eb 0x2cbc47a888310f6) (w 0xeac1878a110cde 0x211a47ac47f097a 0x126647a883b0932 0x128c0758d391091)) (q (w 0x2126686847f0942 0xbc41bd86851261 0x19bc16688ae91eb 0x1f9c42088870c8a) (w 0x343442485e90bce 0x85a424c47f01d6 0xd4418087290386 0x292c2218ce106a6)))) (q (q (q (w 0x13c09986d90dae 0x24c6454847f097a 0xd4418083730e49 0x15fc67080bd06a6) (w 0x1b44525843b0886 0x24c409980730db2 0x11fc25e804f01d6 0x33bc3f640bd9152)) (q (w 0x34c21b9c7d90fd6 0x1b6452589318876 0x211c64d85f30266 0x2f41b98a11108a) (w 0x142c07585990722 0x22a423f84bd009e 0x17ec3ce8704817b 0xae4382c62f034e))) (q (q (w 0x110c10d857f057a 0x2e1c18580270876 0x3ac0998d3b12ee 0x11fc25e804f0832) (w 0x2f52510c50d1152 0x2f45104a958d02 0x266c4bb8216817b 0x38c17b82ff037e)) (q (w 0x19ac089834b059a 0x1f9c42088970c8a 0x212405e85e90bce 0x128c25e8419009e) (w 0x3ac23f88a90942 0x38e5088372817b 0x212634b890f06f5 0x1a6455685f31605))))) (q (q (q (q (w 0x25de00d8af2921f 0x288600d80230435 0x2ab62f485e70c89 0x2bce363830f129d) (w 0x34dc363890f0fc5 0x21ea487c33f0fc2 0x195c33086af149a 0xc3c4f082f30d8e)) (q (w 0xcfc18081f3121e 0x11fc25e83ab0cd6 0x6dc4f3490f83d6 0xcf41778a1106ee) (w 0xabc48787eb061e 0x6c0118a21042e 0x142c07780eb105e 0xb7c45480bd093a))) (q (q (w 0xac4392490f80ba 0x12f4012874c8563 0x3ac23f88a9093e 0x243c16f874d817a) (w 0x110c33d83fa921f 0x2e1a4f0c6af0d5a 0x13c09988e9038e 0x128c20c88a9097a)) (q (w 0x23a24f3c47f0942 0x279e4f38b03838a 0x32fa5eac62d0435 0x13b45018b630a36) (w 0x1b1c420838d00c2 0x174075883b0fb2 0x172c0338d2280c3 0x1841ca84ed07e2)))) (q (q (q (w 0x127401286d90eae 0x36423f84bd009e 0x2f441d87d91152 0x1efa030c0eb121e) (w 0x63c4668177001e 0x1f341a2837d19e6 0x20bc00c8a21055e 0x1b1c030849f0a16)) (q (w 0x11fc05e883b01de 0x18602e890f01d6 0x1ca2e5c6110d5d 0x9ac10d80c38186) (w 0x19f43584cbf84c2 0x111465f832d06a2 0x1cec63c8b230886 0x257c17286b18da2))) (q (q (w 0xb92677c2cf038e 0x1c9405381c1197e 0x2c8c684835306a2 0x1d5c1ca83f10826) (w 0x3f436886eb18b6 0x11fc1678aad01ea 0x348e1a88aca9a1b 0x34c616781c10b6d)) (q (w 0x98410a81f30d61 0x34c417286b1865a 0x6a45568cef1a46 0x1d84381873b059e) (w 0x3f407a8c5b0da2 0x12f402780eb13ce 0x18603088a908fe 0x34c2677c5ff0b69))))))) (q (q (q (q (q (q (w 0x243c4224d31838e 0x13b40b5490f80c2 0x34e605480649a6f 0x34c417281a90d61) (w 0x1d84381873b1a46 0x279c07e8c5b0da2 0x243c44b82cf0266 0x22a425e804f00c2)) (q (w 0x1caa030c0eb08fe 0x1ab44f0867d0572 0x127c0f783010a1e 0x940118a21042e) (w 0x3ac05e882f0036 0x2ac423f84bd1152 0xc64356406180c2 0x98410a46b18cfa))) (q (q (w 0x2c8a487c301065a 0x34243578d3b8886 0x348c69882e5121e 0x279c07e86d10e76) (w 0x2ac403082cf0266 0x22a423f84bd009e 0x864148863280c3 0x1d4c1ca46338566)) (q (w 0x1d4e20c85130f02 0x1c923c0c7650ef5 0x17ea487c2b90566 0xadc1584d45883e) (w 0xa1403982168563 0xac636887250562 0x18ba15bc3f114e5 0x30c10c4a739a7a)))) (q (q (q (w 0x297c15882148187 0xd3415b8b2294bf 0x316c3c280fd093a 0x12843b884a2869b) (w 0xfc415b88988ee3 0x13dc18e867e9133 0x2c0e07e8b029a7b 0x2c0c23f89c10ee1)) (q (w 0x1b643c288989a8f 0x352614a86309133 0xc8432285bb0c61 0x2c8c5568d4902fe) (w 0x16ec24d8a729a93 0x26340bf83210c8a 0x1dcc5568d451a92 0x2c8c0f986d90f42))) (q (q (w 0x29ce14980a68937 0xc8432285bb0c5d 0x1074061898d02fe 0x127c5c384130836) (w 0x2ab40e081a90936 0x29cc0f98703059e 0x11fc44c8b231a12 0xac2061c6d10dd6)) (q (w 0xb9424dc26118a6 0x2c8c0f980c3042a 0x11fc1678aad1132 0x19142cd862e8187) (w 0x16ee65f832d063a 0x31e40d48443088a 0x257c172849f1646 0xb3c06181c7069a))))) (q (q (q (q (w 0x1c0c36c876108fe 0x2c0c6a386d10e76 0x30e09a813301d6 0x19121a6c67313e9) (w 0x2102375c3030642 0x1b141a64acf959e 0x2f4075882e869b 0x22a423f84bd0186)) (q (w 0x3ac24c8b8e9a8b 0x7ac51082af024e 0x8c00d821703e6 0x3514012849f0a16) (w 0x22a425e80c3017a 0x225a061c47f00c2 0x126644d8887152a 0x2ab24f3c49d13cd))) (q (q (w 0x3045e34a95859e 0xb944b88097041a 0x19fc69e83210476 0x11143bd82cf0c8a) (w 0x1b9436b88a10876 0x13c06c86d10e06 0xc844484445897a 0xb3c322867f1a7a)) (q (w 0x292c45084450ef6 0x3f462d86d70932 0x143c4f384a301b2 0x12f4027850b0a1a) (w 0x15ea222c8a908fe 0x36407e8b870826 0x13c22284a1093e 0x30c454847f097a)))) (q (q (q (w 0x15fa222c0eb00c2 0xc2c21d84430e0a 0x12f40f982b9057a 0x6c011821b042e) (w 0x3ac23f882f0002 0x111405e850f0a1a 0x184061850b0932 0x184222874c80c3)) (q (w 0x25d463c8cc280c3 0x297c39482b10ec2 0xb4c16886d90dae 0xba4175839104da) (w 0x71c4cd84a30fee 0xb4e15e81a68563 0x110c2bf84458c6a 0x1c0c62d8a4b0876))) (q (q (w 0xac407e80f50da2 0x11fc25e88a9009e 0x29c224cc1c71336 0x11bc63c807317aa) (w 0x3f40e384990af6 0xac462d876101ea 0x13c07580c300c2 0xac6454847f097a)) (q (w 0x1ce439080e115a5 0xc040d387010dea 0x18e415e862d0afe 0x85c14282630c82) (w 0x8c4218bc911f6 0x12744178b0b0036 0x18406180eb0a1a 0x30e45482b1017a)))))) (q (q (q (q (q (w 0x20ba24cc30f05dd 0x3ac061849f0722 0x11fc15880bd00c2 0x2f634183d480c3) (w 0x85a061c0471a2d 0x30c260804d0086 0xac660487e28187 0xc7a33fc41b0c6d)) (q (w 0x30f218fc763083e 0x13cc18f46e58066 0x19fc1fd431f8bde 0x1b1c441467f94fe) (w 0x1c0629785888deb 0x86237ac6c30de9 0xac43f0470580ce 0x1ce62768c008563))) (q (q (w 0x259a3a6c13301c9 0x2eb420c87530a7e 0x2ab458184a10946 0x152a3a9c47f059e) (w 0x33a2417c78f1132 0x20bc23f82cf155a 0x210e23f80f518b6 0x16dc1a8867d0645)) (q (w 0x16de16781c105c6 0x7cc68486a70b91 0x8dc0538cbe9123 0x1ddc322831d065a) (w 0x16dc17280a79122 0x151c0b983fb0826 0x6a44218d0d0a8a 0x316c23f82cf155a)))) (q (q (q (w 0x1be436587370dfe 0x3d436786e9000a 0x316c23f882e863b 0x1a945d7482f81ea) (w 0x210e183830503e6 0xb9442184bb014d 0x20bc0d481730b6e 0x13cc28982b7082a)) (q (w 0x1e14556831d093e 0x1b2c39b86ff18b6 0x1b3c37480050df2 0x2c0c030875301ea) (w 0x3ac23f82cf18ee 0x29641698636814f 0x292c24f84130836 0x1bfc053853f19fa))) (q (q (w 0x3d462d86cb0da2 0x2c0c03080eb0ea6 0x11fc1678c77155a 0x1a5c297887a814f) (w 0x1a0435c86470ce6 0x11c415e863085a7 0x71c4af8ca90c5e 0x126c4ba431d871a)) (q (w 0x166c18e4471838e 0x1dcc1fd84fd0c8a 0x2ab4238838d0f5a 0x16ea18ec47f059e) (w 0xc7421e8449088e 0x71c23f82cf0352 0x1b2c39b86ff18b6 0x13cc28941a981ea))))) (q (q (q (q (w 0x1514519431d9552 0xc7424f838d0352 0x71c23f82cf155a 0x2b8a0d4cc5b0f0a) (w 0x6a429f8cfd1496 0xb9407a8c5b0da2 0x31dc05381c711d2 0x11fc1678b03155a)) (q (w 0x28d2053c06101d6 0x7420d4c6a10c12 0x1304021804d0eaa 0x259c18ec0010882) (w 0x19642d644498002 0x20ec39c87d888e3 0x128428585390937 0x186c5ef459b88fe))) (q (q (w 0x4cc55d45b78ce6 0x236c39c87ec8b77 0x16ea37cc5391a82 0x13023a9c2d7049e) (w 0x7c10b83b505fe 0x1d4c32286d9004e 0x1d562a3847f0ef6 0x1b64013801f042d)) (q (w 0xae410d4773994e 0x1b646688027003e 0x1dec3aa87530cfa 0x1d6c3b981ed03e6) (w 0x11243b2872707f6 0x23d23aac54708fe 0xcfc3ff8af3061e 0x2ab443e82cd0d8e)))) (q (q (q (w 0x19ac37c87550fce 0x10642858bad0b36 0x17423f84a10946 0xdec14e8afc8b37) (w 0x248c187835f124a 0x110426081270d8a 0x220444b889f1942 0x225c42287eb1876)) (q (w 0x2eb428584190b36 0x166e23f84a10946 0x2ff237cc0251645 0x1d5637a87ed103a) (w 0x17418789ef06f5 0x74602381d0905f 0x744260489183e2 0x1c34367813503e2))) (q (q (w 0x22662ff81e483a3 0x1dcc3ac81f30769 0xe54389874f1122 0xfe61f983f911d6) (w 0x181c3208a990d75 0x23ae0f98ccf0b8e 0x2e1a47accbd0981 0x110418e84c101b2)) (q (w 0xfe42a5431d87e2 0x248e23f81d10f0e 0xb4c339834b107d 0x1d5442342d394c2) (w 0x16ec1a782d28eab 0x1bd401285391246 0x21ca491c0ef0eaa 0xebc653800507f2))))))))) (q (q (q (q (q (q (q (q (w 0x23d4012892303e6 0x11fc18e802508fe 0x1741ac431d804a 0x96e02e825a86b3) (w 0x1ee21fcc05d1199 0x1744be47b980ba 0xce602e833890e7 0x27ca466c05d12c1)) (q (w 0x1743ed492380ba 0x257e02e8a0e8fb7 0x258a4b0c05d1489 0x17452b496380ba) (w 0x2e02e800a92eb 0x278a4bec05d13b1 0x1744d249d980ba 0x24a602e8928934b))) (q (q (w 0x424f1c05d14d5 0x17400a401180ba 0x279e02e8ae6802b 0xa624f7c05d13dd) (w 0x174588429980ba 0x283e02e8ba493e7 0x2e8a199c05d0665 0x1746324a3380ba)) (q (w 0x240602e8900946b 0x2c72522c05d18c1 0x17413e4a5780ba 0x297e02e8bf884fb) (w 0x21f202ec05d130d 0x261e40987e716d2 0x1dec535c75f0769 0x243a55dc0030ea6)))) (q (q (q (w 0x224420482d50e1e 0x1be4448c75b18ee 0x2b8e012847f03a2 0x1dd43e6890f13ad) (w 0x16ec3a986a706a2 0x11fc41d884115c6 0x17e431849d78a8e 0x1dd4392890f0eca)) (q (w 0x7b435383510ef6 0x2b8c65385bb0ea6 0x3bc23f89d7130e 0x166c18e85470a8a) (w 0x14e41af82d28ea7 0x166c07787550dea 0x824053806b00c2 0x1d2c319835485a7))) (q (q (w 0x10543c782d50036 0xc241838cab083e 0x110425d8ca10a96 0x7cc4758ca70806) (w 0x142c2798acf05a6 0x1bd43aa831d093e 0x166c077853908fe 0x8240358061014e)) (q (w 0xc76285849a85a7 0x3843a08ad30e55 0x6a432286fb0eee 0xbfc31782b90d42) (w 0x288410b81ed0602 0x107c20a801b0046 0xc744c38763197a 0x166c07785390982))))) (q (q (q (q (w 0x151c2a2806b014e 0x82424f806105a6 0x19f410842ff88fe 0x1d6c3af87290ef2) (w 0x28841da89bf0572 0x224459142118002 0xb4c2a3821103a2 0x261c17f84bb08fe)) (q (w 0x184053859b01de 0x151c55d820900d6 0x18417f847f05a6 0x127c285849b0412) (w 0x1ac053853908fe 0x23d20e8c20900c2 0x11fc0e880250ea6 0x18403580a70b36))) (q (q (w 0x25dc65541d18412 0x8460f98ca70806 0x29c030859b03a2 0x1baa0e8c20900d6) (w 0x9465542d385aa 0xbfe104806b014e 0xbfc09a8ae30981 0x74429f80a708fe)) (q (w 0x1f6a17fc20900c2 0x1f9c443889b061e 0x150403582ff1026 0xbfe104806103a2) (w 0xc764238c7b107d 0x1d2c24dcaa10c89 0xed43ad87610ef2 0x329c2dd84c103da)))) (q (q (q (w 0xbfc001813301ba 0x14e4053847f063a 0x1840e885410a7e 0x100c65542ff8412) (w 0x7cc053806b194e 0xbfe17f8209004a 0x3fe653897701fd 0x7cc201cca91991)) (q (w 0x1eac37680ff0c67 0x143c56787650e46 0xbfc24f850b0ae6 0x14fc03580a708fe) (w 0x1840e8853b0a82 0x18cc3b942ff8412 0x1d942248a4b0f56 0x15cc2878acf0c67))) (q (q (w 0xbfc25084a30a16 0x150429f80a708fe 0x82403081d10a76 0xbfe17d864483a3) (w 0xe2c20885d91199 0x16ea375c5970cde 0x1b640f680dd0936 0x11243a580250ee6)) (q (w 0x14fc1fd8cfd0eea 0x224a06ec53b0a82 0x29c422888b0dd6 0x11fc06e820903a2) (w 0x225c10480a700c2 0x100c07f40dd83a2 0x292c3b286ef0f56 0x225c24f85730a1e)))))) (q (q (q (q (q (w 0x14fc2a0853b01ba 0x18403580a708fe 0x130206ec1d10412 0x186c57e40ff876a) (w 0x1b141af86bb06f6 0x112609c87a68807 0x13b467b8b8302d2 0x21143f58881061e)) (q (w 0x744104806b014e 0x27c206ec0dd01de 0xc3c417837f053e 0x29c108449b8d8a) (w 0x37606e820900d6 0x84635d8c750345 0x1b144f7849b0d75 0x1bae48786348937))) (q (q (w 0x1efa377c6c51465 0x143c31947538016 0x14ec25084a30ae6 0x11fc44b859b0a7e) (w 0x82403580a700c2 0x166a0e8c0dd03a2 0x1ac06e81d10a82 0x37610480a700c2)) (q (w 0x7463f08a111075 0x32822cdc33d06f5 0x313407f463398aa 0x1ca207fc0030266) (w 0xc240e18409050e 0x30c0fa84c105aa 0x1b4409a8c7703e2 0x33f43b2875d01fe)))) (q (q (q (w 0x343a07fc53f0a76 0xcf4187837b0dea 0x1dce18e88448eab 0xc2c2a28be30eaa) (w 0x13040f9834f0882 0xc0998ca70b76 0x89a3aac53908fe 0x2a440f982d31a32)) (q (w 0x100c44942278b26 0x25f2169c881113e 0x1bd419f866b131e 0x1dcc1b9830f05a6) (w 0x14e4104847f044e 0x100e3a382d38b32 0xa1c390874505a5 0xc240e184410812))) (q (q (w 0x30c0fa84c105aa 0x1b4409a8c7703e2 0x3fc3aa84030eba 0x11fc24f838d0722) (w 0x1ac03080a701ba 0xd4c66841f58412 0x30c16a83090386 0x1b4409a8c7703e2)) (q (w 0x7d42a285470ece 0xe441c680ff0eaa 0x29c030847f093e 0x30e06e820900d6) (w 0x20ec3ec87391089 0x89c071877281ff 0x14fc2a08a4b0e96 0x14e403580a708fe))))) (q (q (q (q (w 0x184061850b0b32 0x1faa071c0dd0412 0x30c28585991422 0x7d6104806b01ba) (w 0x166403580a703a1 0x38c06e80c30a16 0x11cc62e41d18412 0x162c34c86830852)) (q (w 0x246436387ff061e 0x14e40fa833f03a2 0x30c28580dd0b32 0x3fc104806b00c2) (w 0x142c29c806b014e 0x82403080e30186 0x10d467986028187 0x19ac071c1930d36))) (q (q (w 0x1c0207fc34b0d02 0x1ec20e8c6c109da 0x7d600580150022 0x25f2113c4291095) (w 0x226c409830f0d86 0x1ac3f380dd0b32 0x225c10480a71082 0x3bc4c340dd8186)) (q (w 0x142c39c42d38942 0x3742a0887d05a6 0x30c3f38841112e 0x1ac03080a70a72) (w 0x1f5a030c47f0412 0xfea035c06101d6 0x127c079838d113a 0x29e23f8b590942)))) (q (q (q (w 0xd542bb82870be1 0xc240ab874b05aa 0x14402383fb18ee 0x29c5d8838d0616) (w 0x14ec3f58131093e 0x166a023c47f0a7e 0x220418686c506be 0x1ac023889f0187)) (q (w 0x37607d8844808f 0x11c23f87eb0942 0x211c5ce87ec808f 0x100e030883085a7) (w 0x4e409e8cb30f4d 0x100c0778409995a 0x166e4628047061e 0x1b442f8c2cf18ed))) (q (q (w 0x17c462d470199fa 0xe341fd88450e73 0x14fc2cd847f093e 0x209a2cdc8c50a76) (w 0x22023a3c7f10dde 0x14e40308747139e 0x166e07780470b36 0x1d1e03083131061)) (q (w 0x11c3a3859b1189 0xcec1ac4047913e 0xdea19dc37f0702 0xb0416289f106b2) (w 0x29644b3433b8676 0x3bc603888a8b37 0x11c23f84a100d6 0x3bc603888c8e8f))))))) (q (q (q (q (q (q (w 0x37606e87ea8eab 0x1d4e00a80110ea5 0xdec1c082c506b1 0x23143a380dc8ee7) (w 0x6dc61a88088e8f 0x17cc64747758376 0x16d41b386570cba 0x19bc5eb8a2305ea)) (q (w 0x15dc19d888b03b2 0x127c1c580250b36 0x14e423f853f0a76 0x220418980ef0eea) (w 0xc4c07787750936 0x22cc64042f58a72 0xca4093813d0cae 0x25e40bc819f0342))) (q (q (w 0xb0416482c51202 0x11fc1af831306ee 0x33d412f867e8653 0xb3c2f882e518b6) (w 0xcac07a806108fe 0xca623f849f0652 0x4c004800f0f4d 0x14ec422832906cf)) (q (w 0x100c17a85390a7e 0x2202023c0470e8e 0x11c18985390dde 0xdea023c7470806) (w 0xd9c02342f586be 0x2c3a023c8c5113e 0xc7463b866b067e 0x127c26080a70df2)))) (q (q (q (w 0x3cc077847f0262 0xc34053831c8653 0x29e03583730652 0xca62f88c5b186d) (w 0x14ec462847f014e 0x29e29c80470a7e 0xd9e3358b2f05f1 0x1b0c1b387f51465)) (q (w 0x25cc41d440381de 0xc34201449b81de 0x166403585390936 0x3ec4b987e08807) (w 0x12842cc80ef0806 0x29e023847f014e 0x100e1fc890106ed 0xbbc17981d305b2))) (q (q (w 0xc3440e80ef0b37 0x3bc4b946ef918a 0x19ac19f86ee8df3 0x11c23f80a705a6) (w 0xabc31a40a780d6 0x181c1be84690ddf 0x1b4435d834519fa 0x3f407a85f106be)) (q (w 0x14e4361847f06e6 0xc343ba8a328e8f 0x2e6435d47758d86 0x199c1a2835f0d2a) (w 0x1d1c07d8775107a 0x1a04035853901de 0x11c05388c50d86 0xac607782b08e8f))))) (q (q (q (q (w 0x3bc41e8c091075 0x2f5c695477581f6 0x3bc1588775067e 0x14e423f87470942) (w 0xac6053806b008e 0xac416987550941 0x29e23f806b014e 0x316c40f890b06cd)) (q (w 0x233c1c683af07f6 0x19cc303849f1056 0x11fc1af8a810d76 0x14fc361853900c2) (w 0x2402158c0ef0a76 0xbbc17987b905b2 0xb4e335833f131e 0x24743b983351201))) (q (q (w 0xc4c36187f506cf 0xc4c16983290e8f 0x29c23f80ef0562 0x231429d853f008e) (w 0x2c00a87988563 0x11cc3aaca450653 0x3004501858d0a36 0x1dce030882709da)) (q (w 0x20121b3c6c306cd 0xc4c0778367139e 0x11fc15887730942 0x14e402386c3014e) (w 0x29fc20d862e8563 0x17c436886d919fa 0x945fe881f01ea 0x181c250849f01de)))) (q (q (q (w 0x11fc3f8835f0d76 0x14ec29c86c300c2 0xd141af823e8ee7 0x29c3b987758d86) (w 0x14bc4694773808e 0x209c3bbc667068a 0x20223bdc0611052 0xc4c1b388050eee)) (q (w 0x11c15887730ef6 0x75c3d442b1814e 0x32b417782db027a 0xcfc5c5877385e6) (w 0x18441983130cd6 0x127c1c687008eef 0x1c0607a80fd08fe 0xc4c52f81d50469))) (q (q (w 0x1f4453980c08ef7 0x49c15782c9060a 0x177c0b2877b0826 0x1ba420e80770126) (w 0x1b2c36783fb0dba 0x127c16785f118b6 0x3d41a28701111a 0x52423f80ef01fa)) (q (w 0x1844198313103a 0x1ddc423853b0a7e 0xc9c480441d918a 0x14bc4a7837b031e) (w 0xc4c40e80ef068a 0x321a193c8830dea 0x240449483310d0a 0xcfc69f82c10692)))))) (q (q (q (q (q (w 0xc9c25043318cd6 0x29c1588833083a 0x11e023806108fe 0x23f2053c681193d) (w 0x11fc39c42b18c8e 0x107604c803c864f 0x2f4a374c5db1831 0x16fc0fd470189da)) (q (w 0x1f8407d883a8e73 0x1eae1a58bbe8eef 0x13b44a18b630ea9 0x8423aac51b0a56) (w 0x25d412d867306c2 0x1ee61b18bb68423 0x1a6c04e809f0c05 0x74441347db8326))) (q (q (w 0x8463dc821083a3 0x3e40ab80b91555 0x22463f58131105f 0x2242459c909045d) (w 0x15d4279850b11b6 0x2246023853f0a1e 0x3bc41883110811 0x142c030889111b6)) (q (w 0x34443f54409808e 0x2246023850b11b6 0x68414e89cd0051 0x61404c836313d2) (w 0x75c453803d13e2 0x4f43d380090112 0xc440898cad0272 0xe2c44888db1062)))) (q (q (q (w 0x18423f84090946 0xa6023850b0a72 0x1aa0c2c47f1761 0x227430b40c38186) (w 0x1e5414580f901e6 0x1e3c317831f0946 0x152c20a84190f12 0x6142f984410ec6)) (q (w 0x11fc1a58be30d36 0xa402384f30a16 0xa4061866b0d02 0x20c443f88808187) (w 0x7443d580fe853b 0x106425180ef053a 0x14e4030847f1942 0xa402384f30a16))) (q (q (w 0x32b441340ff8186 0x2914045879883a3 0x5ec276858702ce 0x1843f8827d02ee) (w 0x313c093850b0a72 0x44c0e8887f0882 0x1104627812700c2 0x30c014804701fe)) (q (w 0x1b0446e82108053 0x3442061c7f11062 0x13cc2ba850f105e 0x3fe0c284410262) (w 0x1d8c0538419156d 0x20ec360850b068a 0x614220884501fe 0x11c279847f0fb2))))) (q (q (q (q (w 0x4f43df41d18052 0x1fc69b8111020a 0x9f608281110f7e 0x7440308747103d) (w 0x55a014c029108a 0x32c3a641d180d2 0x128c01386d10b76 0x17c4167832705d2)) (q (w 0x292c065c6fd08fe 0x13cc29f850f19fa 0x34ca14ec029008e 0x5e412d4225844a) (w 0x64c0c7809d063f 0x316c25144098672 0x32842a584190f1e 0x32c3bf441589e6))) (q (q (w 0x13cc20a82b70f0a 0xd9a20ac47f0be2 0xa7420a454b8626 0x1c02014c029008e) (w 0x13b4685429d81de 0x99c12f80c08b0f 0x1ce639c864484cf 0x1be60778c090df1)) (q (w 0xbbc32e81d90fb5 0x1d1e335834b05e6 0x3fc44186f90449 0x227c02385390fda) (w 0x44c3b940ff8052 0x211c188866b0696 0x143c5258cfd0196 0x20cc02384f30a7e)))) (q (q (q (w 0x3fc014889f00c2 0x1a6c21a80a48197 0xbbc32e81d30fb6 0x229c5af8bbf0326) (w 0x19ac188834b0226 0x227c07f80470a16 0x3fe01480611066 0x32c07f8415108d)) (q (w 0x69a014c0470052 0x15ea023c57b08de 0xdf416487b708de 0x1ac3f586c3068a) (w 0x3fe3278a128197 0xd141be86971202 0x142c3f586810d86 0x1f54035835f0196))) (q (q (w 0x2e12065c02901ae 0x15f220ac8c501de 0x1b443818047808e 0x11fc250849f004a) (w 0x298c5b7464f8292 0x234c2f982af0c8e 0x1b0c1a28c9b06fa 0xd7c327850b1062)) (q (w 0x1844548133026a 0x1052327c0290196 0xc4c20ac8a9024e 0x167c69e86448e9b) (w 0x9c3b887738db2 0x3bc47488510946 0x2114167809302ca 0x4cc09a87750446)))))))) (q (q (q (q (q (q (w 0xc4c23f88a9024e 0xa4065864f0e9a 0xb9c5ec87728197 0x1d9a327c4a305d2) (w 0x1754368883f1142 0x175623f85990722 0x1960fe80b300c9 0x1a62059c1fb12e1)) (q (w 0xa4454474d84ee 0x42c08e87b28ee7 0xa406b8be28eeb 0x88c41347898196) (w 0x88e03088a9024e 0x1b042af87550185 0x12840778cad1062 0x11fc11188a9024e))) (q (q (w 0xa4065878900c2 0x49c14e84a08187 0x30c40f883b1152 0x32c3c4806108fe) (w 0x157c10840c38052 0x1fc441886c111ba 0x1842858127195a 0x1e2411188a90226)) (q (w 0x84606180290196 0x84441d8d431089 0x32c3c480c30a16 0x193c01387708187) (w 0x35c3f0421185d2 0x2202111c0cb0052 0x184413831306ce 0x8442504755900a)))) (q (q (q (w 0x1d5411142118946 0x24041be40cb8196 0x1ee4111c92302f2 0x49c1af855f033e) (w 0x35c3ea88a90d8a 0x1d5603580cb0052 0x2dc0c9852d0021 0xdf412d89e304e6)) (q (w 0x1174491817902f6 0x24943dc819f0d76 0x1fc4362855f06be 0x18445481270e02) (w 0x32c3aa80ef0052 0x9943278cde8197 0xb9c25084a3004e 0x17c4454813311d2))) (q (q (w 0x18423f80cb059e 0xca2061c0c30052 0x35c3f640cb8022 0x1dca139c0c30052) (w 0x18441982731376 0x842194c0c3108e 0x3bc16785f10266 0x11fc4548127170a)) (q (w 0x20cc13983130052 0xa619480c300c2 0x96a061c0af019d 0x2d72108c339142a) (w 0x1e6416d88310cd6 0x49c0b2808b0102 0x207c03585411152 0x2dfa139c0ef00c2))))) (q (q (q (q (w 0x13b40b48b671706 0x1ac0778273104e 0x2de2139c061103e 0x594457808b0102) (w 0x20c4093866b0226 0x18403585411152 0x64c0ef80a48653 0x44c19e8a1105de)) (q (w 0x142c56c858708ee 0x13b45b3847f0942 0x49c5b2464f80d6 0x2d9c32785391152) (w 0x9cc194882709da 0x9ce030881f00d6 0x16ec194c28d03f5 0x242c139464f994e))) (q (q (w 0x9ce014806100d6 0x334c1bc843b07f5 0x52c07c857f1536 0xcfc2cd47018a82) (w 0x1f6447887eb0cd6 0x18407787010faa 0x25ac2a088a904e6 0x24122cdc47f0052)) (q (w 0x1d1c0e980a50cba 0x19ac177819305e6 0xc0456a4701914e 0xfac2ee87e5128a) (w 0xcf438087750106 0x35c3ec87eb11e2 0x128c250838b0a16 0x22a44b583ab0b36)))) (q (q (q (w 0x125c2b8854109de 0xa4030847f096a 0x5e4201459b84e6 0x292380c18f0807) (w 0x62c1bb84330592 0x100e20183f90e02 0xbbc0db81d303ae 0x1c060778433867a)) (q (w 0x1fac198c6c70661 0x1c0411287e10faa 0x1d1e13987018b36 0x20ec0778c090935) (w 0x8963ec8845044a 0x126e29c859b0e8e 0xc1c35283530e71 0xd3c0d14739860a))) (q (q (w 0x126c18682248e8f 0x8962cd82730a72 0x126e139830d0e01 0x89424d80d70fb1) (w 0x9cc0898432844b 0x10ce03082251216 0x273a24dc07f1975 0x9cc41d80611216)) (q (w 0x10cc0148541044a 0xe0416283f88b37 0x24044b0423f847e 0x1c0611f8343066a) (w 0x9f42cd47558d8e 0xa42a084331076 0x894030890b04e6 0x19ac4c7833084fb)))))) (w 0x242c5b88b848b37 0x9cc112827d00c2 0xee7 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(16,8412530502476195242009),(20,69276346802261),(21,846777897163235461),(23,1044953874766020741),(28,7342691439533838475398),(35,1297090025305636888),(46,1040433780048076967),(48,5839167529),(50,7305698876042572267655),(53,92369177993301),(57,885524789128048197636),(77,56631425884201),(83,9445881522747256307860),(85,122060287959175),(89,88859811156718598131875846),(92,47830433603591),(94,9372085538152712339582),(97,936844939492425864),(101,981897982156013608),(107,51682885672985),(109,69827176046639),(110,1135006072345108501),(112,155037179535383),(113,76473782561665818245431444),(115,69825297104934),(117,92364815900697),(127,1126034609769251003),(129,3099287204209620992004),(155,10256777048638680662034),(167,4649056922774018572332),(190,1126021967399051411),(191,17614299400529598587940015374877212676),(192,140750106263615),(194,47834460635161),(196,8154397711225463095432),(202,7674543675628275728520),(205,104466155225230),(212,122106193754026809466961970),(214,959350843336982537),(215,140204712960173),(216,139105066983577),(217,815235655193903188),(218,1153045214430691535),(231,10773348923201055662084),(232,144128933447737351),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,69825296998447),(250,1035947774888738918),(253,10847144907794660253702),(258,95668787273862),(259,126455112851590),(263,1108004270019068039),(264,9335043388884110295188),(265,9445881522748867125436),(270,91817744515134),(271,101716705206406),(272,47833453936665),(273,9445588745337345163419),(274,684605423315755060),(275,633901773896676371514936492241),(284,9261364524271848161428),(287,9445579743635648561305),(290,1153061709319774424),(291,1806001728584532012),(294,73752887558569537844977832),(295,4685914399718014181426),(298,43984559145005),(299,69824827482127),(300,262474118076930293647676858374),(301,102266259734690),(307,2951681734118866010120),(313,756663017353682996),(318,477433793142759476),(319,140753394712749),(321,8707709976289488437393),(327,3355828239),(332,1153022671824634001),(334,1013402835159793685),(336,105014636109975),(339,262473817321413092963657302052),(340,77380661420849021262217422),(341,125908847091925),(344,1112492474403037332),(347,191321466445903),(361,9408978989464813904020),(375,846777897163456660),(378,140754602655928),(380,9445872477612232949908),(382,218254736023556),(383,549493036112404519),(389,32040297760945562395926534),(398,9335052399378812420148),(399,95669055668379),(402,1040455223679320279),(403,1842020082055028757),(404,10847144917140509089798),(408,9335065912380409323682),(409,140749837713553),(412,139100905914530),(413,9445881484811487748258),(420,9445872477612233072813),(422,140204511650017),(428,140200551743650),(430,69825297276990),(434,382835107062530056),(435,1148557005549805730),(437,626473226744986171454265884704),(438,1153045214564884688),(439,828746454143139973),(441,83571339853848),(444,1842020078028251140),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,124804368744580),(455,382851053470777349),(468,1026937276964839556),(481,74357129229057803783684231),(483,1035945575865442438),(484,51682885648403),(486,1108007568553975958),(489,8560257638483614703761),(490,1144034165945630846),(491,9076870067985174962342),(508,12819202210),(509,1837526928123871308),(511,923326993851793540),(513,56826302698418751839305860),(514,932334193106534532),(516,9335043388883439091857),(517,986377388634980484),(518,477415099498635310),(519,119860593524899),(522,55616823390872282073849941),(526,7231862348606625349765),(528,9003002018649834406069),(535,972895730905170070),(537,815209812509499444),(546,10625820026398929330200),(548,1134991228871426180),(565,436895898266763281),(568,9261364533069216522436),(580,14351972260597132320786),(586,69825901404230),(588,846776246755074196),(589,828755250437587079),(597,990910679573102740),(601,9261364524272049627284),(616,999917878962077846),(619,9002984002601855647877),(621,123709488275664),(632,9408965508355497582782),(636,876624),(643,76775054650753708889129102),(677,1148557004543115417),(678,130307430523052),(707,1013431976714248337),(714,213861857525859),(717,9335065914579634004137),(728,66498447197157975984832644),(731,9408979015306290380975),(733,5838979091),(741,69825297104943),(744,1071984270166769830),(746,1128051425506807104669754999706565528258135753982205902854),(752,968375086297063574),(757,6936669407427777249360),(758,968366838886088852),(759,6375989296),(760,47834259169287),(765,1639370194458083372),(769,130307430383788),(770,138554371571884),(779,13503584176538181550126),(783,139654017630414),(784,139654017630382),(785,131407076245678),(786,139654017433774),(793,262472306053458110236139708460),(807,10847144930334648459270),(831,123314344747334449358217264),(839,1148557009174192318),(844,1153060608667254972),(846,139105000063189),(856,69825297096763),(861,1153061708313116862),(862,125355601207437),(869,213856219611140),(870,122058542596243),(871,216055242866692),(872,218254266122244),(873,414377898519330836),(874,1751958533056086060),(875,222652312633348),(876,224851335888900),(877,486444291267928132),(880,3252489),(881,15089616805076205092868),(882,98967322140813),(883,3318029),(884,9003051565391419875492),(885,14610316760616461090857),(887,11879170128),(889,25994192743172843956649988),(890,141304223744096),(892,139103322226709),(893,3318043),(894,3350811),(896,9445872477611427643545),(898,75319768064038),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(911,3350823),(912,1769972931565568044),(913,1751958535203831884),(914,1783483730447679532),(915,1769972933713313868),(916,1819512527466643500),(917,1842030525603495980),(922,3350833),(924,5963342888958583392888911539912710),(928,3350845),(929,572011034853392434),(931,122055858176063),(933,3350847),(934,9445872506202152607909),(936,3252549),(937,981897982156111924),(938,9335065912379603959961),(940,3187015),(942,3252551),(943,3318087),(945,3911142140323983638604),(946,1824016129241759820),(947,1783483732595425356),(948,14942268070955837972498),(949,14647120165776485146642),(950,14757800630218742456338),(952,30226281806164425760096260),(953,666591024806273076),(955,8264952076524132671509),(956,216060880781411),(957,574473396168357883242259619976),(960,32040297805993104481304652),(961,3318109),(965,3318111),(966,32039965719555534494482508),(968,3187055),(969,3219821),(971,80273342496875),(972,756685010740740136),(973,1026900988382969956),(974,3285357),(975,1643868844672458756),(977,954843394345042004),(979,138548264091780),(980,1143994578694602878),(983,963850593599782998),(984,1035908187637710950),(985,684627416702812184),(986,1008886589873487968),(991,810728206269186100),(998,16980476129),(1001,125908376821907),(1005,626473226745166383066574389393),(1012,6912925703),(1015,127008022667411),(1017,1031448024491663570),(1019,486444288650321940),(1020,486444289657053225),(1021,9445872495206566863053),(1023,1139548159779504309),(1025,4685909891720273322016),(1027,1148557009576886460),(1029,121502545199184),(1031,122609573044256),(1032,1837528577726980174),(1034,999917878962077849),(1035,9335065928322052685958),(1037,262470492332660276116754890770),(1040,55531042119757),(1050,262461424171356899304313880582),(1057,1010197459141419770583825326102),(1060,633901773675207329298376548446),(1061,77380587633871626778149068),(1062,77380587534781988810170516),(1063,4021840617514677665836),(1064,4026966036),(1065,8523227183),(1066,1035926878865449012),(1067,22542404493329),(1068,1148541614467514530),(1074,56631426015279),(1081,140749837828258),(1092,118207768854673),(1100,76473302878739515617616004),(1105,382835107532316694),(1106,114361021636741),(1107,846777897163497605),(1108,51682885672982),(1109,46733271146521),(1110,9002857884217955786900),(1111,134152566751385),(1112,1148536666665402575),(1113,70124191552760944001531954),(1114,1112492474403037348),(1115,1031445275444158597),(1116,69826370846742),(1117,1013432525396541492),(1118,51682885394454),(1119,454896551270432809),(1120,4161183766),(1121,1148557009039925461),(1123,140202162692249),(1124,60480052543529),(1125,954847243776589908),(1126,76171329691790631067287748),(1127,60480052568134),(1128,977380085454241844),(1129,1148557009576755388),(1130,51682885673030),(1131,1580821749363753036),(1132,9408979022453115945148),(1133,140204712886453),(1135,119307280056404),(1136,140754602934483),(1137,9003074083391570215081),(1138,9076843046387410722982),(1139,1040450275608510614),(1140,3557064724),(1142,572017632124526614),(1143,9003002017000365129797),(1144,101716972601368),(1145,9003002018649834406093),(1147,9445881522748867313852),(1148,999917328065044630),(1149,486444287844851717),(1151,936828446616649861),(1152,102266461036706),(1153,990910679573176468),(1155,1148555356550946997),(1157,101715093651496),(1158,139104663273524),(1159,1783483730447704105),(1160,32039854985043497118449708),(1161,1098981675520925843),(1162,968383332164452484),(1163,6936804533563641110676),(1165,1153060609606779061),(1167,47833453740057),(1168,9003024538847128756372),(1169,12685000866),(1171,9076811512942943682758),(1172,633901773675207329297907171490),(1173,84122639433780),(1174,1139529467276443796),(1175,1044953874564694152),(1176,7248404551),(1177,1040453574210543826),(1178,118761551667347),(1179,56631627382820),(1180,1044936279962443912),(1181,1153060607592603709),(1182,1013428677844189334),(1183,69825498669118),(1184,46733808001044),(1185,1153061707440652496),(1186,69825901346878),(1187,1652879341253935148),(1188,1153060609606820021),(1189,32040223973969267557703701),(1190,84122774044758),(1192,118761551667348),(1193,1013394038865428625),(1194,972878684850552965),(1195,1044961022799683748),(1196,45633759518740),(1197,9445881522749001547998),(1198,3431436709216217350150),(1199,1153024871049216145),(1201,1139514621721690274),(1202,4026966052),(1204,69825901404201),(1205,572010484829143110),(1206,16980336855),(1207,76473561146694288360972484),(1208,4161183782),(1209,139103523578004),(1211,22542538678277),(1212,1148555905367113890),(1213,572010484829044761),(1215,53332622442513),(1216,140750106255527),(1217,122058542899350),(1218,184665178586136593),(1220,120958897053836),(1221,46732801245209),(1222,56628137549862),(1223,1098981675520925859),(1224,9261364506677514371220),(1225,1126021967399051474),(1226,140202498285778),(1227,9002839869819446468756),(1228,382835108740366361),(1229,7181475876),(1230,9335097462319832473764),(1231,69825297104947),(1232,104465954111549),(1233,572010485164728400),(1234,9445872480910767833233),(1235,75319768064036),(1236,22542136057863),(1237,9445881522749001547966),(1238,3557081110),(1239,75318694191126),(1240,8560320698775009263749),(1241,238708374114467845),(1242,120958896734355),(1243,936845491127328910),(1244,73753219726077949579468996),(1246,9371909852130196578344),(1248,55528894308372),(1249,120960977436820),(1250,441403896880578610),(1251,122055791108238),(1252,81919790981202),(1253,38085074455495893823635532),(1256,32947139749155317058322478),(1257,27491079413798),(1258,123709823836368),(1260,9445881487010712273041),(1261,60480052420678),(1262,495452589698629654),(1263,9076798001593969074199),(1264,123315119551120140694773822),(1265,102266460979345),(1266,1747442840008957956),(1267,981896880765149317),(1269,69827176489054),(1270,69826371084375),(1272,103915996954786),(1273,8043748802220791185540),(1274,1153061709118619873),(1275,60480052568102),(1276,32038674249289997230465028),(1277,631423777755100336306609701014),(1278,73752444818694071368491141),(1279,67627347927110),(1280,1153045214430691533),(1281,1153060607929024717),(1282,9445872513900344737901),(1283,1153045214162247888),(1284,118759605084293),(1285,53332488167441),(1286,846777897163456665),(1287,7010609527006506008721),(1288,1026941673467609241),(1289,1126004373065261234),(1291,1035944471051493460),(1292,139104999973045),(1293,9076843046387410083975),(1294,7969952814327443906713),(1295,1022420481855627428),(1296,26391030702085),(1298,8781690634858913120422),(1299,9408852906269715513494),(1300,1143993478645424169),(1301,114361021636743),(1302,109407715909714),(1303,69826236964912),(1304,990895283188695173),(1306,633901773896676362166604251298),(1307,626471412470813050467133530206),(1308,684626311486185496),(1309,1071978770998018193),(1310,138548129177641),(1311,954842291477291049),(1312,792725353370058887),(1313,1026899886588960809),(1314,123709689569415),(1315,9335065929974743187604),(1316,32039670540121858879045636),(1317,15053020599040051159118),(1318,9076838540037124833391),(1319,73752444949314401467441285),(1320,810742502202318997),(1321,9261364533069014925476),(1322,77380587570812985120686244),(1323,76473561164703735578198178),(1324,53332018831392),(1325,56826302738913760392159300),(1326,9076766467046702309459),(1328,9445881522749001416894),(1330,9445872510600803426485),(1331,9445872510600199241915),(1332,91812442480676),(1333,1824013929413140486),(1334,56631425687559),(1335,382828510462550021),(1336,59380540940324),(1338,876592),(1339,262473817100029646078455365636),(1340,69826371133531),(1341,67627347927078),(1342,463924644199129120),(1343,1837526928593731665),(1344,1148557009710989502),(1345,53332421550148),(1346,123315119569141137683497041),(1347,1459212464192790532),(1348,5132053813379933015035347532415121),(1349,138553432137854),(1350,60479918178381),(1351,9261373529272213880982),(1353,104466222612529),(1354,7181320245),(1355,42540427936266684414502681602747048084),(1356,12818202662),(1357,572010485097603104),(1358,968371786755506323),(1359,14429888659),(1361,17114833111),(1362,59380540940356),(1363,1153060608130326709),(1364,55531578957860),(1365,2150165702038093121361511979204612),(1366,7181320242),(1367,9445872497403442266260),(1368,8523702366),(1369,140754603065566),(1370,69826371149918),(1372,77380587633871627382005948),(1374,4160954387),(1375,1139531666433941652),(1376,1139529467276443853),(1377,3911128627875431432268),(1378,3911137636723953614924),(1379,1139548160517644476),(1380,56631426072617),(1381,69825297104955),(1382,53332488609824),(1383,120954735648820),(1384,626471412470813050467133407312),(1386,69825901346854),(1387,1148555360443678942),(1389,27490542338055),(1390,932341889620869256),(1391,140754602655920),(1392,15905701968),(1394,16443154516),(1396,9335151479123860553876),(1397,10847144907794660253719),(1398,572024229395554336),(1399,4501496501875354517541),(1400,108312969494662),(1402,1026940575633997924),(1403,454889953395154949),(1404,127008023158934),(1405,225202523840102409),(1406,12685058222),(1407,972895730300797023),(1408,972895730300346391),(1409,46732801286149),(1410,1067478470777864340),(1411,972895723387936791),(1412,33539064479766),(1414,69826370846779),(1417,1472735358306861132),(1418,981902380337037398),(1419,9408947493957323702462),(1420,91811972677640),(1421,50583642480708),(1423,56631627472937),(1424,127008492937429),(1425,3763487110841554223108),(1426,936845489248256133),(1427,14942434715138039472204),(1428,14610393321811267543116),(1429,110621361560689984376537134),(1430,609136625549340423124380074134),(1432,7859209291242790887558),(1433,1040453574210543766),(1434,1108004270019068111),(1435,8560262142083242008711),(1436,74357498236005667501834374),(1437,73752444949314404689027219),(1438,972890232742617221),(1439,314468810091802617045861326854),(1440,69823657410009289765077124),(1441,990904630581035153),(1442,792713258406576263),(1443,572024229798355023),(1444,139654017458350),(1445,1044943978355105801),(1446,1468220762757849127),(1447,7933050320628762165380),(1448,56628204453895),(1449,2150190451166439119284305637031940),(1450,56631426162767),(1451,1148538315999994054),(1452,454914145603756037),(1453,68010194880076613185478804),(1456,1153045214564909263),(1457,140752589619407),(1459,972878686729740421),(1461,9335065929974743072916),(1462,609136323133309965396133789758),(1465,59380137852945),(1466,7785255666367503343748),(1467,60478508638253),(1469,972878684850552967),(1470,972878684850626695),(1472,1076457629264707728),(1476,262460819450183666109136388100),(1478,76473782561666368001245357),(1480,9003002020299101733012),(1481,756688860038086696),(1482,815243901531111464),(1483,17114833109),(1485,51682885648409),(1486,414377900465627161),(1487,69825297277007),(1488,9445872501804106219668),(1491,56631627259945),(1492,382819713698390024),(1493,216195324652494865),(1496,47834259308569),(1497,9003002018649834406021),(1498,67076786634805),(1500,120960776315013),(1501,1153060609606975708),(1502,1148545463832297679),(1504,1040449725516685462),(1505,53881573187643),(1506,1071984270166999255),(1509,8523368657784919343254),(1510,1031443076219551892),(1511,70126147096801536703266948),(1512,140754468831452),(1513,972870438513459348),(1516,454892702778163205),(1517,77078356084380279527243938),(1518,1153061708312993982),(1519,9408979023553500029150),(1520,314468810091802612647814750252),(1522,8117540273316076634245),(1523,9076798002144061571207),(1524,130307430326444),(1525,628947897455209185317934907527),(1526,9076798001593970114695),(1527,477415099498610732),(1528,139102651064525),(1529,53332622385169),(1530,11207688214),(1531,1139529467276443801),(1533,972861642219094151),(1535,118761685901447),(1536,1139534415682830552),(1537,15101255815),(1538,1013431976714764493),(1540,1139536614907429012),(1541,1153061707440685264),(1542,7382630445),(1543,184665178586120209),(1544,1031445275242569881),(1545,9003002018649833898131),(1546,1787946645930016772),(1547,56628204609558),(1549,1013430876934635727),(1550,1153060606586691772),(1551,7969930297429825101957),(1552,139102651064468),(1553,972878686729740438),(1554,8228220748206714683528),(1555,70126220762165797121491079),(1556,572008835561693263),(1557,9076798003793396162710),(1558,1108005919353659542),(1559,972878684850667655),(1560,9335065929974743187652),(1561,7859141737249454194841),(1564,1013411082570768534),(1567,9224227824150620029075),(1568,1153061709319823535),(1569,51682885287958),(1570,981901280825409620),(1571,1153045214430691473),(1572,954847243642388564),(1573,139654017433777),(1576,130857387729111),(1577,4094124070),(1578,38387305887874955239481388),(1579,1841994790200295428),(1580,139103590605013),(1582,981897982155882520),(1583,1148557008301613246),(1585,51682885484569),(1587,972861642084778119),(1588,959367887042322580),(1589,828746454143238289),(1590,418881499220639797),(1591,999903582089232519),(1592,30829305680793252013326340),(1593,1837537925454880826),(1594,16040902799),(1595,47834259144711),(1596,1468229559052197894),(1598,9999654948),(1599,9039706321523815121043),(1601,9335097462319832539309),(1602,633901773896676366565523292332),(1604,9076798001593970114583),(1605,69521499525860762724376672),(1606,140750240579633),(1608,125908511531156),(1609,1031445275242807444),(1610,73753035317191154398240964),(1611,92919001432212),(1612,47830433693704),(1613,140204713017564),(1614,423386199231766547),(1617,121502545084448),(1618,55531914502212),(1619,5838782483),(1623,7969961814929628668051),(1624,51682885287961),(1626,8523726907),(1627,8301994201055266766984),(1628,1013431976714739920),(1632,53332421533776),(1633,5369094183),(1634,1153061707440685263),(1635,2150175606465544531533988270293036),(1636,4058734105662231003212),(1637,14757823148216879308818),(1638,67076786634771),(1639,60480052314153),(1641,53332622811168),(1642,32038674249289996760563716),(1643,8412679160296561352741),(1644,122058542735495),(1645,831924723608170158328480210953),(1646,1475820599486753849348),(1648,572017631654699070),(1649,1008926177124515936),(1650,32039854985043494433767428),(1651,1139532215585275928),(1653,60480052051990),(1654,60480052076566),(1655,76473561133181838197891236),(1656,77380661434355422500454590),(1657,130306893258900),(1658,247606143699950350403966746630),(1659,118759403757701),(1660,968358042591723665),(1661,77078245480481431733387414),(1663,990909029164458132),(1664,120960574496901),(1665,1022421581635739802),(1666,47832916967449),(1667,47832916992025),(1668,56629010014249),(1673,184661330094096391),(1674,1139548161054703836),(1677,572018181947047958),(1678,972894629849669782),(1679,626471413061253009550160543838),(1680,1819512526996881452),(1681,8523595835),(1682,56628070391816),(1683,9999712309),(1684,60479649480721),(1686,1071984270166507591),(1687,4501505510174121058354),(1688,2576128480483470568411442668683268),(1690,6612379995671306050116424070217734),(1692,7305658333200229924999),(1693,4095636590559383044100),(1695,1139534413132374192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1431b85f314ad 0xfa43bd8461055e 0x19441e86670bbe 0xe2c1d581330baa) (w 0x128c4b5803f00fe 0x4441a281050f7e 0x142c287850d024e 0x11fc41d84151152)) (q (w 0x8943fa80611216 0x3bc422802904e6 0x1d54219827d0ee6 0x242c21987f5108a) (w 0x8960308273044a 0x1c72139c4ed17f5 0x1b6213ec1fb14d6 0x1aaa20ac0f301f2))) (q (q (w 0x3bc0b244338c22 0x154c2ae8c5c8bab 0x1dd62ef83e88ee7 0xed23bdc265039d) (w 0x1a943af86450b7e 0x1ce418383050e3a 0x33921dac5470976 0x128c1748419004e)) (q (w 0x49c099829d0e73 0x15142a383b50982 0x11fc2f882cf00c2 0x128a3c4c2250052) (w 0xd4c4f0429d853a 0x99436c86d10e4a 0xba43cac6b1004e 0x1eae24e841918da)))) (q (q (q (w 0x22a40938133053a 0x17c4167878911aa 0xa76112802908fe 0x1ce23c4cc0912e5) (w 0x130409987eb0df2 0x15142a383b5030a 0xb3c01480610a72 0x1ee6112847f0be2)) (q (w 0x1d8c37c84110ee5 0x1e1469a82b70fd6 0xb3c25183270ec2 0x23542b8847f0be2) (w 0x235445481330f56 0xb3c14e87b901ae 0x894014847f0be2 0xc4c2ea8738853b))) (q (q (w 0x1f8409381330126 0x151c1da81850982 0xb3c03085410a8a 0x894014847f0be2) (w 0x10643ca4185853a 0xb3c25182e905ce 0x9ac13080c0856f 0x9ac13382e484d7)) (q (w 0xd442bf8725034e 0x278421d825706a6 0x2354167850f1496 0x325c3bb41a78e06) (w 0x1b2c36e8077034e 0x3bc07e83270da2 0x22a40938133056e 0xa740c280d711aa))))) (q (q (q (q (w 0x11fc2f882df00c2 0x18ba0c2c2250052 0x1be43f542578352 0x13040938c970fc2) (w 0x18429c8541076a 0x3bc5ce8029059e 0x11fc0c284a10be2 0x10d462e4267844a)) (q (w 0xd142ae85530326 0x1fac37c852f0f9a 0x9ae0778c970fc2 0xe541fd85930e85) (w 0x15ec21d841318f2 0x22a4093826b053b 0x1d5c3b0826711aa 0x127c25080fd064e))) (q (q (w 0x17c41678185173a 0x616112802908fe 0x142c2768c011061 0x1504413853900d6) (w 0x99e0c280610052 0xe34209841b04ad 0x3f419386d707f6 0x99c24f84a101ea)) (q (w 0x17c416785450a8e 0x95e112802908fe 0x13b41398be50f31 0x69c0c7882702ee) (w 0x1b744188077068a 0x3f419386d10d96 0x17c428582b701de 0x49c46a80eb08fe)))) (q (q (q (w 0xa412b88a90266 0x6140358061044a 0x2f9467985b080ef 0x1f34363852f1406) (w 0x3ae1a284ed12a6 0x20c4075829d104d 0x3f419387570ec2 0x1dc24f84a101de)) (q (w 0x95c46a88a9024e 0xb3c030818500d6 0x894014847f0be2 0xc3419888968053) (w 0x204c354854110fa 0xa441685e50bd2 0x1ae014884100c2 0x225c28589c905a5))) (q (q (w 0x184416847f159e 0xa4035889b1082 0x1844168841061a 0x11fc5da40618052) (w 0x18401485e70bd2 0x18663a81a08053 0x100a035c055028d 0x1de19e88a7122e)) (q (w 0x3ae12d8979120d 0xbca0a3c06d0da1 0xb6c085817718fe 0x69e30489fe830b) (w 0x96a112c34b1419 0x177461342578bfe 0x1a4c214858e84cf 0xa7c2e8426b9096)))))) (q (q (q (q (q (w 0x3960ba80e484e7 0x99a0bac25f0c61 0x7dc2e242678106 0x10fc318429d8c1a) (w 0x11463842b78c6e 0x18643398bde85a7 0xcc60ec88b4864f 0x1d4a1dac3bb0021)) (q (w 0xfe2201c51b0a56 0xb842d344358bfe 0x10fe09e844885c3 0x128a224c6070ba1) (w 0xa340a7447f8b3e 0x175668385b1860e 0x22aa1b0c3611305 0x88c0d046dd8656))) (q (q (w 0x6360bd818c8447 0x112237cc1f919a9 0x9c25144498756 0x34a381c2e90ee2) (w 0x14dc5d047398162 0x1dce16089288e87 0x17f41cc84710d25 0x9945f744718cce)) (q (w 0x88a3d5c3190f2b 0xd141be8c750582 0xd7c54086730d76 0x1ee619588d88447) (w 0x1282417c3f906f5 0x714698487f8a1e 0x227614d89289123 0x234a0d7c1af06b1)))) (q (q (q (w 0x116c53048a1868a 0xfe235bc6810d6e 0x22a669f837b0692 0x303a462c1a51309) (w 0x1cac42148d5834a 0xbac49d87f691b3 0x23ae23a83e891bb 0x79247ac89105d1)) (q (w 0x22c1b7427784ee 0x23f6040816486df 0x199c2d688990b65 0xe840f185b29133) (w 0x241e02f85d2920b 0x1a3a380c3130e01 0x24c49c468f8c36 0x1742484c7d50626))) (q (q (w 0x260413949178772 0xd0c1ac868e84e7 0x1dcc1be43598672 0x262c3bd88aa8d1f) (w 0x35e2a080d68ee7 0x1a6a3bdc39912dd 0x112248cc6830a46 0x11d4067444983d6)) (q (w 0x249631189aa923b 0x95a232c4650afd 0x14dc34942578d0a 0x224417249398bfa) (w 0x162450188ba9277 0x2e82201cb630806 0x310419c48bb8656 0x95c34c494f9742))))) (q (q (q (q (w 0x249212bc3390d2e 0x89c34949258d6e 0x17fc3a6899c844f 0x11e404f84368e9b) (w 0x25862fe83990a6e 0xc924b3c1151891 0x10644ae432589c2 0x25be3378a6492bb)) (q (w 0x24124b9c6c513e9 0x199c49c49058cde 0x25d633b8b2c9273 0xcea075c9f101d5) (w 0xc342cd433b861a 0x95e33382568b37 0x274203bc30d00ed 0x1b0c11149798bc6))) (q (q (w 0x25f60fb898c8447 0x193a111c22317b5 0x10f461440038006 0xa9e4cd82a68c9f) (w 0x244e335834b1225 0x12c42d5827b17d1 0xbcc32e869b0cc6 0x484177866b0a6a)) (q (w 0x25bc55345ab8696 0x166e19f859a92df 0x8fa3aac3130ea9 0x29d433f423f8626) (w 0x29842db8a348cff 0x1a0c28d826a8b6f 0x183c3048b229307 0x261e1368630930b)))) (q (q (q (w 0x263623b84730015 0x28ea4cdcab911ed 0x185a4ddc56d0c32 0x5ec0cf4947928e) (w 0x27260e282e8937f 0x2a224e6c55b16c1 0xcdc12649cf8696 0x2c448e424d8cd6)) (q (w 0x24763048cce866f 0x1aba4e8c60314ad 0x15044b580e70892 0x146c2a9858893af) (w 0x27a62398c1a93c3 0x96a4f7c3c10709 0x258e335896314ce 0x27d632c864b0d2d))) (q (q (w 0x212a46ec1c711b9 0xdc5b549ff8d06 0xe744ab84e71132 0x32a506c5970bb2) (w 0x24b250ac51f0a62 0xc72496c10d091e 0x2f4218ec5390a82 0xd644694a238a6a)) (q (w 0x226401b8a309467 0x14d42ec839d12ae 0xb0c49440378b2e 0x1b6453f4a5786fa) (w 0x118c591896b090a 0x297e2a08ab10afe 0x23b2530c9e301a1 0x29962618a63930a))))))) (q (q (q (q (q (q (w 0x211c25f84870a82 0x189c68f4a67863a 0x14c462e4a6b8be6 0xa5436a4a738a3e) (w 0xcb44cf8d1f0e6e 0xba42f985f70d62 0xbae0e387f705d6 0x64a3fbc4e7188d)) (q (w 0x68a4cfc099023e 0x14ac6224a898162 0x17644ab4a918a36 0x11440694aa18b2e) (w 0x16d2553c0b10346 0x2ade33485fd0746 0x100a55ccaa110f1 0x22741c04abb89ce))) (q (q (w 0x76c4d8489d86f6 0x6f451a4acf8b2e 0x7c2d34ad38cb2 0x1b042af85b68b4f) (w 0x8822dbc6810ce6 0x4c445c86071a5a 0x31c256cc13117ea 0x2ab43904ae3890e)) (q (w 0x7ec6388717090e 0x7405c82650632 0xc1c64c8851051a 0x4c416788e91a0e) (w 0x2aee3638aba95cf 0x310c224c44911d9 0x20ec18e8af392f6 0x20dc09885b91576)))) (q (q (q (w 0x82457385dd0052 0xd7c35b4b0b8b72 0x28cc28f85310ea6 0x2c2c42386c30ce6) (w 0x2b9c41b87f5121a 0x2c2e2dc80290412 0xb3c4748afb15cd 0x299c41d4afb8262)) (q (w 0x4c405c869f1576 0x326457d8029106e 0xd644ec4a678b72 0x1ef453388470d86) (w 0x207c3fa807100de 0x2c2c18a8c9915f6 0x4344da49d98b72 0x12fc1a98ae294cf))) (q (q (w 0x2aee0988c631886 0x2b8e2a0813115e5 0xd4425f848711e9 0xb3c18381f10a82) (w 0x23d663185411562 0x1f5c4e08aa10fc5 0x1f8c5ec8c7095e7 0x1aac2ff804d0522)) (q (w 0xfe44b883050b76 0x19e4104868f069e 0x227434b8699062a 0xb3c3ea88510656) (w 0x1f6401487dd0cd2 0x2bee5018c5c8d1f 0x2c2e3638b6313c2 0x149c519868f0fd9))))) (q (q (q (q (w 0x19a43ea85b90d8e 0x1a3e4ec80290fba 0xee402e860118b9 0x1aa430385cd0b9e) (w 0x194433c86850d06 0x177434b869913ea 0xa43ee86690a6a 0x1f7457987e10a82)) (q (w 0xcac47481bf0052 0x27643ec868f10a2 0x28cc35b8a7280bb 0x1fb43398a7386be) (w 0x1f7433487d500ba 0x275a02ec9d90052 0x130a1aec54106ba 0x4d418389d780a2))) (q (q (w 0x1b5c38c800295e7 0xd741a987290e4a 0x2bcc4e087d70bba 0x1ac455087e317b2) (w 0x17436187ed0a82 0x23a40df885104ca 0x1f9c2dc868f0fc2 0x1f6416780290fba)) (q (w 0x1fec62e400393b2 0x149c4f081b50b1e 0x149c32d87f280bb 0x4400a83828d1f) (w 0xe8e1d383a3081e 0x1a3e34b868f1741 0x3dc097814b14bd 0x12344c9412f81e2)))) (q (q (q (w 0x1ed24c9c5350d06 0x19a42588a67073e 0x1e2442e83450a6a 0x11f44bd84c30a72) (w 0x31c401f85f100a2 0x4c418380290412 0x1e266838353059e 0x5fe0e381c102fd)) (q (w 0x1f124ecc6c706f5 0x86c0bc8071141e 0x224429a82af031e 0x21f4402837703e2) (w 0x27664ec882710ba 0x25ec4768af31a75 0xc541a289d90a82 0xc1c1a783510f12))) (q (q (w 0x4c407780291a0e 0x276607880f7059e 0x14d41a286c70d1d 0xd14363889c8d1f) (w 0x297e1618408913b 0x16e44ec4b0f86ee 0x275c55d49d98006 0x1a3a4ebc1311886)) (q (w 0xa4486883701de 0x20ec2ee8ae29577 0x149c44e4abb9576 0x14d4587489d8fea) (w 0x1ef41a78b0f868a 0x3bc18e88c518c6 0x1fd401488370262 0xc7444e883a863b)))))) (q (q (q (q (q (w 0x243455d8315103e 0x16e401489d9106e 0x26dc1fc431d8006 0xb3c0bf489d86d2) (w 0x2e5c347888282ff 0x5f400a468f8cd2 0xc74077868e93b3 0x199c4a7468f8006)) (q (w 0x2174360852f0b6e 0xa434787fd10d2 0x16de001831d01de 0x1ea423e839f0961) (w 0x1f422f8c03f0be2 0x8244628315161e 0x19a453385f118e2 0xd3c1a28535103a))) (q (q (w 0x4c41678307051a 0xc7407785b91a0e 0x16dc00180f101ee 0x14e454045f1972e) (w 0x1b0c199468f95e6 0x82446283150f82 0xd3c146868f18e2 0x4c41678d07060e)) (q (w 0x17c43fe88690ce6 0x3dc18e85b90052 0x16de2db800301e2 0x1d4a2f8c43b1555) (w 0x2e5c41b468f8a62 0x16dc18e88470052 0x16de28f868e863b 0x1a3e35389790c61)))) (q (q (q (w 0x15144a7c485097d 0xe5c4f480109577 0x205c2568b6b091a 0x1f5400180ef09ce) (w 0x1f743f085270cd2 0x402587c029063a 0xf22080c6cb0dda 0x49c03243c9890e)) (q (w 0x181c13c88ed0422 0x80404185d1045e 0x5e40c985dd1202 0x1961e08345031e) (w 0x2c1447d86291a3d 0x1f5c01b8a210fc6 0x40400c87b300ca 0x3bc29a834514ce))) (q (q (w 0x1f7433487d50006 0x2bcc1e4831d0052 0x1fb45878541059e 0x25c201bc31d0fb2) (w 0x29ca032c35303da 0x1f7433487d50d86 0xdc18e86730052 0x34e247dc1150ddb)) (q (w 0x4643da45078a0e 0x2a406749018212 0x21340da83a294e7 0x12345b585270d8e) (w 0x1bb447d84e9148e 0x1094229801091f7 0x210c146872a884b 0x4cc65385bb0792))))) (q (q (q (q (w 0xb3c4e08891090e 0x210e474885104ca 0x210c09ac13515b5 0x1b5c0d44843859e) (w 0xc142dd81f10972 0xd446298b0d0d62 0x23a44e081c51086 0x12e40d44843859e)) (q (w 0x19f458683050d5a 0x4d444886d706a2 0xa446f44b9859e 0x21449687b4948f) (w 0xb8c10d82bd0f8a 0x2f4c413887d1086 0x2ae2042c16700ce 0x21417288bf037e))) (q (q (w 0x4541678bd3104e 0x14d46804085948e 0x21604281390f6a 0x2fea171c3130935) (w 0x454042813d11be 0xa447d883b1106 0x3bc47740858dda 0x22ee07788ba8f6b)) (q (w 0x157405a81610345 0xfe44178c45036a 0x33cc2fe825702f6 0x14bc34c88bb031e) (w 0x1c04411884301de 0x20dc3fe88630656 0x1d5205ac0290d8e 0x23620b0c0290ffa)))) (q (q (q (w 0x4cc2dd83c906a2 0x8c0e084b9090e 0x19442888bf05ca 0x208c43180b5059e) (w 0x20dc376885d02c2 0xa404288690052 0x45429a8ba0816b 0x58616788be8267)) (q (w 0x19a428f848d0951 0x1c061678c168973 0x1ed43fc47558262 0x22ee09888c48f6b) (w 0xbe246cc96f108d 0x28d217cc30f0236 0x2eea477c68106c6 0x12a247dc6690a6a))) (q (q (w 0x29442584a358cb6 0x46c4564a478b6a 0x294627381b4915b 0x2f7255cc4eb1581) (w 0xc341984ac18c0e 0xe0c2544331867e 0x4243fd840f0022 0x163c4c1865b0232)) (q (w 0x19a4274826b109a 0x2f4425426b8a4e 0x1fee27481b4817b 0x250a4c1c52714a1) (w 0x19a4340822709d2 0x11cc2c249438a4e 0x149c3fd826a8b0b 0x1c16157870484d7)))))))) (q (q (q (q (q (q (q (w 0x443fdc40f070d 0x24b445b865b1272 0x22de29383a31862 0x2882193c55b064d) (w 0xf24206c101081a 0x4d42a080650d62 0x123c5ba492d859e 0x13ac68084ad02ce)) (q (w 0x4f409c83829273 0x340427589390956 0x29c410589f69273 0x2b6e08a893894a3) (w 0x24e608a85351271 0x24ea523c39d148d 0xb3c09a83c906a2 0x4d456588909277))) (q (q (w 0xb3c1e4893b05ca 0xabc069493b9562 0x28bc3048a509597 0x180c13a8ade94a3) (w 0x23dc4698431161f 0x25bc01b4b118cd2 0x19e44f5882b0266 0x26f441986690d2e)) (q (w 0x4ce29a84b51622 0x1ed633487b511b9 0x22342f9865b11b2 0x19a446986990d2e) (w 0x221246cc1330a6a 0xc42a87b513d6 0x12c425480ef02c6 0x212413f8603183a)))) (q (q (q (w 0x150435686a9069e 0x19e432d86990be6 0x4cc4b786690d2e 0x180a001c34511b2) (w 0x14d4001413384fe 0x11f451683e68007 0x58e55c84eb011e 0x84a46cc1150961)) (q (w 0x329c0804a2d8cd2 0xb3c09a875503e6 0x4060f9885112ee 0x2b7c1578ac10c61) (w 0x23dc46985f3142a 0x19a43f88833035e 0x28b61a28a2c91ef 0x2b065148b730fa1))) (q (q (w 0x17cc2ff83f914ae 0x19a429a881d0d32 0xc1a288f7145a 0x13ac04783ee91ef) (w 0x22b42758a1c945b 0x196c1ce88d8943b 0x24b442148d98d2e 0x210e2a08ab11276)) (q (w 0x295a46cc66911b1 0x24b633487c9101a 0x2364496896f0dd9 0x19e44f586ad069e) (w 0x15f44bf850b0d2e 0x23dc2a080030cd2 0xaf431b48d9868a 0x1a5a49dc46f125b))))) (q (q (q (q (w 0x25aa51ac669146a 0x6241d58bcd08fa 0x62604780b107ce 0x15ec230846f0f76) (w 0x13ac51a850b142a 0xa44218541073a 0xe7451a48438292 0xa4424830f11a2)) (q (w 0xe740c448498cd2 0xbe446887530f7a 0x1184298851f0052 0x1504285857b08de) (w 0x6ec45687f48313 0x19a442188490312 0x295c3e441898a82 0x1f94406834f034a))) (q (q (w 0x1a5c33c89eb0d5a 0x1a7c33480370a6a 0x7cc56a42f98a82 0x6244b782f89087) (w 0x23641a288f70006 0x6264c787f48007 0x1e641f383bb0195 0x340404781630972)) (q (w 0x11841ce84eb0fa6 0xbe62be857f0a16 0x2252424c4eb1799 0x22b618e88470eaa) (w 0x1a4c32c865b148d 0x23463348a2f0be6 0xd1433482131105 0x346c65842138006)))) (q (q (q (w 0x1aac157818091b3 0x21443d860911a2 0x1a6434b85ff0cf2 0x1a7c1a280030cd2) (w 0x182467641818426 0x1ed40c088788427 0x23ec2f9883b0cb6 0x209c29a8a2312de)) (q (w 0x151434740038006 0x1a3e1ba816c8303 0x45458281b1158d 0x23b20d8c3450a6a) (w 0x2b1a3dac6090262 0x64c58286bd1322 0x20ac37688d18242 0xd140d887d70f6a))) (q (q (w 0x1b0c41989bd0a6a 0x15c40018669096a 0x14d43f88ada91ef 0x28ac3cc498f8cd2) (w 0x12145cd4991914a 0x28ae23c89e69447 0x34a523caa91585 0x2b6e5be80a906ea)) (q (w 0x223203cc07902c9 0x2c145634b118d86 0xb0c4e84ac78a6a 0x29cc069809f013a) (w 0x267c3d4807d0152 0x15ec3e8846114ce 0x14d440e86691416 0xeb446749d1868a)))))) (q (q (q (q (q (w 0x4844e74b1d8c16 0x2c7444a86ed139f 0x118c2bf81a50fa2 0x2cb629a87ed0cd2) (w 0x71c56089cf108d 0xa45618a470bea 0x288c29a889b0cd2 0x6c43f689d1165a)) (q (w 0x15c400186c311ee 0x200e401857e939f 0xd1429a866911a1 0x182451b8a5091a3) (w 0xd1446880370fca 0x274636186690a6a 0xbac3fc80f7150d 0xd145358a51107e))) (q (q (w 0x19a401480370a6a 0x15ec3a788d11562 0x1b0c0148ac30e46 0x6c44e789d11562) (w 0x1d3e2b8800311ee 0xae433e86d50ef9 0x18d435485150566 0x1d3c231860f0af6)) (q (w 0x273c55888f70052 0xd1409782ea8a2b 0x19a401b88550a6a 0x121425f89ed1562) (w 0x1b0c468867b13d6 0x23dc0d889cf13a2 0x2612097c5710006 0x25ac25f804f0256)))) (q (q (q (w 0x10640e485a30c7e 0x17d42bd862f148e 0x4bc28a83f108d2 0xa44e78ab113a2) (w 0x15c400188f70362 0x20f43aa88848257 0x1f8c36188d1006e 0xc47b81b10256)) (q (w 0x2e9c44a412b8ae2 0x1b0c4688037108e 0x4ac47b81b10a82 0x150458885710006) (w 0x4ae2b880030256 0x1302097cab11135 0xbae1bc86d9090e 0x22621bcc5411005))) (q (q (w 0x13061ce8c111a02 0xbe42428b9b0fad 0x15f42bf87bb0f1a 0x4ac014880312fe) (w 0x1b0c4de8833105a 0x334c2b88003096a 0xc25a86c3137a 0xc0447642f98ae2)) (q (w 0x1ea41da83e68a2b 0x1f4c04781630972 0x1f441ce84eb1a02 0x4643478b2482c7) (w 0xf9c3d483c708b2 0x13ac3e9808f15b6 0xed636187d1073a 0x1f442ec839d1459))))) (q (q (q (q (w 0x226a1dac6c3076a 0x1b0c0b1468f8d86 0x1b0c09887ec82c7 0x121425f81630e9f) (w 0x1a3c231846f0f1a 0x58e230850b0052 0x13ac3bec1150955 0xfa247bc39d0ff3)) (q (w 0x2a842ec81bf134e 0x4c43f249a7873a 0x27ac31588f7134e 0x27b425e84bf0756) (w 0x200c3c684850cf6 0x142c23081631562 0xbe4014857d0afe 0x58e2b880030256))) (q (q (w 0x1604230846f0769 0x14fc01484b51586 0xed62a0868f0a76 0x1f40778a5f01a5) (w 0xf543d481530162 0x11844b0899f0e9e 0x2b0c50585810fa2 0x14d41a2899314ce)) (q (w 0xa436187ed103a 0x14ec29f85410a72 0x58c2a0868f076a 0x58e09585710006) (w 0xf543d483bb1475 0xd144c989e714ce 0x150429c86c31582 0x18dc31782af0c0e)))) (q (q (q (w 0x11a42c0850b083e 0xc0b1841119a6 0x32a0b1c2f90ae2 0xf5217cc47908ea) (w 0x1df21dac47908ea 0x18ae1ce84eb0a6a 0x1504421468f8256 0x440938aa68e9f)) (q (w 0x12341ad82c3097e 0x19a4258840908fa 0x484456477d8a6a 0x25843d4807d0efa) (w 0xd143e8899f14ce 0x20743f681a50a6a 0x15c400186c31066 0x49c283478d873a))) (q (q (w 0x251447681eb069e 0xdc415860915aa 0x1f4054877d0242 0x299c4b0899f0f32) (w 0x1f5c0d283450f76 0xe742b884b50fe2 0x80c32a85d28a0f 0x1ecc10884b10782)) (q (w 0x1bb40f181df0242 0x299c2cb8aa10bb2 0xe7433487d50fca 0x3bc09888f4915b) (w 0x299c3d8807d0efa 0x1f2441f8961133e 0x6941ce8037101a 0x2e6a3bec345115a))))))) (q (q (q (q (q (q (w 0x1df409084b108fa 0x141c1a2874f115a 0x4ac3c6839d0cd2 0x1a3c2b880030d86) (w 0x1882283c53502c6 0xfa451d82c30bb2 0x2c403e83bb01a6 0x25844cf83d50f52)) (q (w 0x264c3e88a67076a 0x1fb40d28535068a 0xe7428385390a82 0x4ac2b880030d86) (w 0x33fa095c68f02c6 0x19a449c4163873a 0x12fc23e8bf687ab 0x13ac0498167024e))) (q (q (w 0xfba283c1150256 0xe7427580930bbe 0x1d3e3618ab28d1f 0xf523bec65f0ef5) (w 0x141c2a08b97103a 0x18bc20f8ac28a0f 0x3dc07886d88f1b 0xd5418c8851115b)) (q (w 0x11d439c474b8e96 0x1e363c685808e73 0x13dc4f68d2f0979 0xdc3f28ac3090a) (w 0x1f9c01482df059e 0x1504669857d1006 0x13de2838b970fda 0x200e3ec88f10b55)))) (q (q (q (w 0x141c095820909ee 0x334c24285f089ef 0x130c25f857f0afa 0x16f42d145f1825e) (w 0x1e3467a84191022 0x11a411d83190b02 0xa343a2876706aa 0xc1c36786d10db2)) (q (w 0x22541678d0701e2 0x207403b8037108e 0x150429f853b1136 0x3bc05c801b0be2) (w 0x13dc098815302ae 0x141c09582090052 0x14544a24419972e 0xdc3f28ad50c12))) (q (q (w 0x2e5c3f6854105be 0x4ac10488030a0e 0x3dc57344f78a0e 0x14422185c11646) (w 0x18bc20f83fa8887 0x225453f83ad0af6 0x110c01b88ed0e96 0x12fc242805105be)) (q (w 0x310c631828d0986 0xde09783c90262 0x211c221c12100ed 0x27ac13e4485903a) (w 0x18ec01b8485173e 0x130c25f828d00a2 0x4ac1048c631886 0x13dc0988b970a0e))))) (q (q (q (q (w 0x2a41da80d2806f 0xb244cf87a900f6 0xd1429a8a671326 0xdc29c85410fa2) (w 0x4ac20c84f7034a 0x7342d34037972e 0xc342d5412b9366 0xed62ef895684fb)) (q (w 0x106600e801f0b51 0x1f4c1ce89ef07d5 0x121656784eb0126 0x3bc07b80f10f11) (w 0x2a840db848489ef 0xc3450f83b4890b 0x2ae2283c1d9067e 0x113c1e380110efa))) (q (q (w 0x24c34784b907d6 0xf1e1ce866909d6 0x14562be8cd31585 0xed22d3c00b070d) (w 0x1bb21dac1b7037a 0x1216550848503b2 0x7922dec119179d 0x14e42c445f18066)) (q (w 0x149c5cb88330f6a 0x139c01b88270d8e 0x263c3eb8037104e 0x1b044778c5e8e97) (w 0xc64586f48efb 0x18ac01b8879006e 0x86a315c0370fc2 0x1c9c134876f19b6)))) (q (q (q (w 0x18d420b864f109e 0x193e30489ed145e 0x1bd43b7c1310425 0x12344ca4789806e) (w 0x18ac3c480028f1b 0x1b1c135462b8e96 0x139c135805c8f13 0x4202ec62b0d8e)) (q (w 0x28d460e826b836a 0x1ea447d833f0d06 0x48c4b484e70a4e 0x23745cb8403021e) (w 0x213407785270e96 0x290a201c62b09ce 0x2e5c446864f0fee 0x1d2c01b8403110e))) (q (q (w 0x1b1c315805d0a4e 0x14e4421405d8c56 0x1fcc32d88fa8807 0x1a6a327c6c70a4e) (w 0x442fe8ab704ee 0x20452283e70776 0x19a46808c110f7e 0x196c273839d0972)) (q (w 0x149c3f9848f0cbe 0x18ac327805c8e97 0x1a0c13587b080bb 0x48c0878a35183a) (w 0x237441f833f0ffe 0x20ac363884d01de 0x21ec44284e70a4e 0x7d2091c03700ba)))))) (q (q (q (q (q (w 0x1b1c34985fd036a 0x139c1ce84b90cd2 0x149c09187f30cb6 0x17601b805d10f6) (w 0xc4c0b68b7b1201 0x1f842758093006e 0x18ba091c05d006e 0x1e2409141f588da)) (q (w 0x9ac2738b0a84d7 0x12dc12741238246 0x220c3da8495049f 0xdc1678d07172e) (w 0x1a9417f426b8b26 0x22e44fb84b705ff 0x220c30487b5092a 0x4c4135883b0676))) (q (q (w 0x1742c98037100a 0x9ae091803710f2 0x12dc17fc2ff1171 0x1ed424a89f70976) (w 0x164c13586f50c12 0x9ae091803710f2 0x6d429c87b50179 0x149c3348a030b12)) (q (w 0x9ac36384e7172e 0x97c51740bd8246 0x9ae2438c9c8247 0x1f8419dc5df078d) (w 0x17405e8037096a 0x277418085c8878f 0x2f425a833a8977 0x27a462e433b80ba)))) (q (q (q (w 0x1fcc25c865f0ef6 0x19a4273839d0bbe 0x1741e3833b0a4e 0x16fc127433b817a) (w 0x220c30484bb11da 0x341c1678307172e 0x20ea127c0370262 0x193c01b824f0a0e)) (q (w 0x277435384c2849f 0xcea1e3c1310442 0x2f602e80bd049e 0xf52127c6c11285) (w 0xcee05e87e5101a 0x21ec29386691141 0x2b9a25dc037017a 0x20fa27bc20909ee))) (q (q (w 0x12ec44a84f70b36 0x2f401b887b00ba 0x6c43f0405d8676 0x234418e40bd806e) (w 0x6c602e80bd0292 0xc7219dc2c906ed 0x6c405e814904fa 0x93c04240bd80ba)) (q (w 0x2f402e86ed006e 0x2abc54b87fe810b 0x149c33486c7067e 0x93e216869a8363) (w 0x2f404281210361 0x78c1d385b4810b 0x13043468002817b 0x16b43768a0d0363))))) (q (q (q (q (w 0x12142cb8669073a 0x9f6042805d0bb2 0xe742d6874b0361 0x176424285970cd2) (w 0x9f416f808500ba 0x338c1e088ea8363 0x123c24683871436 0x484649431d8caa)) (q (w 0x1a3442b87c5063a 0xdc00188270fc2 0x1dec24281bf036e 0x1764334839d0b5a) (w 0x2a8413e81e30b2e 0xe0d8808500ba 0xe1c52283c107c9 0x2d6c3f984b9021e))) (q (q (w 0x78c001852709ce 0x16b424285ff04fa 0x2a841ce85d9036e 0x19a402e80850b2e) (w 0xde36a872c8007 0x1762ab84e1099d 0x2162f385e50b89 0x1282087c64d099d)) (q (w 0x7b45c441b192b2 0xb3c0bf82e484fb 0x12ac2de84a8863b 0x121617e8306874f) (w 0xb3c07880f704fa 0x3fe32480fe8973 0x12ee32886571425 0x180a260c51b0b11)))) (q (q (q (w 0x285c31744f78cce 0x1df434988690be6 0x142423086ed0c9a 0x25b40bd858b10b6) (w 0x1a0c28d891b0ffa 0x141e26084ed1326 0x19922dec04302b1 0x1a62315c1bb037a)) (q (w 0xa441c464f8686 0xa43d1468d906e 0x154c28346938006 0x1bd61db84ce8a0f) (w 0x1a6452a83430be1 0x11dc1cc85fd086e 0x15542c243438d8e 0x155427086f48b0b))) (q (q (w 0x63c01880a48be3 0x14ac1a140318322 0x13842aa8b608687 0x2c540148c448deb) (w 0x133c32f85d68e97 0x15642c4477d8cee 0x1b1c27187898a5e 0x1fde2a784c08f6b)) (q (w 0x5aa087c647021d 0x19d402e4803827e 0x1b1c270878880bb 0x138433b89268f13) (w 0x23463288a8e909b 0x23762a1860f0d5d 0x54a3c6c5210f19 0x247a00dc1570036))))))))) (q (q (q (q (q (q (q (q (w 0x29da1d7c1f9075e 0x2d640a981590086 0x1a1419a8c3e91d7 0x10c00f8a48866b) (w 0x54c0ac84a50942 0x19c40908920803f 0x195c33184ce91df 0xe141c384ce91eb)) (q (w 0x1cac3d085fa91ef 0x24062348a8c91f7 0x247e014800310b9 0x248607d896d1889) (w 0xef40dc81bd0ba5 0x1a32493c8010cee 0x1c92346c8390006 0x24c412f83b30eba))) (q (q (w 0x206241cca71145e 0x6e451249398f12 0x19a431541b9837a 0x1522315c6810916) (w 0xef40dc48d791ae 0x250e42887be8373 0x103a4abc0290ff9 0x19d431549598ad2)) (q (w 0xe642fe85b48c57 0x263e33381bd036e 0x264e2b08567081d 0x1bca296c52d1809) (w 0x1bce16780f501fa 0x19d422c845d13f5 0x103c2728c2a932b 0x68a4c9c9930cea)))) (q (q (q (w 0x120c2504995932a 0x68c22c88f8933f 0x269e1a787d50ad2 0x269c2078563137d) (w 0x219448849a7869e 0x273e409863f0902 0x292c4e8c7410659 0xc6413289cf0942)) (q (w 0xb3c409885105d2 0x19c15e8d24939f 0x17b40b380170f32 0x273c07784e519f2) (w 0x4c3d789a70822 0x1f54004894d001e 0x254c0c185868bdb 0x67c2688459016e))) (q (q (w 0x3c27185590346 0x17b440240b784a2 0x4c3d7834f016e 0x1f54004894d001e) (w 0x60e18985e0816f 0x1f544a687af0fe2 0x3424009800f0012 0x158c4ac40b7816e)) (q (w 0x1f5426f8d1c833f 0x17b61d5891c8b0f 0x67c1d189b90b69 0x17b426885630ad2) (w 0x19b42c383130f32 0x137c24581bd036e 0x243ea88c7103a 0x34720dec00f0026))))) (q (q (q (q (w 0x2e9c3f883a38626 0x1f5426f81bd0f36 0x1e8c00780130012 0x4c3d7894d016e) (w 0x2de3ea800f0012 0x1fc427583a30fa9 0x259a0dec7d5174e 0x25f40bf43a3801e)) (q (w 0x34946538c53038a 0x6b40f98101042e 0x20241d183b50f32 0x3c0048013037a) (w 0x40624b87d51026 0xe8c0f98c690fe1 0x49c24b82cf060e 0x6b63ea80b70202))) (q (q (w 0x6b41898c170f31 0xb3c00780090026 0x1f5405b8101024e 0x1ad205bc0b712ae) (w 0x406311840f0a06 0x14642928473081d 0x28020d6c5890b1a 0x156c2a8840f0a4a)) (q (w 0x25320d6c6c5035a 0x6dc61987fd0052 0x243ea830f0376 0x1ebc2728c22837b) (w 0xc3c61987fd0052 0x4c00481bb036e 0x1fd40de87d5001e 0x109c08040b7816e)))) (q (q (q (w 0xcfc33581888203 0x17843f841898fea 0x1ebc4a681f3037b 0x206431c86930b8a) (w 0x3c00480130d52 0x2dc2a186130faa 0x137e0c488188747 0xc1468481270379)) (q (w 0x249416787d5069e 0x1a4c36187af0cea 0x16e412884df1032 0x3c00983a30f52) (w 0x253426841bd8012 0x17142208ab48747 0x137e30981f3199e 0x177c3cd8b1d1299))) (q (q (w 0x137c3f889091872 0x1f540de8805016e 0x140e00780130012 0x155c2c481010b19) (w 0x1ff401487af0cea 0x140c3d486c5035a 0x10e42dc825109da 0x1f540de8805016e)) (q (w 0x40600780130012 0xc4c3cc84df016d 0x4c00487d50202 0x263c40c41ad801e) (w 0x10e41d687af1326 0xc1c09381ad0f52 0x7cc18787bf059e 0xc4c3cc8b1f1012)))))) (q (q (q (q (q (w 0x3c00487d50202 0x17220d6c0b70026 0x7cc05b81ad0c16 0x1f5408083130f32) (w 0x2de004800f0026 0x2c8201bc037057d 0x2aaa080c1b908b6 0x18bc3cd853d0bea)) (q (w 0x54c00d857f0b02 0x1fc423781a5076a 0x33ac109801703f2 0x67c26881271476) (w 0x1ec431080b70c12 0x94421c83b70202 0x207426e8bf11026 0x2434987af0c56))) (q (q (w 0x250a00dc00f0026 0x180c34d832b15fa 0x1a0c55f82ab01de 0x19a400d840f0a3e) (w 0x1ebc128824b17e2 0x3c00980090d26 0x1a4c4b687ae8037 0x40600780130012)) (q (w 0xafa0cfc813167d 0x1cbc31a81a512d2 0x25e4390846314fa 0x2dc40988390bee) (w 0x2514432867d0cf6 0x1aa431c85c300a2 0x21fa0d6cad50c12 0x1d743b08767082a)))) (q (q (q (w 0x263c20784390766 0x170c02881ad1012 0x2b5431c863b0cf6 0x3c34988130d52) (w 0x182405b80090026 0x296466441ad8202 0x28ec00b846f034a 0x20244c7840f076e)) (q (w 0x6f600780090026 0x24044fb8051033d 0x14f42a181bd092a 0x182408081ad0a72) (w 0x1ebc128881d0c42 0x3c00980090d26 0x1fd205bc0b70b72 0x6ec07780fb15d2))) (q (q (w 0x2c4c1d94101836e 0x17145a685c2833f 0x1ebc55180b6835b 0x24009800f0d26) (w 0x40433587f4816f 0x27043df410181f6 0x17743cc81010042 0x1a4c49385d90f36)) (q (w 0x2400980b7101a 0xc3c0c44101801e 0x1d0c20741898fea 0x6ee30c86c316ae) (w 0x6ec312845b0745 0x27044b280ef0656 0x1f542728189038e 0x17643cc879b0202))))) (q (q (q (q (w 0x249c1de81b90bba 0x6c3fe80b7101a 0x2412886930f5e 0x6e40c800f0026) (w 0x23ba05bc3bd1099 0x1a4c40c41018a52 0x62600780130012 0x1ebc00d89391009)) (q (w 0x3c00980090312 0x7ac2eb87b08013 0x22e418486070c12 0xe141c484d9024e) (w 0x24f2007c009070e 0xf9a00dc4e3027e 0x22e20c4c4cf101e 0x6e630489451602))) (q (q (w 0x1ec442181830f31 0xe1c1c284d50cee 0x14e4272813f0012 0x241c2813f11f2) (w 0x6b431f849e8307 0x31543af81bb8836 0x18bc31a82630e52 0x6f6304835306a2)) (q (w 0x1efc12d833d0975 0x7c48880fb04ba 0x2bc0de84690aee 0x1e5c50580170346) (w 0x14e41a78009096a 0x150c29e87b10992 0xd441a984dd0f46 0x7e0c187b30cee)))) (q (q (q (w 0x18bc31a82631221 0x1e8c00f85730a1e 0x1e5c29e854309ba 0x1ec4304835306a2) (w 0x3e436b401f8cee 0x1384671424b81e6 0xffc2058405003e 0x1dc3df401f8012)) (q (w 0x11044bc425181f6 0x11843cd862f092a 0xe0c1f583e70bbe 0xe8e3048009070a) (w 0x3bc25782510f45 0x1e641d1806702aa 0x241c383830426 0x241c284d1024e))) (q (q (w 0x1e243d342518a72 0x14f41dacce30747 0x102c202801f04a2 0xd44323800907fe) (w 0x1ec40c187b306a6 0x1cbc15f401f8cee 0x29f43908635034a 0x1e6c4bc85f708c6)) (q (w 0x1e5c1c485f311c6 0x9463cc80090706 0x18bc4988469033d 0x1e242e18ce304a2) (w 0x7e43d386390cf6 0x1e5c56a884313d6 0x191c0c187b3096a 0x1ec4304835306a2))))))) (q (q (q (q (q (q (w 0x1014205801f0cee 0x189200fc00907fe 0x67e2e985cd054a 0x85415c84b9121d) (w 0x843df81c71382 0x1e641a8884d19c6 0xffc205879703fe 0x60c3d984b5070e)) (q (w 0x7c0cf85d90f36 0x241c284050d3e 0x812207c1eb0712 0x1a7c00f819f0bba) (w 0xe240048385080a 0x17740cf440f881e 0xe14202869f003e 0x22fa20dc3890012))) (q (q (w 0x106c3cc83151342 0x103c2eb8c4b069e 0x67c2ec879b05be 0xe14202869f003e) (w 0x60c16783890012 0x842ee8798881f 0x176420787bf096a 0xe241c2869f033e)) (q (w 0x10140c187b3003e 0x2dc671440f8012 0x102c2028387081e 0x315205bc00907fe) (w 0x13cc20f854304c6 0x282c4bf862f0c6a 0x103e23781a50c12 0x1e5c1868299002e)))) (q (q (q (w 0x2dc3d881830f66 0xffc20283a319c6 0x136214cc0090816 0x100e10981270806) (w 0x2400f8387070a 0x2dc3d882990f32 0x14e464482128533 0x283c18689eb0f32)) (q (w 0x1b2400b833f0d0a 0xe1c1c28797081e 0x60c3d9834f0d3e 0x338c05b87b1003e) (w 0x102c1ff84050746 0x199433c82990012 0x2400f83870712 0xc3420187988837))) (q (q (w 0x103c19f8017141e 0xa6420d82d90d92 0x1a7c1c383850f2e 0x7c0c187b3069e) (w 0xe8c67180b70f62 0x2420583ff080a 0xa6433587a68533 0x100e3ae81ac8533)) (q (w 0x1e5c4f58b471652 0x2dc3d88609096a 0x128c2d088388837 0x18f431d832105d2) (w 0x3ec43280510836 0x164c4fb84951202 0x199c334879b0f46 0x1ecc25a87970f4e))))) (q (q (q (q (w 0x2dc3d886090306 0x1d9a20dc2990f7e 0x106c1da441f8806 0x241ff840b080a) (w 0x15dc2ba81bc876b 0x150c26e87a31146 0x1ecc25a87970a7a 0x1ec414c87bf0306)) (q (w 0x10141d18ce3016e 0x1364093840b07fe 0x7c47b8387070a 0x15e425041bd8012) (w 0x1e8c490862f1146 0x182410984dd04a2 0xe8c67187a7076a 0x49c20583ff080a))) (q (q (w 0x23dc1c3838509b2 0x2b541468009003e 0x19ec190863b0c72 0x60c3d981bd13d6) (w 0x2dc3d882990f7e 0x11843ba8af4803f 0x244128862f1072 0xc0410980170f32)) (q (w 0x19ec2e18051081e 0x27ac14686390642 0x338c00f853915aa 0xe0c20587970746) (w 0x241ff8405070a 0x18240c187b3096a 0x5e1da80b70f62 0x7e3d88677001d)))) (q (q (q (w 0x19e43568539001d 0x1e9c50c80170ca2 0x14e4304801e816f 0x7e00b86ad0d56) (w 0x1e6c0df897914e1 0x1e641868331116a 0xc0c3d881f703e6 0xcf429c800f0cee)) (q (w 0x5c49f88dd0f4e 0x338c00f867d0c7a 0x102c20283ff016e 0x8742eb400f8012) (w 0x1abc3d886070cee 0xe141c4800f128a 0x1342007c009002e 0x18f4182812709ba))) (q (q (w 0x251429c83850d56 0x19dc3d880090c12 0x94441c401f802e 0x1e5c55e80fb0e06) (w 0x18ec5868647096a 0x170c14e8d090cf6 0x1efc4b881f90c72 0x1824355863d001e)) (q (w 0x1e8c00b86770f62 0x99466340b7803e 0x1bcc47488510942 0x2c3425a8797016e) (w 0x7e414e867b0c76 0x110400787bf12e2 0x251435586390b86 0x5c33b87b10c12)))))) (q (q (q (q (q (w 0x338a00fc01f0f46 0x10143d3801f0f12 0x7e00483ff0816 0x25143578a4d0f61) (w 0x7ac09384d90a72 0x1efc1678971060a 0xe1c1c28389001e 0x3e00f80170012)) (q (w 0x49c0ab80670311 0x2a8c3d3401f89aa 0x62a007c00f0f52 0x1a4c3d340b7813a) (w 0xffc202800f162a 0x2f9a007c0090816 0x153c5f341838aaa 0x6f63388b908313))) (q (q (w 0x23320fcc6c10981 0x172c394421d992a 0x1964215824e84a3 0x3c4367424f8c96) (w 0xcc603e8a728533 0x19ac32e868b05e5 0xe8e0bc8d028713 0xed60a181450f51)) (q (w 0x211a205cc2509a1 0x32440df8c7d0242 0x241c59c440f90d2 0x14cc290800a8837) (w 0x239c49b88948857 0xe2c446848b037e 0x103c26e803b076a 0x19c459d43b590d2)))) (q (q (q (w 0x12a429a889e881f 0x19a444f44af8916 0x137443483b5095e 0x123c20743b590d2) (w 0xf0403e83e8881f 0x21a4001889e895f 0xc121dac3b510ee 0x14a465c44b98b62)) (q (w 0x27cc1db800a8983 0x114421387528993 0x4440b344df8a02 0x50409d87be89c7) (w 0x140629187528277 0x1c9c594867b13d5 0x107a281c75b0eba 0x1c9220fca5914fa))) (q (q (w 0x50c47b44038806 0xbfa2aacb41028a 0xbfe67584b70b7e 0x29c225bc5850ea5) (w 0x156e2fb8a2f04be 0x20fa2c2c1a5057d 0x161e1d583bd092a 0x2eaa13ec2d504f9)) (q (w 0x140c0d645b1857a 0x17b60bd81a08b97 0x87a309c1a50f79 0x18e2e685cf00c6) (w 0x12c210fc1790315 0xf6425544b1821a 0x1f64272881487b3 0x1ef465185cd834a))))) (q (q (q (q (w 0x118423984751076 0x1404227868d09be 0x1afa26fc845084e 0x18444bc406180c2) (w 0x2d42280c5a311ba 0x25b434645cf94da 0x188e4b687528c43 0x18ae2b185690ea5)) (q (w 0x199626f86831a29 0x1a2e6648855108d 0x1604287850d1936 0x31443de883b0b9a) (w 0x1144229847508e6 0x1fd43a984c90872 0xaac41b84610b32 0x3452349c68d09be))) (q (q (w 0x1a4c35ac77b0cb2 0x199626f86670cca 0x143c28688a10d15 0x1ef441d85cd0b02) (w 0x114c23a847318a2 0x1d4c264843908a2 0x118433385990fea 0x1a3426f82ab106e)) (q (w 0x181c62888548d17 0x10a4310868a8d27 0x11c425b46658cca 0x1a3427086c70fee) (w 0x19d40d786b688e3 0x1a2e3fa83f8896f 0x1a2c1248ad30e99 0x2b845e8468b8cce)))) (q (q (q (w 0x1ef41a28a568e07 0x1fd4345870308de 0x1a4c33384711076 0x1fd425b88470d1a) (w 0x2a6c664468b8d1a 0x11bc31585cd14b2 0x1c0e34686930b32 0x16bc0a1814515e1)) (q (w 0x196432d84d90b5a 0x1d0e333869b0ca2 0x68c0698127135d 0x17fc31883f9055e) (w 0x2c41a287430be6 0x1a4c34687f50c56 0x1c0c3de83d30fb2 0x10e434586c3108e))) (q (q (w 0xaac41b84711076 0x5a1e9c6650d1a 0x1abc5928143028a 0xfe42bb82af0346) (w 0x17cc2ff862f0c62 0xd1431580b10e86 0x1a4c38187bd07a6 0x10e434586c3108e)) (q (w 0x19943fa87530992 0xaac41b84711076 0x17f435a40178d1a 0x188400b43d38cce) (w 0xf4e291801787a6 0x2fc41ce84c907c9 0x50c007447189ba 0xfb401784d100fa)))))))) (q (q (q (q (q (q (w 0x1984076468b8d1a 0x22640a18177138e 0x24403e800f179e 0x682076c3dd010e) (w 0x33c0c3809d07f2 0x1ef434580b101da 0x1d4c26484390e06 0x1a3423888370a6e)) (q (w 0x252c25040cf8fea 0x18ec33d80ed893e 0x15ec354846908c6 0x210434980cf0a72) (w 0x11c441b850b0b32 0x211a067c7f50d1a 0xf4c06781879546 0x5e00b86650d1a))) (q (q (w 0x20ec27086c7140d 0x5e3468665002e 0xd0c3fb86f50ea5 0x177c34684e10d8e) (w 0x2bfc56a40cf802e 0x1a340f98ceb024e 0x20fc2ef881f0687 0x1a4c1db80170bb2)) (q (w 0x1b0c25b43d38d1a 0x1fd41e9884707bb 0x2a8c34643d38d1a 0x1a342db82aa88e3) (w 0x18fc2b980ec8557 0x3b652c841f1992 0x15dc66484110c45 0x210c29e854301da)))) (q (q (q (w 0x21041e982ab106e 0x177c40f8599096a 0x20ec00b85d9107e 0x11c44238693019e) (w 0x164446442ab8d1a 0x20fc06a86e50b6a 0xaf42f987bd103e 0x207c31a862f055e)) (q (w 0x14f42bb80ec87a7 0x140c0d686390d52 0x20dc1e9846908c6 0x13741ef83db07c6) (w 0x11c442386930556 0x177c41f80cf1076 0x12d442080170bb2 0x5e33385990d1a))) (q (q (w 0x165c2ec82a50ba5 0x187c3128677077a 0x3b604083e6819f 0x5c41e85870d19) (w 0x89e26f82268557 0x18aa1e9c08b16e9 0x161c26883e70852 0xd14450869b108e)) (q (w 0x1284251850b0716 0x1fd41e9816701de 0x193432d8017107a 0x122c41b849308fa) (w 0xcc41c343db8d1a 0x18ac04f8479167a 0x2a8c423858709a2 0xf6c3ec81a50f7a))))) (q (q (q (q (w 0x124c00b883d0fea 0x278c45243db8d1a 0x6443ed8179024a 0xf8e04f853708f2) (w 0x5e41fc89e3136d 0x11d4058819d0346 0x1ef41a283e30ea6 0x139426384c50b9a)) (q (w 0x196c00b87f507b6 0x122c24884930c9a 0x26419b419d8d1a 0xf8c0078753010e) (w 0x5c3fa8345028a 0x1244249864d0cb6 0x132c2e687bd0916 0x4fc346819d099a))) (q (q (w 0x32120cec68d033a 0x279c50482c706ea 0xd1423a83e70752 0x5c65180e2866f) (w 0x102a1edc64d0cb6 0xf6c08883a90276 0x132419b87bd08de 0x193432d80170ea6)) (q (w 0x13940ce848b0922 0x1fd4346849307a6 0x2d3c1f3413b868a 0x2c1421684290222) (w 0xd1409d85370d36 0x1394326865b002e 0x1fd4346849307a6 0x19c47f800e8277)))) (q (q (q (w 0x1b440588157007e 0xcde4208b2905fa 0xcdc42386c311c1 0x14e43ed85370ea6) (w 0x2d642be80ef01e6 0x11bc23487bd0942 0x11f432d858108c2 0xd143ec84910926)) (q (w 0x20f4326819d0276 0x1a342458837002e 0xcde16a832281e7 0x5cc14586a10e52) (w 0x17cc2b9836b0c5e 0x193432d850b0d36 0xa2c69182508517 0x1bf43a08abd065e))) (q (q (w 0x974525876518aa 0x21043a986030872 0x143400b8a590922 0x1a6c346848b106e) (w 0x228442383450cb6 0x19340ce80f30a16 0x1ef2128c13b0fb2 0x196c3fa897f07c6)) (q (w 0x122c00b83450926 0x19340ce813b0d1a 0x177418a428b84a2 0x21541fc8bc506ee) (w 0xdac31782af0c0e 0x944300828b0ae6 0x211c346865f0fea 0x142c34d85f31142)))))) (q (q (q (w 0x4ec1a2865b01e6 0x281a079c64d033a 0x20ec27086c7044e 0x1a3432d864d01e6) (w 0x1e2434640f3802e 0x67654d841e8277 0x156c2be890117c1 0x20fc42a850b0372)) (q (w 0x43c32886771096 0x20f4420862b166a 0x132409d883b002e 0x22c442384390fea) (w 0x89e079868d0ea6 0x94609f862b09a1 0x194444e81330d29 0x2cd423a80b1021e))) (q (q (w 0xd143de83330c56 0x20ec0798017034a 0x1fd426487530276 0x1f62099c2270d1a) (w 0x1fd4264813304a2 0x61a099c6210d1a 0x1a3400b883d0b0e 0x17cc2858bd0830f)) (q (w 0x118c2a189310af6 0x211c24a88550b96 0x210441f85931546 0x5c41e8411096a) (w 0x4ec41d868d0266 0x44f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16980287575),(2,220453289377796),(4,163),(5,119860593524869),(7,9798992004),(8,119860593524871),(10,119860593524883),(11,139103590318132),(13,123709488152729),(15,4990007617582793537187541258862617),(16,8412530502476195242009),(20,712789),(21,846777897163235461),(23,1044953874766020741),(24,8117486230121823289488),(27,32038674262801896899411984),(28,7342691439533838475398),(35,1297090025305636888),(46,1148541614467727558),(48,77078245480481431733387418),(49,74357719601440902302081201),(50,69822545518633),(53,963853893275631753),(57,885524789128048197636),(59,99517145038996),(60,6789090952341408063623),(66,7181492262),(77,56631425884201),(83,9445881522747256307860),(85,122060287959175),(89,88859811156718598131875846),(90,9372085527155850346583),(91,846771848037433489),(92,47830433603591),(94,73753182891143744342892677),(97,936844939492425864),(101,981897982156013608),(103,1144045712361316558),(107,572010484829167641),(109,69827176046639),(110,1135006072345108501),(112,155037179535383),(113,76473782561665818245431444),(114,698225386013423068555558158355),(115,69825297104934),(117,1148517422460141730),(118,7969930297429825101959),(121,139102382358580),(127,134702926627003),(128,123709488275637),(129,3099287204209620992004),(135,1103503968993730758),(145,572016533216534565),(149,3726683684792017559557),(151,17046528094),(153,9445872495205962645556),(154,47832111587335),(155,10256777048638680662034),(157,139103321882676),(163,14646827394412813819910),(167,4649056922774018572332),(176,55529364168745),(177,1031445275242340500),(186,60480387653669),(190,1126021967399051411),(191,2150150837085292667578302660231172),(192,2576116112266896091288508341551150),(193,74357239914028594649227399),(194,846777897163341971),(195,139101577052212),(196,74357239927539943622721671),(198,120960977109132),(202,7674543675628275728520),(205,104466155225230),(206,2576138398512739617974731586314272),(207,76775866388575340004491462),(211,69827243597894),(212,122106193754026809466961970),(214,12027772588649064611918),(215,1148557008569884834),(216,414377898989232148),(217,815235655193903188),(218,1153045214430691535),(220,7969961822622585774142),(221,6612337910546116370023561327919181),(222,8117553797861740028052),(231,10773348923201055662084),(232,144128933447737351),(242,810742502202318980),(243,1026915284316102788),(244,1026919682631049348),(247,69825296998447),(250,60480387915793),(252,9408979012007554146520),(253,10847144907794660253702),(258,95668787273862),(259,126455112851590),(263,1108004270019068039),(264,9335043388884110295188),(265,69825900912662),(270,76171329691790631067328708),(271,103366643581068),(272,47833453936665),(273,9408979014206577090722),(274,1139511872942538905),(275,9445872502903349346356),(284,9261364524271848161428),(287,1153024870042583193),(290,1153061709319774424),(291,1806001728584532012),(293,1824004580007124998),(294,9335079424828760301736),(295,1139535514053419196),(298,43984559145005),(299,9445872502353861918882),(300,262474118076930293647676858374),(301,102266259734690),(307,1040432680335081607),(309,51682885181459),(313,77379812785026846604796079),(315,851279296895164548),(318,32038415985864117714042884),(319,140753394712749),(321,8707709976289488437393),(327,3355828239),(332,14499379546461262888964),(334,6913015855),(336,105014636109975),(339,30528992912474685042966564),(340,77380661420849021262217422),(341,1139520119212335156),(344,1112492474403037332),(347,7248404528),(361,30829305680793252013350916),(368,3726683693039764267029),(369,92919001415815),(373,15089828503946579197956),(375,846777897163456660),(378,140754602655928),(380,981899629007347752),(382,218254736023556),(383,38387453520383686658809878),(389,32040297760945562395926534),(398,2150150837689940076354300782198788),(399,95669055668379),(402,127008694296791),(403,1148557008704381135),(404,10847144917140509089798),(408,114358941220999),(409,140749837713553),(410,1139515171880190099),(411,549473243426676762),(412,139100905914530),(413,855787295642820753),(417,5131984479669313372345723311783977),(420,9445872477612233072813),(422,140204511650017),(428,1148557008704086178),(430,8560329651540653170750),(432,140202632241302),(434,382835107062530056),(435,1148557005549805730),(438,1153045214564884688),(439,101165338640517),(441,83571339853848),(444,572010484829118496),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,9482766002593493065876),(455,382851053470777349),(465,124807321977019),(467,40546159957511018193840255936633307289),(471,56630687506439),(474,139649050722388),(481,74357129229057803783684231),(483,572013783363928089),(484,6308945939),(486,1108007568553975958),(489,950348592085876873),(490,139102516428953),(491,9076870067985174962342),(492,8117540287063730061449),(494,9408979014206107541666),(497,2821384590527123551645839482563219831355752593),(508,12819202210),(509,1837526928123871308),(511,923326993851793540),(513,2231327530823468051520077376634924),(514,932334193106534532),(516,9335043388883439091857),(518,17613974817603057970776976340098891782),(519,972894630655205523),(522,1842018978516606982),(524,59380405968901),(525,74357498236005667501834391),(526,7231862348606625349765),(528,9003002018649834406069),(530,1076480171736342663),(533,121510330744965),(535,972895730905170070),(537,69827176153135),(538,1139541013222121634),(543,138548733993092),(545,117110136447138),(546,10625820026398929330200),(548,574473998380395573308752715798),(562,436900846203306001),(565,436895898266763281),(575,3726688205987186515988),(578,1787956542407122948),(580,14351972260597132320786),(586,69825901404230),(588,846776246755074196),(589,828755250437587079),(597,990910679573102740),(599,8560329696077518348423),(600,9003002017000365523091),(601,9261364524272049627284),(604,4649056921673768730646),(605,135802438254779),(608,123709958037712),(612,981902929958592674),(616,999917878962077846),(619,9002984002601855647877),(621,123709488275664),(623,121510062096436),(625,972861642218995845),(632,9408965508355497582782),(635,1139545411805610156),(636,876624),(640,2576140872881476442268808694448186),(641,98834371703928849118642252),(643,1153060607929049172),(650,32040113311525821416587296),(662,123709958062285),(677,1148557004543115417),(678,130307430523052),(682,74357461301979627019059332),(685,69825901404205),(706,752696862144624970894489690137),(714,213861857525859),(717,139103321890985),(723,65894242622850079749456006),(725,139102516609205),(728,22542538711057),(731,9335047913926496256052),(733,5838979091),(734,144128933514870791),(741,2576138398512739617974731586256972),(743,56631425908743),(744,1071984270166769830),(746,2555846079644826292149080385855510),(752,968375086297063574),(757,6936669407427777249360),(758,122060489080974),(759,6375989296),(760,1108009217821393103),(765,1639370194458083372),(769,130307430383788),(770,138554371571884),(777,6641476438211583811609),(779,13503584176538181550126),(786,139654017433774),(789,1004420928095289396),(793,262472306053458110236139708460),(807,1153060608667254957),(831,15052980062794107363376),(838,139102583685172),(839,1031441426616230041),(844,1153060608667254972),(846,139105000063189),(856,69825297096763),(859,9445881522749001294014),(861,1153061708313116862),(862,125355601207437),(869,213856219611140),(870,122058542596243),(871,216055242866692),(873,414377898519330836),(874,1751958533056086060),(875,222652312633348),(876,224851335888900),(877,486444291267928132),(878,103909553512473),(880,3252489),(881,15089616805076205092868),(883,3318029),(884,9003051565391419875492),(885,14610316760616461090857),(886,1139537711398584407),(887,11879170128),(889,25995041347459373445849094),(890,140752589611215),(892,262474420308385197304903254020),(893,3318043),(894,3350811),(896,56628405936150),(898,97315973308454),(899,3318049),(900,3350817),(902,3219749),(903,3252517),(905,3350821),(906,3186983),(908,3252519),(909,3285287),(911,3350823),(912,1769972931565568044),(913,1751958535203831884),(914,1783483730447679532),(915,1769972933713313868),(916,1819512527466643500),(917,1842030525603495980),(922,3350833),(924,113811265822856),(928,3350845),(931,122055858176063),(933,981902380739707084),(935,140204713033950),(936,3252549),(937,981897982156111924),(938,463918593932075033),(940,3187015),(942,3252551),(945,3911142140323983638604),(946,1824016129241759820),(947,1783483732595425356),(948,14942268070955837972498),(949,14647120165776485146642),(950,14757800630218742456338),(951,572013783363690521),(952,30226281806164425760096260),(953,88255274563517779733061636),(955,8264952076524132671509),(956,216060880781411),(957,9335151507164830122189),(958,71939609662750368669941926),(960,32040297805993104481304652),(961,3318109),(964,16980386007),(965,3318111),(966,17114554581),(968,3187055),(969,3219821),(970,477415099498610725),(972,756685010740740136),(974,3285357),(975,1643868844672458756),(977,954843394345042004),(979,138548264091780),(981,477416199211565093),(983,963850593599782998),(986,139103322169497),(988,9408979022453115945021),(998,16980476129),(1001,125908376821907),(1012,6912925703),(1015,127008022667411),(1017,1031448024491663570),(1019,9445872500154771898583),(1020,120960574849177),(1021,65894242622850078675615876),(1023,1139548159779504309),(1025,972895729361297544),(1027,1148557009576886460),(1029,121502545199184),(1032,1837528577726980174),(1035,9335065928322052685958),(1037,262470492332660276116754890770),(1040,55531042119757),(1047,1153024871049298082),(1050,262461424171356899304313880582),(1057,69825901346857),(1060,1031441426750316692),(1063,4021840617514677665836),(1064,4026966036),(1065,8523227183),(1066,1035926878865449012),(1067,22542404493329),(1068,1148541614467514530),(1074,56631426015279),(1081,140749837828258),(1092,118207768854673),(1096,314468808652767403370537435142),(1100,626467786025566774630070681732),(1104,140204713083100),(1106,114361021636741),(1107,846777897163497605),(1108,77380587521250846815199394),(1109,46733271146521),(1110,1842001386330562566),(1111,134152566751385),(1112,1148536666665402575),(1113,70124191552760944001531954),(1114,1112492474403037348),(1115,633901773121827541580049457358),(1116,69826370846742),(1117,436896995362414609),(1118,51682885394454),(1119,454896551270432809),(1120,4161183766),(1121,1148557009039925461),(1122,436871705521209361),(1125,954847243776589908),(1126,76171329691790631067287748),(1127,60480052568134),(1128,1130522268155822230),(1129,1148557009576755388),(1130,436871705521192977),(1131,32040076422541273759072332),(1132,4685972942112170385430),(1133,140204712886453),(1134,69825498570814),(1135,119307280056404),(1137,9003074083391570215081),(1138,9076843046387410722982),(1139,1040450275608510614),(1140,3557064724),(1141,262473817100029646079260827668),(1142,572017632124526614),(1144,101716972601368),(1145,9003002018649834406093),(1146,999917878962077875),(1149,32947139744644019507281964),(1150,828746454143238279),(1152,60479918317645),(1153,990910679573176468),(1154,1044961022799421573),(1157,101715093651496),(1158,139104663273524),(1160,32039854985043497118449708),(1161,139100570427539),(1162,968383332164452484),(1163,1071984270166843558),(1164,1139544861982810300),(1165,1153060609606779061),(1167,139103254085719),(1169,12685000866),(1170,77380661434359820144066734),(1172,633901773675207329297907171490),(1173,84122639433780),(1174,59378996944913),(1175,1044953874564694152),(1176,7248404551),(1177,1040453574210543826),(1178,118761551667347),(1181,59380137795601),(1183,69825498669118),(1184,46733808001044),(1186,69825901346878),(1187,311994441502579288907440308268),(1188,1153060609606820021),(1190,84122774044758),(1191,51683154124822),(1192,118761551667348),(1194,972878684850552965),(1197,9445881522749001547998),(1198,418872699906048006),(1199,1153024871049216145),(1200,139103590523025),(1201,77380587498728999716487330),(1202,4026966052),(1203,84122639843412),(1204,69825901404201),(1205,572010484829143110),(1206,16980336855),(1207,140754468642997),(1208,4161183782),(1209,140204511772897),(1210,70126220933327874010955926),(1211,22542538678277),(1212,4021845121114304888878),(1213,572010484829044761),(1214,6912614447),(1215,53332622442513),(1216,140750106255527),(1217,1153060607929000143),(1218,4685972933314735030276),(1219,60477233561645),(1220,120958897053836),(1221,46732801245209),(1222,123709689569413),(1224,7674638260566366494760),(1226,9408839394920540651670),(1227,9002839869819446468756),(1228,382835108740366361),(1229,77380661434362020106969276),(1230,9335097462319832473764),(1231,50583239294995),(1233,572010485164728400),(1234,9445872480910767833233),(1236,22542136057863),(1237,9445881522749001547966),(1238,3557081110),(1240,8560320698775009263749),(1241,238708374114467845),(1242,120958896734355),(1243,936845491127328910),(1245,1148544912465641617),(1246,9371909852130196578344),(1247,122060489080982),(1248,55528894308372),(1249,120960977436820),(1250,441403896880578610),(1252,238718270792957957),(1253,38085074455495893823635532),(1254,1153061707440652495),(1256,224854221996076),(1257,27491079413798),(1258,123709823836368),(1259,38387158331941709458644996),(1260,9224371956932157210771),(1261,60480052420678),(1263,9076798001593969074199),(1264,1153060607929049304),(1265,102266460979345),(1266,1747442840008957956),(1268,123709823844559),(1269,69827176489054),(1272,103915996954786),(1274,1153060608063275196),(1275,60480052568102),(1276,32038674249289997230465028),(1278,73752444818694071368491141),(1279,77380587606841232384024780),(1281,1153060607929024717),(1282,9445872513900344737901),(1285,53332488167441),(1287,7010609527006506008721),(1288,1026941673467609241),(1289,1126004373065261234),(1290,9335047913926496157736),(1291,1035944471051493460),(1294,9002970482455648575641),(1295,1022420481855627428),(1296,26391030702085),(1299,9408852906269715513494),(1300,1143993478645424169),(1301,981899629544218757),(1303,69826236964912),(1304,990895283188695173),(1305,9408979022453518598306),(1308,684626311486185496),(1309,1071978770998018193),(1310,138548129177641),(1311,954842291477291049),(1312,792725353370058887),(1314,123709689569415),(1316,32039670540121858879045636),(1317,15053020599040051159118),(1319,73752444949314401467441285),(1321,9261364533069014925476),(1324,53332018831392),(1325,56826302738913760392159300),(1326,9076766467046702309459),(1328,7674683293264038183052),(1329,314465182945300770104824348676),(1330,38386863152475597109772292),(1331,120960574783635),(1332,91812442480676),(1335,382828510462550021),(1338,876592),(1340,69826371133531),(1341,67627347927078),(1342,463924644199129120),(1343,1837526928593731665),(1344,1148557009710989502),(1345,53332421550148),(1346,123315119569141137683497041),(1348,999912929481638033),(1349,138553432137854),(1352,9335065932723455115348),(1353,104466222612529),(1354,7181320245),(1356,12818202662),(1357,572010485097603104),(1358,968371786755506323),(1359,14429888659),(1360,127008962683044),(1361,17114833111),(1362,59380540940356),(1364,55531578957860),(1365,2150165702038093121361511979204612),(1366,7181320242),(1368,8523702366),(1373,69825095983126),(1374,4160954387),(1375,1139531666433941652),(1378,3911137636723953614924),(1379,9335178526562497036436),(1380,56631426072617),(1381,936828446616649777),(1382,53332488609824),(1384,626471412470813050467133407312),(1386,69825901346854),(1387,1148555360443678942),(1388,8560329651539981877273),(1390,932341889620869256),(1391,140754602655920),(1393,8560329651540653170713),(1394,16443154516),(1395,3763527633344072458260),(1397,10847144907794660253719),(1398,572024229395554336),(1399,4501496501875354517541),(1401,51682885386247),(1402,1026940575633997924),(1403,454889953395154949),(1404,127008023158934),(1405,633901772974222062692798234648),(1409,46732801286149),(1411,972895723387936791),(1412,33539064479766),(1414,69826370846779),(1415,9445881513951700287676),(1418,981902380337037398),(1419,9408947493957323702462),(1420,91811972677640),(1421,50583642480708),(1424,127008492937429),(1427,14942434715138039472204),(1428,14610393321811267543116),(1429,110621361560689984376537134),(1432,7859209291242790887558),(1433,1040453574210543766),(1434,1108004270019068111),(1435,8560262142083242008711),(1436,74357498236005667501834374),(1438,972890232742617221),(1441,990904630581035153),(1442,792713258406576263),(1443,572024229798355023),(1444,139654017458350),(1445,1044943978355105801),(1449,2150190451166439119284305637031940),(1450,56631426162767),(1451,1148538315999994054),(1452,454914145603756037),(1457,140752589619407),(1459,972878686729740421),(1462,609136323133309965396133789758),(1465,59380137852945),(1467,60478508638253),(1469,972878684850552967),(1472,1076457629264707728),(1478,76473782561666368001245357),(1481,756688860038086696),(1482,815243901531111464),(1483,17114833109),(1487,69825297277007),(1488,9445872501804106219668),(1491,56631627259945),(1492,382819713698390024),(1496,47834259308569),(1497,9003002018649834406021),(1500,120960776315013),(1502,1148545463832297679),(1504,1040449725516685462),(1505,53881573187643),(1506,1071984270166999255),(1509,8523368657784919343254),(1510,1031443076219551892),(1516,454892702778163205),(1525,628947897455209185317934907527),(1526,9076798001593970114695),(1527,477415099498610732),(1528,139102651064525),(1529,53332622385169),(1535,118761685901447),(1537,15101255815),(1541,1153061707440685264),(1542,7382630445),(1545,9003002018649833898131),(1546,1787946645930016772),(1551,7969930297429825101957),(1552,139102651064468),(1558,1108005919353659542),(1559,972878684850667655),(1569,51682885287958),(1570,981901280825409620),(1573,139654017433777),(1576,130857387729111),(1577,4094124070),(1578,38387305887874955239481388),(1579,1841994790200295428),(1580,139103590605013),(1585,51682885484569),(1587,972861642084778119),(1589,828746454143238289),(1591,999903582089232519),(1592,30829305680793252013326340),(1593,1837537925454880826),(1595,47834259144711),(1601,9335097462319832539309),(1606,140750240579633),(1608,125908511531156),(1609,1031445275242807444),(1611,92919001432212),(1612,47830433693704),(1618,55531914502212),(1619,5838782483),(1623,7969961814929628668051),(1624,51682885287961),(1626,8523726907),(1627,8301994201055266766984),(1632,53332421533776),(1633,5369094183),(1634,1153061707440685263),(1636,4058734105662231003212),(1637,14757823148216879308818),(1638,67076786634771),(1639,60480052314153),(1643,8412679160296561352741),(1644,122058542735495),(1646,1475820599486753849348),(1648,572017631654699070),(1649,1008926177124515936),(1651,1139532215585275928),(1653,60480052051990),(1654,60480052076566),(1655,76473561133181838197891236),(1656,77380661434355422500454590),(1659,118759403757701),(1661,77078245480481431733387414),(1666,47832916967449),(1667,47832916992025),(1668,56629010014249),(1673,184661330094096391),(1674,1139548161054703836),(1680,1819512526996881452),(1681,8523595835),(1682,56628070391816),(1683,9999712309),(1684,60479649480721),(1693,4095636590559383044100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c59e8613003d 0x50c3ec800f003f 0x4cc0c3820f027e 0x239c33b813b1076) (w 0x4ce34680f3044e 0x4cc36182ab108d 0x207c48585e0830f 0x239c41f88550686)) (q (w 0x211c079868d027e 0x89e0c381330d86 0x118c1a2853715a1 0x215420885930b96) (w 0x14e43158647107e 0x210426884d511ce 0x61c079868d096a 0x5c41e813b1076))) (q (q (w 0x94609986c3108e 0x2e7c37d824b01c9 0x1ca45a983f50a86 0xa7402882fb0b96) (w 0x33ac0dc8901196a 0x21542c984950ab6 0x61c25a8841107e 0x5c41e813b1076)) (q (w 0x49c09986c3108e 0x3c00c82270fb2 0x1a3412881450286 0x133c00f862a81cb) (w 0x50c00780e50cee 0x3cc3468251028a 0x20ec11387d9030e 0x16dc5d9401f8276)))) (q (q (q (w 0x24042e5800f0872 0x20fc42a81430b26 0x18ac59084d10156 0x7c41b890d17e2) (w 0x4cc3618847030e 0x20f434684b51082 0x4ec41d80f3002e 0x1cbc42182be803f)) (q (w 0x18d4661867d0e42 0x118c2a18b47034a 0x171448085cb033a 0x2a8c42388550ab6) (w 0x137441b84b51082 0x164c34684e50fb2 0x20f409d883b107e 0x2982072c01f002e))) (q (q (w 0x27c0c8819902f2 0x1ef423c83450a6e 0x1fd429c862b17e6 0x20ec34684e50fb2) (w 0x1d4a099c01f0276 0x3fc0d083e30162 0x278c1fc868502f2 0x137400b87f5058e)) (q (w 0x19dc09984d90286 0x1ef41a280f301ca 0x4ec41d896d034a 0x1a3400f84e50fb2) (w 0x5c51588a4802f 0x20ec0d287bd12da 0x7c27287d90276 0x13640a28143001e))))) (q (q (q (q (w 0x3cc07286770266 0x137c0ca40178d1a 0x3fe04c81930316 0x282c03485431555) (w 0xd1407f87bd12fe 0x55c0a9806701de 0x6400b8a591536 0x49c0a28143001e)) (q (w 0x2a8c423813309b2 0x4ec41d80f31082 0x13943ec84dd106e 0x1a340728677003e) (w 0x5e34680e5077a 0x7e27d80df1035 0x12c206fc3c51795 0x396336839d091e))) (q (q (w 0x1422079c119149d 0x63201cc4a90072 0x2a406840ff8a42 0x278c491898881a3) (w 0x1a1c15441338586 0x5e00b88448277 0xa620c3c1450785 0x74474418d81ee)) (q (w 0xcc20cac9b301ee 0xd5c0cd419988f2 0xfcc288419b93c6 0x26c41c141b98a2e) (w 0x78c00742278b66 0x1a6a113c66f044e 0x474007424b8a62 0xa43ef42518216)))) (q (q (q (w 0xa4412428b8fba 0x33ba154c8230533 0x1012155c66f03be 0x22a2084c1090232) (w 0x193a198c33f0d8e 0xc3c1bb43438c02 0x232c0c287a286d7 0xc4408988a70936)) (q (w 0x1e609e8078830b 0x78c17982db001d 0xc1a188c2ef0cde 0x812194c3050652) (w 0x174422f805b0546 0xa8e0bc81a080b7 0x7e21cdc5271521 0x13b45b141f98aa2))) (q (q (w 0xf0e333877a8753 0xcd205ec66f0179 0x12440c4433586ae 0x92e334824a8313) (w 0x26521edc6711439 0x178c47d43e38ada 0x102e33b8554880b 0x3a1d3c66d074d)) (q (w 0x5ec0bb841f8016 0x2ab43c08644885b 0x11c6014885e88bf 0x5640ab812d0829) (w 0x97e12f85a48937 0x16ca258c9d30429 0x2c2225bc5d90742 0x1764472431b8636)))))) (q (q (q (q (q (w 0x1262262c6770b2e 0x27c0cc44c7822e 0x132e0868c128333 0x21bc014800310c1) (w 0xcee186833a899b 0x135641880031045 0x138a26fc565137d 0x14a45dc408b8116)) (q (w 0x13ee29684c889c7 0x14460bd851d0a11 0x145e24685190fe5 0x23b228cc1a50f9d) (w 0xc84639451d8b82 0x15562728b328a5b 0x1822c3c56b027e 0x27f2030c68702f6))) (q (q (w 0x10fc079c0f30cc6 0x106c26c443f82da 0x165c24886770ac6 0x46c21f81688923) (w 0x10fe275830f0ce2 0x30ba2dbc1df07f1 0x1e9a0a0c14109ca 0xc3c67b8141195e)) (q (w 0x219c014887509ca 0xa6c165443f887e 0xb2e08a816c8537 0x2cda2e0c72313c9) (w 0x11ec26045cd8782 0xe961d284aa88f7 0x138a2e9c6671719 0x277c2e344e389ce)))) (q (q (q (w 0x190c23e863f060e 0xe5601283948b8f 0xcde33e8351066d 0x4ea2f0c1eb0989) (w 0x138427d413b880e 0x18d41318036880f 0x4c446c40378c5e 0xcec126843e89f7)) (q (w 0xc3c4008311141e 0xfe2003c117000e 0xcf4263800703ba 0x44c63540079002) (w 0x1e1878007129a 0x2c5208bc1ed0961 0x1d2a126ca0313c2 0x2c5219dc1f9139a))) (q (q (w 0x163c0da842903f2 0x6d629388c309ce 0x1ee20fcc52f1989 0x16e409d82e70c8e) (w 0x21ba258c51b0aa2 0xb3c07d84b1069a 0x2c5428d88db002e 0xcec27687df03f2)) (q (w 0x6d60da885b0d02 0x6d429584771815 0xcfc00b41b590d6 0xc40c844283f3) (w 0x5360a682168677 0x2064338899707f1 0x16dc01042178242 0x404090888105de))))) (q (q (q (q (w 0x1fac40c84b5067a 0x341443a4101887e 0xd3c21f87eb0202 0x4064188217059a) (w 0x60e0c481830021 0xddc4f188570f9d 0x6fc21f87eb1032 0x48417982ef05b2)) (q (w 0x20c43388101067a 0x62601285c08203 0xc84352872b0a59 0xd360018470842f) (w 0x110e2b4856315e9 0xa8a238c5211385 0xb1e4f182c707f2 0x3ca0d3c1a713d5))) (q (q (w 0x9f2079c67102be 0x2045bd415f85ae 0x12c609c800e84fb 0xa4433451b84fa) (w 0x158409d452b90ea 0x47c086800e8a5b 0x135e08f84d68aa3 0x4b4448814d11d1)) (q (w 0x25c438083510252 0x300c007414d83e6 0x14462a985108b6f 0x5dc1e686571539) (w 0x10aa1e6c143021a 0x135c5dc8647166a 0x122c05583cd001e 0x25f414b43cd89ba)))) (q (q (q (w 0xd4c147861503ee 0x135e429829683ef 0x1a1c2b0817d1229 0x1586294858882fb) (w 0xc1418d828d0f29 0x3b400745c1860e 0x3b627287ef077a 0x2304183828d0df1)) (q (w 0x2040074601859e 0x240a040c08b02ce 0x50400745258a4a 0x12c20a0cb67195e) (w 0x75c171cc9705c6 0x13940a044b18932 0x2b344754141861e 0x442b181a28c27))) (q (q (w 0x34c04e847507f2 0x2a40cc819b019a 0x1072066c14500fa 0x3c1d081e3010e) (w 0xe8654f8009019a 0x21a220ec0fb0da5 0x187e43b86158052 0x402292c4e70a49)) (q (w 0x40643a852b0676 0x131a19dc43f0fd5 0x247c43541dd83ba 0xd361a6886c8c43) (w 0x2d24312845d136d 0xa443542498492 0x2ee4265800e8c47 0x37e0a280de8997))))))) (q (q (q (q (q (q (w 0x15ba010c021002d 0xc1a2b7c45b0b06 0x14ec4a745838416 0x2c21583a48a77) (w 0x174421283ec874b 0xd2c0c2442587d6 0xc0c02686f2830b 0x25d21a5c2cf060a)) (q (w 0x2172312c12703d6 0x4fc217462b8c46 0x193e52d80168c87 0x15fa32bc3b91375) (w 0xd8c0d04661958a 0x27c405b4363815e 0x42c0bb836301d6 0xbe4c6802e816f))) (q (q (w 0x11dc2398a450b4d 0x169e00587fa86c7 0x15602a805f0849 0x107e00a8011083d) (w 0x109630c856712b5 0x30522d3c0110b4d 0x26a45378665882a 0x148c29b841e8d0f)) (q (w 0x147c298841e8a6f 0x142407483828a63 0x107a1c1c4a91766 0x14d45dc450988ee) (w 0x11dc2a780ca8d17 0x1bd4270858f0b12 0x4ee33a813a8b13 0x147c33480390959)))) (q (q (q (w 0x13dc34b40398d06 0xcf400b44f78d32 0x1a4e20089fe8d1b 0x18bc31b860d057d) (w 0x1b5c38887728d43 0xb641ab8a128d6b 0x1ac0694357867a 0x147e28f869280d7)) (q (w 0x1a4e5cb8aa30551 0x1b32368c11512a1 0x1b361af856b0286 0xcac19e88ab002d) (w 0x1a4e3498830867b 0x15b454446d39066 0x1bce23089908dcb 0x190a11cc6490471))) (q (q (w 0x190a37cc3b709ca 0x23c400b4643876e 0x3fc1a080a48e07 0xe0a07fc40108e2) (w 0x32c34185630156 0x122c26e8bf1157e 0x135450a8669104a 0xd0641187f11062)) (q (w 0x18244f582ff078d 0x125c1a042ff8262 0x209426e8bfe8683 0xd04265849709aa) (w 0x209426e88310cd2 0x20c429a849709aa 0x18fc23f89988683 0x16921c1c0fb0c82))))) (q (q (q (q (w 0x208a0bac5f702ea 0x143462a43c78682 0x1aa430786270af6 0x17d4369882d0d5a) (w 0x1a8c28044018bee 0x1e6223fc67d0cf6 0xfc21681770142 0x244439484390dae)) (q (w 0x63c23f863503de 0x73407780f50326 0x20b417282e70b42 0x19ec31e85f70bea) (w 0x20c420083450cfa 0x286369857b0a16 0x2fbc30881ef0c69 0x19f42fb882d0142))) (q (q (w 0x1f5a050c6d30802 0xb9c07780fb1112 0x29fc3dd8741065a 0x19ec33e80a108de) (w 0x1b4c41684010c7a 0x28624b82a90bee 0x20c405087cd104d 0xbe2050c3c70be6)) (q (w 0x6840a1899102f6 0x5ee3f881a3058e 0x7364b689610195 0x1eec208846f1991) (w 0x20c44b681cd0196 0x14f42a189bd076e 0x125430481a71052 0x1b4c34f83ab1056)))) (q (q (q (w 0xd041de82a8839b 0x11bc37141cd839a 0xe741d341ef94fe 0x48400b43a789d6) (w 0x44e08980168243 0x30b406584c9085d 0xb6c00b43b78fe2 0xf1e3248a5285b7)) (q (w 0x100630880db0c69 0x104644b800310c5 0x1a7c05a830d0661 0xe6c46d40b58ffa) (w 0x21a42a583270dda 0x1ff425a8621016a 0xea41cd40b58006 0x23b435282fe864f))) (q (q (w 0x21840988a171172 0x72415342ff8052 0x190416a81c9930a 0x22e42a385450737) (w 0x4c463183050b76 0x6021d4c1f103da 0xf2453141818a8e 0xdf41578af70302)) (q (w 0x4c41d4834f06a2 0x6021d4c1f103da 0xd3c1a88181991a 0x7b41d482210986) (w 0xd4c0c043a98262 0xc2462182d5069e 0x4c436383a9060e 0x2e7c1a981c88303)))))) (q (q (q (q (q (w 0x23b469180510c7e 0x12fc6318c430792 0x15041d4c53b0986 0x12d442f81810c56) (w 0x28120c0c0290262 0x181c12d86310d0a 0x15741dc805b04e6 0xdf462282af08e6)) (q (w 0xd3c31086c70a0e 0x2b6457183c31906 0x208c0c085d90b2e 0xa419f8ae50ffa) (w 0x52417f86ed096a 0x177457180b480b7 0x16e17f805b0052 0x61205ac30f002d))) (q (q (w 0x7dc43041818052 0x23a40df879504ce 0x5c69182cf10a2 0xa4208896701de) (w 0xc189862b0a82 0x2bcc4c24185896a 0x12fc45e88ed090e 0xb8c09380190986)) (q (w 0x6040c28541192e 0x12d400186c70c56 0x616001805a8303 0x5a133c347002d) (w 0x22bc00b41d383a6 0xb8e178801684e7 0x5a178c2f3002d 0xbdc00b411b8236)))) (q (q (q (w 0xbbe177801685e7 0x5a092c2df0249 0x42c00b411d823a 0x41e08380168217) (w 0x5a176c2ed002d 0x19c400b42f78cd6 0xc3e337801685ff 0x5a186c30d002d)) (q (w 0xb6400b41d783ae 0x7660ec801685b3 0x5a0efc1df002d 0xb7c18a41e383c6) (w 0x79616f81e4862b 0x5a0f4c2df03d1 0xd2400b402b8056 0xd1e50f8016867f))) (q (q (w 0x5a1a4ca9f002d 0x2b9400b442d934a 0x11fe46d8016885f 0x5a243c949002d) (w 0x2e5400b44cb96ce 0x140648d801689ab 0x5a283c7ff002d 0x25bc00b41b38366)) (q (w 0x168659880168a8b 0x5a2ddccf7002d 0x88c00b462b916a 0x19ae50880168447) (w 0x5a337c2df0eed 0x166c00b40eb81d6 0xac615880168b37 0x5a03bc077002d))))) (q (q (q (q (w 0x16ac00b4225844a 0x19c616f88988b57 0x5a371cc83002d 0x241400b47239226) (w 0x1d364b180168e87 0x5a1edc3db002d 0xb7c37640bd817a 0x126624c80168ddb)) (q (w 0x5a13bc2df04ed 0x103c00b43898712 0x6f60de8016881f 0x5a198c331002d) (w 0xb7c06e436b86d6 0x89e113801681bb 0x5a128c251002d 0xaac00b43118622))) (q (q (w 0x10fe21f80168557 0x5a263c4c7002d 0x50400b44b18962 0xcee19d80168283) (w 0x5a003c007002d 0xe8400b41018202 0x7760ee80168743 0x5a079c0f3002d)) (q (w 0x108400b40b7816e 0x5e1ab80168843 0x2f6216fc2df074d 0x344a1abc3911282) (w 0x165c25b4391825a 0x165c2ec8671074f 0x15742c544b78dd2 0x191c031455d88e6)))) (q (q (q (w 0x8a4517892910de 0xdf415782c11896 0x17f41fc882f19ae 0x27d434f88010686) (w 0x18e36386990be6 0xf8466b834f1165 0x199c13f827507be 0x154c34b84f70b16)) (q (w 0x934031874b0d06 0x262c19581bf0d32 0x14bc2ae82cf1156 0x932031c6c710b6) (w 0x157403187df09da 0x187a031c6c70a5e 0x1b1c2b88063036a 0x210c2eb886e80c7))) (q (q (w 0x162c29c845508b6 0x1d2c3a684731302 0x209440085fd0bfe 0x7e44fa86990b36) (w 0x1b1c28086830ca2 0x1aa430383d6836b 0x11dc4c0858b0a72 0x1a64301874d1406)) (q (w 0x19e432881f913ea 0x1d2a114c6c70a02 0x21bc11483430aba 0x187c0da834d12d2) (w 0x140423f88250d06 0x1b1c40080630b36 0xc1a031c52b0a5e 0x1c140b241b58086)))))))) (q (q (q (q (q (q (q (w 0x14cc20f422986fe 0x1944fc424d8a42 0x272213fc2cf060e 0xd4413f434381ee) (w 0x9fe0e281c112e2 0x16da1bfc4730a11 0xc9409d43d78692 0x4ee2ab858d06fe)) (q (w 0x1684113865f1799 0x103c1f283ef00b2 0x89e2a08ad480b3 0x3b61de8c1f01d9) (w 0x17743be82a10d7d 0x196c2688bbd0c32 0xef433b84cf0cbe 0x122c26e88b08543))) (q (q (w 0x46413b85b487bf 0x46625484ab0cbe 0x9de5dc810d07fd 0x16da1f0c47709b5) (w 0x43608684e11772 0x3c4ec854f0029 0x17c432484ab073e 0x43425686470306)) (q (w 0x14a427083e10916 0x310c22484c2802b 0x60e131825e821b 0x1ff402d836710d1) (w 0x604434425f861a 0x97c3ee823f0a96 0x60642d81f90ffa 0x49c579801914c9)))) (q (q (q (w 0x1e463582cd0f46 0x2d449582730e46 0x1e617b885b0792 0x17cc28583890d35) (w 0x11bc5b9857b1256 0x2d403c87c1147e 0x60441181f905ee 0xcfc14d40798282)) (q (w 0x1e44af838106f6 0x2d43fe81f90302 0x5a203cc8670282 0x132c13e851b0366) (w 0x60403c88de8303 0xcc442e8541016a 0x216a03cc0b50ffa 0x314203cc0790282))) (q (q (w 0x4141ff4181819e 0x198c42441b38222 0x2d408d866d05e2 0xa544b8423f8d1a) (w 0xd9c43a425f8522 0xd5213ec8771002 0x8a2123c2470e92 0x7cc07789ad024e)) (q (w 0xcac1ac886f10a2 0x200443a86c306f6 0x9f4412887706be 0xdec36188748453) (w 0x21dc114868d06be 0x9f634886048453 0x78c4a688fd0f5d 0x9cc34682db0932))))) (q (q (q (q (w 0x2122148c30f0226 0x11843754295822a 0x13c1d983e70eba 0x17244d685430756) (w 0x18240f98843196a 0x109c1dc8b148537 0x176416f83eb07de 0x12341e9829b10de)) (q (w 0x20944008871052a 0xa6e27587d3073a 0x7842da82810079 0xdd4156831e807b) (w 0x13ac1fc816d0342 0x21bc4b5887a83c3 0x11f44d681f306da 0x49c0b342818916))) (q (q (w 0x18142da83b50502 0x19b432f803d092e 0x188414d88768503 0xd0414088170006) (w 0x2b5c10381e10756 0xf432a865b0916 0x4241c2866d0cbe 0x115c22a84590776)) (q (w 0xfbc2ec83fd07ce 0x1f4c1e9868f09d6 0xbca0f0c009073a 0x7840f180bd04fa) (w 0x4241c28163007a 0x198c33683fd0776 0xf4c27583e70cbe 0x2f61ce87d30012)))) (q (q (q (w 0x123405e85330b4d 0x2f61ce87f90fa6 0x268c1fc86bf113d 0x195401e88751102) (w 0x142c23083d30cb6 0x114c0048363094e 0x19b41ce865f08a2 0x1f4c24684270b4e)) (q (w 0xe1a01ec48b017a 0x13ac253803d18ce 0x1fe43e9800907a6 0x113c2d3403d873a) (w 0x177c47183eb0852 0x197c275839d0cda 0x1f4c00483d3091a 0x4641254109817a))) (q (q (w 0x19b42d385310852 0x1a6a0b1c48d0cb6 0x196c29a866d0232 0x209449687c28233) (w 0x11d408c85f30006 0x13ac1ce803d02c6 0x1f4c05e84610916 0xf614a823f0212)) (q (w 0x169a05ec5190fd5 0x275a084c48f091a 0x4c4658897b0a3a 0x2c5a08cc0f70a82) (w 0x276c25e41638ca6 0x78629f860b075a 0x107a103c54111d9 0x1824476423f88ea)))))) (q (q (q (q (q (w 0x97c355424b8a82 0xa062998b4284fb 0x141c3eb86dd0d2d 0xd0441187b50d8e) (w 0x11a428183b2852b 0xa6e304862f1262 0x209c14d85f31a29 0x69c33c8051052a)) (q (w 0x20944168ad513d6 0x208c01488310cce 0x4fc1db41a78682 0x69c369429589ca) (w 0x26408e8192834f 0x2fac3a380e68537 0x11740f58b390836 0x314426283bd019e))) (q (q (w 0x17642cb82a90cee 0x20ac369869f0682 0x176424840e7834e 0x10d40d141a7877a) (w 0x106c26c865b0d36 0xf0c065845d0672 0x165c29c87f10cce 0xa941de85d90cee)) (q (w 0x39c0d384c518a2 0xd3c1a541a79062 0xcc607d834a85bf 0x29ea19cc4831999) (w 0xcfe30484011986 0x36e06d828514f5 0x10143ad88110375 0x209a0ddc7210e56)))) (q (q (q (w 0x1184237834b93aa 0x1cbc517862f057e 0x182465a87210376 0x20b425a83411046) (w 0x18bc65a84048377 0x18240dd83f1087a 0x10f45bb85ee8377 0x127c1ca84a086c7)) (q (w 0x2ca42e587510c7e 0xd2c1b3c6090ae6 0x17e4131863508c2 0x18241b184b5105a) (w 0xd9a131c3411046 0x11844ea882708d2 0x20b41b182630c5e 0x18241a08823096a))) (q (q (w 0x13f41a986aa84c7 0x10f45178417109e 0x98c0dd833f01b6 0x20ac07385990c12) (w 0x10dc26440db834e 0x36c36940e7879e 0x36e1a088230532 0x69e4b8804d1181)) (q (w 0x1fc406684d50741 0x36c2858a0b0f76 0x2d1c3ac81ac8377 0x73c415870b0c12) (w 0x18ec31f838b096e 0x6c40df8265004e 0x3ec20e84a1094a 0x36c28585990376))))) (q (q (q (q (w 0x20941a088230da6 0x190c29b41bb8cce 0x6ec3eb84e504c7 0xa4418882501b6) (w 0x20c20ddc3411046 0x209c06d82998a5e 0xf444ea40db8376 0x2e4c09f81670036)) (q (w 0x6e601829909ca 0xe2c07684291a29 0x193423e80ef0946 0xa545e088d10102) (w 0xef433b84e5027e 0x20c41a088230fde 0x24c4050814081db 0x125448085cb0a86))) (q (q (w 0x164c25a882d0c12 0x36c076882b1052 0x6e369801b104e 0x6c27282631061) (w 0x18bc22387268037 0x1d40f786df0afe 0x184c02184190a1a 0x3b652c815302b2)) (q (w 0x164c0cec6090339 0x7be2318c548377 0x2a6c416857f0d5e 0x36c414817514b2) (w 0x20ca131c3411046 0x22e214ac69310a6 0x20b45ac82fd18aa 0xd0441180db1052)))) (q (q (q (w 0x15cc14a86348697 0x2ca465a89110696 0x20b40ba82630a86 0x20cc54d80db1052) (w 0xd044118a590d26 0xc12131c01b0fae 0xd2e16a830315d6 0x5ec29b80c90265)) (q (w 0xd243dd8a3b0de6 0xfe44188b730c6e 0x25e412e81830396 0x1a9c1a58911054e) (w 0x6ec0e687f10a72 0x181c06d8829096a 0x183c39387170c22 0x2a6c52c882d04c6))) (q (q (w 0xd0441186931066 0x168c24e80ec8193 0x25fc2be857f0c4e 0x20a441682630192) (w 0x1f5c1a0882301b6 0x3e424240c98036 0x25fc2bf862701da 0x18e457687670c82)) (q (w 0x175c0f58a591536 0x16440e686770c0e 0x1f5c0dd882b0192 0x12d434988330036) (w 0xd0441180db1052 0x1a9c18140ed905a 0x181c2eb81eb01da 0x6ec4158677039a))))))) (q (q (q (q (q (q (w 0x20b425a86931066 0x20a406485910c82 0x3b61a0882301b6 0xaec23089910f75) (w 0x25e4318862f055e 0x32d41a48c5506a6 0xe0c57680ed0d56 0x2a6c52c80c90c72)) (q (w 0x20cc06d8829105a 0x1f5c1a088230d26 0x17dc15f40c98036 0x1ccc31a862f052a) (w 0x6944168b270aee 0x20a434988331202 0x6c3eb80c901b6 0x2841a4899081db))) (q (q (w 0xbe431a862f055e 0x36c414883112da 0x1aa431c81a50f76 0x6c3eb80c901da) (w 0x5d40f786931066 0x1aa435786390cf6 0x20a4416890101da 0x3b6349883301b6)) (q (w 0x278c07cc685002d 0x5d63f883490de6 0x10740d886b10f29 0x15e4418817501f6) (w 0x208c0d287bb105a 0x6c3eb80c90682 0x1a4c41980ed0c22 0x18dc0e582be82eb)))) (q (q (q (w 0x20a41c180a10b4a 0x2861a0882301b6 0x2841a4829b0f31 0x292c4188735068a) (w 0x20b40ba857b0a16 0x1fc40d287bb019a 0x1f5c06483411046 0x3b4308860f0036)) (q (w 0x2642050c6931066 0x64c0c8813301d2 0x14dc17c80cb013e 0x28ec418834512da) (w 0x3b430380a10a72 0x3240d287bb039a 0x6e00d87d70fe2 0xa642c486c71061))) (q (q (w 0xd5a00dc01b104e 0x6c15440a181fa 0xc434401b8682 0x3263c488770052) (w 0x125c065c02900c5 0x22843238972819b 0x36e06486810a5e 0x1b1c2c789e106fd)) (q (w 0x334363832709da 0x1f7c001828a819b 0x1bd457d40cd819a 0x3343da84e10fee) (w 0x16c03140cd8d8e 0x3363c480cd01b6 0x22da06dc6c71306 0x163a074c4e70a2e))))) (q (q (q (q (w 0x149c363851f06fe 0x36c07484e70cd2 0x6a066c0cd0d8e 0x153434b40db8626) (w 0xd4c13e40e98d2a 0x1edc51c8d2881db 0x5ee3038bc482eb 0x60e094812d0d95)) (q (w 0x26b41b280450651 0x1dcc38587150306 0x1761de805c8363 0x1f0a0d8c2cf0361) (w 0x201a0ddc7c10052 0x73633385f3068a 0x10c4361803d161d 0xd1433488d3100e))) (q (q (w 0x7bc18a82f483df 0x7be1a286c30412 0x26c0f98c5317dd 0x1adc31f8673099a) (w 0x234c28585370942 0xd7c1a681c10cce 0x21c44e0885111d2 0x7bc42d83450d86)) (q (w 0x7cc0da80728137 0xabc2668d2516e6 0x73435b837d0ce6 0x21ac3618801035e) (w 0x3d407e80cd068a 0x216c04d80fb059e 0xb7c35b41af83de 0x21b45d384cd0ce6)))) (q (q (q (w 0x3ec3618537035e 0x29c0f7885b0136 0x1b0c1a2809b01de 0x2d434f82288137) (w 0x5b4079894c814f 0x21da079c11b02d2 0x1c3e140a7814e 0x19ac285857b08de)) (q (w 0xa44400811300ee 0xcbc19b411b816a 0xaf45b989790bee 0x2c9c003873f0f86) (w 0x62c327816f071a 0x1af40df81170a16 0x216c166801b0cd6 0x44c1398077044a))) (q (q (w 0x46c29e85430b56 0x21c443a82f703f2 0x2d4148886d1002 0x13a40794007814e) (w 0x2d4003886b00c6 0x1de11a801a800f 0xbc2079c68d05dd 0x6a08bc2f703f2)) (q (w 0x504003411b83b2 0x50613381dc800f 0x45a0b7c4e51005 0x41e05a810705b6) (w 0x202a0d7c1e3098d 0x4f447e41b58a72 0x2d40e6c00f027b 0x764083843e83b3)))))) (q (q (q (q (q (w 0xa403c861e820f 0x1c25a83db0d92 0xec1fc80b506f6 0x12640db81070282) (w 0x192432e82f0800f 0x2d408b843e8077 0x62c0cb816480f3 0xae0f386bd0056)) (q (w 0x9bc01581af0399 0xd7c35f84b106d6 0x126405a803b0562 0x2e02015c07905b6) (w 0xd7c1b58a0f04de 0x12640db80b50962 0xae015807905b2 0x4f427685bb001d))) (q (q (w 0x1c03c82db016a 0x1e089868d0056 0x6a015c07f0035 0xc64586403b8462) (w 0x15a42b18ce280f3 0x2fc401c84c880ff 0x337201cc3bf0916 0x54c0ac8129025a)) (q (w 0x1414213800a816b 0x64c0c58add01aa 0x2e04c837106ea 0x63a06ac3530865) (w 0x266a083c1770216 0xf1c34d410b8d02 0x45e01484108227 0x1fa09ec2dd0669)))) (q (q (q (w 0x19d4296407f8ab2 0x62e2f482168283 0x15ba08fc11f0749 0xbfc21041978d66) (w 0x6de3398424835f 0x4ea0e6c5670541 0x17944a3413b89c2 0x4e00980b683b3)) (q (w 0x39a030c56500c1 0x7140bf40b78796 0x5fe162801a81cf 0x6a0e9c1d30035) (w 0xb2400d41dd8582 0x8962ed801a842f 0x6a118c5df0035 0xc3400d42358bba))) (q (q (w 0x246048801a84c7 0x6a049c0930035 0x1ec00d40898112 0x20e041801a80f7) (w 0x6a0ebc1d70035 0x7fc00d41fd83fa 0x806100801a83ff 0x6a0eac1d50035)) (q (w 0x23400d41db83b6 0x8b6116801a811b 0x6a115c22b0035 0x8bc00d42338466) (w 0x81610482048037 0x7920f3c20903cd 0x82418a41e58412 0x8be13181008413))))) (q (q (q (q (w 0x3dc0aa801d05d1 0x99e17f82f2803b 0x26b2079c12101e5 0x18fc0988bb10b7e) (w 0x1fac00187dc84df 0x12d437684cc84e7 0xa2e01181ce84fb 0x5f2148c42b1771)) (q (w 0xf7c1488b570a42 0xa56310888082fb 0x14dc14f82571741 0xd144d586b706fa) (w 0x190454c84f084af 0x7cc6678ac90c0e 0xf0410085d08533 0x165c0ed89b0853f))) (q (q (w 0x24c0b541db844a 0x2202112c0db02d7 0x9447442a1923e 0x1ec5a24025804e) (w 0x2a8c3104027813a 0x96c0e9807680f7 0x5ba02bc1fd00ae 0xa9e06d816f8126)) (q (w 0x1a2430d817f04b5 0xaa635c86bb06fa 0x158202bc0570459 0x16ba116c55f09ce) (w 0x75633385ff03aa 0xae0158089001d 0x22613a827b00ed 0x233a12ac26104a9)))) (q (q (q (w 0x137c20f42758882 0x13d44e2427b87c6 0x1b0434084868563 0x27c056841e8577) (w 0xbd2056c0d101a6 0x34636180db068a 0x3aa160caa31101 0xd7c1bb817f03ba)) (q (w 0x3ae00482630d1a 0x13c2162c00910b1 0x49c67d42c98c0e 0x111c13a81ce859b) (w 0x282c5f9870b1496 0x4a405a81830db2 0x5640a981950086 0x22ac4c5826501f6))) (q (q (w 0x137c372841e8087 0x9441df8bec84eb 0xb7617182ef0cc6 0x8a216fc38d1949) (w 0x36c34f8029054e 0xbd6366800e8453 0x85c45280ad001d 0x504085841e85ef)) (q (w 0x2436183dd0cce 0x1b0c10b8ade8217 0x11bc27c4141868a 0x3ec0218195016a) (w 0x2d623c823e8087 0x10c05e809105ee 0xd7c36680610fd6 0x224a030c6751546))))))))) (q (q (q (q (q (q (q (q (w 0x8a416080611546 0x2b7c361852a80c3 0xcac0d287c3042e 0x1f7c43788ab0086) (w 0x188c03082290052 0x4ec031404380c2 0x10e02186c50052 0x42a030c21706ed)) (q (w 0x10c075410b83f2 0x50450587c08087 0x2284068850b0fba 0x10c43380430cce) (w 0x219a0a0c04310ba 0x10c0a08229819a 0x8fe06888668283 0x77407486471249))) (q (q (w 0xd7c1a28adf02fe 0x50443386810d86 0x24bc20f40438086 0x24c2728b57039a) (w 0xe1a074c3bd046a 0x289c017849300aa 0x138419283bd00ba 0x199c29b8a32805f)) (q (w 0x17636181b70012 0x1fac0d8801905e9 0x1664262805d0402 0x6602180e90b72) (w 0x1cec0f58c530659 0x49c17e89750283 0x28454585c104ca 0x1fac44588ab1332)))) (q (q (q (w 0x6455182cf112e 0x3a411a83bd0d3e 0x85c3e140198086 0x2a0429c8adf17e6) (w 0xd6406887df06be 0xa4295886b0d86 0x6402186730012 0x5b409c802a8033)) (q (w 0x8d4017402b82d2 0x10c00c80cb0012 0x20c046800e8033 0x6600c80ea805f) (w 0x2a8c433408d847e 0x219a074c01901a3 0x234074885b0dda 0x91200cc0190086))) (q (q (w 0x236360857111be 0x26a00cc01901d5 0x3a600c80291546 0x134432d83ab0531) (w 0x13942b5867509a6 0x1dc209cc701024e 0x3741a18129025a 0x19d42e382cf0fd6)) (q (w 0x15ac0f98ba70e02 0x224c00c80e90272 0x3d44cf413981d2 0x3a409c852a82d3) (w 0x5b610482c48273 0x10220d8c5870271 0x6ce29b82750366 0x53a0dbc20d11d1))))) (q (q (q (q (w 0x2d2c31a41cd84aa 0xd8450742198432 0xcac3e7812706be 0x23a445588d50b82) (w 0x1fac06e8a8b112e 0xb3c004869f1546 0x37600c81b10412 0x86402f839904f5)) (q (w 0x181c30d81eb040a 0xef462884c50bb2 0x21e41af8377055e 0x19bc45589c10656) (w 0x6c410480dd0fc2 0x5b202fc1390032 0x17e02f80190362 0x3762cb85d90785))) (q (q (w 0x3a42954139883e 0xd3c164405f80be 0x3a60f9830919da 0x2a0a0b6c05f000d) (w 0x9b442785fb0f3e 0x6c631a863108c6 0xdcc25a810b0041 0x17c00c816d0d3e)) (q (w 0xb34074410b80f6 0x4a43b840e98cea 0x6fc17980ef02a6 0x8664d48a6f042a) (w 0x8fe007891517d9 0x8fc08e80870015 0x28f456f83770017 0x196c32e8219055e)))) (q (q (q (w 0x7cc36685c701d2 0x19d4004835f067a 0x8418785991126 0xdcc25a810b1102) (w 0x17c00c816d0d3e 0x278c0058ade810f 0x3a432d8689141e 0x2f41af868d0d9a)) (q (w 0x17c33a8009010e 0x224c440801902da 0x1a7c0858a8b0216 0xdcc02e80208017) (w 0x12d402f80190d3e 0x17603d800b02da 0x131430d8cd90409 0x1a7c545835f18a2))) (q (q (w 0x22043f584b50042 0x17c0b6800b00ba 0x28c4179400b8032 0x2411f405d823a) (w 0x2c362813a80f7 0x21e12883108017 0xa0a074ca690bad 0x42e1a281df0bfe)) (q (w 0x14da043c68d010d 0x14ac23f82230ada 0x1a7c05387df0042 0x2c435805f0012) (w 0x2c06580190052 0x6ca02fc0d10017 0x66404f84790186 0x23e372808f04ea)))))) (q (q (q (q (q (w 0x18c4053c4690bf5 0x33c40da874e8187 0x18d42f9860706be 0x1f0451f846f16e6) (w 0x1b0c005801910ba 0x278c25d825681a3 0xccc56f808f02b6 0x3441af86c3068a)) (q (w 0x23e005800910ce 0x1f743aa827d10cd 0x2c42d8019011e 0xd7c21640d180be) (w 0x219c45d87c10d86 0x34442e885b0012 0x2c02f808f0fba 0xc2c175408f8032))) (q (q (w 0x346231846914fe 0xc2418382d5048d 0x2c046808e823b 0x216c3aa827c811b) (w 0x2343ee801900be 0x23c43382bb0016 0x288464c400b8016 0x364183401980de)) (q (w 0x1c3f1405f85ae 0x236330858080df 0x5f448a89350991 0x241ef84dd0522) (w 0x26b2047c4dd099e 0x19d404740d985fa 0x23e2b5800b0916 0x154213827707b1)))) (q (q (q (w 0xef457c83eb07ca 0x156004839709ba 0x4ee474879510a1 0x1aba0adca930c69) (w 0x56a0b6c35304be 0x1b3a0adc34f0d4e 0xcc437884a5004a 0x5a416781a7026e)) (q (w 0x5a606d8376826f 0xcb203cc07917dd 0x5f617382e90382 0xba20ccca4908bd) (w 0x4920d9c2e70f56 0xad431a41b582ee 0x102404c812483bf 0xddc129813d0266))) (q (q (w 0x2660048345141e 0xd4c1478cc309ad 0x4f614e8402824b 0xc6004831f0061) (w 0x96a10ccc2d083d 0x241fc42238012 0x9160048872847f 0x257a129c0091245)) (q (w 0x244f142578012 0x9b60048a0e84b7 0x1022108c0090421 0x241ea42758012) (w 0x9ee004840a84ef 0x66a099c0090265 0x241e9419b8012 0xa3e00484068507))))) (q (q (q (q (w 0x162148c009058d 0x2405b40598012 0xe60048038816f 0x15a14cc0090551) (w 0x8fc1bd40098012 0x87e10f822280af 0x15e122817f00ad 0x94a008cbff0021)) (q (w 0x1b1414c86bb0c36 0xb3c2ea42998ce6 0x192425942a98262 0x7460d281d0856b) (w 0x91402b81dd04a5 0x9160bf822280af 0x292129c4eb0595 0x2fba052c5fd0bfe))) (q (q (w 0x8e4563425584aa 0xd60c981db006a 0x8b215dc53504e9 0x186448b422d8d8a) (w 0x89c18089448583 0xf444542278496 0xa8c111424b8fd6 0x46608c8ae68547)) (q (w 0x1c5c12081fb18a5 0x4a439b86cf065a 0xb1613285c10306 0x366392825901b1) (w 0x496167825f0249 0x23040b982fd0ded 0x348c1a883230a7a 0x3c44b280230cfa)))) (q (q (q (w 0x48a0b9c2cf05ce 0x3c45a9812384d2 0xb3c4b282e70046 0x96613089868047) (w 0x16543228cc10911 0x1692134c1cf0e16 0x1cd43b042c78bee 0x1b2402b42c9857e)) (q (w 0x9d41ad80988597 0x47e08f800e8133 0x21d213ac4cd1125 0xb5e04782cd972e) (w 0x21d2175c0cd112d 0x1e441a42f5819a 0x9160ee824485ef 0x18bc31884611595))) (q (q (w 0xc0e06687ea85f3 0xc2e44a808f10dd 0xc3644f808f10e9 0xc46435808f1105) (w 0xc4e438808f1135 0x4c447485c110a1 0x2140a64315859e 0x19ec2a4408583e6)) (q (w 0x214413288e8829b 0x2594145885084cb 0x1f2462887c68517 0x2fbc145431f8f86) (w 0x2f0a191c7250e1e 0x15d43bc84a50ed2 0x9407b87170e3a 0x69c63881fb032a))))))) (q (q (q (q (q (q (w 0x5cc29e8abd12e2 0x14a012cd2306a2 0xc8a0b9c1510296 0x12046654025804a) (w 0x1de43c586450a92 0x7ec38b871d0e36 0x111c55e8971034e 0xb446918351196a)) (q (w 0x9601283230cfa 0x150c3188469109d 0x5b442981250cf6 0xa8a076c61101da) (w 0x3b40124323847e 0x17bc20b88d681db 0x184442981250c62 0x3541a9867b0d5e))) (q (q (w 0x9430880ed01ab 0x6cc0d382c4804b 0xb3c474885117b2 0x25c40d38c7081db) (w 0x25e453f8636824b 0x33045778636864f 0x168c31f84fe8653 0xe4c19486270af2)) (q (w 0x2fcc15f832707e6 0x1d5c30786a70d46 0xc9e390872f0e56 0x240401b8b271509) (w 0x1140ab832703a2 0xbf44b28171135a 0x1c9406c8bef0df6 0x4941a8872b0e52)))) (q (q (q (w 0x3b407d80f701e2 0x108a0e8c025059e 0x18dc32280bb0b3e 0x24444bc876908da) (w 0x18a406040bb8e52 0xe4c31f85a30c4e 0x2ec1f984ff012e 0x1d5c30786a70d46)) (q (w 0x25e39486e70e56 0x2ee488897903e9 0x2fe31780bf0c61 0x19ec354801f0c89) (w 0x62c322401f8176 0xfd42338769089a 0x2fc2fa859d003e 0x55c0d5809700a2))) (q (q (w 0x5c44d6804b008a 0x1c1c17e89650372 0x3645f787850df6 0xd4439587290e4a) (w 0x3ec07b80f1024a 0x54a00fc2cf01da 0x12943b6404b8b7a 0x2ee57782e4812f)) (q (w 0x21aa05fc64105c1 0x7c01240c185ea 0x8a442e401f83a2 0x54e23781de81b3) (w 0x18f439f832d05cd 0x2374219893f0eca 0x15dc09541718482 0x2f6431e86410d52))))) (q (q (q (q (w 0x56402580748257 0x12e59485770dc2 0x19ec17389d114fd 0x4ac02586a90c7a) (w 0x9040b882870c6a 0x12e30881531202 0x1260268049052d 0x55c0228041052d)) (q (w 0x106046862d0092 0x330c31a828900a5 0x1040a8814b0aee 0x168c456875d0762) (w 0x62431c83fb0ece 0x2374219893f0d5e 0x10607d86111202 0x2ec35281730a29))) (q (q (w 0x1dac05f832d0762 0x62439f88ad0eba 0x3ec3b283fb0ece 0x18d42318a7901e2) (w 0xa3414982870c62 0x904480804b0082 0x7c30880d50c22 0x4059401f804a)) (q (w 0x1c3438f82e9039e 0x7643d287ad05a2 0xafc15b40018c2e 0x1c643c987310bf6) (w 0x25c40d381fb0e2e 0x41f8844717e6 0x416781b28003 0x18c405386348003)))) (q (q (q (w 0x1e4c39882bf004b 0x65438b8719034a 0x314c096812503f6 0x21442e081290366) (w 0xb3c000813b11d2 0xafc2fd8b2a8003 0x11a43c887a10e62 0x1c4c387846f08c6)) (q (w 0xa2c4b282690e16 0x494123814f0642 0x407d80f701e2 0x30844344001859e) (w 0xb5c005404190ee 0x11607780fb0082 0x6186800101da 0x30404780c91105))) (q (q (w 0x65466e4049861a 0xa14061404b82b2 0xa1c012404d9986 0x1cf43ce804d12e2) (w 0x90412f8851065a 0xb12000c0490002 0x21445ec84b9025a 0x11400082cf11d2)) (q (w 0xba000c01f061a 0x156426783ed0926 0x19dc270832506fe 0x21b200fc3bd046a) (w 0x3a012c88d011e 0x6a022c1db01ca 0x254420f404d8122 0xb4a029c5690ac6)))))) (q (q (q (q (q (w 0xce44d68365003a 0x2c8426c8863024e 0x191423e86a90a72 0xc4c16783bd0cee) (w 0x17942f3888f10e2 0x600085e90486 0x26b40f584c50885 0x11742b4832280eb)) (q (w 0x314406781d503fe 0x107a053c597098a 0x2c842b4856300aa 0x138c07f837e80ab) (w 0x3bc29c847b0982 0x14ac5738131021a 0x9d411a81190542 0x85c02640b3896a))) (q (q (w 0x259415081bf017a 0x130c29c82a90532 0x31c405c805102ae 0x26b41a781eb051a) (w 0x4c468380f701e2 0x227c11a811715ce 0x9f425a82750166 0x308443040018002)) (q (w 0x994026c0ef01f6 0x15205dc8930173 0x116c1514055846a 0x31440cf81ff08ba) (w 0x8d433b8597098a 0x16440bd40bf877a 0x72c4b285a504b2 0x2fc42f80c38bee)))) (q (q (q (w 0x99407d8055047e 0x2ec11a808f04ba 0x187409c40558002 0x3c00d829f03d2) (w 0x299c0ee81ff005e 0xd141088471006a 0x6e29a823504ba 0x216a01ac2cd10ed)) (q (w 0x99407780fb0036 0x15413a86ed0002 0x222c0e582c68037 0x31dc126863f008a) (w 0x7ac63882c1007e 0x4c407b80f1135a 0x8d411b82cf15ce 0x9d4059889f0a56))) (q (q (w 0x402a801b10ea 0x19fc2ba80968003 0x24fc46e8d230352 0xbdc36b86d9000a) (w 0x21ec094830117de 0x82c066815902aa 0x9fc1c882e7041a 0x270447481c500ca)) (q (w 0x12d4447830b009a 0x2fbc45f4005859e 0x14e403a8ab11a46 0x2be45908bf1024e) (w 0x1ea00dc065059e 0x81454a800d08fa 0x7ac152845b04fe 0x31441d385d9033e))))) (q (q (q (q (w 0x23c2cb8667098a 0x360df83bd0cee 0x4a46918a5d0ee1 0x217c2e08bef024e) (w 0xe44173800d110e 0xef433b89c111d2 0x6c167834300ca 0x181c03c8964808b)) (q (w 0x218c0328c51001a 0x3600d804501f6 0x26429c8a3b0a6d 0x1e43e08d230c0e) (w 0x71c45f885717de 0x3ec431800d10be 0x824167804501de 0x1400d8065077a))) (q (q (w 0x12e4693400d8002 0x125c57c81270082 0x23c25a8313059e 0xbf40a084c48037) (w 0x262c4e085c1004a 0x6c43480fb1156 0x12d404783430626 0x4002800d059e)) (q (w 0x9b41d185d6800b 0x8543e0860703d6 0x308411f885704b2 0x25941958261077a) (w 0x82413280ef01f6 0x2e433b81c104ba 0x2a22002c0050002 0x15a40d1400d8ad2)))) (q (q (q (w 0x6e628818108ba 0x2cd40a18563023d 0x2be459084dd01be 0x222a022c6770916) (w 0x262c4e0827f0bc2 0x225c022886701f6 0x444984b5061a 0x6fc5504005800a)) (q (w 0x1164e088e910da 0x69415e846f018d 0xd6c136404d80e2 0x5e402687c30576) (w 0x14d40c9818f012a 0x82402280ef068a 0x267411f40458dda 0xc5c2cb85d904da))) (q (q (w 0x1e540df886d0f86 0x262c4e088d50656 0x11442d80fb1156 0x403282090182) (w 0x1413a86ed10e2 0x13604d8876808b 0x9d400080450dda 0x34ec1034045800a)) (q (w 0x4d4098897b0686 0x42a0826b059e 0x156022800510ea 0x4c44d681b71931) (w 0x27a4238841e80eb 0x149418e85290656 0xd4403a80ef01e2 0xb3c68380650686)))))))) (q (q (q (q (q (q (w 0x21d415084e7112e 0x1402a80010a56 0x2a844454055808a 0x1d64b28161037e) (w 0x1d418d80d104a9 0xd0c4d6853b03da 0x416781350262 0x21d4295889704ea)) (q (w 0xa82000c045000a 0x21d42958001045a 0x11402a889f000a 0x8c12c80788003) (w 0xb3c0fb8609196a 0x15444b68010800b 0x125c04780050082 0xb22008cbf109ba))) (q (q (w 0x13e453a81ad08de 0x8f412185e50bce 0x46000801107ee 0x3ec23785770095) (w 0x218c27c83390b9e 0x142f485e71562 0x440008023859e 0x258439c841e8083)) (q (w 0x6943e882170122 0x11601286b5032a 0x182c53e85850c69 0x2f0c2408a4914fe) (w 0xb3c14e82df16a6 0x164c07d82651156 0x60c39680a10db2 0x4a44b680450142)))) (q (q (q (w 0x22ac13284b9025a 0x104189886901f6 0x4008808f059e 0xd443880048023) (w 0x187a01ac0110002 0x4401a800b0046 0x61430f40118002 0x4425a80030016)) (q (w 0x21dc62c80248023 0x7bc0018ba7010a 0x5f2011c0110002 0x3ec45587370632) (w 0x2141a188690306 0x2c1678d090e02 0x64445281b4806b 0x107c04f81930266))) (q (q (w 0xd1405a800d0a6e 0x11a40d8400d92da 0x182403c82b3067e 0x4401180348083) (w 0x45c43840118002 0xd6005861e8047 0x13440a1868b001d 0x137403f80390156)) (q (w 0x182403c403997e2 0xb3c455826503ee 0xe601c80d901f6 0xe4022c2eb10f9) (w 0xa400182288073 0xe4025c6210182 0x4402584b50092 0x225c00240118002))))) (q (q (q (q (w 0x282a002c0110002 0x17d455286a112ba 0xd540e6823b0516 0x78453f83fb01e2) (w 0x14ec1378d0710ca 0x6343a2872f115a 0x4c400e86d70e22 0xc5407887e9059e)) (q (w 0x4002830d112e 0x8b4440401d8022 0x1444f800b003a 0x11bc062401d8022) (w 0xe603881a5057a 0x2294007807d0159 0x1d605a825b00ab 0xc3400087550039))) (q (q (w 0xf32000c011000a 0x21a2002c4dd00a6 0x144420f40118016 0x14944f482b50212) (w 0x15200ec52909ce 0x41814053816a 0x107c32388f280ab 0x15a42b1820f049a)) (q (w 0x122c00283cd0aa2 0x8d4053400589ba 0x50c01783e880f7 0x93c34d84d90852) (w 0x67c32c864b0cbe 0x8d44b68ce7083e 0x2c9a03fc3bd0cee 0x292c02386a71202)))) (q (q (q (w 0x1b54394872b0dfe 0x2302023c35106a6 0x10e402389710c4a 0x30c1a287e700fe) (w 0x1fac1de807b0fc6 0x1543f080050fba 0x8d43ef808f0fda 0x3bc071407f8002)) (q (w 0x67c09d86590c96 0x15a4691816d19ce 0xd1403d807f0a72 0x1f9c11a8677077a) (w 0x1f7c04787ed0fd6 0xc04300407b8002 0x43f3855b13ee 0x1c2c145407f8c12))) (q (q (w 0x1e665a80790daa 0x1e412c812305c9 0x3f407a833100fe 0x18240fb8cb50276) (w 0x1f9c167807b0fca 0x143ee808f0fda 0x9ca03cc0010fbe 0x403c807b8052)) (q (w 0x1c045838cce80f3 0x1543f0407f9086 0x30843f540558002 0x1ca042c0010fbe) (w 0x11bc10a821b03e2 0xddc12a82af00e7 0x824198834f06a2 0x58419581c700ca)))))) (q (q (q (q (q (w 0x2844e080f500aa 0x1f7c04787ed0fce 0x2143ee800100f2 0x403c89c101de) (w 0x5141a7801a810b 0x18740f5820512e2 0x1f8c62884c50302 0x1e43ef808f010a)) (q (w 0x1374006401b8002 0x5d429c83ab09a2 0x210c2e48127069e 0x7cc3808d090c12) (w 0x1fb43f5801b0fca 0x15400087df011e 0x6000807b00f2 0x36c08a8093196d))) (q (q (w 0x3614a800100c6 0x3400dc2a70001 0x36c28d8224801b 0x36c04984ed12aa) (w 0x3600680010542 0x94a02ac1150001 0x1e6000809301b6 0x2532042c5710595)) (q (w 0x40b5802b0222 0x24603c80348057 0x49c0b280ef0365 0x15041ae810d06a6) (w 0x8d404880db059e 0x8c00680010126 0x6fc100803a801b 0x3bc08282e9001e)))) (q (q (q (w 0x36c167816506de 0x2460008093046a 0x7740bf8033043d 0xd3c0f581690076) (w 0x5744a688c1135a 0xd140158091024e 0x3411a809301b6 0x5bc00080790a56)) (q (w 0x862006c00101b6 0xae272813f0df2 0x7614a80550039 0x3403c80430c29) (w 0x3642a082268067 0x3401982750052 0x11bc606403380f2 0x49c03086010376))) (q (q (w 0x3f41988165069e 0x4ec1a280ef01ea 0x36c060887110b6 0x32d404982cf03ee) (w 0x21bc29580010c12 0xcc006804310ee 0x1fc006c01b00f2 0x197c5b6401b8c12)) (q (w 0x49c2aa8bc10a72 0x44b888c103d6 0x222a019c3bd0cee 0x10e0068893174e) (w 0x7941e180a3016d 0x1a6c089865911a2 0x14dc20f85fd0732 0x341a2808b12da))))) (q (q (q (q (w 0x437c813f09ca 0x26d404040558cce 0x15444289c101de 0x139400683450a6e) (w 0x224c00086f9027e 0x6e00084e50036 0x2e9c01280550619 0x3425a801b112a)) (q (w 0x6cc019401b811e 0xb3c4e0802500ca 0x14e409784b5001a 0x59c077808f0aaa) (w 0x2f04141892f0bb2 0xef427287ef027e 0x6c00086770056 0x9d45d3834c8037))) (q (q (w 0x9600d800d0086 0x39c4b2840d11d1 0x4d42a08d230792 0x6c01180010292) (w 0x8e0068065059e 0x8c43a82770001 0x3a2015c01b092e 0x15b41dc8a3d02c6)) (q (w 0x107c33986570c32 0x92c3688025038e 0x40a484eb007a 0x227c1af878d001a) (w 0xc02640258056 0x6c006802b004a 0x9400d801c804b 0x9541308072803b)))) (q (q (q (w 0x40a4879517de 0x29fc2f54025801a 0xe2c0078a8302ee 0x16cc1d3872b007e) (w 0x25940df81c11122 0x3d42cb85d9004a 0x210c09d84cd01de 0x2c0c43882951a46)) (q (w 0x2c43b806510b6 0x14ac1a28667001a 0x92015c01d0036 0x21c414a813b01ea) (w 0x21dc032885b1606 0x3400d801d0016 0x4dc28781988067 0xd4433e8041034e))) (q (w 0xb3c0a480330476 0x3442d8b0310e2 0xd34015853d0a86 0x7400588770a56) (w 0xce000801b052a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,16980287575),(2,1761493),(3,1253428),(4,574460400068223070638363279400),(5,2089172),(6,434216),(7,9798992004),(8,14228111444),(9,1148539960636350516),(10,15101255893),(11,16778747956),(12,391839558611968005),(13,1761333),(14,1744949),(15,127008694263848),(16,8412152194057900466201),(17,572010484829159477),(18,262472607030390287947199037444),(19,792728651904901160),(20,712789),(21,1031447466279092277),(23,9799016488),(24,8117486230121957654672),(25,1008861297884241973),(26,14363033726),(27,33249371109465787843543056),(28,436871705521168398),(29,8560118003803140194344),(30,15369674905),(34,876640),(35,2576128493481046640928119350198296),(36,8456503382),(37,16980295776),(41,119858579783825),(43,17181376552),(44,70126147119328882568233012),(45,1139527262480818201),(46,9003002003254322176052),(47,2550308883),(49,123709421158486),(50,69822545518633),(53,529901207450701262485959352462),(55,125351036878872),(58,119859250872465),(59,8560118009300698333224),(61,10201260056),(65,9195020328),(66,1144052856166031400),(67,125906430509108),(68,8744801627218558124072),(70,32040113266484327182073888),(71,2089175),(82,9335119980312466137220),(90,14631444625),(94,1134990678645547041),(100,139654957113470),(101,123709421158485),(102,2072801),(107,572010484829167641),(108,14227865684),(110,139103724937421),(112,155037179535383),(114,125908847075475),(117,17113186344),(121,117110337732660),(124,16980074548),(128,138552827904052),(129,3099287204209620992004),(131,120958896726068),(133,9335083922380335226932),(135,1103503968993730758),(139,876631),(141,125905154768936),(142,4649056913427028819990),(144,14295408692),(158,272378848977474127382821945388),(163,14646827394412813819910),(166,105785695243270312113651790),(173,6936804503871591940159),(175,3910939451399428431876),(176,55529364168745),(186,5608458777233694466072),(191,11879686184),(192,1144041314314805454),(194,139096744452121),(195,9076798001593970188423),(203,9482702936808030421206),(205,97316846575758),(206,314468810313177062777243213856),(215,990910679573217332),(222,8117553797861739757620),(228,1416248422261098811943800352300808914793021446),(233,95118829191208),(234,9335097462319832473640),(235,90718635196456),(238,11879702568),(241,125905155432500),(243,1026915284114505769),(252,16980090932),(254,96218475716648),(256,127004801294376),(258,95668719894569),(265,69825900912662),(270,76171329691790631067328708),(272,47833453936665),(273,12483674284),(276,15101231188),(277,6789194543930004275240),(279,138552826822696),(280,15638241320),(281,8560118009300832550952),(282,15638257704),(284,1130524467044843668),(287,1564844),(290,12483698728),(292,1144045708804202641),(296,10000318516),(299,140750106329233),(301,12483698833),(305,12415565864),(307,7859159749997756579892),(314,15436791910),(317,1040453574210543748),(320,959379433189441681),(327,1013431976580538567),(328,122057670140046),(330,15034138720),(333,990895281846394932),(334,6913015855),(335,1071984270166253608),(336,15033172055),(341,9335083949869669654580),(344,53882311630898),(364,12550823988),(365,12013690932),(366,609140251994726333643394154548),(369,9002857885867223318580),(374,101715899752500),(375,846777896022474804),(376,9002857885867223187508),(377,9002857882567748780084),(378,15101247574),(380,653100020422000748),(382,218254736023556),(383,16443416628),(389,126452293746774),(391,16443547700),(392,123153758814294),(399,8781298753513892528144),(402,127008694296791),(408,387356301359226901),(411,69823015378970),(413,16911859736),(419,1022420481855488052),(420,14429610036),(422,139103523487844),(444,572010484829118496),(447,15101280465),(455,382851053470777349),(461,172881887483024477899694072019062041493510),(468,314467298934523595707172200470),(471,56630687506439),(474,139649050722388),(484,6308945939),(491,123709487611956),(509,1837526928123871308),(522,1842018978516606982),(527,14631420108),(535,16442359860),(546,10625820026398929330200),(562,436900846203306001),(565,436895898266763281),(568,120410818969748),(586,69825901404230),(589,1842018978986401800),(599,8560329696077518348423),(605,135802438254779),(610,127008962699430),(614,139103657705574),(636,876624),(637,572018181410177049),(648,137454054760658),(650,32040113311525821416587296),(661,16913187028),(667,16980353230),(674,140754468642868),(685,69825901404205),(705,225206922155171862),(725,139102516609076),(728,22542538711057),(742,8560329700476370165895),(745,9335178527112722612397),(758,122060489080974),(785,123159664394325),(789,1112492474402897972),(793,262472306053458110236139708460),(818,123627312153213920687996932),(835,15091224628078475214873),(838,1548340),(846,139105000063189),(871,216055242866692),(877,486444291267928132),(881,9335097462319832473652),(882,1148531717184864401),(887,11879170128),(894,3350811),(897,101708315557912),(899,3318049),(900,3350817),(913,139100570148916),(916,1819512527466643500),(917,1842030525603495980),(928,3350845),(929,1044961022799028276),(945,3911142140323983638604),(946,1824016129241759820),(947,1783483732595425356),(951,572013783363690521),(961,3318109),(965,3318111),(966,17114554581),(1040,55531042119757),(1057,69825901346857),(1064,4026966036),(1067,22542404493329),(1116,69826370846742),(1117,436896995362414609),(1122,436871705521209361),(1126,76171329691790631067287748),(1130,436871705521192977),(1131,32040076422541273759072332),(1142,572017632124526614),(1146,999917878962077875),(1164,1139544861982810300),(1177,1040453574210543826),(1181,59380137795601),(1183,69825498669118),(1186,69825901346878),(1202,4026966052),(1204,69825901404201),(1206,16980336855),(1211,22542538678277),(1212,4021845121114304888878),(1236,22542136057863),(1248,55528894308372),(1253,38085074455495893823635532),(1258,123709823836368),(1275,60480052568102),(1285,53332488167441),(1296,26391030702085),(1300,1143993478645424169),(1312,792725353370058887),(1317,15053020599040051159118),(1324,53332018831392),(1335,382828510462550021),(1342,463924644199129120),(1343,1837526928593731665),(1357,572010485097603104),(1360,127008962683044),(1364,55531578957860),(1365,2150165702038093121361511979204612),(1373,69825095983126),(1374,4160954387),(1393,8560329651540653170713),(1409,46732801286149),(1420,91811972677640),(1421,50583642480708),(1428,14610393321811267543116),(1450,56631426162767),(1452,454914145603756037),(1492,382819713698390024),(1529,53332622385169),(1537,15101255815),(1576,130857387729111),(1578,38387305887874955239481388),(1579,1841994790200295428),(1591,999903582089232519),(1608,125908511531156),(1609,1031445275242807444),(1619,5838782483),(1626,8523726907),(1636,4058734105662231003212),(1639,60480052314153),(1648,572017631654699070),(1654,60480052076566),(1680,1819512526996881452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1c1c53f844514b1 0x1a9c394872b18aa 0x259419881c106a2 0x150c29e803310a2) (w 0x414a81490056 0x21dc032885b10e2 0x14ac1a6800d0016 0x92000c01d0036)) (q (w 0x270407a833106a2 0x21c414a800102c2 0x21dc032885b1606 0x3400d801d0016) (w 0xa401188688003 0x7400582950002 0x7403180018036 0xa4114400d8036))) (q (q (w 0x600e8001001a 0x362388281083d 0x443a81211921 0x176410e80588037) (w 0x165c187839d09ce 0x98c079401d8002 0x7457182a08047 0x8bc3b782750bb2)) (q (w 0xf43f5801b096a 0x64367401d8002 0x4741aa82b90e8a 0xc1c184860d05aa) (w 0xebc0f98ced194e 0x12d41178131112e 0x3a00cc0010fd6 0x1f3c64984af091e)))) (q (q (q (w 0x87446688570862 0x6fc17681e30b5a 0x9d42cb8aa10bb2 0xc3c1ce801d0032) (w 0x6c25a822f0202 0x66000803d0fd6 0x29200dc1dd0445 0x1a74029866300ba)) (q (w 0x8e41ba8c930326 0x4842a280e5037a 0xe7418785350b56 0x6600c800103f2) (w 0x3200ec3470b5d 0x1aa006c0010d1a 0x2c437282910026 0x1e3400680b50ada))) (q (q (w 0x36000835f0242 0xc2418281ed1a41 0x9613180568027 0x4a011c0010045) (w 0x6ba015c7650c66 0x1fb2019c0010a52 0x1f7a01ec001000e 0x1a01fc001000e)) (q (w 0x2c04240078002 0xea021c0190083 0xbc007822303fa 0xb6c16c81d50e86) (w 0x10c0fc82e3068e 0x408d830f0462 0xcea01dc0010e06 0x15cc66440438002))))) (q (q (q (q (w 0x13630488430a86 0x117411f8c6f0409 0x3144371845b0c3a 0x165c2ec84c50302) (w 0x143c02680558fca 0x643ee85990a1a 0x17c36740578002 0xecc250875b12ee)) (q (w 0x17142a1804f0c7e 0x7cc4218213199e 0x15c02a804f8c12 0x2c01f803d0086) (w 0xec00080190fba 0x22400e403b800e 0x46c03b830f04e2 0xa43ee401d8002))) (q (q (w 0xee01d8019000e 0xbf45558b2908c9 0x1564d488c511aa 0x10600082630081) (w 0x8fc11181dd06ed 0xc3c08d82e305b2 0x75202bc00104c6 0x7e41a380570462)) (q (w 0x6408d82630082 0x288408140578002 0x415e88d5118a 0x17e00c886680b3) (w 0x25b40a2819b00a5 0x2aec28a40618152 0x216c098854106f2 0x1f0414d800f00c2)))) (q (q (q (w 0x41c43189a900b2 0x40fc800b10d2 0xa6c030800e80b3 0x18600081f9020e) (w 0x1f04030818510b5 0x2c4348059034a 0x142c00c805f00ae 0x407c40578076)) (q (w 0x25b41a4805280b3 0x16c43440618002 0x96c030405b8016 0x16c42d806180b2) (w 0x17c02b8a0b0f82 0x9202bc03b0032 0x102012c6c90002 0x29bc02a40418032))) (q (q (w 0x5243e780bd00ab 0x16e44b850f0a1a 0x92404e8a410bad 0xf140cd837d047e) (w 0xa6c00780a9028a 0x224c2cb867700b6 0x143c2958349009a 0x2c2cc850b0a1a)) (q (w 0x16e000868d0032 0x9240278c511125 0x35c005837d047e 0x1f3c00c852b0d1a) (w 0x17e000805b1416 0x60422d81870409 0x13c4498c51098a 0x196c00c852b0016)))))) (q (q (q (q (q (w 0x96c1b484bb002e 0x1f3c12b805f0586 0x16c34680d71416 0x15c02085710d92) (w 0x401d80190016 0x5e00c800b113e 0x408d82310011 0x2611181dd04a2)) (q (w 0xb8c32e82d90ba6 0x142c1a2826305de 0x106000811b061e 0x12941c582ab0011) (w 0xb8c1a380ef05b2 0x1040fc826305de 0x26000811b061e 0x143c28681a500a9))) (q (q (w 0x187437180308083 0x165c0c080dd0bb2 0x42cc87c9063e 0x25b4083805900ea) (w 0x181c17c40318002 0x8fc2f98203055a 0x2a403e89190446 0x96c00780530216)) (q (w 0xc43e184cd0536 0xa4005830f0082 0x1664286850f009a 0x142c00c810700b2) (w 0x24ec01840418002 0x13402085e310e2 0x143c28680290b32 0x64005850b068a)))) (q (q (q (w 0x187437182228083 0x1f2418f85970bb2 0x14dc000859900ea 0xa402780590062) (w 0x240208a0b068a 0xec00c80570016 0x400b896d0692 0x6840bb80748063)) (q (w 0x2c64156404d8bda 0xbcc2918197037e 0x3c03382db020e 0x11842e680d304a2) (w 0x1d0c02685390af6 0x13c26685970bb2 0x8fc1be8029061e 0x42c11180af068a))) (q (q (w 0x1f0c000805904b6 0x5242b8803109de 0x240208a0b0052 0xec02b8019002e) (w 0x18d422589ca8063 0x28a4237803917e6 0x143c03a889b0fa2 0xd2402c80290a1a)) (q (w 0x64005803512da 0x1d43e840398002 0xd244b680391416 0x24018803500b2) (w 0x2c01d8057002e 0x6a004c0010032 0x20c16c8077003a 0xc3c346808705c6))))) (q (q (q (q (w 0x413182310236 0x7600082f0802f 0xbba018c00105e5 0x409040358002) (w 0xee000832e8073 0xc3a020c00105fd 0x416c404d8002 0x14e00081e2809f)) (q (w 0xd2202ac00103f1 0x421740578002 0x17e000868c80b7 0x18aa010c0010041) (w 0x439140638002 0x19e00085aa80cb 0xf5a035c00104a1 0x413140738002))) (q (q (w 0x1e600081d680ef 0x8ba03ec00103a5 0x4075407f8002 0x20e00082dc8103) (w 0x1ba042c00104cd 0x402e406f8002 0x2400387e08003 0x21e03087c480bb)) (q (w 0x131443d40898b62 0x172045c1eb03e6 0x220400b808b0112 0x6442e86230012) (w 0x10541c740098012 0x15243c3878f0d9e 0x19ec2e1844111ae 0x251409686390c76)))) (q (q (q (w 0x182445c86ab157a 0xae41598728802f 0x22e0948ba880bb 0x198c47a8511051d) (w 0x1ac02980310cba 0x1564026805f00e6 0x13600484e11806 0x32c00c82290011)) (q (w 0x2602680090032 0x1fb200cc00b10ed 0x1442e400b8016 0x14e2a18464809b) (w 0x1ce02f823f06ed 0x74027822303ba 0xe4011805f00fa 0x8aa00ec04100ee))) (q (q (w 0x13e03b817f00fa 0x3e00780790069 0x76003801d0fb9 0xd603b80670049) (w 0x18c04140798d3e 0x14e40468aa9037e 0x282c5f9805308de 0x16c03a87c1034a)) (q (w 0x16402a886310be 0x24433896d00ae 0x3e035800e80b7 0x7403c807700b5) (w 0x7401a885c803b 0x143ee401d8d3e 0x2400e80070042 0x1a7c0124005809a))))))) (q (q (q (q (q (q (w 0x7ac0278072803b 0x11bc31a89f7055e 0xbc03a87b70c12 0x1c02b896d00b2) (w 0x96004806f00ee 0xd609e8b55006d 0x9600380250fc9 0x80430386ef0465)) (q (w 0x11bc0078235053e 0x15c030802f0f6e 0x94003805500ee 0x69401a4025803a) (w 0x67414e855b196a 0x14c66440358c12 0x11bc3048a9b14b2 0x243e38885034a))) (q (q (w 0xd62c98034806f 0x2af424d8069028d 0x14c0ad8b2907f6 0x2fcc2378a9b14b2) (w 0x1dc01a87c9034a 0x13e423787ca806b 0x1540308037006a 0x13c00d8232806b)) (q (w 0x164017800f0402 0x8d402a807700ae 0x1a403686648037 0x14c5258b290936) (w 0x6945058bf308d6 0x7400d8034805f 0x1bba012c005004a 0xd3c09e837716aa)))) (q (q (q (w 0x18242ad8017196a 0x21e400d887b0b26 0x15400387e110fa 0x1400e800900ee) (w 0x840214017804a 0x38419b40258012 0x1bf43a080130076 0x24fc4bc83fb0eca)) (q (w 0x183c2fb85f5008e 0x1edc0ba893b0c22 0x16403787e700ea 0x15c4b68009000e) (w 0x4e00480250042 0x961c685f50db5 0x22201ac0131101 0x17d455486370416))) (q (q (w 0x1c3f088791042 0x119c31a40378012 0x32d40d5805d0077 0x1e0c30787090d0e) (w 0x144c3b187850efe 0x175c2c882b0808f 0xef404481eb05f6 0x21ec33b80070fc2)) (q (w 0x181c004887912d2 0x19ec27986ad0d52 0x1c3f08037008e 0x22c62b403790fa) (w 0x1a1c0d580710b62 0x11e1fd87670e12 0x183c04382bd0075 0x167c0af86448077))))) (q (q (q (q (w 0x2243e288570386 0x19ec2408b1b00c2 0x2d64012803b008e 0x1c3f0887d006e) (w 0x4c01a800910f2 0x72002c005002e 0x1401f886b0042 0x8403b80670012)) (q (w 0x24002803f10d6 0xbc01387c28027 0x164007824500e6 0x216c02f852b00ca) (w 0x8403b88710026 0x24002803f10d6 0x12d40c2852a800b 0x241a6888a801f))) (q (q (w 0x4c425a83a90027 0x1e4003807b0a82 0x3c3ee4017800a 0x5c00280070052) (w 0x3c1508004801f 0x21413c81e6800b 0xe402081930002 0x33444540018012)) (q (w 0x11040a6400f8012 0x142b889450d56 0x10ec09e40178c12 0x17c1bb401d8c6a) (w 0xd3c00e8077055e 0x32d4394878b002e 0x1142ad8593053a 0x1400784950ae2)))) (q (q (q (w 0x7c44940178c12 0x1400b82f5019a 0x3e002800f12d2 0xbd42b8801501b1) (w 0xf9c0168030802b 0x127c077838b00be 0x23d423e850b0942 0x24cc4ea810f04f6)) (q (w 0x138419283bd06fe 0x33444980150ab2 0x3e007800505ea 0x433184e70065) (w 0x3c3078ce08003 0x144308839a802b 0x22e41848305002a 0x2aec03f8abd0442))) (q (q (w 0x12c02181310026 0x3c0028571096a 0x130c31f81c8802b 0x1a9c0f883c9097e) (w 0x4c455d860f09f6 0x160a00bc351001e 0x104c2d185a90c82 0x18bc15c85470056)) (q (w 0x142b8863111da 0x1fa00ec00f1576 0x4c0258043002e 0x541a9800f096a) (w 0x25e200bc0050ae2 0x5c476801d0a8e 0x2aec00a835306a2 0x12c021807f0262)))))) (q (q (q (w 0x4c08b80050ae2 0x2002c00f096a 0x272a000c05f0a52 0xed4011400f94fa) (w 0x2fca009c0050022 0x1f442c981a5001e 0x143400d80610616 0x227c44680290a1e)) (q (w 0x1400387ed1136 0x1843e8400f8012 0x1fb444f800f1416 0xa400c8005000e) (w 0x3e0028013092e 0x220c00280c9113d 0x3e0408005001e 0xc42009c0050079))) (q (q (w 0x1400780090042 0xfc0018042802b 0x140088013011e 0x440a4800c8027) (w 0x1425a8013113e 0xc15088bb0f9e 0x3c00980150022 0x40084003800a)) (q (w 0x600780050006 0x840244003892e 0x4007800b0052 0xc0048007000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h27 h28 h32 h33 h44 h52 h56 h58 h59 h60 h62 h64 h78 h79 h80 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2753784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3998,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u101 Z1891 101),Z2799⟩,⟨⟨(R u100 Z176 100),(R Z4139 u62 62),(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨(R Z481 u14 14),(R u27 Z1358 27),(R u101 Z2304 101),Z3470⟩,⟨(R u78 Z702 78),(R u96 (R Z1658 u80 80) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1021,(R u37 Z1914 37),(R Z2854 u120 120)⟩,⟨(R u78 Z291 78),(R u85 Z1166 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3225⟩,⟨(R u78 Z504 78),(R u21 Z1462 21),(R u78 Z2362 78),Z3517⟩,⟨(R (R u79 Z774 79) u80 80),(R u100 Z1754 100),Z2560,Z3817⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨(R Z376 u136 136),(R u96 Z1213 96),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3293⟩,⟨Z547,(R u96 (R u78 Z1540 78) 96),Z2388,Z3604⟩,⟨Z894,(R u100 Z1801 100),Z2613,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4117,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1078 21),Z2011,(R u121 Z2943 121)⟩,⟨(R u1 Z417 1),Z1296,(R u100 Z2254 100),Z3353⟩,⟨Z601,(R u79 Z1595 79),Z2420,Z3651⟩,⟨Z928,(R u100 Z1862 100),Z2700,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 Z1896 101),(R u56 Z2811 56)⟩,⟨⟨Z181,Z4143,Z181,Z181⟩,(R u21 Z1132 21),(R Z2086 u33 33),(R u121 Z3144 121)⟩,⟨Z489,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2325,Z3475⟩,⟨(R u78 Z715 78),(R u101 (R u65 Z1704 65) 101),(R Z2484 u80 80),Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4026,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1033,(R u101 Z1934 101),(R u56 Z2863 56)⟩,⟨(R u79 Z331 79),(R u85 Z1170 85),Z2164,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z515 27),Z1496,(R u78 Z2368 78),Z3524⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),Z1763,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4082,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1060 85),(R u37 Z1973 37),(R u121 Z2931 121)⟩,⟨Z382,(R u96 Z1225 96),Z2206,(R (R Z3311 u120 120) u124 124)⟩,⟨Z565,Z1544,(R Z2404 u15 15),Z3610⟩,⟨Z899,(R u100 Z1846 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,(R u21 Z1083 21),(R u56 Z2025 56),(R u121 Z2978 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2262,Z3384⟩,⟨(R Z614 u80 80),(R u96 Z1637 96),(R u79 Z2426 79),Z3666⟩,⟨Z934,(R u100 Z1867 100),(R u37 (R u21 Z2720 21) 37),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1001,Z1905,(R u56 Z2815 56)⟩,⟨⟨(R u100 Z186 100),Z4149,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1142 21),(R u121 Z2102 121),Z3204⟩,⟨(R u78 Z496 78),Z1434,(R (R Z2352 u14 14) u62 62),Z3495⟩,⟨(R (R u78 Z721 78) u80 80),Z1732,Z2488,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1039,(R u101 Z1939 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u79 Z335 79),Z1188,Z2168,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u27 Z522 27),(R u96 Z1527 96),Z2372,Z3547⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1786 u33 33) u36 36),Z2590,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1065 85),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨(R Z403 u80 80),(R u57 Z1242 57),Z2218,Z3321⟩,⟨Z576,(R u27 Z1566 27),Z2411,Z3635⟩,⟨Z908,(R u100 Z1851 100),Z2643,Z3917⟩⟩,⟨⟨⟨Z158,Z4127,Z158,Z158⟩,(R u85 Z1104 85),(R Z2033 u36 36),(R u121 Z2982 121)⟩,⟨Z462,Z1336,Z2276,Z3424⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 Z1645 96),Z2435,Z3691⟩,⟨(R u27 Z944 27),(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3982⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4014 u62 62),Z35,Z35⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z2849⟩,⟨⟨(R u78 Z284 78),(R Z4159 u62 62),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1156 85),Z2122,Z3208⟩,⟨Z500,(R u21 Z1449 21),Z2356,Z3501⟩,⟨(R u79 Z765 79),(R u100 Z1750 100),Z2541,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1045 21),Z1958,(R u57 Z2923 57)⟩,⟨Z353,(R u56 Z1195 56),Z2183,Z3260⟩,⟨(R u79 Z539 79),(R u78 Z1536 78),Z2382,Z3599⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1797 100),Z2594,Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1073 85),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2222,Z3327⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1583 96),(R u79 Z2415 79),Z3642⟩,⟨Z924,(R u100 Z1857 100),(R u100 Z2676 100),Z3923⟩⟩,⟨⟨⟨Z172,Z4133,Z172,Z172⟩,(R u85 Z1108 85),(R u100 Z2050 100),Z3105⟩,⟨Z474,Z1340,(R u37 Z2285 37),Z3446⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1654 96),Z2450,Z3703⟩,⟨(R u27 Z956 27),(R u37 Z1885 37),(R u56 Z2769 56),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3999,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,(R u101 Z1892 101),(R Z2802 u120 120)⟩,⟨⟨(R u100 Z177 100),Z4140,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1128,(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨(R Z484 u14 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u101 Z2310 101),Z3471⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1692 65) 101),Z2464,Z3747⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1022,(R Z1931 u166 166),(R Z2855 u120 120)⟩,⟨(R u78 Z293 78),(R u85 Z1167 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3226⟩,⟨Z505,(R Z1470 u157 157),(R u78 Z2365 78),Z3519⟩,⟨(R (R u79 Z775 79) u80 80),Z1755,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨(R Z377 u136 136),(R u96 Z1216 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3294 96)⟩,⟨(R u79 Z551 79),(R u96 Z1541 96),Z2390,Z3606⟩,⟨Z896,Z1809,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4118,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1080 21),(R u56 Z2019 56),(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),Z1305,Z2256,Z3359⟩,⟨Z607,(R u79 Z1599 79),(R u79 Z2421 79),Z3661⟩,⟨Z929,(R u100 Z1864 100),(R u37 (R u21 Z2710 21) 37),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4003,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u101 Z1898 101),(R u56 Z2812 56)⟩,⟨⟨(R u100 Z182 100),(R Z4146 u62 62),(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3188⟩,⟨(R u78 Z491 78),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2329,Z3488⟩,⟨(R (R u78 Z718 78) u80 80),Z1712,(R Z2485 u80 80),Z3755⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4027,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u101 Z1936 101),(R u56 Z2869 56)⟩,⟨Z332,(R u85 Z1171 85),Z2165,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1500,Z2369,Z3525⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1765,Z2586,Z3824⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨Z389,(R Z1231 u120 120),Z2209,Z3317⟩,⟨Z566,(R u78 Z1545 78),(R Z2406 u15 15),Z3612⟩,⟨Z901,(R u100 Z1847 100),Z2640,Z3912⟩⟩,⟨⟨⟨Z149,Z4124,Z149,Z149⟩,(R u21 Z1084 21),Z2026,(R u121 Z2979 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2264 100),Z3385⟩,⟨(R Z616 u80 80),(R u96 Z1639 96),(R u79 Z2427 79),Z3668⟩,⟨Z936,(R u100 Z1868 100),(R u101 (R u85 Z2736 85) 101),(R Z3938 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1906 37),Z2823⟩,⟨⟨(R u100 Z187 100),(R Z4152 u62 62),(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1143 21),(R u121 Z2106 121),Z3205⟩,⟨(R u78 Z497 78),(R u96 Z1437 96),(R (R Z2353 u14 14) u62 62),Z3496⟩,⟨(R (R u78 Z723 78) u80 80),(R (R Z1734 u33 33) u36 36),(R u57 Z2490 57),Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1040,(R u101 Z1940 101),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨(R u79 Z343 79),(R u56 Z1189 56),Z2169,Z3245⟩,⟨(R u27 Z528 27),(R u96 (R u78 Z1529 78) 96),(R u78 Z2373 78),Z3550⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1787 u33 33) u36 36),Z2591,Z3868⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4093,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u85 Z1066 85),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨(R Z404 u80 80),(R u57 Z1245 57),Z2219,Z3322⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u27 Z1571 27),(R u79 Z2412 79),Z3637⟩,⟨Z920,(R u100 Z1852 100),Z2644,Z3920⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4128,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1105 85),(R u100 Z2042 100),(R u121 Z3036 121)⟩,⟨Z463,Z1337,(R u37 Z2278 37),Z3427⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1647 96),Z2437,Z3696⟩,⟨(R u27 Z945 27),(R u37 Z1875 37),Z2753,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4015,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2850⟩,⟨⟨Z286,Z4160,Z286,Z286⟩,(R u85 Z1157 85),Z2126,Z3209⟩,⟨Z501,(R u21 Z1452 21),Z2358,Z3503⟩,⟨(R (R u79 Z771 79) u80 80),(R u100 Z1751 100),Z2547,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1046 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z367,(R u56 Z1198 56),Z2188,Z3261⟩,⟨Z542,(R u96 Z1537 96),Z2383,Z3601⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1798 100),Z2606,Z3900⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨(R u1 Z411 1),(R u121 Z1271 121),Z2250,Z3328⟩,⟨Z594,(R u96 (R u79 Z1587 79) 96),Z2416,Z3644⟩,⟨Z925,(R u100 Z1858 100),Z2677,Z3927⟩⟩,⟨⟨⟨Z173,Z4134,Z173,Z173⟩,(R u85 Z1109 85),(R u100 Z2055 100),(R u57 Z3117 57)⟩,⟨Z475,(R u27 Z1352 27),(R u37 Z2287 37),Z3447⟩,⟨(R u79 (R u78 Z648 78) 79),(R u96 (R Z1655 u80 80) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3704⟩,⟨Z959,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2778 u62 62),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4000,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R Z983 u91 91),(R u101 Z1894 101),(R Z2803 u120 120)⟩,⟨⟨Z178,Z4141,Z178,Z178⟩,(R u21 Z1130 21),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨(R u78 Z486 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),Z3472⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1698 65) 101),Z2482,Z3749⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1028,(R u101 Z1932 101),(R Z2856 u120 120)⟩,⟨(R Z296 u69 69),(R u85 Z1168 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3227⟩,⟨Z509,(R u85 Z1475 85),Z2366,Z3521⟩,⟨Z795,Z1756,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4048 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1053 21),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z378 u136 136),(R u96 Z1219 96),Z2197,(R u96 Z3300 96)⟩,⟨(R u79 Z556 79),(R u96 (R u78 Z1542 78) 96),Z2394,Z3608⟩,⟨Z897,Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,(R u21 Z1081 21),Z2020,(R u121 Z2945 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2258 100),Z3375⟩,⟨(R Z612 u80 80),(R u96 Z1634 96),(R u79 Z2424 79),Z3663⟩,⟨Z930,(R u100 Z1865 100),(R u37 (R u21 Z2716 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,(R u101 Z1901 101),(R u56 Z2813 56)⟩,⟨⟨(R u100 Z183 100),Z4147,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1140 21),(R u121 Z2096 121),Z3198⟩,⟨(R u78 Z492 78),(R u96 Z1431 96),Z2330,Z3489⟩,⟨(R (R u78 Z719 78) u80 80),Z1729,(R Z2486 u80 80),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u101 Z1937 101),(R u56 Z2875 56)⟩,⟨Z333,Z1180,Z2166,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z520 27),(R (R (R Z1524 u14 14) u32 32) u62 62),(R u78 Z2370 78),Z3545⟩,⟨Z830,Z1782,Z2588,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4086,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R Z1983 u167 167),(R u121 Z2933 121)⟩,⟨(R Z400 u80 80),Z1235,Z2211,Z3318⟩,⟨Z567,(R u78 Z1546 78),(R Z2408 u15 15),Z3613⟩,⟨Z903,(R u100 Z1849 100),Z2641,Z3913⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,(R u21 Z1085 21),(R u56 Z2027 56),(R u121 Z2980 121)⟩,⟨Z455,Z1328,(R u100 Z2267 100),Z3412⟩,⟨(R Z617 u80 80),(R u96 Z1641 96),(R u79 Z2428 79),Z3670⟩,⟨(R u27 Z941 27),(R u100 Z1869 100),(R u101 (R u85 Z2742 85) 101),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2824⟩,⟨⟨Z247,Z4153,Z247,Z247⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3206⟩,⟨(R u78 Z498 78),(R (R Z1444 u91 91) u124 124),(R (R Z2354 u14 14) u62 62),Z3498⟩,⟨(R u79 Z761 79),(R (R Z1735 u33 33) u36 36),(R Z2511 u33 33),Z3769⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1041,(R u101 Z1941 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u79 Z346 79),(R u56 Z1192 56),Z2170,Z3258⟩,⟨(R u27 Z532 27),(R u96 Z1530 96),(R u78 Z2374 78),Z3551⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1788 u33 33) u36 36),Z2592,Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4094,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨(R Z405 u80 80),(R u57 (R u27 Z1248 27) 57),Z2220,Z3323⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1577 u15 15) u32 32),Z2413,Z3639⟩,⟨Z922,(R u100 Z1853 100),Z2645,Z3921⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4131 u62 62),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1106 85),(R u100 Z2044 100),(R u121 Z3037 121)⟩,⟨Z469,Z1338,(R u37 Z2281 37),Z3443⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1650 96),Z2439,Z3697⟩,⟨Z946,(R u37 Z1879 37),(R u56 Z2765 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4016,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1016,(R u37 Z1912 37),Z2851⟩,⟨⟨(R u78 Z287 78),Z4161,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1158 85),Z2135,Z3210⟩,⟨(R u78 Z502 78),(R u21 Z1456 21),(R u78 Z2359 78),Z3505⟩,⟨(R (R u79 Z772 79) u80 80),(R u100 Z1752 100),Z2548,Z3814⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,(R u21 Z1048 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z370,(R u56 Z1201 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u79 Z543 79),(R u96 (R u78 Z1538 78) 96),Z2385,Z3602⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1799 100),Z2607,Z3901⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨(R u1 Z414 1),(R u121 Z1280 121),(R u100 Z2251 100),Z3351⟩,⟨Z595,(R u96 Z1588 96),(R u79 Z2417 79),Z3645⟩,⟨Z926,(R u100 Z1859 100),(R u100 Z2683 100),Z3929⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4135,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1110 85),Z2064,(R u57 Z3118 57)⟩,⟨Z479,(R u27 Z1353 27),(R u37 Z2290 37),Z3449⟩,⟨(R u78 Z651 78),(R u96 (R Z1656 u80 80) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨Z968,(R u101 Z1889 101),Z2796,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z986 u91 91),(R u101 Z1895 101),Z2806⟩,⟨⟨(R u100 Z180 100),Z4142,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1131 21),(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z488,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3473⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1703 65) 101),(R Z2483 u80 80),Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1032,(R u101 Z1933 101),(R u56 Z2862 56)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1169 85),Z2150,Z3231⟩,⟨Z512,(R u85 Z1487 85),Z2367,Z3522⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1758,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3822⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R u121 Z2930 121)⟩,⟨(R Z379 u136 136),(R u96 Z1222 96),Z2198,(R u96 Z3306 96)⟩,⟨(R Z562 u91 91),(R u78 Z1543 78),Z2399,Z3609⟩,⟨Z898,Z1817,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨Z141,(R Z4122 u62 62),Z141,Z141⟩,(R u21 Z1082 21),(R u56 Z2021 56),(R u121 Z2977 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2260 100),Z3378⟩,⟨(R Z613 u80 80),(R u96 Z1636 96),Z2425,Z3665⟩,⟨Z932,(R u100 Z1866 100),(R u37 (R u21 Z2719 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,(R u101 (R Z1904 u69 69) 101),(R u56 Z2814 56)⟩,⟨⟨(R u100 Z185 100),Z4148,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1141 21),(R u121 Z2100 121),Z3203⟩,⟨Z495,(R u96 Z1432 96),Z2340,Z3491⟩,⟨(R (R u78 Z720 78) u80 80),Z1730,(R Z2487 u80 80),Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4029,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u101 Z1938 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u79 Z334 79),Z1182,Z2167,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z521,(R (R (R Z1526 u14 14) u32 32) u62 62),(R u78 Z2371 78),Z3546⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2589,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1985 101),(R u121 Z2934 121)⟩,⟨(R Z401 u80 80),(R u57 (R u27 Z1239 27) 57),Z2217,Z3319⟩,⟨Z570,Z1553,Z2409,Z3632⟩,⟨Z906,(R u100 Z1850 100),Z2642,(R Z3916 u62 62)⟩⟩,⟨⟨⟨Z155,Z4126,Z155,Z155⟩,(R u85 Z1103 85),(R u56 Z2031 56),(R u121 Z2981 121)⟩,⟨Z459,Z1335,(R Z2272 u124 124),Z3420⟩,⟨Z618,(R u96 Z1643 96),Z2429,Z3690⟩,⟨Z943,(R u100 Z1870 100),(R u101 (R u85 Z2745 85) 101),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4013 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2832⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z4158 u62 62),(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1154 u151 151),Z2117,Z3207⟩,⟨Z499,Z1447,(R (R Z2355 u14 14) u62 62),Z3500⟩,⟨(R u79 Z763 79),(R u100 Z1749 100),(R u121 Z2516 121),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1044 21),Z1957,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z349 u69 69),Z1194,Z2181,Z3259⟩,⟨(R Z534 u15 15),Z1533,(R u78 Z2375 78),Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1796 100),Z2593,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4100 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1069 85),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨Z406,(R u57 (R u27 Z1251 27) 57),Z2221,Z3325⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 (R u79 Z1582 79) 96),Z2414,Z3641⟩,⟨Z923,(R u100 Z1854 100),Z2646,Z3922⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4132,(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1107 85),(R u100 Z2048 100),(R u121 Z3039 121)⟩,⟨Z473,Z1339,(R u37 Z2284 37),Z3445⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R Z1653 u80 80) 96),Z2444,Z3701⟩,⟨(R u27 Z954 27),(R u37 Z1880 37),(R u56 Z2766 56),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4017,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1020,(R u37 Z1913 37),(R Z2853 u120 120)⟩,⟨⟨(R u78 Z288 78),(R Z4167 u62 62),(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1159 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u78 Z503 78),(R u21 Z1461 21),Z2361,Z3506⟩,⟨(R (R u79 Z773 79) u80 80),(R u100 Z1753 100),Z2551,Z3816⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u21 Z1049 21),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z373,(R Z1203 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u79 Z545 79),(R u96 Z1539 96),Z2387,Z3603⟩,⟨Z883,(R u100 Z1800 100),Z2610,Z3905⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1077 21),Z2009,(R u121 Z2942 121)⟩,⟨(R u1 Z415 1),Z1288,Z2253,Z3352⟩,⟨Z600,(R u96 (R u79 Z1589 79) 96),(R u79 Z2418 79),Z3649⟩,⟨Z927,(R u100 Z1861 100),(R u100 Z2689 100),Z3930⟩⟩,⟨⟨⟨Z175,Z4136,Z175,Z175⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R Z3129 u62 62)⟩,⟨(R Z480 u14 14),(R u27 Z1355 27),(R Z2299 u173 173),Z3469⟩,⟨(R u79 Z656 79),(R u96 (R Z1657 u80 80) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3745⟩,⟨Z969,(R u101 Z1890 101),Z2797,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
