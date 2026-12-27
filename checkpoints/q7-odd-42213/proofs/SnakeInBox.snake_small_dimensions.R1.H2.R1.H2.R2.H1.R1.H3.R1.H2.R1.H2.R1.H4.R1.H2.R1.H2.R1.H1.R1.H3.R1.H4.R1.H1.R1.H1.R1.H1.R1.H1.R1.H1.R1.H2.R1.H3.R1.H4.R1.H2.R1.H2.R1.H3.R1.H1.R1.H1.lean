import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2733475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913031292) (lf 57349) (lf 57349)) (lf 12685025453) (lf 15906480269) (lf 1859763)) (node (lf 13892722831) (lf 33538661834789) (lf 47834259308566) (lf 141304224751809)) (node (lf 12684796045) (lf 12685107381) (lf 53332622934096) (lf 3211583)) (node (lf 1026915284316102788) (lf 1630403) (lf 1925227) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 138553498501216) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 14966972615) (lf 8523833435)) (node (lf 7674638256168252833928) (lf 846777897163456660) (lf 1794139) (lf 3318163)) (node (lf 855771900466610318) (lf 69823350956079) (lf 15504023779) (lf 3293515)) (node (lf 15503581351) (lf 5839052807) (lf 15906676909) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 26941055115281) (lf 123709085573265) (lf 563017030879117372)) (node (lf 12147925139) (lf 16711622825) (lf 53332690034775) (lf 3326231)) (node (lf 15100813457) (lf 17114325167) (lf 1062977070778040484) (lf 3293535)) (node (lf 101716168319113) (lf 655430) (lf 17114718383) (lf 126455917625396))) (node (node (lf 92368641532036) (lf 106114751733905) (lf 14698569875) (lf 1153061709118554334)) (node (lf 2214780949) (lf 16845856923) (lf 140202833862863) (lf 3309867)) (node (lf 55528894341157) (lf 141300197728441) (lf 1071984270166999238) (lf 3219847)) (node (lf 10994736881380318609442) (lf 1794243) (lf 1153052362330144944) (lf 139650862661696)))) (node (node (node (node (lf 548871) (lf 125358687682646) (lf 548871) (lf 548871)) (lf 11611185293) (lf 6376005711) (lf 141303956185305)) (node (lf 927837190414786694) (lf 32988906012708) (lf 119311441649815) (lf 17249018081)) (node (lf 103364831690892) (lf 12953559221) (lf 53332488618016) (lf 3350935)) (node (lf 25841275035655) (lf 6778626117) (lf 1007723) (lf 1597475))) (node (node (node (lf 10000343173) (lf 15772450916) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 14966972559) (lf 16980598971)) (node (lf 5570207763) (lf 12819259559) (lf 6376087635) (lf 3260685)) (node (lf 999903581619536014) (lf 12953575611) (lf 59930162520101) (lf 3244369)) (node (lf 1384489) (lf 98531217821735768159698950) (lf 139104127590605) (lf 126455112319016))) (node (node (node (lf 11208302727) (lf 139654620758136) (lf 11208302727) (lf 11208302727)) (lf 11215908654132681342992) (lf 14027432081) (lf 1153060609606910140)) (node (lf 12147925125) (lf 1531963) (lf 69825498701903) (lf 3227941)) (node (lf 15101075617) (lf 35738356260913) (lf 1892455) (lf 3195245)) (node (lf 8560081976655523119240) (lf 745549) (lf 131407143362735) (lf 138550545711156))) (node (node (lf 95117487743109) (lf 7084346957107568115856) (lf 14497235140) (lf 1148555359906676926)) (node (lf 262164) (lf 68723839311931) (lf 14967070935) (lf 3244337)) (node (lf 88255274414894044026257412) (lf 7121298999747529801888) (lf 1071983720075411622) (lf 105562780467216)) (node (lf 1532079) (lf 5436448837) (lf 1153051262549885104) (lf 15033983072)))) (node (node (node (node (lf 1106053) (lf 136353804124246) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 7449731143) (lf 140754200363224)) (node (lf 360305563516649484) (lf 103915996995749) (lf 972895731106496662) (lf 9482770506747171569856)) (node (lf 12819112091) (lf 16980123837) (lf 1153045214564909264) (lf 3342661)) (node (lf 10846892702916925472774) (lf 15369609413) (lf 2056427) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 16040583343) (lf 6510223439) (lf 9372081034554964132026)) (node (lf 12013723795) (lf 101167016493206) (lf 14967070875) (lf 3227925)) (node (lf 6509830161) (lf 17114341567) (lf 59380406698020) (lf 3277139)) (node (lf 3221561382) (lf 127008023044231) (lf 69826438291535) (lf 138549740404776))) (node (node (lf 11208417415) (lf 12953460911) (lf 6107619411) (lf 2089087)) (node (lf 1252047976952643590) (lf 4228341811) (lf 12913288357932669026382) (lf 3211559)) (node (lf 811043) (lf 35738289143856) (lf 61029808136231) (lf 3162479)) (node (lf 368675) (lf 12175328519692063703106) (lf 16040960209) (lf 117660629778496))) (node (node (lf 11610988677) (lf 11289668610479358230546) (lf 14497120404) (lf 141304359002305)) (node (lf 1794203) (lf 68723839311917) (lf 17114587351) (lf 3162419)) (node (lf 99517145063557) (lf 9445602264933327044768) (lf 16712016103) (lf 123154966773776)) (node (lf 1417261) (lf 7315497029) (lf 811091) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 4058707078566841466894) (lf 2056315)) (node (lf 6493974569610265067656) (lf 846777897163571364) (lf 16711885015) (lf 3227907)) (node (lf 10403111055) (lf 16980091053) (lf 9445746397715736690848) (lf 3162443)) (node (lf 11342766215) (lf 1630279) (lf 13429720636300764741676) (lf 17046683683))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416622121) (lf 53331750395921) (lf 68726792364093)) (node (lf 3556941829) (lf 12416622761) (lf 68725987057741) (lf 3162391)) (node (lf 1319057) (lf 1564859) (lf 125909316706469) (lf 3293533)) (node (lf 128104447402149) (lf 5436399685) (lf 17114718439) (lf 13087703092))) (node (node (lf 92918464454791) (lf 11879686313) (lf 1794259) (lf 69827176546366)) (node (lf 1237127) (lf 12685107355) (lf 15101321435) (lf 3162411)) (node (lf 55528357437477) (lf 35738154827808) (lf 60480052314150) (lf 3309935)) (node (lf 483375) (lf 1925325) (lf 17248886993) (lf 12885778496))) (node (node (lf 1216014783430647814) (lf 1532083) (lf 47834326425623) (lf 17249067201)) (node (lf 10805797013) (lf 11658900734477227950124) (lf 53332690051153) (lf 3277117)) (node (lf 125906229502117) (lf 581699) (lf 15638241449) (lf 15771762704)) (node (lf 4094009381) (lf 15906513101) (lf 2056419) (lf 1925315))))) (node (node (node (node (node (lf 155653) (lf 17046683715) (lf 155653) (lf 155653)) (lf 11879686285) (lf 1062963875027648652) (lf 1728691)) (node (lf 11745222791) (lf 33538661834773) (lf 51682885550102) (lf 17249050849)) (node (lf 846764701211852940) (lf 139100906021045) (lf 436900847076114464) (lf 3277119)) (node (lf 1026919682362613892) (lf 1728707) (lf 893035) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 139653010145376) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 16040714439) (lf 8523833403)) (node (lf 1204243) (lf 12416606375) (lf 6376104027) (lf 3326211)) (node (lf 999887088542466190) (lf 1432179870104240174) (lf 1053968771944571074) (lf 3342667)) (node (lf 127005338427527) (lf 6912794631) (lf 16980484301) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 17046683755) (lf 4765048839) (lf 4765048839)) (lf 35737416605713) (lf 14027448465) (lf 68726725247036)) (node (lf 12147925125) (lf 106115288703145) (lf 69825498701915) (lf 3195163)) (node (lf 15101075617) (lf 2089151) (lf 1044961022799544484) (lf 3318163)) (node (lf 101716705222793) (lf 655428) (lf 16040714415) (lf 12080472116))) (node (node (lf 1155085) (lf 12953460905) (lf 14564352197) (lf 1153061709118554302)) (node (lf 2147663892) (lf 9224227824150620029082) (lf 15101321423) (lf 3326251)) (node (lf 55528894275589) (lf 106115557105825) (lf 1071984270166999206) (lf 9663963152)) (node (lf 1433773) (lf 1925339) (lf 1071986469257216176) (lf 14362001475)))) (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 15906218149) (lf 7449747535) (lf 141303956185273)) (node (lf 1187857) (lf 32988906012692) (lf 122609976533143) (lf 17249018049)) (node (lf 103364428988556) (lf 139101174472885) (lf 141302345490641) (lf 3178821)) (node (lf 56628003282983) (lf 5167947781) (lf 1941739) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 136354743648356) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 16040714383) (lf 17114816731)) (node (lf 5570224147) (lf 12819161239) (lf 8255168603) (lf 3293455)) (node (lf 999903581216882830) (lf 140200686117051) (lf 55531981545509) (lf 3293521)) (node (lf 26940786663461) (lf 127008023109831) (lf 139104127590573) (lf 11275165736))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 15101206673) (lf 140754468946108)) (node (lf 1237015) (lf 4228358203) (lf 69825364451415) (lf 3309861)) (node (lf 303139) (lf 35738356260897) (lf 61029808365639) (lf 3244397)) (node (lf 8560118005452542083208) (lf 876621) (lf 140203773255855) (lf 139650057355316))) (node (node (lf 112709673787525) (lf 1466419) (lf 14497235092) (lf 141304359002361)) (node (lf 155037179535378) (lf 68723570860085) (lf 17114587355) (lf 3260721)) (node (lf 99517413531813) (lf 9445602264933595545776) (lf 15638257893) (lf 9664225296)) (node (lf 1925295) (lf 6241787981) (lf 1007715) (lf 15301640259)))) (node (node (node (node (lf 1204357) (lf 138552827412566) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 5302181903) (lf 140754200363192)) (node (lf 360314360616329228) (lf 103916265447589) (lf 999917878962077846) (lf 3162371)) (node (lf 14966595739) (lf 12685058221) (lf 1013431976446263456) (lf 3211591)) (node (lf 10847144907794593103878) (lf 13758931077) (lf 1941613) (lf 876579))) (node (node (node (lf 11074183301) (lf 15772467302) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 5436465169) (lf 2072701)) (node (lf 7748434236364146507923) (lf 104465954029718) (lf 16846119067) (lf 3277077)) (node (lf 6510092321) (lf 12953575599) (lf 55531914428452) (lf 3178845)) (node (lf 3221561380) (lf 1035945575865442498) (lf 69826438291503) (lf 139649252048936))) (node (node (lf 13355901063) (lf 11879702673) (lf 5839151123) (lf 69827243663423)) (node (lf 1237139) (lf 4501284810151336230938) (lf 12913288357382577635406) (lf 3227943)) (node (lf 1351717) (lf 35738289143840) (lf 60480052543558) (lf 3211631)) (node (lf 483373) (lf 1695949) (lf 16040960177) (lf 123158187999296))) (node (node (lf 13758472325) (lf 1482931) (lf 1761367) (lf 17249067257)) (node (lf 12550627475) (lf 68723570810925) (lf 17114587343) (lf 3227955)) (node (lf 125906229469349) (lf 9445602263833815416992) (lf 15638257833) (lf 125353990062096)) (node (lf 3288703013) (lf 7315628109) (lf 811059) (lf 876611)))) (node (node (node (node (lf 1597587) (lf 15033262176) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 14027448519) (lf 8523849851)) (node (lf 7674566190327676371080) (lf 846777897163571348) (lf 136904298930391) (lf 3252619)) (node (lf 14966546583) (lf 9298023808194401697964) (lf 1153045214162190496) (lf 3195211)) (node (lf 15503532199) (lf 5839118407) (lf 13429788191944845393964) (lf 98967321215016))) (node (node (node (lf 1105927) (lf 16643981419) (lf 1105927) (lf 1105927)) (lf 26941189333009) (lf 6510223377) (lf 68727664902236)) (node (lf 1243022085866012676) (lf 16711622837) (lf 1567305453124927564) (lf 3227927)) (node (lf 1581217) (lf 17114325179) (lf 128108474179749) (lf 3342685)) (node (lf 101716705222823) (lf 5369282628) (lf 16040911055) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 106114751766673) (lf 1728659) (lf 69827176415294)) (node (lf 14429642887) (lf 16845873339) (lf 123710025162959) (lf 3195179)) (node (lf 29139809902597) (lf 106115691421857) (lf 128108608413863) (lf 3342703)) (node (lf 876591) (lf 1695939) (lf 17248886961) (lf 15772155968))) (node (node (lf 9731956871) (lf 1466515) (lf 52232641372183) (lf 141304358772929)) (node (lf 10403094669) (lf 106115557187765) (lf 53332690051105) (lf 3309885)) (node (lf 125906229436549) (lf 680003) (lf 136904835899561) (lf 136349106503696)) (node (lf 7315234853) (lf 14027432077) (lf 2056403) (lf 16643981379))))) (node (node (node (node (node (lf 155655) (lf 17047249022) (lf 155655) (lf 155655)) (lf 15906250925) (lf 1695823) (lf 137454121795762)) (node (lf 13892706439) (lf 29140480991253) (lf 122610110881991) (lf 17249050817)) (node (lf 87971266199692) (lf 16980091067) (lf 53332622934048) (lf 3309887)) (node (lf 1026919682631049348) (lf 1859779) (lf 909419) (lf 12885426211))) (node (node (node (lf 4630814725) (lf 126459138850916) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 13893165199) (lf 17114833147)) (node (lf 1543675923) (lf 12819308711) (lf 6241869907) (lf 3350935)) (node (lf 999903581619568790) (lf 1432213954964701230) (lf 1876069) (lf 3178833)) (node (lf 15503515783) (lf 56630687948871) (lf 16980484269) (lf 123156577386536))) (node (node (node (lf 315272866113372167) (lf 17047576702) (lf 315272866113372167) (lf 315272866113372167)) (lf 35737416572945) (lf 15101206733) (lf 141304224768189)) (node (lf 1220741) (lf 136902151184565) (lf 53332690001999) (lf 3326241)) (node (lf 12953329809) (lf 17114325167) (lf 1062975421309026468) (lf 3342687)) (node (lf 128105521225897) (lf 647245) (lf 140203773452495) (lf 15772057652))) (node (node (lf 1207006484530044932) (lf 11879653521) (lf 14161584277) (lf 1153061709118423230)) (node (lf 180244) (lf 1548349) (lf 17114603743) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 141300197728433) (lf 1044962122311188646) (lf 92368640737296)) (node (lf 1532077) (lf 1053962173398220994) (lf 1153052362329948336) (lf 14362894422)))) (node (node (node (node (lf 548883) (lf 14362173526) (lf 548883) (lf 548883)) (lf 12684992653) (lf 5436465167) (lf 141303956054201)) (node (lf 44533509529617) (lf 29140413874196) (lf 999917878962176198) (lf 141303956119745)) (node (lf 103364831641740) (lf 12953559213) (lf 123710025113761) (lf 3227973)) (node (lf 56627600613383) (lf 6778560517) (lf 1958123) (lf 15033172003))) (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 8781650092566125265038) (lf 17114816699)) (node (lf 10134659219) (lf 104465954128038) (lf 6376087579) (lf 3178773)) (node (lf 1318945) (lf 12953575599) (lf 59930162274341) (lf 3162451)) (node (lf 26391030841380) (lf 118211393151111) (lf 9298226494919463764140) (lf 15771959336))) (node (node (lf 11208351879) (lf 11879702697) (lf 1008921229322190992) (lf 139105000063164)) (node (lf 5838659603) (lf 4094124083) (lf 69825364418639) (lf 3326245)) (node (lf 319523) (lf 35738356162593) (lf 61029808365607) (lf 3309933)) (node (lf 8560118009301034123400) (lf 745551) (lf 9372022478413690945710) (lf 12885450816))) (node (node (lf 11611021453) (lf 3959857203) (lf 118761350267028) (lf 17249067261)) (node (lf 1269907) (lf 35738221977645) (lf 140202699579599) (lf 3309873)) (node (lf 95119098552453) (lf 9445602264933595545760) (lf 136904835916005) (lf 13087408144)) (node (lf 1925307) (lf 7315529805) (lf 1007699) (lf 15302418532)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 7449862223) (lf 140754200232120)) (node (lf 97316510998665) (lf 101716973625493) (lf 999917328870719638) (lf 3187075)) (node (lf 12819112087) (lf 139100905971885) (lf 1153045214564909216) (lf 3227975)) (node (lf 11745435815) (lf 15369543813) (lf 68726792429645) (lf 1925155))) (node (node (node (lf 13221666949) (lf 136354877866086) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 53331750412305) (lf 68727732019293)) (node (lf 1220629) (lf 104465551376534) (lf 1126021967331868826) (lf 3293461)) (node (lf 53330676293649) (lf 140200686117039) (lf 486444291670442020) (lf 3195229)) (node (lf 97318121824421) (lf 963883583311200390) (lf 13503516619794991923246) (lf 105565196386356))) (node (node (lf 13356032135) (lf 106114751766697) (lf 12470404365078690807826) (lf 69826438225983)) (node (lf 14429642899) (lf 12819341499) (lf 123710025195735) (lf 3309863)) (node (lf 29140078370853) (lf 292768064666468384) (lf 60480052543526) (lf 3244399)) (node (lf 876589) (lf 1679555) (lf 15906709713) (lf 125357211287616))) (node (node (lf 13758734477) (lf 12550840499) (lf 52232641470535) (lf 141304358969569)) (node (lf 14698373275) (lf 11658630518499585720364) (lf 9371954918371161194702) (lf 3309875)) (node (lf 125905424130181) (lf 1597507) (lf 136904835915945) (lf 126453501706256)) (node (lf 4094042157) (lf 6241755149) (lf 679987) (lf 1925187)))) (node (node (node (node (lf 106662426886276) (lf 15772418144) (lf 106662426886276) (lf 106662426886276)) (lf 4228243495) (lf 14966989007) (lf 8389615707)) (node (lf 7674638256168252850316) (lf 828761849185206420) (lf 16711950553) (lf 3260675)) (node (lf 12819062927) (lf 1564735) (lf 1859683) (lf 3244363)) (node (lf 127004935774343) (lf 6912860231) (lf 16980484325) (lf 105564391079976))) (node (node (node (lf 1543626759) (lf 16644923512) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 12396644407632502292496) (lf 68727664902204)) (node (lf 12147925139) (lf 12953526441) (lf 1567320846287716428) (lf 3277079)) (node (lf 1843361) (lf 17114325179) (lf 130307497435301) (lf 3211615)) (node (lf 128104984289447) (lf 5369282628) (lf 16040911023) (lf 123157382692916))) (node (node (lf 92368171745412) (lf 12953460909) (lf 14698602707) (lf 69826371108926)) (node (lf 1761431) (lf 16845889723) (lf 140202833862871) (lf 3244331)) (node (lf 55528894308389) (lf 106115691323553) (lf 127008828350631) (lf 3252619)) (node (lf 483363) (lf 1794255) (lf 15638077617) (lf 136352327729216))) (node (node (lf 96216999387271) (lf 12550824083) (lf 51682885648454) (lf 17249050873)) (node (lf 12684845197) (lf 12953559227) (lf 53332689952801) (lf 3326269)) (node (lf 810742502202318980) (lf 811075) (lf 16712016041) (lf 138548129792016)) (node (lf 7315365933) (lf 15906480325) (lf 2056371) (lf 16644595832))))) (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 12684992677) (lf 5436465223) (lf 2039929)) (node (lf 13892968591) (lf 33538661720085) (lf 122610110881943) (lf 141304224555201)) (node (lf 103364831690900) (lf 106115557138605) (lf 53332622835744) (lf 3326271)) (node (lf 1368103) (lf 1613893) (lf 876643) (lf 548899))) (node (node (node (lf 9463472261) (lf 15301697636) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 16040845519) (lf 16980599003)) (node (lf 3422724115) (lf 12416508055) (lf 8255152219) (lf 3178765)) (node (lf 999903581619568782) (lf 12953575611) (lf 59930162520133) (lf 3211601)) (node (lf 1035923583082487942) (lf 56630687883271) (lf 15906480301) (lf 125355600674856))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 123709085556881) (lf 140754468946156)) (node (lf 1482901) (lf 1116998273120764072) (lf 69825498701911) (lf 3195173)) (node (lf 15100813457) (lf 1581121) (lf 1062977070777794724) (lf 3178861)) (node (lf 8560118009301034123428) (lf 630851) (lf 140203773452463) (lf 136351522422836))) (node (node (lf 9731940485) (lf 12953460881) (lf 14564237461) (lf 1153061708313116862)) (node (lf 262166) (lf 35738222026805) (lf 140202699612375) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 141300197695665) (lf 1071984270166769830) (lf 98965710602256)) (node (lf 1925293) (lf 1679437) (lf 1153052362061512880) (lf 15033172035)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 6375989319) (lf 136904835801273)) (node (lf 216190375440793612) (lf 32988905898004) (lf 999917878962176150) (lf 17248821441)) (node (lf 10805797015) (lf 139101174472877) (lf 141302345441489) (lf 3293509)) (node (lf 56628003266567) (lf 11953940561512599404548) (lf 1925347) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 139653278580836) (lf 11074117765) (lf 11074117765)) (lf 12819226767) (lf 1712209) (lf 16846119099)) (node (lf 12013707411) (lf 104465954128022) (lf 16846151899) (lf 3195157)) (node (lf 4362346513) (lf 1581247) (lf 59380406698052) (lf 3227987)) (node (lf 2751774756) (lf 127007486173319) (lf 1957999) (lf 136350717116456))) (node (node (lf 13355835527) (lf 106114751783057) (lf 1728595) (lf 140754468831420)) (node (lf 5838659591) (lf 8254890043) (lf 12913153249393756520526) (lf 3162407)) (node (lf 417827) (lf 35738221944865) (lf 56631493189671) (lf 3342701)) (node (lf 8560118009301034107016) (lf 876635) (lf 17248936173) (lf 13087801408))) (node (node (lf 13758505101) (lf 3557187603) (lf 14094467220) (lf 141304359002337)) (node (lf 1532059) (lf 68723839311925) (lf 14967038159) (lf 3326257)) (node (lf 125905692598437) (lf 9445602264933595480224) (lf 128108608659625) (lf 117657408552976)) (node (lf 128655344124076) (lf 6241755205) (lf 1007667) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 7449731087) (lf 136904768684216)) (node (lf 114908697043081) (lf 103915996881045) (lf 15101272279) (lf 3195139)) (node (lf 14966595735) (lf 16980091061) (lf 1153045214564843680) (lf 3293511)) (node (lf 127005338443943) (lf 1026932878448541828) (lf 68726792429613) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 6510223437) (lf 68727731888189)) (node (lf 3556941843) (lf 12953526453) (lf 68725987057755) (lf 3326229)) (node (lf 1297089473536073744) (lf 17114341567) (lf 59380406452260) (lf 3277149)) (node (lf 101716168335525) (lf 1035941177349128326) (lf 13503584176538449985582) (lf 12080144436))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 1761491) (lf 69827176546398)) (node (lf 14429642899) (lf 12685107379) (lf 140202833862875) (lf 3326247)) (node (lf 24741763391493) (lf 35738289045536) (lf 56631426072614) (lf 3285391)) (node (lf 385059) (lf 1794253) (lf 15906709681) (lf 126456722931776))) (node (node (lf 918828891648401540) (lf 12148170899) (lf 52232641470487) (lf 17249067233)) (node (lf 12550627475) (lf 11658900736126696767532) (lf 1843297) (lf 3178813)) (node (lf 99517413499013) (lf 565315) (lf 16712016101) (lf 9664552976)) (node (lf 7315267629) (lf 14027432133) (lf 67076786634802) (lf 1597547)))) (node (node (node (node (lf 1089541) (lf 136354475212896) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 16040730831) (lf 8389615675)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 136354476007638) (lf 3293443)) (node (lf 14966841487) (lf 69823350956091) (lf 6913040483) (lf 3260747)) (node (lf 11745419399) (lf 6912925767) (lf 15906676941) (lf 11274838056))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 35737416605737) (lf 15101206735) (lf 68727664771132)) (node (lf 1220755) (lf 16711688377) (lf 1826911) (lf 3293463)) (node (lf 12953329809) (lf 1564847) (lf 1062977070778040516) (lf 3244383)) (node (lf 101716168335497) (lf 573508) (lf 17114718415) (lf 125356405981236))) (node (node (lf 92368641532038) (lf 11879686289) (lf 14430134419) (lf 141304358985967)) (node (lf 14429642887) (lf 12550824091) (lf 15101321431) (lf 3260715)) (node (lf 55528088969221) (lf 106115557171377) (lf 131407143297191) (lf 3187075)) (node (lf 876603) (lf 1925327) (lf 1153052362330144976) (lf 138551351017536))) (node (node (lf 11745239183) (lf 1482805) (lf 51682885648406) (lf 141304224751841)) (node (lf 12684894357) (lf 139101174472891) (lf 53332555735073) (lf 3162431)) (node (lf 1026919682631073957) (lf 1614019) (lf 1117020816129425576) (lf 139647641436176)) (node (lf 11879686309) (lf 13758931085) (lf 1859795) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f2426c39f08f9 0xaba427c3a5098a 0x186c32d485184e6 0x81c104810290a7) (w 0xcac19a81ee90ab 0xcd62f6865a8657 0x120a42bc3ff00ed 0x12e42824859873e)) (q (w 0x2176300856290b7 0x11ac2ce8035072d 0x1164313864708d2 0x138c26c83e490bf) (w 0x218e2fa847e90c3 0x11ac01a80bf0039 0x17ec235486588d2 0x191a434c64710cf))) (q (q (w 0x2f4081486b8c4a 0x19fc3e9486d81da 0x1a343ef486f8d02 0x1f7a437c86f1042) (w 0x7ba438c8210286 0x154a194c3290666 0x19c432548738a3e 0x50c3ee48758c4a)) (q (w 0x1d8438d4877903e 0x21ee312864a90f3 0xaca43ec34503dd 0xd0c157487f8686) (w 0x123a441c7e11103 0x17b432b488589be 0x1922444c47d110f 0x20a40f7488b8c4a)))) (q (q (q (w 0x21ea446c16b02e6 0x1d84361487b8cde 0x7ba447c73d0d87 0x9540f7489182d6) (w 0x9b432b83249127 0x167432748958bde 0x1a8635086be912f 0xf4437087430e41)) (q (w 0x17040f746bf83c2 0x66415848998b1a 0x30413b829a9137 0x104c20b8888913b) (w 0x105e0b582a08827 0x1b8e0f086a50dc5 0x14ca444c45708d5 0xc5c325489f8be6))) (q (q (w 0x228e31481ee9143 0x1b0235dc75d0d75 0x7fc0f746c18d4a 0x1ff63fe801c914b) (w 0x72453c5a30c9d 0x131c28348a981da 0x22b60cd85669157 0x22be06383170535)) (q (w 0x7ba458c1950565 0x164c327433b8676 0x98c34283729167 0x22de310865a916b) (w 0xac245cc6030561 0x1b840f048bb84d6 0x22f621185cc8dc3 0xa3a45fc33508fd))))) (q (q (q (q (w 0x186c31f48c182ba 0x13d2462c2ef1187 0x48421088c78962 0x18bc30248c98252) (w 0x233605a828e9197 0xa2a467c5ef0c7d 0x131c23e48d18bea 0x235633e861091a7)) (q (w 0x235e1e888790ea5 0x115c43248d98b6a 0x219602a8381076a 0x184246dc3870775) (w 0x4d428348dd8ce6 0x2386312866091bf 0x1a62471c2250bcd 0x239600786dd0eba))) (q (q (w 0x239e181831503dd 0x4a2474c12d1191 0x164c31e48eb8272 0x23be2fe866891db) (w 0x14c2448c8910539 0xb9431e48f18bd6 0x23d6139829c91e7 0xd5225ac0f10969)) (q (w 0x7ba1aac64d05ca 0x14ca182c3050632 0x1a9435148f782ba 0x1a9613b80b28d47) (w 0xf44353875f0e31 0x81c0f746a780ca 0x214414e829b0672 0x2f400e48f984e6)))) (q (q (q (w 0x23f613c860491f7 0x179a47fc27903dd 0x4cc2824901885e 0x24162cf853e9207) (w 0x178420d85a707c9 0x177a483c3810bce 0x198a484c5e7040a 0x1214308490b8686)) (q (w 0x1264308490d8cce 0x199c21083b4921f 0xa9430949118702 0x156c02a84731222) (w 0xa9448649118abe 0x244e31681ee921b 0x179c4848661044a 0x203c1da841b0842))) (q (q (w 0xe044888613121a 0x24362af855b00aa 0x23a2488c2ef06b1 0xb9414448e989ee) (w 0x245e274848e922b 0xdcc1b8830d0651 0xdb248dc13b1233 0x24760f7832905fa)) (q (w 0x18ea48fc0cb01cd 0x1a6400749218c36 0xafc309469b8d36 0x249619782ae9247) (w 0x2ca493c42f0bbd 0x4cc07449298966 0x179c1fc85ac9257 0x3bc09245ad8bc2)))))) (q (q (q (q (q (w 0x24be371875a925b 0x18ea498c0cb01c5 0x10bc2f1493387e2 0x68447f82ae926b) (w 0x24e61398298926f 0x24dc13c82dd0c09 0x1f1249dc1a103de 0xc7432c493d84e6)) (q (w 0x25060778108927f 0x24e2472c8e503c1 0xaec47a494382f2 0x251621d850891eb) (w 0xa2a4a3c68b0fc1 0x1b740f049498bde 0x252e2f5852e8dbb 0xf424a6c12d01d1))) (q (q (w 0xbec0f7494f8e3a 0xc4c18081ee85f7 0x22424a9c7db12a3 0x22462c885fd05b6) (w 0x2556339867d1095 0x8940f7862911f9 0x12d247ec5e71212 0x15024abc62b09d6)) (q (w 0xcc14d49598b3a 0x2576015805c92b7 0x141a4afc2070535 0xaec49c49618266) (w 0x259615d885092c7 0x196a4b3c5ab0a81 0x1a4c00749698bde 0xcbc1b446938d2a)))) (q (q (q (w 0x25ae4a8829a8d2b 0x258c14d803311f5 0x68413982bb12a2 0x25b6065848291f7) (w 0x12fc4b7c3430cd1 0x244e2c8891292e3 0x18ac4b9c4eb0cd1 0x25de07883e492eb)) (q (w 0x198a4bcc27905c5 0xafc3e8497b8c4a 0x25fe1c083b492fb 0x24ba4c0c3050c95) (w 0x196c11185b5063e 0x17ec4c0492f8cae 0xf7c47ec41b11fa 0x1542398381076a))) (q (q (w 0x260e22788d29303 0x156c0d0855d1301 0x203c47e49818abe 0x6844c0849912fe) (w 0x18442ae855f00aa 0x5740d748fd8ab6 0x261609c810c9303 0x150a47ec67d11f9)) (q (w 0xf7c47d4987872a 0xaec30b8499076a 0x23ee2ad80550702 0x3a24c4c4c70a09) (w 0xbbc476498b8172 0x263e0768106931b 0x2724c8c05512fd 0x233c145499380da))))) (q (q (q (q (w 0x2656135828a919f 0x21964c8849910c9 0x43408380671151 0x17d446948a988ce) (w 0x265e12f809c9323 0x7bc00e807180e2 0x2666091833901da 0x10ec3b4813911d6)) (q (w 0x108407380cb0a0e 0xe041da84250836 0x131c3ed81a100aa 0x141a4cdc7d10fc2) (w 0x1a2c4cd499d8876 0xe044cc88e89337 0x1da409687db00aa 0x265c0f748e98262))) (q (q (w 0x49c00e80ef00ce 0x108447482ab01a6 0x1da443284250836 0xe044cd812d0262) (w 0x1a2c3ed81a100aa 0xeac43248e98ce6 0x237a474c8e91333 0x237e475877d0876)) (q (w 0xce431889830c09 0x21041cc88df0552 0x11c2154c813098e 0x32c15448df872a) (w 0x1084339895501ce 0x4cc2ae83dd084a 0x266443288fd11d2 0x4a409c877e8553)))) (q (q (q (w 0xd4c1ac831d048a 0x27c013801c8abb 0x157409c80d3013a 0xd64122877f046e) (w 0x9e09982ef0f66 0xa2c2aec0b508dd 0x8dc47685e290cb 0x186c09982ef06b2)) (q (w 0x108420d8425004e 0xe0402a855b0abe 0x1eca013c6730552 0x1812154c7a3098e) (w 0x234a4c1c45b04f6 0x3b4059499b88a2 0x9ec4d0c0bf133f 0x7c00e89a388b6))) (q (q (w 0x1c743ae8699001e 0x266c4c484b907a2 0x39c06580cd019e 0x1edc3e186730f96) (w 0x9c3dd87c90f06 0x1541c083990266 0xeac20288fb11fa 0xcf4334402791d2)) (q (w 0x9e0cd80268d33 0x9a238ec19b0f39 0xa9c2f3890911d6 0xb040d082bf054a) (w 0x106c21280270c26 0x9e2af855b0842 0x9c1c089990769 0x3c4083402780aa))))))) (q (q (q (q (q (q (w 0x23a622b848e876b 0xb7e17082df0c09 0x1cf2170c24506b1 0x134c43cc3d110f2) (w 0xb6616c831a89a7 0x22234cc62d0d31 0xc1c17d48eb8456 0x23ee272866085f7)) (q (w 0xa3a47ec2bb0c25 0x1274308499982a6 0x156c48688231337 0x10944bb455b804e) (w 0xe044308129024a 0x25de1c38470921b 0x156c01386891045 0x269e22b846c934b))) (q (q (w 0x156e2ad86731349 0xa344d2c5f30a61 0x179c1fc85e09353 0x26b624c86169357) (w 0x26be24085f10aa5 0xa624d8c5770c25 0x81432485fd03fe 0x26d612883709367)) (q (w 0x18524dbc07f013d 0x14842b249b9893a 0x256c4b149bb8ada 0x1354246495b84e6) (w 0x117c24849bd88ba 0x210417d49bf81ae 0xc340f749c18616 0xe1c2a249c385fa)))) (q (q (q (w 0x220e0658882938b 0x79413a81810531 0x14c02a82b083cb 0x2726104810c938f) (w 0x272e2d885b30d7d 0x158a4e6c5f10aad 0x61c2aa49cf8a42 0x974128891c93a3)) (q (w 0x94417d49199232 0x1ee43e28860923b 0xdcc12e832890c3 0xe642b449d386da) (w 0x15b430b49d58b5e 0xdcc12d832893af 0x1fc11a49d986da 0x27760d082ac93b7))) (q (q (w 0x23a24efc0ef05c5 0x3bc08348e9892e 0x278e2ce864893c3 0x12024f2c6491081) (w 0x89c45249e7873e 0x27a60258564914b 0xa6c15082751149 0x17e433149eb86e6)) (q (w 0x19824f7c56913db 0x1a8c00749f18b72 0x14842b585648d47 0x27d60d282b093e7) (w 0xdcc1b8832d05f5 0x27e603f812893ef 0xa7219dc3410675 0x8b415649fb82f6))))) (q (q (q (q (w 0x214411482b093fb 0x18a40f789ff84e6 0x280e2c985e49403 0xa72502c51f0aa9) (w 0x1374247495f92be 0x282634187de940f 0x282505c33b10a1 0xbc0864a0d8896)) (q (w 0x284628f8556941f 0x27fc47c4a13873e 0x2856198885091f3 0x26250bc9130cc5) (w 0xab250cc049009a 0xcb44da4a1b80a2 0x26d618782ff03de 0x287618782ff03dd))) (q (q (w 0x196250fc5210ac1 0x17044894a218c36 0x21f4511c6670cca 0x274a43ec5b90d32) (w 0x151248ec9f7123a 0x289632389f78bf2 0x244c0f7833d0cc9 0x17f42c58648944f)) (q (w 0xc2c1b6829b13d6 0xbc104818093d7 0x215e01888569453 0x18c2475c04d11d5) (w 0x16342e646318b22 0xece1c083b28b9b 0x148a1dbc381076d 0xdfc1cb4523870a)))) (q (q (q (w 0x22f62c688bc872f 0x166a50ac2b71429 0x160c2cc459b8b06 0x6460a681908b33) (w 0x9c20c9c14d0325 0xdec22a4271829e 0xe3e1bb838e88ab 0x5921d4c3790751)) (q (w 0x16142db41658296 0x16d62c285b48b6f 0x5a20b3c14b02cd 0xaec4ad41698296) (w 0x26ce18a89b292b7 0x2432483c1e7120d 0x4fc4ec490d827a 0x217e1f0885e93b3))) (q (q (w 0x272a209c4cd0825 0xdfc45449cb8b0a 0x1a7e34f800e9153 0x3a34bc697001d) (w 0x1b640f0400f8d3a 0x1b6636d81e08d3b 0x9c20f0c6df03c1 0x1bd413846db8de6)) (q (w 0x9c637882708dbf 0xf42378c71907a1 0x1c7c1e846f38e36 0x1c6639083d08deb) (w 0x11521e8c72307a1 0x1cc422a471b8e5e 0x115639684548e3f 0x1ae237fc75f0dfd)))))) (q (q (q (q (q (w 0x1d7c36746b98ebe 0x1c863af87508d9f 0x9c234ec75f0d39 0x1d7c37842718ebe) (w 0x11563af84548de3 0x1b1a357c7610d5d 0x1d8439a46c78ec2 0x1cb63b087488e47)) (q (w 0x1b6234bc7610d2d 0x1d8437946d98ec2 0x1ac63ae86b08de7 0x1b4a364c75d0d91) (w 0x1d7438646d38eba 0x1c563ae87148e1b 0x1c6a36dc75d0db5 0x1d5c354471b8eba))) (q (q (w 0x1bae3ab86ea8d53 0x782007c757001d 0x1d5c37a41e18eae 0x1aae3a186aa8deb) (w 0x1c3a35ac7430d69 0x1d0c38b470f8e86 0x1cae3a1872a8e2f 0x1d02397c7430e71)) (q (w 0x1d0c34f47318e86 0x1c663a187188d3f 0x1b32383c7090e0d 0x1c2436b46cd8e12) (w 0x1ade38486b68daf 0x1b1237ec7090df9 0x1c2437746c58e12 0x1c263fc801c8ddf)))) (q (q (q (w 0x721edc3db0039 0xdfc00e43838706 0x1cd63c4801c86ff 0x7239cc7f70039) (w 0xe0400e437586ea 0xe161c2801c8703 0x721eac3d50039 0x1e8400e43e187c2)) (q (w 0x1d0e3f6801c8e83 0x723a4c7cf0039 0x201400e47519002 0x1d763f2801c8eaf) (w 0x723afc7f10039 0x1ee400e47618fd2 0x763b6801c8f13 0xf9200dc01b07c9))) (q (q (w 0x641f24015802a 0xf9649b82b28033 0x22a23b6c3d710bd 0x5744d447a18272) (w 0x1f3e0ae85368f73 0x1f960ae889f0511 0x1fa6137826d11c9 0x1fb6147828b02b6)) (q (w 0x5400c801b0ff9 0x66c2b247f1907a 0x135c27080188fef 0x200619d82ae8ff3) (w 0x160c0fb83f10d7d 0x1f02402c5310a66 0xe8434d485f873e 0x22a623f848308a6))))) (q (q (q (q (w 0x144249bc1710539 0x158a4d4c4e1087e 0x28b62dc8a2b8336 0x11ba517c32d06e1) (w 0xcc14c4a31870e 0x7bc0f282751467 0xdcc1b689b3044e 0x28a408641e593d6)) (q (w 0x192c10288a29367 0x126430a42058c9e 0x62c0c688e49147 0x27ae312866491cb) (w 0x6020f2c30b03c9 0xa6414d80330416 0x28d6327864b0bfa 0x96e12d824f03dd))) (q (q (w 0x277a45bc4c3116d 0x52c0d64a3784ea 0x117425a4a39829a 0x2ca51dc62709d2) (w 0x9dc51ec45f01aa 0x1dca51fc0bd01da 0x3c35e4a41827e 0x2492522c0d11487)) (q (w 0x249613982b701ba 0x1a52293c5270bed 0x14ac2fb4a47825a 0x292e15b89389493) (w 0xa7a526c4e70fe1 0x9cc05a8a4f82a6 0x294e314864a94a3 0xbe617c81e10df1)))) (q (q (q (w 0xe5a52ac1390ed1 0x17f41fe829f006e 0x31c325864f08de 0x31c2354a5788ae) (w 0x13bc27487f094b3 0x6400d874894b7 0x643ab4a5d802a 0xdba52fc845002a)) (q (w 0xadc1b44a61866e 0x1ec036809894c7 0x299e15b82ae94cb 0x291a534c9250fa9) (w 0x14c43c74a47856e 0x392535c14b02a2 0x54c49c4a6d8176 0xdf43f58533056e))) (q (q (w 0x37c3ab4a6f86ee 0x162431e883e94e3 0x1bdc17a4a738b06 0x29de05a846a94eb) (w 0xffc53cc031072d 0x29ee063810d08de 0x18fa53ec5890c75 0x36c3fe4a7f8c3e)) (q (w 0x86c32c4a8181aa 0x86c32e4a838432 0x76c1244a858432 0x2d407441d583aa) (w 0x293e1398a4e83b7 0x6ba543c273053d 0x27aa544c0e7007e 0x2a363368a8b8686)))))))) (q (q (q (q (q (q (q (w 0x2a3e33c813b14c1 0x9242cd872d0dcd 0x2a460fb83ed0e5b 0x166a549c9250fbd) (w 0xfb454ac6f10e8e 0x2a5254bc58303ee 0xe641e04a958b06 0x115c18b8a7a9533)) (q (w 0x7dc54a4a9b825a 0x2a7e0a981ae953b 0x195a530c67914c1 0x17ac28f8aa18b6a) (w 0x9240e981f3100a 0x2a8e37986e70ea6 0x2a96124869d0dc9 0x2a4a553c0230a6d))) (q (q (w 0x1c92549c1331536 0x7dc2cd47258de2 0x9cc15b829a9537 0x1a4c35680ba9553) (w 0x276e19f89da9557 0x3a2556c66d11c1 0xddc1df4aaf8046 0x1b041e84ab186f2)) (q (w 0x2a2429880d10b0e 0x1b9410a82488d83 0x1f643ed86f103de 0x20c40d088e69567) (w 0xad450286bf0b02 0xd4c18e8655063e 0xc0c1398ab30472 0x6ac54382e5062a)))) (q (q (q (w 0x29ac360815303e6 0x2a5c05a80a50196 0x10dc55880e901ce 0x14c2181c4c30812) (w 0x16e42914ab38b0e 0x19b447082730c0a 0xefa55ac4570c4a 0x34454480410a5a)) (q (w 0x7dc2cd87470d72 0x2ade07380e9014a 0x210a55cc66d13d5 0x2aee25f84d3151a) (w 0x2ad63ed8ab50fc1 0x14dc068838d1485 0x3a40528ab11512 0x1b6c36e4a4381ce))) (q (q (w 0x29241df4abd85a2 0xd4c55e8a450082 0x54c0af8a8705ca 0xf3c25484ab1486) (w 0x2ad411c823f1576 0x2d40528ab714d6 0x10dc55880e901ce 0xc0c20484bf04fe)) (q (w 0x142428289250876 0x16d432c43039526 0x1d4c18f86231493 0x1bcc35f81ab0aae) (w 0xefc21b8a430a56 0x20fc06e84950732 0x1ffc54b84570f2e 0x24943ef823f0472))))) (q (q (q (q (w 0x6ae20484bf0986 0x4fc511830714c1 0x19e421d877d066e 0x35c3a84ab5846e) (w 0x2af42fb4abb81be 0x14ac54382e506a6 0x12a42558a4302a6 0x12541cc83bf09a6)) (q (w 0x2adc05a80a50196 0x9fc21b80e901ce 0x1ffc3cb883f0812 0x1f7c11f823908ae) (w 0x6ac25f884b156a 0x2a4c28485050606 0x92437783d08357 0x2a0c0fa85830b2a))) (q (q (w 0x230c26184c90c76 0xc2453143038c36 0xb342fb44ab865e 0x1e1c3f9837d154a) (w 0xc0c54181f506f6 0x1252166c61b1186 0x14ae22b830381ba 0x6ba521c3c10732)) (q (w 0x160c53e4a6382be 0x12fc27e8a4294fb 0x1c00580d09527 0xb3417486bf01ce) (w 0x1af446181f51506 0x14242048a7d0dea 0x186c31d85950986 0x1b7436d85f6800f)))) (q (q (q (w 0xdec3c3800d06fa 0x29f4166800705d2 0x230c0fa861b1506 0x34400080ba800f) (w 0x1bd435686bd059b 0x1f3255ac0a50de2 0x3a40738ab514de 0x29f413f8007048a)) (q (w 0xb9426185090812 0x186c31d85951186 0x16d428f85f6800f 0x5340a581ae94df) (w 0x2ade0fa8642956b 0xba453f4abf8b2e 0x39c05282cc9583 0x1abc35c8ac381d2))) (q (q (w 0x2afc12486e70dca 0x291402083be958b 0x6bc052815f0a5a 0x187431d80e901ce) (w 0x134e2048a7d09a6 0xbec530c13f14c1 0x1fd43e6876b1006 0x18ea269c50909a6)) (q (w 0x252e2ca83e91296 0x2b1410a821709a5 0x14244a5823704fe 0x1c3c37644d39526) (w 0x134e55a84d28ddb 0x1b8435a86a11585 0x8e455a8ac114fa 0x2a4c55f827f09a6)))))) (q (q (q (q (q (w 0x2b0e29485f689a7 0x1424003843b09a5 0x1e12269c1ab1526 0x2a141658aa5124a) (w 0x1f82549c8c310a6 0x254c5274ac589e2 0x4a40c3807f035e 0x13c413980dd056a)) (q (w 0x1da43f080c70686 0x4c4099812d0956 0x4cc0988a930957 0x29f455f84d30a0a) (w 0x155a0d5c2370356 0x85c50244d38082 0x147c2984a4f8436 0xadc4e082a09527))) (q (q (w 0x103c20a8552957f 0x134e01f84d2958f 0x18941a184f10cc9 0x2b2e3ef87e11593) (w 0x2b360eb8a9114d5 0x14ba567c5b90bcd 0x64c0d74ad18a3e 0x2a9e0af8aa695a7)) (q (w 0x1f7c3ed88e7053d 0x24e255fc273157e 0x1f6456ac2b70616 0x2d455f4ad7907e) (w 0xd044bd4abf81d2 0x2ea56dc5c115b3 0x29412486e70d5e 0x2afc07380e9042a)))) (q (q (q (w 0x9fc0a981f302be 0x74c1f98a948d5f 0x14da56ec8050a62 0x196256fc3ef07e6) (w 0x16d40e98ae18646 0x1bbc3ac8a830492 0xf4438c85eb0e06 0x2a4c29885870dea)) (q (w 0x13ec3578adf153a 0x1f32357c4c90946 0x1a9a571c7ff0d0a 0x291401e809107ea) (w 0x2940a9815f15ae 0x2b7c54e86c087eb 0x3a455a80a507ea 0x1324357824101ce))) (q (q (w 0x90627d84f90946 0xfd625280a908a9 0x16d41e283cd0979 0x3941fa85f70a3e) (w 0x1b40f746a78e42 0x30c3a4819f1432 0x1da418b8a3f150e 0xad415b87df0fb6)) (q (w 0xb4435380cb10a2 0x1c8c32d8657063a 0x1b9c37282c90c46 0x7cc56b8249154a) (w 0x9cc11b81530296 0x7dc39646a7950a 0x1b0606e82b48d5f 0x61c0d7472d84e6))))) (q (q (q (q (w 0x196c18e872d15cb 0x2b7c35785310bd6 0x2a1409681310d4e 0x2af42058a6e8d4f) (w 0x1c841fa865b0cae 0x3a43728623014a 0x2b5c1248aa501ce 0x2a1413f815303e6)) (q (w 0x1d6c36b8ad28d5f 0x17ac32b840b0b6a 0x1abc5448a930a62 0x141c5428a91159a) (w 0x29be18b8a868d5f 0x2afc4ff82b70fbe 0x3a405a80e70196 0x196c2f58adc9523))) (q (q (w 0x61c15a831d116e 0x32c5488153035e 0x1abc21a80e7156a 0x90454286a70a0e) (w 0x2b8c120c1ab04e6 0xa7c2fe864a8d4f 0x1d1c35c80d08d5f 0x14bc18588b28d73)) (q (w 0xddc1be87ff0f9a 0x2a72120c6a70482 0x1041e046a787e6 0x39c07480a5148a) (w 0x2a1627c813302be 0x1bcc18f87531491 0x2a4c2f585870d7e 0x2a14524cadf0a62)))) (q (q (q (w 0x128c26486a714d6 0x90411f82390356 0x2a6c371874e950b 0x161432b4a918b06) (w 0x1acc05d4abf8b12 0xb941a9831f03c2 0x3a405a80a5150e 0x54c0a5815f01ce)) (q (w 0x4cc11f823904fe 0xc7c45b4acd957e 0x24ba353ca910d4e 0x1a9c2988a930bd6) (w 0x2a4429846a7957e 0x197432b831f0bd6 0x2ad41f586a70816 0x6ac5428507159a))) (q (q (w 0x90411f82390266 0xc7c311865a8d4f 0x2a6c35c80e6950b 0xddc1be83c70a5e) (w 0x4cc3538009001a 0x1a143f0400d8482 0x19e442542418cda 0x2b2a1e3c2410fbe)) (q (w 0x14ba353c3c7124a 0x16e433346b987e6 0x1a9e00686a6924b 0x11ba565c51f09a5) (w 0x2b4e1c38acd88ae 0x291456bc041077e 0x3a40af80a5016a 0x2b76353813301ce))))))) (q (q (q (q (q (q (w 0x1b4454d8a930325 0x29435186970e9e 0xd4a573c1af01d2 0x2a245734ae985ca) (w 0x4cc11c80e715be 0x1d1c367819295cf 0x14dc2998a9b0a3e 0x2b7c5738aaf035e)) (q (w 0x4cc0d58add1512 0x191a353c6a70472 0x1b3e33686250b26 0x2a6e3cb879914d6) (w 0x1ffc40186cf0a5d 0x2a6c353837706fa 0x2ac072400d801a 0x14a42fb845507ea))) (q (q (w 0x2a9416882cb0c7a 0x9244298abf0dca 0x2a0c25b813109f6 0x2a821fac1f30c36) (w 0x92404884f9086a 0x1c8435486eb00ca 0xf456586ad0d66 0x3a40528aab0176)) (q (w 0x7cc0af83f501ce 0xfd630d8a830972 0x195c55184110781 0x4c427f84fb157e) (w 0x186c54184b70972 0x1b3e35080d08d4f 0x14cc28f81930daa 0x2945558aaf1537)))) (q (q (q (w 0x2a0c0d780e701d2 0x195a550ca890c36 0x2a8e26485070816 0x18f2559c5831565) (w 0x2a8256ec59703ea 0xfd613f83f50d4e 0x77c2c382710bed 0x2ec35684550de2)) (q (w 0x57c07380e9014a 0x115618f835284e3 0x2acc52486bf0c72 0xfd40998aa304e2) (w 0x2a0c25b84b904fe 0x28c2138c61b15ba 0x14cc1fac457018e 0x12aa353c14b02a2))) (q (q (w 0x2ac43538271046e 0x24621d80909493 0x299a31ac6351585 0x10c41e04a6784e6) (w 0x2440ea86f11543 0xf435486eb00ca 0x2aac35686b30082 0x39c07480a50176)) (q (w 0x12dc25c827f1492 0x57c0f98ab10d4e 0x29456b8aaa807b 0x4cc07380e9016a) (w 0x1a9c13f815f007a 0x294555403d9562 0x24601b837e80cb 0xc5578a9b035d))))) (q (q (q (q (w 0x1aa603280e883ab 0x2ac413f81d583aa 0x39c0998a890d4e 0x3401e82390266) (w 0x9fc35446ad8356 0x1b4c37446a98d4e 0x147c0fb81930492 0x6bc2998537042e)) (q (w 0x752354c6a9155e 0x1a9c13f86a90476 0x8dc2558a8901ce 0x12ae21d83c283ab) (w 0x1aa62cb88f115b9 0x9c401e86ad03a9 0x6ac0068ab10d4e 0x29435e80d0801b))) (q (q (w 0x39c07486f50082 0xf0c1df84ff0862 0x12dc0638acd070e 0x343f588270972) (w 0xc5c09c8a7a807b 0x6ae122877308ae 0x1f54185868514ad 0x3401e882d0356)) (q (w 0xefc557838e807b 0x115c24a8399086e 0x5a454486a28357 0x39c0748aaf014a) (w 0xe6438883bf0d9a 0x9fc48f84950356 0x5a622b87eb0f1e 0x5a20d5c021035d)))) (q (q (q (w 0x142425f823f0266 0x5a653481330a0a 0x5400d80190e85 0x3401e816883ab) (w 0xf60fb8ab6801b 0x6ca0b4c5b90cd1 0x19b4325427182be 0x192356c6250d4f)) (q (w 0x6c407380e9007e 0x3243a846b39472 0x1b360a981b28d7b 0x1f7c18b80c7150e) (w 0x9c455886b28dd3 0x19e41b746b384fe 0x1ace00686b28dd7 0x23c60748a510365))) (q (q (w 0xf0a51cc13b0219 0x31c2374a4987ea 0x292252bc45714a3 0x2a1a524c6b309fe) (w 0xc7432d49b39366 0x29763ed8a5c9513 0x19a254dc6790cc9 0x18fc2e083450c32)) (q (w 0x254c46187e1158a 0x1ba406389b305ca 0x1ba609681330352 0x6c40c3832f0e59) (w 0x254e3aa85b48e5b 0x2924359872d0dd1 0x99c3bf46b3801a 0x160c2c3852e8dd3)))))) (q (q (q (q (q (w 0x292631186588e5b 0x222a557c5bf11c1 0x27255bc3150b4a 0x24fa561c0810886) (w 0xeac216493f8b5e 0x13bc04084430b76 0x32c0c382b4958b 0xd6417288f095af)) (q (w 0x1acc3ea800d0266 0x288c12e836e801b 0x23c633c83370276 0x2b9e38c874d0b31) (w 0x29a2575c75b0b69 0x36359800d068e 0x1c4c0c38a630d2d 0x15242dc83a90ad2))) (q (q (w 0x57c03246b38732 0x1acc405851f0a66 0xefc1e18041080e 0x11c423583870bfe) (w 0x2d43f1878b04fe 0x130c54b46b3814a 0x147c49784f9000e 0x2a9c299823f0bd6)) (q (w 0x101c032815f04e2 0x20541df83c30082 0x2d423886b3070e 0x13dc24f80e701d2) (w 0x20343f1878b04fe 0x1e00688090fa2 0x1b8222ac2e908a9 0x29ba359c239047e)))) (q (q (q (w 0xc841ab4a69818e 0x16f40d0856294df 0x2bb63368ab6952f 0x6c00a80190eb9) (w 0x2bc62798aef901e 0xc24063813b1365 0x31c5544af38352 0x1e57980069553)) (q (w 0x2bce15b832d06d5 0x291a57ac0c71365 0x4c43b782670612 0x3400381330fa2) (w 0x1c0e3818324800f 0x1992523c5f90cd1 0x18943368ab70676 0x2bde22b8494956f))) (q (q (w 0x2be637887330979 0x193257dca850d7d 0xcac50b4afd8c52 0x285e33c825d04a2) (w 0xefa57fc3ab0ad1 0x147c2994b01871a 0x2aa61848aa89607 0x1252582c3ed0c75)) (q (w 0x4fc1b74b07923e 0x16bc32b4b0984ce 0x158411681ee9617 0x16942fc86290aca) (w 0x272586c64f0c96 0x4e404d4b0f80ce 0x1922588c0810886 0x16f42b34b138c52))))) (q (q (q (q (w 0x2c5e2d28648962b 0x24258cc387077d 0x541cb4b1b8032 0x19842fc8562963b) (w 0x2c7e2b886730b72 0x2c8633085f90ac1 0x15c458f85b9004e 0xd145114b1f8ce6)) (q (w 0x132426187189647 0x1324261894e964b 0x2ca645b894e964f 0x6c2595c4310a0d) (w 0x6c52f4b2d8472 0x12642354a5f908a 0x13bc52e4b2f88ae 0x3744404b3189d2))) (q (q (w 0x2cd621186689667 0x7ba21cc4390a11 0x211259bc25d04a2 0x2ce62c685910cc2) (w 0x2cee06583990929 0xe0259ec2530139 0x187431d4b3f8182 0x2d0e25f85069683)) (q (w 0xa6a291c58f0a45 0x117c1c14a339466 0x2d1e30d8656968b 0x21aa5a4c06f0219) (w 0x1fc04e4b4b8b46 0xe1c5814b4d84a6 0x2d4619f89dc969f 0x23e24b5c0c712d5)))) (q (q (q (w 0x4cc40780c7123e 0x1c00682bb0fa2 0x2d5603d809896a7 0x1c5a982c50c25) (w 0x54c5a7846e96af 0x31c14d82a10c06 0xb142b8880b0612 0x2d4c345880916ae)) (q (w 0x141a003c007001a 0xae43d3400d881e 0x2d4e1788358969f 0x14ba5abca4f06ad) (w 0x19a25acc3890b2a 0xff41cb4b5b89e2 0x2d7e563850696bb 0x154a5b0c70f0e99))) (q (q (w 0x2d7c5b1c40b080e 0x2d963a985b696bf 0x1232121c24306b1 0x15cc5164b6789ce) (w 0x15842ad8562945b 0xbbc31e455b8ca2 0x1084245897e96d3 0xb74318448b80a6)) (q (w 0x2db6098899c96d7 0x2dbe0c380cb0565 0x494091822f0111 0x2dc63418646845f) (w 0x189c5b9c59d0c8d 0x26d64da89d296eb 0x285a5bbc41b12fd 0x16543204b798b72))))))))) (q (q (q (q (q (q (q (q (w 0x27a602489e88c83 0x14ba5bdc67d0c29 0x1694327452f8b26 0x8b42af81a696fb) (w 0x19c44bd4b7f80aa 0x26d634289b49703 0xeda5c1c07f0241 0x2e16248848f0842)) (q (w 0x6025c3c6850f39 0x6025c4c0370a76 0x2825c5c29d12be 0x11642374b8d80da) (w 0x27364e6884c971f 0xc7406582b3030e 0x2e461cf885310b2 0x2e4e2d081790a81))) (q (q (w 0x158a5cac5710c25 0x1502013c561004e 0x148429f4b978a42 0x8c44fe4b998ada) (w 0x34c06c874093fb 0x2e7622b84909737 0x26ea5cfc1871425 0x286c4b24ba1834a)) (q (w 0x19f44d8496584e6 0x2e8e02881a69437 0xbf617e825b1235 0x9a43ac31110e9) (w 0x184a5d2c56d0a42 0x33c3514ba78ada 0x253c1e888a9019a 0x104e20984189753)))) (q (q (q (w 0x276220cc38708d1 0x125c44442fd85fa 0x250e189894293b3 0x2e724fdc0c313f5) (w 0x46c0824bab81be 0x13042824117822e 0xd625d6c4b70237 0xef201ec2f1007a)) (q (w 0xd42354baf885e 0x1a24288403588d2 0x2ece2e086669763 0x145a5dac3110c95) (w 0x2ee63418bb78896 0x234a5ddc0870251 0x199a5dec37b06f2 0x23da5dfc5bf09c2))) (q (q (w 0x5f25e0c37d06ee 0xc443274bc38416 0x2eee2718bba978b 0x199a5e3c4e50ccd) (w 0x12425e4c5bf09e6 0x123a5e5c48f0842 0x19ac4f54bcd8932 0x2f465de87e6979f)) (q (w 0x154a5e9c49d08d5 0x15c43084bd58b5e 0x2f662b6861097af 0x18425edc1490a2d) (w 0x50428c4bdd8aee 0x2f7e06d8a068a33 0x2f862468053091d 0x12525f1c4570932))))) (q (q (q (q (w 0x1a243084be581b6 0x1442484be78936 0x2fae222851a97d3 0x156a5f6c13d0a29) (w 0xa4c2a0455b8b72 0x16742d1839697df 0x2fce042812897e3 0x145a5fac5fb17c1)) (q (w 0x76c2354bf789ca 0x2fee26e851097f3 0x2c4a5fec45b08d5 0x107c3334b138b3a) (w 0x2f841c04bff883a 0x11a42fd86469803 0x2f821fcc3f707f2 0x15d430b4c0388ba))) (q (q (w 0x301e1778288980b 0x3026224806f0141 0x2b6a605c317112d 0x2ba43264adb8cda) (w 0x30362e185e095d3 0x1232607c1a90afd 0x117448b4c11876e 0x150c5e1853e922f)) (q (w 0x72a609c5ff1787 0x16842a34c158336 0x30663418896982f 0x191a60dc26b0569) (w 0x3076312859d0cda 0xac260fc21f0b6d 0x1a244dc4c218336 0x26564ca82ae9847)))) (q (q (q (w 0x1982612c5af12f5 0x13845574c2789ba 0x30a63698192955f 0x1502615c20902f9) (w 0xd0c15a4c2d8b42 0x30c615c829a985f 0x61c2d788ef185d 0xd4a477c5570aa6)) (q (w 0xcf451b4c3385de 0x7bc4898951146f 0x2d1261ac25f04a6 0x2d16249848f0762) (w 0x224a61bc06f0209 0x128c1e848938496 0x16e42b34c3987e6 0x30f601b817c9877))) (q (q (w 0x150461fc53f040e 0x167444b86470bf2 0x87c0c84c418cfa 0x1fda621c5530aae) (w 0x31c14e4c458a42 0x193a623c2730576 0x2bf2624c3110d0a 0x25ea57ec1ef060a)) (q (w 0xb540f74c4b8676 0x31363258647041e 0x18f401086a31871 0x313e144863f0516) (w 0x2d9a3f4c7e90515 0xbcc31f4b6788ba 0xeac214849498a3 0x15bc62240898112)))))) (q (q (q (q (q (w 0xa240fd8642988b 0x53c6034c5385e6 0x1cd262ac7830296 0x30c39a4c5781b2) (w 0x316e55a878098b3 0x39a62ec39f0aad 0xc741a94c5f8266 0x318e3ca895098c3)) (q (w 0x31760a8814d18b9 0x319655a85790f01 0xa6a49bc0c9126d 0x35c06089ff1122) (w 0x226a448c2b904e6 0x224439a889b81be 0x31743c58605126e 0xae42b987910a46))) (q (q (w 0x17dc55a844f0f02 0x5440a7861b18ca 0xcec156489184e6 0x1e5414e895f0372) (w 0xac20dcc2b904e6 0x30439a819901b2 0x1e6413982b90372 0x1c842db4c679122)) (q (w 0x319e6338c5a8e43 0x319c06481b918b5 0x22ba0dcc8910f32 0x6e43cb889184e6) (w 0x37415841b98572 0x6e60dc8c5a915f 0x3162633c59314d5 0x9cc1588199017a)))) (q (q (q (w 0xa40e54c698572 0x6e41558c5702e2 0x31620dcc0ad0572 0x2b40dc82ad00a2) (w 0x6e615c827318d2 0x31660ca833f0565 0xcfc15980d318ad 0xa740b88c63032a)) (q (w 0x6e415c82730536 0x273e0d089ce8373 0x11fa62bc5930a61 0x6e462d4887910e) (w 0x6400d87348373 0x5e44b34c63802a 0x25ee2dc897a98d3 0x1c7a635c3f10775))) (q (q (w 0x19cc3094c6d8dea 0x19a42fd849498df 0x186c263865698e3 0x2c560cb8b1498e7) (w 0x25fa63ac3b90a01 0x315263bc5630846 0xe6458c4c558372 0x31ee622846f18f3)) (q (w 0x14ca63ecc770fed 0x31ec3c78c7f9462 0x1e043c881510296 0x17dc2278ab518ba) (w 0x53c14680b502a2 0x31ee0dc87830296 0x31543c282bd18b5 0x11fc25f8a9a98b7))))) (q (q (q (q (w 0x224c1b44a9b8662 0x2ad413c813b0f02 0xcc454d80cb055e 0x1e540a7828905ca) (w 0x18640dc87830296 0x1e1430d87990bda 0x2a6e62d8c7b18aa 0x22ca62dc2c10c2d)) (q (w 0x53c14648b385ca 0x31ee0dc87830296 0x11ba640c2e50c95 0x2d44bb4c838bf6) (w 0x321e2e08a1c990b 0x17da644c41d0a35 0x5440a784510c42 0x12f61f584bc9917))) (q (q (w 0x287a481c4c71205 0x319406c8791121a 0xffc1cb873518ba 0x11bc18e85af0062) (w 0x17b422783350cae 0x1a0c6404c5d8f2a 0x31742fb8c658c32 0x41c076810d02a2)) (q (w 0x2d454d8797027a 0x53c0a5828905ca 0x31760dc878318f6 0x6e43c18c650511) (w 0x39a632c14f0296 0x54463285f708ee 0x31740a78a9b0f2e 0x1f419f812898cb)))) (q (q (q (w 0x1b439a81ef01b2 0x3194097876300ce 0x3b40778c5d097e 0x1e3409e810d020e) (w 0x2d414482e51206 0x52c3ca814f18f6 0x11ba646c1b90f06 0x229c08685fb14f2)) (q (w 0x2d4172864b112e 0x53c0a1828d0512 0x1a1c0dc87830296 0xcd253cca9b0f2e) (w 0x1bdc23f86ff0646 0xa2428282f701c2 0x29e43c684c718f6 0x52c0a78c8d0f0a))) (q (q (w 0x2a6c0ee81d703a2 0x22fa646c1b90f06 0x12f428380e10646 0x1bdc37d86ff0e5e) (w 0x7740eb81d105ee 0x234a0e8c4c71536 0x75e55184070bda 0x12f41f587330de2)) (q (w 0xa240e881330a0e 0x53c2638c7b1916 0x2a6c3c987870296 0x74664681b90f06) (w 0x4b40978bb90ec5 0x1e1462e8c65097e 0x1e5c0e8878d14f2 0x9e44ef41d19536))))))) (q (q (q (q (q (q (w 0x1bde217850683bb 0x189414482e50d4d 0x52c0a781d10f32 0x6e43c18a9b0f2e) (w 0x120c4ea888683a3 0xacc15680cb0c02 0x4cc1ac46a7898e 0x156e2b8855a8df7)) (q (w 0xa324eacc550f2d 0x1e0c0a5814f14ee 0x1e2c24c84570372 0x1e546314a7983a2) (w 0x17a420f85cc8f2b 0x11142f44a9b8bc2 0x225c6334c5d8b46 0x53c14482e50c9e))) (q (q (w 0x1e5c0dc87830296 0x319618888a698c7 0xdca62acc5518c5 0x31543c28263057a) (w 0x1e1455a87810276 0x52c14482e518aa 0x31560a781b90f06 0xe443ca83ab1889)) (q (w 0x16743268acd0c4e 0x1cd2631c1d10f16 0x7340e3827b0056 0x66c1d884890562) (w 0x7443c582bd188a 0x125c62a8a790d22 0x2c9a39ac1d10f16 0x1e1c00584c30e36)))) (q (q (q (w 0x24d2633c1d10f26 0x319c32b85010b5e 0x29ac5ac85930c72 0xa242b987350f1e) (w 0x1a44131878d0296 0x17dc0e8878b092e 0x5440a787970c36 0x6e43c18ab50f02)) (q (w 0x1cd653c879918aa 0x14cc633863918e9 0x5440a58b591526 0x319c1f883c2926b) (w 0x164c2f1842f0a02 0x31b2535c61b0c76 0x15e453584b9096e 0x10442d789350f1e))) (q (q (w 0x1cd43c885570aaa 0x1a4430d82630bee 0x544005814d0f2e 0x53c14487930f0e) (w 0x1e0424b878d0296 0x6e43c18c55156a 0x29e43cc81d10f16 0x1e5422185e28017)) (q (w 0x19342aa86270b5e 0x16741c882650f22 0x1e3c3b1857918c6 0x2b341c385330956) (w 0xb940a8814d0016 0x53c14680b50512 0x1e0424b878d0296 0x1e2c0dc8783156a))))) (q (q (q (q (w 0x27543c2400b83a2 0x315400586790cda 0x7443c5845708d6 0x2592005cc7b016a) (w 0x115c5e6414b8576 0x53e336897a829b 0x26a20a8c68518c9 0x99c53041b98cee)) (q (w 0x1cd60a38c3683a3 0x2c523b1c5831871 0xadc48e47818ae6 0x1aa60f986a88f07) (w 0x17e02f801100c1 0x252a030c5771881 0x147c47b478587d6 0xbac1798aa48f0f))) (q (q (w 0x6c58d478b8016 0x11bc01b8b5c8f1b 0x2284357864f0bf6 0xa32357c0c7062e) (w 0x6340d7478f82c6 0x1e4e33788e08f23 0x184a3cac677176d 0x189c45047978582)) (q (w 0x278c2fc85408f33 0x247621783c09143 0x240249ac2bb0c29 0x33424049018b5e) (w 0x25961cf894b88a6 0x154a4bdc57d0f2d 0x275628f89a9873e 0xeec530c44f1461)))) (q (q (q (w 0x19c43324a6b88fa 0x20a40ea4a798c4a 0x2ad6312860483ab 0x2c562d283150c9d) (w 0x17041078c4d1445 0x168c0ea84d711c2 0x20a4557887b0c8e 0x33423f4b1b8c4a)) (q (w 0x1bcc39e84d0976f 0x2f3640188430e7b 0x216259fc0c9167d 0xecc02b4c37898e) (w 0x181261cc2330b86 0x6c00e465f8cbe 0x31063bc8019002a 0x125262acc890a29))) (q (q (w 0x111428b4c6389ba 0x319e24b846898cb 0x30c263ac4a90e3d 0xbc431f4c3184e6) (w 0x90e097824298f7 0x322631084cb0cad 0x2c26584cd0d7d 0x32363378a8a9917)) (q (w 0x1412647c5ff08dd 0x24ba648c50707d6 0x2c4e5492f8016 0x1fb600587ec9397) (w 0x2012472c00b11c9 0x2c34948058016 0x3e005800e8d27 0x1a8a34bc00b0d2d)))))) (q (q (q (q (q (w 0x2c34d46a38016 0x1a7e005869e8d37 0x1b8a370c00b0dc1 0x2c36e46e38016) (w 0x1a76005869c8dbb 0x78236cc00b0db1 0x2c45441e18016 0x29160058a449153)) (q (w 0x1afa57dc00b15f5 0x2c55e46bf8016 0x1ace00586b2957b 0xbe2552c00b1549) (w 0x2c55542f98016 0x19600580649557 0x2ea2548c00b1521 0x2c3f44ba98016))) (q (q (w 0x2e0058c4e8fd3 0x1d02627c4310d7d 0x15ec62d4c93817e 0x325e33e897a992b) (w 0x1cda64cc0cb08fd 0x1b8237ac4bd0dea 0x1b540c84c9b8d3e 0x327605284d30d3e)) (q (w 0xe842da869b0ea9 0x1d5642688d30822 0x327e404815d0f45 0x328610581ff0bc5) (w 0x328e0b3869f0d95 0x64636e86d30321 0x6c00a80190ec1 0x1a8c1e84ca5903a)))) (q (q (q (w 0x117c06b848e994f 0x42c089810c88bf 0x32a60ae828c8227 0x1afa643cc871701) (w 0x190c30f861d0b2a 0xac0e34cab8c7e 0x17f43234cad839a 0x844107810c995f)) (q (w 0x1bc439984ba8423 0xa2c0108ca29963 0xe6c23e4ca38512 0x7843814cb3899a) (w 0x32d60b082888e07 0x253a65bc2b91271 0x16d265cc4c50982 0x65447f4cbb8436))) (q (q (w 0xb0415982af11ff 0xacc47f8800997b 0x23fe19d86689003 0x11ba49bc2b9126d) (w 0x180417140c98192 0x16443244cbf8bf2 0x61c2b44cc18b16 0x3316025897e9987)) (q (w 0x6ca663c56b0ac5 0x1542b04cc982ba 0xec45f24ccb8ac6 0x333e0ae81d4999b) (w 0x6cc1e181531389 0x10ec4e2c58f0b16 0x8dc366854499a3 0x1c22669c58f0b16))))) (q (q (q (q (w 0x2bbc24b8bab137e 0xf641df8399073e 0xe5440e83e307be 0x8dc669838719a2) (w 0xf7c1338c410f5a 0x30424dfc3d907c6 0x20a2668cbe308ae 0xcbc33149bf937e)) (q (w 0x334e33c85910b1a 0x33560ae82b70f89 0x26fc3d682370366 0xab45d182ae99af) (w 0x336e11b81b299b3 0xc2414c4cdd8f5a 0x2e8c1564cdf82a6 0x337a533c27314ce))) (q (q (w 0x336a5d1ccdd04e6 0x1f143d689bf02ba 0x18124dfccd71746 0x163c2c88ba388ae) (w 0x26fa66dc27319af 0x24f415649bf84c6 0x6c40d9818702ba 0x20cc2c7856099bb)) (q (w 0xf0266fc58d137e 0x16342c58927924e 0x6c43d64ce18732 0x158c0c3819b19c7) (w 0x337e6708cde99cb 0x33862c7858d19c9 0x25b2575c6e315d5 0x15a4672c2b50732)))) (q (q (q (w 0x6cc66a8cdc99cf 0x8dc3d6856b03aa 0xf8c4df8833065e 0x98c66f83d907be) (w 0x3376326884099ab 0x1f1266fc5db19a9 0x217414c8541199e 0x6c40d9818702a6)) (q (w 0x163411b82630f5a 0xd9c1b2858f0b16 0xf641ef83e319aa 0xd9666f89bf1066) (w 0x21040f589c11981 0x150461e853e86cf 0x163c2c581e707c7 0x16442278604937f))) (q (q (w 0x8dc67049c18b1e 0x16342c88970999f 0x335666487c492e3 0x337e4148237000e) (w 0x337c40e84df0a31 0x17742ed82690f5a 0xd940f38ccf0ad6 0x207228cc47303d6)) (q (w 0x1eb428c849719be 0x14662398ccf0ad6 0x211426580cd194d 0x11f424084090712) (w 0xefc01d8053185e 0x25fc13989c10782 0x5742b487c50732 0x9c40d881b3030e)))))))) (q (q (q (q (q (q (q (w 0x163c2c083df0b1a 0x203c3d682370fea 0x333c2b588290a32 0x162c2c886468a33) (w 0x20a44468540999f 0x163c2c581ed03d6 0x163c2c68a2a83db 0x28ae0998356911b)) (q (w 0x319a66ec2ef19b9 0x115c01a4cdf88ae 0x33a62b9888c99c3 0x4bc3bc45198a32) (w 0xd641b287db04ca 0xd943ed823719d7 0x162c2c88cdc99db 0x1a0c3274cdd85ca))) (q (q (w 0x164426e866899df 0x33746754cf18b1a 0x33ae1b287db046e 0xab2384c1710e11) (w 0x32c4f34cf384e6 0x9cc15889c119eb 0x203c28c88330572 0x14c267bcceb0f8a)) (q (w 0x72a67cc1f903fa 0xae4139889b0e12 0xae413982b101ae 0x1c2667b8ceb0f8a) (w 0x1c240e18273115d 0x70e67587c519ee 0x1c262c68591184d 0x309e18e80dd0565)))) (q (q (q (w 0x2072675c3351099 0x131c4b04cf78d12 0x9b413788e499f7 0x33fe34d8b2699fb) (w 0x2d8a680c499101d 0x1ca4414843d0a3e 0xe1c1f4869b0a8e 0xefc0c68153004a)) (q (w 0x25941e081b10366 0xe7c11b87f50b16 0x203a394c5191066 0x340e40e8729092e) (w 0x137c22b8be11821 0xa3a682c51907be 0x1ca44074d0785de 0x22c40e8d031a0a))) (q (q (w 0x7ac0f3836504d2 0xb1a394c1c30f5a 0x34161598d0384e6 0x63405280211489) (w 0x6c40d980e701d2 0x33743e24d098266 0x342e1b287db04e6 0x1fd411b84731a11)) (q (w 0x1f6c0e187ad0e52 0x342628c883306ca 0x2ea2686c15b0365 0x324407481b30042) (w 0x114432b85b10266 0x203c263884d0bda 0x1fd42c087291a12 0x20cc1b287db046e))))) (q (q (q (q (w 0x1ca60e187ad0a32 0xc74684c0cb0569 0xd641ab80e71a16 0xd943ed82370266) (w 0x112c33b85de9a1f 0x2732688c58b0b1a 0x343c40e49cd873e 0x9a439488451a22)) (q (w 0xd940f581e70386 0x16342c8890a8387 0x2f1a394c1c30bb6 0x3352485c58d063a) (w 0x1eb45e3c2370576 0x33560e185771052 0x343e0e185db1372 0xc74263833511a5))) (q (q (w 0x1ca4422839f0566 0x131c4b685191066 0x20cc3948845073e 0x3354687881d0a32) (w 0x1eb45e388a299ab 0x70c2bb88290bb6 0x70c2be8cd5101e 0x1f141398ba29147)) (q (w 0x15fc4f1884105de 0x176c28c858f0b22 0x8dc1a882e50386 0x2e8e1b287db1146) (w 0x164417282ef13c9 0x340c15a49e58b16 0x2e8c18e8c2701ba 0x22ba451c3651146)))) (q (q (q (w 0x71461383511a16 0x1f6c0e182371146 0x12fc28b41c586ca 0x2074660884110a6) (w 0xd44096813305ca 0x33d415a831d06ae 0x146441982371382 0x71440785dd0bb6)) (q (w 0x21141b287db0386 0x12fc42645dd8e52 0x228e1cf83be8e53 0x5744148545070e) (w 0x1f144f2828902a6 0x162c3d685db04e6 0x146441981c30b1e 0x71440783650fb6))) (q (q (w 0x71667685dd04d6 0x176c0e289e51279 0xd943ed81c30bba 0x69c02a8baa8387) (w 0x177602a8be8838b 0x33c424b82ab140d 0x1812155c4570386 0xd6466e87c504e6)) (q (w 0x115c155881d0266 0x1f6c11b858f0b22 0x6d42a042ab86ca 0x25c44e641b5837a) (w 0x146441981c3030e 0x163c2c581b4915f 0x22bc40741b58386 0x24e43e242ab8556)))))) (q (q (q (q (q (w 0xb9466e8153054a 0xd440d6804d0252 0x1eb413481a70282 0x32c25f8655103a) (w 0x279c23e88d3036a 0x155c2ac88290be2 0x7ac0f3839f1426 0x21140e18187046e)) (q (w 0x20cc1b287db0556 0x137c24642698a32 0x115c1ef8199076e 0x14640e18497038a) (w 0x716134880f03d6 0x141c348865506a9 0x113421d81350bbe 0x20a450282650ef2))) (q (q (w 0x16342c881bd036a 0x8dc2c583df07b2 0x207430381c3030e 0x20cc1b287db038a) (w 0x338c15588450a32 0x7160e18187046e 0xeda134c6e30eb5 0x54c14442ab80aa)) (q (w 0x6f40dd89ac86ab 0x6ee0e2883d0386 0x61c28c8a131065 0x203c0da88290386) (w 0x8dc0d841b58376 0x6d43d681c3030e 0x16342c888fa836b 0x6f630d863c8377)))) (q (q (q (w 0x6d42c5858d0bc1 0x70a0e2c68b0387 0x19cc0e143658cfa 0x20f634f86d48a33) (w 0x131c37b48af9886 0x207440781330bc6 0x162c2c6849d135a 0x21140e287db036a)) (q (w 0xaec47dc5190c2e 0x10bc67d8844927b 0x16340da85190bc6 0x14660e287db0b16) (w 0xa225d1c4b71395 0xb043d68bc782ba 0x203c22b860504d6 0x24f43e282ef0a32))) (q (q (w 0x1f6c42088fb0b22 0x7160e283650b1e 0x20a449e82c1137d 0x70c67b88fb038a) (w 0x24720e2c5710387 0x16342f28365873e 0x185468081b50b16 0x1a2c0e2c1c51066)) (q (w 0x21342f889a88a33 0x70c2be87ac91f7 0x24f62fa884c923b 0x2fa60af838d0a65) (w 0x12dc613c94f0d36 0x216c06780cd0a0a 0x1fd42c0813301ce 0x1f6c2638c730b62))))) (q (q (q (q (w 0x20cc28f891d0a32 0x2114344881d0ae2 0x71433e88410ce6 0x33560e185771052) (w 0x115c302826b0511 0x1c3e282ef02ba 0x14643ed858f0b22 0x2104344881d123a)) (q (w 0x15dc41481c50cfa 0x71666a880f0386 0x7120ddc6750375 0x12fc4b04519857e) (w 0x162c2f2842f1672 0x182c28c87db036a 0x24760e1858d038a 0x211448e81bb1039))) (q (q (w 0x203c5a18cd08377 0x183c1ef81331156 0x182c2c685e5085e 0x1f6c0da858b038a) (w 0x6ec0e185710a32 0x1f144f283588377 0x1de4122812f0576 0x1f6c0dd881d0896)) (q (w 0x15f42f287ad0a32 0x182c0da858b0b1a 0xeda0ddc1c3038a 0xe7c40741c3809e) (w 0x113438481c58782 0x146621783df07b2 0xd9c30d88f31495 0x26040a9852d0f8a)))) (q (q (q (w 0xe642b48187035e 0x20a43d683c10786 0x21142c7856b0ae6 0x10bc2f087db19a6) (w 0x6d42c5858d0bca 0x182e249880e86cf 0x183e0a2832f06e1 0x17941ef844d057a)) (q (w 0xf640da858b0b1a 0x22ae1888cc08e13 0x1d1c4e281f70b31 0x18f425b83ef0de2) (w 0xcbc1b782e51186 0x22ac420861b028a 0xf0429283c3073a 0x113438487ad0afe))) (q (q (w 0x16041ef83d9103a 0x6ec66988450fea 0x179421785e10fb6 0x20cc0da858b0b1a) (w 0x22ae1c38cde8e13 0x203a479c03302f9 0xf041e1839f1156 0x10bc1b388330e12)) (q (w 0x6d42c5858d0bca 0x253c25b850086cf 0x1c263fa8581164e 0x163c2c68a990ac1) (w 0x24762638b909157 0x14b434d80b7051d 0x61c5024961871a 0x9b415689cb13cb))))))) (q (q (q (q (q (q (w 0xf0c296828904d6 0xd525a1c7f50b2e 0x20a466b854104d6 0x18f425b84b91686) (w 0x5141b482e51186 0x24744078cdb0f8a 0x6d42c7858b057a 0x22ac419832f0c36)) (q (w 0x1c243c5896086ab 0xe2454981b30316 0x1fd42c0815d1302 0xf041ce83a30786) (w 0x25863ed8cd3108a 0x1f144b089bf1051 0x11341aa87ad0116 0x22ac41983d907be))) (q (q (w 0x16340da85e3085e 0x210466988450b16 0x1f6c347881d0d0a 0x26fe15b8a6692c3) (w 0x22ac197835512c2 0x16342f1842f089a 0x162c1ef83d903d6 0x20746698845036a)) (q (w 0x1f6c34288410d1e 0x39405585f686ab 0xe3434d80b704de 0xe7438483d98786) (w 0x2d6430d87f50746 0xf0442288330a3e 0x17dc05b871a87bf 0x253c4e582d10516)))) (q (q (q (w 0x12dc2cb88530cae 0xb94461863d09f2 0x10ec3bc814506d2 0xaf448e83df0862) (w 0x6d43fa8581065e 0x20cc28f8b590c36 0x2e43c743df908a 0x1c6e66d880e8e13)) (q (w 0xf7c3e282c3123a 0x15cc2bc88331052 0x334c42286851082 0x23921efc68f103a) (w 0x7c05b82eb05e6 0x5f40d7828d0512 0x1fd42c081e702a6 0x329a455c7c50f5a))) (q (q (w 0x12dc0ad891d816e 0xb9446182890516 0x10c41d1814506d2 0xf0c1df8779086e) (w 0x22ac2a283870956 0x16040f58cd904d6 0x6d43fa858f0b16 0xcbc2a487c50f5a)) (q (w 0x299e1358cd692c3 0x203c53388ab0a89 0xf041e1839f070e 0x195a533c58f0b16) (w 0x186c27c84b71396 0x2c942d986569687 0x16643a3874d0d3a 0xbac1798b430c76))))) (q (q (q (q (w 0x2d0e30d87f50b02 0x2b34235803b0f41 0x2d440784570d46 0x3a45d483d1014a) (w 0x13fc25b898b01ce 0x1de45a188c309f2 0x299c21b84310876 0x1fd42c0896106c2)) (q (w 0x211434288410f8a 0x1494347881d19a6 0xf7c0dd85490afe 0x1e86136828886c3) (w 0xea23c5c78b154a 0x131c59380410e2a 0xf0455180e70712 0x10ec09884ab16da))) (q (q (w 0x6cc54186a90f16 0x20cc2b5882902ba 0x1fd42c087c506c2 0x211434288410c36) (w 0x1eb4347881d19a6 0xd863ed835507be 0x15240f5832f137d 0x270464c41eb8fb6)) (q (w 0xc7415b8273055e 0x15ac00384c710a6 0x1eb41b081eb1066 0x1a14420835507be) (w 0x1a3c40e8cd3108a 0x16c432b41eb8fb6 0x7ac1b343558992 0xd4c18e866883d7)))) (q (q (q (w 0xd862c6859105de 0xe8c1b3c02300c9 0xf0407380e90786 0x10bc28384bf06c2) (w 0x1fd42c5858d0bc6 0x13dc3488133036a 0x6ec0f583470c66 0x1b9c5b6824687bf)) (q (w 0x12dc1b086f3097e 0x1aa45ac8b5f1956 0x6a42bc88290a3e 0xd4c10c87f50b02) (w 0x7ac09982ef06b2 0x141c25f83608e2b 0x16445ad43618266 0xe3a3c5c31d0b1a))) (q (q (w 0x33c1df86a30e22 0x10dc3c5880f073e 0x39c07480a506c2 0x1c542bf85251316) (w 0x4cc3fa82ef06a6 0xd860dd81eb0a92 0x213238accdb0f89 0x203c13989711382)) (q (w 0xf7c1b087c50e2a 0xd1c31984f70d22 0x2a621b0c1bb03d6 0x16342f18561085e) (w 0xf7e0da858f0b16 0xa2411f826d0e05 0x5741ac8353042e 0x1e2e2c082ef1302)))))) (q (q (q (q (q (w 0x339c0c38a631555 0x33c139834312e2 0x20a43c587c5000e 0x3a405283df0ad6) (w 0x20cc67487ad01ce 0x4cc348865106c2 0x1fd42c7858d09ee 0x6ec0f58633068e)) (q (w 0xe641cf860a86c3 0x223441943df8782 0x4bc07380cb07be 0x142c287844b0ef2) (w 0x162c2c685e3085e 0x2b2c1ec43df836a 0xd6454186dd01ce 0x147c3fa858108aa))) (q (q (w 0x186c177863d0b2e 0x137c24b851287b3 0x143e1cf83c08a17 0xf64096850b0389) (w 0x262c565869e8a27 0x12942fb826f01ce 0xd6454186bf0dc2 0x147c3fa858108aa)) (q (w 0x186c177863d0b2e 0x128c252884c8c17 0x4b42858cb1101e 0x230c2898b630c16) (w 0x20743fa858105de 0x326a289c51f16b2 0x1c540e2460b8d52 0x16cc1c68c9c838b)))) (q (q (q (w 0xe7c50989d5077e 0x39c0748715101e 0x1c56414851f0fea 0xe7c22884cb08f9) (w 0x1bcc285880f0f17 0x4b4097843d0e4e 0x144c0e28b630e2a 0x20cc414851f16b2)) (q (w 0xf7c2ec85730af2 0x21143fa85810352 0x326a1efc81d0cee 0x10c1908021014a) (w 0x115407380e905e2 0xd640d883570366 0xf043bc8245025e 0x1fd42c0842f0896))) (q (q (w 0x1c5634e87468a27 0xfcc0fb85991506 0x1604461863d06b2 0xefa3edc4550c36) (w 0xd240118a210aa2 0x54c0d781b311ca 0xbbc17887c5150e 0x29405a87db05ca)) (q (w 0x160422a80e701d2 0x14943d681eb0fea 0x9b411f88e48693 0x22ac0d781b3003e) (w 0xe1c2a2815302fa 0x203c1cf8965077e 0x16040f3827f0a16 0x1eb43fa858f0b16))))) (q (q (q (w 0x54c2a881ae83cf 0xe1c1a685451442 0x162c1e083c3138a 0x32c446147db8b1e) (w 0x11f41a784cb111b 0x54c22781b31966 0xe1c1f4854508de 0x142c407839f077e)) (q (w 0x79c3e287db018e 0x15242bf8349025a 0x6ec3fa858f0b02 0x21143d685130bc6) (w 0x16340da81eb103a 0x1a7c35941bb8b16 0x26044c58359007e 0x2943fa858105de))) (w 0xf3c0e901ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(5,170161456337575601869779096912309474443270),(6,436893149622231072),(7,1805979735667294212),(10,1053962173398220933),(12,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(19,9187550532977523703905),(26,14497235077),(30,563000535318634528),(47,11275468937),(48,1139547610291798184),(50,2435204417556077133828),(56,7674624745369370738821),(68,571993285661066193087746924678),(72,108312969494662),(100,115461875736709),(137,122608164176012),(139,122605681148044),(141,436899747497435168),(165,136901949825159),(166,136904097587350),(167,140204712976574),(168,16980222145),(178,10773132750418941878276),(179,10773348923201055662084),(180,1148555359436914878),(200,32038674249289998237229062),(201,1324114368627269638),(213,22542538678277),(218,1925297),(220,140202833805519),(221,9372004427724250472544),(222,69827377856572),(225,126457663250575),(226,129199529132084),(232,140200686092433),(234,1026940575633997924),(235,4685909891720273322016),(237,1220640),(238,137451705696443),(240,1806001728584532012),(242,5192923326925279062998908862267552),(243,581869601122526755118800773152),(245,1925184),(246,1058473467928977508),(258,9445872505100493529262),(264,130303739035796),(279,67102983767830900373586054),(288,141304223744064),(289,35738154803217),(301,1053948428160475281),(308,1652879341253935148),(312,55528558764037),(340,9371909852130196578344),(341,126457663250599),(358,84030527453283572114432018),(364,9298023808193998979227),(367,124258908332187),(368,292766963879641105),(380,37480611392548597437677612),(381,1053948428361834670),(382,1153050160420814993),(385,122060220809414),(386,139103925936302),(404,128655814025388),(405,1148546560793501868),(410,69825297276990),(413,140203437580460),(426,572024229798355023),(432,141303015776353),(434,14026596439),(435,2545947948336170573830),(442,80273342496835),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(455,1459221259950268420),(459,125358017388676),(468,12027736550504854511622),(473,126458200178887),(474,120409141018772),(475,126457663250566),(483,141295700901952),(488,15053020595190753755202),(490,112709740839044),(492,4766680731410853383361321499009056),(493,113809252466820),(495,9482684892716263538753),(496,120406322233476),(497,71335183677961894102401192),(498,8634116662475946819734),(506,14429888581),(508,1153060607324987597),(521,38387453479846891496267846),(523,6936804533563641110676),(524,14497235013),(540,436899746557460497),(554,572025876515348512),(559,122060287959187),(581,14966907031),(597,6510116881),(602,137453853434066),(606,1567320846287716433),(617,56631425687559),(645,123709488234656),(647,6912925776),(649,71032693878514782810153001),(652,9445881512850913099879),(657,15436906723),(659,4501496501875354673202),(661,14899929286),(663,130298906689604),(685,140204444541154),(686,14094467093),(716,1639370194458083372),(717,1639378441399271468),(726,633901471222454571343560442028),(730,1648378493358686254),(731,1648386740299874350),(742,1144045712428351662),(750,972895731106242695),(773,20771337619641134942900394858547036164),(775,1153027619828400273),(792,1144052860663316666),(794,37782953708079925550268453),(800,4612235513113438953532),(815,9482775003198496850098),(841,1751936540138848260),(842,869298094524989600),(843,1769950938648330244),(844,140203706269883),(845,1787965337157812228),(846,1751958533056086060),(847,1823994134176776196),(848,3318039),(849,1842008532686258180),(850,7748447747163028619411),(851,69822476674246443893792855),(852,68726255132717),(853,3318031),(854,17114833084),(855,140754468765877),(856,3252501),(857,14905446628855839596585),(858,3318037),(859,3350805),(860,454917444675936324),(861,3252503),(862,9297974246605583335548),(863,262470492037476332793191841836),(864,118210252128422),(865,3219739),(866,3350817),(867,3219749),(868,3252517),(870,11073355817),(871,1824005129628696582),(873,3252519),(875,3350823),(876,1769972931565568044),(877,1787960941393371154),(878,1783483730447679532),(879,1819486138784964626),(880,1819512527466643500),(881,1842030525603495980),(884,1144020420103487504),(885,9408708776786176376992),(886,2662705),(887,3350833),(888,14352044320389790793794),(889,14499618272979467206722),(890,307041169708493862060008505410),(891,114905475432480),(893,53330676514864),(894,3350845),(895,3187007),(897,4649056922773817245740),(899,3350847),(900,55528894382085),(902,3252549),(903,3318085),(906,1643872141999194156),(907,3318087),(908,14942340130748496445506),(909,15772065878),(910,1040437078246555688),(911,1801489334743490578),(912,1751969531729395758),(913,3219805),(914,12433582936723997425730),(916,122602459422802),(917,3318097),(918,7181475908),(919,3318109),(920,3318111),(922,1013422626436186257),(924,80273342496875),(926,311992929976338370547801489474),(928,756685010740740136),(929,1026900988382969956),(932,864771401797632064),(936,1134987379439861884),(938,21103746020740325405992512624756146180),(939,1143994578694602878),(942,963850593599782998),(943,1035908187637710950),(944,1008886589873487968),(945,15053034108739421585474),(950,140754468692184),(960,127006881996969),(961,1153050160420790432),(962,68726255394893),(963,463926291520200745),(964,810728206269186100),(965,69825901322327),(966,8634058124478226407589),(967,454892702778163205),(968,56627600588807),(969,1148557009174143198),(970,1148541614937079953),(971,140754200363177),(972,140754468692149),(976,32989308690468),(988,486444288650321940),(999,486444289657053225),(1010,454900949786730537),(1012,2150098844208105591415719610859524),(1014,2150098844208105591415721020260358),(1016,1117012568181407864),(1019,1044962122311188649),(1020,9408893443614701092999),(1022,1116972980930379896),(1024,77077654932444201771933846),(1026,2048766033420227578026672261546020),(1054,1328598175166021636),(1062,56631157776466),(1063,463924093772251215),(1064,104465954152598),(1065,69827377741886),(1066,779213455983067284),(1067,108313439240333),(1068,56631157776406),(1069,563003286044123168),(1070,1071984270166614182),(1071,1035926876180766772),(1072,1013432525396541492),(1073,51682885394454),(1074,945863677914292274),(1075,16846094484),(1076,1153060608667222164),(1077,140754603188460),(1078,846776246486589580),(1079,1157562001754161216),(1080,1134995625105686592),(1081,60480052568134),(1082,17114833089),(1083,1116981226327769152),(1084,12950091770787864870978),(1085,140204712927420),(1086,9445881512302634320044),(1087,140200081932438),(1088,140200082030742),(1089,7084378484500895105047),(1090,1013428677844287638),(1091,572017632124526614),(1092,14497276052),(1093,1153061709319864508),(1094,2576175536713659888926703575646268),(1095,2875675),(1096,16980050101),(1097,1053948428160475305),(1098,96113661366432238636785710),(1099,140754468774076),(1100,140203773083820),(1101,968375086901174407),(1102,103366442524819),(1103,55529901023268),(1104,77380587570814634992042148),(1105,6912925764),(1106,1053947328648847525),(1107,140754468577468),(1108,14647138180723541983236),(1110,1071984270166769833),(1111,255045269358210324930184134660),(1112,855785096015585430),(1113,140754467790909),(1114,9334921799391558049952),(1115,69825498669118),(1116,116010826121366),(1117,101166211055667),(1118,1144045712428294318),(1119,572008835561537558),(1120,454896551270359060),(1121,69827377725500),(1122,572025878327337013),(1123,9371954918370892693659),(1124,628941247698974383220416757902),(1125,1017933926403367090),(1126,81917643235364),(1127,563000534983155732),(1128,45633759518740),(1129,572010484829143110),(1130,139104932921560),(1131,13540387581146570522690),(1132,274854729019115366590001463342),(1133,13221101638),(1134,140204444549336),(1135,125908578107525),(1136,1153061709319880926),(1137,9445804950007913504935),(1138,2150190453584585897409895756611588),(1139,1139539361270243502),(1140,123709958054038),(1141,113260906021007),(1142,130300517498940),(1143,77077212210567736413929542),(1144,140202632290492),(1145,810742502202318997),(1146,136901345706132),(1147,454917442998018089),(1148,1053943480022384788),(1149,60480052510807),(1150,140754200363189),(1151,9408965508356302946476),(1152,1153049059767738449),(1153,572010485164728385),(1154,1044961022799618244),(1155,77380034150470326601253037),(1156,1153052362061512877),(1157,1153061708111814719),(1158,8634089648575770771606),(1159,140754200363223),(1160,562985691106377760),(1161,140204578291884),(1162,103907406004260),(1163,120411020517526),(1164,1153050160420815008),(1165,1153050160420815024),(1166,2150158270771006118239077111218180),(1167,1237024),(1168,69827377856604),(1169,140754200363201),(1170,1153061707843354814),(1171,1153052362330144838),(1172,75868175800576053846638739),(1173,6510092308),(1174,999903583431557270),(1175,314473646127153998484904353836),(1176,10133700628),(1177,563017029805252677),(1178,140754200232117),(1179,99517749076101),(1180,103366442524836),(1181,579425762190514891892708401302),(1182,56631157776435),(1183,131404458352762),(1184,103366643679372),(1185,125906430894253),(1186,53332488224785),(1187,1157564758922084416),(1188,67623992074260),(1189,5839044627),(1190,1318932),(1191,14610298737421724516418),(1192,128655545508014),(1193,1783486482179801134),(1194,141303955308668),(1195,17114554578),(1196,1139538264443338916),(1197,136901815607429),(1198,92370050818182),(1199,828761849185280148),(1201,136901815607460),(1202,6912925715),(1203,9335097462319832473764),(1204,69825297104947),(1205,1053943480022614190),(1206,83019436843078),(1207,140204511707358),(1209,1148555359906652350),(1210,140203706245310),(1211,14496727109),(1212,1126004373065261210),(1213,17181909161),(1214,1121513967375269952),(1215,117661570228358),(1216,55528894308390),(1217,16779067539),(1218,103364026310796),(1219,1044961022799282309),(1220,572010485164728352),(1221,3557031941),(1222,1067421839351357493),(1223,103364831641747),(1224,572010484829044787),(1225,7674638263316085088398),(1226,7010591492808464834580),(1227,7674624745369370738828),(1228,90713736257556),(1229,140754200363233),(1230,53332622442513),(1231,945853788350218387),(1232,115460667523219),(1233,1228947),(1234,59380406312996),(1235,118761685811348),(1236,60480052543575),(1237,1153052362061488304),(1238,136904768676024),(1239,495452589698629654),(1240,140754200338616),(1241,8412562073858579103892),(1242,1139539361538703520),(1243,7674638264415596716168),(1244,140754200305848),(1245,1121523316177813670),(1246,1013430327178879174),(1249,128655814009006),(1251,109413756452999),(1252,846771848775729300),(1253,314470321470415540720478142508),(1254,56631157776422),(1255,1071984270167023791),(1256,91816603738210),(1257,9445786914167585177760),(1258,60480052568151),(1259,1121523316177961144),(1260,15101255828),(1261,1071953480082833553),(1262,1040435979876712623),(1263,1126004373065261234),(1264,103366643679380),(1265,1153060609606852796),(1266,91816603738213),(1267,56630687973398),(1268,1044962122310688903),(1269,1153061709319749822),(1270,1153061708313157822),(1271,77380661366797577248817318),(1272,1153061709118496990),(1273,127008962560166),(1274,1040432680938946695),(1275,1130533264211607716),(1276,8191210148874247389329),(1277,1031425481885761669),(1278,131403989008559),(1279,101167217893526),(1280,76473819410093777517641878),(1281,1153052360450637933),(1282,60480052568102),(1283,9408852906269715611798),(1284,1157548812178260032),(1285,9408893421071893889174),(1286,8301827554674377588872),(1287,846767450393575557),(1288,56631627399206),(1289,56631627538470),(1290,140200686035094),(1291,1148548762568237233),(1292,6494006103054195196039),(1293,139104932896952),(1294,1139539361538744494),(1295,1071984270167023814),(1296,69827377872958),(1297,1153061707239112876),(1298,9445872506202756776100),(1299,9445881512302029947052),(1300,125355601207437),(1301,53330676531248),(1302,140203236540585),(1303,9445602261634255282336),(1304,14094073925),(1305,846777897163571333),(1306,77380587534761645697310888),(1307,1148555356550946997),(1308,106115489759372),(1309,16980336855),(1310,968371786755506323),(1311,14429888659),(1312,1026926828717899792),(1313,14899929168),(1314,3173137230899041058820),(1315,1148548762098712766),(1316,69826370846779),(1317,106115490029732),(1318,77078171589914098054824056),(1319,56631627227183),(1320,14094467253),(1321,140754468438203),(1322,105563921317904),(1323,14430011573),(1324,14497235125),(1325,1117015317564457080),(1326,981897982156210240),(1327,1144034165945630846),(1328,9932791877),(1330,6494033124651959386247),(1332,16980025508),(1333,666584427736465478),(1334,1243022085933121540),(1335,571992890025566240),(1336,9371914346387263750270),(1337,16912310332),(1338,14314961665113761153068),(1339,14497234965),(1340,1148557008100139198),(1341,1026936176379338912),(1342,8389484636),(1343,68725651243067),(1344,1117010915222388856),(1345,69827176046639),(1346,69825297129531),(1347,103366241058964),(1348,105011884277854),(1349,140754603188446),(1350,17114833118),(1351,140200686092464),(1352,37480722140567033904218156),(1353,59380540940324),(1354,37480722203628425615786028),(1355,127558852821167),(1357,77380624464302782478155950),(1358,37480722203628425615786033),(1359,11073298470),(1360,6510207046),(1361,572024229395554336),(1362,32038895664264827462058000),(1363,486444287844851717),(1364,1581237),(1365,2435204416456364179460),(1366,140204713033950),(1367,1153061709319774415),(1368,67),(1369,7181475876),(1370,1148557008368713906),(1371,1148557008905683125),(1372,140204712902846),(1373,1135025313731870844),(1374,32038858743756181790359570),(1375,8523702366),(1376,68725651284027),(1377,932341890627543180),(1378,127008023109777),(1379,56631426277455),(1380,140754603188439),(1381,56631627014151),(1382,14430011540),(1383,9445881511203122577584),(1384,59380540940356),(1385,14429618245),(1386,139101174407332),(1387,104465550336023),(1388,1153061709319880879),(1389,17114833071),(1390,563017030409003053),(1391,55531578957860),(1392,96114288681857373589422126),(1393,141295566217280),(1394,11207516196),(1395,269902968788186869195566759980),(1396,9335178530950610403360),(1397,33551602663459632861003820),(1398,140204712566957),(1399,981902380337037398),(1400,9408843900169905340502),(1401,9445602263833614090415),(1402,1026924081281564832),(1403,122060220711062),(1404,37480611536681379444654146),(1405,21103644601263457654040081686669410348),(1406,1139540463801712812),(1407,8781690634858913194150),(1408,6778568709),(1409,56631627382820),(1410,563017029805285453),(1411,999917328870719520),(1412,1153027620231151761),(1413,131400163344478),(1414,77380587561807435871600828),(1415,7674638256168252850309),(1416,113809185407112),(1417,1153060608197230779),(1418,140754468380845),(1419,1153060609606516909),(1420,1613894),(1421,9445881522747793481828),(1422,8634103167071704154309),(1423,1148554809681100897),(1424,77380661366798129219485894),(1425,1153061707238989996),(1426,122408425186410819356295234),(1427,119688342092277903713206338),(1428,980486898419940577872737484862),(1429,53332622827552),(1430,35737282355238),(1431,16711868564),(1432,1004420928095387712),(1433,140202162454706),(1434,9408965499558397796542),(1435,128655813984433),(1436,140753260757118),(1437,999917328869679127),(1438,7674633752568625479820),(1439,109413554888838),(1440,68726725247067),(1442,8523395679932774531204),(1443,69827377872990),(1444,923341288442593425),(1445,140754603188429),(1446,936844940499099788),(1447,1026922432013565992),(1448,127005942497455),(1449,562985690770808864),(1450,6493974569610130817159),(1451,3800484178484821090336),(1452,68726255534157),(1454,130307430326404),(1455,463924644199129120),(1456,2990405),(1457,56631426162767),(1458,1765480330611507246),(1459,1148538315999994054),(1460,563017030878896181),(1461,1144052860663316671),(1462,6510329873),(1463,104465952989207),(1464,139105000063201),(1465,140754468946149),(1466,140754468774107),(1467,117661771554950),(1468,1148546563343655089),(1469,139104932790456),(1470,140754468438189),(1471,131404995559591),(1472,1148557009173881022),(1473,7010550965915685666961),(1474,8486475169637499846790),(1475,1157564203729944616),(1476,1049447026616762533),(1477,68915560935102388437680260),(1478,7674638263316085088392),(1479,14698446996),(1481,1044961022799421613),(1482,140754200355000),(1483,1062977070912282788),(1484,1121526065091354820),(1485,92369111253032),(1486,118761685827734),(1487,91816133959767),(1488,1121523316177813639),(1489,21104030009139818081447655068085469228),(1490,1121527164602982497),(1491,1153058409308528824),(1492,262471701406067351385574752260),(1493,118761685827719),(1494,563003285842878496),(1495,14026326084),(1496,1121520017173315792),(1497,1153061707239112879),(1498,140754468946113),(1499,51682885648403),(1500,1139534415682338961),(1501,8301967182757513920662),(1502,69825498636355),(1503,1153061707440578750),(1504,55529833930793),(1505,70126147164355531113824388),(1506,140754468831425),(1507,454896551270432809),(1508,140754602811582),(1509,972895731106570390),(1510,76771438557433324471173196),(1511,1148557009912316094),(1512,123153825849411),(1513,136904298872980),(1514,131398552535110),(1515,140754200355032),(1516,1153058409308528856),(1517,1153045214564843713),(1518,140754200338648),(1519,9408852906269715611783),(1520,999917878962176135),(1521,136904097587335),(1522,999917328870719623),(1523,136904768757975),(1524,55531914207237),(1525,1153045214162165920),(1526,140752589668568),(1527,71335183677961894706487477),(1528,139104127328388),(1529,8191286718314249896071),(1530,1130525566757953671),(1531,1153061707440586912),(1532,14497234976),(1533,9445881507353825304784),(1534,14496727187),(1535,1153061706366836926),(1536,67103352950441143683924100),(1537,999919528296767623),(1538,1121523315305283753),(1539,562985691106394148),(1540,923334691372802184),(1541,140754468774069),(1542,9445795942808591663279),(1543,1117020816129425449),(1544,69521425955105635693084806),(1545,70126147096801536703266948),(1546,8560329682881567031432),(1547,1044961020786090148),(1548,139103590686908),(1549,104464745938995),(1550,17114833125),(1551,1648386740299874343),(1552,1040432680939102358),(1553,16711950520),(1554,1153061709319487599),(1555,17614319710183555543598510614759227398),(1556,1787985130246430726),(1557,810740302977540228),(1558,1044961022799356068),(1559,140199679279254),(1560,103366241099924),(1561,562985691710398496),(1562,1148546559988080785),(1563,572013784035155990),(1564,591804859909034297331337461895),(1565,1148545463832068262),(1566,887308094182588581),(1567,584377824689863841435209760933),(1568,981897982155816976),(1569,10847149439983603220486),(1570,127008962560169),(1571,16711590052),(1572,16980476097),(1573,9445881522748464644268),(1574,9445872513899673673902),(1575,2150175605558518084890695901233196),(1576,563017029805056045),(1577,563000534513369133),(1578,1153045214162182304),(1579,130298906689572),(1580,101166815191190),(1581,136904768684201),(1582,9445872504003465158832),(1583,6510092310),(1584,105007723020320),(1585,9408852905719624155286),(1586,1153045214564819104),(1587,123709488251076),(1588,9335097462319832539309),(1589,59928753053766),(1590,262470492332655769768214151186),(1591,140204444549304),(1592,77077802650529023699435670),(1593,572025879535558743),(1594,1801492083522560018),(1595,70126220951341722831732870),(1596,1630405),(1597,563017029805154349),(1598,70126220951341720818466950),(1599,945837292387057700),(1600,140754468945981),(1601,16845930644),(1602,14496079893),(1603,9408979016953410076861),(1604,69826371084375),(1605,2576128491667288936085707345477676),(1606,140204712927454),(1607,15235317908),(1608,53332622811168),(1609,756686660008181800),(1610,136904567357609),(1611,16980582569),(1613,262463237744553761983627837444),(1614,2089330845372795292462036887445508),(1615,8412679160296561352741),(1616,1071984268623061157),(1617,2028404386586195586886435954900998),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,454892702778335252),(1622,8560118009301034123397),(1623,140754468831411),(1624,32040076413534073967444034),(1625,69824827506767),(1626,454896551270432813),(1627,103366241099940),(1628,119687567288493311217205314),(1629,1648378493358686257),(1630,9187532495485310148758),(1631,1022421581635739802),(1633,1071983720075411495),(1634,117661570228361),(1635,1071983720276967590),(1636,55528894365737),(1637,1071984270166999175),(1638,1040453574143393927),(1639,17181941995),(1640,9187514498681939878094),(1643,15772344498),(1646,129196978839605),(1647,15101255876),(1648,14497276037),(1650,7342659923133277651031),(1651,589329282504707858800415850583),(1652,15772475561),(1653,572013783833829438),(1655,139104060448956),(1657,104465954152614),(1660,55531914371117),(1662,2150190453584401461496005454520324),(1663,2576128492272046993798198600974340),(1666,74960485221613660066332822),(1667,562985691106279444),(1668,104465551376407),(1670,29140279697413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733475,get4 s2733475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c020838d1555 0xd2605287f50782 0x1c5c0c386b30361 0x163423983a90ad2) (w 0xe64419858f0b02 0x1f6e11f81b28e2f 0x11ec40748ab82b2 0x1042038717125e)) (q (w 0x125c4d347178b02 0x203c0678aaa92c3 0xefc1c3838d12c2 0x2d40f383490e2e) (w 0x115407380e9014a 0x20a4455861b0fea 0x144c2f188330ad6 0x79e2c5858d036a))) (q (q (w 0x6c4658834f1185 0x15a449781870996 0xe24285880f0736 0x16041e083c30732) (w 0x22ac30d87f50b1e 0x15ac41481e7025a 0x16340da85e31066 0xd2640e85130b16)) (q (w 0x1c9238bc7250879 0x1604497843d0996 0x102432b47258fea 0x142c40787250816) (w 0x4b409783490f0a 0x15ac41488ab03ce 0x144c2f181bb1066 0x211430d83df0f5a)))) (q (q (q (w 0x16341b0881d0cee 0x6ee0f581b50b16 0x26820f3c31d1865 0xd2622d827b01a6) (w 0xd860c683a71421 0x4bc40e844b0ef1 0x242c1ab43df8266 0x144c3bc8845048a)) (q (w 0x16342f283df0896 0x253a289c1b50b16 0x141c25b84b9081e 0x1a6c289881d0a12) (w 0x3a402080a50046 0x16041e083c301ce 0x17941ef842f0fea 0x144e0da858b0b1a))) (q (q (w 0x146442283d90389 0x20cc1ef842f0896 0x1eb42bc88290ae6 0x6d42f085e50a26) (w 0x1f120e2c58b0b1a 0x141c1ec84c70e36 0x207428384bf1672 0x15e44198829038a)) (q (w 0xf7c28987ad0ae6 0x6ec2f085e5085e 0x7ac0da858b0b1a 0x213453083be8377) (w 0x2ba20e2c4c7073e 0xf662c58591063e 0x10dc1e183ef0a11 0x1acc1d186ce87bf))))) (q (q (q (q (w 0xb941c38359077e 0x115c1ec864d08de 0x16042c881c5101e 0x2d433688450b16) (w 0x1eb407380e9014a 0x1a0c40e81eb0266 0x26020e2c1bb1082 0x2a9c3e2869b007e)) (q (w 0x131c5938a95000e 0x1fd42c084c30992 0x29ba1ecc829014a 0x188438c8afb0d66) (w 0x2a142838431125e 0x15ac41488ab07b2 0x1fd42c081c51066 0x3a4073866d108a))) (q (q (w 0x7ac09987ad07be 0x6ec4208683103a 0x1040118cfe838b 0x10bc1e083c30a0e) (w 0x2941ef81c50bc6 0x207409980e701d2 0x16343368683108a 0x6d43fa858b0b02)) (q (w 0x333c0dd884103d6 0x14ca0e2c1bb1082 0x29434d838d0042 0x1fd407380e91596) (w 0x160459383d98a3e 0x1ae428445138fea 0x203a28cc4370712 0x213435cc26b19ae)))) (q (q (q (w 0x141425384a50bee 0x1b3c1ec894e8d9f 0x147c5af85190a26 0xf6609987f50b02) (w 0x337426386b90511 0x10bc3e281530a0e 0x15e42f181ed0a82 0x163c2c5858d1052)) (q (w 0x33a441941b5836a 0x19b442281b507b2 0x2104341881d0266 0x6ec42081c50c8e) (w 0x6d62c5859103d6 0x18ea0ddc31f1491 0x1a8a0e2c61d0946 0x18f20f5c0cd019e))) (q (q (w 0x25fa0f6c61f05d6 0x4cc61943d980a6 0x146615e83708a27 0x1b822c0c3a10d35) (w 0x14622c5c321063e 0x1a1c5e24519865e 0x163e06288de8b1b 0xa222c8c1870ab1)) (q (w 0x17ac2aa46b983e6 0x10e625c84388d9f 0x1c6e10e82230aa9 0x3232392c0cf01c9) (w 0x940d9477989ca 0x1a8c1d384808f5b 0x8ac0d347c583d6 0x30bc1a18129009a)))))) (q (q (q (q (q (w 0x129c2fb47f5827a 0x1fd627287f4901f 0x11f440ec411168d 0x13943ca4829899a) (w 0xd0c33b86668f2b 0x21062dc883389ca 0x18f2422c343029d 0x85c0c9490b8b2e)) (q (w 0x6ba4b0c1af0366 0x25c606784810086 0x302a4d0c33714f1 0x187c31e49bf8d06) (w 0x271636b89609383 0x1f62530ca8b0fc1 0x298e2c1858916d2 0x1f243de87790f95))) (q (q (w 0xbdc0f086f894cf 0xbde3ca876683c3 0x1b7a37cc31106dd 0xc3451146df8d3e) (w 0x58414748f191e2 0x16742c64a2385da 0x2a66383832294f3 0x2b62485c2f11215)) (q (w 0xba44e04ad98b8e 0x2ce661486dc95d3 0x28025a1c2cf0bed 0x6942b24a01836a) (w 0x186454482ae96b7 0x6d419482ae9723 0x30ce01081b29853 0x32662c485870bed)))) (q (q (q (w 0xa3a655c6d112c1 0xf42660c15505da 0x196c2088ccf8c42 0x7dc0d94cd38cba) (w 0x335e03d805699ab 0x336631182cb0cb5 0x336e2b585b9143d 0x1e82625c1b51895)) (q (w 0x1b5c0c947a185d6 0x33761cd839f07a2 0x28925fbc67b17ed 0x167444b82e51332) (w 0x1a0c34287d29333 0x30ae0178c2a944b 0x9bc3514ce38a8a 0x33b62dc866299d3))) (q (q (w 0x331a678c3f10b31 0x1992663c5210b72 0xe841df4cf58662 0x19b4341882299ef) (w 0x33fe34187bc99f7 0x1f2a680c5f90a7d 0x331c4214d03951a 0x14fa685c831104e)) (q (w 0x61c6634d0f8ad6 0x343e2908d0e9a23 0x7ba195c1b50655 0x6d419441ef836a) (w 0xf960da83e48653 0x23e249dc1b51275 0x6d448d48f9836a 0x16b60da85ac9237))))) (q (q (q (q (w 0x2542182c1b50609 0x6d417d4951836a 0x270e0da89c285f7 0x274a486c1b51219) (w 0x6d443e49d3836a 0x1e0e0da878290fb 0xcea452c1b51149 0x6d450e433b836a)) (q (w 0x239e0da88e6943b 0x282a513c1b5144d 0x6d400a4a0b836a 0x7960da81e4802b) (w 0x96a102c1b50409 0x6d400c425b836a 0x6e0da801a8033 0x2ada3fcc1b50ff1))) (q (q (w 0x6d45864ab7836a 0x285e0da8a16961b 0x25aa58ec1b51639 0x6d459b496b836a) (w 0x2de60da8b78966f 0x24624dac1b51369 0x6d417e4919836a 0x31360da8c4c85fb)) (q (w 0x30d2449c1b51125 0x6d457e4c35836a 0x1e360da878c95fb 0x23fa65ec1b51979) (w 0x6d464348ff836a 0x6d60da8800990f 0x20063da89a10f95 0x274a689c68f0f05)))) (q (q (q (w 0x1e2268ac68f0612 0x3641594d17802a 0x346e05385f69a33 0x347610f821d1441) (w 0x248253ac69d14e9 0x17bc31e45278a4e 0x34862de89da9a3f 0x2ee2691c1a104a6)) (q (w 0x16943264d258282 0x34a600d87509a4f 0x5400d80190ebd 0x295609d8a549a57) (w 0x345a28cc2630a31 0x30b2696c01b0032 0x305a697c57902de 0x134260bc57902de))) (q (q (w 0xda21e2c3c50792 0x1d02268c3291126 0x224a698c0150036 0xdb61b9836d064e) (w 0xbfc50e8893145d 0xd145d942ff86da 0x9e408782e286db 0x310a0dac1b503de)) (q (w 0x17bc14442e389a6 0x5400c8d2886e7 0xb9c17686e09127 0x34a60698742945f) (w 0x2842699c3730c7d 0x1cf269ac873183e 0x9640f74d378946 0x3bc0f74d39849a))))))) (q (q (q (q (q (q (w 0x434083806d1a77 0x5cc65b4d3d860a 0xcfc19c81ee9a7f 0x310e28f8c429a83) (w 0x350e15e814905fd 0x6d2441ca151105 0xcc41b5824b04aa 0x92e3688c42836b)) (q (w 0x21ca6a2c5a510d5 0x13cc52e4d478b5e 0x17042f24d4989d6 0x32c13988829a97) (w 0x13ac2798ca49107 0x32d61768cb49a9b 0x15cc2dc82590bc1 0x34c600c8d309a9f))) (q (q (w 0x308430085730fed 0x354e1398c209aa3 0x253a6aac19b0559 0x3bc2684d578b02) (w 0x356630082ac89a3 0x3462268c4d1020d 0x1a1c6a14d5b8332 0x34c06c87609a87)) (q (w 0x357e0f983589abb 0x5ac6a04d6183f2 0x16d265bc8e7196e 0xfac1e14d638446) (w 0x359e0fd82889acb 0x32ee32c8cbb06a1 0x1a0c6b4c43f0a2d 0x246634789189ad7)))) (q (q (q (w 0x24b66a0892d03dd 0xd42504c68f1411 0x4f448c4d6d9506 0x34062ce8d009233) (w 0x14626b7cb730af2 0x21c627b88711412 0xdba1f5c3eb0775 0x15544184d71966e)) (q (w 0x161c2c281870336 0x36406987fc9ae7 0x15d463b85649aeb 0x29d60fe8a7498ef) (w 0xca44584d778446 0x96466281cc9af3 0x1fdc118842303de 0x1804159857510ba))) (q (q (w 0x184a662c2b104f2 0x5bc4b34d7b8aea 0xc2420b84d092cf 0x13462de8562882f) (w 0x28de0f78913146d 0x146a4a2c1351289 0x1fc26bec6830896 0x138c6b54d7f89c6)) (q (w 0x360e27587f09b03 0x29926c2c1310ef5 0x1a0c5b94a6580b2 0x16742bc85409b0f) (w 0x362e2d581ee9b13 0x158a6c6c69b1971 0x7ba6c7c6590b5e 0xa6c150827502d6))))) (q (q (q (q (w 0x1d8401d869e9b23 0x299612b8a649b27 0x1ed26cac0bd0ec1 0x3c43f84d978622) (w 0x366e09780e69b33 0xbda6cec5cb0cd1 0xbde3e5812d025e 0x360a513cb23144d)) (q (w 0x17042d64b2389e6 0x35b22d6c9c3061a 0x66c6624d6d8642 0x1cfe34d873e998b) (w 0x32f263bc19b18ed 0x25143bd4d839a82 0x36864e383809b3f 0x368e06980d90ea1))) (q (q (w 0x16622bdc57b0c2d 0xcfc15a47158e2a 0x31de06c8c769b4b 0x4126d3c4e517d9) (w 0xb046bd4da981e2 0x36ae0b68d409af7 0x207a438c34710e1 0x1a143ee4dad8d06)) (q (w 0xa3417681669b5f 0x36640924db18516 0x36ce34f858a9b33 0x15a2130c2610d29) (w 0x16940f74db592fe 0x4326dcc64f1b6f 0x13440f74dbb85ca 0xad430082791b7b)))) (q (q (q (w 0x7e40f04dbf9a82 0x18940da4dc18596 0xf020dac2bd05fe 0xb046624dc38876) (w 0x1e041828b0c998b 0x2c36182864a8f03 0x9a6e2c1390131 0x15dc4124dc79616)) (q (w 0x109c4f54dc98ae2 0x3a26e5c6250cc6 0xbf43b94dcd8262 0x373e11682b285fb) (w 0x1ee242ac0ed10a9 0x7ba3dcc28f1166 0x43c08548b393be 0x169419d410f821a))) (q (q (w 0x20c0f74dd1829e 0xcac2e38b809ba7 0x22ca195ca1d061e 0xdba2e3c2b50342) (w 0x2c4c59b48b3825a 0x5e4194836b1627 0x353e2d28d4e9703 0x37562dc85bb14bd)) (q (w 0x36e22e3cd410b8d 0x192c2fc8629152e 0xcf619e81ee9b73 0x375e2d282010bc1) (w 0x36fa4dbc253136d 0x6846c0856707b2 0x2a5a1ecc305027a 0x37663268afd0bf2)))))) (q (q (q (q (q (w 0x238a0eec1dd03dd 0x7bc6a082b5045a 0xc642e08c4a91c7 0x2c8c5454ddb860a) (w 0x377e137828c9bbb 0xf8c2a081ff0bd1 0xf8c0ff85409bc3 0x195c18f89ca9bc7)) (q (w 0x14bc2f04de58cb6 0x18a454b81ee9bcf 0x16f41ec4de98bf2 0x4a21ecc3050632) (w 0x15ac5cb4deb9a82 0x17e430c8dc6972f 0x37b609e851a9b8f 0xf926f7c4e30a21))) (q (q (w 0x10d42834df19a82 0x37ce09780e8886b 0x2a2a6c5c6291b15 0x35040ee4d4d9a9a) (w 0x191a0eec64d0b56 0x13ac69845ab8b52 0x37de2758d2a9beb 0x193a6fcc26d0d7d)) (q (w 0x362e182864b1b16 0x33da6fdc1a11b49 0x81c2a24dfd870e 0x380603784029bff) (w 0x36d2701c1550511 0x8ce04380830466 0x338249bc273126d 0xae46a94ce1892e)))) (q (q (q (w 0x19be3378aae9aa7 0x1e52557c68318b9 0x4f428547958282 0x2a460fb8a908a17) (w 0x28da62ec49919a1 0xaf417f4a3792a2 0x33463368dda85ff 0x2c6a6a6c7791a99)) (q (w 0x19444414b1b8cda 0xb0e16184169107 0x30e2119c22b0465 0x17f45c844178b7a) (w 0x23c619b88f09723 0x33720dac6710369 0xde46694c398742 0x16b633c85ac99a7))) (q (q (w 0x1e02497cabf125d 0x19fc4dc47818ae6 0x1abe60586ae9373 0xb0a532c13914c9) (w 0x8b420b42c38276 0x23c633c88f0882f 0x334a61cc3791871 0xc442d64cd3957e)) (q (w 0x77618281dc8b5b 0x28d266ec9c71741 0x106c2b04a35862e 0x38166a082ac9bb7) (w 0x192c32786291b6d 0x7ba703c3051b6f 0x7742fc862912ce 0x382e2fe82b49c13))))) (q (q (q (q (w 0x24b26bfc4d91afd 0x4924fccd4113f2 0x56c1464e0d81e2 0x38464f388389c1f) (w 0x8e411f8cd905f1 0x384e0998a2b06a6 0x367627983451b39 0x145a70ac13d0a2d)) (q (w 0x35fc28b4e178882 0x19f45eb4e19827a 0x1fe400d8d169c37 0x36423fcc4e109ae) (w 0x375c3244d1791ce 0x53c2dc833b0b4a 0x25226c8c6250cda 0x136428a49498696))) (q (q (w 0x387630082ae9baf 0x30fe2908c3f172d 0x19b40a78d4f0675 0xad418e865c9a9f) (w 0x15942b386010b5e 0x234c23f83990196 0x3643ab4e1f898e 0x239c52981ee9c43)) (q (w 0x6c00a838494a7 0x17e43254e238032 0x74c1738ca29c4b 0x38a6455892e9c4f) (w 0x36e2715c6831335 0x348c70343d987b2 0xf64717c7711c5b 0x38c623980e9025e)))) (q (q (q (w 0x24ac718867d1b59 0x1ee60ae87b89b5b 0x20ac495881f0d06 0x36b42b887c70f5e) (w 0x267e22d899e9b5b 0x288c14781630fd1 0x38ce067847e9c63 0x205a71ac58b06a5)) (q (w 0x75271bc82b1c56 0x146c62a83f91bae 0xfe44304e39825a 0x38ee096851b0a2a) (w 0x306271ec0611b59 0x38fe2b5859d187e 0x36b471e892b103e 0x1a0634089229b5b))) (q (q (w 0x38b2491c0bf17f9 0x1a0409887690cfa 0x131c400468181d2 0x15c43404801897e) (w 0xafc3e946819b5a 0x18cc43786131336 0x1a066d686810ae2 0x1be619782670df1)) (q (w 0x3a409681310ef6 0x38f601984709c5b 0x36b43ee86851c59 0x1ee44154e2d8d02) (w 0x1a1c3d787c71c7e 0xdbc12782049c83 0x1f74720881e9c87 0x1a066d686811c5a)))))))) (q (q (q (q (q (q (q (w 0x1f826d6c4c71721 0x68456c833f0d4e 0xb1c3dc87d51b16 0x362e09986070f6a) (w 0xc44703825106dd 0x362c720c32f1c5b 0x1be43b24d8b825a 0x4cc0968d8b0f3a)) (q (w 0x1be634080e90262 0xc646c5c5fd1a4d 0x181c16383e5055e 0x37c41828d269c8b) (w 0xd0c3f08dad1a4f 0xb1c6f88e4503c6 0x32c0724dad8c0e 0x1a140998dad1c8f))) (q (q (w 0x1be607486f90d02 0xa2c19481a11835 0x306e172830f143a 0x24ea6d6c23914dd) (w 0x17ec2fe82b10b4a 0x24ee3278e250c96 0x9ac15881a10609 0xb1c49d82e50516)) (q (w 0x17644f44e498c0e 0x1d8404c809d0bf2 0x31408e8d2704be 0xc640f1810d0212) (w 0x37c472289a300da 0x1a0c30382c70ee2 0x25822ecc12d025e 0x17645124e4582b6)))) (q (q (q (w 0x32c07486f91c92 0x1a0c49d45d98d02 0x17643de8df10632 0x181c16386f90196) (w 0x31408645d98d02 0x1764072468180ce 0x24ee04081288bb3 0x107404f4e4989c6)) (q (w 0x382a725c0810252 0xdbc32582050342 0x306c1978685040b 0x1be43de85d90196) (w 0x81237cc0e5129a 0x1a1c065832f0622 0x176437c814301ca 0x17663198954840b))) (q (q (w 0x7ba37ccc610569 0x66c63e4c61844e 0x192410581c698fb 0xacc2fe835d0652) (w 0xbfc0cd82bd1842 0x4cc0978e2e86bb 0x234470f464981d2 0x19243da87d30fc2)) (q (w 0x66c6a78db905ca 0x382c49f85628c93 0x169432685f90c32 0x66c723893f9b7e) (w 0x3482726c92b19f6 0x4bc3b8830504ca 0x66c72680e90266 0x3392690c2050c92))))) (q (q (q (q (w 0xc742d7856710ba 0x387c2f683350cae 0x66c1208ce5898e 0x8143248d210fa6) (w 0xe141c087f68483 0x11cc34183d88c93 0x28bc71842418482 0xc841a58e3087b3)) (q (w 0x1e3c1c6889e9a43 0xfdc1cb478f82c6 0x8142b98240913f 0x32c60d835c8483) (w 0x1a1417f812d01c6 0x6d619581b486bb 0xd743de8ce50f95 0x15cc0da8d430336))) (q (q (w 0x33920dac2050482 0xa2a102c19b0ae6 0x35642b4424184da 0xcd41cc85af063a) (w 0xcae23f8483110e 0x263a1aec0bf0f11 0x357c147498f817e 0xfe46984c1b85da)) (q (w 0x35666eb851b18aa 0x357e2fc86191b1d 0x36fc2f380d916ed 0x381c18c824d0b7a) (w 0x66c2b98db90f02 0x18645858ce68f03 0x186454485f90bfa 0x2c2e23987809513)))) (q (q (q (w 0x17ec3138b1d08dd 0x363e12281b296ef 0xe4400c801b06fd 0xe0c2374db9872a) (w 0x5458e801b1c3f 0x6847034b1d8032 0x180406c8db49c9b 0x4f45a88df11b02)) (q (w 0x36d62de81a103c6 0x393e16384731c0e 0x78c097891f1be1 0x393c3e98e071c5e) (w 0x3392585cb0b058e 0x8145854e2f8336 0x32c18c8df09c9f 0xcae544832b0c96))) (q (q (w 0xcaa728c13306a5 0x11aa195c4c71c9a 0x39563018e53893e 0x2c2c72782c70655) (w 0xf041c48d568657 0xdec23e4b0b8786 0x10444a94d5786f2 0x254e24188871152)) (q (w 0x24fa727c0530565 0x134463e830501b2 0x15cc24f846b0bfe 0x258249fc4730336) (w 0x1b4440b8e5782ba 0x33dc5a8869703ba 0x11ac1c385fb0c06 0x1524239849f08e2)))))) (q (q (q (q (q (w 0x24fc16387a50fce 0x2dc05c80b50d06 0x19320eec32b036a 0x13442b183050b9e) (w 0x1d52195c5fb0bfe 0x114464488b70642 0x334a49fc4311752 0x7ac1578c91063a)) (q (w 0x234c23f80cb01c2 0x355c2358603089e 0x2e405a8473093e 0x24fa669c4c709ee) (w 0xb1c669493f898e 0x7760da81dd040a 0x35aa655c6971955 0x12fc24f8cd3827a))) (q (q (w 0x2ddc2fd8a8908d6 0x39340a888970c96 0x2d40ee84730622 0x4b40734b77836a) (w 0x215c1948e429cb3 0x215e188810d0422 0x2dda721c70b071d 0xefa0eec1dd0d0a)) (q (w 0x180c6fd4b7787d2 0x1e041638db49cb7 0xab26dac4731c0e 0x1e0419f82c71caa) (w 0x11cc6da8e071c9a 0x39a72ac1b5016a 0x33449f4e5d819e 0x61c09981ab01ce)))) (q (q (q (w 0x141c648831d0d4e 0x814163879b1c26 0x395467f84c70266 0x1f0c0da86330f6a) (w 0x320a353c1dd0f6e 0x5242c6864b10ae 0xcd22c6c3110d0e 0x254c443847f0446)) (q (w 0x221e05a858c90af 0xc443258e4d1511 0x1a1444387bd1002 0x6d40ee86a7068e) (w 0x1a9e22c84b483bb 0x325c0ee48018c4e 0x14be1c3852e92a7 0x37a428e8c8f0c8e))) (q (q (w 0x38dc0f18a971513 0x19f42b880611c0e 0x6d40ee8607016a 0x24fc283495392a6) (w 0x2dc2638abf07be 0x6845864cff8172 0x15c42638ce51b8e 0x7760ee89530cfa)) (q (w 0x28bc340898f1b25 0x254e09c881b05ca 0x1aca6c9c49d1c35 0x371e1ac8353063e) (w 0x2c32709c27b0ead 0x36d256cc62515b2 0x6d467d80b50b1a 0x2b64411458d83ba))))) (q (q (q (q (w 0x16360ee8cfb0b1a 0x66c3c0832b1ca5 0x2d44693432b8ae6 0x11ac06585fb0c06) (w 0xb1c099849f01ce 0x163427b832b0fc2 0x211423981b5016a 0x4ec716432b83ba)) (q (w 0x1e06342858d865e 0xb460a432b8656 0x3643ab8c8f006e 0xb0466280d318ee) (w 0x2a244174c158aea 0x393403081e309a2 0x30544aa85711c0e 0x2d4195863308e6))) (q (q (w 0x2b620dac1dd036a 0x6d619581b50cd6 0xcae018802d0135 0x114423f466b872e) (w 0x4e469e4a898996 0x26e03d809a982b 0x26960ae89a5178d 0x2dcc32388170b26)) (q (w 0x1f9405a8a309a4f 0x32141474a318f72 0xf92642c15d0fca 0xe5c2344db58652) (w 0x321e1988c869c6f 0x2d2c6a4836d1619 0x30fa586c8750c4a 0x35262ce8c3f8ad6)))) (q (q (q (w 0x11f2729c6030559 0x10ec3ba4e558be2 0x39861728a309cbf 0x31fe22785f118fd) (w 0x392c09088c70251 0x1abc3e54e4b80fe 0xb5c3024e6390ea 0x169410085e49ccb)) (q (w 0xe0c7324e67883a 0x6c00a801903de 0x53c5e484eb0a46 0x313456d8625179e) (w 0x189460e8d450c96 0xab256dcadb1696 0x85c5524b9f973e 0x9ac48a864a979f))) (q (q (w 0xcfc48ac2b51c16 0x57407380cb1c0e 0x313650981870266 0x2dcc6b786271b71) (w 0x16ec5ba8db89adf 0x2dd62ce8ba51732 0x349e51885fb1a4d 0x164c23783870f9d)) (q (w 0xb94325864f0bf6 0x1ee405a8d270f9f 0x399639287e89a4f 0x34c2720c1491c81) (w 0x315c5b84e69888a 0x28c45e385fb0be6 0x1ee405a87cf02ba 0x275448083c08f9f))))))) (q (q (q (q (q (q (w 0x1efc2bf87c110be 0x11bc05a89989203 0x35ac21385e49333 0x23cc2374a31887e) (w 0x28c2735c54511e7 0xd8c6c04a318286 0x2d2c6a643639462 0x312c73388e09463)) (q (w 0x135c40048e18b7e 0x2c6c4174d4d8f66 0x27c258dcd4d0f9e 0x1f3c6984d4d89ae) (w 0x1f3c3d94e6783aa 0x399c3378e6d905e 0x39b258dc5a31636 0x21a2435cb1b10d6))) (q (q (w 0x39b43e54b1b81fe 0xe7c58c89989ccf 0xdb6279836c9cdb 0x2f226dbca1d1b6d) (w 0x30340f74e6f866e 0x17e431489671a72 0x39924b3c5790b3a 0x303614781610f1e)) (q (w 0x1db443485a31639 0x39c626c84b49ccb 0x20e2739c62708b2 0x17942b985af13aa) (w 0x2dc43148d39155e 0x39cc52f85a3088a 0x1f5a73ac779105e 0x17942b985af13aa)))) (q (q (q (w 0x2dc43148d39155e 0x39cc52e85a3088a 0x138c6694d398faa 0x38de01a8e3699a7) (w 0x15a24b3c9671add 0x68e2e481a3075e 0xafc194831106d5 0x17266db825103c6)) (q (w 0x2fba6b7c5fb1cc1 0x286c44b80610bf2 0x2fbe2bb859d16e6 0x1ed230ac2bf0c29) (w 0x17ec71b4e618f9e 0x38de327864b0b46 0x14bc2384e778622 0x37bc698452f90d2))) (q (q (w 0x21a63b685a30baa 0x14bc43480ff0c9d 0x18443e7851f1ab2 0x1f3c3d4452f893a) (w 0x14be24e8e1b0a5e 0x113c21f87290a21 0x76c24e8bd31cca 0x18446e48e390e53)) (q (w 0x641c14869893a 0x163c2fd85ab17a7 0x16ae6dc84691246 0x2a4c1c48cf91529) (w 0x147c0ae8787178e 0x294e58a8a529ab3 0x1ef26f7c04f0251 0xdb419e4e1b8d5e))))) (q (q (q (q (w 0x30944ea433d9792 0x13ac0ea436d8686 0xdb45458c2589e6 0x32045e34e399696) (w 0x23844454c818f52 0x14c422c85931a56 0x57413585f3156a 0x189429187a91902)) (q (w 0x25c434f488b9696 0x9b413780230d66 0x2f1c3f2828f0bea 0x222a470c15d1566) (w 0x2092445ce39108a 0x222e71c888b15b2 0x1f0455b84f31bed 0x222c1b688451696))) (q (q (w 0x1db46e581d486db 0x1efc576849f0676 0x11cc5a5888b06da 0x16c46ac436d8c0e) (w 0x21344ea85f508a2 0xf0421b86f28edb 0x11442d886d11117 0x216442689d505c6)) (q (w 0x1eac3d982a9073e 0x2ad628f84730f3e 0x1db256ccbc50fc1 0x2f043198ad9098e) (w 0x2ad40ae8a930b26 0x32060da87a8956b 0x1f5a6fbc1b51071 0x2ad413f858d036a)))) (q (q (q (w 0xf446748d58956b 0x349c3d24ce98996 0x2ad61b68ab51a4f 0xc445b68b090ee5) (w 0x131c4268335063a 0x38e60da88249ab3 0x205c3ea882f1ab2 0x2ad613f836d156a)) (q (w 0x2a4c2d78593124d 0x1ecc0ae839f13aa 0x356665a8190924f 0x16cc732cacb0bea) (w 0x284c4ea8859109a 0x1db473cca85157e 0x15fc49384c7177a 0x249e30386330a92))) (q (q (w 0x37de493827f1bed 0x33fa640c27f1901 0x32045de87b90266 0x2ad41b689271bee) (w 0xb1c15949279a4e 0x61c0658335063a 0x181c4e68859109a 0x38e4263834704fe)) (q (w 0x2ad44938817105e 0x1f8219ac36d04fe 0x99c3b349279cc6 0x1ed40da890116da) (w 0x249c26386070d5e 0x386a493c36d066a 0x24ba493c927066a 0x11443108ab5909a)))))) (q (q (q (q (q (w 0x8544558afb1903 0x141c64884311c0e 0x4cc3db84c70f86 0x249c357879b0f96) (w 0xcd470d836d066a 0xdb435787be86db 0x1abc3da4335866a 0x249e28f8b5e86db)) (q (w 0x38c454882851525 0x2c3456c4d2786b2 0x2b5c42c4ad98b3a 0x35245e287d7139a) (w 0x225c2ce8caf04fe 0x2dcc30c865b063a 0x2eba6fbcad9098e 0x2cdc1c385e510be))) (q (q (w 0xc2c1878d491cd6 0x17ec2fc88970b3a 0x37dc1b68b730c52 0x2dcc30c86570b5e) (w 0xdb619a8ad9098e 0x20e256cc1871c15 0x8dc2f24df79146 0x4cc2838359085e)) (q (w 0x131c71cc6570b5e 0x35244cc83871bee 0x17ec2ce8c1d04fe 0x225c1728b730c32) (w 0x307460587ca9333 0x18642ce8e389817 0x131c44b82e516e6 0xcd41b689991816)))) (q (q (q (w 0x266612981ee86db 0x9fc6a48e6d1031 0xcd45b985fb06da 0xad21b6c36d1c36) (w 0x225a605c31d1aba 0x218a19ac33506da 0x5745e3828f01c2 0x225e18b8d9686db)) (q (w 0x1c626a4c1a50559 0x32442c581d71902 0xd6411f83530a0e 0x2e1c19a4c81898e) (w 0xbb455a4b8789ee 0x14da55ac4510c42 0x7e40fe8d978772 0x2a143d58ab505f2))) (q (q (w 0xc84099850703ae 0x1e9c22888d3116e 0x38c405c875483f3 0xbe606687ab0f3e) (w 0x31c54381531b2d 0x2a4417c879b062e 0x322454281f906b2 0x234c02088b70642)) (q (w 0x75c37a845108fe 0x1eac0998c910a0e 0x1e7c3d98b871206 0xcd433682a90c66) (w 0x7e63d3847309ee 0x34f217ccadf15f1 0x2d43eb846b1cb6 0x213424f876914aa))))) (q (q (q (q (w 0x181c2398b6d01d2 0x114423f80cb09ee 0x141428381d715f2 0xf1c3ec84c71922) (w 0xcd4342863315c6 0x2bd43da475589ee 0x2e443264897912e 0x2a4c3a4859301b2)) (q (w 0xb943eb898f0d02 0x5741b681dd058e 0x4c43b4889704fe 0x1f542638755025a) (w 0x181c3198685078e 0x7760fc84f7066a 0x57c1388a9d0a6d 0xdb66ab8ba9071a))) (q (q (w 0x38a20ebc1d70a0d 0x2afc4214755909a 0xf440f580e6912f 0x7e4319836c9523) (w 0x13dc19a866d112e 0x6d41398dfa86db 0x2d441c81391a7a 0x3a442687550efe)) (q (w 0x129c23f80cb16da 0x19b41b684510a0a 0x7e40ee84f7066a 0xdb659581dd0266) (w 0x1d5606383171365 0xdb60ee813306d9 0xdb44d9c1331921 0x2a74553436d83ba)))) (q (q (q (w 0x2a76548827101d2 0x54c0ae8a690f95 0xfb41f48536954f 0x2a7455382f90a12) (w 0x130440188430266 0x19b41b684c7098a 0x77427b83350c66 0x131c0eb42f983f2)) (q (w 0x30cc11f892e83af 0x75c074893f109a 0x11fc06681330a0e 0x2ad4640436d898e) (w 0x24fe263813303ae 0x4e40a98d8f0ee5 0x31c18b8755150e 0x141457c893f0f7e))) (q (q (w 0x4cc0eb84c70c66 0x13dc19a866d105e 0x7e40ee88270fd6 0x20bc26389b305f2) (w 0x77427b83350cda 0x304c23441dd85f2 0xbe66b1865683f3 0x19c63ec86711085)) (q (w 0x24fe27b86850669 0xe7c2278419077d 0xc5c6ec4419909a 0x15ac29081b518d2) (w 0x131c2ce84190fae 0x127c49f8633078e 0x13dc19a860708e6 0xb8c241493f83ba))))))))) (q (q (q (q (q (q (q (q (w 0x26ce426839f0be2 0x1ea42b581a50acd 0x127c2c7884d0e82 0xe644d184f708e6) (w 0x11fc23e85af0196 0x75c37a84511912 0x18cc3d5866d0f66 0x77427b83350c0e)) (q (w 0x10c457c4a9d9aae 0x355c64885070c66 0x68c1bf4aa7912e 0x1484491858f1b72) (w 0x1dfc41c8471182a 0x10ec426836d016a 0x355c648850701d2 0x181c239849f112e))) (q (q (w 0x114425384a109ee 0x2a743368505154e 0x32440ee84f7066a 0x68e283893f0a0a) (w 0x2d423d8b1908e1 0x11cc24f80e901ce 0x68e0d184f70c0e 0x68a0eec2531c95)) (q (w 0xdc20d1c93f0266 0x10dc1e8436d825a 0x1b4439184bc894f 0x12f642689b308a2) (w 0x253a391c0cb10b1 0x17b422886d306aa 0x24fe55f884d1366 0x20c254ec01f10ad)))) (q (q (q (w 0x1ae2553c843029e 0x20c235cc247112a 0x2d9244ac58513aa 0x275450986f3043e) (w 0xf1c5864895912a 0x1a8a55ac6510c66 0x163256fc0b9016e 0xb0a571c7e1078e)) (q (w 0xb0e3f087cb018e 0x2c362f884750aa5 0x224258cc4671829 0x24fc57148918572) (w 0x355c0d181a90c66 0x24fa55acab51922 0x247c458493f9922 0xaf43428db7065a))) (q (q (w 0x2ad40da81a30fae 0x2b8e2d789a8956b 0x18145b2c01517a5 0x17040f782d709d6) (w 0xc744f586631b96 0xb942918e511306 0x2d2c3568c1d1a8a 0x2ad431281b50cda)) (q (w 0x2e1e4c5869e93d7 0x141c0d181a90979 0x3a225ec6330a0a 0x27ac41c8d5719fe) (w 0x6d455a84bd0f82 0x2e405b87c4897b 0x26843ec49eb81d2 0x12f425f8a8c9343))))) (q (q (q (q (w 0x2c3460f8556956b 0x27ac2f88475161b 0x11d637983d10ea6 0x200c23a84370a1d) (w 0x13142638ab51086 0x12fc68184bd0982 0x20e223ac4bd098e 0x12fc2638475151a)) (q (w 0x388223ac1b5097a 0x35046ad44bd81a6 0x68c44884748a1f 0xaf418888b488eb) (w 0x127c20c48b5825a 0x27ae27b860708e6 0x18cc45a83c714c1 0x98245ac4bf098e))) (q (q (w 0x1f5c3ba8311057a 0x68c0da88b513d6 0x11d40988133025a 0x2be20d1c1a31122) (w 0x11d628282619922 0x35044588d5b1a51 0x22d615c8b1514a6 0x180470e81b70569)) (q (w 0x27ae73087d4836f 0x36e2529c6830d5d 0x36e47354a619b02 0x33a21b1c30f06c6) (w 0x1f9c3b6838d099a 0x2a4c1f883611036 0x68c319878702ba 0xe3c1228d0c8edb)))) (q (q (q (w 0x253c393870d087a 0xefc1e083e90de6 0x1c9e26684cb0e1b 0x11cc1cf849f0832) (w 0x1db440d87e70c0e 0xcd45128cfb0f7a 0x11c219ac1a30f4a 0x127c1df8387018e)) (q (w 0xcd43038473073e 0x1db609c8754866b 0xcd60d183351031 0x2ad63418e410f39) (w 0x1a0c720868313d5 0xd8a4f5c335156a 0x17e460c859d0d06 0xd8e6c386270bf6))) (q (q (w 0x17ec1b18e6d0f69 0xcd434189eb1b0e 0x27aa55ac33514a6 0xcd455a87d706c6) (w 0xd8c1858af286c7 0x2ad43eb8db704a2 0x2c721b1c3350d06 0x200409e8c651ad6)) (q (w 0x303473c80b5097e 0x1e7c34182e510d6 0x284c10f879b0f56 0x38124f5c7a713aa) (w 0x193c32585a50bfa 0x1e9c509818713d6 0xd1c16386830f52 0x27ae19a83630c0e)))))) (q (q (q (q (q (w 0x17c42288b630e19 0xe7c1e08727109a 0x1f3c43587eb104e 0x2392386c6830346) (w 0xe341a88a67063e 0x284445583bf046e 0x217c3df890112ca 0x18cc38687b70f86)) (q (w 0x27ac34181a30c0e 0x1c36172833506c6 0x1a0c3e087cf1049 0x238c393872290d7) (w 0x209c0ea839f087e 0x1c8e34181a30f9e 0x24040f782251c09 0x189c7338ab10e46))) (q (q (w 0x168c2d285fd0c52 0x1c34327887b0c96 0x1a0c2bf89eb10d6 0xd8c3038347058e) (w 0x37fc7354363866a 0x15fc6698db88aff 0x361c2fc85fb0c4e 0xcd41b1859d1832)) (q (w 0xcd619a86830d5e 0x255a1b1c1430f39 0x36415a470d88b2 0x28946698d388e47) (w 0x16343e947278346 0x21ee0d1886b944a 0x238e0d18a251c82 0x238c43d87270669)))) (q (q (q (w 0x275432a88588e4f 0xeec1f68a9491c7 0xb8c471490195a2 0x208a4abc51f073e) (w 0x27ae0d18cfb1462 0x127c4ea86550831 0x11ba20cc60708e6 0x17bc6ac4a31818a)) (q (w 0x28144398657074e 0x11f2533c321063e 0x2a562a884831cca 0x1d8445880c11a2d) (w 0xae449b8d5b1aba 0x2b2c41e82e2956b 0x7c01a844f13ce 0x3502579c39f0a3e))) (q (q (w 0xe1c15a890103e2 0x240623584710c06 0x30343c789530ee1 0x357448080b51be6) (w 0x16c4265818715e6 0x27546758a130b66 0x11cc24f839f12ca 0x240640d87e70c0e)) (q (w 0x32d456580cd1935 0x2a144b488bf0b66 0x1c264b487090cba 0x68c0d486331201) (w 0xcfc65b44198832 0x10643de48bf956a 0x68c40b89eb117e 0x1a0c6698e748833))))) (q (q (q (q (w 0x22fe19a87270832 0x218c2298cb51b65 0xfc4693490188fe 0x58407085331526) (w 0x17dc2c58a2f07b2 0x240406684790d3e 0x194c54a8557074e 0xc7c28f8abf14ce)) (q (w 0x19544ea41618642 0x262c05c8d2087b3 0xf6455f81610002 0x2afc38441619562) (w 0x37cc64e80e687b3 0x11dc0714653825e 0x186414082870bee 0xb94173864b100a))) (q (q (w 0x147c1ab8353149e 0x11144008c408e13 0x4bc5dc8d6b0a2e 0x13342658709025a) (w 0x58434183d9097e 0x20f20b0cab10c66 0x259447189571596 0x2ac40d4839f1602)) (q (w 0x1c2601183be87b3 0x34943b38df30ca6 0x33ac50985b3097e 0x1abc28f885f13aa) (w 0x5841ec86831562 0x1c9c20c88bf0352 0x2e41454161866a 0x1b4436c869705da)))) (q (q (q (w 0x21344d980cf0bea 0x90a1ecc96510b2 0x1dcc067819105da 0x195469289af0ab2) (w 0x2ac41cf83d9097e 0xf66190831f104e 0x752329c9371169 0x4f463288011b02)) (q (w 0x1efc1ec8ceb097e 0x1a0c45f81610ca6 0x1c9c19a81a90832 0x33c1d3848282c3) (w 0x10662298bb687b3 0x194e1cf8965115d 0x361a287c50f0ead 0x3622393c68312ce))) (q (q (w 0x105c4d481c10a3a 0x20c45882350b5e 0x15e4704824d067e 0x1d846ae819908e6) (w 0x11cc24f89230b1e 0x58439381a30c0e 0x9b47134161866a 0x5843bc88188383)) (q (w 0x163e0b088390346 0x12fc4008c651639 0x1a0c05a80b910ae 0x1fbc072813d1b02) (w 0x168c7398d2a907b 0x20f40658e0b16e2 0x381c6c08195067e 0x206419a813d0d06))))))) (q (q (q (q (q (q (w 0x163e0b0858f0346 0x20642c78a530f81 0xcd439381a302c2 0x5860d181611032) (w 0x25e219ac4d91a55 0x6d40b04327864e 0x54c6c787708b1f 0x6d43aa8a690272)) (q (w 0x21ec0d181610f4a 0x68c448858e8347 0x68c529858e8347 0x1d560d287228347) (w 0x20f60cd82b919e5 0x29a4326853d08e1 0x127c23585fb062e 0x163c0d1860708e6))) (q (q (w 0x5822c7c58f018e 0x163c35781a31c7e 0x163c393858f0d06 0x19f46d741618346) (w 0x5845a58ddc8347 0x68c2c6879c8b1f 0x16343eb487b82c2 0x58443a87dc9123)) (q (w 0x22be0b081a315b6 0x381c19f896d1229 0x5742638a13030e 0xe7c2c687d50fc2) (w 0x22bc43d81610346 0x207c2e487d290f7 0x22440b081a310f6 0x1ed22e4c1610346)))) (q (q (q (w 0x5840d185c90b1a 0x163e56d858e8b1b 0x1726123869d0dc9 0xaa43d98133127d) (w 0x1b9623987a90f3e 0x3f40cf8e0b0c95 0x2c3c5a6812100ba 0xcfc03f8253136e)) (q (w 0x1dcc43dc1391c0e 0x39c217843b0196 0x313441784c70a0e 0x1b5472b48918266) (w 0x2e442b80cf0d3e 0x20e449584c7016e 0x1b9444887ef104a 0x35bc2e886468dcb))) (q (q (w 0x94c3408235161e 0x4b4097877100fe 0x24540658d5d01ce 0x61c0ae8e07067e) (w 0x206440b87a51426 0x163e2c6858f0dca 0x61c06588b908d5 0x3a450980b501ce)) (q (w 0x19f4415849f058e 0x584099834708e6 0x20d22e8c58f0b1a 0x163c0b085d10cfa) (w 0x174433e881e8ba3 0x2b6a2c7c1610b1e 0x21ec3b345d18cfa 0x39c217843b0196))))) (q (q (q (q (w 0x17443e584c70a0e 0x4cc0b087c70cfa 0x16362c6858f0f7a 0x5843d7852f0f4d) (w 0x1f3c415452f8d06 0x21a22c7c68302c2 0x14bc2c786830f9e 0x38ec394452f8b1a)) (q (w 0x1f1c3e0867f093a 0x14be0b0858d0a5e 0x1db43bd458d8d5e 0x131c09985070876) (w 0x19b440f858f9092 0x16340d1852f0cfa 0x1a0c2c6452f82c2 0x16360da852f8a5e))) (q (q (w 0x348c60a46e58d5e 0x1db613f81b48e53 0x5842c747cf8a5e 0x19b40d187cf0f8e) (w 0x68e0b0881f0dca 0x68c33e86af0369 0x364c29741a38a5e 0x1a0c372452f8346)) (q (w 0x241c0f7458f8346 0x18ac3168a970ac2 0x16e45bc86630bf2 0x6ba372c3310cf2) (w 0x2a1c0a980071a22 0x1f0c41e80c70f56 0x20fc5398b6905ca 0x210c2c48583154e)))) (q (q (q (w 0x1cb23e7c7d91062 0xa944a143f587ea 0x1f0c1fa88271a16 0x199c41f833b16d2) (w 0x160c2dc86770f26 0x210c26e88310b12 0x206c1a187ce854b 0x2854152c7d9054a)) (q (w 0x210a1fac80d1086 0x2aca152c80d054a 0x15ac3c9c82702ba 0x210c41882a50dca) (w 0x1f3e6a7883e854b 0xfd2434c57111b9 0x15cc37243f581ba 0x1f3a43dc8311086))) (q (q (w 0x1eac43d87d916d2 0x210c2c48583054a 0xfd43e142a59062 0x2032152c80d054a) (w 0x250c50543f581ba 0xcc44e882b28f9f 0x160c41f8b690fb2 0x30742c385850b12)) (q (w 0x1f3e42187cf0f86 0x5743d58d7310fd 0xac243dc5831526 0x21ec3e1827313ca) (w 0x16141fa87cf104e 0x1eaa1fac843054a 0x2da40ae87d9057a 0x1cb41c38a570f86)))))) (q (q (q (q (q (w 0x1cb62c485831526 0x3943e7c0ab1489 0xa04143815b0bee 0xa063f985870b12) (w 0x17da375c12d0dd5 0x2dc141800f0e3e 0x8dc37580e91316 0xaf43d582810366)) (q (w 0xf3c5b487d90662 0x162431e82e50fe6 0x16142a983a30b06 0xfd4421883f0b0e) (w 0x34240734281854a 0x1f640bc81330676 0x9cc15b80c7053e 0x15540c382810f86))) (q (q (w 0x18f4172872d104e 0x16142c48583107e 0x203442183f50b0e 0xb943564281854a) (w 0x278a141c8430502 0x1eac4d28827190e 0x19c415b82bd0f86 0x210c31285830fb2)) (q (w 0x2dcc56888268b13 0x2ae425f85070772 0x16241a9831d0cda 0x16142c185530506) (w 0x210c14086250b0e 0x2682141c3f5054a 0xa04141813309e2 0x1232140c80d1086)))) (q (q (q (w 0x180c6174283892e 0x15541cc818718c6 0x206c2c385850aa6 0x161c2c2855287eb) (w 0xa0e22b82828aab 0x203414080dd07e9 0xb82140c2a51086 0x27f42f242a5826a)) (q (w 0x161e05a89d887eb 0x2f6a2c4c5bb143d 0x1a3430a46718d1e 0x1ab606e88e88d1b) (w 0x2032375c3b70929 0x1c7e40684df0d5a 0x2b32396c0cb11f1 0x21ee07487f3816a))) (q (q (w 0xefc27e8891870e 0x22be32888970782 0x374457839915ed 0x206c3288897097e) (w 0xa06140880d0e3e 0x2dd238fc0dd0299 0x161443948978cfa 0x22d63448820915f)) (q (w 0x22e65b184091ca9 0x146245fc25f03dd 0x15f462d48e38d1e 0x12244e3897e9203) (w 0x158c2b282b10b76 0x24de0b087d0922b 0x39c49fcb3b0781 0x254e02a82b49287))))) (q (q (q (q (w 0x33d2187c30f16f9 0x189c5da495789ae 0x7924b4c68712cf 0x29e42c682ff056e) (w 0x7960a1868705fe 0x2b5418586871701 0x1a1c15b8a35056e 0x1a1c24b8e7685ff)) (q (w 0x202444387b88b1b 0x1a1c2c687bb0f46 0x260410b81b28b1b 0xbfc2c6497982ba) (w 0x117c600458d83ca 0x33842d584db0506 0x35aa22fc457092e 0x221c27180e9025a))) (q (q (w 0x17e42fd857e8b57 0x2bbc2d486470c9e 0x163422f85ab1b72 0x7944b4868705fe) (w 0x8241f141e59a86 0x641db42ff8a82 0x1114696445f8836 0x17141d585608b1b)) (q (w 0x16ae11f8b528b53 0xba464545c58266 0x2b0436e468785e2 0x1546634887807a) (w 0xbcc701496999b6 0x324425b83d09343 0x186c55184c71206 0x1b8c36c8701064a)))) (q (q (q (w 0x2b2c07349a58266 0x271e06389d89367 0x27461c083830919 0xe34073806501d1) (w 0x279628f89b30a66 0x31ca4f5c56d0a85 0x282e01389fd8b5e 0x2e7a50ac0b90519)) (q (w 0x4bc1704a1f865e 0x32c05a88f885c3 0x238a51ac0e701d2 0x9646a048e38286) (w 0x34b2533ccad14a7 0x1eea534c4ed09ce 0x1a245eb4a7982c2 0x2a9e2bb8bc2952b))) (q (q (w 0x56454981f70359 0x6b62ce8b9682b3 0x2ad622884a308f9 0x32c21f5c3ef07d5) (w 0x21e42674ab987e6 0x189433689e290f3 0x2b6e20786be95ab 0x4a4212842b18e1)) (q (w 0x2bce1db82828857 0x199c2fd85bf0dd5 0x106c1db46eb8cca 0x2d4e1cd8482962b) (w 0x144a5a0c4b71681 0x13744744b63863a 0xf7426a8af296eb 0x2df606e8c2e95e7)))))))) (q (q (q (q (q (q (q (w 0x114c2378dfd1555 0x132c7194b81889e 0x2dc25d869f08a2 0xad25c8c72f0172) (w 0x2ee606e8bb7865e 0x1bda5e1c0dd13f1 0x126423646f7897e 0x151410389c897a7)) (q (w 0x11dc2834bdb8422 0x11440e2847c88ef 0x303626a8be09803 0x3a2609c5ed0901) (w 0x1a5a1b3c0e706ce 0x1c6c5ab4c1d816e 0x19d46d34b578a3e 0x11042238a5e8ceb))) (q (q (w 0xd4c10c8324983f 0xc9630f863706b2 0xb0a31bc4bd1b05 0x5ac31b42c38266) (w 0x18de42487cb02e2 0x127430b8b8908e1 0x4cc18487e09713 0xc245c488228613)) (q (w 0xc2614b8293040e 0xa5c184872d01cd 0xac214bc8490526 0x9cc14d4309897a) (w 0x1422396c0c70576 0x20e25c4c4370972 0x26143bf4c4d9606 0x7fc1058a9a930b)))) (q (q (q (w 0xa5c3964a9b83c6 0xa5e42487cb0c6e 0x1a2431bc5771335 0x9fc01981830e5b) (w 0xdc29d818298c7 0x1a244cd847118d3 0x318e24e827f18c6 0x1dfa638c0371c79)) (q (w 0xbbc086813905c2 0x184434587e11903 0x1842232c7b308ca 0x2d449587e10d16) (w 0x212c0fc846508d6 0x81c10480610aee 0x9fc638818302fa 0x7e64248c631046))) (q (q (w 0xdac70e86090a7d 0x1f82232c2bf065e 0x12f423286119256 0x5f40ff820b040e) (w 0x2d401984670306 0x1196631882304fe 0x14fa638c5771535 0x2e646388609191e)) (q (w 0x3c46ea46098416 0x208c4518839004e 0x31a429c83910216 0x81c1048609070e) (w 0x2054631827f02fa 0x1dfa304c4650932 0x167c00a82e11622 0x11bc64784590a7e))))) (q (q (q (q (w 0x2c461778577072a 0xbc58880611095 0x119413f86090056 0x3202304c7b30fc2) (w 0x68c0bf884b040e 0x9fc3f086091452 0x1ecc24c881518c6 0x1a2c4d841a388ca)) (q (w 0x15dc4824609857e 0x5fc1038a389363 0x119413f86091452 0x68e42481f90346) (w 0x7e61848dab0559 0x29943ab80bf10a9 0x68c4a3897a8613 0x115c5e944659092))) (q (q (w 0x251e06a8a7090ab 0x115c01b803317a5 0x226c6028b849453 0x2d4146826b0582) (w 0x115c514894708d6 0x7e2532c1530932 0x1d5c144819904d6 0x176442589a305de)) (q (w 0x7e625e81530582 0x3842087c2e5021d 0x9ac2fa82ad0336 0x32f4065810f0512) (w 0x5b401982c11a82 0x299440a81f9005e 0x68c232897b02a6 0x1d5a087c849052e)))) (q (q (q (w 0x12bc52f41a3817e 0x14e41c883ad0c0a 0x115c2348be11756 0x37c02a8bb683f3) (w 0x82450c8bb6852f 0x37c019817d03fe 0x119415e889a88cb 0x12fc5b6877f028a)) (q (w 0x184406f8297092a 0x1d5c0fc84971046 0xa34135803308ae 0x2fc0a980b50f96) (w 0x1ba434841f9818e 0x1dfc22185e30bbe 0x11960fc8888852f 0x12542ecc399077d))) (q (q (w 0x25ee22b83870c23 0x9ac14882890f95 0x10bc2f486450c0a 0x4cc1ac8507046e) (w 0x54c17283110fc2 0x178c65089988523 0x189c6dc8427083a 0x115c148864d0c52)) (q (w 0x14f429c84971046 0xa5a148c465097e 0x13a43c64297884e 0x12ac29e8607052e) (w 0x25ec1488823070e 0x208c08784ab0efe 0x11941c88387092e 0xa5e01f80e68523)))))) (q (q (q (q (q (w 0xa4614881f91599 0x7e4148853b1599 0x1c0c141f981ba 0x60e0fc87b308e6) (w 0x60c01b80331599 0xa4622b84688307 0x54c26f8b451899 0xdc1c38497105e)) (q (w 0x3740c1882319be 0x12ac4c2418383f2 0x31346a98185040e 0xdc1c3882f02a6) (w 0xe5c41183ff128e 0x119601b8889092e 0x68a29ccc4d105d 0x54c29c84910762))) (q (q (w 0x119c01b838708ae 0x251c0fc818308ca 0xa4614881a3806e 0x354461083b11c25) (w 0xaf406e8db502da 0x1f2c3f9828c88cb 0x166a29dc26b04e6 0x1d3425f8503096e)) (q (w 0x1a7c34d8495129e 0x28c1cc83b9073a 0x61c3ab81f10aae 0x14ec158889b1852) (w 0x115c40188431366 0xe24549851f057a 0xc240c240a3871a 0xb0c098827f0efe)))) (q (q (q (w 0x20bc0a980a3025a 0x9e445881ee8147 0x28c0b68c290652 0x20e429c80dd057a) (w 0x125c411815308ca 0x4cc2ae80e88147 0x125c05188230fc2 0x7e40c181a30522)) (q (w 0x7dc1ac40a388ae 0x2c43ab418383fa 0x311419480531aaa 0x28e2058c16f057a) (w 0x391c05a84bd005e 0x20e41d386528347 0x200c0d482bd1aaa 0xa242f9826b003e))) (q (q (w 0x1d8c31e41f982a6 0x25c435182919a66 0x120420781f90f66 0x17bc2fa826f10c6) (w 0x212c0a988030512 0x1f2c065881502c2 0x68c103832905ca 0x28c00f810f1552)) (q (w 0x1f14207829083f3 0x9bc43180b90902 0xa2414785ef0bea 0x6140be80b11072) (w 0x68c172820703f2 0x200c0658aa90f96 0x20540b0884b02a6 0x1a52058c10f0146))))) (q (q (q (q (w 0x68e15e82630276 0x68c1038d791385 0x2b9415a41a3857a 0x81c144832904d6) (w 0x1ecc0a987cb05ca 0x5f4019810c83f3 0x1a3c1b742919856 0xb0e6e68823065e)) (q (w 0x12c420e8c1f09e9 0x1ec0948121013a 0x1d5c161877f065e 0x28e405a8033017e) (w 0x7e409d829103fe 0x2142019c1a31856 0x2c401982b7065e 0xe6c5e640338146))) (q (q (w 0x11fc058c4810946 0x39c09980c718fe 0xae4060850e8347 0xae425e88f883f3) (w 0x5ac0b887cb03f2 0x397434f41f98f96 0xd641a982190dc2 0x384058886283ff)) (q (w 0x2e40ff80b18266 0x9bc136828f1a66 0x210c3d981f905de 0x58442581531006) (w 0x7e62fa87e1102a 0xa4617788e10365 0x258425d84a31099 0x3c72886d50e6e)))) (q (q (q (w 0x17d44b88abd0d3e 0xb0c06681a28587 0x18fc0d98239071a 0x17cc29985ef1086) (w 0xcc3f082910f96 0x28c40a81611096 0x68e4018153021e 0x68c0d9834f06cd)) (q (w 0x7e429989710522 0x54c40185970b2a 0x28c40a81611096 0x17cc08780330fc2) (w 0x1bc52f41a38bea 0x12f42508b4d1c92 0x7bc25d844b067e 0x5e40bd812d1046))) (q (q (w 0xb443e583531ca2 0xb241368ac105d2 0x1d1c3a6869d0e5e 0x58442588430b32) (w 0xcc3f080a3102a 0x7e60d1882f021e 0x7e41f883ed0785 0x1b3412282390efe)) (q (w 0x54c3ed80330fc2 0x2c20fcc0330fc2 0x86438140b18bea 0x2c40c1835906a6) (w 0x9b41478d3307e6 0x1ecc0b987cb05de 0x210c0d1882f03f2 0x20540b0884b02a6))))))) (q (q (q (q (q (w 0x43c01987e10146 0x33405380e28163 0x8e41a786dd0db6 0x31c61887b30d9a) (w 0xb9417882e90f96 0x17bc058863d16d2 0x20540b0884b1086 0x43c01987e10146)) (q (w 0x54c0d987b28163 0x25ac25e8c588347 0x68c0fcc2b902e2 0x2c460387cb04e6) (w 0x1f840b0884b02a6 0x43c05188150066 0x64c1b388a28347 0x1b6436881af052e))) (q (q (w 0xd3c61887b30472 0x200c42182e505d2 0x2c460387cb018e 0x1f840b0884b02a6) (w 0x43c05188150066 0x20e20c9c1a303ee 0x5cc41e882f13ca 0x301c3e588030f66)) (q (w 0x58442581530162 0x28c40a80330fc2 0x2b5c0734291821e 0x1f2c1398291035e) (w 0x212c0a980b1180e 0x205401987e102c2 0xc74148c10f0146 0x64c01987e106a6)))) (q (q (q (w 0x7e613981f88327 0x26dc159804712b9 0x9cc4af896b1a82 0x392452f42c3818e) (w 0x1bc25e80f11a82 0x43434081070412 0x112c0c382c30526 0x1dfc0fc87b3035e)) (q (w 0x4b4099812f1046 0x301c3e580c70326 0x58442581530162 0x28c40a80330fc2) (w 0x171c41c4193821e 0x18f430c85ed109a 0x12fc1488273069e 0x2c460387cb13f2))) (q (q (w 0x20540b0884b02a6 0x4e40c9810f0146 0x68c3d982450efe 0x27246a080330fc2) (w 0x1f2c0638681097a 0x212c0a980b1180e 0x43c051881502c2 0x1ecc122877f0272)) (q (w 0xa4601987e10346 0x4cc25d83c51099 0x1cec3a28701064a 0x1b642f6861d1072) (w 0x18f43218b510dc6 0xb9414989511382 0x1f2c13988430522 0x212c0a980b1180e))))) (q (q (q (w 0x43c051881502c2 0x1ecc11f82390326 0x7e40d180330fc2 0x54c0588c070f96) (w 0xcc3f081611096 0xce08780a3102a 0x28e08282d90219 0x2212058c3e9071d)) (q (w 0x10fc5d8410f88ae 0x68e29089ea8327 0x23520fcc4e91b71 0x89466b42918aee) (w 0xa4e03d88c91c96 0xb0e0fa81f3051d 0x11c216cc677159d 0x110469643098722))) (w 0x286c3e44325888e 0xe9c64b852e874f 0x3a78f92 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1026920227353051177),(5,170161456337575601869779096912309474443270),(6,436893149622231072),(7,1805979735667294212),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(19,9187550532977523703905),(25,17047003262),(26,14497235077),(30,563000535318634528),(47,11275468937),(48,1139547610291798184),(50,2435204417556077133828),(56,7674624745369370738821),(68,571993285661066193087746924678),(72,108312969494662),(77,7674566190327542120583),(81,76169410996188444139618444),(88,1459221260285812740),(100,115461875736709),(135,123709555400854),(137,122608164176012),(139,122605681148044),(141,436899747497435168),(165,136901949825159),(166,136904097587350),(167,140204712976574),(168,16980222145),(172,463926289976598566),(176,16979533911),(178,10773132750418941878276),(179,10773348923201055662084),(180,1148555359436914878),(193,59927746158624),(200,32038674249289998237229062),(201,1121520017173315791),(209,1121523316177797284),(213,22542538678277),(214,139103724937380),(218,139103724535895),(219,1022421580360491158),(220,140202833805519),(221,69826370871355),(222,69827377856572),(224,247607957531442167461206704134),(225,126457663250575),(226,68726725271643),(232,140200686092433),(234,1026940575633997924),(235,572010484829118496),(237,1220640),(238,5152286701149666038394332898271368),(240,37480611406061045989883948),(242,16980385985),(243,860256252667011104),(245,1842020080779714564),(246,68726724976693),(247,12483674284),(252,1031446924644434117),(255,17614035677213385455411782785286946820),(258,1040424431178752087),(264,130303739035796),(279,67102983767830900373586054),(281,1040455773099253903),(288,32989308690452),(289,35738154803217),(293,14462711280079942778886),(301,106115355779217),(304,2515281263461055165612601259868192),(308,1652879341253935148),(312,55528558764037),(320,876630),(321,123709958054086),(328,139104932896984),(329,42207532655818064186526375102639046791),(331,2617507847),(338,436884902009708561),(340,9371909852130196578344),(341,126457663250599),(353,29140346839060),(358,84030527453283572114432018),(364,9408884439714115485872),(367,124258908332187),(368,35738154770449),(369,10847149439983603220503),(379,8301845550375819968545),(380,110621398517228527652814911),(381,106115557138606),(382,9445759892569551831056),(383,71335183677961894102368397),(385,122060220809414),(386,16980091054),(388,125908578574484),(391,140754468479149),(402,8302016732799110881332),(403,1126006022332702874),(404,12953575596),(405,7674732831760427630725),(410,8486515706431924699238),(413,17114325164),(414,140754602811564),(420,147),(426,572024229798355023),(430,810729855536627764),(432,463926292795170823),(433,1013402285940146216),(434,14026596439),(435,310784661662203910),(438,9445602264933327044641),(441,67623992074276),(442,80273342496835),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(455,1459221259950268420),(459,125358017388676),(467,9187307310003161587764),(468,12027736550504854511622),(473,126458200178887),(474,120409141018772),(475,126457663250566),(482,1576329145255452749),(483,141295700901952),(488,15053020595190753755202),(490,112709740839044),(492,56631157776391),(493,113809252466820),(495,6510190624),(496,120406322233476),(497,71335183677961894102401192),(498,1040435979876663446),(501,6241755206),(506,77379960255388947599196335),(508,1153060607324987597),(521,38387453479846891496267846),(523,8818507533770757832839),(524,6308945939),(533,77077212323189069018562710),(538,436900846203306001),(540,563003284902903825),(554,572025876515348512),(559,1035947775090065607),(570,307041169856085833995996643360),(571,3579060209102335770647),(581,14966907031),(595,123314344747334449559617602),(597,6510116881),(602,137453853434066),(606,139648111247486),(616,1044962122311000230),(617,56631425687559),(645,15101255888),(649,563003284097843253),(652,140750441750688),(657,15436906723),(659,314474553411810015116620505138),(661,14899929286),(682,7181492294),(685,140204444541154),(686,14094467093),(701,1121522215793655977),(703,584376917884746612275928268968),(704,14647106646730057334788),(707,15101255701),(708,1044962122512588998),(709,14905541226988472623148),(710,8302016732800855998516),(711,139103523110999),(712,91816603738182),(716,1639370194458083372),(724,9408884439714182652111),(725,562985690569449504),(726,9408884438062700404912),(730,1648378493358686254),(731,1648386740299874350),(738,563003284097703977),(740,32038674262801896899411984),(742,1144045712428351662),(744,17114833145),(748,1630276),(750,972895731106242695),(772,16711983297),(773,20771337619641134942900394858547036164),(775,1153027619828400273),(776,999917328870326340),(778,140754200232129),(792,1144052860663316666),(794,37782953708079925550268453),(795,140754200338657),(800,4612235513113438953532),(804,8560329674633686073476),(815,9482775003198496850098),(821,68916446482411162749247630),(823,140204712927439),(824,123709957996737),(826,140204444491992),(832,103364831617157),(835,21104029996757999467943174895263260718),(838,136904298922177),(841,1751936540138848260),(843,1769950938648330244),(844,140203706269883),(845,1787965337157812228),(847,1823994134176776196),(848,3318039),(849,1842008532686258180),(850,7748447747163028619411),(851,16779034843),(852,68726255132717),(853,3318031),(854,15101313239),(855,17181941941),(856,3252501),(857,14905446628855839596585),(858,3318037),(859,3350805),(860,432889683618571360500447750384354515550224),(861,3252503),(862,9297974246605583335548),(863,262470492037476332793191841836),(864,118210252128422),(865,3219739),(866,3350817),(867,3219749),(868,3252517),(870,11073355817),(871,67627347927078),(873,3252519),(875,3350823),(876,1769972931565568044),(877,1787960941393371154),(878,1783483730447679532),(879,19949416080169151068422148),(880,1819512527466643500),(881,1842030525603495980),(882,140203303690433),(884,1144020420103487504),(885,633902377621617324592161013894),(886,2662705),(887,3350833),(888,14352044320389790793794),(889,14499618272979467206722),(890,307041169708493862060008505410),(891,122609573044256),(892,6567788570246478528544),(893,53330676514864),(894,3350845),(895,3187007),(897,4649056922773817245740),(899,3350847),(900,4697792517),(902,2089179),(903,3318085),(906,32947139744644019507281964),(907,262472305868950137102397882384),(908,14942340130748496445506),(909,56631426015279),(910,1040437078246555688),(911,16711925975),(912,1751969531729395758),(913,104465551376519),(914,5838635015),(915,139103590686889),(916,139103724273809),(917,3318097),(918,16711983329),(920,3318111),(922,1013422626436186257),(924,80273342496875),(926,311992929976338370547801489474),(927,1580799754298769412),(928,756685010740740136),(929,1026900988382969956),(932,864771401797632064),(936,1134987379439861884),(938,127006345150599),(939,1143994578694602878),(942,963850593599782998),(943,1035908187637710950),(944,1008886589873487968),(950,139103723774005),(956,17114833121),(960,2072769),(961,140750441848992),(962,68726255394893),(963,463926291520200745),(964,810728206269186100),(965,69825901322327),(966,981897982156251301),(967,55528894136325),(968,56627600588807),(969,125351506649129),(970,17114603665),(971,140754200363177),(972,140754468692149),(976,68723436593188),(982,37936372719621),(988,9445872431973909471252),(994,123616465476733269268643844),(999,3173213815732541898756),(1005,35737148137508),(1010,454900949786730537),(1012,2150098844208105591415719610859524),(1014,2150098844208105591415721020260358),(1016,1117012568181407864),(1017,14430011413),(1018,9408875429213171417238),(1019,1044962122311188649),(1020,9408852910117267865652),(1022,1116972980930379896),(1024,16980361435),(1026,2048766033420227578026672261546020),(1031,441403896880578610),(1038,572025878461669447),(1044,572025877991931983),(1049,17114710241),(1056,17114652897),(1058,17114833127),(1062,56631157776466),(1063,463924093772251215),(1065,69827377741886),(1066,136903627669652),(1067,38387158331941711203450884),(1068,56631157776406),(1069,563003286044123168),(1070,1071984270166614182),(1071,1035926876180766772),(1072,1013432525396541492),(1074,945863677914292274),(1075,16846094484),(1076,140204444541144),(1077,139103254085696),(1078,846776246486589580),(1079,1157562001754161216),(1080,1135030814108885116),(1081,60480052568134),(1082,17114833089),(1083,1116981226327769152),(1084,262472306053458114634320543810),(1085,14430011424),(1086,1153061707843354796),(1087,140200081932438),(1088,140200082030742),(1089,1148519072196460567),(1091,119688268305298858082418720),(1092,14497276052),(1093,118780872923779589953077314),(1094,2576175536713659888926703575646268),(1095,2875675),(1096,14428971040),(1097,1135026966690889852),(1098,4665266200863350616088533407465538),(1099,1139547610426417249),(1100,140203773083820),(1102,103366442524819),(1103,125358352932996),(1104,77380587570814634992042148),(1105,6912925764),(1106,105015844151461),(1107,140754468577468),(1108,14647138180723541983236),(1109,55529699647529),(1110,1071984270166769833),(1111,58830785126470),(1113,9445602264933595480097),(1114,1157563659410440288),(1115,69825498669118),(1116,463918595811434566),(1117,101166211055667),(1118,1144045712428294318),(1119,102266461077649),(1120,454896551270359060),(1121,69827377725500),(1122,572025878327337013),(1123,9371954918370892693659),(1125,1017933926403367090),(1126,81917643235364),(1127,563000534983155732),(1128,45633759518740),(1129,572010484829143110),(1130,139104932921560),(1131,13540387581146570522690),(1132,274854729019115366590001463342),(1133,13221101638),(1134,140204444549336),(1135,125908578107525),(1137,15101075625),(1138,2150190453584585897409895756611588),(1139,139100905971886),(1140,123709958054038),(1141,113260906021007),(1142,130300517498940),(1143,77077212210567736413929542),(1144,17114579137),(1145,7748515315452566896805),(1146,136901345706132),(1147,454917442998018089),(1148,101167217688724),(1149,60480052510807),(1150,140754200363189),(1151,1148555359906676908),(1152,16711876777),(1153,572010485164728385),(1154,1044961022799618244),(1155,77380034150470326601253037),(1156,1153052362061512877),(1157,563017030409134125),(1158,1013422079700615318),(1159,140754200363223),(1160,562985691106377760),(1161,140204578291884),(1162,70126220951343371092639910),(1163,120411020517526),(1164,15101075640),(1165,140750441873584),(1166,2150158270771006118239077111218180),(1167,1237024),(1168,69827377856604),(1169,1769619),(1170,1153061707843354814),(1171,463926293466570784),(1172,75868175800576053846638739),(1173,6510092308),(1174,999894786331902102),(1175,38387896237737305700835372),(1176,10133700628),(1177,563017029805252677),(1178,140754200232117),(1179,1139528366354800704),(1180,103366442524836),(1181,8191286718314249896081),(1182,56631157776435),(1183,999917328869752855),(1184,103366643679372),(1185,999917328869752864),(1186,53332488495121),(1188,4538191810746502094868),(1189,5839044627),(1190,1318932),(1191,14610298737421724516418),(1192,12685058222),(1193,896320791397974151),(1194,141303955308668),(1195,9445881521098324664513),(1196,1139538264443338916),(1197,136901815607429),(1199,828761849185280148),(1200,1324114368291700742),(1201,136901815607460),(1202,6912925715),(1203,140754468692161),(1204,140203236565127),(1205,101167217918126),(1206,83019436843078),(1207,140204511707358),(1208,391858250309730311),(1209,1148555359906652350),(1210,140203706245310),(1211,14496727109),(1212,55528894357545),(1214,1121513967375269952),(1215,117661570228358),(1216,55528894308390),(1217,16779067539),(1219,1044961022799282309),(1220,572010485164728352),(1221,3557031941),(1222,1067421839351357493),(1223,12617777299),(1224,572010484829044787),(1225,7674638263316085088398),(1226,7010591492808464834580),(1227,7674624745369370738828),(1228,102266461061265),(1229,140754200363233),(1230,53332622442513),(1231,97866602414227),(1232,562979093835259945),(1234,20771337609743961784390301584445521964),(1235,118761685811348),(1236,60480052543575),(1237,1153052362061488304),(1238,136904768676024),(1239,495452589698629654),(1240,1121522216464916676),(1241,56631627087879),(1242,139101174431904),(1243,936844940499099784),(1244,139104932864184),(1245,1121523316177813670),(1246,1013430327178879174),(1247,139103590686901),(1248,68726724984891),(1249,12953559214),(1250,1842028325439307782),(1251,15101255861),(1253,314470321470415540720478142508),(1254,56631157776422),(1255,1071984270167023791),(1256,8191327264453851922564),(1257,1153027620096901280),(1258,60480052568151),(1259,1121523316177961144),(1260,15101255828),(1261,1071953480082833553),(1262,1040435979876712623),(1263,1126004373065261234),(1264,103366643679380),(1265,1153060609606852796),(1267,56630687973398),(1268,1044962122310688903),(1270,1153061708313157822),(1271,77380661366797577248817318),(1272,1153061709118496990),(1273,127008962560166),(1274,1040432680938946695),(1275,1130533264211607716),(1276,999893686014886033),(1277,1031425481885761669),(1278,1076430138319315031),(1279,101167217893526),(1280,9335183005970720981142),(1281,1153052360450637933),(1282,60480052568102),(1283,9408852906269715611798),(1284,141302344679488),(1285,616564265785070670788873166935),(1286,8301827554674377588872),(1287,846767450393575557),(1288,56631627399206),(1289,56631627538470),(1290,29140413874181),(1291,140203706032305),(1294,139101174472878),(1295,7121271972646771007575),(1296,69827377872958),(1297,454899300049461268),(1298,141304223498304),(1299,140754602934444),(1300,136903627415685),(1301,53330676531248),(1302,140203236540585),(1303,14905446628856040955950),(1304,14094467205),(1305,846777897163571333),(1306,12349513760),(1307,140199880671404),(1308,106115489759372),(1309,16980336855),(1310,968371786755506323),(1311,14429888659),(1312,1026926828717899792),(1313,14899929168),(1314,3173137230899041058820),(1315,1148548762098712766),(1316,69826370846779),(1317,106115490029732),(1318,77078171589914098054824056),(1319,56631627227183),(1320,14094467253),(1321,12819243177),(1322,10805051408),(1323,14430011573),(1324,14497235125),(1325,1117015317564457080),(1326,981897982156210240),(1328,9335083949321390432416),(1329,105561505751093),(1331,8560149538896472227973),(1332,9408843898519966613556),(1333,666584427736465478),(1334,1243022085933121540),(1335,571992890025566240),(1337,16912310332),(1338,32947139582506186584784942),(1339,14497234965),(1340,1139528365549494324),(1341,1026936176379338912),(1342,8389484636),(1343,68725651243067),(1344,1117010915222388856),(1345,69827176046639),(1346,69825297129531),(1347,103366241058964),(1348,69825095983126),(1349,140754603188446),(1350,17114833118),(1351,140200686092464),(1352,262470492369526738817313406980),(1353,59380540940324),(1354,136904701649112),(1355,127558852821167),(1356,1842007436194955310),(1357,9445877007603427811493),(1358,40201469434599987162398742),(1359,11073298470),(1360,6510207046),(1361,572024229395554336),(1362,32038895664264827462058000),(1363,75264081897717705106325636),(1364,1581237),(1365,2435204416456364179460),(1366,140204713033950),(1367,1139538264174731440),(1368,67),(1369,7181475876),(1370,51133398310982),(1371,140204712902837),(1372,32947139726638968994381890),(1373,1135025313731870844),(1374,32038858743756181790359570),(1375,8523702366),(1376,68725651284027),(1377,932341890627543180),(1378,127008023109777),(1379,56631426277455),(1380,140754603188439),(1381,56631627014151),(1382,14430011540),(1383,9445881511203122577584),(1384,59380540940356),(1385,14429618245),(1386,140204712960188),(1388,138001461198887),(1389,2150170653798176453410861072367660),(1390,563017030409003053),(1391,1842008535035191302),(1392,96114288681857373589422126),(1393,131398552535127),(1394,11207516196),(1395,269902968788186869195566759980),(1396,68726725025851),(1397,33551602663459632861003820),(1398,140204712566957),(1399,981902380337037398),(1400,9408843900169905340502),(1401,1035951624051941510),(1402,1026924081281564832),(1403,122060220711062),(1404,37480611536681379444654146),(1405,21103644601263457654040081686669410348),(1406,139104060031148),(1407,8781690634858913194150),(1408,6778568709),(1409,56631627382820),(1410,563017029805285453),(1411,999917328870719520),(1412,1153027620231151761),(1413,2150185509079053746882775724736516),(1414,7423673906959867135798915797467206),(1415,7674638256168252850309),(1417,9445872502352050094257),(1418,126457864577158),(1419,1153060609606516909),(1420,1139530015958220945),(1421,9445872506201884303521),(1422,1026940575633997972),(1423,1148554809681100897),(1424,77380661366798129219485894),(1425,1148554259388268664),(1426,122408425186410819356295234),(1427,119688342092277903713206338),(1428,980486898419940577872737484862),(1429,53332622827552),(1430,35737282355238),(1431,16711868564),(1432,1004420928095387712),(1433,140202162454706),(1434,9408965499558397796542),(1435,12953534641),(1436,32040297616812779986280454),(1437,999917328869679127),(1438,7674633752568625479820),(1439,109413554888838),(1440,68726725288027),(1441,441397847553171506),(1442,8523395679932774531204),(1443,69827377872990),(1444,923341288442593425),(1445,140754603188429),(1446,936844940499099788),(1447,1026922432013565992),(1448,127005942497455),(1449,51682885623830),(1450,6493974569610130817159),(1451,463926291318824992),(1452,68726255534157),(1453,1044962122311188615),(1454,130307430326404),(1455,463924644199129120),(1456,2990405),(1457,860256254814593077),(1458,981900731069595794),(1459,1148538315999994054),(1460,563017030878896181),(1461,1144052860663316671),(1462,6510329873),(1463,104465952989207),(1464,139105000063201),(1465,140754468946149),(1466,140202833797270),(1467,5436448838),(1468,140203236270257),(1469,139104932790456),(1470,140202162405542),(1471,131404995559591),(1472,44733465433045161371410436),(1473,7010550965915685666961),(1474,8486475169637499846790),(1475,14942159966419349028870),(1476,68725986926624),(1477,68915560935102388437680260),(1478,7674638263316085088392),(1479,14698446996),(1480,8214690355266556165292224770646037),(1481,1044961022799421613),(1482,140754200355000),(1483,129757876101284),(1484,1121526065091354820),(1485,92369111253032),(1486,118761685827734),(1487,7010591508204513697879),(1488,1121523316177813639),(1489,21104030009139818081447655068085469228),(1490,1121527164602982497),(1491,1153058409308528824),(1492,262471701406067351385574752260),(1493,118761685827719),(1494,563003285842878496),(1495,14026326084),(1497,1153061707239112879),(1498,140754468946113),(1500,118210453455014),(1501,8301967182757513920662),(1502,69825498636355),(1503,1153061707440578750),(1504,55529833930793),(1505,999917326320271505),(1506,140754468831425),(1507,454896551270432809),(1508,140754602811582),(1509,972895731106570390),(1511,32038895664264827327799312),(1512,123153825849411),(1514,131398552535110),(1515,140754200355032),(1516,1153058409308528856),(1517,8449626707038511038612),(1518,140754200338648),(1519,9408852906269715611783),(1520,999917878962176135),(1521,136904097587335),(1522,999917328870719623),(1523,136904768757975),(1524,55531914207237),(1525,1153045214162165920),(1526,140752589668568),(1527,1153060609539743912),(1528,139104127328388),(1529,8191286718314249896071),(1530,1130525566757953671),(1531,1148541613997826208),(1532,14497234976),(1533,9445881507353825304784),(1534,14496727187),(1535,1153061706366836926),(1536,563009333156831302),(1537,999919528296767623),(1539,562985691106394148),(1540,923334691372802184),(1541,8264943077023875334207),(1542,8302021240249378291847),(1543,1117020816129425449),(1544,69521425955105635693084806),(1545,67625804152854),(1546,139099899068561),(1547,125907236135081),(1548,139103590686908),(1549,292763115857379348),(1550,14499438108649581494276),(1553,16711950520),(1554,1148543264271990884),(1555,17614319710183555543598510614759227398),(1556,869295895099048086),(1557,98967322140813),(1558,1044961022799356068),(1559,140199679279254),(1561,26391030702085),(1562,140199880695953),(1563,572013784035155990),(1564,32039855025575894637199399),(1565,1148545463832068262),(1566,887308094182588581),(1567,8707903660211597377704),(1568,981897982155816976),(1569,10847149441632870662150),(1570,127008962560169),(1571,16711590052),(1572,16980476097),(1573,1153061709319880876),(1575,2150175605558518084890695901233196),(1576,563017029805056045),(1577,563000534513369133),(1578,1153045214162182304),(1579,130298906689572),(1580,101166815191190),(1581,136904768684201),(1582,1121522765952377038),(1583,6510092310),(1584,105015844151468),(1586,1153045214564819104),(1587,123709488251076),(1589,59928753053766),(1590,262470492332655769768214151186),(1591,140204444549304),(1593,572025879535558743),(1594,1801492083522560018),(1595,9187519004480455909527),(1596,1630405),(1597,563017029805154349),(1598,8560329705974331154566),(1601,16845930644),(1602,972833048876195881),(1604,69826371084375),(1605,2576128491667288936085707345477676),(1606,140204712927454),(1607,15235317908),(1608,53332622811168),(1609,756686660008181800),(1610,136904567357609),(1611,16980582569),(1612,7181320242),(1613,262463237744553761983627837444),(1615,8412679160296561352741),(1616,1071984268623061157),(1617,2028404386586195586886435954900998),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,454892702778335252),(1621,30830043555058150755319812),(1623,140754468831411),(1624,32040076413534073967444034),(1625,69824827506767),(1628,119687567288493311217205314),(1629,906210496653136089734894305340),(1631,1022421581635739802),(1632,292763115857453076),(1633,1071983720075411495),(1634,1121523315170943126),(1635,140203236565158),(1636,55528894365737),(1637,1071984270166999175),(1638,1040453574143393927),(1639,123315119627687931564097602),(1640,17114833085),(1642,59926403948580),(1643,7305658333200229924999),(1644,69825297096763),(1645,140203236565190),(1646,9187519006127710158983),(1647,15101255876),(1648,15101255813),(1649,71335072983970160288530573),(1650,8560329672983143260247),(1651,589329282504707858800415850583),(1653,572013783833829438),(1654,1153061709118496958),(1655,139104060448956),(1656,1639370194458026028),(1659,5839028231),(1660,55531914371117),(1662,2150190453584401461496005454520324),(1664,1139548710005153988),(1666,74960485221613660066332822),(1667,562985691106279444),(1671,129757876101316),(1673,123708011618464),(1674,1013416031379955872),(1676,104465954029703),(1677,549493036112060435),(1678,69827377356839),(1679,68726724984883),(1682,139103322226833),(1685,1035947774888738918),(1686,981897982156111924),(1687,125909249401001),(1688,981897982156013608),(1689,563000534983155748),(1690,13503584172140067930182),(1691,311992929976338372197068931138),(1693,11678351515),(1695,125906699329705),(1696,1564844),(1699,131398552559686),(1700,1040435979876712583),(1701,9445881513400602067119),(1702,9445881521098727366875),(1707,6308945987),(1710,123155436830816),(1711,9261310487120478986302),(1712,35737148104736),(1714,6241755204),(1715,490925348289396781),(1716,1153045214564835488),(1717,1139534415682724000),(1718,572024227247915055),(1720,9445602264933595562144),(1722,136349576364152),(1723,274855635860936928313903366196),(1725,140754200354985),(1726,1139534415279685777),(1727,1117016417612955768),(1728,139103322103968),(1729,136900741767318),(1730,1116971880478941217),(1733,139100838846637),(1734,2150175607069896720337864199553028),(1735,35736879661073),(1736,140204712984807),(1738,8264956578477043122272),(1740,614085362469514625425823940728),(1741,4362256401),(1742,140204511453359),(1743,9150233644883486933057),(1744,896317492863058052),(1745,138548599619708),(1746,97868280283286),(1748,120407261872268),(1750,571992889958408224),(1752,722987208486467894123423760388),(1755,140754468479150),(1756,125908712800453),(1757,87970863480893),(1758,8560329705972452130982),(1759,1044962118687047830),(1760,37480611406062145702838309),(1761,6510133265),(1762,792713258540826760),(1763,122106193731489567527477280),(1764,136904834859108),(1766,6509723665),(1767,1076464776895651990),(1768,140204713025767),(1769,102266125279367),(1771,1153045214363582624),(1773,8781695141208057848015),(1775,29139474219027),(1776,633896635297792662644333117608),(1777,71335183677961894102442152),(1778,2576168108166656024956687278940204),(1779,77380034150447230279761988),(1780,1139548710005170348),(1781,999893686014886030),(1782,140752589619408),(1783,8191250689517230932103),(1784,127005942448278),(1785,4362240017),(1786,9408843893572164190248),(1788,2150158270771006118239079124811820),(1789,127005539819670),(1792,1062963875027648657),(1795,17181941934),(1797,138001461330070),(1798,999919526551486614),(1799,238718270792957957),(1802,140752589668560),(1803,9445746397715132317841),(1804,9445849982155896750200),(1806,124807321944214),(1807,882786900624064644),(1809,124809201172684),(1810,140754468757692),(1813,139104932921569),(1814,1153060605781328032),(1815,8560329674632410701911),(1816,2150185501824687082370019671310342),(1818,122106193731489567527501856),(1819,1153060608130351292),(1825,1747451636101980164),(1826,10847144911643017789445),(1827,1237012),(1828,8301967182756507205777),(1830,140754468790439),(1831,896320791800758407),(1832,53330676531260),(1833,116011228922022),(1836,1318934),(1838,5838733319),(1839,1035907085978312785),(1844,8302016732800855900200),(1847,140754602811585),(1848,137454054760658),(1849,16980386011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c1dcc67d17dd 0xe9c16087c90883 0x11962248b4c874f 0x2d1406d80d513a1) (w 0x140e24c87ba8963 0x1f24148850f874e 0x14be0ed8b2e8523 0xe9c3dd85338266)) (q (w 0xe9c15f87b4874f 0xe9e3e4850f16f6 0x1e22287c43f0b19 0x43c67080df01ae) (w 0x6a42c7849d0f76 0x14943e483a70f7a 0x1e6c2be8e2a821f 0xe9c3de87c9021e))) (q (q (w 0x43c14887be821f 0x10bc42f83c0821f 0x177c12885cc8523 0x14e61d88baa874f) (w 0xdba29dc9ed004d 0x13c4478458d9386 0x171e2d78b468b37 0x1f1a1d3c3a70bd1)) (q (w 0x3c469645cd857e 0x274c12889c28bbf 0x18a6345891b0276 0x1f2a2e6c5cd0f8e) (w 0x13c43e546458b36 0x94450e8b128ca7 0x123c25786048d2b 0x115c23580ad015e)))) (q (q (q (w 0x167c68740af8a42 0x168447944af9b72 0x15ac2908d0f0a86 0x2d9c60183b68d3b) (w 0x37409d81248e5f 0x336c4b4897e8e6f 0x20f603d81228ec7 0x123624c84570919)) (q (w 0xb9434048518836 0x221653489f090c7 0x192e32685cf0c95 0x226e27484ef1a59) (w 0x100a34ac6850d29 0x5443da48b180e6 0x16fc2768aac9193 0xbe617c865a91c3))) (q (q (w 0x10c432b84110775 0x143c28844118992 0x251e09c8bc291e7 0x257626484310a01) (w 0x4cc0c18d610a6d 0x35dc5a345378f6a 0x214c46182cb0c76 0x2a4636497b8c36)) (q (w 0x4cc4bd40a98952 0x9ec06b82b092f7 0xd76062835c930b 0x2f8c0a680ad0701) (w 0x3dc51e448d891a 0x268e06e848e81ef 0x14124e4c71b0cb1 0xbc4191497b92f6))))) (q (q (q (q (w 0x2d1c1118cd90d7e 0x1c64382861b0cb6 0x4e4025809a8e0b 0x1d9c444835d1756) (w 0xe1c1fb83ff0956 0x274622b87bd08d2 0x37cc3b383250a15 0x22241eb89d1016a)) (q (w 0x274e3478bea864b 0x274419287b50292 0xeb425a8d2c864b 0x226c06d849317ea) (w 0xc94444845706ba 0x115c49f80e4864b 0x2c3c5a688be8927 0xeb43c4888980ce))) (q (q (w 0x48c24a80ed01de 0x4e422b80811c8e 0x4e47238122917f 0x7bc0368da88247) (w 0x48c03d807f06ba 0x34b407884b50c5e 0x10bc22b8139117e 0x1ef4249843b0ece)) (q (w 0x39a091c325092e 0x122418144938262 0x177a45fc32508ae 0x177e09481250102) (w 0x1ed40368dbb1ca1 0x177c18e832f128e 0x2d445f84930ece 0x48c19284970f7a)))) (q (q (q (w 0x1ef424987670272 0xd9a49fc325092e 0x10ec25583c10082 0x10c418e8b2893a3) (w 0xf0435881390bbe 0x1edc00080410176 0x18422efc0a50f86 0x27443b385df06ce)) (q (w 0x22fc49f80e107be 0x1ef422b87b70246 0x272091c325092e 0xe4c56645df8892) (w 0x4e408280ed0f12 0x48c1d8835d00de 0x4e4224809a8c23 0xf4c30883b70096))) (q (q (w 0x48e295812300de 0x3a405a8ad30955 0x1d9c45fc1310c23 0xc9424b87bd0246) (w 0x22dc42986f48247 0x27465a689c2927f 0x4fc1ae806f0226 0x27ae03d809c93cb)) (q (w 0x4fc03789e593ca 0xbc437a49ed84ce 0x151c0db853e8deb 0x14da0dbc5791b72) (w 0x168c0db87bf1122 0x1acc3cd81bd0f92 0x2bec37a835903ee 0x13fc27784e90e32)))))) (q (q (q (q (q (w 0x24fc190831d150a 0x121c44d83e70862 0x125c3de8123097e 0x1ed43db87c3064a) (w 0x2d3458c8402836f 0x1f2409c806f0b46 0x27b40db4487896e 0x12fc5b68767090e)) (q (w 0x1ef421781231136 0x1f220dbc325092e 0x14144bd81331192 0x125c3de87c3036e) (w 0x48c44d84bf064a 0x112413389e4836f 0x270c4a0448780de 0x1ed212dc24f04b6))) (q (q (w 0x141c0968133090e 0x2db43b3889b036e 0x125c3de8123097e 0x6de3228123864a) (w 0x2492192c3951599 0x167c20144878cf2 0x48c32945379b72 0x194e3368b4a8c8b)) (q (w 0x1f2c24b867711e5 0x76a37ac6450246 0x1bd43de889b8266 0x23260db87b507ae) (w 0xe1c0738b3b077d 0x4cc46488f3959a 0xf5c22b86f50f7a 0x23260db87b50c8a)))) (q (q (q (w 0x1f2c1d6870d1a59 0x115c5f288c90246 0x115c47949258c8a 0x19140db87b50266) (w 0x6de3de892506ba 0x2bca1aec89911fd 0x19dc5f0862b110a 0x115c0db84970dea)) (q (w 0x191446481230f96 0x12162428668836f 0x191652789b31935 0x22e237ac0b91839) (w 0x8046304885880e 0x55c0d942d585aa 0x24bc3a9823f0d2e 0xefc67b839b05f2))) (q (q (w 0x159c24582b482af 0x122e2b9819b10ba 0x3bc15a88eb0241 0x338c201469784f2) (w 0x33c45b080b09133 0x22e601281fb0a5a 0x9a244ac5491129 0x214c17c8cd90446)) (q (w 0x9a630d84cb1912 0x120c23e85f105c5 0x224e26c889285c7 0x10864bf84211669) (w 0x1ae1c9806b0805 0x1064464c4fb01cd 0x5843ff48f3819a 0x118623088ca924b))))) (q (q (q (q (w 0x9cc14d82a70d49 0x273c11882b48d4b 0x35c4bf48cb8342 0x15942b182b50846) (w 0x116c30282dd002e 0x1a9249fc52104e6 0xb7c16d893f0182 0x9cc290845b0c0a)) (q (w 0x6845c981ee8d4b 0x30b249fc6a50a42 0x232c15881ef052a 0x24fc3528273015a) (w 0x83c14f40ad8a42 0x2b46de81790a82 0x9cc29086a5127e 0x36e44828018815b))) (q (q (w 0xad416e860508b2 0x9cc2af897f00a6 0x148454b8b9303de 0x6bc3a042dd8b76) (w 0x6940c3815302f6 0x150c4c3837e8d4b 0x232c62286a49197 0x2b416e8565034a)) (q (w 0x5ec46542dd8a42 0x158c2b081a50702 0xb7616e80ad0a42 0x1d041c08ae513e5) (w 0x232c0a9817302f6 0x2d6a056c521015a 0xb74056817b8762 0x253428b40ad8a42)))) (q (q (q (w 0x15ac05642dd885e 0x5e418a829e815b 0xbec0bc8a4a8d4b 0x36e429f48cb8652) (w 0xffc1fd8898920b 0x341415a43fb8802 0x105425188d88803 0xd4432d86590436)) (q (w 0x2da41f9863314e6 0x226617788c30c36 0x1afa452c2791149 0xd4c321821907da) (w 0x190e01e8ac106b2 0x235a49fc2cb14e9 0x230c31e8cbb07e6 0x186c31f84a30c36))) (q (q (w 0x235e5108853082a 0x141428384b7189d 0x2f5433449419922 0x31aa4a6c6190bd6) (w 0x273e1f5892107da 0x1afc4f2c40b0781 0x322c5a3847d08a2 0x214c1118b4693db)) (q (w 0x286e33c8e6e9433 0x3da356c4df0d59 0x50472440f784fa 0x255e315895684fb) (w 0x30322c4c56b0b11 0xcb44654a3d88ba 0x21c60f288709197 0x10aa527c6851b6d))))))) (q (q (q (q (q (q (w 0xcbc39b442b89e6 0x214620e88508e6f 0x2baa49fc583127d 0x4e44fc4a5f8b0a) (w 0x96e0a2825a93f3 0x377a454cd571151 0x1a147164a65816e 0x221e53e888694d3)) (q (w 0x190a382cabf0e09 0x81c086464394fa 0x336a103cc2b0146 0x3d41934a718732) (w 0x385207ac62f1386 0x18ac6a6432789b2 0xbc41214a758cee 0x1b7c64c83d0955b))) (q (q (w 0x2b5e06780cd03d6 0x17e448982250ac5 0x2bce21f842c95d7 0x1d6c1e884cb05f1) (w 0x128c31f4b11999e 0x169c2014b138c3a 0x127433a4b1980ea 0x2ca603681088ceb)) (q (w 0x145259ac57717cd 0x112c59e4b3b89be 0x2d1626f8d24967b 0x127462a83350a29) (w 0x202c0b088350cfe 0xcd42868bec866b 0x20d424e867f07f2 0x19fc6f6880b02c2)))) (q (q (q (w 0x202c0b08835093a 0xfe626d8192866b 0x28ec2228d6b1a55 0x137c3418517066a) (w 0x207219ac335027a 0xe2c38c440f881e 0x11fc42b875908a2 0x2d1a1c5c37705f2)) (q (w 0x7ba205c40b0812 0x37c15a450d9a5e 0x180413c850c8cff 0x20760b087b08a1b) (w 0x2d2e10e82230ab1 0x2d6e1e080b1077d 0x16bc2ab8ad912dd 0x13dc45a879695b3))) (q (q (w 0x1e5e3d8857d0f62 0x147c238838711ed 0x2a5449a88370f92 0x12743cb84f7116a) (w 0x18523cbc0b5105a 0x224a30ac7df10de 0x146c28a8c55088e 0x3a46f9812d0efa)) (q (w 0x1e5c27b849d0c2a 0x23e230ac4f7116a 0x22d45ee47978576 0x185627b849d0c2a) (w 0x215a437c1310ef9 0x66c48a489390b2 0x24565a8895091ef 0x14ee33985b90a75))))) (q (q (q (q (w 0x24d631584eb0cc9 0x2b3a5b0c2bb0c2d 0x13a41814acf8cf2 0x9cc1584b6788ba) (w 0x12165bf848496f7 0x6f2508ca110f7d 0x28625bfc59719f2 0xcdc2434b93898e)) (q (w 0x2c362f88b0c9763 0xfc431d861912dd 0x1bcc25c84370776 0x12fc3db87c30ea6) (w 0x131c3e584c1098a 0xb1c6978a1087e3 0x19cc33c8881030e 0x17e42fe89131c16))) (q (q (w 0x12fc1a1896f0cce 0x8541cf84c70f96 0x1e6a508c9e70196 0x62c3df82b50a1a) (w 0x16bc2ac89d5030e 0x28461cf82151422 0x14343328679058d 0x1efc15a887f1c16)) (q (w 0x17042ac89d5030e 0x32c25f86070b5e 0x1f2c1cf834313ce 0x16447054bb7898e) (w 0x2edc1f8896f0b6e 0x279c06583431422 0xe7c2398a790f92 0x131c3e584c5097e)))) (q (q (q (w 0x2c34445875287e3 0x131c26284c107e2 0xfc61cf87b70f86 0x16dc07484ff12f5) (w 0x2ea41df87590046 0x221421b821f0e32 0x17c422883c10aa6 0x1f0c1f8884d139a)) (q (w 0x29e43e4839f0f6e 0x1c1444643f188e6 0x1edc3e189cf0b62 0x11442398a790f92) (w 0x16462f8839f0aa6 0x1bcc445cb770781 0x2794508c5b70ea6 0x11443db87c30b22))) (q (q (w 0xe7c2ab8553043e 0x1fe428a45918be2 0x11fa3fcc67717d6 0x17b430e861f15ae) (w 0x18765f588608bdb 0x281c3fc80cb1cb1 0x48c22b84970f96 0x16e44ea87c08ff3)) (q (w 0x1fe43dd88330b5e 0x2392430c7cb1067 0x25945098b0116fe 0x1f0c3e0885f0a3e) (w 0x7ac53649e58f6e 0x273c4a58b110d6e 0x2c2a503c7b70f86 0x1a8c58883c90f0a)))))) (q (q (q (q (q (w 0xe243c283c294db 0x29c65885268f0b 0x106422980e50996 0xe841c68a6d03d6) (w 0x2c4430d83c10786 0x165c17a40a78f0a 0x1c5c49088c3025e 0x39c42b84cb1962)) (q (w 0x1e1458886fd03d6 0x1b8a17ac7b70f86 0xbd41388a8315ba 0x27942a48b11014e) (w 0x1edc3e188610c36 0x1fe43dd878509ee 0x1d9c3ca87ca85eb 0xf04219840b0a4f))) (q (q (w 0x1fe43dd82f50736 0x1bf61cd8aa085eb 0x2aac5d884bf0831 0x39c07281330f6a) (w 0x14a44b047f98f6e 0x17b436a85f71682 0x1f0c34f86df1752 0x1bf43c283f10f6e)) (q (w 0x6ba2f6c2f50f7a 0x2fa40af851d1986 0x11ec23c85ec8dab 0xe8436a87f9019a) (w 0xfc43e085b90732 0x1ef217ac2f50f7a 0x10c4219840b0a4e 0x1f0c23e8451129e)))) (q (q (q (w 0x11cc53c87c90f6e 0x1ef426588608867 0x10cc2048cb9129e 0xe241e087b70f86) (w 0x2ec3924433877e 0x2c0421986b10d36 0x11c2219c7b71296 0x97c4cc45278726)) (q (w 0x1a2409e861c8bdb 0x1a2424e8bed093a 0x4cc0ed84708c3b 0x181c2e687b5070e) (w 0x214a0edc61d0f7a 0x12dc55187190b16 0x216c3db87c31206 0x4cc30d890b098e))) (q (q (w 0x17343da861d0f7a 0x1eec36fc10f0c0e 0x217c1df47f9836e 0x76c3fc87cb10d2) (w 0x1afa0edc1b70f76 0x4cc28384370b8a 0x1fe64698451098e 0x4cc6d687b70f86)) (q (w 0x1f041aa8853063e 0x131c5a385af174a 0x23743e5861b0f76 0x1e6c0ed87bf0aee) (w 0x181c2e687b51202 0x18743de810f036e 0x2d1c2d78ba510be 0x15dc46e87cb098e))))) (q (q (q (q (w 0x1ef408781db0f7e 0x76e0db87bb0c3a 0x282a42dc42f1211 0x1eec2ad87cb0ae2) (w 0x6dc30e87bd021e 0xcec42d850690c3 0x2c7c2dc853b097e 0x4cc36f87cb0ce6)) (q (w 0x17343da861d0f7a 0x1eec2b887bf0c0e 0x1b7e4308521036e 0xe3454884c50a09) (w 0x1f0c08d88a30712 0x18743de81330f6e 0x46e30385cd0f6a 0x259442dce5d0d45))) (q (q (w 0x181c2e687b50266 0x1edc3e184b907a2 0x18743de811b096e 0x2caa08dcb01021e) (w 0x217c08d8861898a 0x1ef409981b70f76 0x181c2e687b50c3a 0x46e36f87c10f7e)) (q (w 0x198a368c6d105c5 0x26c42fc851d15c6 0x2f2449a8db91a5a 0x1fe2434c6730686) (w 0x141c2188ceb063e 0x1edc3e1879b1b5a 0x17343da8133021e 0x18743de84c70c0e)))) (q (q (q (w 0x6641a48788821f 0x143460b82b1072a 0x25b41608c591b06 0x43c30e87bd098e) (w 0x1f0442f88690f96 0x76c281811b0dbe 0x46e0c181bc821f 0x32444d284b70e0a)) (q (w 0x2e4c55188530a0a 0x131c30d813308aa 0x131c30d82f883b7 0x1f0c55187190eb2) (w 0x12dc30d85490f6e 0x140e0da87c90972 0x173638c875905f1 0x140e26385030a09))) (q (q (w 0x186c490893f0c7d 0x13fc20783c08c3b 0x131c5c988530c3a 0x1f0c3db81db0a06) (w 0x12e446c81b50f92 0x2e4c429861d096e 0x1f0c26381db18e6 0x6d43e485490f6e)) (q (w 0x217415a45038f96 0x103c20583c08dbf 0x21a60da87c90ff3 0x1c641f386a71a59) (w 0x12fc47187b50b16 0x2d1c644865903e2 0x13442d785bb03de 0x17f4300827910ba)))))))) (q (q (q (q (q (q (q (w 0x21a430d87b70f86 0x6d43e4819b0ae6 0xc743aa8c7c91bb 0x11cc2b185af0cb2) (w 0x14d249fc19b0ae6 0x7c31d816507de 0x34c3c486c90b2a 0xad43aa86dd1916)) (q (w 0x1f0c18e831f0642 0x59630d890b0f6e 0x21a42a4801f140d 0x329a29ac1b50f92) (w 0x1f0c01d89cf1602 0x1efc0da87c90f6e 0x14d43c449618732 0xe644a589610692))) (q (q (w 0x59432c85af115a 0x15cc0d4893f0a3a 0x24bc26588dd0336 0x1ed443487bf1216) (w 0x6d43e4861b0a92 0x594290893e82cb 0x23740da87c90c36 0x1284287416591c6)) (q (w 0x164c1f985e511b2 0xb2c4e08b371186 0x16bc38383230592 0xbe450c8b470eb6) (w 0xd1c30d87b70f86 0xe1c34e45358d1e 0x29c1e184590f7e 0x1edc3e1842f0a1e)))) (q (q (q (w 0x6d43e487bd0a92 0x12fc29a8852814f 0x1a3c0a180a70a2e 0x6d43e487bd0a92) (w 0xe2c0658df08a6b 0x1064497815703e2 0x1c2403241578a92 0x3a472e80e708f6)) (q (w 0x1b44cb438b8f6e 0x36403d8df10d3b 0x237655c81bc915b 0x1e2443188e39186) (w 0xe2c0978767115a 0x55c265813d0692 0x186c3db87c3014e 0xb1c0da87c90f36))) (q (q (w 0x21a40b285350f6a 0x1f2c281810f0f7a 0x29c09187ba814f 0x231c09040a78f96) (w 0x230c66c8a5e82af 0x12e42cc416592ba 0x1d3c1a588c3037a 0x214c5c986e31282)) (q (w 0x19a21c5c4c7150a 0x16e42fc83430916 0x3a2245c0a7145a 0x1ef409988f31556) (w 0xe8436a8ac11066 0x1edc219839905ea 0x1f1c53c87c90b72 0x1e6c05387bb021e))))) (q (q (q (q (w 0x22cc07442f58916 0x10643db8aab1386 0xe842b481a10daa 0x12fc2fc84330732) (w 0x19e450b84870cc6 0x29c2dc82f50f6a 0x1f1c3dd848b0f36 0x15ac37242f5821e)) (q (w 0x168465085408867 0x684210841b1226 0x25a42b58cdb0ec6 0x1efc0538521198e) (w 0xbd605385b905ea 0x122e24a855f0cd1 0x29c1a181b705e9 0x322c6588c7a814f))) (q (q (w 0x1334190885f139e 0x6ec5a38c890cb2 0x186c3dd87b70f86 0x1f1c0918a790f92) (w 0xbd605384f7021e 0x1f1c281c5911099 0x1a1c4464535821e 0x217c4e785350996)) (q (w 0x1f2427b87b70f86 0x1eec08787c714f2 0x1f042d885b30246 0x76a17ac2f5014e) (w 0x1f243dd87c30f6e 0x43c3e3812314f2 0x48c17a87bc8247 0x76e27c83ba8247)))) (q (q (q (w 0x1eea17ac6430a11 0x43c3e381b707e2 0x1ef41ddc0a70f82 0x34dc44283c087e3) (w 0x13dc09187b70f86 0x1eec1cf83eb07e2 0x14d605387c1036e 0xbde1f8812305ed)) (q (w 0xe6442f82830f75 0x85c10d85588abf 0x147c5638d348ad3 0x714204873c8b23) (w 0x16443a785990782 0x2b0401e86e30eb6 0x1f0c3718745078a 0xf456084f70f6e))) (q (q (w 0x2d2c2b48356878b 0x1f2417b83c50813 0x157c29a87c1191a 0x48c3e583f1097e) (w 0x2b644d442f7814e 0x21642f880cb0686 0x29c3e0839f109a 0x1eec17b81230f96)) (q (w 0x48c3e584e5036e 0x2c14280412387e2 0x17f424241b78972 0x145c25f850285ef) (w 0x1a3c3e081430522 0x48c3da83bb0f7a 0x29e08787c7014e 0x143c22e84b30969)))))) (q (q (q (q (q (w 0x137c06e81250a2e 0x1ed43de868f065e 0xeec05387bb0246 0x1ef409187b50292) (w 0x286c3b140a78776 0x48e25b88d8821f 0x70a148cb8d03dd 0x13846b441c3884a)) (q (w 0xbee17d80a68777 0x29a1e2cc831769 0xfbc499430b8616 0x135c2708aee87e3) (w 0x30606086bc890b 0x2d320d5c1ab1555 0x1fc09c812701fa 0x116416b80b28967))) (q (q (w 0x1ec0ea81ef0e86 0xb5e090808100fe 0x12d61a480d90e85 0x1b4033810105ae) (w 0xb5e03780fd0272 0x135e26c84e303a9 0x138627784e903a9 0xb5e0368d4105ad)) (q (w 0x15c04bc0970859 0x4a41d682290462 0x1d0c07880db0032 0x19c09c898f020e) (w 0x1bc270807f05ae 0x140e03384b489c3 0x27a04bc04b012d 0x89c04b80570836)))) (q (q (q (w 0x140c09482290462 0x41c3a180f10032 0x19c0378139131e 0xa4a04bc07f05ae) (w 0x19c09c8227096a 0x25402489da844f 0x254113809e812b 0x135c61284e100fe)) (q (w 0xed40ea841d084e 0x25c037813905ae 0x2541a48742812b 0x12d4090409580ce) (w 0x7bc0778d41012f 0x204033806d012a 0x4e416b83b503aa 0x4e404b409580de))) (q (q (w 0x2fc3a1807b01f6 0x1b46a08067012a 0x3f45c189c2812b 0xccc4e140978272) (w 0x11242d1840283ab 0x8c62768a4c844f 0x1e1a149c4af14b9 0x174c6f142d7870e)) (q (w 0x109e1758a7e883b 0x10d225ac1490a29 0x48221ac3d11972 0x29a214c1250852) (w 0x1e0c05342b7856e 0x12402382b289af 0x138655480a68093 0x1f60cf807d0469))))) (q (q (q (q (w 0xa3a276c7010645 0xbcc0de850383f6 0x2cdc4e189e08a1f 0x202a29ac13b04a2) (w 0x584403455f82c2 0x16460b088088ad3 0x13b22e9c4b91745 0x190e42984ed8db2)) (q (w 0x81a35ec0b91239 0x28bc6e346d58272 0x2dc34f87459b5a 0x1e0e49587678172) (w 0x1ffc24c88131cba 0x1ec43c4c133107e 0x2b40538d7b17b2 0x1e6e290855b1096))) (q (q (w 0x241422c889b08d5 0x212c2dd87890f6b 0x9c3cd85cf0ab6 0x2b4053856d0a42) (w 0x143447b479b8f62 0x1e6c1608c950a1b 0x1e6e290856d152e 0x15b454b82c10a19)) (q (w 0x393c5d0450d8a42 0x9ac60347b7834a 0x1eee0a980ad014e 0xdfc0698b63055d) (w 0x150401b87bb19ba 0x9c2e7860d0a7e 0x2b4053856d0a42 0x118c49489828f77)))) (q (q (q (w 0xfdc069878d08ce 0x16ec2a085e90122 0x9c056850d083a 0x6a3c6c56d0a42) (w 0xe541bf446188c2 0x16842cf81ef08c2 0x9c2dd8a970f1a 0x1be2230c56d0a42)) (q (w 0x11840d28ba100a6 0x2b4053813305de 0x186c5b444618f76 0x2e640d185930066) (w 0x29c290855b08c2 0x13c6e241a3815a 0x2441fb844d13d2 0x14fc2a085e905fe))) (q (q (w 0xa8c0f789bb0b42 0x2e9c0d1827b04f2 0x16ec54b84f70f76 0x1484013850d083a) (w 0x68e3cd80ad0ada 0xa8e22c88cd08d5 0x68c5ec85cf0f69 0x15b429080270b76)) (q (w 0xa2c05b8ca28347 0x118663b8cc4883b 0x1f420d1c8970345 0x143464a46f998e6) (w 0x16bc24c86f88a1b 0x225c3ef856d004e 0x1be6290855b0fc2 0x25f40bd80af0121))))))) (q (q (q (q (q (q (w 0x173c29f854118e6 0x1f7c37c8bd913ae 0x16ec2d788970526 0x1484013855b0fc2) (w 0x2be30481a30ada 0x2da20bdc4eb1c19 0x185441041a38bde 0x16ec36a844c8527)) (q (w 0x378c2f085411bc2 0x2cc1bf444d8a42 0x36fc13c82df034a 0x1eda16fca9703de) (w 0x81c08587610222 0xbfc226860d0692 0xb7c2d08541187e 0x119c23183951aba))) (q (q (w 0x15b41dc85210722 0x42e24e80ad0c12 0x186c085898d1731 0x29c24e87d31046) (w 0x14842ad8609015a 0xf8a085c3b90526 0x29c3e98521131a 0xa8c00c4111815a)) (q (w 0x248c3b08ba1075e 0x15040a980370722 0x186c08885a10a7e 0xbbc290855b1046) (w 0x15b41dc82930fa6 0x2a5405680a70c12 0x2be28680af0216 0x18043fb848908c1)))) (q (q (q (w 0x66c16082ad0566 0x216a085c57518b6 0x38c2088c0b9016e 0xbc437142078e4a) (w 0x68e0d1828a8547 0x9cc15d80d913e9 0xbfe24e868c85bf 0x3a2196c32d13b9)) (q (w 0x10c41e881118222 0x14142838c91096e 0x1e00380a6875f 0x32121f1c32f1a31) (w 0x243c45a844d85de 0x2bc40b849911aa 0x5746c744618ae2 0x2044c94463902e))) (q (q (w 0x1ac0518ca504be 0x27a244c13900ce 0x27a404d8dbf0406 0x1d846ae81a500f6) (w 0x11642c981390912 0x323c2378b6908b6 0xa3c1c385ef016a 0x57413f87e5178e)) (q (w 0x15c42318771068e 0x205c2c7829305de 0x6a40578461100e 0x329405a8b8e8407) (w 0x110c224828f070e 0xa4c17782030fca 0x201c23187710b1e 0x205c0ae81a908c2))))) (q (q (q (q (w 0x1a2c5ca4203815e 0x80e10187d3057e 0x118616085711359 0x33140858a671ab9) (w 0xb040cd857108c2 0x256a101c2030f4a 0xaec1398d5d122a 0x3652230c203014e)) (q (w 0xaec47c89f50186 0x80c053846104e6 0x319403981168407 0x1186738813d002a) (w 0x15c4231c6891335 0x254408642038406 0xd4c1908e308913 0x162c289450d85de))) (q (q (w 0x143405c80b70d3e 0x143648581331cba 0x191a2adc49917ad 0x2a5c6f4851d18ae) (w 0x202464f8e0703c6 0x23f405380af036a 0x29a0dacd7b0ae2 0x35ec3d8856d8f12)) (q (w 0x15c447e81b50fbe 0x2e5415f855b17ae 0xd0c29d45758406 0x6d42ba884b0a77) (w 0x6d62b882030ab6 0x156e4c082971955 0x15d607480b70172 0x1f8c64f897d0266)))) (q (q (q (w 0x2bc2a487a31012 0x29c5ca8d7b0406 0x15d22f0c57111fa 0x12642f0457582ba) (w 0x15c429d45e197ae 0xe6c4f646158406 0x2a8c52f468d925e 0x574639890b0f42)) (q (w 0x29c30d81331b5a 0x1be638c87448dab 0x1e0a3c4cb870e89 0x1b5472e87eb104e) (w 0x215a36ac0a70266 0x1d6c3a4801f03d6 0x152467282f9034a 0xd2437e87cd098e))) (q (q (w 0x2bc2a486d50f07 0xafc0da85e10c36 0x15c410188fd172a 0x1e9c286879c8f1b) (w 0x35ec05787ab0f3e 0xafc0da85e10c36 0x80c47e80a7172a 0x1f820dac78d0ae2)) (q (w 0x14ee10185710a76 0x1ecc41788030ae9 0x29c6bd80af0a92 0x14ec099857111fa) (w 0x80c5ca82bf036a 0xeac2b341b58c2a 0x2fc235453b8b76 0x25f22f0c0350e92)))))) (q (q (q (q (q (w 0x17840d2853919ca 0x6d4345860d0ae2 0x27f44be46158406 0x15c42ff8457004e) (w 0x1a2c101867d0fbe 0x25aa013c615036a 0x1f4230ac27316a2 0x186c2b889ad0f06)) (q (w 0x1a2c101867d0fbe 0x156a013c027036a 0x3a405b80b91782 0x1e0e099855b82ba) (w 0x11ac1a480c50701 0x115c29c80dd0922 0x1e0c00345398932 0x152429c88090f46))) (q (q (w 0x14e60138203015e 0x3640858a670c91 0xb042b88cc501a6 0x15c416089ad0336) (w 0x80c10285398a72 0x2e2c0658a9c840b 0x9cc16f80c111f2 0x1ffc26380af0a92)) (q (w 0x19f429c82050406 0x9c30b856d036a 0x19f42b882050f62 0x32aa060c203036a) (w 0x574532892b0172 0x397406082bb014e 0x1ffc09982050f62 0x19f40578549105a)))) (q (q (q (w 0x80c29c8027036a 0x1eac28687a68183 0x1b54102879f0c36 0x30401380af0a92) (w 0x9e101853904fe 0x29c060c2bb0c29 0xd243a04027804e 0xaec22680a6840b)) (q (w 0x15c462d86170f66 0x1f84057882f12aa 0x6d433980270d16 0x3042ba80a685bf) (w 0x2bc41788030a92 0x19cc01387e10266 0x2be10181b50d16 0xcc0e38a530215))) (q (q (w 0x66c16f860d0ae2 0x19cc01380af0f66 0x12642344027836a 0x2d4c5d440af88ae) (w 0x42e29380148183 0x2be20dac45908d5 0x49a101c5070946 0x28da093c07f068a)) (q (w 0x40e093810300da 0xb7e3e9849b0fa1 0x32921a2c951014d 0x12e432044a389d2) (w 0x149e3788e428a1b 0x14e61798d670c79 0x1d222b6c4df1011 0x34c22b8c0d501b6))))) (q (q (q (q (w 0x370c3b24575887e 0xb1616280a68c1b 0x1d9216dc2db0c61 0xd43a046158956) (w 0x18c615f86288c2f 0x375c4e98c551a61 0x11a2320c34706c6 0xc1c14c46499b72)) (q (w 0x2944053429982f2 0x1b565b68764860f 0x3023c1c4bf11e1 0x1e7c0658b9b003e) (w 0x112469840c18f56 0x93c03f84f3013a 0xc344e1809713f2 0x744386813b0662))) (q (q (w 0x1ec425b84b90182 0x1e0c36a878310ea 0x25c2cd87a2812f 0x3062798df4812f) (w 0x24ea0e8ca33014d 0x1bc4e8424f89e6 0x4c421787651612 0x12fc69885050a02)) (q (w 0x4ec33c88f11436 0x11b62fd846c8a03 0xcc404b870d0a01 0x2e407240978f66) (w 0x1ea41b285168a03 0xd8c2728337090e 0x1e8c3d9867b068e 0x190404b87a5092e)))) (q (q (q (w 0x1ecc04b87a50cf6 0x6dc66c86be812f 0x1e7c3d182a91726 0x18fc0fe86510f56) (w 0xd9604b861b0c76 0xed46d4830d00ed 0x1d0203bc3d70276 0xd2409c894700e2)) (q (w 0xeb420d84250c1a 0x115c27783030732 0x27c587805c80e3 0x2640258b14875b) (w 0x2660e1806d1326 0x19060e18b150759 0x117c19480f10241 0x12c029809f0892))) (q (q (w 0x99c0a280990c82 0x117e1cc81c30c1a 0x22dc5a3822302c9 0x1a043a041658986) (w 0xec417286418692 0x25c461860d027e 0x5941b2845f0732 0x7f422f895d0a92)) (q (w 0x59604b89211186 0x16f403f81a10469 0xcce1338a4f0666 0x117c30681650f62) (w 0xccc30641658732 0xcce1cc845f0f62 0xf0421884f90b99 0xfac199861b096e))))))))) (q (q (q (q (q (q (q (q (w 0x25c22f854902ca 0x5961cc87ab0f3e 0x236438386ef0d71 0x1ec405384b707a2) (w 0xeb403f830512a2 0x1e7c283842f0862 0xb9409c808b0f56 0x162a199c219046e)) (q (w 0x13e41e0411b8236 0xd64728833306cb 0x4cc09c864105ca 0xe641f5860d0a92) (w 0xcce1d881650f3a 0x14c04f86f70251 0xeb21f5c07b0096 0xfac4bf841b084a))) (q (q (w 0x144c488831d046e 0x76c23e43ad8266 0x2964238844f070e 0x4e41d680a7018e) (w 0xccc3d1849f103a 0x5943ce860d09ee 0x76e1cc80270f5e 0xefc07480230175)) (q (w 0xcce4a58cb90d62 0xc941c98da91639 0x1d0403380c907d7 0xeac1d88a3f08ae) (w 0x1e7c06383330f46 0x142421b85050f56 0x183409c813303b6 0x29c1cc81650f3a)))) (q (q (q (w 0x19c1f58acc8667 0x17b414843eb8272 0x1d0402e80f7136e 0xeac1d883eb0272) (w 0xeb440e40f7885e 0x31464942918f46 0xccc14883b101ee 0x14241cc860d0272)) (q (w 0x5943ce813303b6 0xefa07bc0270f5e 0xe6440e87a31122 0x76e0b2879d0266) (w 0x1a8c3858acb071d 0x141425b83d10de2 0x1d3c5658cf08523 0x1afc371869b038a))) (q (q (w 0x13e4560803d110e 0x10c401180a50522 0xf0407480e707be 0x76c0998409077e) (w 0x1e741cc87ab0f3e 0xf607b87a902ca 0x3de177837316d1 0x29a0edc1330f39)) (q (w 0x31c0534291938e 0xeb63ce82ef0667 0xa2c13582ab0569 0x3745ce8353063a) (w 0x1ec417783d3004e 0x11ac05a86310f3a 0x1e74099849908ae 0x115c52c441b8c62))))) (q (q (q (q (w 0x106e20d8499014e 0x39c22fc0cb0f2d 0x18c43ce81330b9b 0x18fa306c0a70666) (w 0xe7c2418c1306ca 0xf444c581ea86cb 0x19ee1f387ab0f3e 0x19ec427843108ed)) (q (w 0x1e7409982ef06ca 0x2eb401387a90c62 0x1834318879d0266 0xd9620d87a30f62) (w 0x34c220dc2ef119d 0x5345e5847789d2 0x18361b280dd08ae 0xd4c18e86731269))) (q (q (w 0x18c41d6879d0266 0x4ac07c81288cf7 0x1d04042834301f3 0x34c427980c5017e) (w 0x174c63940858cf6 0x144c4c4831f1836 0x32c04287b30666 0x1ea43cf87a301c6)) (q (w 0x1e7409980b5004e 0x126430640858c62 0x1ec41b280850257 0x76e31881da810b) (w 0x18365e489351a61 0x19ee1ee84e70e5d 0x29a340c4ef1a61 0x117c42c427784ee)))) (q (q (q (w 0x12fc01387a9014e 0x1ae643083d088bf 0x397449580b90d46 0x141425c80e7019a) (w 0x1e7c36ac133175a 0x18c43ce84bf0f56 0x306c6fc828a8de3 0x1bde1a983590432)) (q (w 0x117a383c4b70a09 0x1e8c04287b10de2 0x79c333445f8256 0x1c3469886730b7e) (w 0x1b520f3c6310f3a 0x1eac3cf81e70552 0x79e3d186310f3a 0xd940f385cd014d))) (q (q (w 0x1ec4042812b08be 0x19cc5e4408583b6 0x31e063848883b7 0x264c035807b0e81) (w 0x270c18d8201041e 0x43460a80ed01de 0x4820f3c06f020a 0x17b4077810905aa)) (q (w 0x1ec04d809d008e 0x79c06280bf0e82 0x24d2023c06f169a 0x136470641e78686) (w 0x8060a480cb065e 0x1a3c3388c650ae9 0x12fc44942a98292 0xd9604b879f0552)))))) (q (q (q (q (q (w 0xc3a22fc161107d 0x7cc1b9430f8d0a 0xbb40c1835916d2 0xc4e18980a686e7) (w 0x29a0bbc177014d 0xa74053416b82d6 0xa6e14d80a6853b 0x29a15dc2bb014d)) (q (w 0xa84053429f853e 0x122643680a68543 0x29a061c0c3014d 0xa5405340bd817a) (w 0x5c60b880a6852b 0x29a15cc2b9014d 0x9d4053427384e6 0xc0618080a684eb))) (q (q (w 0x29a0b9c173014d 0x9fc163417982f2 0x5f613f817c858f 0x5fa0c2c27f0309) (w 0x9fc18d417f84fe 0xc5e18b80a68637 0x29a18ac315014d 0x258c05345759272)) (q (w 0x173647c80a68b7f 0x29a36ac8f5014d 0x257c05346f191fa 0x1e0e47380a68e5f) (w 0x29a3c6c9ff014d 0x28fc053479794b2 0x1ed655b80a68f37 0x29a3dbcaed014d)))) (q (q (q (w 0x292c05347bb94ae 0x1efe54380a68f7b 0x29a3e0ca7b014d 0x52c05347c392d6) (w 0x1f1e5a780a68297 0x1823e4c9fb014d 0x311c053406184fe 0x1f9661a80a68f97)) (q (w 0x29a3fbc9bf014d 0x1abc05347998f32 0x20ce13f8c3c8d5f 0x29a427cb3f014d) (w 0x280405340c98192 0x217e44180a690b7 0x29a431ca37014d 0x34fc0534869913a))) (q (q (w 0x21d668980a690db 0x15fa441c27f1bc5 0x2bd4053457f84fe 0x224651a80a6911b) (w 0x2a9a449cd15014d 0x9fc051489784fe 0x2b605680a68147 0xfea44ec8cb014d)) (q (w 0x1a9405343fb84fe 0x22b65bd80a68d4b 0x29a459cb61014d 0xa6405341038206) (w 0x29e06380a68533 0xa3a023c27f008d 0x34c3ae40c782aa 0xd7c6a5427f81b2))))) (q (q (q (q (w 0x139463248b59386 0x5244ab83bb15de 0x280c0de43bb8d1e 0x327a1afc2e506be) (w 0x6cc0848cbf07f6 0xdbc11b8b3701de 0x2d1c19785af06be 0x204c6328445097e)) (q (w 0x14643d1891903ca 0xfee40a868f0292 0x1d6c2da855116b5 0x2bbc37184050e22) (w 0xb2407a815b02aa 0x9440d981b11992 0xd7c1b78237166e 0x2d1c18e82230b5e))) (q (q (w 0x203433884bf10a6 0x14643d181e51026 0xfec40a868f0292 0x1afa1afc9190776) (w 0x31441758ae712f2 0x128465889210c7e 0xf0c577840f07e2 0xd7c217843f0782)) (q (w 0xeec40a861b07f6 0x13dc0a485190f46 0x204c34787e3101a 0x278a1afc4e103ca) (w 0x25f21ddc5771a02 0x2e470743fb868e 0xfee1fd86288a33 0x9d613a8301053d)))) (q (q (q (w 0xc0624b84570c91 0xd12151c2e90545 0x2ae2081c103024e 0x49e46181bd1626) (w 0x2b9a2dac13d18c9 0x18f41aa84b9096e 0x337a314c61b0c7e 0x19266778ce117e2)) (q (w 0x38434d8c91129d 0x1ab440948c78172 0x24da466c8211197 0x233443581e50d5a) (w 0x21c40d8881c91cf 0x239c0b087df1042 0x21c61908219043a 0x3352473c0ad000d))) (q (q (w 0x1e4434f48f182aa 0x3a405c80b70e8a 0x23d61f9859891e7 0x23de177863f16d2) (w 0x23da47ccb251281 0x36b422a86e30e9e 0x186c09988f302aa 0x2dc5658a4491fb)) (q (w 0x23f407480e71316 0x23f63f1880d0266 0x32248acaa30d7d 0x9dc4cf491d872a) (w 0x7b40ae88f49253 0x163247ac1d30f42 0x24ce33c83370276 0x11245ff84eb15dd))))))) (q (q (q (q (q (q (w 0x18b44e189de9273 0xcc44998b3704f2 0xb9447688b49267 0x19e458489390c1e) (w 0x2db43b7460f8662 0x12fc12888070c1e 0x170433186191766 0xcc433c835f1266)) (q (w 0x78c2e08c4b1026 0x9463e886791266 0x2d92307c1431125 0x254a22cc45b08b2) (w 0x5e42a3405380a6 0xd243a848938b42 0x23b619d8662916b 0x68a499c4e10fb9))) (q (q (w 0x319430641a385de 0xd0c09e84e50cee 0xd140bb87be8c1b 0x17f40628881058e) (w 0x6940b489130e82 0xd0c20083490342 0x1bca49cc651012e 0xa8c560850d096e)) (q (w 0x16dc3a9875b0db2 0x16bc33486191216 0x147c5028b5716be 0x1e7c3d589390f52) (w 0x4cc3d787a3103a 0x61c3ce860d0f4a 0x194404b83430802 0x61c4e687a88a1b)))) (q (q (q (w 0x194404b83430802 0x24e627887a3097e 0xd1410782c71be1 0x1cc1c981130806) (w 0x24e40d081a50e82 0xd24283842f1136 0xd0c20084bf0182 0x1e7430687a50266)) (q (w 0xaba060c651012e 0xbbc1b9841d04d6 0x25c3ce879f058e 0x1bec658441d8ca2) (w 0x1e7c3d58de503ee 0x186c31f81bd07e6 0x1b4249ccb470b62 0x7bc10a86870db2))) (q (q (w 0x1e9409e810701de 0x1eac1cf89cf0716 0x5e417882e90f3e 0xd1c17283ad0f7e) (w 0x49c3d3881d05de 0x13343cf87ab13aa 0xba640e8c73168e 0x24e417881910aad)) (q (w 0xf6423e85f108a2 0xc7c1748655073e 0xba640e87ab0642 0x16cc09389cf0d0d) (w 0x28841cf84c7099a 0x1e7c3d582e910a6 0x2b444642e9903a 0x207417282ef05e3))))) (q (q (q (q (w 0x49c1c5c2e90f52 0x20743cf87ab027a 0xeb626387a5099a 0x34c208dc11b06a5) (w 0x29dc072465597d6 0x1b4633b8bbe8d0f 0x1a3232acdd70ca9 0xc7c1d683f30306)) (q (w 0x186c17488c3037a 0xd3410c860d0f66 0x1e8c40e879f0f56 0x1a3249cc79d0d5a) (w 0x220c2f1493b8c36 0x1e9c2b580ad0a42 0x2d1c2d7893b0b2e 0xeb43d483f30b26))) (q (q (w 0xba446181bd063e 0x112c3d9861b1ada 0xd6409787650f2a 0x20743cf87ab1272) (w 0x220e3ce86ad0f46 0x1e543d983ad10a5 0x220c1a9812f0eca 0x1e7435687a3103a)) (q (w 0x18341c587b2875b 0x1e8c3ce813d075a 0x14041b2438b8d5a 0x3145cd812486cb) (w 0xeb626c83b501e2 0xdbc2718697166d 0x32c34782a91612 0x1e8c27083ad06ca)))) (q (q (q (w 0xe2c19781430d5a 0x2a6458842a985ca 0x1e7c04b834706cb 0xeb61cf839b0f56) (w 0xeb2306cb131961 0x6f430d863f07e6 0xe2c40e80970552 0x18321d6c6ad0f46)) (q (w 0xfcc27b879f0f56 0x220e04b861b0c7e 0x135c3ac8b910515 0x13dc3cf82f90d1e) (w 0xd8c1688883012e 0x6f430d863f07e6 0xd1c40e80970552 0x1e8c1cf839b0716))) (q (q (w 0x183450c42d18d5a 0xfcc1cd82d1075a 0xaa40de861b0c7e 0x1ab43d1881d012e) (w 0xe2c3d5879f09ee 0x1eac2668cb085a3 0xbe604b84f70f3e 0xc8e19186ff0e65)) (q (w 0xfcc17c8a190976 0x2ad41a384f7037a 0x186c154863f05a2 0x1e8c40e838b012e) (w 0x39a42f243638d5a 0x32c459b8201080a 0x2d1c24182c90b5e 0x2ad434782f906c6)))))) (q (q (q (q (q (w 0x18fc1f9859305a2 0x25c15481bd0c36 0x13dc35687a3103a 0x8061c587ab0f3e) (w 0x8044298b1305f1 0xaa40de863f07e6 0x20741c580970c36 0x18fa100c6ad0f46)) (q (w 0x12dc1b2861d05d6 0x1eac1a3839f11b2 0x214c5c98c730f3e 0x103c263861b036e) (w 0xaa610087a5103a 0x1e7448182e90245 0x1e7c3d5840f0552 0x131c0db8b9318e6))) (q (q (w 0x207430d82010f4a 0xba40eb88d88247 0x31cc3cf87ab0266 0x186c26381b71726) (w 0x231c14542a9903a 0x1e742708aa10e0a 0x17d422880cf0552 0x6dc09188d30906)) (q (w 0x1eac30d84c70832 0x8043d2881d0f3e 0x1e7409988608247 0x8043d28123012e) (w 0xa7c0bc88628553 0x67c1398333068a 0x1d04200841d0f4e 0xd0c1a480c10a1a)))) (q (q (q (w 0x32c06781eb003e 0x39c060c4730f3e 0x141464884b707a2 0x2074303879f0f56) (w 0x25c3ce81330f66 0xaa410087a50246 0x5de0bb829e8593 0x5e414f42d18626)) (q (w 0x25c62f879c85d3 0xbe610087a50246 0xbe40608b8907a1 0x4cc15482c90982) (w 0x48c3d980970f3a 0x2074303879f0f56 0x2d32060c2010f4a 0x19c561412380de))) (q (q (w 0x112402342a98fca 0x123c17b8400808f 0x13c406e8b330606 0x1e741638513063a) (w 0x1e9430387b3012e 0x3043d184570402 0x7dc22a8914812f 0x35b41ac84b9096e)) (q (w 0xbbc4618b690266 0x1b404441f78c36 0x4a4086804f0386 0x4ec24a892d016a) (w 0x2d1c06e84bf01d2 0x8544e1831d0446 0x12fc0b28302809f 0x13e02788530113))))) (q (q (q (q (w 0x2a8c25c83d10dc6 0x1eac25b879f0c36 0xc9401d82048593 0x2e405b87a70d46) (w 0xb242878597016a 0x18fc25c84b707a2 0x3043d18457037a 0x1eac3cf81f70f3a)) (q (w 0x8043d2861b1546 0x13c3d14205812e 0x115c3cf87ab0d7e 0x186c55180c10f46) (w 0x13e17982010f4a 0x13a164c4c30e0d 0x1e7410282c91712 0x8043d2809703ee))) (q (q (w 0x6da027c7ab0f3e 0x3043d184570112 0x25c0fb879d0c36 0x8043d287ab0f3e) (w 0x101423b81288113 0x1c1406d807b063a 0x12dc27d864110a6 0x1e8c10087a50f3e)) (q (w 0x816172812d0182 0x1284038c0711a61 0x3043d1879f0e0a 0xbde10087a512ba) (w 0x81417b84bf0605 0x3043d18457008e 0x5940988765025a 0x1e7404482010f4a)))) (q (q (q (w 0x1eac3cf809703ee 0x22610087a5009e 0x10b2102c4e90d01 0x34c4040844302ca) (w 0x1e8c10282010f4a 0x3c439b41658182 0x11c102816505ef 0x18fc27d8b470b5e)) (q (w 0x4b409887650112 0x186c06087a3009e 0x1e9404b81f70f3a 0x13e3d5879f0402) (w 0x81439b80f100e1 0x1e8c10087a5008e 0x2db43b2813b0182 0x59a023c2010f4a))) (q (q (w 0x2c9c05486c90c6a 0x12e405c80470992 0x9b43d0863f0516 0x13c0e982eb1382) (w 0x1e7c3d581f70f3a 0x186c06082010f4a 0x13e2708047812e 0x46c0f782150545)) (q (w 0xf4438c80ef0412 0xb2425c8107021a 0xc845418a2a80e3 0x142463d83ed0d7e) (w 0x115416480711242 0x4cc3cf87ab0c36 0xcec06d8bf280e3 0x4343dd82090122)))))))) (q (q (q (q (q (q (w 0x1e943df80710f66 0xccc027879d0402 0x1e8c10280470f36 0x1c669884050182) (w 0x4cc19d891f0251 0x81410087a50f3a 0x34c404380c10f46 0x12e425b87188113)) (q (w 0x2243d988c30236 0x1c41728313068a 0x1e7c3d58d31080a 0x13c3ce8133008e) (w 0x1852038c2010f4a 0xd640418237013a 0x1f043a080a705ca 0xe441c983ff07ee))) (q (q (w 0x115c03887bb070e 0x1e94027879d0266 0x1e8c023879b0402 0xe1c255404f8182) (w 0x1e8c10087a50f76 0x13c09c87650182 0xe645b3404f808e 0x1e8c3b2843b077a)) (q (w 0x1c610087a50182 0xfac3a080db1079 0x2e3c1c380710272 0x13c1ee84e901e2) (w 0xccc06087a30f36 0x8141814047808e 0x3142378393007a 0x1e8c10087a508ae)))) (q (q (q (w 0x97c57e404f8182 0x10bc04e8b4d0b46 0x12fc102850700de 0x1d0403d803d0606) (w 0x13c22b83490272 0x1e8c02387b10266 0xf610087a50182 0x13e5b684bf1285)) (q (w 0x3043d1813308ae 0x1e9401e87650876 0x1e043ce403d8402 0xf602387b1007a) (w 0x124406d80d50c2d 0xf43d7849908ae 0x196c18e8052808f 0x19f465786470c32))) (q (q (w 0x1ecc1db846907fa 0x12fc27884ef040a 0x9c023849908ae 0x115c4d1803d0f5e) (w 0x11e01e87af0932 0x11c09586ad0f49 0x11a2023c03d0f5e 0x111422c839f11b6)) (q (w 0x1ea40c98511085e 0x127402387a3004e 0x1c601e87af0d12 0x1c43d284410109) (w 0xf43d780470f46 0xf41dc87ae80e3 0x11e02387a30b1e 0x1c4271813d0ca9))))) (q (q (q (q (w 0x11c04287a5093a 0x1e94344803d0f5e 0xf43d78047010a 0x11e1738240807b) (w 0x1c603380c30219 0x2164de8a3d076d 0x85c36740898936 0xf7404440919506)) (q (w 0x16cc5104089804e 0x2a62718e16812f 0x15fa060c8591021 0x107c6ed412b9b72) (w 0x16c02c87fc82cb 0x3141f54193807a 0x16c426684128403 0x67c6d242058816))) (q (q (w 0x21b401e42f981be 0x15dc33e88a086c7 0xb9464243658b3a 0x26e424e82bb1c6e) (w 0xf471585771012 0x29121c5c67d192e 0x9c40587e30f22 0x4cc07480b70172)) (q (w 0x15dc00381a9193e 0x29121d6c38b100e 0xeb407343bd8082 0xeb61c588070266) (w 0x19f41eecc570c9d 0x574013880b0a3e 0x2a6c41943eb85ca 0x9c56a83650776)))) (q (q (q (w 0xfac40443658cfa 0x6a41d682e506ca 0x147c1ee43bb851e 0x202c1b28809193e) (w 0x19f40d483ad004e 0x20543c8878886cb 0x2dc0308c9f19a2 0x9c40587e3101a)) (q (w 0x6a41c588070266 0x327a030c3bb06ca 0x1bc40d480610772 0x1aba030c67d075a) (w 0x325c01e43658cfa 0x1f42030c0610717 0x18603083ad87f6 0xee64b98af10cd1))) (q (q (w 0x1dbc35780a90255 0x17e42fd8627025e 0x1f44341872716e6 0x320a095c59d03ca) (w 0x189c07480b514c2 0x4f4095868316e6 0x2a0c537412b9832 0x1c641e8811b0546)) (q (w 0x186c09a84390592 0x4d612888148237 0xf20e7c1cf0079 0x5cc01e425184c6) (w 0x98e2bd803c82e7 0xa8e266840b14d5 0x205a1ddc57d0079 0x72c01e43dd8c12)))))) (q (q (q (q (q (w 0xdac19682fa8397 0x13c45d842fb856e 0x2b3c5ff8ca4865b 0x198c3158b791356) (w 0xfae33c85b9066e 0x25fc4f781871301 0x198c2fe875505f6 0xcdc5bc8a1b007a)) (q (w 0x10cc40b86790b72 0xbee1f58573065a 0x128a196c2cb1491 0x105452f433789de) (w 0xab40ca834487d7 0x177a1fdc2b904e6 0x896053807f044a 0x276c2e5849f0215))) (q (q (w 0x9cc3fa43ff8e1a 0x100415c88808803 0x1bc112440184e6 0x30bc0bd824f194a) (w 0x9cc20087710686 0x5ee099812f025a 0xa9c3e48b9f102d 0x35741a1881904e6)) (q (w 0xffa112c0dd100e 0xab415d80c30fca 0x5da153c34304e6 0x8941538863068a) (w 0x3746ae80c304e6 0x1e5400e42258ee2 0x16d449a8014854f 0xa9c27286770da2)))) (q (q (q (w 0x8941a180d901a6 0x5ee097813302f6 0x112465242259082 0x18b408c82a91112) (w 0x1c3408b81690206 0x1dc46ae80670186 0xd0c096812f0266 0x5da081c17b044a)) (q (w 0x1b424487610186 0xd1409781330ee2 0xd0c3aa8dfb10c6 0x40c0968273044a) (w 0x2b9401e410382f6 0xcfc0a983fb055a 0xccc3e1829d0536 0x4cc3b8416984e6))) (q (q (w 0x1fc0338b3c82ef 0x26e037809a82f7 0x35044fc80491afe 0x896225807b0d3a) (w 0xa6e2ca83f115a1 0x2eea153c6830d5d 0xaa618983451a82 0xfee6a08bbb1259)) (q (w 0x1fc59e806f1afd 0x2f408343ff8966 0x1ec090440181da 0x102e1998106880b) (w 0x9f606c827d0031 0x9f4207c37f1c3d 0x3c4199810d00de 0x9f620080710816))))) (q (w 0x350403683330219 0xe0c302427d84fa 0x6471182db0036 0x5ec27184d900de) (w 0x3504259807f167a 0x112c1398313068a 0x40c09682a704fa 0x2f7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1026874047126208553),(5,170161456337575601869779096912309474443270),(6,436893149622231072),(7,1805979735667294212),(10,119860593524869),(12,119860593524871),(13,119860593524883),(14,657604719426961424),(19,2040039),(25,17047003262),(26,14497235077),(30,1376296),(35,35738087759892),(36,104465953792135),(39,7933045760948537917457),(41,109414159106183),(47,11275468937),(48,139104932773974),(50,2435204417556077133828),(53,1062963875027230853),(56,846764700607750196),(59,986394431199510660),(62,8781505959783715446919),(66,8486515704233572622542),(68,136904298946775),(72,572017632728195119),(74,125354057506916),(75,572025879065509935),(76,8486398587000874860689),(77,7674768860557446545543),(81,76169410960153049245515829),(83,95668250181684),(84,1153045213557817489),(86,15504023604),(87,16711868612),(88,1459221260285812740),(94,10000425012),(96,9150548896857805537302),(97,10000310324),(99,270245117720600596),(100,115461875343412),(122,120409476784302),(123,563009331411722276),(124,999903580948439182),(129,140192095043617),(133,981903479848206469),(135,1148544913942167745),(136,1842020080779960352),(137,122608164176012),(139,122605681148044),(141,314474552821496182661750202385),(145,936861434180272273),(147,314474552821491688408776982588),(149,1139536614907363414),(154,117656200593472),(165,136901949448244),(166,136904097587350),(167,140204712976574),(168,16980222145),(171,5152286703870634715870868393869454),(172,463926289976598566),(176,16979533911),(178,1044962122311278799),(179,10773348923201055662084),(180,1507380),(181,95119098552372),(184,92919806599220),(185,125905154768936),(187,1008885485730537488),(188,125905692565556),(189,1013389635113877537),(190,774711505958502453),(191,1026915284316102709),(193,59927746158624),(194,1026915284114505781),(200,32038674249289998237229062),(201,9150242665829321605160),(209,563009331411722260),(213,19949194669693524028571654),(214,139103724937380),(218,14698610836),(219,563017030140936269),(220,140202833805519),(221,69826370871355),(222,69827377856572),(224,247607957531442167461206704134),(225,15436669071),(226,68726725271643),(229,8560118003803140194344),(231,8560118009300698333224),(232,846777896961876020),(234,12953575613),(235,572010484829118496),(237,140204444344510),(238,5152286701149666038394332898271368),(240,37480611406061045989883948),(242,16980385985),(243,17181958363),(245,1842020080779714564),(246,68726724976693),(247,12483674284),(251,38388006936217794929762357),(252,1031446924644434117),(255,17614035677213385455411782785286946820),(256,118211325599877),(257,2515281263461018213571061480964128),(258,4686036001306335371334),(259,2150185508171584551356817155145748),(264,130303739035796),(274,614086268352024416779641086072),(275,1139523418821107852),(279,67102983767830900373586054),(280,9408956492909435781240),(281,1040455773099253903),(288,32989308690452),(289,35738154803217),(293,14462711280079942778886),(295,9408771827179080302737),(296,12953460776),(301,106114751537292),(304,2515281263461055165612601259868192),(305,1121522215793655848),(308,2576175536713881254364135654137900),(312,55528558764037),(313,1466420),(314,102815344263220),(315,12013690932),(319,117657878691926),(320,876630),(321,123709958054086),(328,15101255732),(329,138555176222816),(330,101715899752500),(331,2617507847),(332,8449478081654073696308),(333,563017030543646797),(334,828760198978109492),(335,846774597487591476),(336,846777896022474804),(337,5460808271696019185734),(338,436884902009708561),(339,16980385844),(340,8301967182206751391796),(341,126457663250599),(347,12953526324),(348,12416524340),(349,16711622708),(353,29140346839060),(354,136902151184436),(355,1116998273120665653),(356,572025878663094304),(358,84030527453283572114432018),(360,801735851360952372),(362,12819341489),(363,887265758219247657),(364,9408884439714115485872),(366,1153045214563803156),(367,9187455935386055524416),(368,35738154770449),(369,10847149437785721061416),(372,8449455560357066211380),(376,1040434879291195444),(378,2535541388632694783153534759567392),(379,122060489285825),(380,118209446797447),(381,1148544913606451296),(382,9445759892569551831056),(383,16711950529),(384,1031448024357462222),(385,122060220809414),(386,16980091054),(387,14094467124),(388,125908578574484),(389,139101174472756),(391,16980123821),(393,12684992564),(394,139100905906228),(395,16980090932),(397,9298023808194401632309),(401,1571791458552725550),(402,125908510998661),(403,140752589643984),(404,12953575596),(405,7674732831760427630725),(406,69826370838587),(409,1220660),(410,139103657795686),(411,1008928926507565152),(413,17114325164),(414,140754602811564),(418,12685000756),(420,147),(426,572024229798355023),(430,1148555358832640172),(431,123709421002838),(432,463926292795170823),(433,125906698272808),(434,16980582452),(435,310784661662203910),(438,9445602264933327044641),(441,562985691106353184),(442,80273342496835),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(453,16980582440),(455,1459221259950268420),(459,125358017388676),(467,633902075611568394063201288385),(468,12027736550504854511622),(470,136903559659584),(471,309517049934656592895722037280),(473,126458200178887),(474,120409141018772),(475,126457663250566),(476,77078245444443837413441622),(477,16712015912),(478,3173159772537013551108),(482,1153060605982679188),(483,141295700901952),(488,15053020595190753755202),(490,112709740839044),(492,56631157776391),(493,113809252466820),(494,1121519465470394464),(495,6510190624),(496,120406322233476),(497,106115221471367),(498,1040435979876663446),(501,4095636603756207259692),(504,68727664648261),(506,77379960255388947599196335),(508,1121520016770654415),(509,8302034746097571987606),(511,5030594717594445920247897218228344),(514,7010483408622471749767),(516,463909248888594464),(519,81373659447428),(520,572024229395554372),(523,8818507533770757832839),(524,6308945939),(525,563000535318700052),(528,9408965495159814340742),(531,68725651234869),(532,932349587209011350),(533,9408807865323961450646),(537,140203236565185),(538,67798659881706363680014104443079622673),(540,563003284902903825),(550,7969556445325647323177),(554,572025876515348512),(556,14161658060),(559,68177841971287),(560,633900866279821317422649081989),(561,16712007905),(562,923334141616988300),(566,138003206406292),(570,307041169856085833995996643360),(578,9408852910117939150934),(579,1148544913472233662),(581,5172633488774476053746941877870742),(582,1121518367435563140),(585,6509740049),(595,123314344747334449559617602),(597,6510116881),(599,1040457422635385037),(600,1040453574210543748),(602,1153045214564909249),(606,139648111247486),(616,1044962122311000230),(617,56631425687559),(619,140750441676852),(624,1581108),(630,3910998008641085620268),(640,3556950021),(641,490925348289355796),(645,15101255888),(647,572025875709927444),(649,563003284097843253),(652,29140413915141),(657,15436906723),(659,262473514794756239832709087236),(661,14899929286),(663,16711868448),(665,136903626858561),(666,12953460884),(667,8449590684840776802444),(668,563017027187785773),(669,1044962121573064870),(682,7181492294),(685,459422690886098976),(686,14094467093),(687,1139537163924217958),(692,1139533865389334624),(694,1026944425064693846),(696,968379483135443008),(698,103366442385460),(704,14647106646730057334788),(707,15101255701),(708,127008962633926),(709,14905541226988472623148),(710,9445602264932790157472),(711,139103523110999),(712,1139536064412590180),(716,1639370194458083372),(717,17114521793),(724,9408884439714182652111),(725,562985690569449504),(726,9408884438062700404912),(730,140752589668557),(731,1648386740299874350),(735,136901815468084),(738,563003284097703977),(739,131400163369054),(740,32038674262801896899411984),(742,101165137297460),(744,17114833145),(745,2576175538225075449395465035399212),(748,1630276),(750,972895731106242695),(752,972892981118943296),(758,12483698833),(772,16711983297),(773,20771337619641134942900394858547036164),(775,123708011642932),(776,118204009807889),(788,2576175536713918188390176472399916),(792,2040001),(794,37782953708079925550268453),(795,140754200338657),(801,314474552821482664165749669932),(802,17614360282423148789742580150055354372),(804,139103322169532),(805,139105000087740),(809,17114833101),(815,9482775003198496850098),(821,68916446482411162749247630),(823,140204712927439),(824,123709957996737),(826,17114800353),(829,1148544363515281623),(831,968378385436033159),(835,14497234966),(838,11602063208964359474588753244317134586367185371180),(841,1751936540138848260),(842,139103590424753),(843,7600914345112611504272),(844,140203706269883),(845,1787965337157812228),(846,936843840987472014),(847,1823994134176776196),(848,3318039),(849,1842008532686258180),(850,9335083923479846879284),(851,16779034843),(852,68726255132717),(853,3318031),(854,1843415),(856,3252501),(857,14905446628855839596585),(858,3318037),(859,3350805),(860,1010191112170163814090788061216),(861,3252503),(862,262470492037476332792856092678),(863,262470492037476332793191841836),(864,118210252128422),(865,3219739),(866,3350817),(867,3219749),(868,3252517),(870,11073355817),(871,67627347927078),(872,140202833731774),(873,3252519),(874,136900204724276),(875,3350823),(876,1769972931565568044),(877,1787960941393371154),(878,1783483730447679532),(879,8781695141205641576598),(880,1819512527466643500),(881,1842030525603495980),(882,140203303690433),(884,1144020420103487504),(885,633902377621617324592161013894),(886,2662705),(887,3350833),(889,14499618272979467206722),(890,1769950940997263366),(891,17614096554156082120668584334258864148),(892,21103644591356310488466182758279225376),(893,53330676514864),(894,6510272591),(897,4649056922773817245740),(899,563003286044237856),(900,4697792517),(902,2089179),(903,3318085),(906,32947139744644019507281964),(907,262472305868950137102397882384),(908,14942340130748496445506),(909,56631426015279),(910,1040437078246555688),(911,16711925975),(912,1751969531729395758),(913,104465551376519),(914,5838635015),(916,139103724273809),(917,3318097),(918,16711983329),(919,828760199582089268),(920,3318111),(922,1013422626436186257),(923,122060220670106),(924,80273342496875),(926,311992929976338370547801489474),(927,1580799754298769412),(929,1026900988382969956),(930,122106193731489567057715232),(932,864771401797632064),(936,1134987379439861884),(938,127006345150599),(939,1143994578694602878),(942,963850593599782998),(943,1035908187637710950),(944,1008886589873487968),(945,1148544913942167758),(947,2576128482901764983543865538682886),(950,139103723774005),(956,17114833121),(960,2072769),(961,139100905914420),(962,8389435469),(963,463926291520200745),(964,2576128482901764983543865538658310),(965,69825901322327),(966,101166815035444),(967,55528894136325),(968,56627600588807),(969,125351506649129),(970,17114603665),(971,14497234996),(972,140754468692020),(973,14429610036),(976,68723436593188),(982,37936372719621),(986,140204712902708),(987,140204712501300),(988,9445872431973909471252),(989,14430011444),(990,106115489890356),(991,103365100077108),(993,101167016558644),(994,123616465476733269268643844),(995,1026922426577354792),(996,1031425481684066356),(997,16711450676),(999,3173213815732541898756),(1005,35737148137508),(1012,2150098844208105591415719610859524),(1014,2150098844208105591415721020260358),(1016,1117012568181407864),(1017,14430011413),(1019,139103590686772),(1020,8523849807),(1022,1116972980930379896),(1024,16980361435),(1026,2048766033420227578026672261546020),(1031,441403896880578610),(1044,572025877991931983),(1056,17114652897),(1058,17114833127),(1062,56631157776466),(1063,109411407282228),(1064,136903627776207),(1065,69827377741886),(1066,136903627669652),(1067,38387158331941711203450884),(1068,56631157776406),(1069,9335183005970116821044),(1070,1071984270166614182),(1071,1148519064344625175),(1072,53332153065504),(1073,140199410892852),(1074,945863677914292274),(1075,16846094484),(1076,103366442246196),(1077,139103254085696),(1079,1134986279256858657),(1080,4686031507602916499503),(1081,60480052568134),(1082,123708011446324),(1083,1116981226327769152),(1084,262472306053458114634320543810),(1085,14430011424),(1086,1153061707843354796),(1087,140200081932438),(1090,56630687965263),(1091,14610384306913283522592),(1093,630854),(1094,1026924080409083956),(1095,2875675),(1096,12348456992),(1097,1044961020786090036),(1098,311992023466418580665611681858),(1099,75264081897717704300724277),(1100,38388006918186353922916405),(1101,10000015425),(1102,125907034955828),(1103,125358352932996),(1105,6912925764),(1106,105015374389413),(1107,140754468577468),(1108,1787980734951243780),(1109,55529699647529),(1110,101166211055668),(1111,58830785126470),(1112,1062963875027648645),(1113,136904768684084),(1114,138547458769020),(1115,69825498669118),(1116,59928820097061),(1117,101166211055667),(1118,1144045712428294318),(1119,14429200401),(1120,454896551270359060),(1121,69827377725500),(1122,572025878327337013),(1123,144295842370696156140246871918623695454214),(1124,53332690051094),(1125,138553565610070),(1126,138546787385430),(1127,563000534983155732),(1128,45633759518740),(1129,572010484829143110),(1130,139104932921560),(1131,314474552821518694062750154812),(1132,274854729019115366590001463342),(1133,13221101638),(1134,2576175536713659902444099661742140),(1135,125908578107525),(1136,140204712845519),(1137,314474552821491685659997913148),(1138,2150190453584585897409895756611588),(1139,1040384846008320041),(1140,123709958054038),(1141,113260906021007),(1142,1153061709118554284),(1143,77077212210567736413929542),(1144,59926940852265),(1145,2576128494084365762517126026133536),(1146,13429792686745225437225),(1147,110016861820443816769265708),(1148,551278538441917069414191843611657147613216),(1149,60480052510807),(1150,4340750129734168286447329247404073),(1151,1148555359906676908),(1152,16711876777),(1153,572010485164728385),(1154,8707908163813708087502),(1155,77380034150470326601253037),(1156,1153052362061512877),(1157,563017030409134125),(1158,1013422079700615318),(1159,140754200363223),(1160,562985691106377760),(1161,140204578291884),(1163,120411020517526),(1164,15101075640),(1165,140750441873584),(1166,125908175331380),(1167,1237024),(1168,69827377856604),(1169,1769619),(1170,68177841807427),(1171,463926293466570784),(1172,82473305399348),(1173,6510092308),(1174,999894786331902102),(1175,38387896237737305700835372),(1176,10133700628),(1177,136347495432244),(1178,140754602909886),(1179,1139528366354800704),(1181,1416267478904495021407981910406055390945329196),(1182,56631157776435),(1185,999917328869752864),(1186,53332488495121),(1187,122060220498065),(1188,4538191810746502094868),(1190,9408839381171007447110),(1191,14610298737421724516418),(1194,141303955308668),(1196,1139538264443338916),(1198,69825498677327),(1202,6912925715),(1203,140754468692161),(1207,140204511707358),(1208,391858250309730311),(1210,140203706245310),(1211,14496727109),(1212,55528894357545),(1213,38388006936217796809031732),(1216,55528894308390),(1217,16779067539),(1218,118209849376915),(1219,1044961022799282309),(1220,572010485164728352),(1221,3557031941),(1223,12617777299),(1224,572010484829044787),(1225,7674638263316085088398),(1226,7010591492808464834580),(1229,140754200363233),(1230,53332622442513),(1232,562979093835259945),(1235,118761685811348),(1236,60480052543575),(1239,495452589698629654),(1240,1121522216464916676),(1241,56631627087879),(1242,139101174431904),(1244,139104932864184),(1249,12953559214),(1250,1842028325439307782),(1252,4686022494356817854511),(1253,314470321470415540720478142508),(1254,56631157776422),(1255,69827377602630),(1257,1013428677173059744),(1258,60480052568151),(1260,15101255828),(1261,1071953480082833553),(1267,56630687973398),(1269,7674638256168252833927),(1270,21104029996755581210448554417069604908),(1272,1153061709118496990),(1273,127008962560166),(1275,1130533264211607716),(1276,122057334636689),(1284,141302344679488),(1286,8301827554674377588872),(1287,846767450393575557),(1288,311994441502525245712717332526),(1289,56631627538470),(1290,29140413874181),(1292,69827377741871),(1293,17114456257),(1294,139101174472878),(1295,7121271972646771007575),(1296,69827377872958),(1297,454899300049461268),(1298,141304223498304),(1299,140754602934444),(1300,136903627415685),(1301,53330676531248),(1303,14905446628856040955950),(1304,14094467205),(1308,106115489759372),(1309,16980336855),(1312,1026926828717899792),(1313,14899929168),(1314,3173137230899041058820),(1315,1148548762098712766),(1319,16980123822),(1322,10805051408),(1325,1117015317564457080),(1327,4095636594410358423596),(1329,105561505751093),(1330,3557064723),(1332,139101174481056),(1336,140203236565063),(1337,16912310332),(1338,140203236532443),(1342,8389484636),(1344,1117010915222388856),(1345,69827176046639),(1346,69825297129531),(1348,69825095983126),(1349,140754603188446),(1350,17114833118),(1351,140200686092464),(1353,59380540940324),(1355,127558852821167),(1359,11073298470),(1360,6510207046),(1361,572024229395554336),(1362,32038895664264827462058000),(1365,2435204416456364179460),(1366,68723839180817),(1367,1139538264174731440),(1368,67),(1369,7181475876),(1370,51133398310982),(1372,32947139726638968994381890),(1373,1135025313731870844),(1374,32038858743756181790359570),(1375,8523702366),(1376,68725651284027),(1377,932341890627543180),(1378,127008023109777),(1379,56631426277455),(1380,140754603188439),(1381,56631627014151),(1382,14430011540),(1385,14429618245),(1389,2150170653798176453410861072367660),(1391,1842008535035191302),(1392,96114288681857373589422126),(1395,269902968788186869195566759980),(1396,68726725025851),(1397,77078282337941882249027756),(1401,8781663611061588770958),(1403,122060220711062),(1404,37480611536681379444654146),(1405,21103644601263457654040081686669410348),(1407,8781690634858913194150),(1408,6778568709),(1409,56631627382820),(1411,999917328870719520),(1412,1153027620231151761),(1415,7674638256168252850309),(1417,68725852823612),(1419,1153060609606516909),(1420,114362968211629),(1421,9445872506201884303521),(1424,77380661366798129219485894),(1425,1148554259388268664),(1426,122408425186410819356295234),(1428,846771848440135825),(1429,53332622827552),(1430,35737282355238),(1431,16711868564),(1432,1004420928095387712),(1433,140202162454706),(1434,136904567431383),(1435,12953534641),(1436,32040297616812779986280454),(1437,1153045214162247840),(1441,441397847553171506),(1442,139103322169489),(1443,69827377872990),(1444,923341288442593425),(1445,56629546967087),(1446,936844940499099788),(1448,127005942497455),(1450,6493974569610130817159),(1452,68726255534157),(1453,178127595159556),(1454,130307430326404),(1455,463924644199129120),(1457,860256254814593077),(1460,563017030878896181),(1461,1144052860663316671),(1462,6510329873),(1463,104465952989207),(1464,139105000063201),(1465,140754468946149),(1466,140202833797270),(1470,140202162405542),(1472,44733465433045161371410436),(1474,8486475169637499846790),(1476,68725986926624),(1479,14698446996),(1480,8214690355266556165292224770646037),(1481,572025878663061551),(1483,129757876101284),(1486,118761685827734),(1487,7010591508204513697879),(1492,262471701406067351385574752260),(1493,118761685827719),(1494,563003285842878496),(1495,14026326084),(1497,1153061707239112879),(1498,140754468946113),(1500,118210453455014),(1501,8301967182757513920662),(1502,69825498636355),(1506,140754468831425),(1507,454896551270432809),(1508,140754602811582),(1511,32038895664264827327799312),(1512,123153825849411),(1514,131398552535110),(1517,8449626707038511038612),(1519,9408852906269715611783),(1520,999917878962176135),(1524,55531914207237),(1525,1153045214162165920),(1531,1148541613997826208),(1532,14497234976),(1533,9445881507353825304784),(1534,14496727187),(1536,563009333156831302),(1539,562985691106394148),(1540,923334691372802184),(1541,8264943077023875334207),(1543,1117020816129425449),(1544,69521425955105635693084806),(1546,139099899068561),(1553,16711950520),(1555,17614319710183555543598510614759227398),(1556,869295895099048086),(1559,140199679279254),(1561,26391030702085),(1563,572013784035155990),(1564,32039855025575894637199399),(1565,1148545463832068262),(1568,981897982155816976),(1569,10847149441632870662150),(1572,16980476097),(1573,1153061709319880876),(1576,563017029805056045),(1577,563000534513369133),(1579,130298906689572),(1582,1121522765952377038),(1583,6510092310),(1586,1153045214564819104),(1587,123709488251076),(1590,262470492332655769768214151186),(1591,140204444549304),(1593,572025879535558743),(1594,1801492083522560018),(1596,1630405),(1601,16845930644),(1602,972833048876195881),(1604,69826371084375),(1605,2576128491667288936085707345477676),(1607,15235317908),(1611,16980582569),(1618,1008926177124515936),(1619,262470492037476332790507159556),(1620,454892702778335252),(1621,30830043555058150755319812),(1623,140754468831411),(1624,32040076413534073967444034),(1625,69824827506767),(1631,1022421581635739802),(1632,292763115857453076),(1635,140203236565158),(1636,55528894365737),(1637,1071984270166999175),(1638,1040453574143393927),(1640,17114833085),(1643,7305658333200229924999),(1644,69825297096763),(1647,15101255876),(1650,8560329672983143260247),(1651,589329282504707858800415850583),(1653,572013783833829438),(1654,1153061709118496958),(1656,1639370194458026028),(1662,2150190453584401461496005454520324),(1667,562985691106279444),(1671,129757876101316),(1676,104465954029703),(1677,549493036112060435),(1678,69827377356839),(1679,68726724984883),(1689,563000534983155748),(1690,13503584172140067930182),(1693,11678351515),(1696,1564844),(1699,131398552559686),(1700,1040435979876712583),(1710,123155436830816),(1711,9261310487120478986302),(1714,6241755204),(1718,572024227247915055),(1720,9445602264933595562144),(1722,136349576364152),(1726,1139534415279685777),(1727,1117016417612955768),(1728,139103322103968),(1730,1116971880478941217),(1733,139100838846637),(1734,2150175607069896720337864199553028),(1735,35736879661073),(1736,140204712984807),(1740,614085362469514625425823940728),(1741,4362256401),(1742,140204511453359),(1743,9150233644883486933057),(1744,896317492863058052),(1745,138548599619708),(1748,120407261872268),(1750,571992889958408224),(1752,722987208486467894123423760388),(1756,125908712800453),(1759,1044962118687047830),(1760,37480611406062145702838309),(1761,6510133265),(1764,136904834859108),(1766,6509723665),(1767,1076464776895651990),(1768,140204713025767),(1769,102266125279367),(1771,1153045214363582624),(1779,77380034150447230279761988),(1781,999893686014886030),(1782,140752589619408),(1783,8191250689517230932103),(1784,127005942448278),(1785,4362240017),(1789,127005539819670),(1792,1062963875027648657),(1795,17181941934),(1797,138001461330070),(1804,9445849982155896750200),(1806,124807321944214),(1810,140754468757692),(1815,8560329674632410701911),(1816,2150185501824687082370019671310342),(1818,122106193731489567527501856),(1826,10847144911643017789445),(1830,140754468790439),(1832,53330676531260),(1833,116011228922022),(1836,1318934),(1838,5838733319),(1839,1035907085978312785),(1849,16980386011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733475 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe643ba85bb15e5 0x7c5c0848113ce 0x32c06c80e5003a 0x223213ec4e30ed6) (w 0xfec154829f02f2 0xaa6271833304e6 0x4640438345020d 0xccc15c82a904fa)) (q (w 0x2e3c620427d8692 0x7408280730062 0xd2419980d90232 0x41c04183448233) (w 0x47415a422f845e 0x23ac1998273045e 0x47c15a422f8232 0x9cc4758119045e))) (q (q (w 0x48419f83448233 0x1d4053411f820e 0x27b2053c33f1a82 0x6c40fd893b0aa2) (w 0xd2c1a681bd0366 0x196c5a38a19150a 0xf9c0538129097e 0x4b408f80f11882)) (q (w 0x1dac3bb82b9007a 0x1df40b4861b0666 0xa9c081812f0efe 0x1dd417282f0814f) (w 0x20a423f89e7024e 0x7400f80e51702 0x46405380cb01b2 0x1df4199834904fa)))) (q (q (q (w 0x1dbc3bb877f0ed6 0xae4081812d02f6 0xa9c099812f02d2 0xe6c15140a78522) (w 0x276c2e388208233 0x9d41a283170bda 0x6c40a98187053e 0xf413983330366)) (q (w 0x208c09781770572 0x4cc0b480a70206 0x1efc29e888c823f 0x186419987bb0c9a) (w 0x208418b85690cb6 0x4b408f834d10a6 0x207c08188230572 0x4cc0b482bb014e))) (q (q (w 0x84c14a8c14823f 0x78c2d2806d04be 0x207c18b8569128e 0x112434e417b8576) (w 0x1d84078807b0032 0x97c56180710212 0x1e6c4a3831300da 0x4bc0bb811f097e)) (q (w 0x1c609980a7025a 0xb941a786cd0f7d 0x201c26681270666 0x12fc0bd882100e2) (w 0x5dc15c803d023e 0x208c40d87e7025e 0x4cc0b480a70206 0x29e34188a680e3))))) (q (q (q (q (w 0x2fea081c9f70c99 0x133409341098cee 0x49e0a18bf6823f 0x1c1a0b4c6770c6d) (w 0x1264480417b9626 0xb2457d422f807a 0x38bc01e42759546 0xa8e3c0875084fb)) (q (w 0xf840b083650fe1 0xa9e3a883d507b6 0xa9c64b88970b1d 0xdfc1c281610fe2) (w 0x1d441ea83e107b6 0xaa61bf87ba854f 0x1d7466f892b0ec1 0x15741518749054e))) (q (q (w 0x1212151c37f0706 0x37413f42a789ba 0xb2626f833684ff 0x31720bbc12f02ed) (w 0x31408542db804e 0xbc61e984ae8217 0x1c52054c1410151 0x161446c43378b06)) (q (w 0xfee2c18ae68737 0x45a048c21b0121 0xce434b4117818a 0xce630d8d6c8437) (w 0x9a2102c3a50409 0x95401e4269879a 0x95e12b803c84ab 0xf212cc2590079)))) (q (q (q (w 0x5ac01e416d82da 0xe962bc803c82d7 0xf2200c56f0079 0xb0401e440b8ae6) (w 0xaf615e803c8583 0xf2132c2650079 0x16c01e424d849a 0x16602c803c80b7)) (q (w 0xf20b8c1710079 0x65401e42b98572 0x65e0cb803c832b 0xf20cec19d0079) (w 0x5bc01e419b8336 0x5d60ba803c82df 0xf20dfc1bf0079 0x71c01e41998332))) (q (q (w 0x7360e6803c838f 0x69a01ec1c90079 0x6a40c041a78352 0x5f60d4817c8303) (w 0x17a0bfc1a902fd 0x6a402e405f8352 0x6a60d482c680bb 0x21ea0e4c5851421)) (q (w 0x1ab43b042c786fe 0xb1e16381330827 0x107631482cb09d9 0x107e17988f10379) (w 0x214c5a38223083a 0xc0c27884bf0eae 0xe0c1c083750e72 0xb1c6338ca50546)))))) (q (q (q (q (q (w 0xf541c1837f0552 0xe9429283db07c2 0x1eea154c56b0ebe 0x24142a1820b02fa) (w 0xf6c1f0837f070a 0x5cc2a142c78552 0x9fc15e82ae87ab 0x11bc05a828d04d6)) (q (w 0x82c23983830652 0xdfc1ea854302a6 0xf841ed8385120a 0x3dc3a4441d8552) (w 0x150c2c98153083a 0xa8c1ed83e1120a 0xe141bf82a907aa 0x66c2b240f7858e))) (q (q (w 0x150c105817c8553 0x9440e6420b8a7e 0xf562d989c8858f 0xc1a1edc3a50a85) (w 0x1c0a183c38306fe 0x39441ac82190f42 0xbbc39c818503e2 0x6160a982a30266)) (q (w 0x61407b849f08d1 0x19443b0838306fe 0xf862ae828e830b 0x164c31e85ef10c9) (w 0xf861f081530a8a 0x158220ec5770415 0x1d5c1c285b90702 0x11061bf80ae8703)))) (q (q (q (w 0x33243d0803f0c15 0x11de0ae898112f2 0x15ac0d788e50ebd 0x82c17982eb050e) (w 0x2dc23b874307c2 0x1ce41ba80e901ce 0x262c22b838506fe 0xaf4159447f8546)) (q (w 0x2b2c3af832f0336 0x1ce41ba83d10d46 0x341e044818196 0xa1c0bd84810862) (w 0x3a407383df016e 0x360b182a308fe 0xe020b1ca8f0ead 0x18e429843818816))) (q (q (w 0x1216146828f0be6 0x341bf85090fe6 0x120407344898546 0x1214240c0b9016e) (w 0x2e24006847f096e 0x121624484310546 0x3a20b1c4c302c5 0x34cc17281630902)) (q (w 0x122421884850a0a 0x9441518b89001a 0x3dc3a1400d88fe 0x2f3a006c00d01ef) (w 0x58e0d981af0d52 0x1ce4240c15d0f42 0x3dc00681310546 0x6544e140f78e92))))) (q (q (q (q (w 0x37419782b306d2 0x99c07b8485857a 0x340968131003a 0x12e4653400d8e92) (w 0x262c71882f5016e 0x1d7c28f89b316be 0x394410c817b0702 0x6141ed874306b2)) (q (w 0xbbc23f81f70eae 0xdd427b800d0266 0xa8c1c2837f0e72 0x12d2006c4130882) (w 0x81c19b40f789be 0x9b43ca87570672 0xa3c0fd83f3003a 0x106c0d18df30516))) (q (q (w 0xa8c39c837505de 0xdc200ec00d0eba 0xcbc0fdc251057a 0xdc6147815d040f) (w 0xdbc11b8cc904a1 0xdc6197837105ca 0x82c0be85d70a89 0x1d5a12ec25104ba)) (q (w 0x164c2ea81bd024e 0xa3c0a985430a8a 0x1d0c12e836f05ca 0xe141bf832f06e2) (w 0x1d240a1868f0546 0x2d4207401d803a 0x2ab471a401d803a 0xe0c2344143825e)))) (q (q (q (w 0x181c006837f093e 0x18c43fe425d803a 0x301a12ec74904ba 0x1714509837199fa) (w 0x1d0c099815d1316 0x1ce41ba8383883a 0x343ae838506fe 0xa8c12e801d0ec2)) (q (w 0xb8a207c0270ebe 0x141c21883d10dae 0x1d5c26389890972 0xeec1cf8bad18de) (w 0x4cc39c8375081e 0xa8c00e876104ba 0x343ae80270ebe 0x9c3af83830582))) (q (q (w 0xe141bf873906ea 0x1d8412e800d0eba 0x221a171c2a3003a 0x1a7c34d86b311ea) (w 0x262c3a787ed016e 0xe0e17781111cba 0x221c12384b90869 0x1bd434d86a30dce)) (q (w 0x5ec71880b9016e 0x144c10c813305de 0x26cc1c0875e881f 0xe0c1ed8743081e) (w 0x61428983730432 0xb8c0fb89110eae 0x1ce41ba825d0266 0x1d841c2837f0546))))))) (q (q (q (q (q (q (w 0x36006875d003a 0x308c3b081331121 0x1d2200ec00d0576 0x1ff4006801d09c2) (w 0x61654185c8803b 0x34d422887c50eb5 0x9764b2839f112a 0x309a171c00d060d)) (q (w 0x4b426b43078f16 0xdd615b86791122 0xd9e0388e5d06cd 0x320a1bfc45b08dd) (w 0x51c50643818062 0xe0e0338265028f 0xf60cd840b0079 0x16845cb438584ca))) (q (q (w 0xb1e15e82c687b7 0x1a412b805b0141 0x1ec02d88b480d3 0x103e0a080a1013a) (w 0x412009c01300b9 0x4c151802901de 0x1fc0f7807b0282 0x1164107806a8027)) (q (w 0x32613980c9053e 0x2394107c9711955 0x5742fa826f04da 0xb944168bc71302) (w 0x1ffc41f82130a8a 0x32410881f11026 0xac0168029191e 0x4c45a80a1003e)))) (q (q (q (w 0x20403d80a1081e 0xb8a009c141013a 0xacc4c1807b8332 0xb4204ec2c11c3a) (w 0x178a050c5fd0186 0x16c443940c9874a 0x96412681ee8283 0x115c1c98a308427)) (q (w 0xb4624d83f88547 0xfe605a8d070fb9 0x94434783a50bd1 0x27aa207c4450b3e) (w 0x5f4270425b84b6 0x32fc6b84413805e 0x323c0a4810101f6 0x1a3c19484130a8a))) (q (q (w 0x103c222840300ea 0x2d6a03ac59f0722 0xe4470040fb8e22 0x1e2080c59f088e) (w 0x1aac1bf801d0076 0xbbc370833300e6 0x8840538847155a 0xb841ab82e50596)) (q (w 0x1034122812f1076 0x100c031808f0126 0x4bc12284450b3e 0x1f741c881010ef6) (w 0x211a031c49d00ea 0x54c0b98b7107f2 0x24142a385f9191e 0xf5c1e9859f074a))))) (q (q (q (q (w 0x18c03a849d0722 0x1d60628d7480c7 0x1e61a4825b05c5 0xb8a014c02900b9) (w 0x6840d281ef01e6 0xa2c0108166811f 0x1b64175826d0f42 0x2fc17140938d8e)) (q (w 0xfc65540f3818a 0x1e3c072826f19fa 0x4064c0815d1952 0x1f4a122c04101c9) (w 0x31424642cb85f6 0xdfe13281ce85f7 0x14840bac175130d 0xe544d343918802))) (q (q (w 0x36845d5801c87af 0x30c51486d487f3 0x26e224809a8803 0xff47038caf05f1) (w 0x115c0088469072e 0x4633e88d50aee 0x2cbc49180c50039 0xff622b8b84872f)) (q (w 0x115c5c2804b1739 0x8a40d34403804e 0x9ec06b8985055e 0xac445281cc8453) (w 0x6540f741cd8566 0x3bc6e9801c881b 0x103e092812901da 0x902209c3e90e2d)))) (q (q (q (w 0x2a7c2a1424185d6 0x331c290856b030e 0x10d602c8b54883b 0x27e400e825700da) (w 0x31ba12bc1390692 0x16c1bf44478776 0x25e190809686ff 0x1600280b70fd1)) (q (w 0x21cc5a3871b15b5 0x186c28f89cb0cb2 0xf6626383d888d3 0x11fe2b484e71515) (w 0x238423f86531949 0x2b3223fc8210ad2 0x32c4ca44899b72 0x2d740188a38891b))) (q (q (w 0xc445e283c50b3a 0x65c2684031816a 0x14746f341978816 0x102c2de8197049a) (w 0x5f601b817c878b 0x123e26e8bdf1821 0x2c041e0888504b9 0x124628f839f16b2)) (q (w 0x16e416c890915d5 0x199c211848e85b3 0x137422b84970506 0x108e0a48c648507) (w 0xb8a247c1490b19 0x5600d8019002a 0x6622285a70bc9 0x246200dc49701ed)))))) (q (q (q (q (q (w 0x125c59d40f7857a 0x114428c8ba88947 0x52257c84d0bea 0x12ce5f58dd709c6) (w 0x11821edc16f07b5 0x17fc00682b5018a 0x21c04185f90c02 0x16f40d082350466)) (q (w 0x11861978349091e 0x5bc2a044b58946 0x7340b6807a82df 0x7360b5857480f7) (w 0x22b2260c1710539 0x134615c819901be 0x73615c83150399 0x1d2a18ac5f31b61))) (q (q (w 0x203a26bc1670d92 0x249c04944a5894a 0x86412386e70de6 0x144c488837302f6) (w 0x11fa0bdc13305de 0x20da23fc8210cda 0x135c47b44d9866a 0x1b4449a801489af)) (q (w 0x20400a44e38cee 0x143610f819089cf 0x2b22288c1390ee9 0xcdc0d145318cda) (w 0x135c3d0453d8482 0x2e4381861f0a83 0x1b9c12384390a7a 0x1bec1a982190126)))) (q (q (q (w 0x24e177813306e6 0x16e40cd885d16f9 0x111400a44398816 0x27c42fc82d90b52) (w 0xb6653a867709ba 0x23b415382590031 0x66c2b185f90cc2 0xa9e33b840b0b72)) (q (w 0x67402c80db19ad 0x84c48340db8762 0x139434c887d1642 0x19dc53a840b0b72) (w 0xd046e788fe833b 0x6340d843b183c6 0x14f62698a4489bb 0x122a2a1c22b034d))) (q (q (w 0x3742fe887f0c06 0x283c14f448b9666 0xc4c17445458186 0x136026854285d3) (w 0x1f7a189c5b509c5 0x7f431d43318662 0xd0c18941fd8c7e 0xb5432743138cee)) (q (w 0x374462580150032 0x16e433b866f029e 0x247c57b401994ea 0x3b4006414f8732) (w 0x1bc02c805b020a 0x10d2006c2651812 0x80400a82e300de 0xaac0288494886b))))) (q (q (q (q (w 0x1940a7870880a3 0x10d2155c0e701d2 0x80c28444358272 0x382c0ba8aba8407) (w 0x17040ca835d148e 0x5d61d28a8d03d2 0x154a0f4c0c50649 0x9e42d7865f0a3a)) (q (w 0x5d448981ef0cd2 0x5d622b833b144e 0xd760e983fb03d9 0xe940ba85a102dd) (w 0x23bc28e851f105a 0xe641a18a8d106e 0x5be22b80dd0606 0x14b447784ab0a21))) (q (q (w 0x7b401084d70a52 0x1c0c3d082410c3e 0xd641a9821906e6 0x4b41a1865105de) (w 0x846e18a548043 0x4a41cc84730502 0xd0c22b83030386 0x1502010c16f01ba)) (q (w 0x253447787030a3e 0xd4c07480b906e6 0x166c3e982ef0812 0x4b40b780211032) (w 0xc0c1cc81c30252 0x115c328834301ba 0x8621c84730502 0x115c2e6884f0929)))) (q (q (q (w 0xb8c06184c082df 0xae4268816f01ae 0xa0a010c02104e6 0x102c16c4115822a) (w 0x19dc5ba84a3022a 0xec40d340218042 0x2ccc43f85fd00aa 0x6a422b80dd0606)) (q (w 0x122a08ac0210c0e 0x840d481150686 0x26418141158c0e 0x4562cd81148133) (w 0x1541d8848b034d 0xc0c599887f0bfa 0x1c4202ac34301ba 0x45ad80bb0d6e))) (q (q (w 0x39c15580a5029e 0x1c292807101d2 0x10aa0b7c02108e6 0x14c1db8dc314aa) (w 0x37424a83430732 0x11cc473827308ae 0x4540108ab102de 0x1acc45c8ae882df)) (q (w 0xefc0d881af0d6a 0x53c000803f0176 0x250c07382ab014a 0x13843e9807101d2) (w 0x20843f3881b08ae 0x5bc01081150f6a 0x30ea010c4f10d5a 0x139c04f40bb8336)))))))) (q (q (q (q (q (q (q (w 0x5204fc1391812 0x994604809f0886 0x53e0ca8a1c822b 0x5be32b89490cb9) (w 0x520bac32d03c1 0x48427780fd08ca 0xc6419f807f128e 0x28ec09c80dd060a)) (q (w 0x1a742778dea81fb 0x4e406e84430102 0x10dc27e86f88433 0x17ac2a942838986) (w 0xaae1aa85b1073a 0xcda16cc0ef0851 0xa32196c9a1178e 0x10421d8c28b1b82))) (q (q (w 0x56c1fd870f071e 0x23d43d08bc70e9a 0x74c13681ed05d6 0xede25b84b90c36) (w 0xacc0f882790819 0xcec207440d855e 0x34219dc06700da 0x4e408a441189a6)) (q (w 0x10ae2fe864c822b 0x8c654686530461 0x2caa245c4ab0ef5 0x2c1a260caf90992) (w 0x28ec52d87f10756 0x20ec26043ab87ce 0x86421a44c18ff6 0x1dea21ac34904ca)))) (q (q (q (w 0x138e21a84d7933a 0x212409984a10986 0x10d424544a18462 0x128426083ef1476) (w 0x8c442481330c66 0xea437a87128917 0xe2e1c5848a8753 0x122e02c819919ad)) (q (w 0x1dec21d88db1599 0x3e609480f90272 0x37418183990386 0x212422b84f10686) (w 0x138a21cc8490872 0x128609984bf09d2 0x3e2260c2970aad 0x12541cc81c316c6))) (q (q (w 0x3e622b80dd0942 0x169c2f483f710f5 0x2d8c36043f794b6 0xf40168acc892b) (w 0x333400e80c502da 0x3746df825907ee 0x102c099819b0692 0x3e6348845701f2)) (q (w 0x13dc1a384390ca2 0x111a1c5c38b108e 0x8bc1c543f78582 0xc74206858a8717) (w 0xaba21cc353081b 0x111e6a081ef04f2 0x115c02ac4f100a9 0x23e2250c3470352))))) (q (q (q (q (w 0xd643a28dad047e 0x4cc250884908aa 0x12863fd883b05de 0x1bac2fd80511c15) (w 0xd0c06e81db0cca 0x1282028c673004e 0x12861c584b90a66 0x30520fcc4ef03f1)) (q (w 0x1bc22480b5169a 0x4cc26b80e90272 0x89e233822689c7 0x211c25f84e314b5) (w 0x138c00a44e78942 0x28ec09984d7158a 0x13241d58af889c7 0x2a3442484e30986))) (q (q (w 0x1fec41d883509ce 0x128442384570266 0x128454688468757 0x10b4025805c89c7) (w 0x21c22185c3013e 0x3054244832504a6 0x1e1c415404b9476 0x226c566804b070e)) (q (w 0x139c423813309ae 0x12e1c584a10756 0x132457c83ef0785 0x212402584c309f2) (w 0x1fec41d84e709c6 0x1ee46e4404b8942 0x19f4597890f016a 0x25640be853e864b)))) (q (q (q (w 0x5f62ce8b730bf2 0x12841c58325106d 0x1e22192c04b004e 0xb5c05743ab852e) (w 0xe5e008839685af 0xc941c582d70095 0x1c7c0fc80ae864b 0x12641cb438b905a)) (q (w 0xc94250804b0716 0x19f42bb817c8097 0x146278805082fb 0x276425180ff0c91) (w 0x78c0be82d7102e 0x206216bc67d1c0e 0xeec4874325866a 0x9c192867d05ae))) (q (q (w 0x7e440b42d78096 0xc9459a856c864b 0x2cbc05a88c108e6 0xc96177871f015e) (w 0x22400a84451bd9 0xcd624d82d10d12 0xc961498325045d 0x8a216bc04b05ae)) (q (w 0x251a00bc027002e 0x4e422e84e90132 0x1a0c07f84a28133 0x1fc207fc9d90c92) (w 0x142c222843f010a 0x12c40f84970a92 0xd4258408585ae 0x115c042883509be)))))) (q (q (q (q (q (w 0xb5c025881f092e 0x21602c82e28097 0x111400a8a750cf5 0x2eaa084c1090372) (w 0x110405783870bb2 0x126422b80351246 0x2be17980c6806b 0x31e1ce83a30d79)) (q (w 0x135a0dcc7810fb9 0x941c742298262 0x263c0ea812485af 0x35609d80d501da) (w 0x2ca2076c13b0909 0x3b2092c30d028a 0x12c3ee814584a2 0x12fc27c8a4283ab))) (q (q (w 0xe5e6f783028717 0x4ec224806f04b5 0x8a6114877a84b7 0xe5c52d83ef84b6) (w 0x2a0409d8457065e 0x7e4566442d83d2 0x10b400e80bf01aa 0xa8c3f8442d83d2)) (q (w 0x1cdc09480f1084a 0x115c19780dd0606 0xcbc1cb44258276 0x115c2128a8105c6) (w 0x109602587dd0276 0x5fc01c846500bd 0xe4c08989c3061a 0xe609d80c500e6)))) (q (q (q (w 0x296c01c83ef05c5 0x7541c5842d084a 0xd440f804b0fba 0xb5c50a40358692) (w 0x136c1804039871e 0x9541f2407389aa 0xaf4076832f01ba 0x10fc17b87f081db)) (q (w 0x1f7434784230ce2 0xd426f80350096 0x29c2d18b1a8097 0x22400a84450a36) (w 0x29e344849b05a2 0xd601a83350095 0xcbc159814f06d5 0x2b0a025c2bd01ba))) (q (q (w 0x16c00a8a810676 0x1c3409c809f001a 0x1dec25f842f04ca 0xd44a285050a12) (w 0x28ec21a41138266 0x211a0bfcd9f029f 0xd4328817f01f2 0x106a07cc81f0fba)) (q (w 0x44c424417f806a 0x14c4423817f016a 0x207c3ee80f91092 0x96c52d40f9828a) (w 0xcbc100801d072e 0x115c1a4821901ba 0xd4284401d8276 0x7600e877a8227))))) (q (q (q (q (w 0x44e3ee81130876 0x720bfcaa50361 0x207c3ee81130262 0x14244ae8282803b) (w 0xd411888490a0a 0x44e09987fb1076 0x211c46280551091 0x6a422b80350226)) (q (w 0x3e440f801d068e 0x86448b8014803b 0x180c02682b480ab 0x6a026c1c30606) (w 0x1f7400e801b8d1e 0x44e26f894681f3 0x125c08488c31091 0x3e4177801d006a))) (q (q (w 0x3fc00e40f9908e 0x134094401d81f2 0x2440d8404d81ba 0xb0413140f98316) (w 0x15c40fc814c8213 0x53624c83d710aa 0x2144040866b10a9 0x70e59882db05f6)) (q (w 0x720eac22f0039 0x100c04d422f8c62 0x3743b48b850386 0x115c013812d0262) (w 0x115c1178bf90932 0x1520e1c01d0932 0x1da45c284030136 0x9c096813101ba)))) (q (q (q (w 0x53202ac49908ae 0x70c02a80e9016a 0x2cba02ac22f003a 0x2dac33f409b816a) (w 0x32a42ee826b0c0a 0x115c053809b0bc2 0x22459a85230faa 0x8bc02a82df0fa6)) (q (w 0x75400e802708e6 0xa4a02ac01d00a2 0x97c4fc4089918a 0xff204dc4e90132) (w 0x1264013801101ba 0x14bc00e4011803a 0x2062053c0550266 0x44044414d8d5a))) (q (q (w 0x29c02a801d006a 0x3fc192801c8023 0x29c02a80111046 0x442008c01d00a2) (w 0x2864276401d826e 0xc2201ac4cb10a6 0x2b7c495405180c6 0x2eb4262805587a2)) (q (w 0x1f469d40898266 0x2c3c6ba87fd0852 0x1f622180810d3a 0x204441a84c70181) (w 0x10fc70c40a78022 0x12fc06041c387a6 0x1a9a060c0110ce2 0x1fc403b8da90702))))))) (q (q (q (q (q (q (w 0x2d406084451afe 0x1de34781c301ca 0x20d403b844b0181 0x1f74053881f10ee) (w 0x111409340779092 0x39c12d8d84814f 0x127c1a4810b0ffa 0x79c3f880a7103e)) (q (w 0x1f7403b86791436 0x2e442b40778022 0x212426380a781ca 0x4440885490ff6) (w 0x17ec34340c180ee 0x30433c85b90cc6 0x1f7427b849f065e 0x86a060c0770022))) (q (q (w 0x2cdc29a81c300ea 0x1a3c008846104ce 0x30440f887700eb 0xda203bc7dd00ee) (w 0x654060c13b1386 0x32c12882bd0566 0x49e3ee8077065e 0xc3403f815713f1)) (q (w 0x99c584807d1386 0x131c63982290b5e 0x204427b832f1092 0x37343bd41578276) (w 0x42c3f887fd04b6 0xd240ab8a1b126a 0x4427b849f065e 0xdbc60785ac83ab)))) (q (q (q (w 0x24d43f885350612 0x4ec1a481571436 0x127c19781d5016a 0x1ff20abc01109ee) (w 0x75608587f104b6 0x48403f80f503dd 0x1fe0ea80f1024a 0x99c09f834900fa)) (q (w 0x131c63982290b5e 0x211c0ab86791092 0xcbc06581270372 0x127c3ee881100ee) (w 0x8ca07ac01109ee 0x6846fd82350c02 0xcbc1b789c30b7a 0x10a410d41218276))) (q (q (w 0xcbc1338b3701de 0x16ec03e41258276 0xd2409d832f00fe 0x131c5b6407f824a) (w 0x444088849024f 0x48403f877b0cf2 0x13dc24f80f5024a 0x1f7400880770196)) (q (w 0x1a3c2118d9880ff 0x57462b83a681eb 0x18c4158c0f0a3e 0x13946bf844513a6) (w 0x1a3c41a81c301ea 0x21dc34781fb00ea 0xcbc065807f103e 0x123a03ac7dd00ee))))) (q (q (q (q (w 0x66c0e34077824a 0x2c8c546407f857a 0x48642480f58ca6 0x1fec044cb890111) (w 0x4cc00888111076 0x64c08a413b80ea 0x14c2fc8420827f 0xd0c61d856310ba)) (q (w 0x3a20abc5b90336 0x1e2c21b83d115be 0x131c72e81b98a0e 0x4840eac13310c2) (w 0x1fec423876d106a 0x4403a88111076 0x33c09d4121903e 0x44408881f18be))) (q (q (w 0x15209dc0750242 0x4ec72e8507086e 0x20ec3fd8bad10c2 0x48409980111022) (w 0x11b202ac075103e 0x20043f84121872a 0x2754415413b9afe 0x11142f283a50b5e)) (q (w 0x93409d85a3155e 0x1543418e070386 0x2044423876d106a 0x2e7c41541fb8022) (w 0x168c5f58caf00c6 0x4f40e1833f0276 0x7ec0d48e070d06 0x211c3b68683106a)))) (q (q (q (w 0x4403a83471022 0x83418d406380aa 0x1a9c6d483b50c5e 0x70e19f8bba8277) (w 0x2d41a4813b027d 0x95a09fc075068e 0x1fc2034c9f900d2 0x41401680f11162)) (q (w 0x51c014805d0422 0x97c4c9806d0102 0x4fc0068d7e80bb 0x2dc34f81430ef6) (w 0x397407480b50172 0xbbc319883b0ff6 0x1d40318055027a 0xe0a031c0111022))) (q (q (w 0x34e0698d750326 0x64a034c13d00d1 0x1a46bf8c090692 0x1dec225826501a6) (w 0x4f403a8063025e 0x1394189406380aa 0x154031884900d3 0x39743b380e880c7)) (q (w 0x112c09e805c81a7 0x35fc09181a680bb 0x35044fc8df10566 0x112c09e822500ba) (w 0x39405a81048247 0x19c5a681ef01de 0x32c06c8d7500ba 0x4bc3bd844b0246)))))) (q (q (q (q (q (w 0x20ec3fd813d01a6 0x6a402a80111022 0x17603a834700c6 0x174424806900a9) (w 0x1760cd8dbe80ab 0x18e1a982430b15 0x1dea03ac33f03b9 0x1844094105854a)) (q (w 0xb8c0cc83e28247 0xb8a0a3c349027f 0x444253419381b2 0xeb20d3c507175a) (w 0x1f5a0eec0550022 0x10320fdc02705fe 0x12dc38c83531262 0x4cc1aa82ef0972))) (q (q (w 0x83617788c30c36 0x16c0338da90229 0x50c3b781390423 0xf4456f803b0eba) (w 0xbbc25c84b70e32 0x2d430d83550692 0x48c0ee82c1041a 0x203402a80271016)) (q (w 0xbbc46180110fc6 0x154008812303ba 0x50c23188068287 0x50e00880550776) (w 0x440a183f71029 0x23f4405414380aa 0x1540918143004e 0x26c2106c1dd0022)))) (q (q (q (w 0x76c00a8db9191e 0x86e33981e70686 0x1d7403585a70145 0x5401d844900de) (w 0xd240ed8139148a 0x1843f181e70686 0x1dbc00880550ce6 0x2d405b82a501ce)) (q (w 0x83440a898b1256 0xbbc1a381430266 0x4402a812303ba 0x15dc642880880c3) (w 0x48c177849d1336 0x201c344814303ba 0x186008805500c2 0x1541dd82c10c25))) (q (q (w 0x1d403d844680d7 0x21203ac265039e 0x1d603a807b80b6 0x1d406c821105c5) (w 0x2161a4876914aa 0x2954062819300e9 0x49c1a48769010a 0x1541dd80110582)) (q (w 0x1a2c3e980610fc2 0x21602a806b0ce6 0x4f4091c4b30a29 0x50e3448127893a) (w 0x1ae2042c055010a 0xd2403a41dd95be 0x3734065877d0272 0x33aa106c13301c6))))) (q (q (q (q (w 0x2e434f80cb081a 0x131c0998e5d016e 0x20fc3ff820d186e 0x9c0088293106e) (w 0x19f433980850776 0xb04030806b0d12 0x7c04e420d80aa 0x1034157869f0bfa)) (q (w 0xc7407380cb019a 0x20c440c85131cba 0x89616080270fde 0x73a114c48d01c5) (w 0x84c0f7816d005a 0x9e40ca809d08de 0xabc15985fd0c06 0x8a405a8c370196))) (q (q (w 0xb041dd8513063a 0x1a24106822505de 0x18402a808500d6 0x2e434f8438805b) (w 0x32c06680cf01d2 0xb43f3881b01ce 0xb04030806b0d12 0x83404282ef00aa)) (q (w 0x35740628210805b 0x4b40bb834900ea 0x4cc00883bb0582 0x1ac3448673005a) (w 0x1dfa008c08500aa 0x274016c37f0926 0xb041dd82af0bfa 0x2554289831d0066)))) (q (q (q (w 0x19cc00886891046 0x1d6042805500d6 0x1d2016c0330059 0x44411802d097a) (w 0x1ac33986890582 0x222016c0550776 0x77449540758266 0x33c03a85050972)) (q (w 0x210c0998bad005a 0x444aa88031046 0x21403586730d12 0x33aa008c06100aa) (w 0xa2c17582f309da 0x1ae24e8122805b 0x1d600a8db91361 0x1f5c042c63100a9))) (q (q (w 0x34a044c055004e 0x20c43f780110266 0x2240308055004e 0x2740a18818813b) (w 0xb8a04ec055004e 0xd6c58b41238076 0xac415985fd0652 0x32c5208a13030e)) (q (w 0x26d409680e7133a 0x19f403082bf0c12 0xc640be41cf80aa 0x167402a867d0c9e) (w 0x21840dc417d8022 0x351c4ed41b9898e 0x4c43b481dd84a6 0x61c0c68e070372))))))))) (q (q (q (q (q (q (q (q (w 0x1f640be87d51426 0x15433e81cf0f9a 0x18400884c7073e 0x16cc01641b9813a) (w 0x31cc2d881a701c2 0xe7c2418991098e 0x1f343ec87df098e 0x27403081b9010a)) (q (w 0x2140a187d2805b 0x752016c055005a 0x2162638bbd157e 0x2140be8127102d) (w 0x19f4030809d005a 0x574479412780aa 0xb404e8011024e 0x69e0358816824f))) (q (q (w 0x1ac0bb81dd1c0d 0x5f40d38a13030e 0x15433e8127025a 0x2740168085073e) (w 0x2344426406b80c2 0x47c24182ef01c2 0x1ac14982ef01a6 0xb4042839f00aa)) (q (w 0x1ae0308011013a 0x18408fc3771145 0x22bc3968826824f 0x214093806b1036) (w 0x18402a839f005a 0x182417e402d813a 0x2dbc072406b857e 0xafc6e6806b1426)))) (q (q (q (w 0x1a2c030832f00aa 0x14dc00a406b80aa 0x2c6413c81ee810b 0x1e1c0c38387056a) (w 0x2d3404287d51426 0x295400a844900de 0x19cc0f3834303b6 0x32c03587e10ed2)) (q (w 0xb402a8dcd01ca 0x1f52035c0610022 0x21631887e10436 0x9e40738b3706d9) (w 0xcbc15982ad0196 0x16da04ec68b057e 0x1bd43a989d50dfa 0x214509818b031a))) (q (q (w 0x154016806b016a 0x1ae03080110112 0x9c1bb88a30fdd 0x2062042c05500c2) (w 0xf72044c02703f6 0x5a43ea417785fe 0x5a60bb87e10fa6 0x284c0c3809d00a9)) (q (w 0x1a43f0409d80c2 0x5a404e87d3005a 0x154042806b0112 0x2d4647406b805a) (w 0x79c03a8db91256 0x19cc035834303b6 0x9c412802d1072 0x3974655408580aa))))) (q (q (q (q (w 0x2140ae8a651316 0x18402a80270fde 0x21603581330022 0x262c044c1eb01f5) (w 0x2141cf813318be 0x2f1a04ec06100d6 0x1a7c51788ab19fa 0x29940c5818d0172)) (q (w 0x57450988af01d2 0x440358133013a 0x47c0308085073e 0x2062042c061010a) (w 0x154013883900d2 0x208a04ec085005a 0x198a07dc82f0e5a 0x1d42fc851d17aa))) (q (q (w 0x19cc1a181e703b6 0x1d4034881680eb 0x2741cf802d01f6 0x1d602a808500c2) (w 0x208a07dc21f0aad 0x8fc1b8411f8286 0xa4c3c38cc9071a 0x79c0ed80150ca6)) (q (w 0x22bc509815d0686 0xe7c03a811f0ce6 0xb40358085013a 0x49c02a80610022) (w 0x2ff41714011813a 0x204c4338bb4805b 0x2d6a02ac0b50fa2 0x273c59240438086)))) (q (q (q (w 0x1ae12283c080c3 0xea203ac3a30781 0xa1c1f040418082 0xa5c17181af072a) (w 0x11cc22b8a450076 0x3a405b898b1562 0xf0c20380408077 0x2d45668387077e)) (q (w 0x58455880e901ce 0x6ba020c0110ad2 0xa1c387869f0086 0x2ac4213863f0dc2) (w 0x2162af88368087 0x39741d780b71b19 0x2ac44c580e91712 0xe840ad89c4813b))) (q (q (w 0x12dc1e08ba907a2 0x2ac427d84ff0972 0x140208fc09d0dfa 0x1f42093c00301a2) (w 0x39a0b4c81303ca 0x49c0b34177948a 0x5f626f88e8824f 0x62e1d1818d0ab1)) (q (w 0x23a20c6c9d902d1 0x391434d407380e6 0x58442541a78da6 0xf3c25d8a7c8373) (w 0x16041df41cf8796 0x32aa0eac527129e 0x347c14541db8f1e 0x214c1f58a2083bb)))))) (q (q (q (q (q (w 0x114425d41e589da 0x7b4213873b0c6a 0x1e140f5826d0f42 0xbbc0978d9b03fe) (w 0x11ec4e7894e83f7 0x1b7401a8a19099a 0xa140c4800a806b 0x13340d981b1050e)) (q (w 0x186c05b8a191506 0xfcc5c8874c8017 0x10c0f281ed11ea 0x2c30d80b70172) (w 0x1e8464588568087 0x10c0ae84770f0a 0x2dc05c800b083e 0x3340d3874a8017))) (q (q (w 0x39408083f30b32 0x1c9420d8cc10346 0x6260d28d188087 0x272c35f8b4b1441) (w 0x8143c589cf0a1e 0x11a20d3c241073e 0x7542fa842718a6 0xf4405c87c51962)) (q (w 0x8143c589cf034e 0x13a106c965073e 0x1842108c1310876 0x22c410881310de) (w 0x1f4c45f87d08117 0x20e4010880a8427 0x87e5a2877e8437 0x89612886850095)))) (q (q (q (w 0x53c3ba8e5f009d 0x20dc11287d70266 0x1da2027c4571032 0x3b41098225829e) (w 0x39c1de83be8453 0x2dc2ae8387045f 0x8c609980e90172 0x19341518c0b1abd)) (q (w 0xc642d280150856 0x8c406e805d1476 0x66c29d84570452 0x8a6558804f0816) (w 0x1b40068da90029 0x37402e8139016a 0x1f7c099877d01d2 0x3b411488210116))) (q (q (w 0x13c205819b0a76 0x4b402a80e8809f 0x1f4415e89b50d0a 0x12ac3b740559026) (w 0x2d42388729070e 0x204c02a813301d2 0x13c24f8807010a 0x1ab4027c0110c0e)) (q (w 0x15740358e3080ab 0x38941c3842f05ca 0x65c1e285e70bfe 0x381c10a824d0b7a) (w 0x204c09586831012 0x102c02a87e302d2 0x1dfa027c04f09b2 0xe1c2558055829e))))) (q (q (q (q (w 0x1f8409980e90aba 0x3b422b884b1046 0x2052035c0110042 0x102c03588131b22) (w 0x2052035c0110436 0x86c0cbc2a70d5a 0xa04008804f00d6 0x1ae1788014809f)) (q (w 0x8a642580211025 0x44239827d0109 0x1b46d1805c8463 0x112c132801300ce) (w 0x8f451742338816 0x7c42c5806306ae 0x32c067805d0d3e 0x4bc6cd898b016e))) (q (q (w 0x1df2031c40b1be6 0x3dc3ef80630466 0x117c0b082311042 0x11cc042840b124a) (w 0x1082031c011009e 0x21742fc834300a6 0x212a05dc0bb0ac6 0x11cc042840b02ae)) (q (w 0x13c0b080630022 0xe3c117404f8022 0xf7c031c70f016e 0x4cc3a280e91316) (w 0x20c45588c490fae 0xeaa118c59d0a4a 0x29943c087d70266 0x8c4412898102ba)))) (q (q (q (w 0x8c6418804f1562 0x8c611884d91031 0xefc0c3839913e5 0x343c0a98387035e) (w 0x2bfa0d6c59d035a 0x389472680150b7a 0x259c0a88311149e 0xca20a8c7d50d0a)) (q (w 0x362a119ca69061e 0x1da46f882b101fa 0x4c411981a901ba 0x26040c3855b025a) (w 0x440d6860702a2 0xf7c2ad806281fb 0x4cc3a280e91316 0x6b43c98ab101fa))) (q (q (w 0x37445d8bc680c7 0x8cc0d487d3069e 0x4b44c08cc9030e 0x6b40318041102e) (w 0x8c4008804f0c0e 0x4cc11987d08083 0x6b4404855b025a 0x13c00880410ad2)) (q (w 0x276c3b740418462 0x39346c782370b7a 0x20240ae8cc91c0e 0x1a0c35681690256) (w 0x10602782310082 0xefc1cc81f90a55 0x15ac0f4820b070e 0x10440988370a42))))))) (q (q (q (q (q (q (w 0x48c6554063809e 0x2ee413585190402 0x4cc3ef8ac50692 0x5740c38a650ab6) (w 0x1df4031882d1302 0x13c55888210116 0x18e02088371026 0x18a03bc32f00ed)) (q (w 0xc2020c0411196 0x4cc07e4031878e 0x6b4411882f0ab6 0x104114821b0042) (w 0x2052031c011009e 0x8a410d8063108a 0x2052031c0110082 0x8a403186ad0032))) (q (q (w 0x6600880410436 0x9ec05f808f0165 0xb8c2d080cb08b6 0x56c4c38b9710ae) (w 0x61c0d281af02a6 0x2ac4290856b19ca 0x3840ed4041898e 0x5742ad80a7019e)) (q (w 0x131c20c8041105a 0x11cc00880851562 0x18e06580768083 0x39405a85350969) (w 0x28243ef814900c6 0x11cc04280411042 0x2ac406940638022 0x2a4193806a80ef)))) (q (q (q (w 0xe64445406b8896 0x75417880150b12 0x2dc25f84cd0276 0x39454480a7016a) (w 0x22e2928ab10a02 0x37c412f806d0025 0x1df4225808b0196 0x6a409e8077025e)) (q (w 0x15ac54b8063068e 0x208422f86070a42 0x21402781610082 0x18e008801908e6) (w 0x1de50484b50fbd 0x2e4045c5f5041d 0x22ac1a78101178e 0x299411b812d00ee))) (q (q (w 0x20b40ae8cc90ab6 0x2ac4020882100c6 0x584042845f009e 0x10600c84730022) (w 0x17f44c0818719cd 0x33b441684bf0bf2 0xf1c1988433090e 0x18e42585b90fbe)) (q (w 0x156c0448a711059 0x18c099898b01ce 0x11cc042804f1562 0x640b080411096) (w 0x2104410404f8022 0x214020884b009e 0x4400c847302c2 0x10606a82e28033))))) (q (q (q (q (w 0x6f2027cc6d0c69 0x1f5a031c2f30b2e 0xf203bc80b028a 0x36c171816d00b6) (w 0x1741a4876904b2 0x102c07680dd0426 0x71c015814680b7 0x1f4412882bd058e)) (q (w 0x1dc0cd840b00b6 0x1f32015c28103ee 0x66c076826b092a 0xdf43f787e30bee) (w 0xae30d802b06f6 0x17a42968399175d 0x96460382a9066e 0x174135860103e2))) (q (q (w 0x164c1f980dd0d82 0xc7c5b488c3063a 0x1f4c17788990642 0x102c0cd80ed0d22) (w 0xac3f38819100e 0x186c32886330c0e 0x102015c0110032 0x7a410581f9199a)) (q (w 0x10622b85210ad6 0x5744bc87a103c9 0x34740d8405b883e 0x109a03bc61b1506) (w 0x2ac40fb81e5076e 0x2e5a047c077083e 0x1e840f681530b26 0x107c02d81e5102e)))) (q (q (q (w 0x16e047881900ee 0xabc1f9826b0659 0x2da40d488c3063a 0xd1c1778899063e) (w 0x186c30380dd00b6 0x6400880771562 0xac140808f100e 0xd7c3e8402b8032)) (q (w 0x2fe01586ad0167 0x14b47188245077d 0xce4287828f066e 0x230c30d8b6907e6) (w 0x9fc02e40d385de 0x35620583db0722 0x12ec1e68b13125d 0x202448586e30e76))) (q (q (w 0x202c44c831f01aa 0xce41f986ad0fc6 0x2fc1778b691186 0x13dc00c861b0502) (w 0xd342ad402b8056 0xfcc18f83371992 0xbbc5b488991186 0x2ac420f8077017e)) (q (w 0xae00c861b0056 0x2fe287824103c9 0x3040ca8e5308d5 0x35612882bd065e) (w 0x1f4c38e840b19c9 0x85406040db8fae 0x206a060c32f057a 0x35207ec58518e6)))))) (q (q (q (q (q (w 0x94406080bf016a 0x181c24f80fd01b6 0xac23980190022 0x1e3c34d80348183) (w 0x33402e83db0faa 0x1f3453180cb019e 0x394120850f0816 0x109a01ac0f70fae)) (q (w 0x288206ac1ed1572 0x7f206dc4ed14be 0x35406d82f311ba 0x35630d84cb099a) (w 0x16bc18e80cb0dbd 0x29e5a38853014e 0x158c2b38c79191d 0xe840f5804481b7))) (q (q (w 0x8841f383d115be 0x16ec5108015043a 0x4ec06d80b90b5e 0x12fc26584cd01aa) (w 0xd405a813d014e 0x1f5c38e87cd0816 0x30427b80f714c6 0xd601580190c66)) (q (w 0x2fa022c0fd00b5 0x2e03b8ab10016 0x16140e783231441 0x11427b800b03be) (w 0xac00c803500ee 0x34c37d87e68017 0x37cc2878241030a 0x186c177834714c6)))) (q (q (q (w 0x205c1c88d5c806b 0x66c0f8890b1b7e 0x2e4440c858b0816 0xd1c531889903ee) (w 0x2da417788c307e6 0xd601a8bd10c36 0x17d45448cb311c5 0x162c1b9853901c2)) (q (w 0x226418f80d31722 0x230c1f9834714c6 0x11630d8b6905de 0xd601a84f71562) (w 0xd4558808f0089 0xac005834714c6 0x843e8400b8032 0x3b440a402b8fc2))) (q (q (w 0x44015840b0dca 0x844240882e806b 0x210c01584570082 0x4401a81350042) (w 0xd400d8822806b 0x6401581350042 0xd6008800b0436 0x84401e807b0efd)) (q (w 0xcc02e834904b2 0x102c010845701ba 0x20542dc80ba807b 0x86c205819b007a) (w 0x84411403d8022 0x4401e8041900e 0xf6008821b032e 0xd244178e1d0075))))) (q (q (q (q (w 0x3944073855b063a 0x8417788230266 0xf4356801101ba 0x4e4065824e8077) (w 0x4cc40480e70ec6 0xd0c24f8807190a 0xec40a876f1082 0xb8430381a90436)) (q (w 0xd401e834705de 0xd6008800b0032 0x94441c803300fd 0xee41c87e10816) (w 0x94433c82bd1235 0x102c0ab403d8fae 0xec01a8473007a 0x2324454403b8016))) (q (q (w 0xbd44a780b903d6 0x21845c486f707a2 0x206401ec133175a 0xd1c53182ef0fde) (w 0x200c01e8822808b 0x55c1a38a6305de 0x2c00c80450816 0xf601d803508e6)) (q (w 0xe1202dc0691071 0x7ec0e0405d80f6 0x262c05b80cf03fe 0x37cc0978d9b155a) (w 0xcc1a4805d0efe 0x16c27b82ef1006 0x641a38a63007a 0x67400580350076)))) (q (q (q (w 0xee005803d00b6 0x1dd401ec25b05c5 0x79c00a810b0692 0x27433c8a1b0262) (w 0x20c441c88190fae 0x1de0ae816280bb 0x12f417181a51b7d 0x15ac5cb89870b42)) (q (w 0xd2403b882f0a42 0x27408f8131084e 0x1ee42188230066 0x54085844900f1) (w 0x43c50d8773012a 0x1e62dc834312ea 0x594040832b0839 0x1d8c290856b05c6))) (q (q (w 0x1da43ea81890692 0x181c1a180790352 0x4c421380770022 0xb2c04e811f025a) (w 0x181c24f805d00f6 0x2c01a84730022 0x1e4a03cc0190076 0x1ec03c8a63021e)) (q (w 0x64303849f00ba 0xec01a84730016 0x31425e405d8022 0x1a3c2308535024a) (w 0x17402d88410fc2 0x17601a84730016 0x272022c05b0089 0x16e1a38a630266)))))))) (q (q (q (q (q (q (w 0x62440b88df05c5 0x208c1a18349089a 0x181c1a381a9093e 0x332c17140798022) (w 0x1ac5cb89870b9e 0x2f1a035c5210ad6 0x1aa03dc15d0116 0xcc3bf882f0692)) (q (w 0x16c03c807b1082 0x2d405c80b7008a 0xbbc53182e10086 0xec558805d068e) (w 0x64005803508e6 0x1e040a288128017 0x115c10882248033 0x6600c87d10fbe))) (q (q (w 0x28943e982510095 0x6600c8821100e 0x3fc3ef403581ee 0x6600c80b3006a) (w 0x10dc2ca8075024d 0x214c2e98b251242 0x13b435086c91442 0x90414086e10dba)) (q (w 0x104407240358a1e 0x17cc1ea86e10d42 0xee1408a65051a 0xa2c17282bd06d1) (w 0xf5451085f3063a 0x295401d80350b66 0x9046e682510c36 0xd600c800b0a1e)))) (q (q (q (w 0xdf42ab83d50321 0x143c01a83790012 0x64140861b0482 0xe8c03040358016) (w 0x1b84276869f10a6 0x10e1f883c28077 0x130c0634045886e 0x16cc5108b471696)) (q (w 0xd72025c61b008a 0x7b421384b7009e 0xefa027c26d0f42 0x314425b80c70a4e) (w 0x11405c835500c6 0x12c027803b0c36 0x2dc05c83550502 0x2ac401dc61b008a))) (q (q (w 0xd60058019006a 0x3dc01a8145100d 0x99404c8434806b 0x1f442a48dcd0ed2) (w 0x1f4c35687d0808b 0x1ab43e94045808a 0x1f443e680450076 0x6600c800b006a)) (q (w 0x4409a81450055 0xc8451540198032 0xc5426940358122 0x39406880011596) (w 0x53c3b840458d92 0xb9446686490097 0x114001800500b7 0x37cc37086dd0d42))))) (q (q (q (q (w 0xd42001c0190016 0x37cc048887100b6 0x4400c800b1256 0x11c49582810006) (w 0x1bc11340038032 0x2a41938015001a 0x1a0c09e8d7d0896 0xc40988070ede)) (q (w 0xe00c892b1be6 0x28ec15781bf0229 0x20843b880dd0d82 0x1407f88cc800b) (w 0xa2c13580191be6 0x201c0958590800b 0xd4418e80051026 0xc1768a230586))) (q (q (w 0xe00c892b0022 0xc3f386ad0fc5 0xe3a001c0191256 0xf7c11786450e1e) (w 0x1bec728831f0b16 0xa0409980b70172 0xe8c4d98b5a800b 0x28bc022c70f0d3e)) (q (w 0x2dc05c8281000a 0x39a002c0350266 0x7cc14485f30a7a 0x2e400282ed0df6) (w 0x165588133016e 0x1a7c01ac3a316b5 0x162c32280478e1e 0x16e1a98359063e)))) (q (q (q (w 0x188c16984ad01d5 0x1b0c36c826d150a 0x1761a882470dce 0x2d6c1c481410879) (w 0x1a7c1d18075077e 0x172030c70f0e56 0x1842c583510122 0x2dc05c805b025e)) (q (w 0x11602286e080c7 0x114048887106ad 0x1cfc267406b8022 0x18843678ac7031e) (w 0x16cc32e86590bd6 0x4bc1a58061145e 0xa0403182e700d6 0x18e00280b70172))) (q (q (w 0x5da035c2e700d5 0x130203cc0b70172 0xa242f980790746 0x1e6176835903e6) (w 0x12e46680ff0095 0x3403dcd810029 0x12c403876f1ce6 0x90c4668079025a)) (q (w 0x1405a806305da 0x12e00580190006 0x1f9c3f180ff0ffd 0x2c00180050096) (w 0x1b4c62140038032 0x1b7419b83790012 0x25c120850f01a6 0xbbc46181bd07e6)))))) (q (q (q (w 0x25c22a8044800b 0x174030858a8013 0xbbc04b8009025e 0x7dc00280b70172) (w 0x251c00682c88013 0x2d44ec812d0ee2 0x122c20b88bc801b 0xb8c064827f00b2)) (q (w 0x28c132844b00ce 0x201c3b788090692 0x242c556812d001a 0x7dc00481f106e6) (w 0x18cc32883470a92 0xbbc0de85930c36 0xa040018005016a 0xe558800b0032))) (q (q (w 0x16008847f1045 0x143bc821f1029 0x441148df31256 0x210a004c0030032) (w 0x208a006c80d0042 0x12e01080dd02fa 0x16640a8069100d 0xfcc0bd804b8096)) (w 0x2417781a3119e 0x646f98003001a 0x4c0110016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,69824760160296),(2,1008875594085826613),(3,1026874047126208553),(4,387345855394676756),(5,835637),(6,69277353599062),(7,1805979735667294212),(8,983093),(9,623989789773328290477172162684),(10,14631420108),(11,1121514517064474665),(12,47283295395880),(13,15101255873),(14,1012721998336620029776056721424),(16,17114521721),(19,2040039),(20,81922811281449),(21,864760405808562240),(22,118757189009540),(24,9334921765302670196757),(25,17047003262),(26,1459222910827814916),(28,11953940561512599298098),(29,2576175535807002399682882729058325),(30,923344036282114180),(32,1008875593884500054),(33,68727664672845),(34,2150190453584585906418743809032196),(35,14942326625446366691332),(36,104465953792135),(37,69277353508950),(38,8486502191233921974313),(39,20771337609743659995706796941416767506),(40,1031448023484498040),(41,109414159106183),(42,9372085518356132986896),(44,117656200675414),(45,21103644623539124326571823252476411908),(47,9664798761),(50,2435204417556077133828),(52,2089185),(53,11602052036813190144074912557594211858814282645508),(56,4362502177),(57,125909182636182),(58,6912868359),(59,309517050082095421552786219024),(61,1139534415414263968),(62,5030626903733235826676344869232760),(66,1035945570361876582),(68,3689740666396827901956),(72,69825900978223),(73,311998672742938943356127322152),(76,1035948325248303249),(77,1035948325248090257),(79,981899079788404872),(80,138000320208948),(86,15504023604),(87,562979093499682836),(88,1459221260285812740),(94,10000425012),(97,10000310324),(99,262474421489111940856354873365),(121,1220742),(122,140204713115768),(123,15101075496),(124,69825900961833),(125,499956190064197679),(126,1008876143908839511),(127,16980386007),(128,32040260759357277876854804),(129,9335115476716328812708),(130,74958714018885523143622697),(132,136904567357480),(133,119861264629893),(136,1842020080779960352),(137,123709487939729),(139,122605681082501),(140,666602572228517967),(141,314474552821496182661750202385),(144,1130529415048102021),(149,1139536614907363414),(154,117656200593472),(159,869295892951236648),(161,2040033),(165,136901949448244),(166,126458266435680),(172,463926289976598566),(176,16979533911),(179,10773348923201055662084),(181,95118829191208),(183,38387453479834795056046100),(184,90718635196456),(185,125905154768936),(186,314474250737655756293862178860),(187,3173137235846843383812),(188,125905692565556),(191,262462633281643954670584250384),(192,1026915284114505769),(193,59927746158624),(194,314473646126955815360006520848),(197,60480052076551),(198,1013391288341020736),(201,10134634628),(202,11745419304),(204,11208286248),(211,314474552821523209207316652052),(213,19949194669693524028571654),(218,14698610836),(219,563017030140936269),(220,1143983582907146327),(221,69826370871355),(222,69827377856572),(225,1013423727357198486),(226,68726725271643),(227,8560118009300832780328),(228,38085258900412034638692398),(229,8560118003803140194344),(230,139099831173160),(232,846777896961876020),(235,572010484829118496),(238,563009331076177940),(240,37480611406061045989883948),(247,12483674284),(252,125909048418501),(254,68727664771117),(256,118211325599877),(257,307041169856022777004009472032),(258,572025879065714767),(259,140750441676840),(262,314474552821523214156528369717),(264,118211593642001),(268,14430101649),(276,1134976383652405334),(279,3173146261738735419396),(288,68723436593172),(293,14462711280079942778886),(294,11879702568),(302,311992023466405064918792945668),(304,2515281263461055165612601259868192),(306,11879456808),(308,314474552821518707808121888812),(312,55528558764037),(313,1466420),(314,1416267481563032150045984118791972550156320800),(315,12013690932),(319,10134519894),(320,876630),(328,15101255732),(329,138555176222816),(330,101715899752500),(332,8449478081654073696308),(333,563017030543646797),(334,828760198978109492),(335,846774597487591476),(336,846777896022474804),(341,69825901371471),(347,12953526324),(348,12415565864),(349,16711622708),(352,16711622696),(353,29140346839060),(354,136902151184436),(358,84030527453283572114432018),(362,12819341489),(364,932349589020999830),(366,1153045214563803156),(368,35738154770449),(369,9798992004),(372,1031422182813761588),(380,118209446797447),(385,122060220809414),(386,16980091054),(387,1416241616946128259159331978041594020624482310),(388,125908578574484),(389,139101174472756),(395,16980090932),(409,1220660),(411,4021840609816753848364),(412,572025876515356719),(414,140754602811564),(418,12685000756),(420,147),(432,463926292795170823),(433,125906698272808),(434,16980582452),(435,391851105162108980),(442,17114341428),(461,33551455035463848864268334),(466,15638241320),(472,307041168638461093199873425428),(473,126458200178887),(474,120409141018772),(476,77078245444443837413441622),(483,141295700901952),(488,15053020595190753755202),(491,1031443076353261701),(492,572013784035155975),(495,6510190624),(497,106115221471367),(504,68727664648261),(506,77379960255388947599196335),(508,65289927187901868311347320),(509,32946918338680239438708780),(511,5030594717594445920247897218228344),(512,136903627153460),(514,7010483408622471749767),(516,463909248888594464),(519,67102393526067035731165304),(521,262472305868950137101928120336),(524,6308945939),(525,563000535318700052),(531,68725651234869),(547,101166748106902),(554,572025876515348512),(556,14161658060),(559,68177841971287),(570,307041169856085833995996643360),(580,1031444175865364628),(581,891795199323332648),(584,4649142513159855857730),(594,53882311630898),(599,2150190462048136699010205729857577),(616,118206560108584),(617,56631425687559),(619,9150233644883486949408),(622,56628070391815),(624,1581108),(630,3910998008641085620268),(641,490925348289355796),(646,33551602465282556351012870),(652,29140413915141),(674,846774597219033140),(682,7181492294),(707,15101255701),(709,14905541226988472623148),(712,1139536064412590180),(725,562985690569449504),(735,136901815468084),(742,101165137297460),(744,17114833145),(772,16711983297),(775,123708011642932),(794,37782953708079925550268453),(801,314474552821482664165749669932),(805,139105000087740),(809,17114833101),(826,17114800353),(838,11602063208964359474588753244317134586367185371180),(841,1751936540138848260),(842,139103590424753),(846,936843840987472014),(847,1823994134176776196),(848,3318039),(850,9335083923479846879284),(854,1843415),(856,3252501),(861,3252503),(863,262470492037476332793191841836),(866,3350817),(874,136900204724276),(877,1787960941393371154),(878,1783483730447679532),(880,1819512527466643500),(884,1144020420103487504),(886,2662705),(887,3350833),(890,1769950940997263366),(897,4649056922773817245740),(899,563003286044237856),(902,2089179),(903,3318085),(907,262472305868950137102397882384),(912,1751969531729395758),(913,104465551376519),(919,828760199582089268),(920,3318111),(922,1013422626436186257),(926,311992929976338370547801489474),(938,127006345150599),(956,17114833121),(961,139100905914420),(962,8389435469),(965,69825901322327),(966,101166815035444),(968,56627600588807),(971,14497234996),(972,140754468692020),(973,14429610036),(982,37936372719621),(987,140204712501300),(989,14430011444),(990,106115489890356),(993,101167016558644),(995,1026922426577354792),(996,1031425481684066356),(997,16711450676),(999,3173213815732541898756),(1005,35737148137508),(1014,2150098844208105591415721020260358),(1016,1117012568181407864),(1019,139103590686772),(1020,8523849807),(1022,1116972980930379896),(1026,2048766033420227578026672261546020),(1056,17114652897),(1062,56631157776466),(1065,69827377741886),(1068,56631157776406),(1069,9335183005970116821044),(1071,1148519064344625175),(1072,53332153065504),(1073,140199410892852),(1075,16846094484),(1076,103366442246196),(1077,139103254085696),(1082,123708011446324),(1084,262472306053458114634320543810),(1090,56630687965263),(1095,2875675),(1096,12348456992),(1097,1044961020786090036),(1098,311992023466418580665611681858),(1102,125907034955828),(1103,125358352932996),(1105,6912925764),(1107,140754468577468),(1109,55529699647529),(1113,136904768684084),(1115,69825498669118),(1116,59928820097061),(1121,69827377725500),(1123,144295842370696156140246871918623695454214),(1126,138546787385430),(1127,563000534983155732),(1129,572010484829143110),(1131,314474552821518694062750154812),(1138,2150190453584585897409895756611588),(1144,59926940852265),(1146,13429792686745225437225),(1148,551278538441917069414191843611657147613216),(1149,60480052510807),(1153,572010485164728385),(1157,563017030409134125),(1158,1013422079700615318),(1161,140204578291884),(1166,125908175331380),(1167,1237024),(1168,69827377856604),(1169,1769619),(1170,68177841807427),(1172,82473305399348),(1174,999894786331902102),(1177,136347495432244),(1179,1139528366354800704),(1182,56631157776435),(1202,6912925715),(1207,140204511707358),(1211,14496727109),(1213,38388006936217796809031732),(1216,55528894308390),(1225,7674638263316085088398),(1236,60480052543575),(1239,495452589698629654),(1241,56631627087879),(1244,139104932864184),(1249,12953559214),(1253,314470321470415540720478142508),(1254,56631157776422),(1255,69827377602630),(1258,60480052568151),(1260,15101255828),(1267,56630687973398),(1269,7674638256168252833927),(1276,122057334636689),(1284,141302344679488),(1295,7121271972646771007575),(1296,69827377872958),(1303,14905446628856040955950),(1314,3173137230899041058820),(1315,1148548762098712766),(1327,4095636594410358423596),(1330,3557064723),(1337,16912310332),(1344,1117010915222388856),(1346,69825297129531),(1348,69825095983126),(1350,17114833118),(1353,59380540940324),(1355,127558852821167),(1360,6510207046),(1361,572024229395554336),(1362,32038895664264827462058000),(1365,2435204416456364179460),(1368,67),(1369,7181475876),(1370,51133398310982),(1374,32038858743756181790359570),(1376,68725651284027),(1385,14429618245),(1391,1842008535035191302),(1392,96114288681857373589422126),(1396,68726725025851),(1408,6778568709),(1409,56631627382820),(1430,35737282355238),(1436,32040297616812779986280454),(1441,441397847553171506),(1443,69827377872990),(1444,923341288442593425),(1448,127005942497455),(1452,68726255534157),(1453,178127595159556),(1454,130307430326404),(1476,68725986926624),(1481,572025878663061551),(1487,7010591508204513697879),(1492,262471701406067351385574752260),(1494,563003285842878496),(1497,1153061707239112879),(1501,8301967182757513920662),(1507,454896551270432809),(1508,140754602811582),(1512,123153825849411),(1517,8449626707038511038612),(1520,999917878962176135),(1524,55531914207237),(1536,563009333156831302),(1541,8264943077023875334207),(1546,139099899068561),(1556,869295895099048086),(1559,140199679279254),(1561,26391030702085),(1564,32039855025575894637199399),(1593,572025879535558743),(1594,1801492083522560018),(1604,69826371084375),(1605,2576128491667288936085707345477676),(1607,15235317908),(1624,32040076413534073967444034),(1640,17114833085),(1644,69825297096763),(1653,572013783833829438),(1656,1639370194458026028),(1677,549493036112060435),(1679,68726724984883),(1696,1564844),(1700,1040435979876712583),(1710,123155436830816),(1714,6241755204),(1722,136349576364152),(1727,1117016417612955768),(1735,35736879661073),(1742,140204511453359),(1745,138548599619708),(1748,120407261872268),(1750,571992889958408224),(1756,125908712800453),(1766,6509723665),(1785,4362240017),(1789,127005539819670),(1832,53330676531260),(1836,1318934),(1838,5838733319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733475 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1763f180211005 0x8422b821100a9 0x334432583b880ab 0x205431286530686) (w 0x156008822900aa 0x142c387791029 0x156008822900aa 0x4cc04989b302ed)) (q (w 0x17400680b70172 0x2402a804b0022 0x2c00c800300ba 0x8741d840038022) (w 0x234c4e68ceb0bea 0xe7c2aa81a7098e 0x660b088208013 0x640b080f70fbd))) (q (q (w 0x15540d380090097 0x231a004c011073e 0xf6447d88590b62 0xe7c2aa8965098e) (w 0x12c00840558f16 0x15540048055041a 0x21841304009873e 0x12e26381331206)) (q (w 0x368c171890d0915 0x1b4033806f1a82 0xd24132844b0026 0x12c00c81610efa) (w 0x1e2c23981a71be6 0x441cf85550012 0x12e035805a8027 0x2a4c2fa808913cd)))) (q (q (q (w 0x60c1ac81f30512 0x2e44b2804b05da 0xe7c2aa8055041a 0xf0426684128097) (w 0x4bc0708859077e 0x2400980550096 0x261cf85550f16 0xf1c10389370fbd)) (q (w 0x24f2009c4730022 0x12e467828b09f6 0x9427e893d0519 0x1561cf83bf0782) (w 0x16e365870f16b5 0x155c4f3803f0a19 0xa342f985f51352 0xfe1cf855502ce))) (q (q (w 0x12c02a805b05e6 0xe7c00982410922 0x4e074812d0012 0x17cc4d4850d0aad) (w 0x94147828d05e6 0xe7c2aa8001077e 0x140c0ee40018482 0x402d803f05e6)) (q (w 0x61cf82410922 0x4e07481330025 0x4c00c80690371 0x600480110002) (w 0x114420a80fb0391 0x21644f389af0be2 0x1bd41254013873e 0x2e400980cf0112))))) (q (q (q (q (w 0x2ac41cf80090002 0x782000c00b0006 0xa3c13680910586 0x4cc0ad85190366) (w 0x152c5a1400381d2 0x554004c17503c2 0x9bc53280ab0516 0xa040728003148a)) (q (w 0x3a409980f91562 0x154451040038746 0x2bc55284ed0362 0x3e414080030482) (w 0xe07481331b9a 0x2a942f98cd90515 0x782012c4dd09a6 0x9601287ed19b2))) (q (q (w 0xfe0aa82c30365 0x13f401282410c85 0x373409980030782 0xa0401f80e501d2) (w 0x133a001c0f91562 0x1f3c00440258c42 0x3940f0826d0a32 0x3e401f83a30fda)) (q (w 0x1962004cab10502 0x6c42a8816f004a 0x28bc1a5834f0e62 0xe8c1ce87ed0012) (w 0x2ac4140803f01d2 0x134a004c00301f2 0x963f6828b0be6 0x153409b808d0361)))) (q (q (q (w 0x12a438885f70d8a 0x336428c88790162 0x7842d8826d059e 0xc08080e902ea) (w 0xfc14080f9004a 0xf041f48ab101ca 0x2d6a025c009077e 0x28bc1a7870f0f5a)) (q (w 0x3a400483bf0096 0xa0407c80250202 0x2655880e5007e 0x133c1e483370389) (w 0x196c32c87310b62 0xbac30d86e109da 0xc012800905de 0x2ac414080f90202))) (q (q (w 0xf2001c03f01ca 0x2641a480150402 0x37343bf86e90432 0x4d4010802b0a92) (w 0x132004c0110006 0x24411832f09be 0x152409a802b0042 0x4400180e9025a)) (q (w 0x47401487348013 0x27c00a804d13d6 0x137c12f806d1326 0x112c08982190136) (w 0x164010877f1046 0xc0048df30266 0x3a4072812d0196 0x4008800b0a92)))))) (q (q (q (q (q (w 0xe437682488007 0x8bc21d84dd1366 0xf7c1368203148a 0xa0407c80e7008a) (w 0x5fa004c2ab1562 0x31d42fb402591ca 0x6c42a8854f0cae 0x1bd400786e70492)) (q (w 0x94311826d0746 0x2e405b80f90502 0x92426e400f9562 0x1c2c38886930dde) (w 0x13f466c8bc716b6 0x94136800f0782 0x2e401d80090262 0x2ac414080f9016e))) (q (q (w 0x1b844c080468013 0x2dc05c8ab111ca 0x23340c6886a801f 0xd2004c009016a) (w 0x1d1c3a686930e1e 0xbac2138bc711ea 0x2e4007826d0012 0x2ac414080f9016e)) (q (w 0x2d6c2a88ae08013 0xa2438887010bde 0x2a4c0fa8adf0dea 0x23c40d98791035e) (w 0x2e400481d302aa 0x3aa004c0f91562 0x16c425684cf111e 0x188c0dd8e5105a6)))) (q (q (q (w 0xb9c1368a85063e 0x3c0aa87da804b 0x3e41408009004a 0xc41144009816e) (w 0x2a82012c0110056 0x12e425b804f018e 0xa605b8ab1084e 0xa403b8489105d)) (q (w 0x9406e82190136 0x115c41182110efe 0x4d401580210036 0x2400680b50a92) (w 0x2394596401b8022 0x2dc05c8ab1001e 0x1c2c2188720801f 0x291401c80750316))) (q (q (w 0x4cc07383df045e 0x1cc41140299562 0x16401080dd105e 0xb9c1368bc70052) (w 0x2e400d800f03b2 0x44004800d016e 0x9468f8288801b 0x23c40d9823f03ea)) (q (w 0xc004800d02aa 0x145a001c0010016 0x64096812f1412 0xf4410687170222) (w 0x12fc217878b098e 0x2ac445183e9095e 0xe7c2aa83c1110a 0xf1c16e40098022))))) (q (q (q (q (w 0x8ec00e400d8032 0x6cc12083370d8a 0x300467888b90e9e 0xfa40088ab1001a) (w 0x19dc28b400d807e 0x3420d80050372 0x13f4080873d156a 0x10bc074803f025a)) (q (w 0x228c1f484af097e 0xe7c2aa83c1110a 0x160088ab10012 0x1405c825d0111) (w 0x22141f480090026 0xc1cf88a30782 0x600580011562 0xfcc30d8c8b0d19))) (q (q (w 0x6f44618339063e 0xb640f7400391ae 0x204221869d1a82 0xed45a48014800b) (w 0x350420282e28013 0x3c46d4806d00ce 0x323c5ed400b8692 0x2c27a8db913f2)) (q (w 0x27543c589ca8017 0x418b864c801b 0x86404d8488801f 0x4600080dd015a) (w 0x3a410880b50efa 0x4e40984570266 0x2141cf8367077d 0x4c23987ff015a)))) (q (q (q (w 0xa4440940138002 0x4e00080131042 0xe7c07380230111 0x21400dc8a301d2) (w 0x4c23980ad00e2 0x4e00087ff0a4a 0x400984e10fbd 0x1e5c301829e8027)) (q (w 0x760008333062e 0xc0c029879b05c5 0x350422b839503f2 0x1a943dd800104e6) (w 0x2f82011c00104e6 0xb8c22b846703f2 0x9600080bd0186 0x19340bc829510b5))) (q (q (w 0xbe43c180250206 0x8c05e80c305c6 0x9cc011c59d01ba 0x42012c0010026) (w 0x8443b480010666 0xadc44e836a8053 0x3a018c6950616 0x3a405a800f90ce)) (q (w 0x1a1401840358266 0x4c2ce8035126e 0x13dc3038025093e 0x4ac40340318002) (w 0x4c0b080250062 0x100400b83f88027 0x126408482730576 0x5e0008013108e))))))) (q (q (q (q (q (q (w 0x5a012c0c307ad 0x5e00082730046 0x3e0008333001d 0x5c27b849f0b3a) (w 0x207a00bc013108e 0x4c42380170fee 0x119c44940138002 0x32c3c685cd088e)) (q (w 0x4cc2bb88b301ce 0x4c3ef82930576 0x5e00986090002 0x4c011c00106c9) (w 0x44944013802e 0x9dc05e829c802f 0x9600080248063 0x3592018c0010061))) (q (q (w 0x10a01accb107e2 0x24840fe83fb07da 0x40d540398c36 0x273c22a86be8077) (w 0xe7c20482050f16 0x186c01a8038807b 0x72c16a8048806b 0x40cc82b9038e)) (q (w 0xc41718039874a 0xd8c13982b90f92 0xb3201fc00102e6 0x1b7405286b10d76) (w 0x16ac6d6845501ce 0x4140807101d2 0xa4401487d28087 0x4c02187d108ae)))) (q (q (q (w 0xa6000803f09c2 0x8400882110efd 0x116000833308ae 0x8b417181210771) (w 0x218c6178309033e 0x35040228815093e 0x9cc17480410692 0x1c407380cb0666)) (q (w 0x401484e10056 0x13dc14880588057 0xa600080290056 0x9406b80df05c5) (w 0x1c8a012c49700e6 0xae0008273033e 0xecc004805f00ad 0x7bc0e1819f0106))) (q (q (w 0x4f4199810701de 0x30e2004c00101b2 0x30cc10b847b0e0e 0xd9c555803b077e) (w 0x2ac472e80e91712 0x403880e7019a 0x85c22a8b38808b 0x2aac01d88391866)) (q (w 0x4418807100d2 0x33441880451032 0x39742d580e70036 0x4558807101d2) (w 0x4a411582b4808b 0x12fc0658d41125a 0x11bc227884d13ce 0x6c451812d070e))))) (q (q (q (q (w 0x138419982e90fae 0x2ac413980ad0a4a 0xadc307401b8002 0x11400d40478002) (w 0x2b400985250052 0x1ff200dc001007e 0xd8c01887c90072 0x6c13981730572)) (q (w 0x4408240298002 0x207c014829f05ca 0xccc00d8273004a 0x363c3bd40258002) (w 0xccc01281530022 0x2044000801b0052 0x1f2454040118036 0x1f7415b82991852))) (q (q (w 0x6c13988110022 0x94c03e40118002 0x5c0058d41000a 0x32c09c833305d2) (w 0x31cc07384d70b5e 0x11cc1398651098e 0x4400984f700e2 0x1ff2002c0010036)) (q (w 0x1fc40158d9d0242 0xc240da834910c6 0xd0c139833305d2 0x1442480010036) (w 0x4423984f7093e 0x15143fe40058036 0x4f41a482730012 0x116448e40098002)))) (q (q (q (w 0x14409e8bbb081e 0xd1448f80010666 0x1446a08d7f0012 0x2b4139833305d2) (w 0x1c400884730052 0x400d8005103e 0x16000801b1266 0xccc1a481930b99)) (q (w 0xaec13987c90002 0xa72002c001000a 0x416240098002 0x4600082b68017) (w 0xa82009c001053d 0x419940178002 0x9600080bc8037 0x9ca014c0010185))) (q (q (w 0x418b402b8002 0xe600085be8063 0xd1201fc0010b99 0x436a40458002) (w 0x12e000872e8093 0x1b6a026c0010f19 0x43db404f8002 0x14e00087bc80a3)) (q (w 0x2aaa02ac0011579 0x403240578002 0x1e000800680b3 0x52a02dc0010f85) (w 0x43e3405d8002 0x18600081d080bf 0x1e62031c0010f95 0x442f40658002)))))) (q (q (q (q (q (w 0x1ae000887480cf 0x21a2036c0011121 0x44bd406f8002 0x1d600084e080e7) (w 0x5c203bc0010575 0x403840798002 0x1f600082b880e3 0xdd203fc00102d5)) (q (w 0x40e640818002 0x21600084d08107 0x1512044c0010141 0xc7402e40018002) (w 0xc8447c858a80bb 0x2a8c08d818506ae 0x186c5c484551216 0x1bc03082e28117))) (q (q (w 0x214079803e80c3 0x1be06e800700fa 0x1fc172801b002d 0xabc223831d06a6) (w 0x374003807d009a 0x5e00280710056 0xa601480790011 0x6540cc830500c1)) (q (w 0xac0418d410566 0x22c409404d80fa 0x1f4014827f009a 0x5c3f18809000e) (w 0x1403882810056 0x9406b803e802f 0x1f4042802905c6 0x30543b840258056)))) (q (q (q (w 0x54c0c08d8f03c6 0x1405a82e50026 0x4c6fd830480f3 0x6bc4d98153029a) (w 0x302c350818701a2 0xac03c83530b16 0x32c45580b50502 0x1c407480e7014a)) (q (w 0x1e60028807102e 0x1e400f8ad3045d 0x39c05280b50fce 0x7e403807101d2) (w 0x9400f80431199 0x1f4200bc017100e 0x1400b87d300de 0x7e01b8180802f))) (q (q (w 0xab200bc075002d 0x3ca012c195067e 0xde01f82b10332 0xac0b080291b46) (w 0x35d4026406f80fa 0x211c03e802b0052 0xfd2026c01700de 0x127c2388b5d113e)) (q (w 0xa400d805b049a 0x1f4015801708e6 0x1343198691000a 0xcfc02d404d8ca2) (w 0x16a037cb9f0056 0xb04012c02b004a 0x169400f404d809a 0x14007801d08e2))))) (q (q (q (q (w 0x760a98012801f 0x11f42a8815900a9 0x114445b8c89094a 0x11d200fc51f098e) (w 0x22ac52f40798266 0x240c03c8c89003e 0x36b420c8a8503ae 0x131c416883f0ffe)) (q (w 0x3a00fc0050266 0x11cc00f801b093e 0x5843ef400f802e 0x5c007801f8fba) (w 0x16ac13a400f809a 0x131c30d81b71726 0x4cc00b8bd101fa 0xe6c0af8b0280f3))) (q (q (w 0x11c408c8ba9070e 0x12e4111801b093e 0x1cc4298b47096e 0x1e43ea87cd0fb2) (w 0x5c02684c708e6 0x602007c005001e 0x1dc036404b8096 0x1ba026c00f0266)) (q (w 0x1f543eb802b00ee 0x3c0138017009a 0xa409f400f800a 0x1d4007404d8056) (w 0x20ac2c8882c801f 0x8c40f406d800a 0x3c41080170032 0xa46ae80368033)))) (q (q (q (w 0x8e007802b00fa 0x9c42fb84511009 0xa634f804f02be 0x3342298d1b01c5) (w 0x1f9c28f82050052 0x36b436e86e11cba 0x206c40b861b1216 0x3c3e9807108aa)) (q (w 0x39a014c005002e 0xec0744037819a 0xa401bcb39006e 0x11540118dad1cba) (w 0x1f9c40b890b00e2 0x1f4c00c861b1036 0x8e0028017001e 0xc1a014c0110099))) (q (q (w 0x1361b0851f12ca 0x205c00b881b0fce 0x182027c005001e 0x20645a88d491386) (w 0x1fe43c2832f009e 0x4424f89230052 0x6400b84730056 0x14011800f102e)) (q (w 0x3c50f88168033 0x2064002802b002e 0x8c00c80270016 0x202407f800b801e) (w 0x3e002882d000a 0x11cc03680771371 0x14005882d001e 0x143568808801f)))))))) (q (q (q (q (q (w 0x1ab400540178016 0x1402f80248033 0x46413480348047 0x8c2d5803d0006) (w 0x1fac27b80710036 0x3c00b800b104e 0x11c3ea4003800a 0xe002800b0006)) (q (w 0x194453813d00f5 0x204c00586830062 0x1f4012400f8032 0x1f440078043002f) (w 0x3e00580470032 0x15a00cc075003d 0x2494074896517d2 0xc0388e5d0a3e))) (q (q (w 0x11ec5424023801e 0x16401d8b011672 0x3a407388ab019a 0x36b472e892508be) (w 0x8c007800300e2 0xa6c558800c8047 0x36001800f0c36 0x72012ce5d006d)) (q (w 0x945398ab305ca 0x1154006801b1562 0x18cc01580711b5a 0x3c001861b1216) (w 0x3a006c0170046 0x60200cc00d0032 0x600080130412 0x76007804d0005)))) (q (q (q (w 0x1400d80010219 0x32c40658a888003 0xb9402288c31bf6 0x4f400e87d70002) (w 0xac00584f70fb2 0x3c3fc87851562 0x6400580470006 0x22001c017001a)) (q (w 0xffa006c0050096 0xcfc170877b0896 0x4f400082e5008a 0x5c02387dd0056) (w 0x2c0a180030016 0x542758a8c8003 0x194c3368051067a 0x2e04087dc8007))) (q (q (w 0xd045d9802f022d 0x6c02d800d007e 0x1dc015867300c6 0x37ec022400d802e) (w 0x32c24880131072 0x3a4073884b016a 0xac417880302c2 0x5c000800700e2)) (q (w 0x1741a9400f800a 0xe402482e501e6 0x4038800f1092 0x3cc0cf83e2801f) (w 0x4402980091386 0x208c015800f0fc2 0x2252004c0010066 0xea007cb59175a))))) (q (q (q (q (w 0x29455880071cba 0x1400b80e901ce 0xefc23c8634802b 0x20844bb8ae91582) (w 0x15400a88170082 0xb941a98a730e06 0x8fc11c81530026 0x30bc0c381b1035e)) (q (w 0x39c06580a50006 0x8424f80e9016a 0x1c401580090c0e 0xe0028001002e) (w 0x3a00ac5d101e9 0x21843fd88350a3e 0x3e00280011056 0x21c0d085db0469))) (q (q (w 0x291c0448913152e 0x42c2798bc912de 0x16e400d870d005a 0x661a1802b0eaa) (w 0x1c424f8847001e 0x5c0038473002a 0x207a003c00d000a 0x240018007001a)) (q (w 0x124400c87d68007 0x181c04087d5003e 0x401081351562 0x181c010849f000a) (w 0x1c006800a800f 0xefa001c0090006 0x6bc31a852d08f2 0x2ba456082b5030e)))) (q (q (q (w 0x276440a81b90e06 0x29418e823900aa 0x22ac1a983590196 0x2d400982e501ce) (w 0xac417884301d2 0x14000801700e2 0x1c0a18848800f 0x1a400080030066)) (q (w 0x11c3f040078006 0x2600080070006 0x1f5400f84910fad 0x3962002c0050002) (w 0x2e008806b00ce 0x4d400588410009 0x433a80211562 0x402387dc8003))) (w 0xc00380090cea 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h4 h12 h15 h28 h36 h44 h52 h58 h59 h64 h76 h78 h79 h81 h91 h100 h106 h110 h120 h122 h123 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R u79 Z335 79),Z1293,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3303⟩,⟨(R u78 Z714 78),(R u78 Z1532 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R Z932 u81 81),(R u101 (R u65 Z1698 65) 101),Z2700,Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4139,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R u57 Z3117 57)⟩,⟨Z405,(R Z1340 u122 122),Z2276,Z3326⟩,⟨(R u79 Z771 79),Z1562,(R u121 Z2516 121),Z3668⟩,⟨(R u91 Z980 91),(R u36 Z1774 36),(R u120 Z2792 120),Z4021⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1194,Z2046,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u106 Z495 106),(R u91 Z1429 91),Z2383,Z3430⟩,⟨(R u79 Z812 79),(R u91 Z1597 91),(R Z2589 u122 122),Z3755⟩,⟨Z1029,(R (R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52) u164 164),(R u120 Z2841 120),Z4043⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1225,(R u121 Z2109 121),(R Z3258 u123 123)⟩,⟨(R u12 Z566 12),(R u85 Z1493 85),Z2416,Z3524⟩,⟨Z901,Z1645,(R Z2641 u123 123),Z3868⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u120 Z2907 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z3095⟩,⟨(R Z349 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2205,(R u120 Z3307 120)⟩,⟨(R (R u78 Z721 78) u110 110),(R u78 Z1538 78),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z942,(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4143,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨(R u1 Z415 1),(R u91 Z1378 91),(R u37 Z2287 37),Z3376⟩,⟨(R u79 Z775 79),(R u79 Z1582 79),Z2548,Z3691⟩,⟨Z989,Z1791,Z2796,Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1206 u56 56),(R u120 Z2053 120),(R Z3206 u122 122)⟩,⟨(R u106 Z505 106),Z1447,Z2390,Z3491⟩,⟨(R u78 Z819 78),Z1608,Z2594,Z3811⟩,⟨Z1038,(R u37 Z1875 37),Z2851,Z4048⟩⟩,⟨⟨Z285,Z1229,(R (R (R u106 Z2164 106) u110 110) u122 122),(R Z3263 u123 123)⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),Z1504,(R u79 Z2421 79),Z3547⟩,⟨Z908,Z1653,(R Z2646 u123 123),Z3903⟩,⟨(R u85 Z1066 85),(R u37 Z1906 37),(R u120 Z2911 120),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R (R Z3099 u122 122) u123 123)⟩,⟨(R (R Z375 u4 4) u136 136),Z1319,(R Z2220 u123 123),Z3313⟩,⟨(R u79 Z753 79),(R u78 Z1542 78),(R Z2482 u110 110),Z3641⟩,⟨(R Z957 u27 27),(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1170 85),(R u36 Z2016 36),Z3155⟩,⟨(R u65 Z446 65),(R (R u91 Z1391 91) u123 123),(R u101 Z2317 101),Z3415⟩,⟨(R u12 Z795 12),(R u91 Z1586 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),Z1811,Z2823,Z4032⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1217 120),(R u57 Z2076 57),Z3211⟩,⟨(R (R Z538 u15 15) u27 27),(R u21 Z1458 21),(R Z2406 u15 15),Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2613,Z3818⟩,⟨(R u21 Z1045 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120),Z4069⟩⟩,⟨⟨(R u78 Z290 78),(R Z1256 u27 27),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3294⟩,⟨(R u79 (R u78 Z648 78) 79),Z1515,(R u79 Z2427 79),Z3553⟩,⟨Z923,Z1657,(R u120 Z2678 120),Z3909⟩,⟨Z1076,(R u37 Z1911 37),(R u57 Z2926 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R Z1983 u167 167),Z3105⟩,⟨Z400,(R Z1336 u122 122),(R u106 Z2252 106),Z3321⟩,⟨(R u79 Z761 79),(R u78 Z1546 78),Z2486,Z3661⟩,⟨(R u91 Z970 91),Z1765,(R Z2776 u56 56),Z4015⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,Z1187,Z2026,Z3178⟩,⟨(R u12 Z473 12),(R u91 Z1422 91),Z2343,Z3422⟩,⟨(R u79 (R u78 Z805 78) 79),(R u91 (R u79 Z1591 79) 91),Z2577,Z3747⟩,⟨Z1019,(R u36 Z1819 36),(R u120 Z2837 120),Z4037⟩⟩,⟨⟨Z173,(R u120 Z1221 120),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u85 Z1481 85),(R u79 Z2412 79),Z3517⟩,⟨Z896,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3824⟩,⟨(R u21 Z1050 21),(R u101 Z1892 101),(R u120 Z2902 120),Z4073⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u121 (R u91 Z1274 91) 121),Z2185,(R u120 Z3299 120)⟩,⟨(R u78 Z698 78),(R Z1525 u14 14),Z2437,Z3602⟩,⟨Z927,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120),Z3913⟩,⟨(R u21 Z1081 21),(R u101 Z1934 101),(R u121 Z2939 121),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4101,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1105 85),(R Z1957 u110 110),(R u121 Z2944 121)⟩,⟨(R u79 Z343 79),Z1294,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨(R u78 Z718 78),Z1533,(R (R Z2457 u44 44) u176 176),Z3610⟩,⟨(R Z933 u81 81),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2710 21) 37),Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u57 Z3118 57)⟩,⟨Z406,(R u91 Z1369 91),(R u37 Z2278 37),Z3327⟩,⟨(R u79 Z772 79),(R (R Z1574 u15 15) u27 27),(R Z2537 u81 81),Z3670⟩,⟨Z981,(R u36 Z1775 36),(R u120 Z2793 120),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1196,(R u120 Z2047 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z502 78),Z1431,Z2385,Z3443⟩,⟨(R u79 Z813 79),(R u91 (R u79 Z1598 79) 91),(R Z2591 u122 122),Z3756⟩,⟨Z1032,(R (R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52) u164 164),(R u120 Z2842 120),Z4044⟩⟩,⟨⟨Z247,(R u120 Z1226 120),(R u106 Z2145 106),(R Z3259 u123 123)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1496,(R u79 Z2417 79),Z3525⟩,⟨Z903,Z1646,(R Z2642 u123 123),Z3898⟩,⟨(R u85 Z1060 85),(R u101 Z1901 101),(R u120 Z2908 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z3096⟩,⟨Z353,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,(R u120 Z3308 120)⟩,⟨(R (R u78 Z722 78) u110 110),Z1539,Z2469,Z3632⟩,⟨Z943,(R u36 Z1725 36),(R u101 (R u85 Z2736 85) 101),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4145,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨(R u1 Z421 1),(R u91 Z1384 91),(R u37 Z2290 37),Z3388⟩,⟨(R u79 Z776 79),Z1583,Z2551,Z3694⟩,⟨Z990,Z1808,Z2797,Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,(R u120 Z2057 120),(R (R Z3207 u110 110) u122 122)⟩,⟨Z512,(R u21 Z1449 21),Z2394,Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),Z1609,Z2606,Z3813⟩,⟨Z1039,(R u37 Z1876 37),Z2852,Z4049⟩⟩,⟨⟨Z286,Z1235,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3291⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1507,(R u79 Z2424 79),Z3548⟩,⟨Z920,Z1654,(R u120 Z2674 120),Z3904⟩,⟨(R u85 Z1068 85),(R u37 Z1907 37),(R u57 Z2923 57),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u37 Z1971 37),(R (R Z3100 u122 122) u123 123)⟩,⟨(R (R Z379 u4 4) u136 136),Z1325,(R Z2221 u123 123),Z3317⟩,⟨(R u79 Z754 79),(R u78 Z1543 78),(R Z2483 u110 110),Z3644⟩,⟨(R Z962 u27 27),(R u106 Z1756 106),Z2753,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4149,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u36 Z2018 36),Z3158⟩,⟨Z455,(R (R u91 Z1392 91) u123 123),(R u101 Z2322 101),Z3417⟩,⟨(R u12 Z796 12),(R u79 Z1587 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),(R Z1812 u100 100),Z2824,Z4033⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1218 120),(R u57 Z2080 57),Z3226⟩,⟨(R u91 (R u79 Z550 79) 91),(R Z1470 u157 157),(R Z2408 u15 15),Z3501⟩,⟨Z883,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3820⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),(R u120 Z2889 120),Z4070⟩⟩,⟨⟨(R u78 Z291 78),(R u121 (R u91 Z1265 91) 121),Z2170,(R u120 Z3295 120)⟩,⟨(R u78 Z650 78),Z1518,(R u79 Z2428 79),Z3557⟩,⟨Z924,Z1658,(R u120 Z2680 120),Z3910⟩,⟨(R u21 Z1077 21),(R u37 Z1913 37),(R u57 Z2927 57),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4135,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1133 21),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨Z401,(R Z1337 u122 122),Z2255,Z3322⟩,⟨(R u79 Z763 79),Z1548,(R Z2487 u110 110),Z3663⟩,⟨(R u91 Z971 91),(R u36 Z1770 36),(R Z2777 u56 56),Z4017⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,Z1188,(R u36 Z2029 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z484 u14 14) u42 42),(R u91 Z1424 91),(R (R Z2351 u14 14) u42 42),Z3425⟩,⟨(R u79 (R u78 Z806 78) 79),(R u91 Z1592 91),Z2583,Z3749⟩,⟨Z1020,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z2838 120),Z4040⟩⟩,⟨⟨Z179,Z1222,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),Z2413,Z3519⟩,⟨Z897,Z1635,Z2630,Z3825⟩,⟨(R u21 Z1052 21),(R u101 Z1894 101),(R u120 Z2903 120),Z4074⟩⟩,⟨⟨(R u79 Z331 79),(R u121 (R u91 Z1277 91) 121),Z2188,Z3300⟩,⟨(R u78 Z702 78),Z1527,Z2439,Z3603⟩,⟨Z929,(R u37 (R u1 Z1677 1) 37),Z2688,Z3915⟩,⟨(R u21 Z1083 21),(R u101 Z1935 101),(R u121 Z2940 121),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4102,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z344 79),Z1296,Z2201,(R u120 Z3305 120)⟩,⟨(R (R u78 Z719 78) u110 110),(R u78 Z1536 78),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨(R Z934 u81 81),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2716 21) 37),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4141,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u121 Z3132 121)⟩,⟨(R u1 Z408 1),(R u91 Z1372 91),(R u37 Z2281 37),Z3328⟩,⟨(R u79 Z773 79),(R (R Z1579 u15 15) u27 27),Z2541,Z3689⟩,⟨(R u91 Z982 91),Z1782,(R u120 Z2794 120),Z4025⟩⟩,⟨⟨⟨(R (R Z113 u4 4) u131 131),Z4161,(R (R Z113 u4 4) u131 131),(R (R Z113 u4 4) u131 131)⟩,Z1199,(R u120 Z2051 120),Z3188⟩,⟨(R u106 (R u78 Z503 78) 106),Z1433,Z2387,Z3475⟩,⟨(R u78 Z817 78),(R u79 Z1599 79),(R Z2592 u122 122),Z3757⟩,⟨Z1033,(R u37 Z1873 37),Z2849,Z4045⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u120 Z1227 120),(R u106 Z2152 106),(R Z3260 u123 123)⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),Z1500,(R u79 Z2418 79),Z3545⟩,⟨Z904,Z1647,(R Z2644 u123 123),Z3900⟩,⟨(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1110 85),(R u37 Z1962 37),Z3097⟩,⟨Z373,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u123 123),Z3309⟩,⟨(R (R u78 Z723 78) u110 110),(R u78 Z1540 78),Z2470,Z3635⟩,⟨Z946,(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z3999⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2009,(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),(R (R u91 Z1389 91) u123 123),(R u37 Z2291 37),Z3412⟩,⟨Z777,(R u91 Z1584 91),Z2560,Z3697⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1809,Z2804,Z4029⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1215 120),(R Z2059 u100 100),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u12 Z516 12),(R u21 Z1452 21),Z2399,Z3496⟩,⟨(R u21 (R u1 Z842 1) 21),Z1614,Z2607,Z3816⟩,⟨Z1040,(R u37 Z1879 37),Z2858,Z4065⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1242 57),(R (R u106 Z2167 106) u122 122),(R u120 Z3292 120)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1511,Z2425,Z3550⟩,⟨Z921,Z1655,Z2675,Z3905⟩,⟨(R u85 Z1073 85),(R u37 Z1908 37),(R u57 Z2924 57),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u37 Z1972 37),(R (R Z3101 u122 122) u123 123)⟩,⟨Z391,Z1328,(R Z2222 u123 123),Z3318⟩,⟨(R u79 Z756 79),Z1544,(R Z2484 u110 110),Z3645⟩,⟨(R u91 Z967 91),(R u106 Z1758 106),Z2770,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4151,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,Z2020,Z3166⟩,⟨Z459,(R (R u91 Z1393 91) u123 123),(R Z2325 u110 110),Z3418⟩,⟨Z797,Z1588,(R (R Z2566 u58 58) u178 178),Z3743⟩,⟨Z1016,(R Z1813 u100 100),(R Z2829 u56 56),Z4035⟩⟩,⟨⟨(R u65 Z130 65),Z1219,(R Z2086 u42 42),Z3231⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),Z2409,Z3505⟩,⟨Z894,(R (R Z1630 u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3821⟩,⟨(R u21 Z1048 21),(R u101 Z1890 101),(R u120 Z2897 120),Z4071⟩⟩,⟨⟨(R u78 Z293 78),(R u121 Z1268 121),Z2181,Z3296⟩,⟨(R u78 Z654 78),(R Z1521 u14 14),Z2429,Z3560⟩,⟨Z925,Z1659,Z2682,Z3911⟩,⟨(R u21 Z1078 21),(R u37 Z1914 37),(R u57 Z2928 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4136,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1140 21),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨Z403,(R Z1338 u122 122),(R u106 Z2261 106),Z3323⟩,⟨(R u79 Z764 79),Z1553,Z2488,Z3665⟩,⟨Z972,(R u36 Z1771 36),(R u120 Z2790 120),Z4019⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4157,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,(R Z2035 u56 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R u91 Z1425 91),(R (R Z2354 u14 14) u42 42),Z3427⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1595 79),Z2586,Z3752⟩,⟨Z1022,(R (R (R u36 (R Z1840 u4 4) 36) u44 44) u164 164),(R u120 Z2839 120),Z4041⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u120 Z1223 120),(R u121 Z2102 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u85 Z1488 85),Z2414,Z3521⟩,⟨Z898,Z1640,Z2636,Z3854⟩,⟨(R u21 Z1053 21),(R u101 Z1895 101),(R u120 Z2904 120),Z4076⟩⟩,⟨⟨Z332,(R u121 Z1280 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨(R u78 Z705 78),(R u78 Z1529 78),Z2444,Z3604⟩,⟨(R Z930 u81 81),(R u37 (R u1 Z1678 1) 37),(R u120 Z2691 120),Z3916⟩,⟨(R u21 Z1085 21),(R u101 Z1937 101),(R u121 Z2941 121),Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z3052⟩,⟨(R u79 Z346 79),Z1305,Z2203,Z3306⟩,⟨(R (R u78 Z720 78) u110 110),Z1537,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z936,Z1712,(R u37 (R u21 Z2719 21) 37),Z3989⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4142,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),(R u91 Z1375 91),(R u37 Z2284 37),Z3372⟩,⟨(R u79 Z774 79),(R u91 Z1580 91),Z2547,Z3690⟩,⟨(R Z985 u81 81),Z1785,(R u120 Z2795 120),Z4026⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4165,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u56 56),Z2052,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1446 u76 76),Z2388,Z3489⟩,⟨(R u78 Z818 78),Z1606,(R Z2593 u122 122),Z3810⟩,⟨Z1037,(R u37 Z1874 37),Z2850,Z4047⟩⟩,⟨⟨(R u78 Z284 78),(R u120 Z1228 120),(R u106 Z2158 106),(R Z3262 u123 123)⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),Z1501,Z2420,Z3546⟩,⟨Z906,Z1650,(R Z2645 u123 123),Z3901⟩,⟨(R u85 Z1064 85),Z1905,(R u120 Z2910 120),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z3098⟩,⟨(R (R Z374 u4 4) u136 136),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2219 u123 123),(R u120 Z3310 120)⟩,⟨(R u79 Z751 79),Z1541,Z2478,Z3639⟩,⟨Z955,(R Z1737 u42 42),(R u101 (R u85 Z2745 85) 101),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4147,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1169 85),Z2011,(R u121 Z3150 121)⟩,⟨(R u65 Z440 65),(R (R u91 Z1390 91) u123 123),(R u101 Z2316 101),Z3413⟩,⟨(R u12 Z794 12),(R u91 (R u79 Z1585 79) 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),Z1810,Z2806,Z4031⟩⟩,⟨⟨(R u65 Z127 65),Z1216,Z2064,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u12 Z521 12),(R u21 Z1456 21),(R Z2404 u15 15),Z3498⟩,⟨(R u21 (R u1 Z847 1) 21),Z1620,Z2610,Z3817⟩,⟨Z1041,(R u37 Z1885 37),(R u120 Z2887 120),Z4066⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1245 57),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3293⟩,⟨(R u79 (R u78 Z647 78) 79),Z1513,(R u79 Z2426 79),Z3551⟩,⟨Z922,Z1656,Z2677,Z3908⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),(R u57 Z2925 57),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R u37 Z1974 37),(R (R Z3102 u122 122) u123 123)⟩,⟨Z392,Z1331,(R u106 Z2250 106),Z3319⟩,⟨(R u79 Z757 79),(R u78 Z1545 78),(R Z2485 u110 110),Z3649⟩,⟨Z969,(R Z1761 u100 100),Z2771,Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u36 Z2022 36),Z3168⟩,⟨(R u12 Z462 12),(R u91 Z1421 91),Z2332,Z3420⟩,⟨(R (R Z801 u14 14) u15 15),(R u79 Z1589 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3746⟩,⟨Z1017,(R Z1814 u100 100),(R Z2830 u56 56),Z4036⟩⟩,⟨⟨Z139,Z1220,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z554 91),(R u85 Z1478 85),Z2411,Z3506⟩,⟨Z895,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3823⟩,⟨(R u21 Z1049 21),(R u101 Z1891 101),(R u120 Z2898 120),Z4072⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1271 121),Z2183,(R u120 Z3298 120)⟩,⟨(R u79 Z656 79),(R Z1524 u14 14),Z2435,Z3598⟩,⟨Z926,(R u37 (R u1 Z1666 1) 37),(R u120 Z2684 120),Z3912⟩,⟨(R u21 Z1080 21),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,Z4138,Z35,Z35⟩,(R u21 Z1142 21),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨Z404,(R Z1339 u122 122),(R (R Z2274 u76 76) u100 100),Z3325⟩,⟨(R u79 Z770 79),Z1557,(R u57 Z2490 57),Z3666⟩,⟨(R u91 Z979 91),(R u36 Z1773 36),(R u120 Z2791 120),Z4020⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1193,(R u120 Z2045 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u91 Z1427 91),Z2382,Z3428⟩,⟨(R u79 Z811 79),(R u91 (R u79 Z1596 79) 91),(R Z2588 u122 122),Z3753⟩,⟨Z1023,(R (R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52) u164 164),(R u120 Z2840 120),Z4042⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u120 Z1224 120),(R u121 Z2106 121),Z3239⟩,⟨(R u91 Z558 91),(R u85 Z1490 85),(R u79 Z2415 79),Z3522⟩,⟨Z899,Z1643,Z2639,Z3866⟩,⟨(R u21 Z1057 21),(R u101 Z1896 101),(R u120 Z2906 120),Z4077⟩⟩,⟨⟨(R u79 Z334 79),Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3302⟩,⟨(R u78 Z709 78),Z1530,Z2450,Z3606⟩,⟨(R Z931 u81 81),(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3917⟩,⟨(R u85 Z1103 85),(R u101 Z1938 101),(R u121 Z2942 121),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
