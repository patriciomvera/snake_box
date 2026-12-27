import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (lf 57349) (lf 1053944579064430754) (lf 14698569875) (lf 141304157634784)) (node (lf 9731940485) (lf 12550824083) (lf 16980353243) (lf 3211615)) (node (lf 1761431) (lf 1564847) (lf 1908841) (lf 16912769148)) (node (lf 11611218085) (lf 1925339) (lf 2056419) (lf 15435956326))) (node (node (lf 873787397950718084) (lf 15906218125) (lf 52232641470535) (lf 3195157)) (node (lf 13892706439) (lf 828761849185206420) (lf 1576312102422495310) (lf 3309935)) (node (lf 118759605043336) (lf 1728707) (lf 1925227) (lf 117659824472116)) (node (lf 6912532487) (lf 15906611405) (lf 141303956185273) (lf 6912532487))) (node (node (lf 13221666949) (lf 12819226791) (lf 136904298930391) (lf 3227941)) (node (lf 10134659219) (lf 4228358203) (lf 140752589652184) (lf 123154966773776)) (node (lf 120956615032972) (lf 6912794631) (lf 15906480301) (lf 1925187)) (node (lf 97318121824421) (lf 1071971074416623758) (lf 2056379) (lf 97318121824421))) (node (node (lf 13355901063) (lf 62125695639569) (lf 1126020867820241050) (lf 3326269)) (node (lf 1482901) (lf 8389107765) (lf 56631493189671) (lf 14228414548)) (node (lf 303139) (lf 57179973926920) (lf 62129722499121) (lf 138552693194836)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 1153060608667254972) (lf 8560081976655523119240)))) (node (node (node (lf 548871) (lf 7315267629) (lf 50583239802948) (lf 3227907)) (node (lf 13758505101) (lf 33538661720085) (lf 139103322218701) (lf 3318163)) (node (lf 14563860629) (lf 4094042145) (lf 8121032807) (lf 116559507521576)) (node (lf 99517413499013) (lf 6241787981) (lf 1859763) (lf 1925232))) (node (node (lf 4630585349) (lf 4228259887) (lf 47834259308566) (lf 3326229)) (node (lf 79724190736521) (lf 3422871575) (lf 53332689952801) (lf 3219847)) (node (lf 1794203) (lf 5704818693) (lf 1007723) (lf 15772057652)) (node (lf 127004935774343) (lf 5436465223) (lf 1153058410315055288) (lf 127004935774343))) (node (node (lf 1543577607) (lf 16040583343) (lf 15101272277) (lf 3211559)) (node (lf 1220629) (lf 8254906427) (lf 1859683) (lf 9664593936)) (node (lf 10403111055) (lf 118211393151111) (lf 62129856897103) (lf 1597552)) (node (lf 101716168335497) (lf 62128917192783) (lf 68726792364093) (lf 101716168335497))) (node (node (lf 2751537159) (lf 97318457409704) (lf 68725718605909) (lf 3293509)) (node (lf 14295670933) (lf 12685107381) (lf 495453140528185382) (lf 15033720928)) (node (lf 1351843) (lf 647235) (lf 508966138500743216) (lf 15772336214)) (node (lf 385069) (lf 123159329734800) (lf 17248936127) (lf 385069)))) (node (node (node (lf 1204357) (lf 11879686309) (lf 117112149942421) (lf 3318163)) (node (lf 918828891648401540) (lf 32988905898004) (lf 14832804045) (lf 3342691)) (node (lf 14563844233) (lf 4026925088) (lf 66528037642281) (lf 11275165736)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 16712130791) (lf 16913358972))) (node (node (lf 9463472261) (lf 7449468967) (lf 1108004270019068102) (lf 3326235)) (node (lf 936845489248256140) (lf 3355754518) (lf 53332622835744) (lf 9663963152)) (node (lf 12684845205) (lf 13758931077) (lf 2056427) (lf 14227767363)) (node (lf 1035923583015338118) (lf 7449731143) (lf 8389615707) (lf 1035923583015338118))) (node (node (lf 4764917767) (lf 3288719401) (lf 1794139) (lf 3326247)) (node (lf 1243039678052057092) (lf 12550824091) (lf 15906709669) (lf 11275624488)) (node (lf 104463940632718) (lf 963883583311200390) (lf 13503516619794991923246) (lf 16913031292)) (node (lf 128104984289445) (lf 62128917192781) (lf 68726725247036) (lf 128104984289445))) (node (node (lf 9731907719) (lf 1466419) (lf 68725718556749) (lf 3260747)) (node (lf 117110136283269) (lf 139100905971885) (lf 128108608413863) (lf 1925155)) (node (lf 1351717) (lf 1695949) (lf 811091) (lf 126458870415456)) (node (lf 1433773) (lf 5704933395) (lf 140754267586750) (lf 1433773)))) (node (node (node (lf 1335431) (lf 11611185293) (lf 972894631594852500) (lf 3211529)) (node (lf 11745239183) (lf 101716973625493) (lf 53332690034775) (lf 3309933)) (node (lf 118757323341960) (lf 680003) (lf 15638257833) (lf 138549740404776)) (node (lf 2751782919) (lf 14027432077) (lf 16577781975) (lf 2751782919))) (node (node (lf 10000375941) (lf 11879702695) (lf 1108003719927611542) (lf 3293473)) (node (lf 1543675923) (lf 16711622837) (lf 141302345474257) (lf 9664225296)) (node (lf 14832607387) (lf 5839118407) (lf 13429734148749316948012) (lf 15033172035)) (node (lf 468400752277372964) (lf 14027448463) (lf 2072827) (lf 468400752277372964))) (node (node (lf 13355786375) (lf 62125695672361) (lf 8255168603) (lf 3260715)) (node (lf 12147925139) (lf 4094124085) (lf 127558517031076) (lf 1597475)) (node (lf 12751913102) (lf 4765294601) (lf 16040714415) (lf 14227955796)) (node (lf 128104984289417) (lf 7583965201) (lf 1153060609606910172) (lf 128104984289417))) (node (node (lf 92918464454789) (lf 483379) (lf 139103322218715) (lf 3178845)) (node (lf 1252047976952643590) (lf 1564735) (lf 9076870068535266394278) (lf 1335408)) (node (lf 10773096719422698307588) (lf 1695939) (lf 2056439) (lf 136354475212896)) (node (lf 1433763) (lf 14698586323) (lf 17249050873) (lf 1433763))))) (node (node (node (node (lf 155653) (lf 1417261) (lf 8043744303020015894674) (lf 3162371)) (node (lf 95117487743109) (lf 837768498751226002) (lf 123709890928845) (lf 3244383)) (node (lf 14429642887) (lf 4228358193) (lf 66528037642343) (lf 98967321215016)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 2056403) (lf 136354877866086))) (node (node (lf 1089541) (lf 8707709976289488437388) (lf 52232641372183) (lf 3227925)) (node (lf 13892968591) (lf 846776247694688404) (lf 1843297) (lf 3342703)) (node (lf 155037179789339) (lf 1859779) (lf 893035) (lf 123157382692916)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 141303956054201) (lf 88859811084653856798556166))) (node (node (lf 13221798021) (lf 11745419407) (lf 15101272279) (lf 3260709)) (node (lf 10403094675) (lf 4094124083) (lf 140752589652176) (lf 126453501706256)) (node (lf 120958896783508) (lf 56630687948871) (lf 139104127393965) (lf 1597547)) (node (lf 92919941079177) (lf 1712209) (lf 2072701) (lf 92919941079177))) (node (node (lf 13356032135) (lf 7583703057) (lf 1810525) (lf 3350935)) (node (lf 1745045) (lf 8389107757) (lf 495453140528414790) (lf 14362001443)) (node (lf 319523) (lf 57179973910536) (lf 508967238281003088) (lf 123159664394326)) (node (lf 8560118005452542083208) (lf 123159329751244) (lf 17249034479) (lf 8560118005452542083208)))) (node (node (node (lf 548883) (lf 4094009381) (lf 50583239802900) (lf 3252619)) (node (lf 11610988677) (lf 32988906012708) (lf 15101305037) (lf 3342687)) (node (lf 12416376969) (lf 4161241136) (lf 66527500754985) (lf 117659019165736)) (node (lf 12148121765) (lf 7315529805) (lf 1728691) (lf 16643981419))) (node (node (lf 2483200005) (lf 7449485359) (lf 51682885550102) (lf 3211543)) (node (lf 114908697059465) (lf 4228177943) (lf 53332555735073) (lf 3277179)) (node (lf 12550627475) (lf 11953868503918561476612) (lf 1941739) (lf 12080513076)) (node (lf 127005338427527) (lf 6376005711) (lf 1121531562716496056) (lf 127005338427527))) (node (node (lf 2617319431) (lf 16040452239) (lf 16711885013) (lf 3227943)) (node (lf 46732801122323) (lf 12819341499) (lf 13060772241828601151522) (lf 136349106503696)) (node (lf 12819062935) (lf 127007486173319) (lf 62129856897071) (lf 16643981379)) (node (lf 128105521160359) (lf 53331750412305) (lf 68727664902236) (lf 128105521160359))) (node (node (lf 2751537157) (lf 97318457409680) (lf 53332555767885) (lf 3162443)) (node (lf 12147925125) (lf 139100906021045) (lf 135805726957799) (lf 15435874339)) (node (lf 1368227) (lf 745551) (lf 1007715) (lf 14362214486)) (node (lf 483373) (lf 1728595) (lf 16846282943) (lf 483373)))) (node (node (node (lf 1335429) (lf 12685025453) (lf 121510599237829) (lf 3326211)) (node (lf 1171471) (lf 103916265447603) (lf 16980353237) (lf 3178861)) (node (lf 14564139157) (lf 1597507) (lf 7584161833) (lf 15771959336)) (node (lf 1368103) (lf 14027432133) (lf 16712130775) (lf 16643981424))) (node (node (lf 10000343173) (lf 4228243471) (lf 972895731106496662) (lf 3178785)) (node (lf 936845489248256136) (lf 4161060886) (lf 53332488618016) (lf 10939924496)) (node (lf 14832328853) (lf 14295801989) (lf 1941613) (lf 14228676692)) (node (lf 1384489) (lf 7449862223) (lf 8389615675) (lf 1384489))) (node (node (lf 4765048839) (lf 62125695688745) (lf 6376104027) (lf 3162411)) (node (lf 1220755) (lf 16845856923) (lf 15906414757) (lf 12080021539)) (node (lf 10335993998) (lf 1035941177349128326) (lf 16040911055) (lf 117661971955796)) (node (lf 128105521160357) (lf 53331750395921) (lf 141304224653533) (lf 128105521160357))) (node (node (lf 92918464454791) (lf 434227) (lf 12839492374438441861196) (lf 3293515)) (node (lf 1237015) (lf 16980091061) (lf 127008828350631) (lf 1335403)) (node (lf 29140078370853) (lf 1679555) (lf 811059) (lf 15033262176)) (node (lf 1417379) (lf 6107619411) (lf 140754267521214) (lf 1417379)))) (node (node (node (lf 1597575) (lf 15906218149) (lf 990909030104334484) (lf 3260681)) (node (lf 13892722831) (lf 103915996881045) (lf 53332690001999) (lf 3342701)) (node (lf 118759605059732) (lf 811075) (lf 136904835915945) (lf 12080144436)) (node (lf 6912548903) (lf 14832738501) (lf 2039929) (lf 6912548903))) (node (node (lf 11074117765) (lf 12819243183) (lf 123709622509781) (lf 3326241)) (node (lf 3422724115) (lf 16711622825) (lf 141302345441489) (lf 13087408144)) (node (lf 14832607381) (lf 6912860231) (lf 13429788191944845393964) (lf 15033983072)) (node (lf 468396903785332744) (lf 16040714439) (lf 16980599003) (lf 468396903785332744))) (node (node (lf 11208351879) (lf 7583703085) (lf 14832853203) (lf 3309867)) (node (lf 14295408787) (lf 8389107771) (lf 129757540286628) (lf 1335363)) (node (lf 6509830161) (lf 57179973926980) (lf 1076488969238724782) (lf 15772319828)) (node (lf 128105521160329) (lf 62128917192721) (lf 1153060609606910140) (lf 128105521160329))) (node (node (lf 11342520453) (lf 417811) (lf 15101305051) (lf 3244381)) (node (lf 1237139) (lf 516155) (lf 9076843046387410583718) (lf 16643981347)) (node (lf 10773132750418740527108) (lf 1794255) (lf 2023651) (lf 138553498501216)) (node (lf 1532079) (lf 14295916691) (lf 17249050849) (lf 1532079))))) (node (node (node (node (lf 548869) (lf 3288703013) (lf 1744981) (lf 3187075)) (node (lf 112709673787525) (lf 1482805) (lf 139103322218709) (lf 3277151)) (node (lf 14429642899) (lf 4228358177) (lf 7584161895) (lf 11274838056)) (node (lf 12148088997) (lf 1679437) (lf 2056371) (lf 138553901154406))) (node (node (lf 1409359877) (lf 1433647) (lf 51682885648454) (lf 3277077)) (node (lf 927837190414786694) (lf 846777897163456660) (lf 53332690051153) (lf 3252619)) (node (lf 1269907) (lf 1613893) (lf 909419) (lf 126455917625396)) (node (lf 96218610196615) (lf 8707854109071898083468) (lf 1153058410315186392) (lf 96218610196615))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 16711885015) (lf 3309861)) (node (lf 12013756563) (lf 8254890043) (lf 140752589619408) (lf 9664552976)) (node (lf 120958896783500) (lf 56630687883271) (lf 1135037413930401964) (lf 1925315)) (node (lf 101716705222823) (lf 6510223439) (lf 68727732019261) (lf 101716705222823))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 53332555817045) (lf 3178821)) (node (lf 12147925125) (lf 68723570810925) (lf 495453140528414758) (lf 14362632278)) (node (lf 417827) (lf 647245) (lf 508967238281003056) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 114912791199888) (lf 17249034431) (lf 8560118009301034123400)))) (node (node (node (lf 9518817198302440767492) (lf 7315234853) (lf 46734747664404) (lf 3260675)) (node (lf 13758472325) (lf 32988906012692) (lf 16980386013) (lf 3228003)) (node (lf 14563860617) (lf 4161241120) (lf 7047274537) (lf 123156577386536)) (node (lf 11611185285) (lf 6241755205) (lf 1126035161941164210) (lf 16644923512))) (node (node (lf 4630683653) (lf 4228243495) (lf 119311441748167) (lf 3277079)) (node (lf 792713258540826760) (lf 4161159206) (lf 53332622934096) (lf 3309947)) (node (lf 14698111123) (lf 14295867589) (lf 1958123) (lf 136351522422836)) (node (lf 783718705347707014) (lf 7449747535) (lf 1153058409375531192) (lf 783718705347707014))) (node (node (lf 4764803079) (lf 8781505959783715618958) (lf 16711950553) (lf 3260711)) (node (lf 46732801122309) (lf 12685107355) (lf 1892579) (lf 138548129792016)) (node (lf 12819062927) (lf 127008023044231) (lf 13503521126143666995278) (lf 16644595832)) (node (lf 128104447402121) (lf 6510223437) (lf 68727664902204) (lf 128104447402121))) (node (node (lf 2751602697) (lf 97318457376912) (lf 68725987057749) (lf 3195211)) (node (lf 14295408773) (lf 16980091067) (lf 131407277777095) (lf 15436374118)) (node (lf 1466531) (lf 745539) (lf 1007699) (lf 136353804124246)) (node (lf 483363) (lf 5839167571) (lf 140754267586798) (lf 483363)))) (node (node (node (lf 1597573) (lf 15906250925) (lf 990910679573217476) (lf 3350935)) (node (lf 9731956871) (lf 101716973740197) (lf 16980353229) (lf 3195245)) (node (lf 14564139145) (lf 565315) (lf 8121032745) (lf 11275206696)) (node (lf 3154452519) (lf 14832771277) (lf 2023655) (lf 16912449648))) (node (node (lf 11074084997) (lf 7449600047) (lf 1108004270019068054) (lf 3211553)) (node (lf 936845489248239752) (lf 12416622761) (lf 123709890961617) (lf 92368640737296)) (node (lf 12684845197) (lf 954875284410613892) (lf 68727060930637) (lf 14362001475)) (node (lf 26940786663461) (lf 14027448519) (lf 8255135803) (lf 26940786663461))) (node (node (lf 10134560903) (lf 7583703087) (lf 8255152219) (lf 3195179)) (node (lf 12147925139) (lf 9224227824150620029082) (lf 129757943185604) (lf 12080930868)) (node (lf 12751945878) (lf 1035945575395639430) (lf 16040911023) (lf 123159530176596)) (node (lf 128104447385737) (lf 7584096337) (lf 141304224653501) (lf 128104447385737))) (node (node (lf 11342520455) (lf 3959857203) (lf 12839492372788973043788) (lf 3342667)) (node (lf 5838659603) (lf 16980091053) (lf 131407143297191) (lf 1925283)) (node (lf 29139809902597) (lf 1794253) (lf 679987) (lf 15772418144)) (node (lf 1532077) (lf 5839151123) (lf 140753999085758) (lf 1532077)))) (node (node (node (lf 1335443) (lf 12684992653) (lf 990910679573102740) (lf 3326217)) (node (lf 113811198713999) (lf 846777897163571364) (lf 12913153249393756520526) (lf 3211631)) (node (lf 972878684649324680) (lf 1614019) (lf 16712016041) (lf 13087703092)) (node (lf 56627600613383) (lf 15906480325) (lf 136905775456441) (lf 56627600613383))) (node (node (lf 13221601413) (lf 11879702671) (lf 136903762043093) (lf 3178789)) (node (lf 5570207763) (lf 136351858458792) (lf 1153045214430691536) (lf 116557896908816)) (node (lf 14832607373) (lf 6912925767) (lf 16980484301) (lf 15435874371)) (node (lf 468400752277372936) (lf 13893165199) (lf 16980598971) (lf 468400752277372936))) (node (node (lf 13355835527) (lf 3288670225) (lf 14832853147) (lf 3326251)) (node (lf 117110136283283) (lf 68723570860085) (lf 129757942939812) (lf 1597603)) (node (lf 158336117121040) (lf 43985163288584) (lf 62129856946257) (lf 14227996756)) (node (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 1153060609606779068) (lf 6789194545579406164104))) (node (node (lf 11342585993) (lf 12550840499) (lf 139103053766869) (lf 3277149)) (node (lf 14429642899) (lf 516143) (lf 9076870068535266164902) (lf 16644333688)) (node (lf 99517413531813) (lf 1925327) (lf 2023635) (lf 15435915366)) (node (lf 1925295) (lf 14698602707) (lf 17249018081) (lf 1925295))))) (node (node (node (node (lf 155655) (lf 4094042157) (lf 51132995510293) (lf 3195139)) (node (lf 11611021453) (lf 33538661834789) (lf 15101305045) (lf 3293535)) (node (lf 14429642887) (lf 4228259873) (lf 62129454243881) (lf 13087604776)) (node (lf 11342749829) (lf 5436448837) (lf 1859795) (lf 917611))) (node (node (lf 2483101701) (lf 3288719399) (lf 51682885648406) (lf 3293461)) (node (lf 2951695242168969052168) (lf 4228276263) (lf 53332690051105) (lf 3187075)) (node (lf 1532059) (lf 5704884293) (lf 876643) (lf 12080472116)) (node (lf 127005338443943) (lf 1695823) (lf 1153058410315186360) (lf 127005338443943))) (node (node (lf 1105927) (lf 12819226767) (lf 136904298930389) (lf 3326245)) (node (lf 7748434236364146507923) (lf 4228341787) (lf 1153045214430691536) (lf 15771762704)) (node (lf 120958896734348) (lf 127008023109831) (lf 1957999) (lf 917571)) (node (lf 97318121824393) (lf 7583965263) (lf 68727731888189) (lf 97318121824393))) (node (node (lf 1122313) (lf 97318390276241) (lf 68725987057755) (lf 3227973)) (node (lf 14295408773) (lf 11658900734477227950124) (lf 468430992672604198) (lf 15033172003)) (node (lf 811043) (lf 745549) (lf 508967238012370992) (lf 14362173526)) (node (lf 8560118009301034107016) (lf 123159329751184) (lf 17249001711) (lf 8560118009301034107016)))) (node (node (node (lf 1106053) (lf 7315365933) (lf 50583239688212) (lf 3293443)) (node (lf 13758734477) (lf 29140413874196) (lf 139103053717709) (lf 3309923)) (node (lf 14564139159) (lf 4161142816) (lf 8121098345) (lf 126455112319016)) (node (lf 12148056197) (lf 7315497029) (lf 2040055) (lf 16912449643))) (node (node (lf 4630814725) (lf 3154436111) (lf 119311441748119) (lf 3293463)) (node (lf 936828446616682632) (lf 4161159190) (lf 53332622934048) (lf 3342715)) (node (lf 10403094669) (lf 117111747289221) (lf 1925347) (lf 138550545711156)) (node (lf 1035923583082487970) (lf 6375989319) (lf 2056315) (lf 1035923583082487970))) (node (node (lf 2617434119) (lf 1450033) (lf 1117015867454570708) (lf 3309863)) (node (lf 1243022085866012676) (lf 12819325083) (lf 15906709701) (lf 11274616867)) (node (lf 12819030159) (lf 1035945575865442498) (lf 13503521126143666798638) (lf 16912449603)) (node (lf 101716705222821) (lf 7583965261) (lf 68727664771132) (lf 101716705222821))) (node (node (lf 9740061023700435124228) (lf 97318323159184) (lf 68725987057741) (lf 3244363)) (node (lf 14295670933) (lf 12685058221) (lf 131407277777063) (lf 876579)) (node (lf 1859747) (lf 12175328519692063703106) (lf 1007667) (lf 138552827412566)) (node (lf 10994736881380318609442) (lf 6107603027) (lf 1153058960071049406) (lf 10994736881380318609442)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 990910679573217428) (lf 3178761)) (node (lf 113809185431687) (lf 103916265447589) (lf 9298167940976811344076) (lf 3244397)) (node (lf 101165137297544) (lf 581699) (lf 16712016103) (lf 136350717116456)) (node (lf 56628003282983) (lf 15906513101) (lf 2023639) (lf 138555109113976))) (node (node (lf 13221568645) (lf 4058562945784431820814) (lf 1108004270018969750) (lf 3244321)) (node (lf 1204243) (lf 136901614280873) (lf 141302345474265) (lf 98965710602256)) (node (lf 14832328845) (lf 1630279) (lf 68727060930605) (lf 14362894422)) (node (lf 22542605918217) (lf 16040730831) (lf 13946297033705294348346) (lf 22542605918217))) (node (node (lf 11208302727) (lf 3288703017) (lf 6376087635) (lf 3244331)) (node (lf 14295408787) (lf 1548349) (lf 129757943185572) (lf 548899)) (node (lf 12751945870) (lf 5436399685) (lf 131407143362735) (lf 126458065109076)) (node (lf 128105521225897) (lf 6510223377) (lf 141304224522429) (lf 128105521225897))) (node (node (lf 9731907717) (lf 3557187603) (lf 123709890978005) (lf 3178833)) (node (lf 5838659591) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 917539)) (node (lf 29140078338053) (lf 1925325) (lf 67076786634802) (lf 15033303136)) (node (lf 1925293) (lf 14430150867) (lf 137455464202430) (lf 1925293)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 1761367) (lf 3178773)) (node (lf 11745222791) (lf 846777897163571348) (lf 1576312652513886286) (lf 3285391)) (node (lf 118759605059720) (lf 1630403) (lf 136355080093864) (lf 116560312827956)) (node (lf 6912598055) (lf 13758931085) (lf 141303956185305) (lf 6912598055))) (node (node (lf 11074183301) (lf 16040468655) (lf 14564384981) (lf 3195173)) (node (lf 3025491222364862709779) (lf 1531963) (lf 123709823844560) (lf 117657408552976)) (node (lf 103364428988556) (lf 5839052807) (lf 16980484269) (lf 15436636262)) (node (lf 468400752277356552) (lf 16040714383) (lf 2056411) (lf 468400752277356552))) (node (node (lf 11208417415) (lf 7583703081) (lf 14698569883) (lf 3277117)) (node (lf 1220741) (lf 4094074925) (lf 1892455) (lf 14227767331)) (node (lf 1335331) (lf 57179302821896) (lf 62129856716849) (lf 136353669906516)) (node (lf 8560118009301034123428) (lf 123709085573265) (lf 1139548160517701820) (lf 8560118009301034123428))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 14832853205) (lf 3342685)) (node (lf 1237127) (lf 1564859) (lf 9076870067985174806694) (lf 16912449571)) (node (lf 95119098552453) (lf 1794243) (lf 2023603) (lf 15772467302)) (node (lf 1925307) (lf 14430134419) (lf 141304224751841) (lf 1925307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10922dbc5290b6d 0x126c2124799867a 0x124c2ef479b8686 0xa923cfc2d70f3b) (w 0x1e86075818905de 0x1e8e07581830549 0x6423d2c3ed084d 0x4fa3d3c0df01c2)) (q (w 0x10223d4c2170432 0x2423d5c5cb0ada 0x165c21847ad873e 0x139c2b982b08f5f) (w 0x1ece19e842a8f63 0x17b23dac24b0149 0xaba3dbc57d0b06 0x15d421347b98ade))) (q (q (w 0x10406d80208f77 0x105a3dec415082e 0x1f062ec87bf8b06 0x17623e1c273055d) (w 0xfb420547c58b72 0x1f262cb84348f8f 0x39401047cb8202 0x36409f47cd81aa)) (q (w 0x3fc01047cf824a 0x15f421b47d181f6 0x1a7c32644338866 0x19362fc87c4886f) (w 0x78a3e9c72d0e5e 0x3a420b47d5830a 0x1f66354866c8faf 0x10923edc5b90bb9)))) (q (q (q (w 0xae438b47dd87da 0xbc42ee47df856a 0x8023f0c5fb0b72 0x17e42d247e38602) (w 0x1c0c15d872c8fcb 0x16e42ed47df8fbe 0x1fa60d480648fcf 0x3e23f5c5fb0fb5)) (q (w 0x8bc15647ed8c56 0x9cc147422f8466 0x118c29985de8467 0x1846308862e8fdf) (w 0x1d72317c1930559 0x19ca3f8c72b01d2 0x7bc1b7865b0d12 0x1fd613f829e8fe7))) (q (q (w 0x19723fbc2d70bb9 0x105a32ec1ef0c2a 0xbcc2ee47f987ee 0x1ff617c830e8ff7) (w 0x1ffe07080e30e3d 0xe0a400c493082d 0x802401c47f0922 0x1d3401048058422)) (q (w 0xfb4206474d8dfa 0x163c2fc85a6900f 0x5a40b581e29013 0x20362dd84609017) (w 0x7ba407c5750819 0x163c2d4465b8cb6 0x131e24684c69023 0x204e38682bb0ef1))))) (q (q (q (q (w 0x54a40ac48d0ff5 0x1cdc3e848178252 0x1f4240cc1010dca 0x1ef240dc7330dc2) (w 0xe6c26a47bd9006 0x97c18748038742 0x2cc0858158903b 0x106240fc15b0d7e)) (q (w 0xfdc21a48218666 0x1f2c2c185f69047 0xe4c1cb84d4904b 0x1c7a414c3e3104f) (w 0x34c010482b8572 0x37c090482d81be 0x20c61ce8544905f 0x173a419c2f90bed))) (q (q (w 0x1f6434e483585c2 0xfdc3de483786de 0x18c0b5831f06a2 0x20e6192835a8f7b) (w 0xab241dc2f90559 0x16e42f6483d84e6 0x195c3528608907f 0xc9426a4841801a)) (q (w 0x1814332832a9087 0x1512422c36f0cd6 0x211e26a84d90436 0x151410a821b03cd) (w 0x212e17882009093 0xa942c585d70835 0x14cc2b4484d8542 0x2146231841a909f)))) (q (q (q (w 0x1732425c2eb1095 0xb842e648538a66 0x215e0c982b090ab 0xa2a42cc333108d) (w 0x19c1ae485b84e6 0x217e289835a90bb 0x1182430c3250811 0x120423048638252)) (q (w 0x21961fe85bb0252 0x802433c53d09ad 0x135a434c2ed05ea 0x1854309486b830a) (w 0x185613f80c68c27 0x79c26c82151061 0x20c615b818509ae 0x7d414185bf0b19))) (q (q (w 0xff419a80110a8a 0x21b64188383108e 0x6b2437c0c9081d 0x21ce031887182d6) (w 0x1fd243ac8430811 0xf5425647f581b2 0x21e61ea84b090ef 0x173a43dc25f0621)) (q (w 0xc7c1a8487d8b5e 0x22061ea84b290ff 0x6b2441c2e10619 0x802442c239038a) (w 0x97c0de48878b82 0xd82445c5131113 0xac2446c51307aa 0x14dc2e6488f84e6)))))) (q (q (q (q (q (w 0x182c304800c9123 0x182e1d084d48c13 0x136429983250f55 0x49c0aa489389ae) (w 0x225e0218190912b 0x80244cc38f0b95 0x21040f7489b834e 0xdc1ce83349083)) (q (w 0x61441884d709b2 0x227e4408714913b 0xa32450c3d70965 0x229617088a384e6) (w 0xffc2e082810b19 0x61c0c080210402 0x22a61ea835a914f 0xab232bc65703dd))) (q (q (w 0x19bc1b748ab8ae6 0xbbc17482008cdf 0x22b62b685ce85d3 0x17e43ca48af8812) (w 0x1fec2c282a29163 0x22d62df88629167 0x21b245bc54109ad 0x13641ce8335006e)) (q (w 0x10c19a486d89ae 0x22ee13882ac9173 0xa0a45ec263061d 0x2040a340c5818a) (w 0x230629f85de917f 0x135a461c3e30169 0x11ac20448c58a7e 0x232644e81ac918f)))) (q (q (q (w 0x180e30286030019 0x12ba302c531110d 0x15b443a488788da 0x232e2e885cf0a66) (w 0x17ba466c1290705 0x5ac44248cf8b72 0x164427a883e910b 0x10f43de48d18bf2)) (q (w 0x234e0c780208f7b 0x235621485750561 0x214a46bc33309b1 0x4940a1485385c2) (w 0x236e1de835091b3 0x237604382670169 0x173a46fc0870161 0xac2470c28d0ade))) (q (q (w 0xf5c25848e381e6 0x239e199841a91cb 0x31a474c3330839 0xbfc2fb48eb824a) (w 0x23be2fc872e91db 0x16ac2d288f18572 0x23ce27885910896 0x2b4059808907c5)) (q (w 0x23de05986cc91eb 0x8e4445806700da 0x5ac0c981ad0e32 0x13c4031831f113a) (w 0x23bc2fc88b109e6 0xd441be83b5077a 0x164447885ab088a 0x23cc2788063063e))))) (q (q (q (q (w 0xae441f872e913b 0x13c42c8889d0b4e 0x1dc057489d89ea 0x23c6201858c91df) (w 0x16aa479c06d1115 0x17e441f48f98896 0x23f6094814291f7 0x19c03688f50d99)) (q (w 0x6b438c82431116 0xd1c2d582bb110a 0x18c0b58193088a 0x164427888b10946) (w 0x4940a848ff91a2 0xed403388f69203 0x90c1a8888b11e6 0xaec44281ad0e32))) (q (q (w 0xc7c0b581930b56 0x164427888b100c6 0x23c247bc8d111fe 0x49c06281250bca) (w 0x10a4079815302b2 0xd441f6837b077a 0x5ac47b844b0ec2 0xa14031831f066e)) (q (w 0x1dbc44e859109e6 0x5622f2c8d111fe 0x43c0d682430482 0x17942d385a50576) (w 0x13c4031859102d6 0x227606181528bcb 0x23e2468c06706c1 0xb442c648f18576)))) (q (q (q (w 0xb942e642d385a6 0x4040ac48f78a6e 0x240e033811691ff 0x1f64340490581e6) (w 0x23ba3ecc4a106de 0xb8446548ef8102 0xb3417b48cb88da 0x24260a08213120f)) (q (w 0x82476c5c111d9 0x242e08b812500f6 0x54a486c2430149 0x843e8890f824a) (w 0x1f461da83bd11de 0x179427884f31195 0xd4418f87d09197 0x1f46031831f02d6))) (q (q (w 0xc42488c46d1101 0x20b4485491384ba 0x56407988d4905b 0x18c18f88da9217) (w 0x20f417c890a91b7 0x236e46d83370326 0xc42485c0670165 0x9041a883b5103e)) (q (w 0x1c2c0d6825f0486 0x1dac47c82bb110a 0x16440b588db0ea6 0x232c2788063063e) (w 0x209240fc5e505c2 0x16ac15d81ad0482 0x207c031844502d6 0x207e27a84f10b22))))))) (q (q (q (q (q (q (w 0x23fa465c2b90b55 0xaec0d682430482 0x11142d5806302d6 0x1ada46dc4f10b22) (w 0xed4479888b1216 0x12ca479c31f06a2 0x11b41ed88ff82b6 0x90c479872a9217)) (q (w 0xaec3ef8885035a 0x166c0b581930572 0x23ce46d881f00c6 0x1c7c3e8890b0d6d) (w 0x20b40a947d191f2 0x1f44395482d81e6 0x164427888f30bca 0xa823e8c81f11b6))) (q (q (w 0x16142fb481f831e 0x1f3446982a09217 0x4419a88468f9b 0x13cc120890b0f9a) (w 0xd441be837111f2 0x23cc3e8816b11b6 0x18c27884f50b86 0x23242f28591063e)) (q (w 0x23e43e8835106fa 0x16440b588db11e6 0x13cc2788063063e 0x169a2f2c5e50b86) (w 0x1f460d687cd8576 0x135a464c44b0b49 0x9043e848b99172 0x13d4031816b0bea)))) (q (q (q (w 0x23323e8c59109e2 0xc7c0ac8155077a 0x234e1ce84d6919b 0x1514423889709ad) (w 0x236e1da84be912f 0x22e2479c3d90ad1 0xd441b888470a8a 0x22e618f84450896)) (q (w 0x225c1b8882506a1 0x18c18f816b1172 0x232a412c1b30eea 0x7c412088251172) (w 0x18c2c8816b035a 0x1dd427a84f309e2 0x17f42f281b30bf2 0xfdc20c44f58fa2))) (q (q (w 0x5ac4168428904b 0x204c47c875507da 0x13c419b85910b36 0xd441de84f50e1a) (w 0x17943e885fd0ec6 0x21b21a8c063063e 0x17f42fc8775114e 0x18c18f816b0f7a)) (q (w 0x13c42c885fd0eea 0x13d438681a709e6 0x1f442fe8351068e 0x10f42d543518bca) (w 0x13ce2b884e289e3 0xf641b044f58852 0x1f4605181568f7b 0x16a2409c0990165))))) (q (q (q (q (w 0x133427d482d888e 0x51a436c5910a2e 0x15541004897810e 0x22e61fe8430914f) (w 0x136a485c5170b4d 0x16444854915864a 0x245e2b884e69217 0xa8248cc19b09d1)) (q (w 0x246e0728121006a 0x130248ec56b09c5 0xcdc27f491f88f6 0x46a491c5471243) (w 0x16aa492c11f0066 0xa92493c5910a2e 0x1134493492981c2 0x24b61ec83629257))) (q (q (w 0x245c214492f80da 0xb5609382d49263 0xa92411c43b1045 0x50a019c033006a) (w 0x14cc26d4933824e 0x90402f81ac926b 0x24de2ed8790835b 0x24e63ab83ed0ec9)) (q (w 0x201249dc33d0ed5 0x16427d48058476 0x24fe0748418927b 0xa724a0c4ff0a3d) (w 0x165427d49438b12 0x251e2c482a0928b 0x24fa4a4c59909fd 0x184c006494b87ee)))) (q (q (q (w 0x253610a84da8c27 0x10a24a7c06d06c5 0xcf42744951867a 0x25562a385f692a7) (w 0x844134495785f2 0x15c02d80ac92b3 0x14cc1e1856892b7 0x257e26684f692bb)) (q (w 0x17c24b0c0370831 0x16bc157896385f2 0xbfc2f849658ade 0x17d24b3c6050402) (w 0x1ed22f9c5f30af2 0xf43d645f5877e 0x1ed602d890c8f5b 0x6ba0d6c16b0359))) (q (q (w 0x5b414141af82d6 0x156e296855a8507 0xd4a1a7c31f069d 0xc842014353863e) (w 0xcd618e83348807 0xd520d8c16b0361 0x14ac2a24355863e 0x6460b481908a8b)) (q (w 0x13c2062c2d10189 0x10fc4a542d18b26 0x20160b4880489e3 0x14e229dc5230a75) (w 0x58c0d145398a46 0x1e9e0b487a68347 0x153a195c3150655 0x14942a8454f8a4a)))))) (q (q (q (q (q (w 0x1536292854c8aa3 0x5e2265c5270995 0x5840bd417982c2 0x2126295884882f7) (w 0x32307c60f0019 0x183400646078c0e 0x183632981ee801b 0x7ba329c65503dd)) (q (w 0x19ac1b741ef8cb2 0x1966336836e8cab 0xdba335c67106dd 0x19d41b7466d8ce6) (w 0x19c634684ca86df 0x132a339c6910995 0x1aac2db44cb8d1e 0x1a3635785b68ceb))) (q (q (w 0x18322dbc6ad0b6d 0x1a9c32a460d8d4e 0x188635486208cab 0x1a5231fc6a90c7d) (w 0x1aa4303468f8d52 0x194e35486528c0f 0x188a32cc6a90cb1 0x1a9432046238d4a)) (q (w 0x192e352864a8c83 0x19c2333c6a50ccd 0x1a7c32146718d4a 0x186e34f861a8c87) (w 0x7ba006c69f0019 0x1a7c33541ef8d3e 0x189e34486268cd7 0x19a231cc6890c71)))) (q (q (q (w 0x1a2434346698d12 0x183e344860e8d0f 0x191a336c6890cd9 0x198c31846478cc6) (w 0x194633186508c63 0x18a230ec6630c39 0x198c33046298cc6 0x18ee331863a8cc3)) (q (w 0x82331c7450041 0xc84010437986f2 0xc7618e80208643 0x82344c6d90041) (w 0xc4c01046918e86 0xc7e18f80208627 0x82191c3230041 0xdfc010437386e6))) (q (q (w 0x1a56383802086ff 0x8234fc7330041 0x1d2401046a58ea2 0x1aa639b80208d4f) (w 0x82355c73f0041 0x1c7401046ad8e76 0x8635d80208d5f 0xe0a00fc01f0705)) (q (w 0x541c146bb8dba 0x6e00d8382802b 0x198a1c1c6f50d75 0x5b406246638dea) (w 0x1a260af8688818b 0xc4a348c6f30d21 0x5bc19143138db6 0x19ce0b386728647))))) (q (q (q (q (w 0x19c2265c1670995 0x1b4434a467182ce 0x1a7e370869e8d2b 0x1a9a352c7010d49) (w 0x1b9435446a78df2 0x1aae37686aa8d53 0x1aba356c6e90d59 0x1acc01046af8daa)) (q (w 0x1ace289892e8043 0x174235dc51d1061 0x10642318587126a 0x9d442046d9883a) (w 0xa340ba86dd84ee 0x7c3a647078522 0x1c763c680150036 0x1cce0c2827f0541))) (q (q (w 0x1cde06b80e70d29 0xa8239dc33d0e49 0xfec18e473f8306 0x1d1620e87d70e87) (w 0x106a3a4c50f11e5 0x91c0564751864a 0xf541b148318476 0x203e407828c91e7)) (q (w 0xdba486c5b90be1 0x15a2497c3c907a2 0xb523f7c4b30fde 0xaac0de42d584fa) (w 0x148c2928564926b 0x58c0b081b89297 0xffc08280c692d3 0x25ae06c812504fe)))) (q (q (q (w 0x14ea4b6c0470645 0xaba34cc66d0d32 0x324206496f84f6 0x25ce232840892e3) (w 0xaba4bac5971219 0x7bc32f49778aea 0x2540ac465f85ce 0x25ee0cd84e692f3)) (q (w 0x102a4bec1990561 0x26062ef897f88c6 0x2b24c1c5330ac5 0x261e04a8985810e) (w 0x158a1e8c3d10965 0x1e3a4c4c5230a4a 0x262e29185290b9a 0x15da4c6c5290b95))) (q (q (w 0x16cc2e7498f84f2 0x264e2cb85f69323 0x265618c83150811 0x19da4cbc33706c1) (w 0x15cc27346778caa 0x8a411382b29333 0x26762cb84389337 0x6ea4c6c5231319)) (q (w 0x17424cfc16302c2 0xb6c4c849a1840e 0x13c02884e69323 0x26961e283609347) (w 0x6ea4d3c0430639 0x8244d049a98056 0x26ae30085f09343 0x269a4d6c0ef0835)))))))) (q (q (q (q (q (q (q (w 0x16bc2fb49a782d2 0x26c61cd8044935f 0x26ce1c3838b0f55 0x173a4dac2e31081) (w 0x95c32d49b78b62 0x6c35449b984a2 0x26ee3b4801f002a 0x10224dec2fd061d)) (q (w 0x120438e49bf87de 0x16f42ef49c1892a 0x270e192835e8b7b 0x25ca4e2c4530941) (w 0x105a4b9c66d07de 0x1f9a4e3c3f7087a 0x15442b249c98bf2 0x27361dd85f69397))) (q (q (w 0x12ca4e7c3b507c5 0x14c42f643d387a6 0x5b40b4829c93a3 0x274629689d093a7) (w 0x10e24eac5850541 0x1a9a4ebc0f3066e 0x27663c4801f0036 0xa8a4edc2e30621)) (q (w 0x91443849dd84fa 0x10624efc4fb09ee 0x66c0dc49e181ba 0x9242ad49e382e2) (w 0x279e4ba883f13cb 0xc824f4c4630ff5 0x2240a349eb87fe 0x27be04a80ac93db)))) (q (q (q (w 0x12c24f8c19b0aa1 0x27ce1e2835b075e 0xab24fac9950e61 0xac24fbc2fd033e) (w 0xea427149f98342 0xc541ad49fb875a 0x151c27249fd862e 0x173c2d7856b0bee)) (q (w 0x13dc1a884f893ff 0xeec1a943518b1e 0x16a2501c4ed1403 0x16a2502c593088a) (w 0x17f44084a078bfe 0x3ec07f86949023 0x282e201858c9413 0x283622181010869))) (q (q (w 0x24f2507c53309b9 0x1134408493d80ae 0x284629f85da9023 0x15a2509c0770241) (w 0xffc21a4a1587b6 0x1dc34a4a178b26 0x286e07d80ff1433 0x287603880ff023d)) (q (w 0x48250fc5090e1d 0x46a510c11b00aa 0x251c26c4a238202 0x289e2bd84d8944b) (w 0x23b2514c9170f31 0x143c38a4a2b8a8e 0x28be2c885a6945b 0x162c2ef84d30835))))) (q (q (q (q (w 0x176a518c29f0b0a 0x37c34a44d189a2 0x179427c4a3381a6 0xfb43cc45e589ee) (w 0x37c03b8116946b 0x145c26684d4946f 0x26411c80ac9473 0x13342f24a3b90e2)) (q (w 0xd8251ec5910a2e 0x163c4864a3f867a 0xb8c4d083109483 0x114c22b840a9343) (w 0x58c0b282ac88af 0x2916266858c9487 0x291e20a8041082d 0x2652417c07b105d))) (q (q (w 0xf0c1ae4a4988da 0x30e06183129497 0x562526c2730aed 0x30a527c5f30496) (w 0x63c18940c381ce 0x294614f82a504fe 0x1f5a529c0c3082d 0x143c4544a558892)) (q (w 0x27f252bc315062e 0x1d1a52cc3c30a1e 0x63c1514a5794ae 0x2976051815894b7) (w 0x297e15a81850549 0x1f2a530c2c5131d 0x1ce2531c3f7087e 0xfdc5294a6594ae)))) (q (q (q (w 0x19c5254a538886 0xc5c0808119097e 0xc644b88443062a 0x292e5298731062a) (w 0x294e18c83170851 0x201c064885d0231 0x46242ec315062e 0x1cc4061841d006e)) (q (w 0x217625f83c310ba 0x1ec1af85150e09 0x299e18a831700ce 0x1ba534c50f0e8d) (w 0x1a143a3861b07b2 0x240028369093e 0x33a004c4a306da 0xda424f86810c42))) (q (q (w 0x128c1b6800b000a 0x240d982bd050a 0xc5c534835f13fa 0x299c08b859b062a) (w 0x3243988315100e 0x21742248731100e 0xc5418c8317084a 0x292c39a8a5301e6)) (q (w 0x494189400594ca 0x11244fa4005800a 0x70427c400b88c6 0x299424380048383) (w 0xdb6231899486d3 0x1600283690e62 0xda61b684870e61 0xdb626283b902b1)))))) (q (q (q (q (q (w 0xc5418b851506bd 0x86e10d81908c37 0x217618d831712f5 0x1faa525c64102f1) (w 0x29ae1798a67891a 0x112c073849311d1 0x14f42ef4a6d8626 0xbcc0758a5a94df)) (q (w 0xc642d7857694e3 0x17e43a54a738636 0x29cc2ee4a75800a 0x52539c27314ea) (w 0x176446785590a7a 0x1d042c785b90602 0x29cc43484630bf2 0x26542318a710e36))) (q (q (w 0x1cc418987410db6 0x4a4002874b14da 0x16e418085f094db 0x3ac15c8a5094e3) (w 0x1d2c53680c505e6 0x16b2528c313000a 0x10f421a4a6d8a3a 0xae414f4a738b26)) (q (w 0x29de03e811694eb 0x1692520c5f91481 0x4945284a798b22 0x29ee0c7804494a3) (w 0x29f603b88a10d71 0x2164199860b0839 0x1ae2305c7410b42 0x29f603b8a7d02b6)))) (q (q (q (w 0x464305814b0be1 0x30c5288a7d0242 0x143a5844b0626 0x182e2c385830afa) (w 0x30c305846311d1 0x143a5844b0626 0x143a5844b1042 0x1eba061c3130186)) (q (w 0x30c39c460b868e 0x143442e40c3824a 0x29fe524873894fb 0x29443a780c30e62) (w 0x294612e830e8187 0x169428b8a7d0e79 0xaec382858f0bfa 0x30c53ec811089a))) (q (q (w 0x29e2002c0050e96 0x145c2d240c38a2e 0xf0c23184be94f3 0x2a0e241841c9503) (w 0x140428e885d0e09 0x10d242ec5170e7a 0x10ca542c43100c2 0x1692543c1070692)) (q (w 0x2a262c985f9088a 0x164c1fb843d1509 0x29fe2208a7e9517 0x17f439c846d13e9) (w 0x1d3c53f85930b4a 0x1454587311512 0x29243a74a7f90ba 0x219c19a84d89493))))) (q (q (q (q (w 0x16442fe8a789513 0x13642a0819094f3 0x100c00d832d09aa 0x232c062858d08be) (w 0x28f42a985e30576 0x5c3a085ab099a 0x164453f8005001e 0x30c28b8a790e72)) (q (w 0x2a3e2268738951b 0x1c143a383d510bd 0x1ce428b85a70576 0x164418a8317089a) (w 0x2a462c0835090bf 0x291422f844b0805 0x164400b8a3d0bc6 0x2a3414280c510be))) (q (q (w 0x1f5222fc00514fe 0x144c03387050352 0x10921aec35b06ba 0xd723eac319062e) (w 0x1d1c1ea8315062e 0x168c2cf845f0e36 0x2a3c546800510be 0x614150435d951a)) (q (w 0x15f426785a488bf 0x217e07f81588b47 0x17f426083690e71 0x17c21b4ca8f0e72) (w 0x163c53fc5ed13ca 0xc5c28288a8951b 0x1b62547c747062a 0xa2c14681710192)))) (q (q (q (w 0x2a56064828c9527 0xd7439e8a8f06d1 0x21c3f1815886bb 0xda63a086db012a) (w 0x1cf61ae8a570e95 0xfdc21f80e31001 0xc644b881188fc7 0xf0c2564801862a)) (q (w 0x15e42c18a8494af 0x2a5e0718730951f 0x3cc0818a530e69 0x4644008a969533) (w 0x1d430d87049003 0x2a64400861b80ce 0x1ae41b480ae9003 0xd7c1e1800900da))) (q (q (w 0xc6418b842513fa 0x110c39a8315024e 0x1cf439c8a991002 0xda6002835d0e96) (w 0x25435c806d0011 0x29a44fe835f06d2 0x1cd418b8425062a 0xd743a588010886)) (q (w 0xc6439e8739000a 0xd743a580050c36 0xd7607f8116800b 0x6cc15e82e90285) (w 0x54c08b82470012 0x324079806702aa 0x1f7452989fd06be 0x1d0436d8317081a))))))) (q (q (q (q (q (q (w 0x166c00283150632 0x112439884430e6a 0x105a002ca690016 0x8842a2400987f6) (w 0xc5e26684d88017 0x27f218cc487082d 0x143c00289f51502 0x296425f43698e8e)) (q (w 0x1d1c1b48487000a 0xda61db85f2800b 0x12fa30dc2e31121 0xf642b346b98916) (w 0x87c2a2473d84c6 0x118623d84609003 0x1302448c3fd1509 0x164452249f58bfa))) (q (q (w 0x294e28d85aa948b 0x160028a7d0e95 0x1f32502c2bb1409 0x217642e87cd8b1e) (w 0xf5452cc51313f9 0x1439c885d0e0a 0x29a612f856690bb 0xb841454a7d8a8e)) (q (w 0xaec52c8704952f 0x17e45244a598b56 0x2176002873910ba 0x29624fec50113f9) (w 0x163c42e87310896 0x1439c83d513fa 0x27f6070811a90bb 0x1d1a524c0f3055d)))) (q (q (q (w 0xb5c186485d90ba 0x2a6606488a294b3 0x21743a5800514c9 0x21761a98430800b) (w 0x1fe2532c46d0811 0x2a6e07487f9887e 0x1cca54ec3fd0869 0x86c26a4a9f81aa)) (q (w 0x207210dc58709b2 0x213c2ef481d85f2 0x2a860ad8310909f 0x1f12551c5f90b51) (w 0xa823e2c4850bf6 0x93c1854aa581d2 0x61406a82a0954f 0x2aae10c81909553))) (q (q (w 0x1a7a556c7bb0561 0x1d6c00d8015003e 0xb5617f82d4955f 0x2ac606a80e50d3d) (w 0x10cc21a834d13d5 0x2543f449eb8b32 0x37c34f47e9869a 0x2e44204ab381a6)) (q (w 0xab44fb82b105f6 0x61413e829c9083 0x2ade1f68428956b 0xdba55cc59509ed) (w 0x13f255dc39108a6 0x10c0c844fd8b2a 0x117e064845e957b 0x16f610088690b79))))) (q (q (q (q (w 0x2afe06580cd0c25 0x2272560c46d115d 0x17ec2f8489d8182 0x2b162c1857d1587) (w 0x2b1e284850f0f01 0x87c564c2cb0401 0x2762565c5dd0bb2 0x7724ecc789002a)) (q (w 0xa32566c03b0062 0x165c45c46dd8dba 0x2b4607f8118959f 0x46a569c0d70831) (w 0xd5c2564ad5889e 0x2b6620388a295af 0x5e256dc54109b5 0x183c32080f712fa))) (q (q (w 0x174256ec65b0cae 0xefc2ad4adf841a 0x2b7c1454ae18496 0x7ec17b4adf85ca) (w 0x14c2144ae383e2 0x139a572c0f70562 0x145c3758ae7867a 0x2ba60b381630a02)) (q (w 0x1114371858f0b4e 0x5840b28a9695d7 0x2bbe33685b695db 0x2bc60b281630561) (w 0x1a22576caed0da5 0x2bce03a807b0e66 0x2b9a57ac3370855 0x24fa573c16702c6)))) (q (q (q (w 0x3c439f4af78896 0x1cfe12f896881e3 0x25a606a80e50d11 0x279257cc0150d11) (w 0x20fc48689eb0776 0x40c2cb85fb0866 0x2be24f2c15f001e 0x10cc3e483bb07fe)) (q (w 0xedc00a4af98de2 0x2be407e8689098a 0x924565848908f2 0x17ec2dc883f121a) (w 0x2be6378815f0b2e 0x2be257dc5110e7d 0x140457349e593ca 0x281c2d685910dd6))) (q (q (w 0x27964f286e30bfe 0x47a503c58b0541 0x19c4cf4af981e6 0x267e3678af115f2) (w 0x2be403a89690235 0x25a64cf8af101e6 0x1bec4cfc50f0ded 0x25a64b489e515f3)) (q (w 0x1b3c4f2cafb0ded 0x25a415c82b50df6 0x1bac2ca85f092d3 0x290c2d78ae705f2) (w 0xfb40b381650aee 0x1b7c22686fb133e 0x25a422186e30892 0x2bac2d449698bf6)))))) (q (q (q (q (q (w 0x1bea4cfc2b90b1e 0x267e4cf89e593ca 0x3a423187c70dbd 0xbcc52f85dd0192) (w 0x1b3c17c89750dc6 0x267e52185b9133e 0x118c29982d70bbd 0x56c25985690622)) (q (w 0x29da573c26307b6 0x1b3c57880f301c2 0x1bec57386b115f6 0x267c2dc86f70bf2) (w 0x1fa24b4c9690dce 0xad44b447e980e6 0x1bdc37d8afb0d9e 0x2be24b4c99f0bf2))) (q (q (w 0x25a64cf89690bf2 0xae44cfc445124d 0x2bc639f86f695d7 0x111457cc51d0b55) (w 0x2bc43678afd8b26 0xe7419a4af18572 0x135c26c803715ff 0x1bac0c284cd0d76)) (q (w 0x1bdc28985050d9e 0x25a4378850105a2 0x10e2168caf10572 0x2c062fb8af18b06) (w 0x169a39fc73f0d9d 0x2042581c58f0bfa 0x2ba43714b058572 0xc945124b0785a2)))) (q (q (q (w 0xfb420584090192 0x2c1c16886e308da 0x2c1437389690dfe 0x2a92168c185056e) (w 0x1b7c512c8f90afe 0x2c1c15b818505a2 0x44457942d18e7e 0xadc26685ab0d76)) (q (w 0x144c28286cf0dd6 0x163c16889690de2 0x1f1a168c6f7160e 0x49430a46eb88da) (w 0x14e42e6496987f6 0x2c1e15a8a7695e7 0x45c03d80750d11 0xb444f24689856a))) (q (q (w 0xad454f868885a3 0xac407982d10d9e 0xb46070816502c6 0x2122344c50b09c9) (w 0x279626b84d9073a 0x21fa41bc8370a9d 0x2c2627c8a9f8776 0xa2a576c2d115d9)) (q (w 0x1b4c0b081650fee 0x1bfc24685fb05a2 0x5942bb85af15da 0x4623fbc3ed02ce) (w 0xf245774b0b889e 0x12bc258845508d6 0x2bbe37786d703da 0x19ac1e8c46b07a1))))) (q (q (q (q (w 0x2bbc24d84990cea 0x1bdc37786d703da 0x5841458a43060a 0x59c0b2857715da) (w 0xb4436987f70dce 0x594147416787da 0x7b616886d302c2 0x19d616b84930bb9)) (q (w 0x59c36f858f1191 0x1bbe2c1841a8daf 0x2bb437f85f90dad 0x19d414546d795d2) (w 0x2bb437f81610b72 0xb4436981670dbe 0x994409467582ca 0xf0c409c07d0fef))) (q (q (w 0x143c57387ef0d62 0x50c11081270402 0xc14249879d028e 0xa2c36782d70606) (w 0x1bdc0f680c915f6 0x19d42dc85fb0dce 0x1bc40af81651486 0x1bfc0b386df02c2)) (q (w 0x1b4c36b86fb15da 0xe2423a415f85a2 0x7b657686fe82cf 0x281439f46758bf2) (w 0x140437b815f0dc6 0x19d42d246b18cea 0x1b8c2c986b1088a 0xcdc46845a582be)))) (q (q (q (w 0x1b8a358c1190ceb 0x17620afc15f12ea 0xbe40af46cf892a 0x10c19a415f9486) (w 0x2bb40af86fe8087 0x1b5e033836282bf 0x1fba36fc38f06c5 0x16e441e8303060a)) (q (w 0x143c1ea828b05ae 0x5840b281630dee 0xb4436985a50df6 0x17ec0f641618dce) (w 0x58437f415f82be 0x132a0afc15f15da 0xc6c33841618636 0x59618d867282c7))) (q (q (w 0x29ca005c3a30015 0x3a455841ed87ee 0x132e2c78aa285a3 0x1fa22d2c5910bc9) (w 0x148c55d45e5820e 0x19ce15a8aa88ce3 0x1d12369c2b91449 0x148c34c46e381d2)) (q (w 0x1b9e2cb89e68d33 0x9ba378c5951355 0xf9a136c26d03e2 0x19ca137c3e906e2) (w 0x11c44d943e784fe 0x1194235836e87d3 0x1bde28a8a1e8ce7 0x20fa37dc1650aed))))))))) (q (q (q (q (q (q (q (q (w 0x66c15846ff8bf6 0x16ec24087fa8e7f 0x37606e87328e8b 0xb0616082c30559) (w 0x138a399c8ab09c9 0xfac3a847e9867a 0x127a3a8c42506b6 0x22ae32c87fb8d02)) (q (w 0x23262cb83fd0871 0x25d607a827b0561 0x226623888990811 0x10242e7802d1369) (w 0x15424d5c15f0816 0x187c06749b38462 0x2b524dac15f0c06 0xeac1b049e7856a))) (q (q (w 0x5ea502c3390fba 0x18f40bd4a1f840a 0x284e0728a12944b 0x1632521c55509f9) (w 0x17da2f3c5e70bc6 0x3ec3564a738aaa 0x14b44534aa381fe 0x26d2453c59509fe)) (q (w 0x177a554c0f501ee 0x8c42b34ab1891a 0x82434c4abb844e 0x173a34cc5630ace) (w 0xc043e84ae985c6 0x91c10e8ac88fa3 0x5540a981410286 0xab402780f8843b)))) (q (q (q (w 0x1642194247855e 0xf7c00a405580aa 0x161c20d4ac987c2 0x12c41c484ae95db) (w 0x1c1e0af870695df 0x32301c15f0c05 0x57c303400d82be 0x184e0af86128c0f)) (q (w 0x183a304c15f0c11 0x57c32d460f82be 0x19760af865c8cb7 0x183232bc15f0cad) (w 0x57c329460d82be 0x7be0af81ee8ca7 0x26e23f9c15f0fe5 0x57c32f49b982be))) (q (q (w 0x21060af88408cbf 0x2afa36ec15f0db9 0x57c56e4abf82be 0x112c21f876c82bf) (w 0x2bee222875295bb 0x1d32586c44b0eb9 0x19f2587c0d301be 0x59e0b38b118cd6)) (q (w 0x2bea589c60f0cb5 0x13e257dc59b15ba 0xf5c3664b158a32 0x2c663018616962f) (w 0x2c6e0bc860f0c89 0x159a58ec58f11f5 0x6c3564b1f87aa 0x2c863ba801f002a))))) (q (q (q (q (w 0x26e2591c61306dd 0x2c96186831105f6 0xf14593c33906b5 0xac42b984e49653) (w 0x87c0a34b2b8336 0x5ac44d4b2d8442 0x40c02a81189137 0x27ac1a98432965f)) (q (w 0xa340158b1a9663 0x2afc0b24b338516 0x26d259ac33d067e 0x12643374b378172) (w 0xe5c25f4b398936 0xc9c5914b3b8742 0x2cfe19a84da967b 0x176a490c1931241))) (q (q (w 0x135a5a0c52b0a62 0x14ac1bb84d50086 0x16443f40438a5e 0x7025a2c4ff1687) (w 0x706297852d03a2 0x13fa5a3c1630cdd 0x66c1564b4990fe 0x3040904b4b84e6)) (q (w 0x3fc3314b4d823e 0x14c42cb85ec969f 0x5c448a4b518a5a 0x2a2c1fb885c922b) (w 0x14b42f94b538b26 0x2d5e29b87f296ab 0x13d25acc19b111d 0x66c0de4b5b81e6)))) (q (q (q (w 0x2d7e19e835a96bb 0xd7a5b0c5950bdd 0x1e743c84915922a 0x136c020833496c7) (w 0x14bc2958377054a 0x135c55e84d496cb 0x14bc29581f7157b 0x3cc55b875a96cf)) (q (w 0x2dae0b1857696d3 0x45a5b6c0bd0aed 0xccc0224b6f81be 0x2dce07a842696e3) (w 0x2dd6030805d02b1 0x2dde02f805b02b1 0x21c25bcc0e1022d 0x34c18f4b7b80be))) (q (q (w 0x9a25bec11901be 0x14645bfc1fd03ee 0x2e0e3fe85f69703 0x21ae297852b10d5) (w 0x20f416b89290e51 0xbe40c981c50616 0x16542fb81c109f2 0x14bc29685311702)) (q (w 0x17da0e0cb7f049e 0x14b429882f90b2a 0xb5c1708b62838b 0x216a5b1c52b0a62) (w 0x14bc29584d702e2 0x2dfc5b1804296ff 0x2e0617e87f296ff 0x2e1629685310bed)))))) (q (q (q (q (q (w 0x20ca5c3c1830cc5 0x45a5c4c52d0a62 0xad40708b8b8202 0x2dfc4358728971b) (w 0x2e262cb8b8896ff 0xc2a5c7c24f0616 0xb7c32e4b9185c2 0x3841504b9385b2)) (q (w 0x295e2318a56972b 0x2e5e16d82e30fe5 0x28a23f6c6070fd9 0x3dc4984a29867a) (w 0x2dfc1344931868a 0x28a25bfc1fd03ee 0x12643b44a298336 0xb6c3f984ad16a2))) (q (q (w 0x1e4410785350b92 0x15245a085690a96 0xb5c3c483d5163e 0x14845aa82f90616) (w 0x7043bf824f0e82 0x198a5cccb7f0a02 0x93c1874b9b81a6 0x28744178662973b)) (q (w 0x3ec53b4b4d969a 0x4bc0a94b9f81a6 0x25407f80af022e 0x4fc2eb86009743) (w 0x29dc0a4859f0282 0x198c477808101be 0x2d341f18b9f1742 0x75c251837d06ee)))) (q (q (q (w 0x2e64135826903b2 0x175e0fb81fd16fe 0x172a5a6c6410cad 0x28825ccc5b108d2) (w 0xcd433180e90892 0x20cc1854ba386ee 0x2e9615082d70afe 0x14c4199804116ca)) (q (w 0x14ac26d824f0a5a 0x2e941524b658a5e 0x3bc127852d0a62 0xddc26d8b65066a) (w 0x2da25b2c52f0a56 0x2da609081170892 0x2e3c3b4833d1532 0x75c5b2872905c2))) (q (q (w 0x9a43c881d903a2 0x1dfc0fe81f70bf6 0x175c3ba8b7f0382 0x3945d184da84d3) (w 0x2a66297852b07ce 0x1e445a0813b0bb1 0x32454c8729114a 0xcf4295853116d2)) (q (w 0x2d443b481c10efe 0x14c424685d88277 0x75c09d4a998a56 0x9a45bf81d903a2) (w 0x17ca09dc5d70eea 0xab20e8c52d05f2 0x1dfc0ecc19b1332 0x1da419e81d10382))))) (q (q (q (q (w 0x1c4c0e0877f16a2 0x9a45bf85010276 0x70608084328277 0x14c416b82e1126d) (w 0x197435142698a56 0x110c19e87688baf 0x26660b8828a926f 0x17b25a0c54b0fe5)) (q (w 0x2d9629685310b1e 0x2dfe15d82b916cd 0x2dfc2c788f90085 0x2e3e170885a96ff) (w 0x1fa25d1c19b12a5 0x10625d2c7990ae2 0x14743894ba781c6 0x20e420e4ba996fe))) (q (q (w 0x14b42988b829757 0x163c3c48ba904be 0x167c0a7811e9707 0x19c4e885f70166) (w 0x4ec29685311116 0x128c3c4837707c6 0x56c363858f06fa 0x1dfc5d48b830336)) (q (w 0x2d925c1cb7f0a2e 0x2d965c187750bfa 0x2e0e080892513d5 0x1ca412f82690615) (w 0x1e2415d82b90e26 0x14b429885ef05f2 0x2dfc5b2859d0b42 0x167602e835284d3)))) (q (q (q (w 0x136a5b2c25f0615 0x119c2564b7f82e2 0x21ae43587129753 0x1a4a5d6c2790559) (w 0x183c4dc4baf8c1a 0xf7633b83dc9763 0xf341b1838d0965 0x14c41798ab08cef)) (q (w 0x9ec2bb4bb38a56 0x195c0cc8608976b 0x2ee617c8b64976f 0x2e125ddcabb0565) (w 0x66c3bf4b858b2e 0x12c4233892e977b 0x17ec5a84bbf895e 0x186030887e96a3))) (q (q (w 0xc2a3d9c7b30efd 0x2f0e1718bc184b6 0x201a5e2c2090ac5 0x19f42394bc7864a) (w 0x11ac259466b8cd6 0x14bc29584da8cfb 0x22aa5e5c3251793 0x48a5e6c7410a42)) (q (w 0x194c3244123858e 0x2f3e1c48568858f 0x1dfc1d783b309e9 0xd6a5e6c1c5179a) (w 0x16643bf4bd1875e 0x2f461d58bd097a7 0x17ca163c2c70345 0x18042f64bd58c02))))))) (q (q (q (q (q (q (w 0x3dc013860897af 0x2f664ba81b9037a 0xfb444c4bdb8566 0x2f76138881e9133) (w 0x47c49280550cc5 0xa440b9870697bf 0x2f8601b841c8e0f 0x2b425f1c0ed11d1)) (q (w 0x1eb43318be580e2 0x50c0a38125007a 0x7dc24380e3083a 0x2fa60c984e897cf) (w 0x6f45f5c25f0f11 0x2fb6389819300ce 0x10e134851f0085 0x1eb45f7c03b09b5))) (q (q (w 0x51c0a680b30122 0xc2c2fb82d70286 0x97c02181c50b2a 0x7dc25d84b70f12) (w 0x14ac1bb852d0a62 0x1c4c224813b0a5e 0xcf40ec4bf1822a 0x7442f685950efe)) (q (w 0x2d120e8c52d0a62 0x10c08b859517da 0x14b438981d117e2 0x112420f852f06fa) (w 0xf9c33141d181c2 0xaca5a2c07500f6 0x2fc60e288a70326 0x3cc2148043066e)))) (q (q (q (w 0x7fc37a81f703a2 0x11243ad83ed0a5e 0x24dc5f8877e83a3 0x45c5b480f3066e) (w 0x3840e882b5168a 0x14bc0ff86f503ee 0x10c5a188a683a3 0xdf40ff86f503ee)) (q (w 0x2fb4202841f0a5e 0x24de5ae877e8087 0x10e07080430231 0x66c19e89150375) (w 0x14b45a184ff0efe 0x107c297852b06fa 0x15f418c491580ce 0x3845f689150633))) (q (q (w 0x10c08c875b0e26 0x13fc5de404381c2 0x17dc17c81ad0566 0x1c4c297852d0a62) (w 0x11a45e641ad81e6 0xbf42b789ab1132 0x25d415982b105f6 0x16543bf819b068a)) (q (w 0x1e9455b8337035a 0x1c4c3a0852107da 0x18427f41ad81e6 0x2456297837d0a5a) (w 0x1dfc0cd88330565 0x107c2968531122a 0x1d6c5bd831901e6 0x7f43898043035a))))) (q (q (q (q (w 0x7445d9879101c2 0x2d1409040438eea 0x7440708043056a 0x17ec54c40438eea) (w 0x1e245dc85f6835b 0x2d9a0e8c52d0a62 0x7442ca81fd8a3e 0x6b43c882e10e26)) (q (w 0x51a0e8c72904d2 0x2b7c19a8463007a 0x7440d98b3309b6 0xa2c06480cb02e2) (w 0xb8413988a315ca 0x7dc0d6879105ee 0x14bc295837703fe 0xfb402187290e82))) (q (q (w 0x6b63ba84490eb6 0x17ec0e8c48d0981 0x19c0e289368633 0xaf45f581210616) (w 0x1ca445180c90e26 0x2a042b4483384d2 0x2ccc1068adf040a 0x1e2448ac28b0e82)) (q (w 0x228c1f680cb15ca 0xb8413988330366 0x6b439483190f22 0x2452419c7750086) (w 0x9cc41e82af009e 0x2f9c3ad491585c2 0x7dc18c82f71066 0x6b4021877503fe)))) (q (q (q (w 0xa8c01a86628087 0xb5c0708b2f0232 0xad43898beb0616 0x1f2c2c583ff17be) (w 0x2e1417c84430202 0xb845f5830a835b 0x228c06589149067 0x6b439482e11066)) (q (w 0x2e1417c8b510f22 0x110c531875b0f12 0x10e3ba80430ed2 0x9a43c6851510d5) (w 0x1e320d6c0430a02 0x1dd602182690a12 0x6b439481c51079 0x14bc2ca84f90326))) (q (q (w 0x140429687750efe 0x3844f340438086 0x1dd62b584e4835b 0x1d6a419c19b12e9) (w 0x1e9c0718bc9178e 0x2dba3d3c1f70192 0x278c3bf486b80f6 0x24562bf85950546)) (q (w 0x14c407082f30bee 0x97c17c87290a5a 0x9ec0cc89b4926f 0xb455482af0566) (w 0x1d6c1f687c70812 0xb5c2ef84630f3a 0x14c412f89370616 0x24de3c487410a56)))))) (q (q (q (q (q (w 0xc2c16b891513a1 0x180412f8b5505f2 0x9a407084a30f12 0x2bd445349158086) (w 0x1bd40fb81930556 0x2d3a4d5c52f03fe 0x2c1c1798b9f0f46 0x1c4c36382b501c2)) (q (w 0x1ca4298893715ce 0x20446149378086 0x2c1c07f86631187 0x56c3638b9f00fa) (w 0x128c09d837d06ee 0x2e524e8c2b50086 0x15fc07d80ff170e 0xbe436385ef160e))) (q (q (w 0x14c4188830d04c6 0x278e15a80e10a5a 0x27444f182d714bd 0x245430080e10e26) (w 0x1ca42518789126e 0xf4a48ac04304d2 0xbec3f943d388de 0x278e11a8566926f)) (q (w 0x2d8c1828a4915a9 0x10c13982690946 0xc2c0e281fc9493 0xaf420f87a71492) (w 0x2454389825f050a 0x19ca0e2c2690f12 0x148425784b10792 0xdba0fec0430e82)))) (q (q (q (w 0xf440fe849b0932 0xb6417e875b0cba 0xc441878b6305be 0x1d04290825f038a) (w 0x10c3c48713122a 0x7f607b8608838b 0x195a3d3c975155a 0x6d441e4a4985f6)) (q (w 0x26ac3d94a818616 0xf542b447b38556 0x195c4d5c25b041a 0xbec17e87b30f4e) (w 0xa2c01587410a42 0x24541398043051a 0x3dc07a8b328f4f 0xc2c157825b0f67))) (q (q (w 0x7140d987410f4e 0x1e9e3c4891504e6 0x19cc30780cd0815 0x27dc3cd865d0cb6) (w 0x9cc02187410a42 0x113c08f4a9987da 0x2ae40e581cd155b 0x3d454c877f114e)) (q (w 0x1e94572833701e6 0xb643ad83ed0fba 0x7dc3d38b6305be 0x14bc0ff86f50a5a) (w 0x2454139841f0946 0x7360e282690086 0x14840fbca4b0cad 0xc44254856883ff))))) (q (q (q (q (w 0x24c237ac25b041a 0xbf40ff47a78342 0xac0e281b305f6 0xa2c3c486f5051a) (w 0x10c48a81cd04e6 0x7fc3d982ae83ff 0x6cc3a087890dea 0x10c14581cd038a)) (q (w 0x1fca0ffc91504e6 0x148417e830507a2 0x2c521e8c0430e82 0x3d454c877f0b2a) (w 0xf4441e82af0326 0x126c139852f0a5a 0xb6416f80430932 0x2b943c48b630eb6))) (q (q (w 0x7fc5b1875b07da 0x7340e2891504e6 0x3844e88712838b 0x1e24185830d04be) (w 0x7fe4b58662839b 0x7143b48b890399 0x20f40da828a839b 0x1ca41e8c2730616)) (q (w 0x7143b48b89039a 0x91c006862c839b 0x13c05c802b001b 0x228c3e1883d0516) (w 0x1f45c6872904e6 0x1d04186815b0d8e 0x7143b48b890086 0x7360e687130c5b)))) (q (q (q (w 0x1e2237ac0671385 0x166427f8337111a 0x14b40c9819b0efe 0x7143b480430a5e) (w 0x270e23685ce922b 0x81c128846d0cbd 0x10c290830f095e 0x295c05a42078e26)) (q (w 0x25ac3318081028e 0x166427f86c7069a 0x24543bf806700da 0x14bc29681930336) (w 0x10c0e682d70276 0x3840e287690e26 0x1a403587ec93a3 0x9ec1038309037a))) (q (q (w 0x274415982ad0582 0x2e2438981cd0e82 0x81e0e287690e52 0x1b1c01b807103fd) (w 0x118c257815b0232 0x1d6c21f84f11536 0x10c0e28769040e 0x1da4080872901c2)) (q (w 0x38452f41ff838a 0x1ca40ff81cd05ae 0x14c41f5898083ff 0xf543c442078a56) (w 0x14c42ef8463095a 0x1e4402182d70a56 0x7360ff81cd05c2 0xcd411981711791)))))))) (q (q (q (q (q (q (q (w 0x2d8c1bb80c901be 0x1fb6194840e83ff 0x50c3038463019a 0x1d0407c81250c56) (w 0x25447a4981816e 0x4ec1be815b0d8e 0x1da24e8c0430946 0x103a525c1c512d6)) (q (w 0xab40278b371796 0x1d041388295055e 0x118c0118a5b0e52 0x14c429587290bbe) (w 0xd345de82ac852b 0x14c42c6843904e2 0x295e0e287690a5e 0xca44da8b3712dd))) (q (q (w 0xfac1038a998812 0x14ac2ef84630e82 0x165c52b42078a62 0xa543318047040e) (w 0x1da45c480e11496 0x1b1a103c729038a 0xab4040891500da 0x14c42c68271028e)) (q (w 0x162c52d42958a5e 0x14c62bf8a5a8a57 0x2e24070852b052a 0xe0424b81c50ed2) (w 0x81c2518377080a 0xa5602187130e52 0xe063a08a990815 0xab452b819b17a5)))) (q (q (q (w 0x11c1c0857507d6 0x2e2452582950cc6 0x1e4423681c50ed2 0x10c3898729040e) (w 0xe0402782ac840f 0x173c456856f0f72 0xc3425382f30f22 0x1ca402181cd05ae)) (q (w 0x7360e287691712 0x2ec214ac9031229 0x9e413d806900d6 0xa5415681bb0372) (w 0x1d0429082a502e2 0x3840e287691712 0x1c4c39481cd040e 0x81e06f8b9a839b))) (q (q (w 0x13fa1c0c15b14a1 0x1dfc1038599069a 0x20f45a58193052a 0x73414282bd1712) (w 0x7143b4852f0a5a 0xd4a0e6c2690e26 0x10fc3e44207965e 0x73414ac75b07ee)) (q (w 0x45a0e6c1c50ed2 0x73415a80e1168a 0x14be23184b28a5b 0x4ec1be83771185) (w 0x4ee03d80430946 0x1b1c0ad88bd0f11 0xb5c4c086630276 0x2e243e1883d009e))))) (q (q (q (q (w 0x10c31681ff0ed2 0x7142968729039a 0x32c0bc82328087 0x18ac31e82470006) (w 0xc3c11386530c1a 0x20f4021807513a2 0x2e2413982df05b2 0x148429687290c5a)) (q (w 0x7340d981c50ed2 0x4040e28769052a 0x1822021c1c50ed2 0x5c4119413b819a) (w 0x10c2878788838b 0x159a021c2690f1a 0x2cda0e6c3b30756 0x1e9421281ff80a2))) (q (q (w 0x6fa134c00507da 0x3dc3094295805e 0xdf62fd890c86ef 0x2ada290c3450851) (w 0x6741a281bd0092 0xd1622a8576833b 0x26da296c36b08e5 0x14c0dd462b88d2)) (q (w 0x198e33c84728c5b 0x1fcc34985b315e5 0x1732349c4690caa 0x1a4c33146c78b66) (w 0x158c3c346638caa 0x1c4e1c784088d27 0x6f2394c5b70aed 0x1fea3a0c1bb143e)))) (q (q (q (w 0x98c2b4475b8c0e 0x1dfe1b483e48ed3 0x1e26291852910a9 0x1d023c6c3290819) (w 0x191422a85770552 0x184c307836f02ca 0xce41ac833d01ea 0x1441c6800507da)) (q (w 0xfb421287a50652 0x1fcc16d86628f23 0xce4591466388d2 0x1e4420647fb8652) (w 0x252a3c8c3ed0816 0x240e3c388c384be 0xb142bb47918f22 0xa560148294922b))) (q (q (w 0x6fa4c0c0251351 0x1924d4c0250056 0xd8a4e8c09500e2 0x1dda1eec33907ba) (w 0x15da525c2f30fd6 0xf74528c5290a4e 0x292c3ca847108d2 0x6ec12e825f0552)) (q (w 0x9a4012802b1352 0x1e942038463000a 0xf763c883ed084a 0x1024212802d03fd) (w 0x7fe00283ed0f4a 0x1459b4a578f22 0x2a6604a806494b7 0x11cc33c83390ca9)))))) (q (q (q (q (q (w 0xcf45a34af3871a 0x171c2bb8af58672 0x1ca258ac38d15e6 0x2cde19c8af50cda) (w 0x2d164c582e10f1d 0x19ba5a3c3910a75 0x1caa5a7c47108d2 0xd9429643dd87ba)) (q (w 0x1fec0b083448a5b 0x2944205840d071a 0xd1619e83ed04e6 0xe2441e81b706c5) (w 0x1154346847305f6 0x9cc1f68b350aee 0x195a5a8c4070cfe 0x8da5aac1b9032a))) (q (q (w 0x26e417e8195045e 0xc9c3fd85b502be 0x2d4459a84090aee 0xce419e854d068a) (w 0x1a8c30783ed14a2 0x8be0b982730c26 0x8ca11bc19b1081 0xd122a6c0cd02ea)) (q (w 0x24d21a2c54d0c1e 0x97c204830b06b2 0xfb4117828916a2 0x3dc1a2854d0c26) (w 0x26e45aa422f81ea 0x9cc14582df05b2 0x1744389836e8b6b 0xa24117862b169e)))) (q (q (q (w 0xfb41398a510b6a 0x153430786090c26 0xce407a80f7068a 0xa260db883c845f) (w 0xc2c16482fd0cad 0x5740b0825d0aee 0xb840b98b25046e 0x9cc52880050b6a)) (q (w 0xe3c2e843458c6e 0x8be002822e8e27 0x109411782690f21 0x172a49ac7a507da) (w 0x97c1ee4b518ade 0x24d401684091352 0x1e94212822f0f22 0x294459b422f87da))) (q (q (w 0x119456c828705b2 0xd5c19381bf095a 0xfb4212800506b2 0x2afc4818672850f) (w 0x141438409081a 0x109419c87a500a2 0xc2456c428787da 0x19ca1eec3570962)) (q (w 0xf742068abf0f0e 0xce4028800507da 0x24d656b840887bb 0xf761f6825f07ba) (w 0x9dc59b89150519 0x24561f68af50ff6 0x11ac3398abf081a 0x2b5e19c83ed08ca))))) (q (q (q (q (w 0x1e9421283dd050d 0x11b449a428787da 0x8bc1f68425050e 0x15dc1628b24850f) (w 0x2cdc57a866d0956 0xaa4528833906c6 0x9401581bb084a 0x141f687a504d2)) (q (w 0x8bc236846b08ca 0x8be1438791080e 0x8be117828714ad 0x2452134c5fb0eed) (w 0xcfc3fd4287867e 0xefc2fb42c5864e 0x13431643dd82b2 0x13c02481ba8c5b))) (q (q (w 0x15a2316c62d0852 0xe445e74791871e 0xec55549158cd6 0x73422989148077) (w 0x24bc3c8836e922b 0x10a407a86028f23 0xe342398af30cf2 0x2fe07a80be88e7)) (q (w 0xa1c52bc0f50851 0xe342398b390c12 0x1534205840d08ae 0xfb41398ae514a2) (w 0xbec1448360850f 0x127c34683af0756 0x5942bb84590d16 0x29442da8173046e)))) (q (q (q (w 0x32c304860f157e 0xfb41398ae5050e 0x1a3211bc54d000a 0x13a40b285770592) (w 0x8ba144c273107a 0xc9c2044237846e 0x2afc24d86730593 0x32c3048a511672)) (q (w 0x9cc572854d050e 0x8bc002823707da 0xdbc0e68538846f 0x13a40db8360850f) (w 0xe3c143447382ca 0x26e43158adf0ba2 0xfb452882e11322 0x11642bb42878d36))) (q (q (w 0x1a5a346cb350b6b 0x15dc2e6853902c6 0xecc30984728d2f 0x10a445580f50756) (w 0x11c42e38b150aee 0x8cc22b828d08da 0x29442a6840b081a 0x11ce1f6827315ca)) (q (w 0x1824307846d0689 0x9cc57284730196 0xd162a6800507da 0x183c1a282870811) (w 0x1423980cb157e 0x2b942a68237045e 0x245211bc3ed04e6 0x1241b0428784be))))))) (q (q (q (q (q (q (w 0xebc1d58429068b 0x1d04027842888e7 0x191448ac33f00d2 0x600084730cda) (w 0x1762239c58109a9 0x17ec12f84c312ba 0x2576391872b0b72 0x2aae1f6840b08c6)) (q (w 0x2bce2ca85550dfd 0x177437c87811096 0x9a43bb80430b72 0x2c5412f81cc962b) (w 0x2c561d783b31232 0x2c5658a89031155 0x6ea4b7c0f512dd 0x25d4309802f0052))) (q (q (w 0x115c58a8aaa96ab 0x102c206838d08c6 0x1e52555c00507da 0x22ac1d583b314d2) (w 0x115c1c68aab0f1e 0x141f6840b081a 0x97c4d489b49557 0x24543034b15800a)) (q (w 0x12344ae49158c7e 0x14fc0c8495d8e46 0x257611b895c96c7 0x2dfa5b3c25f0ad1) (w 0x97c2b481bf0a66 0x1dc4266877716d3 0xd5c4a8835914d6 0x2dbe19283ed0846)))) (q (q (q (w 0x151c2b9883b0be5 0x2dee0cd891909ce 0x2dbc5bfcaa90851 0x8dc117800507da) (w 0x8bc11b8aab005a 0x230c1434b6f92ba 0x10242318a4b050f 0x8bc5b783ed000a)) (q (w 0x2da43ca495d92ba 0x1334192835706b2 0xd5c4a8878486af 0x1e521abc3ed0846) (w 0x10a407b80b9162a 0x2aac4ae83ed06ae 0x1e521abc22f046e 0x25741ab8409050e))) (q (q (w 0xa1e117800507da 0x2162100c0430401 0x10c35d43578086 0x216602188688d77) (w 0x211a174c04305d1 0x10c46648478086 0x2016021880490d3 0x259a425c0431095)) (q (w 0x10c00a48cd8086 0x6e021801a802b 0x2b2a00fc043003d 0x10c2de495d8086) (w 0x259e0218ac88b7b 0x226a10ec0430439 0x170c14340438086 0x292e4c089b49137))))) (q (q (q (q (w 0x33a555c5251745 0x26d2564c9751302 0x2c560168acb800a 0xfb458a83270001) (w 0x8bc24c8005046e 0xc9c59b4b699136 0x2ec4b7842905f6 0x141f68b6901ea)) (q (w 0x8bc44d84990b86 0xc3c153857696d3 0x298653089b90b6e 0x18a40b08b251592) (w 0x129c23586730cda 0x8dc1f68b690812 0x240c24c849b000a 0x2da611785c31136))) (q (q (w 0x5845928a6116a9 0x11ac339866d0002 0x2da4205840d094e 0x1411b83ed1206) (w 0x8bc24c849b0b86 0x145254a619136 0x2d54555836e9497 0x292c205840d08d6)) (q (w 0x29840cd89751262 0xfb444d849b0932 0x226e0028237045e 0x5ea498c98d0f1d) (w 0x5ea525c6250c86 0x2aae0dc8a61841a 0x263a5b4c0fb0d49 0x2e4067498f8b66)))) (q (q (q (w 0x141b7862912a2 0x190c50f4b6f805a 0x26d4312862d033a 0x1411b83ed019e) (w 0x18960798950833b 0x1aba321c0050589 0x20cc0ce4a1f802a 0xacc0cc8b14833b)) (q (w 0x29842e8483392de 0x26e41ac82e3037e 0x2ce433687f30c82 0x2e164c884990936) (w 0xe3c25983050ba1 0x20cc17e8b85070e 0x24c40168aa90852 0x8bc1f6846d14ca))) (q (q (w 0xe1e44d8005046e 0x1c3168a4b019d 0x10a41d788aa8c5b 0x292e15581b89263) (w 0x1a140b185b5093d 0x25d40ca81ef0cae 0xebc31689b50176 0x7be0028aa90852)) (q (w 0x18ac2e8838f1155 0x26441c381ef05c6 0x2aa421483af033a 0x1411b8409005a) (w 0x24c20cec22f07da 0x1411b83ed1552 0x11c41178453070e 0x2dac32b41ef833a)))))) (q (q (q (q (q (w 0x26e22dac2db0b8e 0xc342d9815d0c72 0xaa415585b50d2e 0x198c1d784290553) (w 0x95c12e825f0336 0x7bc4d4898104a2 0x8bc1f6819d08e2 0x6764818387000a)) (q (w 0xb8c0f7c2fd0cb5 0x5744dc8b25061e 0x18d40b0806d131e 0x448a860f140a) (w 0x3d41d98919046e 0x115c45583af0852 0x67420584710dd6 0xe1e1f6822f000a))) (q (q (w 0x94412b825d0551 0xbc01481bf0376 0x10a448c8a69070e 0x22ac1d783ab0766) (w 0x11c43758457081a 0x8bc0ce83ed0816 0xc0442f4251800a 0x804348809f0553)) (q (w 0x494151818b031e 0xb5c0708143024e 0x1c9c528898b04e2 0x102c23182510de6) (w 0x226c11b83ed033a 0x190c05d8b36833b 0x2aa441982fb0852 0x10243c78005005a)))) (q (q (q (w 0x8bc24c83ed0816 0x67411b889b050e 0x9461f68409064e 0x66c4d986990f29) (w 0xe1e3c7866d0d42 0x2b24206800116a9 0x11ac3398629070e 0x126c24c8251094a)) (q (w 0x226c0ce878f050e 0x1411b822f07da 0x67602481bc8003 0x1a92117c20f05cd) (w 0x6c3554237803e 0x2b92128c015003e 0xb9e55f828784e6 0xe1e00f801b143d))) (q (q (w 0x16d60b681690541 0x18b621480f30235 0x13a2321cadf1665 0x2cd40b0819f0a96) (w 0xd941b3849e8cc7 0x5400f86948d2f 0x217e18082009067 0xb9a44dc53f0fcd)) (q (w 0x3dc4cd42e787da 0xbf44b7830f0c12 0x24564d0865a9207 0xa1c06582730c85) (w 0x264448a464385c2 0x15bc4cc84dc922b 0x24c62e885cf0a66 0x68a481c9031229))))) (q (q (q (q (w 0x25bc4ba82fd16de 0x188c32580cf000e 0xb424c849b1672 0x262e0408044922b) (w 0x126c1b782e71229 0xb842e84a1f8932 0x174418287b894a3 0x287c3e347b99132)) (q (w 0x41f68409132a 0x10241c787b89133 0x15bc14547b987da 0x10241938898932b) (w 0x19c502489987da 0xebc5bf4a1f822e 0x1024016828514cb 0xaca564c7c707da))) (q (q (w 0x187c029860d05fa 0x592572c0cf136a 0x15dc17e84e10cba 0x2b9405d896f12ea) (w 0x11645748aa90852 0x26445648ae59156 0xb414280051132 0x2b263e383ed0812)) (q (w 0x14643c28aa912a1 0x1c640c2894709b2 0xa1400280011592 0x102401683250192) (w 0x240a574c7c707da 0x127c3dc86830d0e 0xd9c1b2802d1552 0xb221b3c3ed0812)))) (q (q (q (w 0x2992164cae907da 0x1f1c1f68409005a 0xd9c56447b995ca 0x1f1c14280051132) (w 0xc5e28c83169207 0xb2400082b50e31 0x6c11b42c99206 0x190c2054237802a)) (q (w 0x43dc890387da 0x102401680051132 0x1ee64c883ed0816 0x1ee41c78a5106cd) (w 0x102420580051132 0x814185436787da 0x5823dcc28b1666 0x16dc32b8577033e))) (q (q (w 0xaac3dc82d905be 0xebc1d984290512 0x182400083ed1156 0x1a2c13986970c1e) (w 0xbf427081a2833f 0xa2621182af0562 0x13a40ae87490a9d 0x81410682ab0622)) (q (w 0x9cc1458b330f72 0xb6416f865a89c3 0x5844fb84e10b6f 0x11642bb82890852) (w 0x18dc327819f06d6 0x9cc35186090c1e 0x1cbc06582e7050e 0x1444c800106ce)))))))))) (w 0xb242058409005a 0x19f87da 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(2,67),(4,990910679572709523),(5,16913375373),(6,25994340371182922812669956),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(25,846777897163235461),(29,98967322140813),(33,1040433780048076967),(42,118761685328007),(48,117661570228375),(95,3210102791484442050579),(97,140754200355032),(98,12081062043),(110,959367887847760019),(120,7859141737249454235781),(145,155037179830299),(157,119989023840511190087385094),(175,17614035677211269466238532514847277060),(176,27112816739),(177,26643054691),(178,27381252195),(179,2515281262251981731508037960171586),(188,1315075283132653572),(189,1315079681447600132),(200,810742502202318980),(206,3837138962656239214599),(207,623958353717053171302341992533),(209,10847144907794660253702),(214,74961665921338911348826262),(215,126455515512999),(216,126455515504774),(224,14497276102),(226,11073396756),(230,508963938873499696),(232,140754468741336),(236,468430990793490473),(246,136903627808918),(247,1819512527802286124),(251,32038674249289998237212676),(254,14647106643978392584196),(255,3468402264857574277141),(256,102266259734690),(259,8486475169637231812756),(269,8560239617486827618436),(270,990880988799352980),(279,11658900760865708392500),(281,3557064724),(283,1135026966690889852),(291,1252047979570151442),(296,1035947774888738918),(308,141304223629408),(310,11879645328),(311,15034097808),(321,102266662445202),(323,47834259169287),(324,727938667519112289921173618694),(330,468412297619251205),(340,11745214599),(352,4094124070),(354,262470492369558261266127536146),(355,262474118076930293647676858374),(360,99515802632276),(361,1108009767241474203),(362,137451571470517),(371,15089828512195668254741),(372,103915996954786),(393,80273342496835),(395,127006747730084),(396,16980386008),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(405,1459212463857246212),(410,116561924366468),(418,468418346409451527),(423,126458200178887),(424,1121527164670107874),(425,126457663250566),(426,126458200121478),(427,9298203972522273767557),(430,101165002981511),(436,140751515803838),(438,9445746394416597680278),(439,15053020595190753755202),(441,923326993851793540),(443,15089828501747421822980),(444,932334193106534532),(446,139104731537598),(447,986377388634980484),(448,53330475032593),(449,119860593524899),(451,981897982156111924),(488,34088887427113),(489,563003284902903825),(494,1126035160665931926),(499,12148088979),(500,68725181653069),(513,981902380739747986),(537,118761685827734),(539,3285287),(555,52232909922324),(559,828761849185247253),(560,1126023616599310490),(569,138004548878532),(611,1153060607929024720),(613,139104932790456),(616,9445872513899606540453),(624,18381119406627729125661827819067954290844880161126219054727174),(632,118211795779765),(633,495453140528291910),(634,4058752127208035762198),(638,1071984270166769830),(656,463918595878076423),(661,950362887616102533),(662,1567320846489067599),(663,121502545084448),(664,1112492474201440389),(668,1639371844329504812),(669,1639378441399271468),(674,138554371571884),(678,46732801286149),(679,1648379043718479918),(680,1648378493358686254),(685,131407076245678),(718,126457663250575),(721,9445854492353130815685),(722,9187550532977523703905),(730,101167217795220),(731,1819512527668027438),(734,9335115471767049961634),(747,1652879341253935148),(754,1040449722765156487),(755,1157556511042060466),(761,17181819070),(762,131401304367238),(769,1751936540138848260),(770,138000387637410),(771,1769950938648330244),(772,1787965337157812228),(773,1040450275608510671),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,7748447747163028619411),(781,68727664943149),(782,3350793),(784,3219733),(785,3252501),(786,83020040822866),(787,3318037),(788,3350805),(789,68725584339004),(790,7969822183543662067782),(791,11207688242),(792,3350811),(796,3318049),(797,3350817),(799,3219749),(800,3252517),(801,2535529007720960205406159908438037),(803,3350821),(805,3252519),(806,139104932954332),(808,3350823),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(813,1819512527466643500),(814,1842030525603495980),(815,37480611392548597437677612),(816,3350845),(817,67128305956944916515911032915873882133),(819,3252549),(820,3318085),(821,307041169819187842248950251586),(822,14942340130748496445506),(823,14610298737421724516418),(824,15053034108739421585474),(825,123314344747336099095494722),(826,109410601730128),(827,468427692728123400),(830,436895898468458528),(835,3318111),(836,4464607518428148080678),(838,15786428364647067827650086692456906773),(839,3219821),(840,80273342496875),(841,495455339820154960),(842,756685010740740136),(843,192420978090061),(844,2515298598550982996049172416266306),(847,954843394345042004),(850,1134987379439861884),(851,80273342496880),(852,963850593599782998),(853,1035908187637710950),(854,1008886589873487968),(855,810728206269186100),(856,7969889738641678073936),(857,62126970707985),(860,123709555343565),(861,9298280533713791295624),(867,68726724984891),(871,1153060609606910157),(873,1121523864859746468),(875,75323526479940),(876,65289853454961072554352700),(878,2150098844208105591415719610859524),(879,490949539357368328),(881,66498890031610684440100996),(883,1153060608264560846),(885,563003285574426644),(887,1130524467044843668),(888,9298285049411402465470),(890,108311090102342),(891,126455112474729),(893,1837535725022232626),(895,139104731644129),(899,262463237818372264576912883718),(905,563000536124137532),(910,1117012568181407864),(916,122106083015010073623085106),(921,495453140528119846),(923,959359089606967336),(925,1035926876180766772),(926,62129789796369),(927,56628204609558),(928,88255421988844984502124548),(929,7859263343234412232836),(930,140754468692149),(932,544997684566949905),(934,1116972980930379896),(936,544757998046166471821327204422),(941,237713202851774110547277037572),(948,508966138500743185),(954,554003234286264358),(959,1153036417263714448),(964,8389484597),(966,46734747271173),(968,67792919959790646135736381902550482992),(972,56631157776466),(973,463924093772251215),(974,1139548160517644476),(975,1139548160517644349),(976,101167217877125),(977,846777897163497605),(978,51682885672982),(979,57181517570055),(980,95118830026900),(981,563009333223923780),(982,108313439240333),(983,118761685926086),(984,468430990793293846),(985,215421516325527816329970909207),(986,113260906021007),(987,17181819091),(988,163426825749722230154764369926),(989,51682885394454),(990,508963937195270152),(991,1130524467246309524),(992,77380587570808037050065044),(993,4161183766),(994,139104060448981),(995,50583374045204),(996,118761685926038),(997,14497276114),(998,140754200363177),(999,103366240919692),(1000,13892968602),(1001,8707854093673298853940),(1002,6308945987),(1003,990910679573217461),(1004,32040039506532928642973762),(1005,140754468700348),(1006,51682885673030),(1007,101712879058984),(1008,1139534415548293293),(1009,16980304085),(1010,1139547611433074904),(1011,140754468831420),(1012,495453140528414807),(1013,139103322210492),(1014,50583239294981),(1015,5132068656567198261872026636910624),(1016,81921133150260),(1017,262470492037476332793191841836),(1018,103366442524819),(1019,936844941103079560),(1020,120960709206164),(1021,17614096576441723279861470218716069894),(1022,12818186272),(1023,9999908916),(1024,138554371571901),(1025,127558517235917),(1026,105015844151461),(1027,47834460618772),(1028,139104932921528),(1029,1044936279962443912),(1030,1139531666702352538),(1031,382843355748802580),(1032,16711950520),(1033,114360954724497),(1034,1153060609606820021),(1035,14698070158),(1036,10134519894),(1037,116558367064148),(1038,105010944090144),(1039,828761849185075333),(1040,972894631594459269),(1041,1108009217821417622),(1042,972895731307806868),(1043,127558517137613),(1044,1044959373397991630),(1045,1121512867863625780),(1046,9445854497301537136824),(1047,118759605215365),(1048,860283745827127432),(1049,8043708269822064246824),(1050,68727664771125),(1051,277332120402534598015944507438),(1052,108308875313222),(1053,12818202662),(1054,4161183782),(1055,140754468913390),(1056,2150190453584290749503065928286212),(1057,129757943185477),(1058,262470492258846274375257702404),(1059,1135034664614461636),(1060,76171071437359852419358856),(1061,1139514621721690274),(1062,636377652609971868687901425812),(1063,626473225859542464713911304240),(1064,959382182505381981),(1065,130300517498933),(1066,68727664902197),(1067,11207589910),(1068,139100905914530),(1069,4026966052),(1070,74357424381469331744735366),(1071,105015844110498),(1072,108308070047826),(1073,137453719216338),(1074,16980336855),(1075,1139538264241840292),(1076,112163542253718),(1077,101166412382341),(1078,136904701427878),(1079,81919790981188),(1080,95668787273862),(1081,109413085282471),(1082,8707908162155446968402),(1083,62128917299292),(1084,62128917299232),(1085,62126433837088),(1086,137997098647612),(1087,117661570228358),(1088,62128917282848),(1089,68723637919776),(1090,101716705206406),(1091,563003286044188704),(1092,508963935249285128),(1093,62125158744072),(1094,508960088904769544),(1095,3557081110),(1096,1108005919353659527),(1097,8560307153885360521301),(1098,12752216214),(1099,990895283725566097),(1101,140754468438189),(1102,10000425102),(1103,756658069886533664),(1104,53332488224785),(1105,4026966036),(1106,8389042196),(1107,69823804902881143901438114),(1108,508963939007643716),(1109,32040076422541273222185026),(1110,68725651431484),(1111,563000536661000252),(1112,141303955292272),(1113,77380587498732848476881044),(1114,14765744338),(1115,1044959372122628260),(1116,1108005919353659590),(1117,12012994598),(1118,62126567981073),(1119,990895282047819909),(1120,1139548159443697837),(1121,62129588469801),(1122,1139538264241578148),(1123,436895898602676292),(1124,120410953269398),(1125,1121531562716496053),(1126,1153056756215414946),(1127,1153060609338491070),(1128,75323526479942),(1129,1044959372122824868),(1130,47833453740054),(1131,1044959372659425413),(1132,120958896734355),(1133,1013430876934627527),(1134,936843841591451784),(1135,936845491127328910),(1136,563000534983155732),(1137,10133848102),(1138,53332622442513),(1139,990909030103941253),(1140,990910679572709509),(1141,945853788350218387),(1142,16510730427),(1143,114358941237381),(1144,1121531562716471465),(1145,508963939007627272),(1146,8265069183311872639112),(1147,563017031214342189),(1148,1121531562716471480),(1149,139104933036270),(1150,120960977436820),(1151,53332488618001),(1152,104463672172686),(1153,37782326455726625522098216),(1154,101165002055689),(1155,1135011022027194523),(1156,76170444054393367708205196),(1157,140754200355000),(1158,140754468913342),(1159,10067533966),(1160,563012082338537504),(1161,32988100558865),(1162,144295842390971139312957656638260536213525),(1163,468430991665971238),(1164,495453140528185385),(1165,972878686729945221),(1166,554003234286264390),(1167,140752589643992),(1168,9076870067985173766183),(1169,9076838540034976899143),(1170,118759605059717),(1171,136904701575352),(1172,103366442524836),(1173,136904701649080),(1174,508963937061052424),(1175,123314603042287727034376258),(1176,8560172024453847810101),(1177,120958897053844),(1178,3579091739247865643079),(1179,262470492037476332793527386156),(1180,1035945576267300947),(1181,117655261208647),(1182,9076843046387410083975),(1183,972894631594852533),(1184,614092617205154558101236809894),(1185,1022420481855627428),(1186,1044962122311188646),(1187,1022418282630906004),(1188,8781690634858913120422),(1189,62129588469808),(1190,1017921279804940452),(1191,468418346275381265),(1192,56630687973398),(1193,495453140528324646),(1194,137455463809135),(1195,137455463161919),(1196,97318457376933),(1197,792725353370058887),(1198,77380587633858430155210914),(1199,1108016365787996358),(1200,7969952822021810364549),(1201,140754267586623),(1202,140753998143510),(1203,1013429776952729733),(1204,959366236499771539),(1205,14429888659),(1206,124804368728071),(1207,5838979091),(1208,81919321194564),(1209,1002763471934429009495454154818),(1210,5838782483),(1211,5570543638),(1212,104463672156295),(1213,468430992672604201),(1214,27490542338055),(1215,121501739794452),(1216,468396903785209861),(1217,1067415241476603984),(1218,792728651904958600),(1219,792728651904909447),(1220,62129588469840),(1221,7231862348606625349765),(1222,8389484636),(1223,68726054076475),(1224,8389361723),(1225,137454927143102),(1226,67623992074276),(1227,109408386940936),(1228,90713736257586),(1229,3288719382),(1230,118211594469526),(1231,136904701567160),(1232,68725651120160),(1233,468430992672219143),(1234,468427692862652424),(1235,108312969494662),(1236,468400752277233669),(1237,508963939007438885),(1238,990909030104334517),(1239,135255903682683),(1240,66800715437450194964250757),(1241,1648378493358686247),(1242,2435204416456364179460),(1243,68725651497020),(1244,1819512527466668073),(1245,981902380337037398),(1246,3221610528),(1247,50583642480708),(1248,1139547059999326328),(1249,563017030140862524),(1250,1576312102623821902),(1251,1121517267924459668),(1252,139104932954300),(1253,906206264896267624863181963310),(1254,1126035160666005694),(1255,123159329734855),(1256,891803995751981191),(1257,103366442524835),(1258,1130504673687797908),(1259,1108003719926571031),(1260,119860593524848),(1261,68722698330144),(1262,846779546430898324),(1263,74357498236005667501834374),(1264,7969952822025031950483),(1265,4169432579004298559535),(1266,76170886942886521436668040),(1267,614085967227608361769584738452),(1268,1153060609606459485),(1269,8523368657781697724548),(1270,990904630581035153),(1271,792713258406576263),(1272,13503516604398070734887),(1273,468427692862636064),(1274,136904298954968),(1275,6912622639),(1276,56628204453895),(1277,468430992672694351),(1278,118759605313686),(1279,609123927916993239555825434662),(1280,131407076188294),(1281,131407277514886),(1282,468422195707240456),(1283,950360688592978068),(1284,92369111253032),(1285,619044376919506660841263349906),(1286,135255031472338),(1287,127556503502957),(1288,1153060609606516909),(1289,972878686729674885),(1290,4169450606599229276177),(1291,1121515068900688019),(1292,6198763614035793461288),(1293,756687760258048040),(1294,118759605018759),(1295,55616122392084980196614223),(1296,118759605043335),(1297,118761685713044),(1298,1747425245675167748),(1299,135805256892580),(1300,468430992404308009),(1301,16510312559),(1302,92367097765928),(1303,1153058409375654072),(1304,626464158657640977000998150292),(1305,92368977051688),(1306,56631157776469),(1307,101165137272965),(1308,136905037242564),(1309,6198858189628169584774),(1310,136905171460193),(1311,468430991934488584),(1312,16980582590),(1313,1044962120431952038),(1314,1126036811544150194),(1315,990910679573217413),(1316,1783483730783223852),(1317,3837206520499141902359),(1318,67076786634805),(1319,140750240473238),(1320,68726725247029),(1321,9187586561223779877033),(1322,1013430876733325493),(1323,47834259308563),(1324,12684083232),(1325,234199826416320516),(1326,113812205592726),(1327,103366241099924),(1328,1315111018065862660),(1329,1761493),(1331,16980385980),(1332,508967238012370985),(1333,16980385973),(1334,1153058408301527209),(1335,1139548159443837116),(1336,140754468913327),(1337,1126035162276544687),(1338,1121499673456427156),(1339,828755250236260497),(1340,136904701649112),(1341,7231938909799955103877),(1342,1076422440328495145),(1343,1153058960070983886),(1344,279256165802909733),(1345,8302007727800557535380),(1346,1108004270019068039),(1347,118761685901447),(1348,9335097460669625434244),(1349,136903627808903),(1350,1153058960272310478),(1351,138003206561927),(1352,1130540411641463015),(1353,65289853454939626171441202),(1354,81917643235378),(1355,68723033915428),(1356,7305658333200229924999),(1357,120960709206197),(1358,1108005919353659542),(1359,131406002446470),(1360,53330340872209),(1361,123155436830816),(1362,959367887847833764),(1363,11878776892),(1364,3210030734989714432004),(1365,722989930008403560089340133380),(1366,74961665921338911549997192),(1367,981901280825409620),(1368,1139548160517742780),(1369,116558232862804),(1370,846779546632364201),(1371,47834460635158),(1372,1071984270166999238),(1373,508963937866604583),(1374,8707908162161353261224),(1375,15089819494550180372486),(1376,563003285440069692),(1377,1139548161188831422),(1378,139103322136766),(1379,15436030057),(1381,234198726703366148),(1382,6789194545579405975685),(1383,120411020517574),(1384,118757189025927),(1385,972894631594852499),(1386,74961665921338911549997204),(1387,20605184110272661463860075132604555270),(1388,418881499220639797),(1389,1017926228882333860),(1390,119311306784854),(1391,563000534513369133),(1392,16040902799),(1393,138551150149807),(1395,9335178463333262827537),(1397,136904701567157),(1398,1022438075987951764),(1399,53332622811168),(1400,1130538760830238870),(1401,139103724904623),(1402,32040187080486067940941890),(1403,1121513419298078901),(1404,1121531561642492073),(1405,136903760986196),(1406,136903627571369),(1407,130306356584580),(1408,9076870059187202670742),(1409,136904768757944),(1410,16711950517),(1411,815244451354149009),(1412,609136625549358436973200851078),(1413,74961665921338909268279432),(1414,136903761199188),(1415,136349442162808),(1416,12876304794493026664514),(1417,262463237744553761983627837444),(1418,310776963000320006),(1419,1134986279256858705),(1420,1193490186344906756),(1421,19948899517284195091136516),(1422,16980582638),(1423,508967238012510256),(1424,1008926177124515936),(1425,262470492037476332790507159556),(1427,468422195371696196),(1428,468427693399597124),(1429,495453140527947798),(1430,130306893258900),(1431,118761685418119),(1432,65289927286972264288927876),(1433,163426221028544491710826299398),(1436,119687567288493311217205314),(1437,130307229155533),(1438,2150158272886700103058918511525892),(1439,8707881132868618190980),(1440,18777597050402363529304283675741339692),(1441,117661570228361),(1442,16912310325),(1443,1639378441399410732),(1444,609138438938087858917432672390),(1445,56629010014249),(1446,1319612968828518444),(1447,119688268305299409180672066),(1448,68726725247027),(1449,9187514495383337869518),(1451,20771479616327491572077834781940203566),(1452,56628405936150),(1453,5571412163400812912710),(1454,468430989316923400),(1455,468430991934488644),(1456,1153058959534121150),(1457,9335119953376042066052),(1458,62126568210473),(1459,508966138500743209),(1460,1134990128218931324),(1462,549493033964576787),(1464,7859051647112414560389),(1465,51682885648403),(1466,13356220551),(1467,12752052359),(1468,101167217688712),(1469,1152978686124277801),(1470,7969889745238882320518),(1472,262470492037476332793527484460),(1473,1040450275608297634),(1477,118209849229448),(1479,8389042212),(1480,68723637919792),(1481,1842030525804879918),(1482,101167217918116),(1483,309517049676330112222436499502),(1484,68726725238869),(1486,11878776864),(1487,101166412357777),(1488,936849887294718087),(1490,495453140528382039),(1491,118761551708356),(1492,563003286044237904),(1493,66498890031592538605486150),(1494,4161232934),(1495,1643872141999194156),(1498,67076786634771),(1499,2150098843603384418182525842767876),(1501,4169432579004231442454),(1503,1010196855158174857030877593632),(1504,62126568210477),(1505,68727060545581),(1506,4169459613797343174701),(1512,57180980633668),(1514,1135043461512954046),(1515,9298285049412409213152),(1516,982955826473932651420346269719),(1517,982955826473932659117397450790),(1518,828761847171686451),(1520,8117540287059636330629),(1521,120960776315013),(1522,118757189099655),(1524,752161617890566214),(1527,1062973770027868293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca2164c9950b9d 0x25bc214828905f6 0x33c55480070176 0x14c58a40cf800a) (w 0x15a4183896f0566 0x22042548915071e 0xa1455484290e2a 0xfb4204802d000a)) (q (w 0x10a21b3c0010f8e 0xbcc52f4729867e 0x1f1c06483671133 0x15fc5384367833e) (w 0x297c48ac2a11096 0x562532c1850b6a 0x165417f85f315c2 0x293a538c8cd0402))) (q (q (w 0x28445384a4f8602 0x17ec2dc8a4f1096 0x2b2618085f29423 0x2b960008a6b0e19) (w 0x29944a385d509b5 0x2b9415a818514be 0x102c20483250192 0xd9e0cf83ed06ce)) (q (w 0x29962ca830114e5 0x188c32582e7019d 0xfb459c866d06de 0x419384990936) (w 0x102401680050b86 0x188e0cf83ed0816 0x29ce2668043114d 0xbb417a83370e76)))) (q (q (q (w 0x123455487db0852 0x1ba572c5fb0daa 0x40e68a0504c6 0x2c562a385f295d3) (w 0x1ca2538ca4f14e1 0x2b94391472981ee 0x140cf80010e06 0xd9c2058409005a)) (q (w 0x195a1b3c62307da 0x10a427082d905be 0x15dc14481610cc6 0x457488ab08b2) (w 0x1a2c34b86090d46 0x18cc30b827305ce 0xa1c307864f0c06 0x27620b0c0cb07da))) (q (q (w 0xc045628369116a 0xbd437c853d0402 0x1f6c26185d905da 0x9a43bb85b9091a) (w 0x67c311836702c2 0x102c204802d000a 0x21643ed416187da 0x9a601288f2833f)) (q (w 0x3fc3528023019d 0x107c38c89e701f6 0x1a52144c0c90b36 0x8c10080990552) (w 0x33c09381250d6a 0x14fc38a86d115ce 0xbcc2ef814314be 0x101414480c90b72))))) (q (q (q (q (w 0x128c231800107da 0x11ac229866d08da 0x1433986290ca2 0x2b32144c49b02c2) (w 0x1f440ab823d0f6a 0xba409a80810602 0x1ec0c187a3008a 0x3ec07f86a50026)) (q (w 0x1c6415a80e113ce 0xbec317824c8307 0x151c180809904f2 0x93c12a86b50cba) (w 0x2b9c12d85630402 0x1b4438a81270fde 0x50c2998b2d14be 0x16e417980e10bbe))) (q (q (w 0xa2420683250306 0x107c20280050ce6 0x118c000859b07da 0x1294236849b0946) (w 0xd8a0c1c161094e 0x10dc20680cf004a 0x1a0434286870c42 0x127c2388389071a)) (q (w 0x114c00083ed1156 0x33e0c1800502c2 0x1c520c1c40706b5 0xca4303861915d2) (w 0xeac0008183100e 0xebc55b80f501ee 0x60c15a8a1e8307 0xebc55b80f301c2)))) (q (q (q (w 0x33e0028161019e 0x2ada0c1c185062d 0x11b422988ab075e 0x1caa11ec16108e2) (w 0xa4303861915d2 0x3d44558a0517a2 0x114c1f6823d0e52 0x58423684710e36)) (q (w 0xbec117423d819e 0x98c45e83110ad2 0x216413280ac845f 0x2040a081470292) (w 0x1abc227882e8513 0x107c20280fb01fe 0x33c00087030b36 0x166c20f840515aa))) (q (q (w 0xbe45ce80ac8553 0x2540a98159025e 0x3fc395822f0d6e 0x34c06f86af00ea) (w 0x19cc33084a7094a 0x4381871b0936 0x4be0b080cf047a 0xa2435b822f0e55)) (q (w 0x42c07d80ff0d5e 0x129c25286d508c6 0x1c6c24d86730cc2 0x8f439780010e06) (w 0x1c8c09782a902c2 0x26405642a9819e 0x101403d8b0a86cf 0x4381859b083e)))))) (q (q (q (q (q (w 0xaa40678723025e 0x1386067872a886f 0xc0442c88970401 0x8bc35b809502b2) (w 0x49421b86af09c2 0x4bc154821d024e 0x129425386730cc2 0x58423187230936)) (q (w 0x8f439786d50e36 0x3cc527412f819e 0xfb4579872512a2 0x17ec0cf422f8bf6) (w 0x1cbc097822f0553 0x1b540b08463047a 0x37c35640cf819e 0x1ce4455412f81a6))) (q (q (w 0x584236845308e2 0xb8456c8bd0845f 0x33c0b0822f047b 0x25bc09180be845f) (w 0xa3c206802f0c12 0xfb4143827305ce 0x2ce433980bf8c62 0x114c24d846b000a)) (q (w 0x802091c0cf02c2 0x50c0438437824e 0x1032235c859028e 0x127c1c6868b157e) (w 0x19ea270c4531156 0x1384296867f017e 0x2fe1f6828708a6 0x5841178123000a)))) (q (q (q (w 0x18f40bc4123819e 0x13860658b32845f 0x114c238823d1155 0x1409184a302c2) (w 0x128c0b080bf019e 0x2fe06780050246 0x102a067c0751559 0x2b5a091c3ed03fe)) (q (w 0x24d4212416188da 0x6b439741ff87da 0x8f6079841f0e32 0xc0435a809902b1) (w 0x1c54093820115ce 0x3842ef8143165a 0x16e4368870305e6 0x128c2cd81ac8a5b))) (q (q (w 0x1886162840c8c2f 0x8f429686170e55 0x4236859b0946 0x1e9407981ff08c6) (w 0x8f6202841f017e 0x14b60d2809f00c9 0x1420382691369 0x3d41f6842500a2)) (q (w 0x8f431087a503fe 0x11941f68425000a 0x2fc3d281ff01ea 0x1e940288160847b) (w 0x7fc11e83ed084a 0x1e920b0c005017e 0x49410e41ff81e6 0x9a63fd840c847b))))) (q (q (q (q (w 0x107c20281ad0e19 0xf6438a41ad8b36 0x8c34a80710d6a 0x2d3c30482c506c6) (w 0x45c50f812500ce 0x436880e1043a 0x185e2348463000a 0x1ec079823d0d4d)) (q (w 0x16d4079811700ea 0x1ec1f380208c43 0x24b4311c07500fa 0x19c23184070c42) (w 0xfb413480f3022e 0x11a42388051000a 0x3cc30b80e101ea 0x1ff230bc0f500a2))) (q (q (w 0x2540598159049e 0x1c54496815d0d6a 0xd8c1e184bf022a 0x18ec01180250d2a) (w 0x2d3c1b788070c12 0x8740928339058a 0x185c15a86d101c2 0x1400081ad01ea)) (q (w 0xfb4212805101e6 0x11a423884630f4a 0x49435746178246 0x9a606482688c53) (w 0x25435b892d0e55 0x1abc03a81a900ca 0x201c3048023004a 0x49419c82c5169e)))) (q (q (q (w 0xcdc002821d0e76 0x4381846908c6 0x185c07a82690daa 0x144091847108d2) (w 0xfb43d280f3084a 0x3cc0d64123800a 0x13620d6c0010f4a 0x284438c42698a32)) (q (w 0x17ec3ca46178da2 0x251c13487848c5f 0x9a61928185067a 0x17ec52f82f114e1) (w 0x9a4318c2b50b6a 0x10940648617056a 0x1e94079840b0812 0x48c00083ed035a))) (q (q (w 0x109230bc0bf02c2 0x14fc26d84cd0e76 0xfb420483250302 0x233439780010e06) (w 0x1094527873b0b2a 0x1cbc2fd87a501e6 0xfb430b86d50e46 0x185e05f81610246)) (q (w 0x1c642fd87e114e1 0x24b4310463b8da2 0x9a408b86cd00ce 0x3cc31d82b5160e) (w 0x9a6070800108c6 0x1a9c42580750a59 0x772310c0f30df2 0xf0c0b58569049e))))))) (q (q (q (q (q (q (w 0x13042618a710222 0x354072829b0c42 0x17643f585330c62 0x9a42dc85fb0fc2) (w 0x109419b863b056a 0xfb40d687a501e6 0x2fc0b081230002 0xaa2088c61708c6)) (q (w 0x1e9407981ad949e 0x1b54391872f0bf6 0x48c30b84630222 0xb12088c161017e) (w 0xfb4146840d04ee 0xce45a741238c56 0x2e406686091206 0x4ba091c2e10246))) (q (q (w 0x107c2028ad5019e 0x151c39e40cf8b36 0x1dc436084fd0eee 0xcf40ed807d0392) (w 0x1014064844f0232 0x4386859b083e 0x184c37d4269866e 0xb14017833d08aa)) (q (w 0x9a4205840d0466 0x14413980f5019e 0x1c343d280f3084a 0x2fc00083ed0e72) (w 0x6b2067c11102c2 0x9a62fd81ad891a 0x48a13bc08d0089 0x48e02880050002)))) (q (q (q (w 0xa6e36882690e31 0x15444d982fd1079 0x49c46e8a7288ab 0x46425d84b7043a) (w 0x18bc39e86cd00fa 0xf8411b46178e02 0x1e5439e86cd07be 0x1c04261821d0252)) (q (w 0xc940c083168c43 0x233431084630812 0x16543808617149e 0xcf419c878508aa) (w 0x185e079833707da 0xbe4186873d02b9 0x1f6c2f882d70d4e 0x4c00c86ed0b2a))) (q (q (w 0xce422a8269003a 0x16e42fd848d067a 0x18d455f86a30c2e 0x1402880cd0c0e) (w 0x4091829b0196 0xfb421280c901e6 0x44405f87a5019e 0x6c41940cf82c2)) (q (w 0xbc16f8b1a8247 0x9cc07a8233051a 0x109402880cf081a 0xfb408880050f4a) (w 0x159a028c0bf0002 0x95418740bf8a96 0x24cc10040cf85fa 0x8b40d1411190b2))))) (q (q (q (q (w 0x68e4ba896f02c3 0x8f214dc07506b9 0xf9c352423d81f6 0x7721aec07500f6) (w 0x2cf230bc1a500ea 0xba415146218652 0x18ee00e823c8c63 0xa2a328c0c9022d)) (q (w 0x8342b44661841a 0xa3410581788cc7 0xe241ad420b851e 0x1fa40c1877c8cf7) (w 0x14438885270a4a 0x1032342c3250002 0x15dc138868508be 0x438885270a52))) (q (q (w 0x117e028872707da 0x438882b50e4d 0x2932000c05108be 0x144293852907da) (w 0x2c2427d40018002 0x23ca22fc51b00a3 0x2542012c025005a 0x2b840ab452987da)) (q (w 0x1bee236840a8d0b 0x23123d1c51b145d 0x3fc3a647b58302 0x11ec38e47d181f6) (w 0xf7c1f0871c8fb7 0x80430282d48fc3 0x1fee0ad88a085ab 0x7723fec9510f05)))) (q (q (q (w 0x17dc03d8245047e 0x161414d83010e9a 0xa9415082e90afe 0x61437e83e701c2) (w 0x20ce2a284dc905f 0x1d32417c001105d 0x228614d811700f6 0x24a246ec073130d)) (q (w 0x2314100490385e6 0x8e44258ab51286 0x1882494c1e303ce 0x2454152493381ea) (w 0xdbc3d38612922b 0x1d435249358f36 0xe742a2498780f6 0x14744dac4d909ae))) (q (q (w 0xa944a382ef13b3 0x279e417818501c2 0xa92502caff09ad 0x2452508c0e105d2) (w 0x126449949158b6a 0x1e643cd895106b6 0x24ce1f68729067a 0x202e0c2880b1251)) (q (w 0x1ec03a83231511 0x14740c283e71016 0x202e4f3882f080a 0x2bfa417c59114a5) (w 0x24a626c84d70082 0x8024f3c2250401 0xa7c152827d02fa 0x2372517c2e9143f)))))) (q (q (q (q (q (w 0x4940ab48dd84ce 0x2a2629a8b5694a7 0x7a55ac0fb0d5d 0x1022566c47b0916) (w 0x2b662368ad787da 0x3dc3048b390959 0x11b4392852901ea 0x28e42a3898295cb)) (q (w 0xc9c1948ae5147a 0x1cac1ea8ad9064a 0x1cbc00288110e46 0x2b96000880b0e5a) (w 0x29b2574c0df0d5d 0x14744044a6d889a 0x202c57280010e5a 0x15a41d685649017))) (q (q (w 0x2b9645a871c875b 0x202a579c5590bed 0x202e0d980010fbe 0x1bfa57fc335108d) (w 0x1f6a584c5530b2a 0x9f410047db8916 0x2c6e40887769617 0x283a592c0ff16d1)) (q (w 0x2b842fb4b35864a 0x7344554b3782b2 0x2d56092874c967b 0x46c45084b70479) (w 0x215c0f148a18dfa 0x429487830a32 0x1ec0c3880b04e6 0x2d5e07980010fa2)))) (q (q (q (w 0x2d5c14680c91141 0x440582e104e6 0x1ca419c875a9143 0x1a341f684290f4a) (w 0x32c346c4290f4a 0x3cc3e8828d0046 0x1d2c17084a307da 0x1d6e000880b04e6)) (q (w 0xa3406580cd0d19 0x1d2c170827307da 0x2c9a346c0011016 0x2afc203836f078e) (w 0x11c4234828d1016 0x2c9e405827305c2 0x43a582c5115d 0x25439e86ca858b))) (q (q (w 0xcc413b4b6980ca 0xd3c5b4874d04ef 0x76c0e981cb0a32 0xd3c5f48b688397) (w 0x2dd21a7c0750f06 0x6a427c84fb0bd2 0xd3e1a78595099a 0x1d3403d818704ed)) (q (w 0x4a438e81cb069e 0xe9c3ed821d047a 0x1bf4251849f0766 0x107c16287dd0f26) (w 0x238455f868b0192 0x1a3407b80f5164e 0x128c450875b0f26 0x202c000874b05c2))))) (q (q (q (q (w 0x1a3407b8b27136e 0xb843a584a30f26 0x43cb80011016 0x8f615d892a8397) (w 0x1ee213bc02f101d 0xcf427a434f81ee 0x1f76310840c8eb7 0x1b2a0e5c5fd0395)) (q (w 0x113c08c807d0ff6 0x43bc841f080a 0x1802407c8e10192 0x2ca433948a18396) (w 0xbec5c04673957e 0x2da603386509257 0x135c4ec821503cd 0x1dc435684cd030e))) (q (q (w 0x43429480ff01f6 0x163c28e82bb0b56 0x8560e588a101e6 0x1b044ecc0670f79) (w 0x2dae0978a77022e 0x9cc03a86510519 0x13625b7c80b05c2 0x133422f83250386)) (q (w 0xcf459387710812 0x4bc5b58117067e 0xaec2c7877716de 0x85428e83ed083e) (w 0x70e00288a10396 0x78c10ac2390361 0xdcc423445f83ce 0x61c07f80fb134e)))) (q (q (q (w 0x45a4d3c4cd13ca 0x100c52248d191a2 0x5540628129024a 0x279651e85e30bd2) (w 0x70c236864311c1 0x6cc1f682e1000a 0x269c3c241c39016 0x163c2d5810d0c4a)) (q (w 0xaec380851d07da 0x1d3c1ea89328c4b 0x107c20289e48c87 0x1dec4508625050a) (w 0x18960e1880b0396 0x18943c286431161 0x22840e181cb0ef6 0x72e07a87dc8387))) (q (q (w 0x189623884690fe5 0x1a9a321cbaf0a71 0x37c3e847dd81fe 0x165428c895e9143) (w 0xed41db85290f06 0x43c26284c10fb6 0x43bc81c316ae 0xbfc44a493381e6)) (q (w 0x80c3d9868c92bf 0x6cc527895f0402 0xb8437e874b0386 0x4405879704e6) (w 0x1264162468d9266 0x238406584290f4a 0x202c17083ed01e6 0xb8440742c588da)))))))) (q (q (q (q (q (q (q (w 0xb1423684a31016 0xb1600087970d1a 0x2042346c2bb14d9 0x4a40a047b38576) (w 0x1f3628e87cc901f 0x24ce2c7851d0b4d 0xb160e187cd0589 0x1f323d1c2bb0f45)) (q (w 0x68458941c38386 0x23960ad88e4934f 0x1de24f2c15b1179 0x29b616280010bf6) (w 0x2c4e03e88e50d95 0xfb431086730811 0x1ca406584990936 0x68a339c80b07da))) (q (q (w 0x18844a88b390c96 0xfb43948807064e 0x126c000874b0366 0x3dc0e541a38932) (w 0x126c24c86730346 0x68e00083ed0e96 0x1e940798b130231 0x82a325c0010192)) (q (w 0x201c19486030c7a 0x192c3d280f701ea 0x29b4251844f0346 0x107c0d9874b080a) (w 0x68e405800104e6 0x192e13382650401 0xd6a3d2c63f0c31 0x98c50a4a6d8786)))) (q (q (q (w 0x7be17d81ee942b 0xa2429e83010efd 0x37c26185d90552 0x1f4403d85b9091a) (w 0xaa23bfc7790dfa 0x1dfc0d642a9891a 0x1de416281a30dfa 0x156457241ad8002)) (q (w 0xc042f885f30afa 0x17642ee853d10b2 0x19ca3bfc5b90dfa 0x6b600081ad0e96) (w 0x257c42c889b0401 0x6b42054673949e 0xb141f6877f08c6 0x19ca0d6c0010346))) (q (q (w 0x1bf416281ad03fe 0xb120d1c0010346 0x19aa0d6c1a30bf2 0x113426241ff879e) (w 0x19ae1848568858b 0x6b60d181ad0f99 0x31606281251415 0x1dc2290c0f70a41)) (q (w 0xbe45a546739216 0x29d42c284d08eff 0x2a7c4ef44d1854a 0x188618a86209417) (w 0xc04425889b1199 0x85c0c8489b921a 0x2c4e04f820095cb 0x2c9e26a8b6309b1))))) (q (q (q (q (w 0x13e25abc05f09f5 0x14443814b638aaa 0x174c43a4b6b8e56 0x10c5b1487588c6) (w 0x1772021c5950402 0x23c38e45dd8902 0x2d8e0a181470252 0x177a5b7c00f0321)) (q (w 0x217a5bfc5bb0902 0x88409f485f85fe 0xf2e1e584b09703 0x233429f88591391) (w 0x163c5208301170b 0x1b3e29e86ce970f 0x2e1a5c4c00f1415 0x29f447d4b8d8df2))) (q (q (w 0x14840e5842894fb 0x29f20e5c33d07da 0x2e341ea85130b1e 0x29f43688b8694fb) (w 0x291419a821a94fb 0x2e1e28b816d0026 0xaa442c85dd1641 0x154c2dc86cf170e)) (q (w 0x145c26683510aaa 0x1302154ca7d080a 0x2e122eec48d089a 0x1ba447d8a8d0ab2) (w 0xaa42ee858f0b72 0x14cc5b342a994fa 0x23ee19a8b268bbb 0x1c1e30785b70e0d)))) (q (q (q (w 0x28d424d84990395 0x29f62898b1e8397 0x17e41544b8584be 0x2e1e2a38b1e8553) (w 0x2af20cfc48d033d 0x2d022eac5d505ea 0x5cc1454b418a92 0x22fe06f88be971b)) (q (w 0x49c4af88a10285 0x25fc2ef853f0402 0x16e41f686fd14ca 0x1de2450c2a905ae) (w 0x228c396497f94ce 0x72a450c8a10552 0x25fc3c1874b0f16 0x1cb445088a305ae))) (q (q (w 0x22c59f41cb8552 0x6f210cc08f0432 0xc409f48a180d2 0x46c09080c50fa2) (w 0xf545b3853316fe 0x13345338779089e 0x1c5c289841f080a 0x16e40e580c90f26)) (q (w 0xc615482bd0b2a 0x1d324bfc0691115 0x16e45324b7f80e2 0xaa401886fd10b2) (w 0x3cc1348ad48063 0x1e0c19e82bd0852 0xfb420f84050062 0xaa40e580c90dfa)))))) (q (q (q (q (q (w 0x27c1258b488063 0x38c55942698146 0x230e28888c29567 0x2d4a5a4c50b16b9) (w 0xba416a4b53887a 0x16d62da8a2e85ab 0x2bd250fc9d3143d 0x148c544431b8636)) (q (w 0x2a262928b40945f 0x1e42134c24304d1 0x4c1444315862a 0xa942498a308513) (w 0x16b23c8c2f301de 0x111c2be8415099e 0x20b42bc84850bb2 0x110c5c145ad8bfe))) (q (q (w 0xc6e293831a905b 0x2e8231dc0d30c75 0x252c18a4a3180e2 0x16e44f487c6862b) (w 0x13da154c2a90bf2 0x1ac591494b876a 0x14343c049e9879e 0xaec4044af58a26)) (q (w 0xaa6154851d0552 0x1762062c1290189 0x27040a14b238736 0x23b43e8855301be) (w 0x31402182ed12be 0x1bf426685950f6a 0x14143c94b418b72 0x107c2028b410f06)))) (q (q (q (w 0x72c5a0c1a30a02 0x1820e5c2a90f16 0x27a41af40618776 0x1e4a4f4c51306b6) (w 0x141c0dc4b838552 0x29ae53587789737 0x54a2ebc5d70aa1 0x1d343e781250152)) (q (w 0x38408c807100ee 0x2a60ad86cb05e6 0x12644f4c62113d1 0x2a443c84230936) (w 0x101420f84a3089e 0x3d4079874b0f16 0xbcc4274b9d81ee 0xf542318ba18b72))) (q (q (w 0xedc29885f69747 0x4fc04d814b015e 0x2e8403b80811382 0x1b2c3e882f301c2) (w 0x2e8c259815b0152 0x107c25183d5089e 0x144c2dc81cb080a 0xaa438b8b8304be)) (q (w 0x2a615481cb14d6 0xbae02182eb13b9 0x61426688c51252 0x68c28085050f06) (w 0x1e2c2028b830152 0x2a60e582a90dfa 0x222a0e5c12902a9 0x163c44d42a98336))))) (q (q (q (q (w 0xbcc26845318bf2 0x2a406482b90b4e 0x13462fc858f0062 0x169e37e8ac905a9) (w 0x462462c30115e5 0x9b40a589dd80ee 0x88c09f85f7066a 0x62c10c855309b6)) (q (w 0xb544e084950ba6 0xf5444d8a651742 0x101420f844f0a26 0x1e4c12f86fd0b72) (w 0x134438b80a90192 0x13342ca803105e6 0xcf45ce84288433 0x1e4c10c878307da))) (q (q (w 0x86626880310e2e 0x133428b855306a1 0xc4374853084db 0x1c7210cc2190ef2) (w 0x14f404884c307be 0x22cc2f08147031e 0x67c179874503e2 0x32401886fd091a)) (q (w 0x17ec26882190152 0x163c3f240318432 0x13462fc87cc8433 0x212c50f45318062) (w 0x1e2c5a080308e8b 0x61417547cd8a62 0x1e0c26687b50f9a 0x2a406487930a0a)))) (q (q (q (w 0xc40d185010dfa 0x1c52018c5310f16 0x28b2054c5030a16 0xe4c19a41a38a2a) (w 0xc40d1800085d7 0x14c628487248a07 0x23e6c0e10b69 0x71418b47e5958e)) (q (w 0x71640383250a06 0x71444dc50f0e55 0x24320e2c0310002 0xbfc176814310ea) (w 0x1be42ca8043018a 0x143c26687b5080a 0xb9c0b28a4d0b5e 0x428083ed083e))) (q (q (w 0x137c01880050a06 0x20e2c1c50192 0x2b1c0e280311136 0x2ad20e2c0310002) (w 0x19a40f742e781fe 0x10c0fd82d485db 0x13343da850f0df2 0x42808503038a)) (q (w 0xc601887e50062 0x2e1a0e2c3fb11d5 0xfc20e42ff8a26 0x51a281c33311ae) (w 0x2ba334c08101da 0x526094814912ce 0x2aba3f2c09b02b1 0x15a243ac4790912))))))) (q (q (q (q (q (q (w 0x802459c20d040a 0x22c4f3423b8476 0x50c0a385b7024e 0x23ae01180ed0c1e) (w 0x235a144c0790511 0x5224e0c4cd030e 0x1cc54c41498102 0xb5c184884e93cf)) (q (w 0x9d613a828c909f 0x2aba46cc0db11b1 0xb7c4514a1f87be 0xac4029842a945b) (w 0x9740df4a4d81ee 0x6c00f831c94d7 0x2ad6199832d0706 0x51c04081250d3d))) (q (q (w 0xfe44314ac98286 0x57a431c4930b76 0xc94359415f82e6 0x296617c8a5895e7) (w 0x57e002827302bd 0x99404c83010499 0x2d062358555034e 0x3425c1c3f3084d)) (q (w 0x2e1e00286030c3e 0x222a5b9c3f516e5 0x2e45c34b9d809e 0x2e8e0ca883c9743) (w 0x23a25d7c4931681 0x98c35a48e98892 0xefc0324bb184be 0x6f25d9c34b09fe)))) (q (q (q (w 0x2540574bb980da 0x25f607b897c977b 0x1092417c2bb105d 0xfe42c64bc78ae2) (w 0x5b40b783831793 0x133e267841c9797 0x2f362dc830112b9 0x2c825e7c85709f5)) (q (w 0xf0223ec47d091e 0x1124260435586aa 0x2f4e1a584fe891f 0xc822abc5570356) (w 0x14143874bdf8706 0x2aba5f3caf50e2a 0x1aba5f4c5d90a7a 0x1b45354beb80e2))) (q (q (w 0x2fb6166815094d7 0x1b225f8cb73170d 0x274c36a4bf387ae 0x2fd62ab812293a7) (w 0x19040bdc02702f5 0x66c5a486570372 0x96c0f74bf78a96 0x11d25fcc311061a)) (q (w 0x1c408b4b119622 0x1f545b9837697f7 0x1f56461878686ef 0x136c26e84cd0a3d) (w 0x6fc192853302e2 0x984036894f0ad2 0x253e301866484c3 0x14fc2b18a2b0401))))) (q (q (q (q (w 0x16e453285950a66 0x23bc0d586a69457 0x7ec1348125114e 0x1654235821d03e2) (w 0xcdc3c080f3099a 0xfcc2128799084e 0xf5c1e281670d92 0x12bc2588aef0786)) (q (w 0x14018841f0b86 0x38c24987870df2 0x23bc3ee815882cf 0x1b2423583010132) (w 0x18ec37c83c307ae 0x11ac53287808fbb 0x1b41ad86c9067a 0x12cc5888677071a))) (q (q (w 0x59c24d84990fba 0x1be43c3849301c6 0xc42e185b90e2a 0x2bbe43c8167800a) (w 0x11ac5feca650e1d 0x1b4435a833d01c6 0xe441c68b6706b6 0x1a625ffc4630b72)) (q (w 0x12cc5ff8b110a4a 0x1401885c307aa 0x2b9c577849b0932 0x2ff20b3c1670b72) (w 0x16e41ea8751067a 0x124c071846b0e2a 0x59c0ad86d10d6a 0xfd4034860295df)))) (q (q (q (w 0x19e421283610052 0x2c4423a83391652 0x231411c88f48c07 0x13342ca88a700ce) (w 0x24ec1c6878106c6 0x12b43a88603066e 0x1e1c37c84a3083e 0x2640fd81f101c6)) (q (w 0x38c24987dc8cf3 0x49403b86a68fbb 0x6ac11c821d11ea 0x165445380f3118a) (w 0xfcc3c08427099a 0x1d4433c83371276 0x7c40fd80990fba 0x16e424980e308d6))) (q (q (w 0x107c2e186f90d92 0x140ad84a30062 0x292a0fdcaef02ce 0x1a743478b47041a) (w 0x8d421387990aa2 0x180c185836b07e6 0x2d9c2318391109e 0x170c1ea8b1f095a)) (q (w 0x16e412f80050062 0x59c57781fb1186 0x1a541f588e683f7 0x1c3c07980ff12a2) (w 0x2641808a6502b2 0x1b4435a863b08d6 0x8e607184930b72 0xcf44a8819b122d)))))) (q (q (q (q (q (w 0x5643c080f306d7 0x11ac04c830114ca 0x180e2dc86f90d92 0xbd4179851f1579) (w 0x17dc3ce857b0b2a 0xc2c2a3853305f2 0x97c5348b67109e 0x124c07182390c06)) (q (w 0x56c0fd84a90b72 0x59e0d1859b02ce 0x11aa0fdc2b50e89 0x7ea11cc0e31026) (w 0x7ee37c872b0fe2 0x1b22012c025170d 0xf5c23186f90472 0x12c425788790786))) (q (q (w 0xcf43c0423982ce 0x38c3ee8b410ea2 0x15ee37c86c90926 0x228c23185b9109d) (w 0x15ec1ea8025095a 0x2dcc0188273149a 0x9611c815b02ce 0x1cea2bdc8990e55)) (q (w 0x226436a86b71682 0x12b423187510c07 0x943ff857b07aa 0x59c018823902b6) (w 0x7f607a81fc804b 0x8e629185250d25 0xcaa2bdcbcd0be5 0xcae1b0835b0052)))) (q (q (q (w 0x108c19e89b30561 0x199c34e86990656 0x126424d8b390cb2 0x14644a2467987aa) (w 0xac43c08193099a 0xd6c19b8423067a 0x126c3c38b11071a 0x1a3e25982730932)) (q (w 0x1a74349c2fb0ca5 0x108c19e85510f86 0x15a41ad825504b6 0x19e41c8838d0ac6) (w 0x1a3c4c482730936 0xf543ee468f8966 0x1401885c30d1e 0x20e2347c167004a))) (q (q (w 0x24543c0884d067a 0x7ec0c282b514ca 0x16e4018872b0fe2 0xe34301835a8d33) (w 0xc42e187ff1622 0x26242598463000a 0x1264347869915ce 0x16e40b380250936)) (q (w 0x1b2431187f68c07 0xf541eb872b03f6 0xc434786030786 0x199c59c41fb82ce) (w 0xfd452b43d78656 0xcf43d38b870c07 0x186430186068d1f 0x108c5e7460380de))))) (q (q (q (q (w 0x1e941054607866e 0xd84014868f00de 0x9cc19e87a706b6 0x93407988568c33) (w 0x26413285590fca 0xe1423582510602 0x19e424980e310c6 0x1e0437686c30efa)) (q (w 0x93600280310b86 0x8cc36480c9175d 0x13540b481711456 0x181c1ad8325062e) (w 0x93426685190b2a 0xc4139815b0c32 0x7ec25481670366 0xa4301424d804a))) (q (q (w 0xcf43d3835b06c2 0x2d043924317800a 0x124c44c86d50d6e 0x9340ad87ff062e) (w 0x12a40b381b30062 0x23d2012c02503f6 0x2fe20fdc5590496 0x5e2126c66d0b6e)) (q (w 0xe4458846038056 0x18664c184d48723 0x19e624c849b1621 0x44234ccac70049) (w 0x1be453280e30926 0x1df626687b50b72 0x59c3be850f0049 0x9634c80250a02)))) (q (q (q (w 0x564228809b1569 0x136424f80f305f2 0x1a0c15882ad0f32 0x15c426481710d82) (w 0x1b403586090ae6 0x25d427381b90a92 0x66c48c8b490f4e 0x9412f833d0e72)) (q (w 0x943b8870d0eee 0x59e2cd851f0346 0x17ec0b38485091d 0x2f34562416782ce) (w 0xfe445a44518bf6 0x1a0e4bb8950893f 0x195c30781fd13f1 0x1a3a34cc2fb03de))) (q (q (w 0x9cc451828b0056 0xf0c40986c08d1f 0x14fc2b487490222 0xb5c181879d0a66) (w 0x1ba401884930d1e 0xc0e2dc802501c6 0x1f44f389cf0fed 0x14fc04886ad0222)) (q (w 0x23ac46c81470a7a 0x3cc16b84930f3a 0x1e9c34181930f72 0x9cc41e80e312de) (w 0x9437487730366 0x143bb85b90606 0x123a181c167004a 0x1a3a247c4850bf6))))))))) (q (q (q (q (q (q (q (q (w 0x121401887eb05ae 0x13a2181cac70606 0x185a27ac4f50556 0xccc2fb86ad047e) (w 0xc04462847d0836 0x1d142bf85850b16 0x61407482b50542 0xc0c374872307ce)) (q (w 0x59e247802502ce 0x17cc26183b704a1 0x1bb42288bcd116a 0x12143e2853d0bf6) (w 0x59e01281670ee2 0xc0e2dc85951585 0x299442c88c10221 0x940b385b90dd2))) (q (q (w 0x1c44f740258926 0x11f6196841a82cf 0xa8a012c0e30049 0xccc26d44d389a6) (w 0x9624780248c2f 0x125a247c18f0c2d 0xf5411c445d88ba 0x111426542398f0e)) (q (w 0x1a3e0ad89128c2f 0x1494344474585ae 0x11b443b45278a4e 0x1df60ca8bb68d13) (w 0x143048b4f170d 0x9cc0af828a8f4b 0x1f761c785388f6b 0x1fc64fd83ab178d)))) (q (q (q (w 0x13da409c10d02a9 0x1b9a41cc4f910e6 0x11e426046e78bf6 0x215e287875c909b) (w 0x14cc2a385630eb9 0x215c37085d90af6 0xf0c2dd884d0892 0x16322bdc4790986)) (q (w 0x1c822ddc16d02de 0x1a7a42bc71f0062 0x242439c0250062 0xe60a281430072) (w 0x50e4dd8031155d 0x1664218858709fd 0x230e2c384309133 0xd4a473c5970dfd))) (q (q (w 0x47a475c3b50036 0x16e424b49138202 0x11fc24f49158b7e 0x245e2828b5e893f) (w 0x24ee2a983471571 0xc2a4a2c25713b5 0x165c1be497783de 0x260e2dc85de86fb)) (q (w 0xdba4c4c2e51719 0x162c21849db88ce 0xc8421849e78afe 0xff424b49fb863e) (w 0x16bc2cb8a630b1a 0x1a9423183230b9e 0xe6c25182d705e6 0x2b0417986a49457))))) (q (q (q (q (w 0xb5c5158a9b0d3e 0x982515c3250d52 0x1a6c29d426187b2 0x17e43d14a4b8cba) (w 0x2b0e28b84d894af 0x2b162d985b1145d 0x1372424c0371091 0xa340b8856f10a6)) (q (w 0x1d52429c2e10522 0x215a577c031004a 0xe0a42bc721004a 0x5ac4a44b4788f6) (w 0x5b45ca494982de 0x1f41354b4f82d2 0x640f981df08be 0x7e60fc816b02d2))) (q (q (w 0x1ba2135c59315f1 0x1a5412f881114fa 0x7400c801315fa 0x7400c80130d4e) (w 0x19c40c811c95fb 0xa3406481bd0026 0x97c49386ab0336 0x64009801d0a26)) (q (w 0x7e208ec2e104e6 0x1b4426f81f98a3a 0x1c0437c841f023a 0x11142658b4f0d5e) (w 0x2d7e00c8013003a 0x2d7c376851b09f1 0x151c37c811d0da2 0x2d3c38086af15fa)))) (q (q (q (w 0x107c0b7816b0996 0x6400984450b26 0x145c4da411d803a 0x5bc0b481f30b86) (w 0x2d7e501843295fb 0x111410c8101163a 0x2d7c2f64b8d8032 0x168440c87cb0b06)) (q (w 0x4c2228593083e 0x4745c689b50032 0x4760b7816903e6 0x7e24dac2b9169d) (w 0x2d2c35741f98576 0x4c00e86fd136a 0x2c5427449b58032 0x11bc2e54b4f867a))) (q (q (w 0x12640358a2f126a 0x15c437487991116 0x139c2fe85490ad6 0xcf45a7897509d2) (w 0xbf417d8a410e02 0x66c28389b505f2 0x1b9437c86f30db6 0x1b42274c6fd023a)) (q (w 0x1bf426f84e903f2 0x112c28b821883f3 0x2bf438080310d3e 0x47437281f90dda) (w 0x64009801d0dfa 0x17ec22184c6823b 0x2c7c0fcc3c30dd2 0x1f40f0824f0ace)))))) (q (q (q (q (q (w 0x21cc354816b02d2 0x74287873d0042 0x7e20f0c0190026 0x1a5412f8a6914fa) (w 0x4c43986a903c2 0x1be42878019003a 0x1aa42cc84f90a8e 0x5bc0b5870110e6)) (q (w 0x78600e80190026 0x2c7c23683070965 0x1ae20fcc50f07aa 0x110c54e838307c2) (w 0x1cf401081f90dd2 0x1be4531850f0dc2 0x64009801d1032 0x151c27d8347083e))) (q (q (w 0x5ac0b7859909f2 0x131e2458b4683f3 0x12fc1f082eb1065 0x5a40f98443098e) (w 0x8427d83470b86 0x13e42a386f90e7a 0x740b5816f0b32 0xd6a010c0190026)) (q (w 0x5a41ea8563166a 0xcdc01086e903e7 0x13e42a386f909f6 0x143c0b5816f0b32) (w 0x143c37c40218df2 0x24fc23b8ab489d3 0xabc13986d50fae 0x10fc1fb882301e6)))) (q (q (q (w 0x13a437c81f30dd2 0xd1c2a381f90042 0x166427d84f9066e 0x1bb40f0816f02d6) (w 0x5ac00c80508043 0x1bb4010859502de 0x1b543ff82a28043 0x5a40b682d705c2)) (q (w 0x89c51786f883c3 0x17dc17c830b055a 0x17442b785af0b62 0x1c0436d89910b9e) (w 0x6400e859510e6 0x10920f9c6ed0026 0x19ea0fcc3f308a6 0x146436844e9871a))) (q (q (w 0x1b6c33689b90cf7 0x158419546b98de6 0xc2c35c86c70df2 0x19bc333800103c2) (w 0xcdc0fc86db09d2 0x5bc376859509fe 0x21cc380850102d6 0x1bcc009801d0032)) (q (w 0x10ac25388aa8ac3 0x1bcc36d815901e6 0xbec35c8311074e 0x7e4274856105f2) (w 0x13fc19b83bd03e6 0x1bb40b7816b0b2a 0x64439870103c2 0x14040008013003a))))) (q (q (q (q (w 0x13fa0f9c021074e 0x1b940f9887f0b2a 0x64376816f02d6 0x4c531869e82d7) (w 0xa8a0f9c019003a 0xb844e986d50226 0x16bc3e485cf05ae 0x2f5c0b4816d0b06)) (q (w 0x7cc2cd84a308da 0x170c0b586ed0b32 0x12fc17584da8227 0x2a741c18b3b098e) (w 0x5a408986e90886 0x107c40c840502de 0x16644a4834703e6 0x44e009816b0dda))) (q (q (w 0x146426d85dd0d29 0x1be41ea835b064a 0x44c38088e70dd2 0x252419b816f02d2) (w 0x6401085010dda 0x44e0b58013003a 0x4c0b5c8190865 0x19ea0f9c443083e)) (q (w 0x1be437483d514d2 0x280c2a3850103e6 0x1bb401081130032 0xcb42df8bca83e7) (w 0x159429984db156a 0x7428c869504be 0x5bc0b480190026 0x151c2a986f90a02)))) (q (q (q (w 0x1b94000869f09d6 0x84280811303e6 0x1bb400c8013003a 0x4c0b586a88043) (w 0x1512089c019003a 0xf54455416b865a 0x1a84332854f0656 0x8c41d9866d0caa)) (q (w 0x13a43f484e7084a 0x17442b5856d0b62 0xcf437986db0b9a 0x21cc38085090002) (w 0x7ce009801d0032 0x12fa175c55d0d4d 0x118c25286e90892 0x15ac2b885cf084a))) (q (q (w 0xc941ad83c309c6 0x7840f9853309b6 0x434f816f02d2 0x6443987010a12) (w 0xbac19e8013003a 0x14cc26d832506b6 0xcf40b7816903e6 0x1c04284800103c2)) (q (w 0x7408e802110e6 0x16ea0b7c0190026 0x118c2e785af0b2e 0x78445180c9082e) (w 0x4c34f843f07ee 0x1c020f0c019003a 0x4c34f81e10fc6 0x743548019003a))))))) (q (q (q (q (q (q (w 0x1ba20f0c0190026 0x24fc1518a2b090e 0x78436a82d11536 0x5b434f83f7087e) (w 0x4c00e86a902d2 0x268c52d41e18032 0x15bc2b5802d0562 0x22b42e78ac10816)) (q (w 0xbec18541f388da 0x186c12f8a6917ee 0x118c25f83c30df2 0xbae28586f30b9e) (w 0x15ac27383370225 0x110c285819b05d6 0x6400e80130d52 0xbcc38081f30dd2))) (q (q (w 0xad434a850b0336 0x5b415182a105ae 0x5bc0f0802102d2 0x6400986d5023a) (w 0x38436a4113803a 0x125453741138226 0x32c066800c82d3 0x5a4380400d84e6)) (q (w 0x3445182d705c2 0x10e42c182ad0342 0x8426f86db06a6 0xbe41b8827303c2) (w 0x1aa408981010b2e 0x4c00e811d02de 0xd4c578416d8032 0x1aa42cb8819166e)))) (q (q (q (w 0x7ce00c801d0026 0xbae41e81a10019 0x5b41b884df03e5 0x5b608e802102de) (w 0x165c1de83bf1601 0xe0c1a988c883e7 0x7cc0ac43838032 0xe0e17c838303e7)) (q (w 0x78436d82eb1145 0x44c0b688190706 0x8426f816f0d52 0x64009801d023a) (w 0x4ee065813a85d7 0x91c00680030415 0x18445a5883d0342 0x1b6c32b86410b6e))) (q (q (w 0x8413989f70de6 0x44c17582d905be 0x44e08e816f03c2 0x5b408988190705) (w 0x8426f816f0d52 0x64009801d023a 0x32c1f8840a8027 0x861da83528033)) (q (w 0x1eaa089c9510d55 0x107208ec3270a6a 0xe54260416d890e 0xe7c1c980b482df) (w 0x110c0e041e1866a 0xc8418f84388417 0x107c40c85970026 0x476238811c848f))))) (q (q (q (q (w 0x1062175c4870829 0xc8c4234383887a 0x60c34a44c7863a 0x158628b89de89d7) (w 0x1aaa2ddc087027d 0xc74282851309d6 0xdcc26344eb8026 0x211a263c51d0026)) (q (w 0x1e4426345dd8a3a 0x1a44405869f056e 0x91c4dd84eb050a 0x4c1bf837306f2) (w 0xc741908af6898f 0xc8c2b044eb8026 0x164400984c7063e 0x11b44088b20898f))) (q (q (w 0x1a7c15c81430d4a 0xde41b9824709d6 0x10220a1c01306fe 0x254407b80f50c42) (w 0x2c843cc849b0932 0x50c1f68691160a 0x1a7c4dd84c70d56 0xde41bf824709d6)) (q (w 0x27a20a1c01306e6 0x20d2263c0f701ea 0x1a940a186af0b62 0xdfc12389bb0062) (w 0x50e009837306f2 0x141419e85491231 0xde41bf82471376 0x131a275c01306e6)))) (q (q (q (w 0xcf418986910286 0xdcc12389bb09d6 0x50e009837f06f2 0x50c23884691155) (w 0x1a94189869109d6 0xdcc12389bb0062 0x1094009837f06f2 0x91c4dd833d07da)) (q (w 0x4c1bf837306f2 0x50c0d686948287 0x141412389bb0d22 0x4c1bf837306f2) (w 0x147426386948287 0xc4c3488323108e 0x126424d833d063a 0x26ec1f680310f32))) (q (q (w 0xdfc1b98379048e 0x211a0a1c1430026 0xc8c0a186ab0a2e 0x91c4dd8031063a) (w 0x4c1bf837306f2 0x11a6108894c8287 0xc8c42385170225 0x26ec01883ed063a)) (q (w 0xdfc1b98379048e 0x23c2089c1430026 0x2e9a0a1c5910a36 0xc8418e84718896) (w 0x44e00981130d3e 0x2c842248ab30839 0xbaa275c46308ce 0x126425642eb8892)))))) (q (q (q (q (q (w 0xbac590856187aa 0x1a7c190831d09d6 0x21cc352850f0002 0xdcc1bc82471376) (w 0x44c3a6801306fe 0x94c55d81b885d7 0x14641618695145e 0x108418d86ab0aee)) (q (w 0x199c0b8832b067a 0x126c59c884709b6 0x172c25685330a6a 0xc4c34883230b9e) (w 0x1a942878001063a 0xde412389bb10e6 0x1d34009837f06e6 0xb0e1ea82eb0226))) (q (q (w 0xb0c2318ab30835 0x434f8321063a 0xde412389bb0a1e 0x1d34009837f06e6) (w 0x112420a42c38226 0x1a7c19082c31642 0x44c3a6850f0002 0xdcc1bc82471376)) (q (w 0x121c009831d06fe 0x434f82c31642 0xde412389bb0a1e 0x1d34009837f06e6) (w 0x266426d42c38226 0xc7419185d10a66 0x21cc35282c30ade 0x91c4dd81130e9a)))) (q (q (q (w 0x4c1bf837306f2 0x1d3443986a505c2 0xde412389bb0226 0xbae009837f06e6) (w 0x19aa0b6c44902d9 0x62c16a44158b8a 0x14cc562822509b6 0x12b424d84150ba2)) (q (w 0x112459083d50966 0xc8c17586af127e 0x1a7c190831d0626 0x1a94161850f0002) (w 0x26ec089874d10e6 0xdfc1b98379048e 0x1a7c42882eb8026 0x44c3a6850f0002))) (q (q (w 0xdcc1bc82471376 0x4c18e832106fe 0x171c4d686af152a 0xb0c2b782eb08c6) (w 0x143c35280010d3e 0x26ec089874d10e6 0xde41b98321048e 0x44e009837f063a)) (q (w 0x2f22161c56d0851 0x144c3c942eb8b7e 0xc762fd884c8627 0xc8e06a80e50d51) (w 0xdce03b80710d51 0xdfe03a807b0d51 0x105c20e85a30f81 0x13ae23784b28853))))) (q (q (q (q (w 0x168e05a83b90159 0x2e422e3c25f1735 0x1474478466b84be 0xe0e1fb83828cf7) (w 0x277a348c3bb0865 0x824188469f96ae 0xbe43e14209841e 0x1ae61fd89e08d57)) (q (w 0x51a36dc1250281 0x462376c141120e 0x19c0db86f391c6 0x1e4615e8a208df3) (w 0x214a0ffc3c703fd 0x44038501064a 0x1f062668ac28f57 0x262a3ebc47f082d))) (q (q (w 0x38c0b648338666 0x20d6266835082db 0x1d0a426c7a90321 0x28840908417006e) (w 0x38c01bc48702da 0x16b62d68701089a 0xe1a3a1c32d1505 0x2ee2428c3e107be)) (q (w 0x247c428485384be 0x141c0cd88530d6e 0x113416280c30e4a 0x17f4395868d0e06) (w 0x194c31a815c8d1b 0x21ce06f811890a7 0x22b608180fd0d5d 0x145c26680610d3d)))) (q (q (q (w 0x1a3439188ad147a 0x186225882f0b22 0x1692410c44b1042 0x161c1fb869f153e) (w 0x164434687231042 0x184007844b105e 0x156458e40618a2e 0x1b3c42c8481070e)) (q (w 0x1b542cd87d31392 0x169639785f90b72 0x290458e82491199 0x17e42c786d50a7e) (w 0xe1a2d2c5a50e5e 0x4144fd47d38902 0x29a2082c9eb020e 0xef42ce482187aa))) (q (q (w 0x13641ce88488b3b 0x1df2424c18709ae 0x9642b4490784f2 0x18c44242598a26) (w 0x17c2031c4f709f2 0x49c09f48858b06 0xa0614080c6926b 0x24fe567889106a5)) (q (w 0x7241b084fd0e75 0xedc1da807f03b6 0x441e18851070e 0xe5423b8067002e) (w 0xb9c08d8119082e 0x1c7c06b83fb0022 0x35e346872d0002 0x1c435782e7121d)))))))) (q (q (q (q (q (q (w 0x11c2055c0ab00ee 0xd45f541c98b0e 0xc9423484db015a 0x4dc1f585870812) (w 0x10e438f8201024a 0x298c47688c502a6 0xbe44f286b70202 0x16e42e985f70e56)) (q (w 0xedc23186d5107e 0x215c2cb83b9076a 0x11a4246872288d3 0x12ca234c3950fa6) (w 0xf8a2e9c4630786 0x23fc35b47d386f6 0x1c842cc8a0c9293 0x11dc22d871f0002))) (q (q (w 0x253644d8395070e 0x1cac2cd82610e05 0x35c4e08378936b 0x166439080010e3e) (w 0x146427e84f70352 0xed41db86d5099a 0x25341ef86b7136a 0x29ca06bc89b096a)) (q (w 0x54a1bcc64b130a 0x13f6040813705ce 0x13fc20987911475 0xda42c0880509b6) (w 0x15a430085330bda 0xde427e80ad049e 0xf0c36a859511da 0x2ac1dc83b70b36)))) (q (q (q (w 0xdec24b80e304de 0xe5406b89cf07c6 0x35e234872b1136 0x17da1bcc1011539) (w 0x1edc3d744138d0a 0xe1c47583b70d0b 0x35c1ca84b908f6 0x125c1fb87ae8f23)) (q (w 0x1e441f189cf06f6 0x125a3c8c469072a 0x12d41f1837b087e 0x12d623483950f22) (w 0xc5c1278bf714d1 0x13f417c80ad1786 0x2ac1c383b906d2 0x23fc30086b7093e))) (q (q (w 0xe541e187270946 0x1c84000871f0b36 0x1c9444d8991096a 0x11a4397846301ae) (w 0x35c243872281af 0x12d439080010e3e 0x1c8a06bc72b1136 0x11a606b872d0d1a)) (q (w 0x12d61db83b50d09 0x11a227ec0c31519 0x128c3e945d38ba6 0xde2342c39508d2) (w 0x11c21bcc593088a 0x46417383330f6e 0x112c1c383b70156 0x128c342849701c6))))) (q (q (q (q (w 0x16942e1839508d2 0x23fa238c0d70e5a 0x1a1623484630786 0x11c634284710d6d) (w 0x164c21e83f70861 0x128c1ca83e28d0b 0xccc0e4479188d2 0x4642d082e706ae)) (q (w 0x112c07180ab0242 0x125c2e9815b0d6e 0x170c1ca879106f6 0x128c06b872d0b4a) (w 0x1742055c47108d2 0x2c6403740d7941e 0x7261ad83610052 0x177a234c9a313f1))) (q (q (w 0x12cc23185f714b2 0x9240cf44718b72 0x1e461ce8b228ba7 0x20123e9c08d0749) (w 0x20160a98159024e 0x2ef2463c327118d 0x2ac26048ed80e2 0x39c4b0494d898a)) (q (w 0x26160738be092c3 0x25841928ad30d5d 0x70402a833706be 0x226c033843f07ee) (w 0xd7c0f6872c86bf 0x38c08c435f8202 0x10143ff81189347 0xd7e21f810106be)))) (q (q (q (w 0x2a2c0f680c1063d 0x10dc0a940c18d0a 0x41c04a88dd0a5a 0xc7e0bf8044820f) (w 0x802296c47f101d 0x25404c86af063e 0x192c05a80ad0726 0x22436a8141024e)) (q (w 0x2c604a80b0863f 0x20fa342c5bf14fd 0x16e42f8895d0492 0x291c06089c68493) (w 0x8ea060c3f7087a 0xe7c19a42cf859e 0xaec38c443d807a 0xea61d487f0901f))) (q (q (w 0x8ee16582130475 0x1fc630d856f1311 0xe924aec9cd10fd 0x1a9a042c32f010a) (w 0xcc426d46a78226 0xbc415149b5831e 0x22243b542f18316 0x62c56d48898e16)) (q (w 0x154c175801a9383 0x36407586a685d7 0x1c24018870a938f 0x1c64410877a9393) (w 0x2ad426a49cd8f2a 0x68c189871693a7 0x1cb400087208627 0xc43b649e18e3e)))))) (q (q (q (q (q (w 0xe7c51c49e98ebe 0x120c091439f8746 0xe2c3f9448388ee 0xc4418685d10452) (w 0x2352114c9a11322 0x20d2025c04d0096 0x3fc5fd404d8a2e 0xa7c13f8112906b)) (q (w 0x208a46ac2a5031e 0x62c15148238b2e 0xabc0b082b09343 0x12342fd824882c3) (w 0x27e6093815693d7 0x268a43ac48510e9 0x148c52549a38892 0x3b6076883293f7))) (q (q (w 0x29c2082c5990209 0x16e40b448338026 0x1e36066878c82d3 0x8a2006c0050019) (w 0x6cc1304229931a 0x280e284878484c3 0xb8419284071261 0x1bb410b81469263)) (q (w 0x2cb43764a0f8076 0x1eb43764a2b8016 0x28ee28787948f5b 0x291e26e8171152d) (w 0x291c3d580c91455 0x1404139848b1476 0xc4c56381831136 0x1eae00080310b36)))) (q (q (q (w 0x226c139828709c1 0xb34021820305de 0x3240a0814705ae 0x4c28083ed100e) (w 0x133428a859b0626 0xe6c0008005158e 0x10143d58325087a 0x6c02e8816850f)) (q (w 0x3ac31842cd90fe 0xab4353889b04e2 0x54c0c98125107a 0x154c1de834b09f2) (w 0x217c1808181059a 0x2adc079886905f2 0xa1c2ca84cd066e 0x14040098313158e))) (q (q (w 0xb36000859b083e 0x494270c0150d4d 0x271c31847ab8252 0xab444d82710c63) (w 0x1eac0aa82f9107a 0x14044af80430302 0x13342cd83130026 0x6143184043958e)) (q (w 0xc4c13882731136 0x3cc02146318b36 0x69c2a986310562 0x13ec55c81930352) (w 0x13342ca8287059a 0x166c0098313158e 0x2812021c0010a02 0x60e2668183030a))))) (q (w 0x173a143c5150e31 0x19f2166c5b108a6 0x85c0224631879a 0xe541c986ed028e) (w 0x121c22389f48cfb 0x100f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(2,67),(4,990910679572709523),(5,16913375373),(6,3173222820734786772998),(9,163),(10,119860593524869),(12,50583239565331),(13,119860593524871),(15,119860593524883),(16,126457864577158),(18,139102516093015),(24,16979255381),(25,846777897163235461),(27,8302007727799147970708),(28,8117486230121823289488),(29,98967322140813),(33,123703179010133),(37,47830232276999),(38,16712057063),(40,74357498236005668575559814),(42,118761685328007),(48,75264155626138406749372468),(49,74357719601440902302081201),(66,71334740884036637108084869),(84,92367097765991),(85,121510062096436),(88,936845489248239751),(95,4169432591649823129647),(96,1121517267924459682),(97,140754200355032),(98,75566940541929766276989083),(103,7583686688),(107,8560172045896539406396),(110,959367887847760019),(118,959356890315292805),(120,7859141737249454235781),(130,1040450275608117380),(131,64987068476136914322260103),(136,9335043388884110295188),(137,80273342496881),(142,68727060734029),(145,981897982156013608),(151,123155302629472),(157,14647097636781151133702),(161,136904701550761),(164,8301732974134400450693),(175,2150150837085292667578302660231172),(176,10847144909993683369990),(177,26643054691),(178,27381252195),(179,96766755176583),(180,16980222140),(181,1135037412521058476),(182,15101239492),(183,1153045214162198733),(188,1315075283132653572),(189,1315079681447600137),(193,8560329698275535167620),(200,810742502202318980),(206,3837138962656239214599),(207,1153060607928680610),(209,11275280489),(214,761166618121920597),(215,126455515512999),(216,126455515504774),(224,14497276102),(225,76171513875436963485114453),(226,959364587232329875),(228,257515709270592819648696287238),(229,14698397846),(230,508963938873499696),(232,140754468741336),(236,468430990793490473),(240,7822306793146197016708),(246,136903627808918),(247,222108462866476),(249,118211393077398),(251,32038674249289998237212676),(252,51133398310982),(253,8818552570318465147016),(254,1787976885251268612),(255,307043285808320561773151920194),(256,102266259734690),(259,8486475169637231812756),(260,7315234848),(261,15101255878),(266,126455716831366),(268,139104932921560),(269,8560239617486827618436),(270,990880988799352980),(276,309512818435974972918718758944),(279,1747420847360221188),(281,3557064724),(283,1135026966690889852),(284,7181500513),(285,105016045478050),(286,136904701649065),(291,118207298977924),(292,1153060609338343586),(294,2292174755704676234238832251617312),(296,1035947774888738918),(300,508966136889843753),(304,1116954836974510097),(308,9076838540038198648975),(309,1121515068900966569),(310,16711999695),(311,15034097808),(314,32989308690452),(315,3136216737647807332357),(320,7748474768760792842387),(321,102266662445202),(323,1134999473396588649),(324,76472675419209087589687429),(330,468412297619251205),(333,101166412365959),(340,62129319518216),(352,4094124070),(353,67625804152854),(354,140754200305872),(355,262474118076930293647676858374),(356,563000534983155748),(358,68725852823612),(359,860284847150874779),(360,99515802632276),(361,1108009767241474203),(362,99517480665250),(371,98966181019700),(372,103915996954786),(373,609138741169542762024836415623),(374,178677753569324),(376,1139510223473844372),(383,1076422439858470953),(385,139103724904638),(393,16644374633),(394,1010193228048634083570570797104),(395,3837386685927330742288),(396,16980386008),(397,445905846972022855),(398,139103322202328),(399,4462637722627372047949349545639988),(400,950348591616016516),(401,963869836059918422),(405,11953958580309893677126),(410,116561924366468),(418,468418346409451527),(423,1764733062343445049113565626294290),(424,1121527164670107874),(425,126457663250566),(426,71939572733229025648033926),(427,9298203972522273767557),(430,1135006623242199164),(431,118211795648564),(435,792729751416569992),(436,140751515803838),(437,468430991934169110),(438,9445746394416597680278),(439,15053020595190753755202),(441,963850594338021462),(443,1842023930479697924),(444,16711901399),(446,139103322169534),(447,963863238788849750),(448,53330475032593),(449,1121514519011033236),(451,981897982156111924),(456,307042076882487434695424983106),(463,136904701485197),(468,468430991934496847),(470,508966138500735024),(485,436900846203306001),(488,34088887427113),(489,563003284902903825),(491,17614380554937997909390970015904743490),(494,1126035160665931926),(499,12148088979),(500,68725181653069),(513,981902380739747986),(521,1126035162209435802),(522,37783470270963232125984801),(532,77380587629354832205881492),(537,118761685827734),(539,95669055668379),(542,14228693133),(552,1139534415548539042),(554,1648378493358686261),(555,52232909922324),(558,9298167940976408625307),(559,70126183868677649702387846),(560,1126023616599310490),(564,468430992672440327),(565,9335043388883439091857),(568,76473634960696020596031520),(569,138004548878532),(574,990909030104408212),(577,8302030245798761267240),(583,1062973771169046661),(591,1794261),(602,1153040266292764879),(611,18777495598735428126074092590383570967),(613,139104932790456),(615,8744806150612281106580),(616,16980582569),(617,8744644003431160627348),(624,981897982155833478),(628,57180846399558),(629,563003285104599072),(632,118211795779765),(633,495453140528291910),(634,4058752127208035762239),(638,1153058960272195790),(641,8560307184677793996933),(656,56630687973383),(659,544994385696464934),(660,56630687997974),(661,950362887616102533),(662,120410818642060),(663,121502545084448),(664,1035926878462746676),(668,1639371844329504812),(669,1639378441399271468),(674,138554371571884),(678,46732801286149),(679,1648379043718479918),(680,1648378493358686254),(683,9076838540037728886919),(685,131407076245678),(688,508960090381574231),(701,9445872500154771120212),(718,15436669071),(721,932341889620869256),(722,136901278269492),(723,9445849989300910129272),(726,1121520016569073788),(730,828761848916811924),(731,1819512527668027438),(733,846771848037433489),(734,9335115471767049961634),(739,508963385493471268),(745,9445872507851755741346),(746,77682819007700592556933288),(747,33551602663459632861003820),(750,9298280533715335020713),(754,1040449722765156487),(755,1157556511042060466),(761,17181819070),(762,131401304367238),(769,1315075283132653589),(770,138000387637410),(771,609136625549358371544742027314),(772,1787965337157812228),(773,1040450275608510671),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,7748447747163028619411),(779,139104932782264),(780,70126036348737465604702288),(781,68727664943149),(782,3350793),(784,32039855016569794759639046),(785,99517144834064),(786,2535563671855448907461402672087084),(787,3318037),(788,810733154071511092),(789,68725584339004),(790,7969822183543662067782),(791,141302344679536),(792,53332018831392),(796,3318049),(797,1802387),(799,3219749),(800,3252517),(801,33853944816841031409844268),(803,3350821),(805,837766848812695697),(806,139104932954332),(808,101165137199125),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(813,1819512527466643500),(814,1842030525603495980),(815,37480611392548597437677612),(816,490925348289396781),(817,4169432579003291901989),(819,3252549),(820,990909028627521669),(821,563012079989465129),(822,14942340130748496445506),(823,14610298737421724516418),(824,15053034108739421585474),(825,9445854485204156858464),(826,109410601730128),(827,468427692728123400),(828,2515281263461092059099099814264898),(829,136905708183721),(830,623984953737882322450636669061),(833,56630687809558),(834,1153056759973896398),(835,3318111),(836,563012082338611285),(838,136904298627124),(839,53330340814865),(840,1076479072627450006),(841,1769972931901112364),(842,756685010740740136),(843,192420978090061),(844,17614360247760827874223877889919696900),(847,74357498236005667501834391),(850,1134987379439861884),(851,9798992004),(852,963850593599782998),(853,12818227222),(854,1008886589873487968),(855,810728206269186100),(856,7969889738641678073936),(857,62126970707985),(860,972894630655205523),(861,9298280533713791295624),(867,68726724984891),(871,140754468946125),(873,1121523864859746468),(875,75323526479940),(876,65289853454961072554352700),(877,120956212371596),(878,2150098844208105591415719610859524),(879,490949539357368328),(881,66498890031610684440100996),(883,1139537164663185614),(885,563003285574426644),(886,9298149904035225960588),(887,1130524467044843668),(888,9298285049411402465470),(889,972858892499697702),(890,108311090102342),(891,126455112474729),(892,7969660000077919592457),(893,563003285440184340),(895,139104731644129),(899,2150098842092227130141894210797572),(905,563000536124137532),(910,1117012568181407864),(916,5839142919),(921,495453140528119846),(923,959359089606967336),(925,1035926876180766772),(926,62129789796369),(927,56628204609558),(928,88255421988844984502124548),(929,1013428677710028948),(930,103910358720529),(932,544997684566949905),(934,1116972980930379896),(936,544757998046166471821327204422),(941,495453140528324630),(948,508966138500743185),(954,554003234286264358),(958,262463237744544753136515039236),(959,105010273099817),(964,8389484597),(966,46734747541509),(968,1153060609606656197),(972,56631157776466),(973,463924093772251215),(974,1139548160517644476),(975,1139548160517644349),(976,101167217877125),(977,140754200354985),(978,309517049787010546424902369284),(979,57181517570055),(980,95118830026900),(981,113263389139078),(982,76170444090422164391624848),(983,118761685926086),(984,468430990793293846),(985,16711950505),(986,2150150837689940076354300782198788),(987,17181819091),(988,163426825749722230154764369926),(989,51682885394454),(990,508963937195270152),(991,1130524467246309524),(992,136904701411492),(993,4161183766),(994,139104060448981),(995,50583374045204),(996,118761685926038),(997,14497276114),(998,101167217885353),(999,103366240919692),(1000,136349576364152),(1001,8707854109071898083461),(1002,8121049129),(1003,986407079945846932),(1004,32040039506532928642973762),(1005,1117016417478754424),(1006,1639371844329447468),(1007,101712879058984),(1008,9150598490336890331256),(1009,16980304085),(1010,113812205387921),(1011,140754468831420),(1012,495453140528414807),(1013,139103322210492),(1014,50583239294981),(1015,5132068656567198261872026636910624),(1016,563012079385419817),(1017,262470492037476332793191841836),(1018,103366442524819),(1019,936844941103079560),(1020,120960709206164),(1021,6510313489),(1022,9150620954450769625110),(1023,9999908916),(1024,138554371571901),(1025,127558517235917),(1026,97317853249678),(1027,16711950549),(1028,139104932921528),(1029,6235476935654773530676),(1030,1139531666702352538),(1031,1135044007711178792),(1032,16711950520),(1033,119309763559561),(1034,1153060609606820021),(1036,10134519894),(1037,116558367064148),(1038,105010944090144),(1039,828761849185075333),(1040,508967238012510249),(1041,123709488275606),(1042,972895731307806868),(1043,127558517137613),(1044,1044959373397991630),(1045,1121512867863625780),(1046,1040455223410622626),(1047,136904701575337),(1048,860283745827127432),(1049,17181278358),(1050,101165003055239),(1051,277332120402534598015944507438),(1052,74357719601440902301991080),(1053,12818202662),(1054,4161183782),(1055,140754468913390),(1056,2150190453584290749503065928286212),(1057,129757943185477),(1058,262470492258846274375257702404),(1059,1135034664614461636),(1060,9298203972520327323781),(1061,1139514621721690274),(1062,6641584561992882094212),(1063,626473225859204689792445423649),(1064,8302016732799110881332),(1065,32040076255883895471611920),(1066,68727664902197),(1067,1139528365549494324),(1068,139100905914530),(1069,4026966052),(1070,74357424381469331744735366),(1071,12819202210),(1072,108308070047826),(1073,16980336853),(1074,16980336855),(1075,1139538264241840292),(1077,101166412382341),(1078,136904701427878),(1079,81919790981188),(1080,95668787273862),(1081,118757323243653),(1082,1139534415615606868),(1083,62128917299292),(1084,62128917299232),(1085,62126433837088),(1086,137997098647612),(1087,117661570228358),(1088,62128917282848),(1089,68723637919776),(1090,140753998864574),(1091,563003286044188704),(1092,7895963125465462652936),(1093,62125158744072),(1094,508960088904769544),(1095,3557081110),(1096,1108005919353659527),(1097,8560307153885360521301),(1098,12752216214),(1099,990895283725566097),(1100,8781690629361354981542),(1101,98964167532596),(1102,10000425102),(1103,756658069886533664),(1104,468400752277372935),(1105,4026966036),(1106,8389042196),(1107,69823804902881143901438114),(1108,508963939007643716),(1109,32040076422541273222185026),(1110,968372886065676340),(1111,563000536661000252),(1112,141303955292272),(1113,508963937866588197),(1114,14765744338),(1115,1044959372122628260),(1116,1108005919353659590),(1117,12012994598),(1118,62126567981073),(1119,120958896709765),(1120,1139548159443697837),(1121,1108010317400170694),(1122,137455463948463),(1123,53332018872397),(1124,120410953269398),(1125,1121531562716496053),(1126,1153056756215414946),(1127,1153060609338491070),(1128,6789077440440061001798),(1129,1044959372122824868),(1130,6936804533561963102321),(1131,1044959372659425413),(1132,120960574783635),(1133,1013430876934627527),(1134,95119098388615),(1135,936845491127328910),(1136,563000534983155732),(1137,10133848102),(1138,6510329873),(1139,139104194666711),(1140,1013430876732817541),(1141,1035947775090065607),(1142,114358941220999),(1143,114358941237381),(1144,1121531562716471465),(1145,508963939007627272),(1146,8265069183311872639112),(1147,563017031214342189),(1148,1121531562716471480),(1149,626467785914823264191076696196),(1150,120960977436820),(1151,53332488618001),(1152,104463672172686),(1153,139100570427556),(1154,101165002055689),(1155,262463237486290336104581316612),(1156,76170444054393367708205196),(1157,140754200355000),(1158,140754468913342),(1159,10067533966),(1160,563012082338537504),(1161,118761685713032),(1162,1130526666605101260),(1163,508963388580823108),(1164,495453140528185385),(1165,972878686729945221),(1166,554003234286264390),(1167,140752589643992),(1168,9076870067985173766183),(1169,9076838540034976899143),(1170,118759605059717),(1171,136904701575352),(1172,1044959372592316565),(1173,32039854985043497655459884),(1174,508963937061052424),(1175,123314603042287727034376258),(1176,8559852246888528388117),(1177,140754199969961),(1178,103366643581068),(1179,262470492037476332793527386156),(1180,1035945576267300947),(1181,1044962122311327951),(1182,9076843046387410083975),(1183,9076834032590415126734),(1184,614092617205154558101236809894),(1185,1022420481855627428),(1186,68722496970784),(1187,1022418282630906004),(1188,6641476438214268551220),(1189,74357719601440902302277839),(1190,1153045214161961012),(1191,1463706163987136516),(1192,56630687973398),(1193,495453140528324646),(1194,137455463809135),(1195,137455463161919),(1196,97318457376933),(1197,792725353370058887),(1198,9224480040024209342598),(1199,1532054),(1200,972894631594369157),(1201,140754267586623),(1202,140753998143510),(1203,1013429776952729733),(1204,959366236499771539),(1205,14429888659),(1206,124804368728071),(1207,5838979091),(1208,81919321194564),(1209,1002763471934429009495454154818),(1210,5838782483),(1211,1819512527600877612),(1212,104463672156295),(1213,468430992672604201),(1214,47832111587335),(1215,62125158744071),(1216,468396903785209861),(1217,139104060407996),(1218,990910679572619397),(1219,1135000024628928636),(1220,562979093835259945),(1221,7231862348606625349765),(1222,8389484636),(1223,68726054076475),(1224,8389361723),(1225,137454927143102),(1226,67623992074276),(1227,109408386940936),(1228,90713736257586),(1229,3288719382),(1230,118211594469526),(1231,136904701567160),(1232,846776247694762132),(1233,123709353541768),(1234,468427692862652424),(1235,2150190453584585906418744278794244),(1236,468400752277233669),(1237,508963939007438885),(1238,990909030104334517),(1239,135255903682683),(1240,66800715437450194964250757),(1241,1648378493358686247),(1242,1062973770632175749),(1243,68725651497020),(1244,1819512527466668073),(1245,981902380337037398),(1246,3221610528),(1247,50583642480708),(1248,1017926228882399405),(1249,563017030140862524),(1250,1576312102623821902),(1251,12147925126),(1252,1139528367697362984),(1253,906206264896267624863181963310),(1254,9298167911833444139112),(1255,123159329734855),(1256,891803995751981191),(1257,8707908162163903733966),(1258,1130504673687797908),(1259,1108003719926571031),(1260,617055278336622609),(1261,1010196854899879905402200621122),(1262,972859992817410181),(1263,74357498236005667501834374),(1264,9150548947440507879476),(1265,4169432579004298559535),(1266,62128917037073),(1267,118761685827763),(1268,1139547059529613432),(1269,139104731537570),(1270,990904630581035153),(1271,792713258406576263),(1272,13503516604398070734887),(1273,468427692862636064),(1274,136904298954968),(1275,6912622639),(1276,12752216206),(1277,4575283464424686731308),(1278,118759605313686),(1279,609123927916993239555825434662),(1280,131407076188294),(1281,1135033558257049705),(1283,950360688592978068),(1284,92369111253032),(1285,609138741206458775317888958598),(1286,135255031472338),(1287,9298149904034957664404),(1288,828761848916770978),(1289,972878686729674885),(1290,508966138500882449),(1291,1121515068900688019),(1292,6198763614035793461288),(1293,756687760258048040),(1294,118759605018759),(1295,68010121088617062100770900),(1296,118759605043335),(1297,118761685713044),(1298,1747425245675167748),(1299,135805256892580),(1300,468430992404308009),(1301,1135037412990681236),(1302,3557138452),(1303,309519165997544756919495245870),(1304,114361558507655),(1305,92368977051688),(1306,56631157776469),(1307,101165137272965),(1308,136905037242564),(1309,138546787590249),(1310,136905171460193),(1311,468430991934488584),(1312,16980582590),(1313,1044962120431952038),(1314,1126036811544150194),(1316,1783483730783223852),(1318,51682885386247),(1319,17181302934),(1320,68726725247029),(1321,12751888526),(1322,1013430876733325493),(1323,139104932913321),(1325,234199826416320516),(1326,113812205592726),(1327,103366241099924),(1328,1315111018065862660),(1329,1761493),(1330,16779108527),(1331,16980385980),(1332,508967238012370985),(1333,57177356402705),(1334,114905944997956),(1338,1121499673456427156),(1339,828755250236260497),(1340,136904701649112),(1341,7231938909799955103877),(1342,508967237542346793),(1343,1153058960070983886),(1344,279256165802909733),(1346,1108004270019068039),(1347,118761685901447),(1348,279808000370424893023302664236),(1349,136903627808903),(1350,1153058960272310478),(1351,138003206561927),(1352,1130540411641463015),(1353,65289853454939626171441202),(1354,81917643235378),(1355,68723033915428),(1356,7305658333200229924999),(1358,1108005919353659542),(1360,53330340872209),(1361,123155436830816),(1362,959367887847833764),(1363,11878776892),(1364,3210030734989714432004),(1365,722989930008403560089340133380),(1366,74961665921338911549997192),(1367,981901280825409620),(1368,1139548160517742780),(1369,10000318548),(1370,119861063303365),(1371,47834460635158),(1374,8707908162161353261224),(1375,15089819494550180372486),(1376,563003285440069692),(1378,37783470270965980770877486),(1379,15436030057),(1380,66498742345049960996716628),(1381,234198726703366148),(1382,123709890871443),(1384,118757189025927),(1386,74961665921338911549997204),(1387,50583374045252),(1388,563003285574426692),(1390,119311306784854),(1391,563000534513369133),(1392,16040902799),(1393,138551150149807),(1394,851279296895164548),(1395,9335178463333262827537),(1396,810729856341950516),(1397,136904701567157),(1398,1022438075987951764),(1399,1139533859148005463),(1400,1130538760830238870),(1401,108309478973457),(1402,15435898921),(1404,1121531561642492073),(1405,136903760986196),(1407,9298203972522206658692),(1409,136904768757944),(1411,815244451354149009),(1412,139103724904655),(1413,815249950523097250),(1414,136903761199188),(1415,136349442162808),(1416,307041169708493863709275947074),(1417,837764099563708551),(1418,17181425775),(1419,1134986279256858705),(1421,136901546606688),(1423,508967238012510256),(1426,138548599619708),(1427,76473118397796776538341508),(1428,468427693399597124),(1429,495453140527947798),(1430,130306893258900),(1431,118761685418119),(1432,65289927286972264288927876),(1433,163426221028544491710826299398),(1435,1126035162209435798),(1436,119687567288493311217205314),(1437,130307229155533),(1438,2292174759936580771258276510187568),(1439,8707881132868618190980),(1440,76473081477272186739916945),(1441,117661570228361),(1442,16912310325),(1444,544992182982221832),(1445,56629010014249),(1446,1319612968828518444),(1448,68726725247027),(1449,1121522765482598606),(1450,1116977928732704888),(1452,56628405936150),(1453,5571412163400812912710),(1454,468430989316923400),(1456,1153058959534121150),(1457,74961518311344329976873080),(1458,62126568210473),(1459,508966138500743209),(1460,101165136257033),(1461,810740300024455220),(1462,549493033964576787),(1463,810742502202318983),(1464,7859051647112414560389),(1465,6308945939),(1466,13356220551),(1467,12752052359),(1468,101167217688712),(1469,1152978686124277801),(1470,7969889745238882320518),(1471,9150242665829321703544),(1472,1067456477390913684),(1473,51683154124822),(1474,62129789739049),(1475,378313914779222020),(1476,609138741206458775317888958597),(1477,118209849229448),(1479,8389042212),(1480,68723637919792),(1481,1842030525804879918),(1483,309517049676330112222436499502),(1484,68726725238869),(1486,508929299424804871),(1487,101166412357777),(1488,378315014492176388),(1489,34088417615913),(1490,495453140528382039),(1492,563003286044237904),(1493,66498890031592538605486150),(1494,4161232934),(1496,92368641335345),(1497,609136323133350497794323972231),(1498,67076786634771),(1500,468400752277372945),(1501,4169432579004231442454),(1502,936828446482432135),(1503,1010196855158174857030877593632),(1504,62126568210477),(1505,68727060545581),(1506,4169459613797343174701),(1512,57180980633668),(1513,74357719596934552620417159),(1514,1135043461512954046),(1516,982955826473932651420346269719),(1517,982955826473932659117397450790),(1518,828761847171686451),(1519,65894242622850078675615876),(1521,120960776315013),(1522,118757189099655),(1523,15436415081),(1524,633901773896568274677445279828),(1526,855787845599805582),(1527,1062973770027868293),(1528,3468379745205874638852),(1529,79172354187345),(1530,4990044759108813277451255473561640),(1532,1819516378978680864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1240bc2b9124d 0x36c00448698b2e 0x47c02c8b308013 0x4041058443124a) (w 0xc4012875681b7 0x291e2fd84c2940b 0x1e0c2ff844703a1 0x1d940188757140a)) (q (w 0xdc4547885c83a3 0xc62223c5830af2 0x7460e883198886 0x55a2ffc8590f39) (w 0x2274092813f0476 0x1c64012870890bb 0x292e0798b58913b 0x2dd400084330edd))) (q (q (w 0x37c07186a50ec2 0x29660aa81250232 0x82c21c86011109 0x43b788858b2e) (w 0x38c352876116ea 0x2212537c59b01be 0x19e425948858b36 0x1dec58b815b0962)) (q (w 0x1dbc0d687611346 0x6c3668385110a 0x1e3c04a8b750142 0x22160e581590e9e) (w 0x1d84045817f16e1 0x1bb2538c78f035a 0x28c11b808d0922 0x6b43b08a710402)))) (q (q (q (w 0x49c0ac87010f1e 0x221435282b50396 0x29c60aa8125022e 0x1b3458b846311fd) (w 0x23fe0f880990dda 0x23fc052864b0169 0x8dc3bd808d0cfa 0x29c43b781f30886)) (q (w 0x56438088850d4a 0x5540938a59024a 0x1e5c08b82b50396 0x4944c381170576) (w 0xaec3cb8a3b02aa 0x5540928987022e 0x1d84021876e811b 0x29ba052c4490886))) (q (q (w 0x2340aa81251476 0x78c10881e4910b 0x11143b781ad0a02 0x22143cb880f023e) (w 0x1d844c381b30f1e 0x27c100805b01c6 0x49404680df0d4a 0x554093870102b2)) (q (w 0x16fc1ca8236811b 0x163c26285f10982 0x27e22682f906da 0xed45a584ff0f09) (w 0x204411b880f076e 0x7962c785810b7e 0x7942f683b709f9 0x163c26284c1072a))))) (q (q (q (q (w 0x27c41e8193089a 0x79615c85a8813f 0x12d426244fd8b4a 0x1e1428281ac8b53) (w 0x16b441787950ec2 0x1dbc38c878f089a 0x164c2208af88b5b 0x16b640787190b5a)) (q (w 0x27a417c3a11471 0x17f427e85ad1496 0x30c3c2844d0b1e 0x1dba04fc5fd089a) (w 0x161c26b45ad8202 0x23fe0cd87b0910b 0x4a42304a4b8a16 0x229e4ae88a688c3))) (q (q (w 0x1cba4aec0a50241 0x1bc43c24a59831e 0x1614157873f05f2 0x43b08aa504e2) (w 0x45c07981010ede 0x128c38c859b14b2 0x1b3252cc0e5050a 0x296403b80330e8a)) (q (w 0x3ec30a40338e32 0x8dc35281270802 0x26404d80950402 0x22404380e10e02) (w 0x4d418081508803 0x20c40ac41358132 0x1c041748099026a 0xa5c0224135964a)))) (q (q (q (w 0xe541c98147026a 0x15fc2c285ec826b 0x564402823b0546 0x1c0411b83b70c02) (w 0x4fc11d81508e8b 0xaf409a87450252 0x128c2cd8701022e 0x267209ac0af015a)) (q (w 0xed41db86010f6e 0x54c094823682a3 0x27ec17e8ba28e8b 0x1d141c2879516ce) (w 0xb6416f876f02a2 0x1cbc3b088a30002 0x166c06480e101c6 0x2bc1e184a30e32))) (q (q (w 0x6244d84135826a 0x49c0948201046e 0x1f3c09f81470d4a 0x2320a8c70105d2) (w 0x75c26e4745829a 0xe541d0839b016a 0x50408b859b057a 0x8140278b328f9f)) (q (w 0xbe418587c3107a 0x14b43b0808d0196 0x216c0b887cf046e 0x1d1409f82d71146) (w 0x1cbc15e82730366 0x2643a7811702a2 0x5462cd80950136 0x216c54082f902a9)))))) (q (q (q (q (q (w 0x4fc16b82e90e5e 0x1f43528719024a 0x264380815100ee 0x10c3cb4151812a) (w 0x28ec000452d813e 0x35435247458f2e 0x144c3ca40e581ca 0x3c57f47cf8e32)) (q (w 0x28f42a38820900b 0x1f3c38c852d0ef6 0x277a410c7450f0a 0x231c59c499d90fe) (w 0x1f3c12f81b89363 0x296641087190336 0x1cfc0fe89b11469 0x9cc38c874f0f1e))) (q (q (w 0x5d41f6852d0ef6 0x1cbc4108a590e32 0x1a664fb86989043 0x2732410c8210f29) (w 0x1dec3c28a3d0a8e 0x1f3e3e787450a5a 0x104e2df81290825 0x47a4d8c0870401)) (q (w 0x1b43668a13164a 0x13f4458888b00ce 0x13f62c782b9050a 0x4245928bdd0e7d) (w 0x222c0338b7901e6 0x1f3c0cd84fd0572 0x1e543a287191042 0x1f3e2df85f089fb)))) (q (q (q (w 0x13f43a2878f0385 0x141448587848387 0x1bb2410c1b3101e 0x28e426b843d0302) (w 0x25c429784cd1456 0x2324b8c285080a 0x15041d086ed0212 0xc942ee8a39073e)) (q (w 0x133449385e912e2 0xfb42828785147a 0x14040d9880f050a 0x13f4410852d0ef6) (w 0x1dec1ea81c30e8a 0x28c2046c7950a5a 0x133442486a51052 0x1b343c28b9f04da))) (q (q (w 0x1e540d6815b0a0a 0x13f40d9880f0f1e 0x234296877b0e8a 0x23428081c2811b) (w 0x13344248182811b 0x1e5428085050f0a 0xadc3c7880b080a 0x1d1427e808d0b4a)) (q (w 0x25842c5891a811b 0x4840e1cb25035b 0x19dc33c42b78236 0x2c5c0ad84b10966) (w 0xa1c3a7878f0d9a 0x1c44b486a48743 0xd7403384050742 0x12e024804a8743))))) (q (q (q (q (w 0x13f603b80710d49 0xad438c8af302d9 0xb5c4d0452d8f2a 0x1f9417c830b10be) (w 0x1ae430a812d156a 0x1b3427e83fb04fe 0x1c043ca825f0a5a 0x29408c82b50e32)) (q (w 0x29607482b90f2e 0x294592848711d1 0x11dc52a40a581d2 0x2943bd412d87f2) (w 0x25740e1811a814b 0x27c3cb844901d2 0x261a052c0a50ef6 0x3a415a812101ba))) (q (q (w 0x70e07482b681bb 0x106215bc3331649 0x2c9407482b70a56 0x107409e8044856f) (w 0x2c9415b82970666 0x42e0e180e90216 0x19dc1d784531621 0x56c25883610966)) (q (w 0x25a427e86cd162e 0x1e3c085811900ce 0x29407484050e9e 0x70c15c8797050e) (w 0x54409a40dd81ba 0x217c0ac410b850e 0x42c04080870802 0x4d61c086cd0217)))) (q (q (q (w 0x1e5458f854717a9 0xbe42518797050e 0x4f412f8794827b 0x3a438081350e32) (w 0x1c640528115021e 0x3742258797056a 0x4f61d08116826b 0x3a41438033164a)) (q (w 0x29409a843f0ede 0xce06e844b0f2e 0x294074886b0279 0x10fc3b7844b0f2e) (w 0x26b2052c13501ba 0x376078832f0b16 0xcc06e8b250149 0x8da06ec1350922))) (q (q (w 0x15fc2c2849f118a 0x3740528b2501e2 0x4d407480330b6a 0x2964b584fc8067) (w 0xcc3b0808d0b59 0x1dbc1ae8b8a81bb 0xad40198761011a 0xfbc1f8862081d3)) (q (w 0x3a607080e881e3 0x3c620780f10815 0x1b3407487010215 0x1c6407083810217) (w 0xe0436680a501d2 0x3a438c808d0ede 0x1dbc08080330ec2 0x2960198761011a))))))) (q (q (q (q (q (q (w 0x1c64033806d0215 0x2343b7810101d2 0xb52085c0330ec2 0x161c2fb89c10496) (w 0x4d619b84390b06 0x4d209ec3d50f29 0x8dc1b18361064a 0x4f407081cb0216)) (q (w 0x1c0408081f302b2 0xa1c046876f0b2e 0xbe4019876101d2 0x1f22052c77b014a) (w 0x42e22180fd07fe 0x18bc033825f1691 0x3942f687850232 0x1c645438691068e))) (q (q (w 0x1f242c1843301d2 0x2942cb844301ba 0xcc3b0808d0ede 0x13f44da807e826b) (w 0x42c0748119165e 0x8dc59d87c90b0e 0x165c06e8a9d026a 0x1d84046876f0886)) (q (w 0x136a074c0a50066 0x1641928b790532 0x3a406480e5081a 0x1f242c383eb0866) (w 0x2a7409a82371676 0x1dbc221859701ba 0x2940198761011a 0x111415c89fc814b)))) (q (q (q (w 0x2343b780a50f2e 0x1dbc08080330ec2 0xce0198761011a 0x12641b7892f09d5) (w 0x159a052cbbf0936 0x1ffc3a840dd92aa 0x2244543838681cb 0xe1c1a988b881d3)) (q (w 0x152c0cb84e4826b 0x11b41af871e827b 0x65e19c89a482a3 0x4d2052c65d0149) (w 0x21441f083df1122 0x1c8c0a885a4826b 0xaec13541518d1a 0xc8403b89488387))) (q (q (w 0x164c36a8435142e 0x154346872302a2 0x1a3439183d50202 0x2df41a48a8c846f) (w 0x10cc2c1811f0b42 0x164c36a8101086a 0x8de3958517046e 0x10d41f581510811)) (q (w 0x5461af871f0b26 0x86c01a803f0231 0x161c0a8832509b2 0x8dc0e18593086a) (w 0xdc41bd849682a3 0x54608081508387 0x1884263827b0e7d 0x1e6456b849b0932))))) (q (q (q (q (w 0x1c6c39387250e76 0x1c8c1f685a508da 0xbfc51e421b8d1a 0x1a412f821b046f) (w 0x1a3439181510e42 0x202c28085aa8497 0x1c9c12587030fbe 0x544390858f0b36)) (q (w 0x163c33d424b8e56 0x9ae125871f0e06 0x23fa143c57312f5 0x3cc03087250e76) (w 0x9ac28987ff0232 0x19c125871f0e56 0x1c92030c1510e42 0x166c3ef80610552))) (q (q (w 0x2d0c49e89de8497 0x1c8c11b824a84d7 0x166c3ef825f0d1a 0x2234381424b8e56) (w 0x1842c78af90e56 0x249c39d868d0e46 0x1860a887210496 0x1c9410d819b12fd)) (q (w 0x112c38f84450e42 0x1c8c12f823700c2 0x5520a8c72b0d1a 0x178c173821b818a) (w 0x133451e88490bd2 0x167c39585050e4a 0x1c0c3ef89331016 0x112c390871f02a2)))) (q (q (q (w 0x1c8c2e18727088a 0x1842cd85a50d1a 0x5461e284b080c3 0x2aaa030c58f00c1) (w 0x16e430042378c7e 0xa5e3ff81468497 0xa6617a853f1305 0x12ca154c0df13b9)) (q (w 0x12941eb42298452 0x136c0c3851e856f 0x260452d42ff89aa 0xd7631d86ae86a7) (w 0x15c415889d709cd 0x18321d0c57507d6 0x217446f440185fa 0x23b41c382470136))) (q (q (w 0x28dc04380ab092a 0x2194080885f109e 0x11c42fb82f90616 0x1adc5b385470a66) (w 0x16e457383d5163e 0x91e2cb825f0daa 0x10e4064833711a1 0x1edc3ec810108ae)) (q (w 0x2c7c25685470766 0x1c6c39383d5023a 0x11b42cb825f0002 0x18439682470e5e) (w 0x1c8c39582470c02 0x1c7c4f082bd00c2 0x184396870316d6 0x6640348740848f)))))) (q (q (q (q (q (w 0x66638d86410c12 0x10562e584150ba1 0x154212cc53704b1 0x199c350832b067a) (w 0x126c24c8b390cda 0x1a844f882c088e3 0x11de3f9866d0d8e 0x119c23b833901c9)) (q (w 0x8ac23884ad08c6 0x1c6c39385690ac6 0x3961ea8259080a 0x12c0358b73129d) (w 0xce40cb849b0656 0xec57282968097 0x23cc266832509b6 0xcac011806b0e76))) (q (q (w 0x119c33786670332 0x1c9c5b984ad08c6 0x1c6c38183d50096 0x2c7c11a82b28077) (w 0x263c5178253032a 0xcac210831b0846 0xec24c8b390cce 0x1c9c07285330096)) (q (w 0xf5438184050e36 0x14d420a84b28077 0xee1ea803b08de 0x1cac01d835f0e41) (w 0x215a01dc2470e46 0x12e030872d06be 0x12c39785150075 0x1843968703048e)))) (q (q (q (w 0xf2424d84ac8077 0x396391872b0097 0x1f404486db063d 0x56c24f86b7070e) (w 0x11b4258871f0ffe 0x1cac07283c908c6 0x215c39783a70076 0x1cb4391849b083e)) (q (w 0x2e5c5fc40e580c2 0x119c237866d019e 0x1c8c393871b0e56 0x1cb420f88570e5e) (w 0x5820cbc0e500c2 0x193c01d81b30f76 0x11bc0cb84a70cda 0x215c397872308ce))) (q (q (w 0x1c9c030872d083e 0x5020ccc71b01ca 0x20cc04388dd0c52 0x3cc0ad86010d6e) (w 0x11b43ff84630076 0x107c42b872f0e46 0x6640cb80610e5a 0xcfc19e86130046)) (q (w 0x1c6c233846f06de 0x1cbc5b9872701ca 0x184396841f10ae 0x8e3918197094e) (w 0xd6c1b0802906ed 0xdbc28780230856 0x215c397846708de 0x1c9c030872d083e))))) (q (q (q (q (w 0x12ac25380e50e36 0x8e3958723032e 0x28ba014c2fd145d 0x173c2e583051776) (w 0x7220cbc99112ca 0x65c07b80f50846 0x12cc39284990b2a 0xf543fd8317095a)) (q (w 0x6cc38d86011136 0x107c42b872f0076 0x39439180610e5a 0x2ba2011c72b0046) (w 0x1adc5a085e50c76 0x118c236872f11ca 0x1b5439583d5095a 0xd7c391871f0076))) (q (q (w 0xd72072c0230e42 0xbd446e8463117e 0x2cdc1ea885f095a 0xec36a85b90e56) (w 0x239435b80e50b2e 0x8c39081010e46 0x2d43fb89b081cb 0x1cbc23684ad0786)) (q (w 0x4044af864b01ca 0x1adc01d807d0daa 0x1c841af871f11ca 0x1cf2072c7230046) (w 0xc520cbc8bd12ae 0x1bc127861d039a 0xd6c1b088f50652 0xf5419b834900ba)))) (q (q (q (w 0x1abc083805d808e 0x3940d986d501a6 0x1cac391835f0e3e 0x1f4030872d1136) (w 0x8c390803b0d6e 0x10b408386ae80df 0x8c39086d507fe 0xd72083c03b00fa)) (q (w 0x464083843900ba 0x165c0d988ad00de 0x184396889b01ca 0x1c8c23284630e56) (w 0x8c390835f0e3e 0x17601d86b700fa 0x99441881fb0bed 0x17445f808110b2))) (q (q (w 0x16e40cb86b700fa 0x12cc231846d0e5e 0xec36a889b07aa 0x1c841af871f0b2e) (w 0x18439687230046 0x37c33e405d8e56 0xee431d83e30d5e 0x237405a80ad0156)) (q (w 0x1843008833010e 0x4044af864b00fa 0x56c35b80230e42 0xec36a805d0e46) (w 0x3962a1898280df 0x26424a820110b2 0x192c03e88f5070e 0x1b540ad86b712be)))))))) (q (q (q (q (q (q (q (w 0x1bc43281010076 0x1c8c02e80230e42 0x2b4043885e80df 0x192c037809b03e6) (w 0x1adc03e810112be 0xec39186d502b6 0x8e02e80230e42 0x110c38f80430e41)) (q (w 0x8c030872d0892 0x1cb447388568077 0x268a02ec02300c2 0xd8c033833305ce) (w 0x1c7c20e83251136 0x1cb401187210086 0x1ffc05583c300c2 0x1cb401187210086))) (q (q (w 0x121c25f406f80c2 0x1c84021871f0157 0x1bc030872d0046 0x1c84021871f0892) (w 0x1be01180610e5a 0x41e011803b1299 0x41415e807b10e5 0x12ec0cbc82d0202)) (q (w 0x1bc01186d5020e 0x4d4011419980c2 0x136a09ac06f0b2e 0xe4c42f87030302) (w 0x1ec41c38b370336 0xed454e85830b0e 0x82c0808a0d066e 0x1adc13185690a66)))) (q (q (q (w 0x8c36a803b026a 0x1c941e1806f0b2e 0x1cb439581990a62 0xdec342413580c2) (w 0x1ebc2a288848333 0xaf413381cf03ae 0x23bc09080b5077a 0x1abc03b80df0102)) (q (w 0x122c23d80e9070e 0x18401d810b097e 0x170c03785970046 0x110c25f41c9826a) (w 0x4d6011806f026a 0x37c10581010d61 0x226c07483d90d5e 0x8c01d810b0916))) (q (q (w 0x1cb4395806f0b2e 0x4d40e486b700c2 0x17ec2e9805c81d3 0x1b54074872f06fa) (w 0x147a02ec06f0046 0x211c08d811903b6 0xe1c19280c9068e 0x118c24584090816)) (q (w 0x10cc03088230e3e 0x161c1f58597153a 0x174079803b0f92 0x1c0a074c02300de) (w 0x135426d811f03a6 0x2cec1c9806700da 0x21441c383610d6e 0x3a425f88db0786))))) (q (q (q (q (w 0x10cc54e8587066e 0x41c2fd803b0f92 0x1bc02e80f30b2e 0x184396889b0046) (w 0xee08081188047 0x26ea02ec1ad0dc5 0x1f3a030c4790912 0x1f415e406f8b2a)) (q (w 0x2922074c1190236 0x189c068896f05fa 0xac0bc86450c82 0x4d65268bf0820f) (w 0x25020e4c47f11f9 0x248c2b341cf90e2 0x9ec48341d386b6 0x76e07d86a683af))) (q (q (w 0x7ee3b7808d0ec1 0x8ae01280310eb9 0x1f0c158822d134d 0x165c54e422d84e6) (w 0xa5e37b8000848f 0xb9e4dd8043155d 0xc563b280430ead 0x1d8a18dca050ec9)) (q (w 0x5ac26b431f95de 0x64428b84cd0f82 0x135c10f8b8082d7 0x63c55e433f8f52) (w 0x211c2a2833509ae 0x7c40d5887f06e2 0x133441c84f909ee 0x60e28b81828357)))) (q (q (q (w 0x140c1ab8333105d 0x22ba1abc517099a 0xb84550435d9262 0xdde198801486bf) (w 0x2bfa1bec09f0ef5 0xc43b14387802a 0xf2624685e0877b 0x10e2204c2e30cb9)) (q (w 0x1254557440b868e 0xfa43f944158902 0xc4375808c87d3 0x108e22e813e8843) (w 0xc82215c2bb133d 0x10b608c82a900e2 0x17da232c4991705 0x11c62c885531522))) (q (q (w 0x60a23bc1db0235 0x60e28d84cd1092 0x17a42f1881b0435 0xa142668a3d1092) (w 0x17f43aa85c3088a 0x164415d88f10f46 0x129615d89270a36 0x8c2e182bb0305)) (q (w 0x146c2c888f1094a 0x50c52b8760894b 0x8f43bb4143894a 0x3fc07d8112894b) (w 0x17a42f180c502aa 0x1334424804d0306 0x50c202851b0b22 0x12942e187a30576)))))) (q (q (q (q (q (w 0xc411e8762818b 0x3160a180c506fa 0x11b4170835d11c1 0x8f60a1851b0227) (w 0x170c15d84050305 0x31411e80230286 0x60e027800c818b 0x10140628a5703f5)) (q (w 0x17e412440c58286 0x8f622089f48287 0x9cc15781830559 0x31621580c48307) (w 0x2aa1aec3bd0ea9 0xbf42eb43bd87be 0xabc0eb82b28857 0x5bc16241d7800a))) (q (q (w 0x154c2f9416f889a 0x12962268a78858b 0xe7c5de873d0d81 0x9ac4ce85471052) (w 0x145c0d5826d070e 0x1d540188591099a 0x1c343bb85130ec6 0x1f3c06184450896)) (q (w 0x31425282f90b22 0x2dd45bb886c8357 0x1644266899d070f 0x11142cf839f88e2) (w 0x11c606281ab05f2 0x2b4407f80e30435 0x17d210dc26b133a 0x4140ac800f0552)))) (q (q (q (w 0x1342f1821b0202 0xa14266851704da 0x205c011421b8b22 0xbe40d584710436) (w 0x86a0d5c013018a 0x8c061804d0bd2 0x201210dc9270572 0x1f0426b899d073a)) (q (w 0x5c4266851704da 0x1d8c01885910516 0xe7a135c2730eaa 0x19cc28b804d0bd2) (w 0x137c13580230572 0x18e4359815c809b 0x6543be865b0652 0xb8c002896f055a))) (q (q (w 0x9c412f830f05b6 0x8c0708a750eee 0xdf402682d705c2 0x112c3b187550062) (w 0x6ac009821b088a 0x136062870d0ee6 0x1320d5c2e107a1 0x7d4141404d894a)) (q (w 0x232c2a08b6e8437 0x28e43e08847133a 0x1644266851704da 0x9b61fc87d684d7) (w 0x5ac10dc21b05d5 0x16443e083350da6 0x28f428b84cd018a 0x8a175c017009a))))) (q (q (q (q (w 0xe7e0b8818b171e 0x64415c88f915fd 0x3142c882eb073e 0xbae28b84cd0b86) (w 0x100c2aa8b0b0bcd 0x64415c890b11f2 0x133400980c50b22 0xdd40268a3d0a2e)) (q (w 0x29142f583868323 0x62c14189d30806 0x13340c881f50a82 0x5c0268a3d0a2e) (w 0x1f020c8c37506e2 0x282c175819111a6 0x145c26680c50b22 0x28f45c4804d147a))) (q (q (w 0x3142c884cd0a2e 0x282c1a84191809a 0x284c23b42eb8b22 0x4c0824351943a) (w 0xe1e0c8844506eb 0x1f021cfcaeb0321 0x10cc1a383771332 0x6440808379088a)) (q (w 0xe1c01182e104e6 0x2e144584191873e 0x30c10c8547101e 0x111428b8a3d124e) (w 0x86a061c191009a 0xbac0b5832d002e 0x8640fd835704d6 0x64406285911196)))) (q (q (q (w 0x13451e8517099a 0x23ec3c88b26809b 0x16e42fc88090572 0x112c17581fb001e) (w 0x3142668517009a 0x55a026c0c30322 0x16ea061c0990602 0x49406182d505d2)) (q (w 0x21c16a40c581b2 0x2f7a06cc0c3027e 0x10442694015802a 0x6c270416b8b16) (w 0x122c566847b0323 0x7e00f81908437 0xf920c8c69f0865 0x3c3d581410102))) (q (q (w 0x646461819084d7 0x197a175c553107d 0x6c00a42c18582 0x89c1188b1e86af) (w 0x120424a801e844f 0xe7e16c82c6870f 0x100e17286610b99 0x15942b483891511)) (q (w 0x2624380088823 0x1002238c19b0b8d 0x18f45c8840185f6 0xa2c146802b02f2) (w 0x98c101827305c2 0xda438a86b510be 0x13140b7812307be 0xc41be86d10e22))))))) (q (q (q (q (q (q (w 0x17f4226891f0946 0x1f7c070862c82df 0x11342cd816f0046 0x134387833d07da) (w 0x11de29a832a82df 0x278a252c3331049 0xffc34a44c79336 0x2b402c802089a7)) (q (w 0x1662ce808711be 0x138638480010e15 0x139633488d90d29 0x1fe2275c2bd0241) (w 0x1a5227ec737090e 0x8a281c0fd0666 0x17f40f240ef81de 0x288407e8a1883cb))) (q (q (w 0x1a5228bc11b0242 0x15408f451b924a 0x1f2c1ff81010a36 0x238406482068a37) (w 0x10cc28d87df05c2 0xdc4026859b0202 0x1c64222870908da 0xdc40268b52840f)) (q (w 0x126c0a84207840e 0x1244196841c82a3 0x146e22580e306e3 0x148409d8b390f31) (w 0x13438787110e0a 0xb8447083ed070a 0x1c64103870b08da 0x29ea295c51b0e12)))) (q (q (q (w 0xb5404c80af0726 0x22436880770f42 0x14b406286948a5b 0x1f7c296c8350da2) (w 0x56c35a852b0046 0x148409d452b8b36 0x23841f688871672 0x1c3c388870505c2)) (q (w 0x1fea298c46d009a 0x14b435a457188da 0x8c2cd87df0ae2 0x14ac38c83850a62) (w 0x81c385851b0e12 0x14b6210870a8a57 0x2382298c0e10045 0x384011857185c2))) (q (q (w 0x14ac064852c81c3 0x81e103851b0e12 0x32438c846d01c1 0x384071870881c3) (w 0x146e29a85d081c3 0x111450b842d0869 0x1b440ad86b50202 0x1fec35a452b8b26)) (q (w 0x285c543869513ba 0x11b41bc81010246 0x111410380e10e32 0xdec49f43798e12) (w 0x7b4545850286f7 0x7b607083790706 0x185213fc27f0045 0x4821bcc1251412))))) (q (q (q (q (w 0x1f7c2258a2100ba 0x176011859b0da2 0x11b438484631755 0x112c026870f067a) (w 0x13438a8be707aa 0x220a1c1c46d0e12 0xe0c385450385f2 0xe0e38c80e103da)) (q (w 0x261401e89090159 0x107427282850d2a 0x112c5f2805d0c76 0x176070815b0d6a) (w 0x84c0a98a1b0159 0x3b209cc0870272 0x1a5403b80ad12b2 0x21c09c813f024a))) (q (q (w 0x26c02e8be503e2 0x56c35a80e10896 0x80443e88c480bb 0x163c02e885f13f2) (w 0x26c1c186d105c2 0x1760ad86b50e32 0x1f7c08d8a131411 0x166c225805d0046)) (q (w 0x1760ad86b501c2 0x21c54c83b511d9 0x564180885f035e 0x1b4434a8a0900e2) (w 0x56c35a809b009a 0x2b5c1928a7a8273 0x22fc05682130dda 0x18ec09c80770102)))) (q (q (q (w 0x26c02e87090386 0x3840f6870b0946 0x1760ad86b50706 0x4e60ab823b0159) (w 0x804165858f0825 0x2b620abc04d0da2 0x55c10b8045064a 0x20409f81390132)) (q (w 0x4a435a86d100ee 0x87c59f41398e16 0x162442f8087027e 0x1a541bc80c7109a) (w 0x54c10e809508b6 0x1c2409c8a090396 0x4a40ad86b50da2 0x112c13640c78246))) (q (q (w 0x1c6402e8123018e 0x227c0f680e1040e 0x25434a405d8706 0x84c10f88df010a) (w 0x11ac092812705ee 0x2243688141028e 0x1e3c0128758810b 0x21541028994818f)) (q (w 0x38616f82090622 0x291a09cc3e1143d 0x1144406413f891a 0x1b8409f81390252) (w 0xbbc011413f891a 0x6260c4802282af 0xa0a0bec17d0045 0xae401141ed850a)))))) (q (q (q (q (q (w 0x85e14e8022840f 0x8a10fc2a10045 0xa7c01142838f42 0xa7e1518022853b) (w 0x8a150c2a50045 0x35401140eb81d6 0xa8e15a802281ab 0x8a149c2930045)) (q (w 0x614011427d84fa 0x62e0c58022830b 0xaf20c7c18f0045 0xbcc01142a5850a) (w 0xae635d8022856b 0x8a15ec2e90045 0x212c01142cb89e2 0xbbe40f802285d3))) (q (q (w 0x8a179c9430045 0x25ac01142f7928e 0xe0e371802286f3 0x8a209c8150045) (w 0x2954011445b94be 0xb46168802289cb 0x8a278c28515c5 0x2c1c01143e787ce)) (q (w 0x15d650980228a5b 0x8a16ac2d50045 0x284401145918c46 0x168648180228b3f) (w 0x8a2d2c7f50045 0xa142ea45a78b4e 0x123e24780228b5b 0x8a2dac2850dd9)))) (q (q (q (w 0xa1450745bb935a 0x174e4da80228b8f 0x1eb22eac9c10045 0xbc401145dd850a) (w 0x1786142867c85e3 0x8a2f1c9c70045 0xa1451545e591aa 0x4b609680228bcf)) (q (w 0x8a019c0330045 0x281c01145e993aa 0x6b60d680228bd7 0x65a191c3230045) (w 0x1f340114197850a 0x3a614280e88beb 0x8a1a8c3510045 0x36401140c5818a))) (q (q (w 0x5ae0b5802281b3 0x8a275c28509d5 0xa14042402383ca 0x1d7c0268756810b) (w 0xa16221837a83cb 0x9de06682770521 0xa46287859b04c1 0xd860de892106c1)) (q (w 0x7a1bdc0df1315 0x19c223fc47f0922 0x92c2f946139726 0x1d92125c5950bee) (w 0x163230ac1e50062 0xb5230ec5c104fa 0xda311c2bd112e 0xb6c20440378892))))) (q (q (q (q (w 0x36406182bc8813 0x1df4450860e8187 0x14dc5a68a6081b3 0x146e237851a8c53) (w 0x46a181c2f90605 0xc4046462d85a2 0x18e61fe8460811b 0x65e221804d032d)) (q (w 0x127231fc57f043d 0xdca24ec6590d02 0x34e08d811f01a6 0x1daa322c1010871) (w 0x192e28a859b04c2 0x193e17084930edd 0x1343b2825d16b9 0x1afc286870b00ce))) (q (q (w 0x1d9403d83730e16 0x16aa008c011009a 0xfc020851d144e 0xaec09082bb089a) (w 0xf243b74041889a 0x1bca1e4c2d705c2 0x81c090465f84e6 0x66c32f4661889a)) (q (w 0x1c2c226804d0eca 0x4406f86610082 0xdb410d84c08023 0x445a582f91032) (w 0x2044103804d0eca 0x1db42fe844d0e16 0x802008c76d0f66 0x694109823b17da)))) (q (q (q (w 0x78c02f805b05e6 0xdfc22f82b903ce 0x1b9428e83e7030a 0x1db415d85c3009a) (w 0x1db433d87528083 0xae62368a508477 0x216c117c401045d 0x14dc179c0cd0306)) (q (w 0x6cc3b385710572 0x8ec236804105c2 0x443b1876d0b1e 0x231442c40418ed6) (w 0x16e42ec85db070e 0x1dbc268876c8477 0x98c58f40418082 0x4453e876286db))) (q (q (w 0x104385876b04be 0x151c3bf88ce88bf 0x1c2c026876508be 0x1db42fc858f0082) (w 0x16c45448a7c88bf 0x14d44c885cf09a3 0x2bec23682b90a6e 0xb8400887630e6a)) (q (w 0x1343b2845f0ede 0x1c2c3b5825f0eda 0xe3c26845d98082 0x2b7c52889910b9e) (w 0x1343b287351582 0x1dbc236825f05c2 0x1c2c008876308be 0x1dac139876d0082))))))))) (q (q (q (q (q (q (q (q (w 0x66c37c888a8023 0x443a980e310b6 0x117c3b782e10bb2 0x9cc3b6804d0eca) (w 0x46020870b0ed6 0x117e38582710e7d 0x1dac28380671111 0x1343b2870b0336)) (q (w 0xbba268c76d0082 0x45c079881908be 0x1343b2853109a2 0x44020876d040e) (w 0x8c411a883c8023 0x2b7c2d981f68083 0x1042b341f78b9e 0x712020c51104a6))) (q (q (w 0x1dc07641c584fe 0x14c422d42ef831e 0x13460c7881888b7 0x1aa441a8a6b0d7d) (w 0xa740b8818f04fe 0x4428a82d70542 0x116c385429d8a62 0x1daa14ec2d7053a)) (q (w 0x238c296445b84c6 0x116c0ee86bf0326 0x9c41f3837f049e 0x116e0c28531043e) (w 0x7742fa823f0bed 0xc2c15882f90326 0xf9c1bf829d01e6 0x87c138863f0bd2)))) (q (q (q (w 0x45c22d81850a62 0xa761f3837f0a62 0x229a1bfc00f1031 0x9f437282f902ae) (w 0xac40c9845f0eca 0xa8407982af04e2 0x9c417b863f0bd2 0xa741bf8323043e)) (q (w 0x14c441a437f89a2 0x6fc12f876a87cf 0x9fc28a821f02e2 0x1c2c08b806706e6) (w 0x6fe008837f053a 0x6fe0df83e70645 0x440df864b0d7d 0x1120dfc29d0e16))) (q (q (w 0x8860c684db0442 0xa7617084870ef5 0xc7a05fc253017d 0xfe41ab4253890a) (w 0x157448e432387f6 0x10921abc5d10b9e 0x126c2a4834309e6 0xdfe52786228687)) (q (w 0x3ba1f3c08d1139 0x154597811f054a 0x10ec2cd810109fa 0x74c02f838287f3) (w 0x13344d184eb0b2a 0x245c033870f17c6 0xc9425f83c3125a 0x1c545d880e302da))))) (q (q (q (q (w 0x1b441de86b5090e 0x68c1fc870b0b36 0xe4c191841680bf 0x17c24180e3083a) (w 0x17c24184be8347 0xb5202fc4490346 0x62c14f41a38316 0xa7c0c988ba83a7)) (q (w 0xed417c82111532 0x1c447687e5015a 0x84604d86951412 0x84403b818901d9) (w 0xb5407780c5010e 0x2920c4c6d1057a 0x27940ad82fd05f6 0x188c0c4847e814b))) (q (q (w 0xb5410180a50d6a 0x3bc38286d10e22 0x1c5402f870d07ce 0x1c3c37b875a814b) (w 0x17cc07985470aaa 0x18040528301149e 0x29602f80250b36 0x20cc17c8aa711bd)) (q (w 0x26c4778a090fca 0x228c0838b8e8313 0x6241b482f91786 0xf9c1708711003e) (w 0x1a520c4c6b50e2a 0x52c1528a37106a 0x1dc2f04323824a 0x59c34a43b58112)))) (q (q (q (w 0x84c0928085076a 0x51c0a085b509e2 0x1ad40c484910112 0x127c07180a5080a) (w 0x9402f859b0c02 0x214131835e810b 0x17c38683e70e2a 0x298c385405f814a)) (q (w 0x12444f6405f80be 0x17c4038716810b 0x5062c78142814b 0x294386805d0926) (w 0x17e02f87170da2 0x1592052c96f0f71 0xb7c12d828b041a 0x59e16c82748287))) (q (q (w 0x62659b829910bd 0x12b423687190b72 0x1c54368810107aa 0x137c14b870b0b2e) (w 0x172106c05f0e12 0x1b4410687170282 0x17ec2cb8248841b 0x96e02f86d11392)) (q (w 0x12d453f84470245 0x165c2208199097a 0x9d622184c08333 0x161c43480210861) (w 0x110c25f851f104e 0x18944db42978b2e 0x19b44bb42998fe6 0x9d42fe829686bf)))))) (q (q (q (q (q (w 0x9d626f820d0e1a 0x12fc14288eb0381 0x165c26f82750886 0x1c5a0e0c20d0e1a) (w 0x17c384804302de 0x70451a870a841b 0x18e20e0c05f0e12 0x3ac0a342758b7e)) (q (w 0x40412342858102 0x1b4408284bf12ce 0x1c3418984e10886 0x13438b87150d12) (w 0x17c38481c10e1e 0xff42e98014852f 0x4140cb834d068e 0x1b44085820b141a))) (q (q (w 0x13842218599099a 0x14cc02f804d0e2e 0x1ad45d883d90ad2 0x1a243868313052e) (w 0x704387804d0e2a 0xbca00ac05f0e12 0x213c451885b1166 0x96c386887907aa)) (q (w 0xc4c00087110b72 0x1c6402f87090e2a 0x1c3c0268717002a 0x2fd434a42978382) (w 0x260c45f846b0a7a 0xad4298837910ca 0x133436888e50d6a 0x17c18984e10b32)))) (q (q (q (w 0x704387804d0e2e 0x1c320e0c0150e32 0x1c6414b81c104b6 0x210c5604015802a) (w 0x12cc2b183090a66 0x1c5418983d5163e 0x1c64236804d099a 0x7062a3805f0e12)) (q (w 0x22a214bc9af0b95 0x135419287150626 0x20e412082970a66 0x70427b84f9066e) (w 0x11b40268599099a 0x70602f87090e32 0x14cc4c185ad05d1 0x1c5418983d50ac6))) (q (q (w 0x1b442a385550492 0x7040268599099a 0x92c12088388383 0x70426684f9009a) (w 0x158a0e0c5990946 0x171c26b4297878e 0x110c08280df0bce 0x70438684cd0da2)) (q (w 0x96c38c43bd8b86 0xef60e0870d077a 0x136425f832514d9 0x6440828337031e) (w 0x1c341de83130886 0x166426686d10382 0x259c25f4191809a 0x1b4422181051172))))) (q (q (q (q (w 0x40c54c41c18b32 0xffc34a8071077b 0x174c2ea82010c3a 0x14cc36883e30726) (w 0x10bc4e8869487cf 0x62c100861d07fe 0xf542b1853309b6 0x1cf435a81c10e1a)) (q (w 0x13bc2aa87150a8e 0x13342cc850109da 0xfe60c886d1020a 0xfe419286d703c1) (w 0x1c3458f824f07aa 0x13b439e86b50382 0x17c0c885010e2a 0x10f405a41e18a8e))) (q (q (w 0x7840c7807709b6 0x2c7c1f38533049e 0x70438683d50ac6 0x17c2a3873d0d6a) (w 0x13bc2aa85530e2a 0x16640c8850109da 0x14c431141e1899a 0x1b44251824b0602)) (q (w 0x1dc01d43e7809a 0x1c34221810501d6 0x92a1f3c6d107ce 0x13425189e505f2) (w 0xd1c2e983e487f3 0x110c1058105097e 0x15a429983f90e1a 0xf9c35a8bb107b2)))) (q (q (q (w 0x1c5426686d103c2 0x1c320f0c1910a02 0x1cf42a383f9105a 0x145a1f3c7150da2) (w 0x704221834d1466 0x41406f85168383 0xecc12641058da2 0x231c29980cf0ac6)) (q (w 0x160c1f585df109e 0xb5c17084390e32 0x28cc22b88a3069a 0x1c1438880c90212) (w 0xf5402f87090b32 0x1c408181168213 0x28dc269843887f3 0xfe408081170cea))) (q (q (w 0xf542cc81050212 0x1ad40e0870d0e2a 0x540f082a507ce 0x41602681910a02) (w 0x732084c3f11769 0x44a0c8c3ab178a 0x1c2402e87190a3e 0x14c41bf41c180be)) (q (w 0x1ad40e086010202 0x1c6402e846d0ff6 0x1c2425181050da2 0x4040c441c180be) (w 0x7040c4c5b90b2e 0x13520e0c6d1020a 0x1c642e585330a3e 0x166c0e0870d04b6))))))) (q (q (q (q (q (q (w 0x147c30c41e1820a 0x13242cd83ab0e2a 0xc941d783b309c6 0x1c3c284801517a2) (w 0x17f40cc437f820a 0x6660e0870d020a 0x2ec565810b12d9 0x1374264818f0aee)) (q (w 0xc94194853303c2 0x115c4df8b991262 0x12741f7845308b2 0xdfc38a851f023a) (w 0x96c38c81990e2e 0x107c08281c10e1a 0x17c38487050e22 0x2a427040bb802a))) (q (q (w 0x181c55b40a980be 0x13542998aa916a2 0x2a438784cd0b2a 0x10840898325005a) (w 0x1404386846d15b2 0x5438284e10086 0x1c2405d870b011a 0x5bc384401580be)) (q (w 0x5438b805d0e1a 0x2ec385805f1392 0xc940c784dc802b 0x28bc14c89bf05c2) (w 0x1d242a585330a6e 0x1c4435a8bb10e7a 0x5423189910e0a 0x2a602f8709023a)))) (q (q (q (w 0x279c15e818f053d 0x145c2ce809d054a 0x1c3c28f80a911de 0xe9c24687190da2) (w 0x2a1c08586951466 0xc4c38a87170972 0x11ec09185a90bfa 0x1c2c22180150916)) (q (w 0x90c1e0409d841a 0x24ec2a984ff039e 0x12e404e84cd068e 0x2a1c2cb85a90bfa) (w 0x48c106870b0886 0x27600a848b08f6 0x13e41e804f0f85 0x15c41398adf05e5))) (q (q (w 0x9540e640a985c2 0x1a6c1e28539095a 0x18f4323860d0caa 0x231c528850102f2) (w 0x16c42d981130592 0x33417089c30ada 0x15bc56f40bb8ae2 0x2ee17089c30176)) (q (w 0x17c38487050e22 0x274386801508c6 0x440c8832820b 0x1404300818f0316) (w 0xc9429984d509b6 0x17438b8ac10ba2 0x170c38684630e12 0x133402f809d002a))))) (q (q (q (q (w 0x62c419416f820a 0x15a4080853309b6 0xf5427084b30612 0x1c5c38a83130c02) (w 0x170c386846300ba 0x133402f809d002a 0x108a0ccc16f020a 0x6640e0c43d0736)) (q (w 0x414298816f05ae 0x17c04e80150b86 0x1c5c2cb84e0820b 0x27438685c300ba) (w 0x200c48a416f80be 0x180428f8a7f0b02 0x70c08286f702de 0x17438b805f002a))) (q (q (w 0x17604e870d0b86 0x23bc2c589cf0c89 0xb5409b821105e2 0x26c1bc88c50186) (w 0x12cc0ad85310d6a 0x165c2dc84630da2 0x120424a8123056a 0x1c24046870b002a)) (q (w 0x1c6438a83d500be 0x41604e870d00ba 0x54c099852b0645 0x1ad404d810102b2) (w 0xf5423187fb0966 0x120424a81230e2a 0x2743868015020a 0x174046870b0e32)))) (q (q (q (w 0x20f200ac05f0e12 0xa7a02ec4ff0326 0xf540ff405f90de 0x4161b484c2813b) (w 0x48e38e804d04a1 0x196a09bc3b71295 0x1a4a06cc00501b2 0x5843e1864905fa)) (q (w 0x1e13980070172 0x1a6415583f512a1 0x21d43f54161800a 0xbec06c416f9612) (w 0x9843ae419985fa 0xc409f41c38062 0x70c35e413f804a 0x1454012859b027e))) (q (q (w 0xcf45bd413f8062 0xc2c16b816e8387 0x20ca0b7c0310606 0x3cc2fd87e70a7e) (w 0xc2c0e7c68305ae 0x17ca0f0c16f0636 0xbe427a85470bf6 0xc6c19e81e103ff)) (q (w 0x143c115416f82de 0x2c2443a8be883c3 0xc401285b90af6 0x1413987b8841b) (w 0x2cc04a82d08423 0x1af42c88a770272 0x844151875d04c6 0x1e9c34180f30af6)))))) (q (q (q (q (q (w 0x93c012820d0636 0x5bc183896f0612 0xc409f801503c2 0x17ec106413f8bf6) (w 0x7fc0e7830c82df 0x4fc0b7831b067a 0x38c4f4413f83c2 0x18ec3a6416f883e)) (q (w 0x160c5328782839f 0x54139841b0e7e 0x22fc14482b50666 0x27a437e849308d6) (w 0x1f44079816f083e 0x1e4039874c82df 0x93c12f80ad002a 0x4040b7876c83c3))) (q (q (w 0x4ec02984e282df 0x238432b856b0eea 0x14e17089910b9e 0x1343cb846d03c9) (w 0x7040a341ff89be 0x1af401886be841b 0x6160c280148423 0x1da2115c59b0021)) (q (w 0x79c00a424387b2 0x35413f821e83cf 0x87e1ea8bf281ab 0x94607e81030e99) (w 0x1e4a12dcb2f0021 0xe5424b427f9102 0x21c3118129177a 0x1c44198a4f0186)))) (q (q (q (w 0x180413f815b0d96 0x40c00985c308da 0xa7a13fc7790ebe 0x21c2c5895b12b2) (w 0x231442f843900ca 0x25438e81590692 0x5a4432852d00e2 0x40c009815b0d96)) (q (w 0x562032c5b90b2e 0x14b404a8015103a 0x56404980a68513 0x5403689e505f2) (w 0xa6a049c26307aa 0xa2436580930546 0xcc03287930206 0x110c3bc843f04fe))) (q (q (w 0x232032c01104b6 0x1f444bc409395b2 0xd435340a78e9a 0x2081ca210242) (w 0x1d400a425b8a22 0x111407e8a1680eb 0x9fe2868a2881fb 0x5201bc0e3006d)) (q (w 0x78c00a42898a3a 0x15dc56289ca83c7 0x25d40b186a3036a 0x9cc0af86570cba) (w 0x2545aa416382ea 0xa660158ba0836b 0x1e0a14dc7c3009e 0x112164c5050a1e))))) (q (q (q (q (w 0x10c35e42d18726 0x3c2179c6bf0d96 0xaca078c183009e 0x124c20a430386a6) (w 0xc4e2cb86448613 0x1852063c08d018d 0x165417543238636 0x8e226802285d7)) (q (w 0x2a32194c07706f5 0x141c09e4353809a 0xdee29285d6827b 0x2fa1bfc5230c85) (w 0x13437840bf8a0e 0xe6e292842a8727 0x92a00ec01d0189 0x148c31440c5809a))) (q (q (w 0x1462ca80508497 0x57a11dc0130475 0xaec00a415f82ea 0x99e133801482eb) (w 0x520bfc17f0029 0x146400a417d82fa 0x99613280148577 0x520e3c1c70029)) (q (w 0x1ec00a407d80fa 0x1e603c801480f7 0x52039c0730029 0x69c00a41a5834a) (w 0x6a60d48014834f 0x520c0c1810029 0x75400a4187830e 0xa8e151801483ab)))) (q (q (q (w 0x520efc1df0029 0x6cc0d7401583ba 0x7760d98870835f 0x1fa1d7c1b30a3d) (w 0x6cc152407f8366 0xa960c284d88367 0x11141e0c1750b55 0x2f45c343c58b26)) (q (w 0x90612081dc817b 0x12cc1d582cd0451 0x1e405a4229895e 0x3121d5c08304ce) (w 0xb521f3c3010aaa 0x3ac14185e9118a 0x18f4001817881d7 0xb7c308860d01f2))) (q (q (w 0xa3414785b705b2 0xab40c182af0342 0x1674322400384e6 0x165c59b81590b06) (w 0x152414b40f98202 0xa0e1d18bee8343 0x2f02147c2bb09f5 0x6042de429785be)) (q (w 0x76a1d1c53d10ce 0x40441941db81fe 0x4ae095828087e3 0x47c02a89250d4d) (w 0x1dfc07c42818202 0x3f4140820707eb 0xa063bc804d0ee2 0x17b21e2c2890789)))))))) (q (q (q (q (q (q (w 0x163c08083530d22 0x124c267864c86a7 0x866071837d0432 0x1fa1afc53506bd) (w 0xd445108121035a 0x63436c41ad81c6 0x63c022418d8666 0x20ec4c942838506)) (q (w 0x24644bd85470ae6 0x163c1e043518336 0xccc165437d8512 0x13340c388d68597) (w 0x1d409743c18576 0x4821fcc11b023e 0x3fc551812f00f6 0x78a1fcc17507f2))) (q (q (w 0x61c10ac1e7042a 0x43414480ff1546 0x3fe1fc8175009a 0x135c152839d15fd) (w 0x7d42c481ed0512 0x19444524017802e 0x79c1098217021b 0x1d400b81750512)) (q (w 0x107c1ae804d0362 0xfe42258755011a 0x1b0200bc1f101fe 0xcf4033807d0f7a) (w 0x6c602687710a0a 0x6c40f3c28903c5 0x5e0ba80170eee 0x85a086c10d0119)))) (q (q (q (w 0x16c100827d17da 0x354356405b834a 0x1ddc0d8810d00b6 0x1d540ba86e910be) (w 0x5c07f83f90896 0x3fe0ba81e680b7 0x1ab4092885f1025 0xfe437480ff00ea)) (q (w 0x1a9a00bc05b002e 0x56409281271626 0x2e3c046405b82aa 0x4361c488aa81ff) (w 0x112c3aa80ff0309 0x5c07fc17107f2 0x3fc1448214802f 0x13400b800f00f6))) (q (q (w 0x81c0d6401782ea 0x216a07fc44b002e 0x49e17088a50532 0x3dc093844b0431) (w 0x101407f82730e7e 0x3fe00b804d0ee2 0x66c273856b0c35 0xcf428682ad0d32)) (q (w 0x1cfc07a808d0336 0x6b603581bc824f 0x97c0d68287024d 0x1ddc286833d0336) (w 0x1dcc39c80ff0eaa 0x5e0268771002e 0xa7a07fc531022d 0xa8c0ca82ad04e2))))) (q (q (q (q (w 0x1ba417e81a30542 0x1ba429882bd044a 0x13c0524127844a 0xbf413983d1014b) (w 0x1ce409382e10347 0x1de420f831f0ef6 0xb41194127802e 0x354353402d805e)) (q (w 0xbe03a807b03aa 0x2eb20b0c2a702c1 0x6b612b89b903de 0x1fc4093877310a5) (w 0x144413082e110f6 0x1de418f877b0eee 0x19ac17d841f002e 0x1ddc20f831f0ef6))) (q (q (w 0x1dea0d8c0170ef2 0x1de420f831f171e 0x100405241d5802e 0x229401581790c7a) (w 0x1dcc39c820504e6 0x107c18f877b05c2 0x6c40ea80170ef2 0x2045518832814b)) (q (w 0x14dc2da87490d82 0x7dc231822f0406 0x9cc45280c90056 0xb8430081270ee6) (w 0x1ddc5c881b103aa 0x1de418f877b014a 0xa82052c41f002e 0x5e60c282a302ae)))) (q (q (q (w 0x91400a802f03bd 0x217c10085ef047e 0x17a417b861d02f2 0x61415185eb0c7e) (w 0x1de418f86010dd2 0x2942988017083e 0x6c608a80ae82f3 0x107c18f86011065)) (q (w 0x2a8a0eac0170ef2 0x98436081d505de 0x1444052825b0eaa 0x5c3bc81790eee) (w 0x15fc2c285f083ab 0xc3c16b82f9053e 0x214a0efc25f10f6 0x258c18541e785b6))) (q (q (w 0x1dcc2bf858503ce 0x77c101825f024e 0x144413081d50316 0x1804052853102f2) (w 0x107c18f877b0eee 0xa7a00bc0170ef2 0x7c40c58017057a 0x1ba4052853103aa)) (q (w 0x29603989ee802f 0x7a093c19b0e65 0x2d220bcc48908f2 0x9220eac06d04ba) (w 0x4c2cb82eb02f2 0x8040c088b682f3 0x17cc2e0801f0aaa 0x133400985f100de)))))) (q (q (q (q (w 0x14fc0c084d680df 0x7b603d86a683bf 0x6142d041f580ea 0x2ea10bc2a30427) (w 0x5c3b140bb88da 0x101c0b389fa8433 0x27cc2a481a10322 0x21e42598453049a)) (q (w 0x27dc318800507aa 0xc14001416784e6 0xa0c8c27313ee 0x27dc112c0f905f2) (w 0x91620f8273047f 0x20f4027839f0619 0x33c07c82f9052e 0x107c139823f0f02))) (q (q (w 0xa11fcac70472 0xb1a12bc27313ee 0xb6412b8781044e 0x13c0c182031146) (w 0x2cdc17c885f107a 0x165c20f80130202 0x89e2dc8ac70472 0xc3412bc2f9166d)) (q (w 0x11d41b284a084fb 0x9f45c9867f0d16 0x107c43c84b308a6 0xf542dc85c30b2e) (w 0x2b2213ec1010eba 0x168c54c83091566 0x20f404380590326 0x217c03e826705ea)))) (q (q (q (w 0x56c59b86bd05f2 0x1d5c4fb810104fa 0x165c1398013044e 0x1662dc8ac70472) (w 0x60a113c02b045d 0x3e4451827d85f2 0x8e420f87850322 0x2a211fc23f158e)) (q (w 0x8e420f823f08da 0xbe407c40a9958e 0x2e3c452829b047f 0x16602c80a90ec2) (w 0x9c1f7809d06c5 0xb4119840f081a 0x912016c005019a 0x1643aa87710ee6))) (w 0xb3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,262474421341578515714649997352),(2,67),(3,32040297594293682069217299),(4,123709555384467),(5,16913375373),(6,3173222820734786772998),(8,14362280022),(9,163),(10,6789194543930004275240),(11,15033172055),(12,50583239565331),(13,119860593524871),(14,9866190900),(15,14631420108),(16,126457864577158),(17,136905708281908),(18,139102516093015),(20,309519165997544756919495286842),(22,37480869849652903585161221),(23,1049439877441421352),(24,16979255381),(25,16912449588),(27,123709353820322),(28,8117486230121823289488),(29,118761685418120),(32,4464621016579626623017),(33,123703179010133),(37,508960090381541455),(38,2040039),(39,4161183751),(40,8560329705974331129990),(41,170159462495604214973422593927070188159020),(42,118761685328007),(44,69521499737576675662536744),(45,855778498073247876),(46,74357719596934552015585333),(47,56826081301418733940015156),(48,9335065932723589333078),(49,74357719601440902302081201),(50,74960337458485693562667060),(55,77380329298382653249536040),(57,79723788034088),(58,9195020328),(60,79723788017704),(61,9195003944),(62,9731907624),(63,648593671881523241),(66,959379433189441681),(70,8322211925),(73,53332153114692),(79,138555177050236),(82,792713258406567976),(83,9150440824763218690168),(85,123709555384528),(88,936845489248239751),(93,37782843009596685663248424),(94,378347999841009668),(95,508963388110790697),(96,1121517267924459682),(97,729667811962658868),(98,130857387688126),(99,68177841971287),(103,7583686688),(105,7969957311327920857174),(106,101166076813364),(107,8560172045896539406396),(108,2150192927046443903068561670815748),(109,1013428127484280994),(110,75566940379744647105871920),(112,68723033874464),(114,1139531665762648237),(116,9150557920552755011637),(117,74356575687098712261173300),(118,959356890315292805),(119,14295408692),(120,32039928808053538120253493),(124,15436800190),(126,16711868563),(127,101165137199156),(129,972878685655957650),(130,1153045214430617790),(131,32039744331583059231285269),(132,67076786659347),(133,15101255827),(134,262472306053471627632427253826),(136,9335043388884110295188),(137,1044903839536947253),(142,68727060734029),(145,981897982155620454),(147,495453140528119849),(149,945858736152543379),(150,123709756710964),(151,123155302629472),(154,3468379745207820918788),(155,9076843046387410673871),(156,8302016734450324480084),(157,14647097636781151133702),(158,508963389318750249),(159,1139534415145148503),(160,139104932823202),(161,4169459613795531243565),(164,8301732974134400450693),(168,53332153065504),(171,12684992564),(175,262469584605138265085242023954),(176,32040334640914662447964164),(177,766332336755281970815627253015388247331554985248381280293),(178,27381252195),(179,2515298597342057234990684715786272),(180,16980222140),(181,8744716073670656098356),(182,15101239492),(183,1139547055301206136),(186,16711622696),(188,1153060608331751639),(189,1315079681447600137),(190,95118829191208),(191,95118829854760),(192,11611185192),(193,387356301359226901),(194,11073388584),(195,11074052136),(196,1139537164327641250),(197,11611185204),(198,65289853351369484025176124),(199,11074052148),(200,262474421341578515164894134305),(203,1040455223410442293),(204,262474722724316548898681405444),(206,3837138962656239214599),(207,1153060607928680610),(208,508966138500931663),(209,391849455491915823),(210,96218475716648),(211,127005338427432),(212,127004801294376),(213,68723637919785),(214,1819512526862622758),(215,126455515504681),(216,8006823778426995982476),(217,136351857418281),(218,9150283198226370691192),(223,117660092907572),(224,76170591772478738989023380),(225,1152978686124417065),(226,959349193935314996),(227,97317987360808),(228,120410818969748),(229,14698397846),(230,508963938873499696),(231,1117013662860607608),(232,139103657795686),(233,846774598091571252),(234,66527366029329),(235,3910988990995329368068),(236,468430990793490473),(237,1237124),(238,95668719894569),(239,1139538264241578024),(240,614062390628159919811566903345),(241,8560118003803140194344),(242,116556286443604),(243,309517049897614463419134779408),(246,80273543839784),(247,222108462866476),(249,118211393077398),(250,9799016488),(251,20771337597356400662571190830609244164),(252,51133398310982),(253,138552828133500),(254,1787976885251268612),(255,9298199461219823001693),(256,102266259734690),(259,16711622708),(260,7315234848),(261,15101255878),(262,76170591731938095401173132),(264,1139528367697166352),(265,139100569370664),(266,70126183868674899044253736),(267,16978968616),(268,15034138720),(269,15101305038),(270,990880988799352980),(271,9664471121),(272,8338811121961370976389),(274,4665486555097111547449232471736360),(275,3910993494594889752597),(276,4612122918173207396384),(277,16711860310),(278,2150190453584585937943940529537028),(279,3910993494594889752580),(281,3557064724),(283,973053817944050375618963226628),(284,7181500513),(285,140754468913388),(286,136904298954967),(287,15436800063),(288,105014568730665),(289,62129655578641),(291,120411020517526),(292,1153060609338343586),(293,309519165997400627436425879556),(294,2292174755704676234238832251617312),(296,1117010915222388856),(297,9335047914476721348704),(299,1126035162209108031),(300,563012081197359145),(301,544997683157966889),(304,1116954836974510097),(306,97318524297256),(307,97318390079528),(308,9076838540038198648975),(309,8117508758017712226437),(310,120411020501140),(311,15034097808),(314,15101288663),(315,46733271146501),(318,860234813532446741),(319,56631157776425),(320,8265114240746944987177),(321,68311872856083669240029236),(322,990895281846394932),(324,16712015912),(327,9076838540037124833320),(328,66528037117969),(329,103916265431092),(330,468412297619251205),(331,62126568153133),(332,378322711207911430),(333,378336457116655637),(334,9298154425771694202933),(335,846774597487591476),(336,846777896022474804),(337,12415565864),(338,1044959371517657128),(340,118757323317381),(346,16980090932),(347,17614380554937998130765411898324729922),(348,563009333559468085),(349,15638257704),(350,103915527094324),(352,37480611392545298500124710),(353,67625804152854),(354,140752992198846),(356,136354877808745),(357,118211795263540),(358,68725852823612),(359,860284847150874779),(360,63173937978606307440132229),(361,1108009767241474203),(362,95669055668276),(371,68010121097625910757654649),(372,1139514621251829812),(374,178677753569324),(376,1139508573870653492),(377,9150598488138068394000),(379,1022418281489924148),(383,9150648036531002441861),(385,31434358940455221688705030),(393,14430126278),(394,8486515701484524347494),(395,3837386685927330742288),(396,16980386007),(397,1139537163924217958),(398,139103322202328),(399,1139533865389334624),(400,950348591616016516),(401,1139537163924963430),(404,107763146563717),(405,11953958580309893677126),(410,116561924366468),(415,1044959369974988948),(417,4169432591650964299855),(418,468418346409451527),(423,1764733062343445049113565626294290),(424,9224340367956177895465),(425,1153058960272195799),(426,71939572733229025648033926),(427,309519165813135870675143671868),(431,20771479616327491572077829283979329580),(432,4990062091780815244786372289306632),(435,792729751416569992),(436,140751515803838),(437,468430991934169110),(438,508967238012510225),(439,15053020595190753755202),(440,118761551667348),(441,963850594338021462),(442,127008090284164),(443,119860593467525),(444,14429610036),(445,4095636594410358423596),(446,16711876648),(447,4132561606655657492524),(448,53330475032593),(449,66498890031600237200572468),(451,16980353230),(456,307042076882487434695424983106),(457,1135044560554819774),(461,4095636594410694066220),(464,9076766415366501589030),(465,626467785914859293537448771624),(468,468430991934496847),(469,936843839980740648),(470,508966138500735024),(471,136355080093737),(474,76170038298063745802346549),(478,7932991755690523558023),(480,127007888285736),(482,16711868456),(484,77379960331966627763953717),(485,436900846203306001),(488,34088887427113),(489,563003284902903825),(491,17614380554937997909390970015904743490),(494,1126035160665931926),(499,15503982767),(500,20771337592412197324946041076980236332),(504,17181630636),(506,1035946118707847209),(512,213862125658156),(513,563017027187785773),(516,1842040974185308206),(517,9076838533990616522902),(520,18777536198221792527885992874081648684),(521,1153060609606819892),(528,53332153114644),(532,77380587629354832205881492),(534,65289779514854693804327057),(537,118761685827734),(539,95669055668379),(542,14228693133),(552,1139534415548539042),(554,1648378493358686261),(555,52232909922324),(558,9298167940976408625307),(560,137454054760658),(562,53332421566486),(564,468430992672440327),(565,9335043388883439091857),(568,62129319518244),(569,138004548878532),(571,802222928558244485494326558790),(574,990909030104408212),(575,14832804046),(583,1062973771168653364),(591,1794261),(594,972895731307413637),(611,4169432579004298551318),(613,139104932790456),(626,1013430876733325364),(628,57180846399558),(634,4058752127208035762239),(641,105011749494816),(653,563012082338471996),(656,56630687973383),(659,544994385696464934),(660,56630687997974),(663,121502545084448),(664,1220660),(669,1639378441399271468),(674,138554371571884),(678,46732801286149),(679,1648379043718479918),(680,1648378493358686254),(683,9076838540037728886919),(685,131407076245678),(688,508960090381574231),(696,68725651185684),(698,972878684313657396),(718,15436669071),(719,828757999954968628),(720,139100570288180),(721,932341889620869256),(722,103366442246196),(723,9445849989300305723444),(724,1153045214162247887),(730,9298149899635568771125),(731,1819512527668027438),(733,990909030104334388),(745,1062973770631782452),(746,1017926228882333748),(750,76170444090417764734468149),(753,10000318516),(754,6936804515419081547828),(755,1135037412990418997),(756,1130504672546816052),(757,950360687451996212),(761,17181819070),(767,9335178530960543432866),(769,1315075283132653589),(770,138000387637410),(772,1787965337157812228),(773,1040450275608510671),(775,1823994134176776196),(777,2211045118801780238390740793073710),(779,139104932782264),(781,68727664943149),(782,1108009767241474100),(784,32039855016569794759639046),(785,8117351107837740326964),(786,2535563671855448907461402672087084),(787,3318037),(789,68725584339004),(790,7969822184646327828532),(791,141302344679536),(797,1802387),(799,1112490274037334068),(800,3252517),(807,8154424768003639320629),(809,1769972931565568044),(810,14352044320389790793794),(811,1783483730447679532),(812,14499618272979467206722),(814,1842030525603495980),(817,4169432579003291901989),(821,563012079989465129),(822,14942340130748496445506),(823,14610298737421724516418),(835,3318111),(836,563012082338611285),(839,53330340814865),(843,192420978090061),(851,9798992004),(852,963850593599782998),(853,12818227222),(857,62126970707985),(871,140754468946125),(878,2150098844208105591415719610859524),(879,490949539357368328),(883,1139537164663185614),(887,1130524467044843668),(890,108311090102342),(892,7969660000077919592457),(893,563003285440184340),(895,139104731644129),(899,2150098842092227130141894210797572),(905,563000536124137532),(910,1117012568181407864),(916,5839142919),(926,62129789796369),(927,56628204609558),(929,1013428677710028948),(934,1116972980930379896),(936,544757998046166471821327204422),(958,262463237744544753136515039236),(964,8389484597),(966,46734747541509),(972,56631157776466),(973,463924093772251215),(974,1139548160517644476),(975,1139548160517644349),(978,309517049787010546424902369284),(979,57181517570055),(986,2150150837689940076354300782198788),(991,1130524467246309524),(993,4161183766),(994,139104060448981),(995,50583374045204),(996,118761685926038),(997,14497276114),(1000,136349576364152),(1001,8707854109071898083461),(1002,8121049129),(1004,32040039506532928642973762),(1005,1117016417478754424),(1006,1639371844329447468),(1007,101712879058984),(1008,9150598490336890331256),(1009,16980304085),(1010,113812205387921),(1012,495453140528414807),(1014,50583239294981),(1015,5132068656567198261872026636910624),(1016,563012079385419817),(1021,6510313489),(1022,9150620954450769625110),(1023,9999908916),(1024,138554371571901),(1027,16711950549),(1031,1135044007711178792),(1036,10134519894),(1037,116558367064148),(1045,1121512867863625780),(1046,1040455223410622626),(1049,17181278358),(1050,101165003055239),(1051,277332120402534598015944507438),(1054,4161183782),(1056,2150190453584290749503065928286212),(1058,262470492258846274375257702404),(1059,1135034664614461636),(1063,626473225859204689792445423649),(1068,139100905914530),(1069,4026966052),(1071,12819202210),(1072,108308070047826),(1073,16980336853),(1074,16980336855),(1075,1139538264241840292),(1083,62128917299292),(1084,62128917299232),(1085,62126433837088),(1088,62128917282848),(1095,3557081110),(1097,8560307153885360521301),(1098,12752216214),(1100,8781690629361354981542),(1105,4026966036),(1106,8389042196),(1109,32040076422541273222185026),(1111,563000536661000252),(1112,141303955292272),(1113,508963937866588197),(1114,14765744338),(1119,120958896709765),(1120,1139548159443697837),(1122,137455463948463),(1123,53332018872397),(1124,120410953269398),(1126,1153056756215414946),(1132,120960574783635),(1133,1013430876934627527),(1136,563000534983155732),(1138,6510329873),(1139,139104194666711),(1142,114358941220999),(1143,114358941237381),(1145,508963939007627272),(1147,563017031214342189),(1152,104463672172686),(1154,101165002055689),(1158,140754468913342),(1159,10067533966),(1160,563012082338537504),(1161,118761685713032),(1163,508963388580823108),(1170,118759605059717),(1172,1044959372592316565),(1173,32039854985043497655459884),(1174,508963937061052424),(1178,103366643581068),(1179,262470492037476332793527386156),(1180,1035945576267300947),(1181,1044962122311327951),(1186,68722496970784),(1192,56630687973398),(1193,495453140528324646),(1194,137455463809135),(1199,1532054),(1207,5838979091),(1209,1002763471934429009495454154818),(1210,5838782483),(1211,1819512527600877612),(1212,104463672156295),(1213,468430992672604201),(1214,47832111587335),(1216,468396903785209861),(1217,139104060407996),(1220,562979093835259945),(1222,8389484636),(1224,8389361723),(1225,137454927143102),(1227,109408386940936),(1233,123709353541768),(1236,468400752277233669),(1237,508963939007438885),(1241,1648378493358686247),(1246,3221610528),(1249,563017030140862524),(1250,1576312102623821902),(1255,123159329734855),(1257,8707908162163903733966),(1260,617055278336622609),(1261,1010196854899879905402200621122),(1266,62128917037073),(1268,1139547059529613432),(1269,139104731537570),(1274,136904298954968),(1275,6912622639),(1276,12752216206),(1277,4575283464424686731308),(1279,609123927916993239555825434662),(1280,131407076188294),(1281,1135033558257049705),(1290,508966138500882449),(1294,118759605018759),(1296,118759605043335),(1297,118761685713044),(1298,1747425245675167748),(1302,3557138452),(1307,101165137272965),(1309,138546787590249),(1311,468430991934488584),(1312,16980582590),(1313,1044962120431952038),(1317,544992184458616854),(1319,17181302934),(1320,68726725247029),(1321,12751888526),(1325,234199826416320516),(1326,113812205592726),(1329,1761493),(1330,16779108527),(1331,16980385980),(1332,508967238012370985),(1342,508967237542346793),(1347,118761685901447),(1348,279808000370424893023302664236),(1351,138003206561927),(1353,65289853454939626171441202),(1354,81917643235378),(1355,68723033915428),(1356,7305658333200229924999),(1358,1108005919353659542),(1366,74961665921338911549997192),(1368,1139548160517742780),(1369,10000318548),(1370,119861063303365),(1375,15089819494550180372486),(1376,563003285440069692),(1379,15436030057),(1384,118757189025927),(1386,74961665921338911549997204),(1387,50583374045252),(1390,119311306784854),(1391,563000534513369133),(1392,16040902799),(1395,9335178463333262827537),(1398,1022438075987951764),(1400,1130538760830238870),(1402,15435898921),(1405,136903760986196),(1409,136904768757944),(1412,139103724904655),(1414,136903761199188),(1415,136349442162808),(1418,17181425775),(1421,136901546606688),(1423,508967238012510256),(1428,468427693399597124),(1429,495453140527947798),(1430,130306893258900),(1431,118761685418119),(1433,163426221028544491710826299398),(1435,1126035162209435798),(1436,119687567288493311217205314),(1437,130307229155533),(1438,2292174759936580771258276510187568),(1442,16912310325),(1444,544992182982221832),(1445,56629010014249),(1452,56628405936150),(1453,5571412163400812912710),(1454,468430989316923400),(1456,1153058959534121150),(1457,74961518311344329976873080),(1458,62126568210473),(1459,508966138500743209),(1460,101165136257033),(1462,549493033964576787),(1465,6308945939),(1469,1152978686124277801),(1471,9150242665829321703544),(1475,378313914779222020),(1479,8389042212),(1480,68723637919792),(1481,1842030525804879918),(1484,68726725238869),(1486,508929299424804871),(1490,495453140528382039),(1492,563003286044237904),(1494,4161232934),(1497,609136323133350497794323972231),(1500,468400752277372945),(1502,936828446482432135),(1505,68727060545581),(1513,74357719596934552620417159),(1516,982955826473932651420346269719),(1517,982955826473932659117397450790),(1521,120960776315013),(1522,118757189099655),(1528,3468379745205874638852),(1532,1819516378978680864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec18386630459 0x3a40c180cb01e6 0x2a54108885b1146 0xb41ea815b0322) (w 0x1d943b581fb02ce 0x142cd80010176 0xb6563823904e6 0x90c3fd86130621)) (q (w 0xc5c0ad826311ca 0x1d4c1a189f707aa 0x8e401687570eba 0x8645638273000a) (w 0xb62cd8059089e 0x2c7a00ac1850029 0xbe4183805992aa 0x168204ec5b90b2e))) (q (q (w 0x4c07c885f02fa 0x167a054c0330546 0x2ee4198a4f02fa 0x2a42e186010202) (w 0x6fc15180130b36 0x2a656380010546 0x2b9c35e807d01fd 0x2b1c15187610b72)) (q (w 0x180405d40ff8eba 0x166c08080ff0b86 0xb405482a30026 0x83c17d8a888177) (w 0x27941c783110932 0x98c47282430e7a 0x1d4c18b891702b6 0x1d5c3ae83d50176)))) (q (q (q (w 0xb40028ac70152 0x5c07c87628153 0x2ec180859e8177 0xb415180a9030a) (w 0x16bc4e1402d8026 0x2a617c83050be2 0x160c5478a010861 0x2ee2cb85f10be6)) (q (w 0x3fe170846d0451 0x7a0b3c1850b3d 0x8320bec1f30396 0x2b0420782d70192) (w 0x6462368325087a 0x892106c32706fd 0x27dc02183190f1e 0x414173420f84e6))) (q (q (w 0x1b3c2288301116a 0x17ec2dc848d033e 0xb4009820f03f6 0x4140e88784820b) (w 0x32401d4105805a 0x110c0fa88a50077 0x11a43d2419f8216 0x23dc0a1856b0a92)) (q (w 0x7dc0658003045e 0x9cc5c788a513ee 0x1e240cf876b062a 0x10c56382e104ee) (w 0x228a001c105005a 0xee0fa84430076 0x239c24683b70985 0xea082c5fb0dce))))) (q (q (q (q (w 0x14d4544403b8216 0x16a4373405380a6 0x16e4209420f8bf6 0xa8c0df42258bf6) (w 0x2cbc0f68120837f 0x42c15184430a62 0x7a0f6c02d0006 0x2c40598089012e)) (q (w 0xf841ef801e812f 0x24da04bc0970163 0xc2c29b82350a92 0x2ce13182430e7a) (w 0x6fa114cb990821 0xc016804303da 0xb8408287608007 0xd24316403b8076))) (q (q (w 0xa8c105810101b6 0xc01d80130886 0x4fc3a9403b805a 0x22ac5b987a481b7) (w 0x13a405983170752 0x68c01581f703f2 0x9cc3d388a310b6 0x1d6425180db0ec2)) (q (w 0x1d5c3a9833d0e62 0x1d82059cac70eba 0x2cc16b82e114ce 0x11dc29b82ec8167) (w 0x1e62082c3d90486 0x7e42e688ab0ada 0xc5c1e783570aba 0x1d6427a8549020a)))) (q (q (q (w 0x254a09fc33d0e62 0x1f42af80150326 0x93c13186bd062e 0x128c151813f0616) (w 0x36c3b087570eba 0xec3a9802d0166 0xa8200acac70006 0xb5c0c282a30ffe)) (q (w 0xc01d80b3002a 0xa8c0b34003805a 0xbe458a84f4802b 0xee2a38992805b) (w 0x1ddc3b581130119 0x4fe53381fa8167 0x59e0e587e5003d 0x4d407084a715bd))) (q (q (w 0x2e3c0158273020e 0xfa42b441ed914a 0x17a0fccb99075a 0x137426b83250b12) (w 0x22bc19280d680bf 0x88c1cb83e281af 0x88e04380b50b46 0x158c463825513f5)) (q (w 0x151c1f58143163e 0x55406282bf05a6 0x16540ef885f0402 0x44c1f384cd04e6) (w 0xb5c111422d87aa 0x60c36688a300fa 0x233417c818113ca 0x16542cd860100de)))))) (q (q (q (q (q (w 0x8020c1c11307ce 0x60c0ef885f112a 0x45a0c1c3e7099a 0x18c0c081c71252) (w 0x18042a388cd09f2 0x4c2cd822d163e 0xc1f384cd0b2a 0xe8c00f4063849e)) (q (w 0x71e1c388650303 0x107c08080630305 0x4c15d84cd1276 0x29940c040638006) (w 0x1e541c385b910ca 0x18c266893b0226 0x18e00180130576 0xf9c08981c71475))) (q (q (w 0xaec266893b00c6 0x2292031c0030026 0x18043bd806f04fa 0x257c1f3820103be) (w 0x166c266893b0202 0xaec031841f0b2a 0x22fa031c0030026 0x216440c8553070e)) (q (w 0x143c1f3822d018a 0xaec26681df10be 0x16e42878ae70d7e 0x4c089808d03f6) (w 0x18c00182bb0166 0x1362031c0630432 0x5e2059c24706ee 0x40405941798bf6)))) (q (q (q (w 0x2ce2218375030e 0x18a027c04f1665 0x133415d893b0166 0x8bc02740b38006) (w 0x10f42da8203009f 0x32c23185e709ba 0x5c413b8a9501ae 0x7ec5c782e1114a)) (q (w 0x165400982bb13d6 0x10c3b380050006 0x18e059806304e6 0x46c09080fb03e9) (w 0xe7440082a08167 0x61426b84d91252 0xa8c06bc4cd0576 0x13340c288928303))) (q (q (w 0x18741f382008307 0x24ec433801f07fa 0x4c266818503be 0xc03182bb0b2a) (w 0x2d20e3c0630066 0x60a116c08704ce 0x18c00181838576 0x11b40c1423588da)) (q (w 0x8d611a81c6848b 0x151436081f10c45 0x14cc1ce84630486 0x135c4948183054a) (w 0x4c26682bb030a 0x71c2e180630006 0x71e11a87770a1e 0x71c031808d037d))))) (q (q (q (q (w 0x8640318003048a 0x1cc1de41c7838e 0xdda11ac34d0352 0x24ec1ce833504ea) (w 0xaec0c284d709b2 0xc03181c7099a 0x2c240308248848b 0xc2ca80130bf6)) (q (w 0x2cb2030c1c70086 0x15140c184631252 0x61426b84d9073a 0x18c00184cd0576) (w 0x186122806103f6 0x13541c281870669 0x95429989fb09ae 0x151c0a18b1f0ac6))) (q (q (w 0x217c10080c5057e 0x9cc1ea850f07ce 0x4c26682bb03be 0x1d843ae87550006) (w 0x100430f406380c2 0x50e01580d10536 0x23341018183800e 0x165426f801307ce)) (q (w 0x2e3c45287590006 0x18c2cd85c30c02 0x2acc090406380c2 0x8241cd41c7943a) (w 0xdb425881cd05f6 0x98c1ed89e5142a 0x5e406d420982b6 0x18403181798006)))) (q (q (q (w 0x18e0cf8062848b 0x1374101843d0b69 0x5c43ac85e7020e 0xac0fb84630192) (w 0x1d6417081a3114a 0x1d8454b87310ea6 0xc03182bb04e6 0x18e03082450ec2)) (q (w 0x1ba0cfc22f152d 0xf9c00a406f8576 0x5e403180030026 0x604001406180c2) (w 0x162030c06100c6 0x16e45a582f904be 0xd941bd40638a22 0x2d9414b82d913f6))) (q (q (w 0x1042a385f705f2 0x18c1ea8a7d0ad2 0x144412f85b90b86 0x2ab2031c0610b2e) (w 0x2d645a480f300ce 0x6cc12f80630646 0x2cda031c0610b36 0x2d642cb82f901e6)) (q (w 0x1e043b581799696 0xc42dc806100c6 0x1dc40bc831e80c7 0x18e03085b900c6) (w 0x3cc19b8af10be1 0x2d2c5ac8b7b05f2 0x2a443d41798b2e 0x5e43c282e10cd6))))))) (q (q (q (q (q (q (w 0x166c03186010b2e 0x14a0c0c0610a22 0x18ac15c89f71322 0x1d9423682e11312) (w 0x144412d818103f6 0x1843ea800504e6 0x834457405380c6 0xb844c482b905f6)) (q (w 0x1e544fb8b4b08da 0x18413980530f02 0x2da45a4405380c6 0x2d6412f88a501e6) (w 0x14c3b887770ef6 0x1842cd81b300c6 0x160c19b835080a7 0x18e2cb84350866))) (q (q (w 0x18a0c0c3f500c1 0x288a0fbcb5901e6 0x7443c288a50192 0x6042cd84430366) (w 0xf220c0c05300c2 0xbe42b28b650a66 0x97c37f890d0a8e 0xb5c09f41d18bf6)) (q (w 0x5cc42086dd114a 0x2d242388049004e 0x9cc0cd8b5913ee 0x1dac39a876704be) (w 0x14c0218181062a 0x8c41bd404380c2 0x14e53e81cd0372 0x2541c3812f08d5)))) (q (q (q (w 0x29f439e86c102b2 0x3142a385530aaa 0x4be12f8b6505f2 0x177a09fc13b0db9) (w 0xe1c00f81818a86 0xbe42c3805c841b 0x154c1a381f30626 0x8ca02ec201041a)) (q (w 0x1a441e800d036e 0x1334062836105f2 0x16541ea8a7d0a8e 0x144412f841f0086) (w 0xb5c02e400d80c2 0x4bc1f3886512be 0x16e402185950026 0x3403085110ef6))) (q (q (w 0x3340cc400d8202 0x22944c4866b0196 0x97c3ea8273001a 0x270a006c0610a22) (w 0x2a202ec2dd0b66 0x142cd80ff0c02 0x3fe3be883d0b86 0x5f41d382f901e1)) (q (w 0x107c2318495070e 0x257c42c82011182 0x10c009810114ca 0x343ca85b90f0e) (w 0x17456f80fe81e3 0x18400c82730a9a 0x1e1c3a380430b2a 0x343bb80f108da))))) (q (q (q (q (w 0x660d9882c801b 0x3402180130b36 0x674447400d80c2 0x3cc35580c480bb) (w 0x2c7c069854701e3 0x14443b1859b089e 0x2b9c108806104be 0x16e43b180610a22)) (q (w 0x34021859b0366 0x162069c06104b6 0x19ac2e782f90b5e 0x11b42ca825f05c2) (w 0x18412d85110ec6 0x3402180d303f6 0x96c28881d080b3 0x4fa069c59500c2))) (q (q (w 0xbf43be865700ba 0x3343f883d105f6 0x7ec17088a30196 0x1cd4288804301a6) (w 0x96c02c825f0ece 0x2021c061001a 0x10c000c76b0a2a 0x2d92006c061001a)) (q (w 0x118c02f404384ae 0x217c0c5853f1182 0x40402182d7166e 0x165c009859b075e) (w 0x3401985b900c2 0xc4c2c582f08087 0x5a416a801f068e 0x166174853110ca)))) (q (q (q (w 0x34019804307ce 0xbe401d40438026 0xee0cd82b31656 0x17b202ecb15163d) (w 0x2d9c2a3853308e6 0x14442cb83d5163e 0x92c0fc405f84be 0x2d242a5802701a7)) (q (w 0x2f0c12f812708e2 0x64402f40ff8a22 0x170c2cd8601075e 0x10a02fc0610086) (w 0x12452d41279222 0x115c4c081bd0566 0xdec29a87d9032a 0x29a45b384ad0766))) (q (q (w 0xf5412f800508da 0x2644054c0a91786 0x14444c68597083e 0x342cd860108da) (w 0x137c02185c300c2 0x34a02fc12700be 0x21ec06782e305b6 0x3fa069c25f0a22)) (q (w 0x27fa07fcb6505b6 0xfc412582030452 0xbe418282fb05fa 0x2d2401380d301fe) (w 0x180412f819b08e2 0x1ce42e185970b36 0x11c2093c5110ee6 0x49c3b8412f81a6)))))) (q (q (q (q (q (w 0x17c0218061001a 0x16140e98604824f 0x3141c985310aaa 0x21ec18782d705f2) (w 0x3412f85c30026 0x6540f3413f80c2 0xe4c17c8b65055a 0x1dcc2e182710b0a)) (q (w 0x14c415e81d2833b 0x20cc1018291033a 0x180409f810107ce 0x170c00680130b36) (w 0x18402f81270086 0x16fc305801e8087 0xcdc4ec405f8b06 0x10cc21681190d86))) (q (q (w 0x4042cb8063086a 0x14c400980610a22 0x10c0858443001a 0x4fe0808062824f) (w 0xd414f8a650579 0x1f2408c85830b16 0x110c2988b2f0d4e 0x67608080358216)) (q (w 0x10c0068013024e 0x49e0ab81d28087 0x25ca0e8c5e30bc9 0x6e40dd81ad06b2) (w 0x10e42c5829f02e2 0x231c07983370676 0x165c1d0803b06a2 0x142c3bb87870e8e)))) (q (q (q (w 0xad42dc85310336 0x1bec1a083028077 0x3e41d08b7b05f2 0x66c28587770b2e) (w 0x18043c0803b0f2a 0xee3c0859b0076 0x30c31185d508b9 0x6443fd86c9099a)) (q (w 0x257c100879508da 0x4c08083e700b2 0x184021803b0eee 0x4fa01dc00d0a62) (w 0x6b63c0850b0886 0xec0d680130339 0xee030800d0086 0xac417c80f302cd))) (q (q (w 0xa7c35f8271055a 0x16e415a816915ce 0x92c2e840438a62 0x3fc4c8830505fa) (w 0x2d24013846d01a6 0x10a069c47104be 0x144423881710336 0x34c0fd825b0ec6)) (q (w 0x1d8c3b38735001a 0x1d94030825b0076 0x10e030825b0076 0x30c1b9814b0231) (w 0x113c2a385f7003a 0x1d8c009859b14fa 0x14c42dc806104be 0x16542dc8ae70d7e))))) (q (q (q (q (w 0x1d8c288800d0086 0x34e01d806104b6 0x11b44c8825b0151 0x7ec30089110a22) (w 0x1d9c006859b01a6 0x1d8c021859509be 0x10e030825b0076 0x11c45a48027025d)) (q (w 0x26a43f640a984be 0x594084819901a7 0x7e42e485c50152 0xc3c20482e305b6) (w 0x1d9c39a80cf0622 0x184288825b04be 0x34021822503f6 0xf1c12c40a98076))) (q (q (w 0x57431a86530cb2 0x18ac17d82fd0522 0x96c3b3873516ca 0x5ec0dc40cf823a) (w 0x19bc0ca8641037a 0x4745cc83ad03f2 0x8dc31a40ff8a22 0xa440f3815d032a)) (q (w 0xb6c07f85c901a6 0x1d9c39a80cf05c6 0x2a4288825f04b6 0x128c006822503f6) (w 0x4030803b0086 0xe42000c0610076 0x21e425981cd08a6 0xf543f7400d87aa)))) (q (q (q (w 0x14ea01dc87b05ae 0x2e4c1bd869b06ca 0x2d2c1e8829705b2 0x2d9c2a3899305f2) (w 0x1d641ea8b1f0082 0x97c28887610b72 0x10e00080610eba 0x97c28885b90075)) (q (w 0xee00080610eba 0x1d5c0cd80bf0581 0x217c5b280590406 0x59c1ea809d0602) (w 0x40401d82b502d2 0x1d640098ae70d7a 0x16e4030875d0a22 0x43aa80430ec2))) (q (q (w 0x16bc0b28b6c8077 0x189c2f8865d01a2 0xbe417d82fd1352 0x19ac452817903de) (w 0x97c2cb82730fe2 0x1662c281268087 0x2c7c2a3809d8bda 0x165c3ae85311066)) (q (w 0x14443ac81010086 0x184000875d04be 0x166c01d85c30c02 0x1d5a01dc0010eaa) (w 0x166c22181f70032 0x1d74288803b0026 0x1d5a00cc0610002 0x4c0808063006a)))))))) (q (q (q (q (q (q (q (w 0x6401d85110886 0x6603080010eba 0x2acc03b881b15a9 0x56c35e8a1d038e) (w 0x113c1ea8b67001a 0x144439887590b36 0x166c0d9825f0eaa 0x400c80610eba)) (q (w 0x126c5ac8162801b 0x2f414c81a305f6 0xb84335802b17e2 0x25f428888a5171e) (w 0x1d5400682731312 0x1cc43ae80190ea6 0x3603080010eb2 0x245c5b3838f1671))) (q (q (w 0x9c30483d504fe 0x1e9c2388b4912ea 0xd6288825f0336 0x30c353814b0551) (w 0x113c5f280dd003a 0x1af4009859b07aa 0x1d5c2ca87ff04be 0x16e42888ae7006a)) (q (w 0x1d4c3aa800d0ec2 0x1d64398875d0032 0x2dca01dc00100c2 0xbec0cc824b00a6) (w 0x46407981d7098e 0x13341b0806700d6 0x2d9c3ab85470b2a 0x70c53e844f04b2)))) (q (q (q (w 0x18043a9875907aa 0x97c298859b0b86 0x343ae85110076 0x64000875500c2) (w 0xee09480c2801b 0x4006801901b5 0x2cf2021c0010ec2 0x1a1c5b98697059a)) (q (w 0x68c17d81ef02be 0x1444170866b171e 0x1cc43ac82731312 0x1d4c00680430946) (w 0x184000875d0032 0x184000875d04be 0x14dc1d8839a80a7 0x90c39e810503aa))) (q (q (w 0x10c3ac82fb0a22 0x2a600080610eba 0xeb42e8810d084d 0x14dc2b685b116ce) (w 0x2f612f82e30c36 0x33e28882950d65 0x1d64067877d1771 0x25bc16d85110e62)) (q (w 0x97c0548bc30616 0x1d7400c87530086 0x2f62054c00100c2 0x25e435340cf8556) (w 0x26c10d40d19036 0xb5c06888ef050a 0x7401d887b0272 0x1d7400987ff02ba))))) (q (q (q (q (w 0x100431986bd0946 0x2a400680610eb2 0x14e000805305f2 0x174406783890cdd) (w 0x2f42d88b67075a 0x14c171861b0a6e 0x97c25185110eb2 0x643a9800d0086)) (q (w 0x18400087310eba 0x6545ed863680a7 0xc3c18581e702ba 0x97c05480531786) (w 0x128c28887310eb2 0x643a9800d0086 0x603080010eba 0x1742006c4011449))) (q (q (w 0x662368ac10fba 0x10e13d80b90561 0xf2a029c2731311 0x33c232866d0936) (w 0xb6c17e81ef0cae 0x974347838107a6 0x2030c15b128a 0xa6c5c740a994c6)) (q (w 0xbe4183805c8173 0x2e605c88a480bb 0x1ce03980790d4d 0x10fc1ba80e70949) (w 0x55409281f480f3 0x33e0098140817b 0x2c3c23540d188c6 0x93c0f080a50132)))) (q (q (q (w 0x99c16740d38026 0x1a9c11a80a501f2 0x18ec16b88bf028a 0x217c02d40db8026) (w 0x3760098081010e 0x37406980db0615 0x279436581010c76 0x802069c0d108c6)) (q (w 0x257c0be88590302 0xbe408080f914ca 0x4c23185b901a6 0x3f40fa891281a7) (w 0x34c067879281b7 0x1f448940d388c6 0x56c35e8afb02ea 0x298c3af40e7883e))) (q (q (w 0x3fe069879708da 0x41656e80e3082d 0x302084c2bb09ad 0x43623180c18026) (w 0xb84026823f0619 0x3fc086846d01ce 0x203c22280da81cf 0x34e06980ff01ce)) (q (w 0x41206dc0c91149 0x39e3af83f7083e 0x794080850d00c5 0x11b40738afb0182) (w 0x18e0698463083e 0x1a9a060c8790f25 0x802073c835146e 0xf9c4af88591182)))))) (q (q (q (q (q (w 0x40407fc0130b72 0x18c3cb84a308c6 0xc0407c41058f06 0x118c0098188821b) (w 0x41426f80630f2e 0x18c0688784820b 0x4fa068c105009a 0x1e5208ec507088a)) (q (w 0x34c231811d019e 0x18e068810500c6 0x1cc353803f0445 0x11ac0a280a5024a) (w 0x21c13382f503e2 0x14f400f403f8026 0xf14222828081a3 0x118c11e40d380c6))) (q (q (w 0x20435340d381a6 0x25e03985a3012e 0x25c05a8089003d 0x1182039c0730fc2) (w 0x2261fe8a9d0af2 0x4c455888a50f2d 0x2cbc54781530192 0x2cec0cb80210b3a)) (q (w 0x12fc46d8089003e 0x4c221820b0202 0x34c3bc84630113 0x84057406380c6) (w 0x9941b340218b3a 0x1e54236875c812f 0x1e14236875681a7 0x4c21b8038820b)))) (q (q (q (w 0x4be00982008073 0xaf2098c01310b1 0x4c46641398026 0x51600983208283) (w 0xb520a5c0130439 0x4c2cf415d8026 0x446009811082bf 0x217a0b1c01308d5)) (q (w 0x4c2ff41658026 0x5e6009842c82cf 0x30a0bdc0130705 0x4c01b40c38026) (w 0x6060098622806f 0x16a0c4c013032d 0x4c00a405b8026 0x3ae00980ea802b))) (q (q (w 0x1c72009c0130075 0x2d42ce83951192 0x16740a9403b815a 0x4041ff81250872) (w 0x2c3c0a6814a816b 0x168c052803b015a 0x279436580dd04ce 0xbe40b280b503ea)) (q (w 0x165c3c980f90202 0xfd43c1403b8ef2 0x5e201dc03b016b 0x1d3207cc43507fe) (w 0x2c3a0a6c835146e 0x4043ed8119150e 0x7d20bcc4430112 0x82c0bc859d121e))))) (q (q (q (q (w 0xee05a803b0202 0xa3a05ac1a91765 0x5e61a681a9099a 0x24d409741958b32) (w 0x6a0cbc0970262 0x4c4097838701ca 0x23241f3895f0142 0x5e458740e5869a)) (q (w 0xee41c341798b32 0x58c1168267015a 0x6664af812f01ba 0x5f40f9849516c5) (w 0x1b2c03e8198833b 0x4bc0ce82f913ca 0xec1f3895f0262 0xec0bc87930ef2))) (q (q (w 0xed41ca81ce8263 0x37411685a307c6 0xa2a0bccb0f04ce 0x9cc17089e5045e) (w 0x1b2c03e81788333 0x80c2b880cd0332 0x1e2c03183e70282 0x1e5c0ca86010b32)) (q (w 0x1e4c21f875f0262 0x462098c03b0ef2 0x4c41ba80df00f6 0x54a06fc1010076) (w 0x15c07281170266 0x154c1a384ff03ba 0x6cc07f83e7070e 0x40401d84cd0b32)))) (q (q (q (w 0xffc4cb831280af 0x6cc08b814d00ce 0x324080851307aa 0x1b2c02b87970ae2) (w 0x18c3bc87930ff6 0xd1c3ed405781be 0xee01d80890416 0xd1c2fb82411131)) (q (w 0x22622185990aa6 0x59201dc03b00ad 0xa2408940578a7e 0x3961e2803a81bf) (w 0x11142dc85f906a5 0x1b0c08080f881ff 0xb842b8868f0192 0x4fa07cc7710f0a))) (q (q (w 0x3fc07c811395ea 0x3e602684450b26 0xbe4107866b013d 0x13407c85fd0176) (w 0x44c3c040bb888a 0x18c05d8445009a 0xdc201dc0e50076 0x15041d240638892)) (q (w 0x1334084408f811e 0x98c03986ca8177 0x2b5a039c793049e 0x14fc04840e58c42) (w 0x1dc0a240918a7a 0x2ce434440f980e2 0x22fc05340ff864e 0xaa40da40a78c76))))))) (q (q (q (q (q (q (w 0xf72084c15902aa 0x1dc5bf41138b0a 0x4c6249816280ef 0x168c022832f07c5) (w 0x99c1d5808302fe 0x1c740b787e48107 0x19b413183850d96 0x1e2c3a58bf90622)) (q (w 0x28c2ac83548267 0x9bc088800f0782 0x29c59680910e3a 0xb5c3cf814702d2) (w 0x126c24c84a30266 0x1db43c988630926 0xec4f480e30b72 0xc0459681668123))) (q (q (w 0x16e4071809102ca 0x24601d89e90926 0x2b8419e8b5b02b1 0x1db43c987830592) (w 0x1c72051c5470076 0x127c071847f08fa 0x154c2c184b303fe 0xf542f980a30726)) (q (w 0x140c25186010f26 0x24604880a38f2e 0xfc07180dd032d 0x1f44f4849302de) (w 0x20404b812e807f 0x27e40ac87d10106 0x1a9a040c0e300fa 0xe4c31d86ef065e)))) (q (q (q (w 0x26c570847f0e3a 0x127c0718081012a 0xca2040c6010be6 0x4243e881870322) (w 0x1e5c040875f089e 0x20601d84a3007e 0x294056814f02f1 0x2040b2808704ce)) (q (w 0x56c365807d007e 0xec2518091007f 0xec251803f0182 0x12cc1c686b2807f) (w 0x1d2c1c082fd049a 0x12643c983d50f16 0x1db401f80c10936 0x5bc0a640818076))) (q (q (w 0x124c31d80810d96 0xfc0d989e901c6 0x26448040818076 0x5bc098814d0602) (w 0x6cc040815b0d96 0xec4f480e3007e 0x20e0fe81d68103 0xd7a043c0810145)) (q (w 0x126424d8b6704b2 0xb84289825f07aa 0x144c02e81aa8123 0x2043cb84a30c02) (w 0xfe0438793007e 0xbfa02ec1250d4d 0x11420c800b0b0e 0x1f441e08333030e))))) (q (q (q (q (w 0x17ec31d81f50232 0x1de424384490982 0x232005c0e3007e 0x1654037408181b6) (w 0xbe42f983690ab6 0x52c09480731722 0x234261863b149e 0x2c3af803b0eda)) (q (w 0xb42037c03f0ef2 0xbe41b4826b0732 0x3cc3e881870f86 0x7d4261808100de) (w 0x1db401f87790c76 0x1be005875f0076 0xb84139834f0f85 0x80c4bb4087811a))) (q (q (w 0x148409780730c1e 0xefc3c189f914a6 0xbe42f982c50ab2 0x238406580cd010e) (w 0x1bc231821b08f6 0xfc3bc874b07da 0x1db404682e10f16 0x1be005875f0076)) (q (w 0x52c09480731721 0x18ec3e180f301b6 0xfc3bc806f096e 0x1d7c01d876d011a) (w 0x2043b640738016 0x189443040818076 0x61c0458203008a 0x28452e86a7025e)))) (q (q (q (w 0xbec17e82f9074e 0x1f4c047805a808b 0x195c09d88a480b7 0x16d43a68203008e) (w 0x1c7402d843d06ee 0x257c0e58159008a 0xbf431d81f507da 0xbe404085e705f6)) (q (w 0x1e2c3a584bb00e6 0x12dc3af876d011a 0x27a401f877900de 0x232022c03b0016) (w 0x2ec3c14047914a 0x1d7c01d876d0a52 0x61c05d405b8016 0x11407987d10ffa))) (q (q (w 0xfb44f480810bce 0xfc3bc806f096e 0x2c3af803b0eda 0x1f440c3805a808b) (w 0x2042f3811901e6 0x1144f4863b03ea 0x1be01d800b0ebe 0x67a039c0bd0231)) (q (w 0x61c02d85450406 0xbe403980f30fa2 0x32406580cd010e 0x1bc231848b11c2) (w 0x27a404682e1008a 0x1e2c3a5800b0ebe 0x1de401d82730eda 0x240fa400b807e)))))) (q (q (q (q (q (w 0x11610d8b628013 0x6cc01f80370ef1 0x7a43da403f8016 0x32c307897703d6) (w 0x1e341708729008e 0xfc3af83ed011a 0x1e2c3a5879304be 0x2e01d800b0eda)) (q (w 0x33a01fc50d16b9 0x2ca023c00b0926 0x11c40780e30896 0x2e1c383405b8016) (w 0x3d453e806b0a96 0x1412f80f7007e 0x1e12039cb5900df 0x234037804d16b2))) (q (q (w 0x11c3c7804d0f0a 0x2c115805b0432 0x15c52040478076 0x1d842c785f90476) (w 0x2c115808d008e 0x5d405940478076 0x38c458842880af 0x1e543ae8493161a)) (q (w 0x2c115808d008e 0x123406740478076 0x11e0058047013e 0x16e071844b00ad) (w 0xb8428d833d07ad 0x2a037c00507aa 0xd0c32a405b80b6 0x2a040c32b0cca)))) (q (q (q (w 0x1404840878896 0x2d9c17d8028811f 0xe9c0478ba90356 0x9b41ea8371003e) (w 0x443c4800501c6 0x21c01d8219008e 0x2c026805b15ea 0x101458680568053)) (q (w 0x15e014800b01c6 0x26c154805d02a5 0x7c51f821f17ca 0x3cc08c837100ce) (w 0x2bd407182730e7e 0x44026878100ae 0x38c136803b0432 0x10140058029161a))) (q (q (w 0xa4403800a8053 0x13406f87568053 0x86402380290016 0x141403740578076) (w 0x2ea4237808080b7 0x1414002805b10ee 0x254202dc3d5067a 0xdbc2108abf068a)) (q (w 0x1e6419384990936 0x16c1f6846d15ae 0x141419e83d50f12 0x4410c8047000a) (w 0x24a02bc0570076 0x15c4394813b01fe 0x170c08287571272 0xec00880050052))))) (q (q (q (q (w 0x11c005804d0f12 0x11c3c4807280b7 0x17601d801100b6 0x126407280491739) (w 0x1e643cd89510196 0x1741f6846d0ae2 0x11c3c4803b0022 0xec10c805700b6)) (q (w 0x1a6c56f80188093 0xfb41398521157e 0x1343c0857105c2 0x1dac3ae80d30e8e) (w 0x170c3bb800b0076 0x660248029008e 0x64005844d06f9 0xda417c81aa8053))) (q (q (w 0x17f44fa84c50436 0xa400c800b089a 0x1b401f400b808e 0xabc232892a8033) (w 0xee18d87848053 0x2a023c4670ac1 0x2a43b540498152 0x16e054876480af)) (q (w 0x1dba02ec0a90ecd 0x2a43b1406f8152 0x1fa41d987988103 0x5dc2b5856d0f4a) (w 0x216c07a8adf0806 0x142413987a7145a 0xd6a043c2e50016 0x23e1e6846f0e26)))) (q (q (q (w 0x9cc04382c30805 0x180c4514087867a 0x31c3b3409190b6 0x25623789da8127) (w 0x15141018007009d 0x216c0b8802b0176 0xb8445180c90e86 0x9cc22480050b86)) (q (w 0x2c2418e80d0800f 0x1124003876f0f8a 0x2c3b387650002 0x13c0c4805a809f) (w 0x13e00580810016 0x19c36683251259 0x1d0c08c80e9108e 0x25e51d80e303b6))) (q (q (w 0xf92004c0090231 0x118c25f80e9026e 0xcb406485d103b6 0x2ec26c88a50a66) (w 0x16541708b8f02e2 0x133415d859b0f2a 0x2c22483c1004a 0x945a28006813f)) (q (w 0x25c02780170016 0x133415d859b013e 0x11241e0800b004a 0x2c000804f002e) (w 0xccc0ed8008800f 0x9cc4528a930192 0xc54224803b05c2 0x5c20f800b000e))))))))) (q (q (q (q (q (q (q (w 0xcfc0974007809e 0xfec09281a70256 0x13341e086a700a2 0x22cc08340098576) (w 0x7b451d879507aa 0x9cc146828b168a 0x2d400f404f8016 0x21424f807d0012)) (q (w 0x82407182d70d9a 0x76c51d8795009e 0xf0426681ed0b2a 0x1c5a2841f080a) (w 0x13e005802509be 0x8bc19682030a89 0xac05c84d90176 0x170c5c788a502e2))) (q (q (w 0x2c027805d080a 0x60a028c2bb099a 0x15c28783d51166 0x174139828b051a) (w 0x1f600584df000e 0x6a400d834b1485 0x2408881690392 0xb5c3f180e30926)) (q (w 0xf0420281db00fa 0x13c028806f03be 0x2626682bb0016 0xa34145802b0269) (w 0x24000401b84e6 0x2d140f640098016 0x13e202800b004a 0x216c18882050121)))) (q (q (q (w 0x2ce41b786411726 0x27dc00284a9079a 0x14624c849b04e6 0xd6c3fd838d056d) (w 0xcf40028051062e 0xf541e6883680a3 0x23941f983170752 0x27dc0288799174a)) (q (w 0x2d140278a030076 0x9cc2028009000a 0x41a027c00b004a 0x2e3c4528405010e) (w 0x2c0128b45000e 0x7d456886a680a3 0x51c46c841d007a 0xf622482d7053a))) (q (q (w 0x9cc1468299055d 0x584420406f90b6 0x22cc1e180aa80fb 0x1bc016862f00fa) (w 0xf4146885b0056 0x280c07187a7067a 0x240028b4500a2 0x2c0128273080a)) (q (w 0x13c10c8449000e 0x22941138b8e800f 0x22cc02b402d8172 0xb456f80e10956) (w 0x1d9c1398405171e 0x24003805b0a12 0x2714259402d8016 0xf540d0884f10f2))))) (q (q (q (q (w 0x177c34380570a66 0x1d9c16b864f0b6e 0x2c284827313ee 0x8bc14d403d8b72) (w 0x216c0158767080a 0x1dbc01e8273051a 0x2c004805b005a 0x26ac02b402b800e)) (q (w 0x142401582df10b6 0x2c004800700b6 0x268c0c681da8057 0x18ec05881f50bba) (w 0x5b4243849f097e 0xb617085c30892 0x1dbc12985fb0981 0xf63b184490016))) (q (q (w 0x1d8c01e80e30059 0x2400180070056 0xe00580a90016 0x2c3ca802500ad) (w 0x19c2668360800f 0x151c2ca80f1022e 0xf540398a7d0076 0x97c25180930ede)) (q (w 0x12407184050006 0xd9422a40098016 0x10c4fd869d0336 0x5cc0a182fb0ca6) (w 0xb5c451885b07a2 0x2d9c02085331306 0x2424983d514fa 0x1014049800704be)))) (q (q (q (w 0xc024859b0366 0xdc10c40078016 0x6cc00380490013 0x1e00580030b36) (w 0x2dc1b980ed0d51 0x1afc0b888350286 0xb84452868f10b6 0x1e24202804901c6)) (q (w 0x1b7a015c00300a6 0xa40db8a510716 0x197424d888f012a 0xbf417d801b0532) (w 0x6ac17088a5152e 0x9cc4be8053000a 0x1e240d9802b0006 0x166c20280070006))) (q (q (w 0x166c0d980090016 0x400580030092 0x21400f40078016 0x1c435340098392) (w 0x2c28a80068037 0x1f8c01940038006 0xad43ce40078006 0x14cc2dc800b8006)) (q (w 0x1dac28a83d516ce 0xad40b54029804a 0x1efc20e80030016 0x86412984e50892) (w 0x3bc01281bf0052 0x1e00180070066 0x372012c003042d 0x124c15a814702de)))))) (q (q (q (q (q (w 0x1b2c014c00301de 0x9412f803f00da 0x231401c40258f26 0x5a4014871d0a7e) (w 0x127c0058493056a 0x1e0c2ca80030b72 0x81c265400b804a 0x1c001800b0896)) (q (w 0x572003c0030066 0x162c462800b824e 0xa62cc840a804b 0x712015c003037d) (w 0x63c076402d8006 0x11fc2dd40378006 0x127c01cc8c5156a 0x17a42f5863f002a))) (q (q (w 0xc07782a3030a 0x127c01c815e802b 0x3bc2f485eb0c7e 0x345d640398006) (w 0x2fc5a480270496 0xc12f819b08e2 0x17b402c8832801b 0x13342ca848f1032)) (q (w 0x2d9c299800d00b6 0xf54300854704b2 0x3bc2e184a314fa 0x97c003851500ba) (w 0x362006c00300ae 0x9e413d861b027a 0x9c37c856f0ae6 0x145402e84711692)))) (q (q (q (w 0x5ea013c05704be 0x121c0c9848f17a6 0x1b412181bd0a66 0x154c266825f0a2a) (w 0x3bc2248743003e 0xee0018595025a 0x1afc01ec0b10155 0x9c02d80790076)) (q (w 0x340408449025a 0xc00380ef00ae 0x15541808b60801b 0x2ad423f81390dde) (w 0x26001849f0012 0x3142f6805902c9 0x9e2ca80090aa6 0x1a8c32c8409011d))) (q (q (w 0x76417e854f0d3a 0x149c4a9849b0932 0x140cd827f067a 0xd600280350a2a) (w 0x2ad423f8aed13a5 0xab413881268077 0x1a840f781651366 0xec1d3866d0be6)) (q (w 0x2d9c2a385330a6a 0x11c24f8a7d04b2 0xebc3c0825f07aa 0xc11c8005000e) (w 0x3bc01386c88077 0x7bc04140278006 0x23cc337866d00d6 0x1d42020c0051652))))) (q (q (q (q (w 0x126c025833908c6 0x14d40208295108a 0xf54023825916ce 0xd401d802704be) (w 0x3bc002840500c2 0x8e425185c30c02 0x1c00a800d0a2a 0x155c00540278006)) (q (w 0x13945f1817b0b16 0x11243a1801f090e 0x1654266812d01de 0x1bd408c400b8006) (w 0x292c26480f3108e 0x137c19e83af12f6 0xf436140358a2a 0xee28a878104c2))) (q (q (w 0xd401d800b002d 0x3bc22487430b86 0x9c00b8007025a 0x2e0018015001a) (w 0xfdc16582510f91 0x36001801115ba 0x9e036825d007d 0x2ef404289cf1531)) (q (w 0x293c06e8139035e 0x1f4401686a70006 0xfc3658067006e 0x180407784df004e) (w 0x1e4c12f80070b86 0x26f42a840278006 0x119c33686a10ace 0x56c3fd815108de)))) (q (q (q (w 0xf5412f8513000a 0x154c04e85a6800b 0x165400286cb0012 0x18043c980270f06) (w 0x3bc00385c30432 0x16001841f0f16 0x13943df857d0049 0xc22480ef090e)) (q (w 0x1409680630e3a 0x3bc00a800b001a 0x3ec08140058006 0x3bc10380390236) (w 0x142258003000a 0x1a9c03d8214800b 0x2600182a2800f 0x1d40f181a502bd))) (q (q (w 0x2e06a8007800e 0x57a003c003000d 0x61406b8003021a 0x84a006c003000a) (w 0xac004800d0006 0x560028000801b 0x2d8a012c0010ed9 0x4541dd82210382)) (q (w 0x17b43e583130d4e 0x16142c4858b00ca 0x62c093815702be 0x4041bc8833149e) (w 0x14c43b68597000a 0x9e25186010006 0xc4c01480770041 0xe04045858b0d96))))))) (q (q (q (q (q (q (w 0x63c17c8165053e 0x5a4353801f02fa 0xad4432837900ca 0xc3b681010a62) (w 0x860068015004e 0xbc3e380c90241 0x35422780d7000e 0x23423681850fbe)) (q (w 0x1420f89e90ebe 0x1882003c0030946 0x126c24c806901ea 0x1e6401f836b15ae) (w 0x144c046846d07da 0x125c0e085d4804f 0x1409c815d0302 0x1b2c1f380030026))) (q (q (w 0x9c3c184cd0ff6 0x1e4c003825f0a62 0x1e2c4f4808d08da 0x128c00280150ebe) (w 0x1e0018021083e 0x185a010c0050eb9 0x2340088033040e 0xc003859b0042)) (q (w 0x4e404c81528043 0x14c407385a5024a 0xa2400540298006 0x134103800b830a) (w 0xa2015c003000e 0x1fec364836b01e6 0x15d435340298a1a 0xb600185311442)))) (q (q (q (w 0xa400880fd088a 0x81c01587fb0d92 0x842e1878101a6 0x1c2cd804d000a) (w 0x13400540218006 0xc00280071056 0xa62228a228017 0x441b58905007d)) (q (w 0x2c12f87ff0052 0x140f2882b0a0a 0xc00380210b36 0xf5429780ce8017) (w 0xc01080070066 0x11b444080208053 0x1fa014c00b0052 0x47c49280f900aa))) (q (q (w 0x111407e81010f96 0xdda017c003040e 0x4c0c7832901d6 0x2402019c0030a62) (w 0x26401986a703b6 0x7440ab813902ca 0xce0018531106a 0xcc36280270d85)) (q (w 0x97c01780110b1e 0x166c02682070056 0xa40ad8021000e 0x1d7a003c0030016) (w 0xc0ab400b802a 0x86001829e8023 0x62a013c0030525 0xc0c740298006))))) (q (q (q (q (w 0xbe00181388057 0x572019c00305ed 0xc0af40358006 0xe600185d2806f) (w 0x17aa01dc0030bd1 0xc011403d8006 0xfe00182068047 0x14c2020c0030185)) (q (w 0xc00e40438006 0x11e001863e803b 0xa0a024c0030309 0xc06b404b8006) (w 0x1460018126809f 0x6a001c0030025 0x4e02181190552 0x543c9803f1635))) (q (q (w 0x2043bc401b800e 0x110c45f8374807f 0x14004804e80a7 0x11042d4821a809f) (w 0x12a02ac23d0bfa 0x7c0ed833100f6 0xc044628461166e 0xcc01e803b008e)) (q (w 0x240248043006e 0x43bc8031009e 0x14003800b001a 0xf1458182188013) (w 0x240ba8289000e 0x2e00b803e8013 0x4342c5802f0041 0x2cbc353802b0f96)))) (q (q (q (w 0x110c26f810b0086 0x14a006c0070016 0x16341f2802d004e 0x48c10d83fd097e) (w 0x42c2cb805f0112 0x3e2218375001e 0x13340078b3b0071 0x343c1844306ea)) (q (w 0x24003800b002a 0xca2006c005004a 0x1a9c04d802b06ee 0x37403b88ed015e) (w 0xbcc001801d0162 0x97c1b580f30032 0x10c2898005083e 0x3e28982608007))) (q (q (w 0xbca00ac01b0012 0x2400d841f001e 0x1c0058005001a 0x1dc0a486a6801f) (w 0x740208be50026 0x140008043001e 0x112007c0070016 0xd401780510226)) (q (w 0x1654266815904d2 0xec53280368027 0x10c0ed810f0056 0xf7c06e81b0802f) (w 0x11417980370136 0xc0400a80290022 0x3c00b801302ca 0x2402180030f06)))))) (q (q (w 0x4005841f0036 0x6002800d000e 0x4026811d0ee1 0x15400380090036) (w 0x163c01140038002 0xc00080070432 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h76 h78 h79 h91 h96 h100 h111 h114 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),(R (R Z3316 u96 96) u120 120)⟩,⟨(R u78 Z284 78),(R u121 Z1280 121),(R u78 Z2365 78),Z3752⟩,⟨(R u79 (R u76 Z545 76) 79),(R u127 (R u79 Z1599 79) 127),Z2647,Z4014⟩,⟨(R u114 Z922 114),(R u101 Z1901 101),(R u121 Z2939 121),(R Z4150 u120 120)⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),Z2181,Z3413⟩,⟨(R u79 Z344 79),(R Z1338 u122 122),(R (R Z2408 u15 15) u63 63),Z3824⟩,⟨(R (R u76 Z617 76) u80 80),(R u101 (R u65 Z1703 65) 101),Z2700,Z4040⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z3096,(R u27 Z956 27)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1166 85),Z2255,Z3491⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),(R (R Z2484 u80 80) u111 111),Z3909⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1775 36),(R u114 Z2798 114),Z4092⟩,⟨Z1016,(R Z2009 u111 111),(R u127 (R u121 Z3144 121) 127),Z1016⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R Z2325 u111 111),Z3604⟩,⟨(R u78 (R u76 Z497 76) 78),(R u32 Z1513 32),Z2610,Z3996⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2875,Z4122⟩,⟨Z1038,Z2052,(R Z3210 u122 122),Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u78 Z288 78),Z1305,Z2369,Z3756⟩,⟨(R u76 Z595 76),(R u32 Z1620 32),(R u36 Z2655 36),Z4023⟩,⟨Z926,(R u37 Z1907 37),(R u121 Z2943 121),(R Z4155 u120 120)⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1131 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3420⟩,⟨Z380,(R u27 Z1355 27),Z2444,Z3868⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1727 36),(R u37 (R u21 Z2720 21) 37),Z4045⟩,⟨Z972,(R u37 Z1959 37),(R Z3101 u122 122),Z972⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),(R u76 Z2262 76),Z3500⟩,⟨Z459,(R u21 Z1462 21),Z2488,(R Z3914 u120 120)⟩,⟨(R u79 Z761 79),Z1809,Z2812,(R Z4096 u120 120)⟩,⟨Z1023,Z2019,Z3178,Z1023⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1230 u96 96) u120 120),Z2335,Z3639⟩,⟨(R u76 Z501 76),(R u78 Z1532 78),(R (R Z2619 u59 59) u179 179),Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1878 37),(R (R Z2885 u64 64) u184 184),Z4128⟩,⟨(R u21 Z1044 21),(R (R Z2063 u100 100) u120 120),(R u127 Z3246 127),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),Z2152,Z3326⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2373 78),Z3774⟩,⟨(R u76 Z606 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2665,Z4028⟩,⟨Z930,(R u37 Z1913 37),(R u121 Z3027 121),Z4159⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R Z2217 u111 111),Z3449⟩,⟨(R Z403 u80 80),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898⟩,⟨(R u78 Z703 78),(R u114 Z1757 114),(R u101 (R u85 Z2746 85) 101),Z4081⟩,⟨(R Z988 u91 91),(R u37 Z1970 37),(R u57 Z3111 57),(R Z988 u91 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1187 32),Z2276,Z3506⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1490 85),(R u114 Z2580 114),Z3982⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1813 u100 100),(R Z2832 u63 63),Z4100⟩,⟨Z1028,Z2025,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1028⟩⟩,⟨⟨(R u76 Z172 76),Z1235,Z2346,Z3666⟩,⟨Z505,Z1544,Z2630,Z4006⟩,⟨Z883,(R u101 Z1889 101),(R u57 Z2926 57),Z4134⟩,⟨(R u85 Z1060 85),(R u57 Z2074 57),(R u127 (R Z3260 u111 111) 127),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1108 85),(R Z2167 u122 122),Z3352⟩,⟨(R u79 Z334 79),Z1328,Z2383,Z3816⟩,⟨(R (R u76 Z613 76) u80 80),(R u37 (R u1 Z1677 1) 37),(R u114 Z2677 114),Z4032⟩,⟨(R u27 Z944 27),(R u101 Z1935 101),(R u121 Z3039 121),(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1156 85),(R Z2222 u111 111),Z3473⟩,⟨(R u1 Z408 1),(R u76 Z1436 76),Z2475,Z3904⟩,⟨(R u78 Z707 78),(R u36 Z1770 36),(R Z2776 u50 50),Z4085⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1988 101),(R u127 (R u121 Z3132 121) 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1195,(R u37 Z2290 37),Z3522⟩,⟨(R u78 Z491 78),(R u32 Z1501 32),(R (R u114 Z2591 114) u122 122),Z3990⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u36 Z1822 36),(R u127 Z2852 127),Z4118⟩,⟨Z1034,(R u36 Z2030 36),(R Z3205 u122 122),Z1034⟩⟩,⟨⟨Z179,(R u57 (R u27 Z1248 27) 57),Z2358,Z3742⟩,⟨(R (R Z534 u12 12) u15 15),Z1553,Z2642,(R Z4010 u120 120)⟩,⟨(R Z906 u50 50),(R u101 Z1894 101),(R u121 Z2935 121),Z4138⟩,⟨(R u85 Z1065 85),(R u121 Z2096 121),(R u127 Z3291 127),(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2112,Z3317⟩,⟨Z285,(R Z1282 u91 91),Z2366,Z3753⟩,⟨(R u76 Z547 76),(R u32 Z1608 32),Z2652,Z4017⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),Z4151⟩⟩,⟨⟨Z35,Z1128,Z2188,Z3415⟩,⟨(R u79 Z346 79),(R Z1339 u122 122),Z2435,Z3825⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z4041⟩,⟨Z959,(R u101 Z1941 101),Z3097,Z959⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R u76 Z2256 76),Z3493⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),(R (R Z2485 u80 80) u111 111),Z3911⟩,⟨(R (R u78 Z720 78) u80 80),Z1782,Z2799,Z4093⟩,⟨Z1018,Z2011,Z3158,Z1018⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1202 32),Z2329,Z3613⟩,⟨(R u78 (R u76 Z498 76) 78),(R u32 Z1515 32),(R (R Z2615 u59 59) u179 179),Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4124⟩,⟨Z1039,(R (R Z2058 u100 100) u120 120),(R u127 Z3239 127),Z1039⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u78 Z290 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3757⟩,⟨(R u76 Z599 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2656,Z4024⟩,⟨(R u114 Z927 114),(R u37 Z1908 37),(R u121 Z2944 121),Z4156⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1133 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3424⟩,⟨Z386,(R u27 Z1358 27),Z2450,Z3870⟩,⟨(R u78 Z650 78),(R Z1737 u50 50),(R u101 (R u85 Z2736 85) 101),(R Z4046 u120 120)⟩,⟨Z981,(R u37 Z1960 37),(R Z3102 u122 122),Z981⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1171 85),(R u76 Z2265 76),Z3501⟩,⟨Z469,(R u85 Z1475 85),(R Z2511 u50 50),Z3915⟩,⟨(R u79 Z762 79),Z1810,Z2813,Z4097⟩,⟨Z1024,Z2020,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1024⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1232 u96 96) u120 120),Z2340,Z3661⟩,⟨(R u78 Z502 78),Z1533,Z2625,Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),(R u57 Z2923 57),(R Z4129 u120 120)⟩,⟨(R u21 Z1046 21),Z2064,(R u127 Z3252 127),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1104 85),Z2154,Z3327⟩,⟨Z300,Z1315,(R u78 Z2374 78),Z3810⟩,⟨(R u76 Z607 76),Z1659,(R u36 Z2666 36),Z4029⟩,⟨Z936,(R u101 Z1932 101),(R u121 Z3028 121),(R Z4162 u120 120)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1143 21),(R Z2218 u111 111),Z3469⟩,⟨(R Z404 u80 80),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3899⟩,⟨(R u78 Z704 78),(R u114 Z1758 114),Z2753,Z4082⟩,⟨Z989,(R u37 Z1972 37),(R u57 Z3112 57),Z989⟩⟩,⟨⟨(R u1 Z104 1),Z1189,(R u37 Z2278 37),Z3517⟩,⟨(R u78 (R u76 Z486 76) 78),(R u85 Z1493 85),(R u114 Z2586 114),Z3983⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R Z1814 u100 100),(R u127 Z2849 127),Z4114⟩,⟨Z1030,Z2026,Z3198,Z1030⟩⟩,⟨⟨Z173,(R u57 (R u27 Z1239 27) 57),(R Z2353 u14 14),Z3668⟩,⟨Z512,(R u78 Z1545 78),Z2636,Z4007⟩,⟨Z894,(R u101 Z1890 101),(R u57 Z2927 57),Z4135⟩,⟨(R u85 Z1061 85),(R u57 Z2076 57),(R u127 (R Z3261 u111 111) 127),(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1109 85),(R Z2168 u122 122),Z3355⟩,⟨(R u79 Z335 79),Z1331,Z2387,Z3817⟩,⟨(R (R u76 Z614 76) u80 80),(R u37 (R u1 Z1678 1) 37),Z2682,Z4036⟩,⟨(R u27 Z945 27),(R u101 Z1936 101),Z3052,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2250,Z3475⟩,⟨(R u1 Z414 1),(R u76 Z1440 76),Z2478,Z3905⟩,⟨(R u78 Z716 78),(R u36 Z1771 36),(R Z2778 u50 50),Z4086⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),(R u121 Z3137 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1197 32),(R u101 Z2307 101),Z3524⟩,⟨(R u78 Z492 78),(R u32 Z1504 32),(R (R u114 Z2592 114) u122 122),Z3991⟩,⟨(R u32 Z797 32),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2855 u120 120),Z4119⟩,⟨Z1035,Z2031,(R Z3206 u122 122),Z1035⟩⟩,⟨⟨(R u76 Z181 76),(R u57 (R u27 Z1251 27) 57),(R u78 Z2359 78),Z3745⟩,⟨(R u79 (R u76 Z539 76) 79),(R u32 (R u27 Z1554 27) 32),Z2644,Z4011⟩,⟨(R Z908 u50 50),(R u101 Z1895 101),(R u121 Z2936 121),Z4139⟩,⟨(R u85 Z1066 85),(R u121 Z2100 121),(R u127 Z3293 127),(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u21 Z1077 21),Z2117,Z3318⟩,⟨Z286,Z1288,Z2367,Z3754⟩,⟨(R u79 Z551 79),(R u32 Z1609 32),(R u36 Z2653 36),Z4020⟩,⟨(R u114 Z924 114),Z1905,(R u121 Z2941 121),Z4152⟩⟩,⟨⟨(R u1 Z37 1),Z1129,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3417⟩,⟨(R Z349 u69 69),(R Z1340 u122 122),Z2437,Z3854⟩,⟨(R u79 (R u78 Z645 78) 79),Z1712,(R u37 (R u21 Z2716 21) 37),Z4043⟩,⟨Z968,Z1957,(R Z3099 u122 122),Z968⟩⟩,⟨⟨Z87,(R u85 Z1168 85),(R u76 Z2259 76),Z3495⟩,⟨(R u65 Z449 65),(R u21 Z1456 21),(R (R Z2486 u80 80) u111 111),Z3912⟩,⟨(R (R u78 Z721 78) u80 80),Z1785,(R Z2803 u120 120),Z4094⟩,⟨Z1020,(R u36 Z2016 36),Z3167,Z1020⟩⟩,⟨⟨Z139,Z1214,Z2330,Z3632⟩,⟨(R u76 Z499 76),Z1518,(R (R Z2616 u59 59) u179 179),Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),(R (R Z2881 u64 64) u184 184),Z4126⟩,⟨Z1040,(R (R Z2060 u100 100) u120 120),(R u127 Z3241 127),Z1040⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u78 Z291 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3769⟩,⟨(R u76 Z600 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u36 Z2657 36),Z4025⟩,⟨(R u114 Z928 114),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z4157⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1140 21),Z2198,Z3427⟩,⟨(R Z400 u80 80),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3871⟩,⟨(R u79 Z657 79),(R u114 Z1755 114),(R u101 (R u85 Z2742 85) 101),Z4047⟩,⟨(R Z983 u91 91),(R u37 Z1961 37),(R Z3104 u122 122),(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z92 1),Z1180,(R u76 Z2268 76),Z3503⟩,⟨Z479,(R u85 Z1481 85),(R u121 (R u114 Z2516 114) 121),Z3916⟩,⟨(R u79 Z764 79),Z1811,(R Z2827 u63 63),Z4098⟩,⟨Z1025,(R u36 Z2022 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1025⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1233 u96 96) u120 120),Z2341,Z3663⟩,⟨(R u78 Z503 78),(R u78 Z1536 78),Z2626,Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1882 37),(R u57 Z2924 57),Z4130⟩,⟨(R u21 Z1053 21),(R u57 Z2067 57),(R u127 (R Z3258 u111 111) 127),(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1106 85),(R Z2164 u122 122),Z3328⟩,⟨(R u79 Z331 79),Z1316,(R u78 Z2375 78),Z3811⟩,⟨(R u76 Z611 76),(R u37 (R u1 Z1666 1) 37),(R u36 Z2667 36),(R Z4030 u120 120)⟩,⟨(R u27 Z941 27),(R u101 Z1933 101),(R u127 (R u121 Z3036 121) 127),(R Z4163 u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),(R Z2219 u111 111),Z3470⟩,⟨(R Z405 u80 80),(R u76 Z1434 76),Z2472,Z3900⟩,⟨(R u78 Z705 78),(R Z1760 u100 100),Z2767,Z4083⟩,⟨Z990,(R u101 Z1985 101),(R u57 Z3124 57),Z990⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1191 32),(R u37 Z2284 37),Z3519⟩,⟨(R u76 Z488 76),Z1496,(R (R u114 Z2588 114) u122 122),Z3984⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R Z1815 u100 100),(R u127 Z2850 127),Z4115⟩,⟨Z1031,(R u36 Z2028 36),Z3199,Z1031⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1242 57),(R Z2354 u14 14),Z3670⟩,⟨(R u27 Z528 27),(R u78 Z1546 78),Z2639,Z4008⟩,⟨Z897,(R u101 Z1891 101),(R u57 Z2928 57),Z4136⟩,⟨(R u85 Z1062 85),(R u57 Z2080 57),(R u127 (R Z3262 u111 111) 127),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1110 85),(R Z2169 u122 122),Z3359⟩,⟨Z336,(R Z1336 u122 122),(R Z2403 u63 63),Z3820⟩,⟨(R u76 Z615 76),(R u101 (R u65 Z1692 65) 101),(R u114 Z2688 114),Z4037⟩,⟨Z946,(R u101 Z1937 101),Z3087,Z946⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),Z2252,Z3488⟩,⟨(R u1 Z415 1),(R (R Z1442 u91 91) u96 96),(R Z2482 u111 111),Z3907⟩,⟨(R u78 Z717 78),(R u36 Z1773 36),(R u114 Z2796 114),Z4089⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),(R u121 Z3138 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1199 32),(R u101 Z2311 101),Z3525⟩,⟨Z495,Z1507,(R (R u114 Z2593 114) u122 122),Z3992⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2862,(R Z4120 u120 120)⟩,⟨Z1036,Z2035,(R Z3207 u122 122),Z1036⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),Z2361,Z3746⟩,⟨(R u76 Z542 76),(R u32 (R u27 Z1558 27) 32),Z2645,Z4012⟩,⟨Z920,(R u101 Z1896 101),(R u121 Z2937 121),Z4148⟩,⟨(R u85 Z1068 85),(R u121 Z2102 121),(R u127 Z3296 127),(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1078 21),Z2135,Z3319⟩,⟨(R u78 Z287 78),Z1293,(R u78 Z2368 78),Z3755⟩,⟨(R u79 Z556 79),(R u32 Z1614 32),Z2654,Z4021⟩,⟨(R u114 Z925 114),(R u37 Z1906 37),(R u121 Z2942 121),(R Z4154 u120 120)⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1130 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3418⟩,⟨(R Z378 u136 136),(R u27 Z1352 27),Z2439,Z3866⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),Z4044⟩,⟨Z969,Z1958,(R Z3100 u122 122),Z969⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2261,Z3496⟩,⟨Z455,(R u21 Z1461 21),(R Z2487 u80 80),Z3913⟩,⟨(R (R u78 Z723 78) u80 80),Z1808,Z2806,(R Z4095 u120 120)⟩,⟨Z1021,(R u36 Z2017 36),Z3168,Z1021⟩⟩,⟨⟨Z141,Z1220,Z2332,Z3635⟩,⟨(R u76 Z500 76),(R Z1525 u14 14),(R (R Z2618 u59 59) u179 179),Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1875 37),(R (R Z2884 u64 64) u184 184),Z4127⟩,⟨Z1041,(R (R Z2062 u100 100) u120 120),(R u127 Z3242 127),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325⟩,⟨(R u78 Z293 78),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2372,Z3773⟩,⟨(R u76 Z601 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u36 Z2664 36),Z4027⟩,⟨(R u114 Z929 114),(R u37 Z1911 37),(R u127 (R u121 Z3026 121) 127),Z4158⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1141 21),Z2200,Z3428⟩,⟨(R Z401 u80 80),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3872⟩,⟨(R u78 Z702 78),Z1756,(R u101 (R u85 Z2745 85) 101),Z4048⟩,⟨(R Z984 u91 91),(R u37 Z1969 37),Z3105,(R Z984 u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R Z2270 u100 100),Z3505⟩,⟨(R (R Z480 u12 12) u14 14),(R u85 Z1487 85),(R u114 Z2579 114),Z3981⟩,⟨(R u79 Z767 79),(R Z1812 u100 100),(R Z2830 u63 63),Z4099⟩,⟨Z1026,(R u36 Z2023 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z1026⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z1234 u96 96) u120 120),Z2343,Z3665⟩,⟨(R u78 Z504 78),(R u78 Z1543 78),Z2627,Z4005⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z4131⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2070 57),(R u127 Z3259 127),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),(R Z2166 u122 122),Z3351⟩,⟨Z333,Z1325,Z2376,Z3813⟩,⟨(R (R u76 Z612 76) u80 80),(R u37 (R u1 Z1672 1) 37),(R u114 Z2675 114),Z4031⟩,⟨Z943,(R u101 Z1934 101),(R u127 (R u121 Z3037 121) 127),Z4165⟩⟩,⟨⟨(R u65 Z65 65),(R Z1154 u151 151),(R Z2221 u111 111),Z3471⟩,⟨Z406,Z1435,Z2473,Z3901⟩,⟨(R u78 Z706 78),Z1765,Z2768,Z4084⟩,⟨Z992,(R u101 Z1987 101),(R Z3129 u63 63),Z992⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),(R u37 Z2287 37),Z3521⟩,⟨(R u76 Z489 76),Z1500,(R (R u114 Z2589 114) u122 122),Z3989⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u36 Z1819 36),Z2851,Z4117⟩,⟨Z1033,(R u36 Z2029 36),Z3200,Z1033⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1245 57),Z2356,Z3689⟩,⟨(R u27 Z532 27),(R Z1548 u96 96),Z2641,(R Z4009 u120 120)⟩,⟨Z900,(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4137 u120 120)⟩,⟨(R u85 Z1064 85),(R u121 Z2093 121),(R u127 (R Z3263 u111 111) 127),(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),Z2170,Z3412⟩,⟨(R u79 Z343 79),(R Z1337 u122 122),(R (R Z2406 u15 15) u63 63),Z3823⟩,⟨(R (R u76 Z616 76) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u100 100) u120 120),Z4039⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),Z3095,(R u27 Z954 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),(R u76 Z2253 76),Z3489⟩,⟨(R Z429 u137 137),Z1447,(R (R Z2483 u80 80) u111 111),Z3908⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1774 36),(R u114 Z2797 114),Z4090⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z2000 101),(R u127 (R u121 Z3143 121) 127),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1200 32),(R u101 Z2320 101),Z3602⟩,⟨(R u78 (R u76 Z496 76) 78),(R u32 Z1511 32),Z2594,Z3995⟩,⟨Z830,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2869,Z4121⟩,⟨Z1037,Z2046,(R Z3209 u122 122),Z1037⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1271 121),(R u78 Z2362 78),Z3749⟩,⟨(R u79 (R u76 Z543 76) 79),(R u127 (R u79 Z1595 79) 127),Z2646,Z4013⟩,⟨Z921,(R u101 Z1898 101),(R u121 Z2938 121),Z4149⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),Z3302,(R u85 Z1073 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
