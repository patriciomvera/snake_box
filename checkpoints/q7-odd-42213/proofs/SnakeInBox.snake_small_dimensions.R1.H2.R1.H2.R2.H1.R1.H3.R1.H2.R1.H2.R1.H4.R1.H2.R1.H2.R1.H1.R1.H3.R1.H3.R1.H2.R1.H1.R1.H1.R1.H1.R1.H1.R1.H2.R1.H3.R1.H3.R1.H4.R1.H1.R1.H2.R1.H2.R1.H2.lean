import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435915366) (lf 57349) (lf 57349)) (lf 6789194545579406164104) (lf 6375989319) (lf 136904835801273)) (node (lf 79790579942186610048679940) (lf 3288703017) (lf 118761685926086) (lf 3195139)) (node (lf 99516071190675) (lf 12819325083) (lf 140202699612375) (lf 3178845)) (node (lf 14899724442) (lf 6912794631) (lf 1925227) (lf 14362001443))) (node (node (lf 1597587) (lf 1433763) (lf 8781650092566125265038) (lf 16980598971)) (node (lf 13758505101) (lf 1532083) (lf 6241869907) (lf 3211543)) (node (lf 47830433718291) (lf 16980091067) (lf 140752388325584) (lf 3309933)) (node (lf 29140078370853) (lf 5436383241) (lf 15906480301) (lf 13087604776))) (node (node (lf 13221601413) (lf 12684992677) (lf 14295916691) (lf 1153060609606910172)) (node (lf 1771031555610981269512) (lf 846777897163571348) (lf 1567320846287667276) (lf 3309861)) (node (lf 101165338624136) (lf 17114325167) (lf 129757942939812) (lf 116557896908816)) (node (lf 1368103) (lf 1679555) (lf 140203773255855) (lf 136351522422836))) (node (node (lf 13355835527) (lf 11879702695) (lf 990910679573217428) (lf 141304358887615)) (node (lf 12013707411) (lf 12416524441) (lf 16980353229) (lf 3309875)) (node (lf 12684845197) (lf 1630403) (lf 1908841) (lf 126454038577176)) (node (lf 1384489) (lf 7315496973) (lf 1007667) (lf 16913031292)))) (node (node (node (node (lf 548871) (lf 139653412798566) (lf 548871) (lf 548871)) (lf 8560118009301034123400) (lf 6375989263) (lf 136904768684216)) (node (lf 84122371432581) (lf 3288670225) (lf 136903762043093) (lf 3260675)) (node (lf 117110136283283) (lf 9224227824150620029082) (lf 14967038159) (lf 3293533)) (node (lf 2214797329) (lf 98531217821735768159698950) (lf 1007723) (lf 876579))) (node (node (lf 2483101701) (lf 1925307) (lf 663569) (lf 9372081034554964132026)) (node (lf 918828891648401540) (lf 33538661834773) (lf 4501428942933745877018) (lf 3244315)) (node (lf 1253401) (lf 16980091053) (lf 13060772241828601151522) (lf 3342703)) (node (lf 10773132750418740527108) (lf 57179973910536) (lf 8523735143) (lf 11275165736))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 8043744303020015894674) (lf 1153060608667254972)) (node (lf 114908697059465) (lf 12819308723) (lf 139103053766869) (lf 3227943)) (node (lf 118759605084296) (lf 4094042145) (lf 495453140528414790) (lf 15771762704)) (node (lf 10846892702916925472774) (lf 1794255) (lf 1144045712696787118) (lf 14228676692))) (node (node (lf 22541129293831) (lf 12819226791) (lf 1761367) (lf 1153061709118554334)) (node (lf 1220629) (lf 136901614280857) (lf 12913288357382577635406) (lf 3350935)) (node (lf 14832607381) (lf 5704884293) (lf 8121032807) (lf 138548666662936)) (node (lf 468400752277356552) (lf 14027432077) (lf 67076786634802) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 16913358972) (lf 1106053) (lf 1106053)) (lf 483375) (lf 14966989007) (lf 8389615707)) (node (lf 756688309476966532) (lf 97318457409704) (lf 136903762043033) (lf 3350935)) (node (lf 99516071190661) (lf 68723570860085) (lf 17248805081) (lf 3277151)) (node (lf 319523) (lf 127008023044231) (lf 2056427) (lf 16643981347))) (node (node (lf 4630683653) (lf 4094042157) (lf 1728595) (lf 68727664902236)) (node (lf 113809185431687) (lf 32988906012692) (lf 16846119067) (lf 3211553)) (node (lf 18143619751945) (lf 8523341871) (lf 15906709701) (lf 3219847)) (node (lf 99517145063557) (lf 876621) (lf 8523735087) (lf 139649252048936))) (node (node (lf 4764803079) (lf 3288719399) (lf 50583239802900) (lf 69826438225983)) (node (lf 936845489248256140) (lf 104465954128038) (lf 16980353237) (lf 3162411)) (node (lf 1532059) (lf 4161142816) (lf 131407277777095) (lf 10200834072)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 7315529777) (lf 15436636262))) (node (node (lf 2751537159) (lf 16040583343) (lf 51682885648406) (lf 1148555359906676926)) (node (lf 29138736029701) (lf 4094124083) (lf 17114587355) (lf 3342661)) (node (lf 120958896783500) (lf 13758931077) (lf 8121032745) (lf 12080021539)) (node (lf 97318121824393) (lf 15906611405) (lf 1859795) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 16040714439) (lf 8255135803)) (node (lf 1207006484530044932) (lf 11289668610479358230546) (lf 16711884953) (lf 3227925)) (node (lf 14295408773) (lf 68723570810925) (lf 17248755921) (lf 3228003)) (node (lf 1368227) (lf 1035945575395639430) (lf 7315497005) (lf 17046683683))) (node (node (lf 11074084997) (lf 7315365933) (lf 6107619411) (lf 141304224768237)) (node (lf 13892706439) (lf 103916265447573) (lf 68725718556749) (lf 3178789)) (node (lf 17593863929864) (lf 17114325179) (lf 129757943185604) (lf 92368640737296)) (node (lf 12148121765) (lf 745539) (lf 110621361574202983892762670) (lf 117659824472116))) (node (node (lf 9597689991) (lf 7449468967) (lf 121510599237781) (lf 69826371108926)) (node (lf 1543675923) (lf 12752142502) (lf 2072797) (lf 3309867)) (node (lf 14698373275) (lf 581699) (lf 1071984270166999238) (lf 10201096216)) (node (lf 11745419399) (lf 7315529805) (lf 60480119504944) (lf 1925315))) (node (node (lf 22541666230281) (lf 3288719401) (lf 119311441748167) (lf 17249050873)) (node (lf 10182836929063844724740) (lf 4501284810151336230938) (lf 1827031) (lf 3244363)) (node (lf 14966841499) (lf 5839118407) (lf 15638257833) (lf 1335363)) (node (lf 101716705222821) (lf 1695823) (lf 2039929) (lf 15772336214))))) (node (node (node (node (node (lf 155653) (lf 15772467302) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 7449731143) (lf 140754200363224)) (node (lf 84122371432583) (lf 401453) (lf 122060287959238) (lf 3219847)) (node (lf 117108257235091) (lf 16845889723) (lf 14967070935) (lf 3195229)) (node (lf 122058542629006) (lf 56630687948871) (lf 893035) (lf 14362632278))) (node (node (lf 873787397950718084) (lf 1532079) (lf 1712209) (lf 17114816731)) (node (lf 112711552868493) (lf 1466515) (lf 8255152219) (lf 3227927)) (node (lf 47830433718279) (lf 12685058221) (lf 140752388292816) (lf 3342701)) (node (lf 29139809902597) (lf 57179973926980) (lf 139104127393965) (lf 116559507521576))) (node (node (lf 11074183301) (lf 11611185293) (lf 14698602707) (lf 1153060609606910140)) (node (lf 2951695242168969052168) (lf 828761849185206420) (lf 14832853205) (lf 3326245)) (node (lf 118757524668552) (lf 4228358193) (lf 1892455) (lf 117657408552976)) (node (lf 25841275035655) (lf 1794253) (lf 1144045712696983758) (lf 138550545711156))) (node (node (lf 13356032135) (lf 12819243183) (lf 972894631594852500) (lf 141304358756543)) (node (lf 14161191059) (lf 16711622825) (lf 1826911) (lf 3277117)) (node (lf 14832328845) (lf 1728707) (lf 8121032807) (lf 10201423896)) (node (lf 468400752277372964) (lf 14027432133) (lf 811091) (lf 17046683715)))) (node (node (node (node (lf 286739) (lf 16643981419) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 7449731087) (lf 1153058409375531192)) (node (lf 92918464454789) (lf 401425) (lf 119311441764505) (lf 3293443)) (node (lf 10268876933) (lf 1548349) (lf 17114587351) (lf 3342685)) (node (lf 158331889188880) (lf 127008023109831) (lf 1941739) (lf 1925155))) (node (node (lf 4630585349) (lf 1053944579064430754) (lf 14027448465) (lf 2072701)) (node (lf 1171471) (lf 29140480991253) (lf 14967087323) (lf 3277083)) (node (lf 18143619768341) (lf 1135011022429913260) (lf 1892579) (lf 3252619)) (node (lf 99517413531813) (lf 647245) (lf 7449927759) (lf 15771959336))) (node (node (lf 1105927) (lf 15906218125) (lf 1744981) (lf 2089087)) (node (lf 792713258540826760) (lf 12416606375) (lf 14832853205) (lf 3260711)) (node (lf 155035032051730) (lf 34088887386144) (lf 495453140528414758) (lf 136349106503696)) (node (lf 10847144904496058220550) (lf 1925327) (lf 7449976913) (lf 14362001475))) (node (node (lf 1140924423) (lf 11745419407) (lf 52232641470487) (lf 1153061709118554302)) (node (lf 29138736029715) (lf 136901614182553) (lf 1576312102422495310) (lf 3178821)) (node (lf 103364428988556) (lf 5704818693) (lf 66527500754985) (lf 139648178307096)) (node (lf 97318121824421) (lf 14832738501) (lf 2056419) (lf 14227955796)))) (node (node (node (node (lf 1204357) (lf 17046683755) (lf 1204357) (lf 1204357)) (lf 483363) (lf 16040730831) (lf 8389615675)) (node (lf 756688309946753158) (lf 1466419) (lf 16711885013) (lf 3211529)) (node (lf 117108257235077) (lf 4094074925) (lf 14832836817) (lf 3318163)) (node (lf 417827) (lf 1035945575865442498) (lf 1941613) (lf 16644333688))) (node (node (lf 4630814725) (lf 7315267629) (lf 5839167571) (lf 68727664902204)) (node (lf 11745239183) (lf 29140413874196) (lf 9224371956933029675162) (lf 3244321)) (node (lf 17593863946260) (lf 1432213954964701230) (lf 15906709669) (lf 83572547584016)) (node (lf 12148088997) (lf 647235) (lf 7449731119) (lf 12080144436))) (node (node (lf 2617434119) (lf 4228259887) (lf 46734747664404) (lf 69827176546398)) (node (lf 936845489248256136) (lf 12752191666) (lf 1810645) (lf 3195179)) (node (lf 1794203) (lf 4026925088) (lf 131407277777063) (lf 10939990040)) (node (lf 11342766215) (lf 1679437) (lf 60480388137040) (lf 876611))) (node (node (lf 22541666164741) (lf 16040452239) (lf 47834259308566) (lf 141304359002361)) (node (lf 46730922074117) (lf 4228341811) (lf 1827035) (lf 3293511)) (node (lf 120958896734348) (lf 14295801989) (lf 860201) (lf 12080930868)) (node (lf 128104984289447) (lf 14832738445) (lf 1859763) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 13893165199) (lf 114248139091603012690067514)) (node (lf 9731940485) (lf 1482931) (lf 1117012018962530456) (lf 3277077)) (node (lf 14295670933) (lf 11658900734477227950124) (lf 1153043565163249872) (lf 3309923)) (node (lf 1466531) (lf 5436399685) (lf 13429788191944845393964) (lf 17046986878))) (node (node (lf 13221568645) (lf 11879686309) (lf 5839151123) (lf 139105067180253)) (node (lf 13892968591) (lf 101716973625493) (lf 12839492372788973043788) (lf 3195173)) (node (lf 101715094446217) (lf 1564847) (lf 129757943185572) (lf 98965710602256)) (node (lf 11611185285) (lf 876635) (lf 140203773452495) (lf 126455917625396))) (node (node (lf 11208302727) (lf 4228243471) (lf 119311307415701) (lf 141304358985967)) (node (lf 3422724115) (lf 12416622761) (lf 139103053717709) (lf 3326251)) (node (lf 10403094669) (lf 680003) (lf 1071984270166999206) (lf 13087473688)) (node (lf 15503581351) (lf 6241755205) (lf 59380607877168) (lf 16643981379))) (node (node (lf 1677860873) (lf 3288719401) (lf 122610110881991) (lf 141304291885304)) (node (lf 10182981044251920580612) (lf 12819341499) (lf 17114587343) (lf 3260747)) (node (lf 14966841487) (lf 6912860231) (lf 136904835915945) (lf 1597603)) (node (lf 101716168319113) (lf 5436465223) (lf 141303956185305) (lf 136353804124246))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 8560081976655523119240) (lf 5302181903) (lf 140754200363192)) (node (lf 92918464454791) (lf 3288670225) (lf 122060220809414) (lf 3227907)) (node (lf 12147925139) (lf 12550824091) (lf 17114587355) (lf 3244381)) (node (lf 14899724430) (lf 56630151012359) (lf 909419) (lf 15435874339))) (node (node (lf 1089541) (lf 1925295) (lf 663631) (lf 17114816699)) (node (lf 11610988677) (lf 1482805) (lf 6376087635) (lf 3277079)) (node (lf 1252013892092182534) (lf 139100905971885) (lf 140752254075088) (lf 3162479)) (node (lf 29140078338053) (lf 57179302821896) (lf 1135037413930401964) (lf 117659019165736))) (node (node (lf 13221666949) (lf 15906218149) (lf 14430134419) (lf 1153060609606779068)) (node (lf 2951695242168969035784) (lf 846776247694688404) (lf 16980353243) (lf 3162407)) (node (lf 118759605084308) (lf 4228358177) (lf 61029808365607) (lf 126453501706256)) (node (lf 56628003282983) (lf 1925325) (lf 1144045712696983726) (lf 139650057355316))) (node (node (lf 891803995215036551) (lf 11879702671) (lf 990909030104334484) (lf 140204578824415)) (node (lf 14161240211) (lf 16711622809) (lf 69825364451415) (lf 3211583)) (node (lf 14832607387) (lf 1859779) (lf 860263) (lf 15771828248)) (node (lf 468396903785332744) (lf 14832771277) (lf 811059) (lf 17047249022)))) (node (node (node (node (lf 548883) (lf 16644923512) (lf 548883) (lf 548883)) (lf 385069) (lf 4058707078566841466894) (lf 2056315)) (node (lf 92919001325701) (lf 97318524493969) (lf 16711885015) (lf 3318163)) (node (lf 12147957909) (lf 4094124085) (lf 17114587343) (lf 3211615)) (node (lf 1335331) (lf 118211393151111) (lf 1958123) (lf 1335403))) (node (node (lf 1409392645) (lf 1417261) (lf 14027432081) (lf 68727732019261)) (node (lf 9731956871) (lf 33538661720085) (lf 16846151899) (lf 3293467)) (node (lf 13745439023113) (lf 1564735) (lf 15906660517) (lf 3162491)) (node (lf 95119098552453) (lf 630851) (lf 7449927727) (lf 136350717116456))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 51132995510293) (lf 69827243663455)) (node (lf 936828446616682632) (lf 12819308711) (lf 16980353243) (lf 3309863)) (node (lf 155037179535378) (lf 4161241136) (lf 468430992672604198) (lf 138548129792016)) (node (lf 10847144907794593103878) (lf 1794243) (lf 7449976881) (lf 14362894422))) (node (node (lf 22541666164743) (lf 16040452263) (lf 52232641372183) (lf 1153061709118423230)) (node (lf 46730922074131) (lf 1116994424494424216) (lf 1576329145188302926) (lf 3227973)) (node (lf 120956615032972) (lf 11953868503918561476612) (lf 7047274537) (lf 11274616867)) (node (lf 101716168335525) (lf 15906480325) (lf 2056403) (lf 15772319828)))) (node (node (node (node (lf 1335429) (lf 17047576702) (lf 1335429) (lf 1335429)) (lf 876603) (lf 14027448463) (lf 8523833435)) (node (lf 756688309946753156) (lf 3959857203) (lf 14564368537) (lf 3178765)) (node (lf 117110136316053) (lf 8389107765) (lf 17248788697) (lf 3342687)) (node (lf 811043) (lf 963883583311200390) (lf 8389501005) (lf 16912449571))) (node (node (lf 9463472261) (lf 4094009381) (lf 6107603027) (lf 68727664771132)) (node (lf 13892722831) (lf 32988905898004) (lf 1810525) (lf 3293473)) (node (lf 13745371906056) (lf 1564859) (lf 15637979301) (lf 9663963152)) (node (lf 11342749829) (lf 745551) (lf 69826438291535) (lf 13087703092))) (node (node (lf 4764917767) (lf 7449485359) (lf 50583239688212) (lf 69827176546366)) (node (lf 936845489248239752) (lf 12349489318) (lf 16980353229) (lf 3244331)) (node (lf 12550627475) (lf 1597507) (lf 128108608413863) (lf 92369177608216)) (node (lf 15503532199) (lf 5436448837) (lf 60480388137008) (lf 1925187))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 51682885550102) (lf 17249067261)) (node (lf 46732801155093) (lf 8254906427) (lf 14967038159) (lf 3162443)) (node (lf 12819062927) (lf 954875284410613892) (lf 8121032745) (lf 548899)) (node (lf 128105521160359) (lf 15906480269) (lf 1728691) (lf 126458199326806)))) (node (node (node (lf 1597575) (lf 1532077) (lf 16040845519) (lf 17114833147)) (node (lf 95117487743109) (lf 12550840499) (lf 1794139) (lf 3293461)) (node (lf 117110136283269) (lf 12685107381) (lf 122060556402896) (lf 3342691)) (node (lf 1859747) (lf 4765294601) (lf 16980484301) (lf 98967321215016))) (node (node (lf 10000375941) (lf 12685025453) (lf 14430150867) (lf 139105067180221)) (node (lf 927837190414786694) (lf 103915996881045) (lf 1567303803656110156) (lf 3227941)) (node (lf 119307280490633) (lf 17114325167) (lf 127558517031076) (lf 9664225296)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 140203773452463) (lf 12080472116))) (node (node (lf 13355786375) (lf 7449600047) (lf 121510330671253) (lf 141304358985919)) (node (lf 3422740499) (lf 12416622745) (lf 14832804045) (lf 3227955)) (node (lf 12684845205) (lf 811075) (lf 1044962122311188646) (lf 116558433779736)) (node (lf 15503515783) (lf 7315497029) (lf 1007715) (lf 16644595832))) (node (node (lf 2751602697) (lf 401455) (lf 999917878962176198) (lf 3162371)) (node (lf 10182981059645083369476) (lf 12685107355) (lf 1827023) (lf 3293515)) (node (lf 12751945870) (lf 6912925767) (lf 16712016041) (lf 14227767331)) (node (lf 128105521225897) (lf 6376005711) (lf 141303956185273) (lf 138552827412566))))) (node (node (node (node (node (lf 286727) (lf 138553901154406) (lf 286727) (lf 286727)) (lf 8560118005452542083208) (lf 7449862223) (lf 140754200232120)) (node (lf 92919001325703) (lf 401449) (lf 14564384981) (lf 3252619)) (node (lf 14295408787) (lf 16845856923) (lf 140202699579599) (lf 3277149)) (node (lf 122058542629006) (lf 56630687883271) (lf 876643) (lf 15436374118))) (node (node (lf 1409359877) (lf 1532067) (lf 663629) (lf 16846119099)) (node (lf 13758734477) (lf 33538661834789) (lf 8255168603) (lf 3293463)) (node (lf 1252047976952643590) (lf 16980091061) (lf 1859683) (lf 3285391)) (node (lf 10773096719422698307588) (lf 57179973926920) (lf 1957999) (lf 126455112319016))) (node (node (lf 13221798021) (lf 12684992653) (lf 14698569875) (lf 1139548160517701820)) (node (lf 114908697059469) (lf 846777897163456660) (lf 1810651) (lf 3211559)) (node (lf 972878684850651272) (lf 4228259873) (lf 61029808136231) (lf 9664552976)) (node (lf 56627600613383) (lf 1695939) (lf 1076488969238724782) (lf 14227767363))) (node (node (lf 1122313) (lf 16040468655) (lf 990910679573102740) (lf 140204578824383)) (node (lf 945853788618653843) (lf 101716973658265) (lf 69825364418639) (lf 3277119)) (node (lf 12684796045) (lf 1613893) (lf 7047274537) (lf 136349643374616)) (node (lf 468400752277372936) (lf 15906513101) (lf 679987) (lf 117661971955796)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449643) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 14027448519) (lf 8523849851)) (node (lf 92919001391241) (lf 97318390276241) (lf 14564384921) (lf 3326211)) (node (lf 14295441557) (lf 8389107771) (lf 14967054545) (lf 3244383)) (node (lf 303139) (lf 127007486173319) (lf 1925347) (lf 1925283))) (node (node (lf 2483200005) (lf 3288703013) (lf 114912791199888) (lf 68726792364093)) (node (lf 96216999387271) (lf 32988906012708) (lf 14698569883) (lf 3178785)) (node (lf 18143619768329) (lf 8523341883) (lf 15235326117) (lf 3187075)) (node (lf 11611218085) (lf 745549) (lf 8523735119) (lf 138549740404776))) (node (node (lf 2617319431) (lf 1433647) (lf 50583239802948) (lf 69827243532351)) (node (lf 7674638247921714299016) (lf 12819259559) (lf 14832804045) (lf 3326247)) (node (lf 1269907) (lf 4161241120) (lf 495453140528185382) (lf 139647641436176)) (node (lf 11745435815) (lf 1925339) (lf 7315726385) (lf 15435874371))) (node (node (lf 1677795335) (lf 12819226767) (lf 51682885648454) (lf 1153061708313116862)) (node (lf 46732801122323) (lf 4228358203) (lf 14967070935) (lf 3293509)) (node (lf 120958896783508) (lf 14295867589) (lf 991337) (lf 11275624488)) (node (lf 101716705222823) (lf 13758931085) (lf 2056371) (lf 136353669906516)))) (node (node (node (node (lf 1597573) (lf 138555109113976) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 14966972615) (lf 8523833403)) (node (lf 1155085) (lf 3557187603) (lf 136903762026649) (lf 3178773)) (node (lf 12147925125) (lf 8389107757) (lf 17248788689) (lf 3162467)) (node (lf 1351843) (lf 1035941177349128326) (lf 8389500973) (lf 16912769148))) (node (node (lf 10000343173) (lf 7315234853) (lf 5704933395) (lf 68726725247036)) (node (lf 11745222791) (lf 103916265447589) (lf 68725718605909) (lf 3326241)) (node (lf 17593863946248) (lf 17114325179) (lf 15906414757) (lf 10939924496)) (node (lf 99517413499013) (lf 876623) (lf 69826438291503) (lf 116560312827956))) (node (node (lf 4765048839) (lf 4228243495) (lf 117112149942421) (lf 69827176415294)) (node (lf 1204243) (lf 12752191654) (lf 1810637) (lf 3260715)) (node (lf 14698111123) (lf 565315) (lf 131407143297191) (lf 98966247473176)) (node (lf 127004935774343) (lf 6241787981) (lf 495455339618631728) (lf 1597547))) (node (node (lf 2751537157) (lf 1450033) (lf 122610110882003) (lf 17249067257)) (node (lf 46732801122309) (lf 3959840795) (lf 17114587351) (lf 3195211)) (node (lf 14966546575) (lf 1630279) (lf 16712016103) (lf 1597475)) (node (lf 128104447402121) (lf 8707854109071898083468) (lf 137454121795762) (lf 14362173526)))) (node (node (node (lf 1335443) (lf 1925293) (lf 16040714383) (lf 16980599003)) (node (lf 11611021453) (lf 12148170899) (lf 6376104027) (lf 3162391)) (node (lf 7822230218758660702340) (lf 139100906021045) (lf 140752388325592) (lf 3260781)) (node (lf 1351717) (lf 5436399625) (lf 16980484269) (lf 11274838056))) (node (node (lf 11074117765) (lf 15906250925) (lf 14698586323) (lf 141304224653501)) (node (lf 1187857) (lf 846777897163571364) (lf 1567320846287716428) (lf 3260709)) (node (lf 119309428007061) (lf 2089151) (lf 129757540286628) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 1695949) (lf 131407143362735) (lf 15772057652))) (node (node (lf 11208351879) (lf 4058562945784431820814) (lf 990910679573217476) (lf 141304358887647)) (node (lf 10403094675) (lf 16711622837) (lf 16980353237) (lf 3277107)) (node (lf 14832328853) (lf 1614019) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 1007699) (lf 16912449603))) (node (node (lf 2751668233) (lf 3288703017) (lf 122060287959250) (lf 3187075)) (node (lf 10268876947) (lf 16845873339) (lf 2089183) (lf 3342667)) (node (lf 14899429518) (lf 5839052807) (lf 136355080093864) (lf 14228414548)) (node (lf 128105521160329) (lf 7449747535) (lf 141303956054201) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba30dc5890c35 0x137c323481d86fa 0x208614d82d2903f 0x11c2411c60f0cad) (w 0x177c22748258866 0x177c32b48278c62 0x98c27e81849053 0x20b607a82b09057)) (q (w 0x11d2417c50708f9 0x9cc05e483186fa 0x20d62f9855a9067 0xb1241bc5a90ca9) (w 0x17b433448398366 0x13f427983d09077 0x20fe2f38470907b 0x1902420c5ed08c1))) (q (q (w 0x10cc22848438c3a 0x53c082816a908b 0x1b2e39386ca908f 0x1f14424c6731085) (w 0x1182425c7c10f86 0x1cc437b484d822a 0x1c7e393871e909f 0x1912428c4950f45)) (q (w 0xba43d648538c3a 0x158c2ec42e785ce 0x215619f82d685d3 0x11fa42bc33f05a5) (w 0x177c329485989f2 0x1f0242ec46f10b7 0xb9e173879d05d6 0x215a42fc61d0c85)))) (q (q (q (w 0x19d442948618536 0x2196350812490c7 0x1bf2346c68d0d4d 0x85c1de86d90e26) (w 0x219e0e982d48d4f 0x1016202840b10b9 0x1b6a205c32d05a5 0x118236dc2170d22)) (q (w 0x74c16b4869887a 0x21b6193864490d7 0x1a8a437c50b08fd 0x43c3db48718e56) (w 0x137c2304873821a 0xb74170879c90eb 0x1a8c395870e90ef 0x1c3e11d822a8d47))) (q (q (w 0x1f763c987dd0045 0x114a43cc2e10f51 0xc9c160487b8866 0x21fe0e782d690fb) (w 0x120219bc3370455 0x17d416a48818bea 0x221630f84b29107 0x114a443c29305a9)) (q (w 0x1b6410b48898bce 0x222e26c85248db3 0x21b2446c5a90cb1 0xfac1e8488f89b2) (w 0x148c29284170956 0x111c0ab84b29123 0x6640cd82d482af 0x21f614d887c888f))))) (q (q (q (q (w 0x14ea449c28706a1 0x12d431a48958b26 0x22663078634912f 0xf8c44dc3e70a71) (w 0xb9416f8756913b 0x22861b7845e913f 0x18d2451c3151131 0x67c0f148a5862a)) (q (w 0x22a61b383a2914f 0x19a2455c2cd0cdd 0x1f439948ad8c3a 0x22c63958684915f) (w 0xdb2459c00f0daa 0xef437a867f0dd6 0x14f412285a4916b 0xc9411548b78a72))) (q (q (w 0x22ee2c985da9173 0x1be245cc31f1171 0x22c61de800f1162 0x219245ec5930c65) (w 0x1a0e00786810d06 0x22da45fc3150c65 0xa6c16148c186e6 0x231611f853a9187)) (q (w 0x12ca463c1530965 0x14ea464c153099a 0xca411548cb8b3a 0x1141fb43218642) (w 0x6cc29d48cd8b46 0x1a3e348868e919f 0x18c2348c29f01cd 0x9041154895912a)))) (q (q (q (w 0x208416182c1066a 0x41401148d18536 0x227c14d82c1022e 0x234e18583150eae) (w 0x189c46ac2a10bed 0xa8411548d78886 0x236e307863091b3 0xd4a46ec61f0bed)) (q (w 0xd841ca48df850e 0x19bc23d860291c3 0x22aa471c605059a 0x238c3028395082e) (w 0x15542ab806306c2 0x22ae312822a872b 0x79a471c31506a5 0x1fc2b988e5850e))) (q (q (w 0x23a62cb863291cf 0x1ec2475c57303cd 0x1a1400748ed91ce 0x5440c046858d0e) (w 0x23be1ee86308d0f 0x6640ed88d905a5 0x23ce14d82be91e3 0x19520e8c1d10455)) (q (w 0x22cc10b48f5865a 0x23de03f83a69167 0x230a47cc1b911e5 0x178415848fb85be) (w 0x229418a80f511fb 0x85a480c79d11ff 0x1fc1d246d58daa 0x1be637c83bc9207)))))) (q (q (q (q (q (w 0x2416191831d0455 0xb12483c5df0c69 0x231a484c86d0bde 0x14ea485c6230a0a) (w 0x2224159490d8b42 0x242488c0f5121f 0xa2c1a849138072 0x245e12082c0922b)) (q (w 0x5ca48cc0f50565 0xb7c479491b8136 0x247e2cf8646923b 0x248603f807b0e71) (w 0x14ea491c2df1041 0xd9c22949258b3e 0x24a62f08656924f 0x19f633f867d001d))) (q (q (w 0x246233fc5911155 0x23b2455c18f0326 0x54c1e8492b83aa 0x24be30e866a925b) (w 0x24c607484b508c1 0x14f2499c43d08fd 0xa1c471493586e6 0x24e619f8670926f)) (q (w 0x5ba45ec3151179 0xa2c1a9493b829e 0x24fe04f80d0927b 0x250615885e10c69) (w 0xb4a0f5c1eb0a75 0xdcc23349438526 0x110415185f6928b 0x25260a780e6928f)))) (q (q (q (w 0x252e22082a3020e 0x18224a6c3390ce1 0x254624b894f85ca 0x5ba4a9c0890199) (w 0xc142fb495582a6 0xc643194305860e 0x19c0a043078b2e 0xef4427870c92af)) (q (w 0x254e04d8952909f 0x253217ec2fd0655 0x9ac05e494d8c4a 0x256e0a7817e92b3) (w 0x253a4aec28506a5 0x6f4161495f8922 0x258e172860492c3 0x258c1ca892b0ed5))) (q (q (w 0x24b21cac5550382 0x20f40c281810836 0x13e428e492b86c2 0x23ae03f88ea925b) (w 0x23b60ea81c111d9 0x258e29e83ed0a75 0x23b43b58499129d 0xd9c23348ed8aaa)) (q (w 0x259e207851c92cb 0x176a4b4c07f03cd 0x19dc476496b8852 0x178c2a44395872a) (w 0x10a41d348ed88e6 0x25be05980d292db 0x15724b8c5a90ca5 0x25d62bb89738a56))))) (q (q (q (q (w 0x11f24bbc09f02e5 0x13bc23e497989ea 0x1114240497b8886 0x25fe27f866c92fb) (w 0xb524c0c3670a7d 0x10642e4498380c6 0x261e1218172930b 0x26262da85b70d4d)) (q (w 0x77a4c5c52b0ab5 0x17d444182d304d2 0x263e02d8148931b 0x194a4c8c5dd0a91) (w 0x1efc41e49938c1e 0x13e4291483d8f6a 0x265e263851e932b 0x14d4231499989de))) (q (q (w 0x266e1bb855e8a6b 0x26760a480370289 0xea24cfc5770c11 0x268e03e89a18852) (w 0xb424d2c0b304e9 0x136432249a783b6 0x26ae0a883089353 0x5ba4d6c4871265)) (q (w 0x164c29f49af82a2 0x1fa421987f49363 0x1c3e131870e9367 0x264a4dac05d0ab9) (w 0x14ac2af49b78b52 0x1a3e347800e9373 0x14fa4ddc4f70905 0x1f41d449bd847e)))) (q (q (q (w 0x27060ee82d4937f 0x153a4e1c37d08e5 0x2cc0c249c586fa 0xcde19e8336938f) (w 0xb524e4c26d05a1 0x272e14d882104d2 0x273621485a90bb1 0xb5a48bc9170585)) (q (w 0x27460e089cf865a 0x19c24e9c5a90ba9 0xcb416849d58b4e 0xb5c135818493af) (w 0xcdc41049d98676 0x277601f817293b7 0x277e2c9860d0c8d 0x32a468c9cb11a1))) (q (q (w 0x17da4f0c05b00be 0x14ac2ac49e381c6 0x279e01d846293cb 0x19524f4c5310c81) (w 0x17ac29f49eb8c1e 0x19b24f7c64113db 0x27c633f822b0672 0x2562419c41f1065)) (q (w 0x1644314495980be 0x170e2c685c28c53 0x17122e3c58d0b8d 0xd841c945c58b1a) (w 0xe5e1b083968727 0xdd2224c3630891 0x6640ef437586be 0xe661b0839883bf))))))) (q (q (q (q (q (q (w 0x16922e4c58d0b91 0x65c0df45a58b16 0x1c3e0cb870e837f 0x166a4c2c58d1309) (w 0x6440e5459b8b06 0x7260c881c88397 0xa620e6c1910399 0xd5c1b642998326)) (q (w 0xe261ac838886db 0x14a22dcc5850b71 0x63c0d345298b0e 0x6a60c781a8834f) (w 0x1012448c35f1121 0x16144c4440589ce 0x20ae132882a9313 0x2732469c75b11a5))) (q (q (w 0x1a2c00749cd8aca 0x1a06340800e8d17 0x85a007c689001d 0x1b4c10b46898da2) (w 0x85e36b82168da3 0xa62369c6dd0531 0x1b8414c46d78dbe 0x1b7637a83bc8533)) (q (w 0xef236fc6f70779 0x1bf41de46e18df6 0xef637f83bc8deb 0x14a237bc7190a51) (w 0x1c6c29446fb8e3a 0x14a638b85288dfb 0x1a7a30dc72d0c35 0x1cbc362469f8e5e)))) (q (q (q (w 0x1bfe39787248d8b 0x1b72344c72f0d11 0x1cbc29446dd8e5e 0x186e397861a8a53) (w 0x1c0a35dc7310d75 0x1cc434047038e62 0x1b4639886d08d03 0x1a6236fc7310dbd)) (q (w 0x1cac35e46998e56 0x1b2639586c88d7b 0x1b4a376c72b0dd9 0x1cac37b46d38e56) (w 0x1afe39386be8def 0x85a007c727001d 0x1c9c37042178e4e 0x1a76389869c8dc3))) (q (q (w 0x1ad2356c7130d59 0x1c4c37746b58e26 0x1bce38986f28ddf 0x1a2a384c7130e11) (w 0x1c4c37a468b8e26 0x1b0e37486c28deb 0x1ada367c6e90d9d 0x1f6401146b78dd2)) (q (w 0xf1e1e380228dd3 0x8a1b1c3630045 0x1ddc011435f86be 0x1c5e3eb80228e27) (w 0x8a1aac3550045 0xd94011436186c2 0xf061e0802286cb 0x8a1e6c3cd0045))))) (q (q (q (q (w 0x1f2401147198f42 0x1c763f080228e37 0x8a392c7e50045 0x1f4401147278f9a) (w 0x1cb63ad80228e57 0x8a397c7b50045 0x841e840238e7e 0x1cc63bd83d08043)) (q (w 0xf4200bc01707a1 0x1e3c398401d803a 0x1ba63c786e887a3 0x1c5a389c18d0e25) (w 0x1de41aa47178f1a 0xd960ce836486ab 0x1bf237dc1950df5 0x65429446fd832a))) (q (q (w 0x1bde0ca86f68a53 0x1c6a38cc76f0e31 0x1e5c38e471b8efe 0x1c963cd87248e3b) (w 0x1caa393c7830e4d 0x1d4c396472b8f0e 0x1cbe3b9872e8e5b 0xb5a011c7370045)) (q (w 0x15cc4d1473191e2 0x1cfe3a988d28e6f 0x22ca3adc5e50565 0x68c3bbc297052a) (w 0x1f723bdc2b50562 0x203400b801d0042 0x1ed60ea855c8f43 0x1f2627884fb0039)))) (q (q (q (w 0xb0a3e6c2490c89 0xb4a3e8c1b3053e 0xdf43dd47d7866e 0x10ec1bf86848fb3) (w 0x1eea3f0c47108ea 0x6c416147e58b52 0x74c1b148d38536 0x11041af48f19106)) (q (w 0x25aa4d1c467109a 0x7542ad496b8ade 0x27d61b3846493e7 0x22c24fbc043057d) (w 0xac24fcc437086a 0x71c45948899112 0x187433649fb838a 0x27fe2d385d493fb))) (q (q (w 0x28060cf81c103c5 0x1202501c1050e35 0xa744d54a058bda 0x160c2c285d4853b) (w 0x6440c781e2940f 0x140c22188c89413 0x111407348c98c3e 0xa7e082814f053e)) (q (w 0x1a92505c04b06c9 0x166a506c127001e 0x1142390c6f50e42 0x19c0f44a0f886a) (w 0xc6c10b86e29423 0x1b8e05681848637 0x1912509c4e30cad 0x26c06a4a1587e2)))))) (q (q (q (q (q (w 0x5c00e8724942f 0x12d42284a19902a 0x28762c985d29437 0x32a50fc5a90a91) (w 0x174a510c0ad013e 0x174a511c5830b0a 0x18cc4074a258b52 0x1182513c5830b12)) (q (w 0x16243184a2981d2 0x28b628484829457 0x1952517c6130c69 0x113a518c25304aa) (w 0xb12519c35b06ae 0xddc1d34a358536 0x269619d89a4946f 0x1b5251cc33f13f9))) (q (q (w 0x17a251dc2f30da6 0x160c5154a3d85e2 0x6440c781e49457 0x29061188636947f) (w 0x1532521c30f145d 0x3cc09c4a4580aa 0x101c2a44a4780e6 0x29160298a449493)) (q (w 0x292e2c485850ca5 0x293619786170cad 0xd3a527c43d08c9 0x11c1af4a51865e) (w 0x295603f813894a7 0x290252bc1db05b1 0x47438e4a418466 0x296e0ee82d894b3)))) (q (q (q (w 0x297621e811b08c9 0x294a52fc32d0cad 0x185c32a4a53832e 0x298e0e082d894c3) (w 0x29961ea83d9104d 0x18d2459c3171165 0xc3c5284a678c22 0x9e413f86d894a3)) (q (w 0x46c1938a3494d3 0x29b6198835094d7 0x8400b801d0e4d 0x1b9c1994a6f8ff2) (w 0x29c62f586708dcf 0x8aa539c435089d 0x18843234a75866a 0x29e604d80d094ef))) (q (q (w 0x79a53dc3670749 0x8450c41c38386 0x12242304a19902a 0x19cc42f4a7d887a) (w 0x29fe0e082d490bf 0x19c2540c0e910f9 0xddc2424a838832 0x2a1e18b8352950b)) (q (w 0xd840cd88dd07a1 0x111c4c64a8986ca 0x27de4fb82c09517 0x22b4546c2710b8d) (w 0x285442f4a8f93fa 0x2a462228362942b 0x342549c0a102e5 0xcec4d34a958166))))) (q (q (q (q (w 0x2a5e20985c8934f 0x292254cc11b0589 0x28cc3e34a4986f6 0xe8c03783889537) (w 0xfec2a443898752 0xd5c1d14a9d87fe 0xf8c3d04a9f86b2 0x2a8e280847c9543)) (q (w 0x2a962ac83950ab5 0x10641cb4aa78c96 0xc0c3144aa98aa2 0x70416b465d8cba) (w 0x5fc13780bc9557 0x2ab61e484f30302 0x181a557c6790c0d 0x12645574ab18cee))) (q (q (w 0x2ad626884669567 0x150255bc48f10b1 0x16c4da4ab98b26 0x2aee24c8ab0936b) (w 0x51a55ec0170e31 0x120255fc2d500b6 0x105c1cb4ac19106 0x2b0e222848108fe)) (q (w 0x1522562c0830291 0x1e9a563c5ab06f6 0x20cc3384ac98ad2 0x16c430b86a69067) (w 0x11bc32c86570806 0x20ce2f788329597 0x191c29bc53708c9 0x2b3616085ef0bea)))) (q (q (q (w 0x2b3e07f810b0e31 0x14e2568c4331039 0x2722569c5770a56 0x4744b049c984e2) (w 0x2b5e21e848095ab 0x25d256cc1050e31 0x3d42284adb83ba 0x2b7e2d7865295bb)) (q (w 0x1f8409081230d1d 0x10323f0c6f9077a 0x16bc1bc8405880a 0x2b8635e86f8881b) (w 0x19fa571c36708bd 0xcdc337866d1392 0x21a6243886895cb 0x77a573c07b1341))) (q (q (w 0x13443244ae984c2 0x2bb602f818495d7 0x1ec4b64aef85ae 0x2bce19188f895e3) (w 0xd4a56cc11715b1 0x1142520c3171482 0x27aa252c49f094a 0x114a57ac5a7065a)) (q (w 0x2bde1ab835b01ea 0x17a257cc52b0bed 0x1142304afb8c1e 0x9cc0c24afd88be) (w 0x213624a884c95ff 0x2c06211856f153d 0x612581c1bd0589 0x122c4374b058176)))))))) (q (q (q (q (q (q (q (w 0x108c28e4b07887a 0x259a54fca9f1613 0xd64239496789ea 0x19ba586c35b1617) (w 0x5c1aa4b0f89f6 0x19c1d24b118042 0x2c5620a81849627 0xd6458bc5750749)) (q (w 0x2c6e0338b1986ae 0x9140df4b1d8f3e 0x2c6e58d8142963f 0x2c62590c5bb0abd) (w 0x13f45824b2380fe 0x2c9e591879e964b 0x223a594c4ff0cdd 0xd40a14b2b8c3a))) (q (q (w 0x25fa01ac10b02e6 0x2cb633c861d0682 0x182a597c42b0a45 0x105c240460b8afa) (w 0x122423f4b3188fe 0x26a633c89a89667 0x50242cc48d10b1 0x19cc4fe4b35811e)) (q (w 0x2ce61428350966f 0x152259dc6710fc5 0x11bc3e54b3d8b4e 0x2d062bb8602967f) (w 0x119a5a1c4f90f95 0xe342414b45899e 0x2cce21e8b32968f 0x11ba5a4c3750a79)))) (q (q (q (w 0x19b25a5c35b06b2 0x50a5a6c669151a 0x43c43a4b4f821e 0x2d4e41580d296a3) (w 0x1f1a5aac5ed08fd 0x2c643cf4b57821e 0x3a42298b5696b3 0x2d6e2d489ea96af)) (q (w 0x11825aec4ff0a41 0x745884b5f8882 0x13d45a34b118faa 0x2d8e12585a496c3) (w 0x22125b2c4fd0a39 0x134c230488589de 0xd5c1ac83a496cf 0x138c2378b4296d3))) (q (q (w 0x1044209866e9687 0xd6c1ac8b4296d7 0xd741ad8afa9687 0x117c2f6864096db) (w 0x5c25b7c3e307ce 0xc5c4744b718142 0x2dce26b851c91d3 0x2dd614584290bb1)) (q (w 0x12ca5bbc2490b49 0x110c23f44b3898e 0x2dee081835496f3 0xaba5bec2870bb1) (w 0x138c32c4b7f862a 0x2dee0898b7a9703 0xd56043808d06a9 0x2e0e45c891f0455))))) (q (q (q (q (w 0x79a5c2c32d05b1 0xa843874b878382 0x81c10482d505ae 0x1f3c3cf81d505c2) (w 0x2e263ea85690aea 0x2d625c5c10f08c5 0xa8c16a4b5985c2 0x1e7c0ea8355171b)) (q (w 0xd562b485750f9e 0x17c429e8b1f0a71 0x1f6c1708b1c963f 0x3a40a14b1d85ca) (w 0x2e3e1ab835b08a6 0x2c745c78b8b0f8d 0x2c7c08981429717 0x2c745c787c71716))) (q (q (w 0x51258ec2dd05c2 0x2d5e1ad835716ae 0x2afc4c64b1d963a 0x19c0a44b8b8bea) (w 0x2c742b08b8f96d2 0x22ee45d8646963b 0x17d45c8c33f05b1 0x2c640338b4e9727)) (q (w 0xb943ed82e10f3e 0x3a458d4b4f963a 0xd6c5a787c708a6 0x1f6c170879f06ae) (w 0x49258dcb1d05ca 0x241d984ed0d46 0x11cc23783b9001a 0x4a41ad83590767)))) (q (q (q (w 0x2c6c24787cb0c96 0x2c7624c8b1a8d47 0x114c5a7c0e90281 0x2e225cacb6900ce) (w 0x1c0c25f435586aa 0x49433d86a10c56 0x11bc25a84e30a42 0x2c043e58a9b08e6)) (q (w 0xd6c1ac848f092a 0xee41d6800d0012 0x1a8c58e87db0252 0xd6450f400d9636) (w 0x287e2b486a386ba 0x1f2a54dc29305b1 0x134422f43b38766 0x2c7633a88429637))) (q (q (w 0x75416a4b8989a2 0x16c02e8ac0972f 0xd6458981469583 0x1492589c10f06ae) (w 0xc5444c84b51602 0xb943d987db0cf6 0x192c3158b1305ba 0x25443ed4b13892a)) (q (w 0x2e3c5ccc5610ade 0x1f2428e4b8f892a 0x2c040a18b7b08ba 0x1f6c5ac8067092a) (w 0x2c4c3f18b8f05ca 0x345cc836f0faa 0x1f2614982b088bb 0x14721aac56106a9)))))) (q (q (q (q (q (w 0xcb452d4b1389c6 0x134424a8a9e96b3 0x117622e87df1686 0xfb45888501167d) (w 0x19ac32084e3083a 0x341ad835913fa 0x2e6422e4a9f8c3a 0x2cfe24c8b5688bb)) (q (w 0xd5c1ad83551729 0x11743e38b3f0fb6 0x2cfe27b866886ab 0x1a242f482f50699) (w 0x78c0d082ab055a 0x243e98775039a 0x114c170879f06ba 0xd5416e87b306ae))) (q (q (w 0x1b141ad845d0f8e 0x16c42cd85d485eb 0xeb435182f5041a 0xd54170879f050e) (w 0x2a7c194833685eb 0xbd43f1867510c6 0x12fc38087070e3e 0xeb43ea87790fbe)) (q (w 0xd5c22784b50772 0xbd622e87c706b6 0x147422183e31621 0x26ec27b886f12ce) (w 0x1f8c1d9800d091e 0x113c25a812906b2 0x11743e3835b06ae 0xeb636481cc801b)))) (q (q (q (w 0xaac47486d503c6 0x183c198832f0d46 0xa1c1a6800d16da 0x1e7c00487d30eea) (w 0x1f1c1ab845305c2 0xbd418a835b08ba 0x261aa82dd0f66 0x22006c243037d)) (q (w 0xb843ed879f0aea 0x1532004c35505ca 0x7040ea87cf0ad2 0x2cea17ac35d06b2) (w 0xd5627185a70c9a 0xd641d9c5690a91 0x1840c2445d86ba 0x157420c88e10c9b))) (q (q (w 0x11743e785790ab6 0x17bc2f985e906aa 0xd741ad82d90526 0x15721aac2f509c6) (w 0x1c7e2ad845d930a 0x287c3e7852b0af2 0xd5419f833b0fc6 0x11bc591879f05ea)) (q (w 0x243ac835906b6 0x230a17ac4870f96 0x2c9c1aac2db0366 0x114c0748af70f66) (w 0x1f1c1ab80090eb2 0xb1217ac35b05ea 0x2c8c3ac4a1f864e 0x8438d4a9f8012))))) (q (q (q (q (w 0x2c463f6801d002e 0x2a4214ec3390539 0xce6241847f0722 0x2a4607f810b0e35) (w 0x2c8e26b80a102d9 0x11ca593c2670b91 0x127c1de4b3b8866 0x124c3014b4387be)) (q (w 0x2db602381be96af 0x15242a682590391 0x2e3e29587b496f7 0x109c31883db0745) (w 0x46c1614b958b2a 0x2b1e2b28ac69733 0x29de115832114ed 0x2e6e07780f70d1d))) (q (q (w 0x5c00e80210e59 0x4243484b9d8eca 0xc542cd4b9f8882 0x131422188849743) (w 0xcec19a8b82910b 0x17b433a897e9707 0x2e9619b892e9747 0x9245d3c2fb0455)) (q (w 0xac25d4c6450c82 0x110c55147778eee 0x2eae18c86349547 0xad414b80330d05) (w 0x812341c44d0562 0x6b604581ad051e 0x14fa5d6c48f0905 0x15e45c74baf8b42)))) (q (q (q (w 0x2ec611b8636971f 0x2ece139841f0b8d 0x2ec618c8bb1055d 0x2dfa5dac37d0a99) (w 0x2ede3b8818f0326 0x2625dcc2e50289 0x12645dc43e187c2 0x29d25dec0e91777)) (q (w 0x1fc51f4a758372 0x1e2c0c68904947f 0x29d25dfc2df1396 0x2efc15f878b031a) (w 0x248c16f89cb0536 0x6540c88bb494eb 0x2efe2d4854a976b 0x23425e0c1950322))) (q (q (w 0xb743c5818d021a 0x2efe5df87849787 0x2efa5e2c4b51131 0x64451f876d0af2) (w 0x1d440c8c561032a 0x28fc3a84bbf9786 0xb6c16e876d178f 0xa1c5044bc98ac2)) (q (w 0x2f2e27b8bac9413 0x2f245df88610f31 0x8ac11e89f6977f 0x6c401b820b066a) (w 0x20840e981050e26 0x1e2c0c682d51396 0xd5416d8bbf0536 0x82e0ed898a8363))))))) (q (q (q (q (q (q (w 0x1e440d885750ed9 0x2ed43c2498b94ea 0x216e42d847094eb 0x6c43b68bc3178d) (w 0x15c450441b19316 0x28262fa82c29317 0x5c00e80210e25 0x2f0e0de8374977f)) (q (w 0x24925e3c57d0c09 0xf741d14bc98372 0x2f3e2be8608979b 0x12125e8c3ed06e9) (w 0x2f563388bd38bda 0x25c25ebc48d1561 0x15dc53a4bd989c6 0x19dc3024a758ac2))) (q (q (w 0x2f7620c88e097b7 0x21c0a04bdf8ab6 0x234151871297c3 0x7545f0814105aa) (w 0xe665f084690732 0x2ed25f1cb8f0f09 0x6c45db4bb58ad2 0x13742658bbe976f)) (q (w 0x2f7c3da4bbf8f16 0x2f9e5da878497cb 0x18225f4c377171d 0x22ac3b84beb85c6) (w 0x49442d4bed8362 0x186c36e85af09ce 0xf6c25f87010d3e 0x1c22884530946)))) (q (q (q (w 0x1e243ba82130016 0x6540c985e917da 0x2f7a003cbb70866 0x7545c7852b0af2) (w 0xb845f08bb50f0a 0x1c074898b0eda 0x1e5f6875108d2 0x2e5da839917c5)) (q (w 0xaca003c0070f21 0x6c43b8818f0326 0xe661718bc68427 0x22ac1598bbd0ea1) (w 0x6c43b8818f0326 0x2aca003c0070c37 0x19e45ab477585ca 0x1e54003877d0f13))) (q (q (w 0x15cc51f4ab3976e 0x2d5e2f68464947f 0x25ba53aca751565 0x1044292496f851a) (w 0x84c074800a9567 0x1d441708a750f22 0x2ef630a85e88017 0x2c5e3c98b0ed9)) (q (w 0x2792005ca750f22 0x2ed40c887851256 0x119419685a707de 0x177c21888290ca6) (w 0x137c53a87910f16 0x2edc3ca80070efa 0x1e142b18bc08323 0xddc4c5876d171e))))) (q (q (q (q (w 0x137c0b9819108de 0x2edc3ca80070efa 0x63c157830b01d2 0x6c43b882130326) (w 0x6460058a750f22 0xa2c19d89c70e69 0x207c1a8824b0456 0x1e2c0c6860d0c9e)) (q (w 0x137c0b7815102e6 0xabc185821301d2 0x64c0c781b10ee2 0xe3c5c7464f89c6) (w 0x1fc00e87850eda 0x1041f78713176a 0x10c42358465026e 0x6543c5864f0bd2))) (q (q (w 0x5bc0a9814f02e6 0x1e54003877d09be 0xabc18580e9176e 0x1dc41098193031e) (w 0x2c53a87910362 0xcec0c241958322 0x1c4c11580af08d7 0x62439a809b013e)) (q (w 0x5440c884e3032a 0xc2c0b9816f029e 0x84c07484df055e 0x63c3c5818d0326) (w 0x1c3be8bb70f2a 0x2e00581b10ee2 0x8ac057c2a11355 0x7542bc855b0b7a)))) (q (q (q (w 0x1e2c0c683370a56 0x262c3b6859f17ce 0x1874157830b103e 0x63c0c9800b0f32) (w 0x2edc3ca80070efa 0x6c43b88a750f22 0x105c0ea8396800f 0x6365db87948017)) (q (w 0x1c3c0848917d5 0x1db42be8a3f0eda 0x10f45a8418f947e 0x1d4400387810912) (w 0x1df20c6c18d031e 0x19020c6c18d0c36 0x11c1ba418f89c2 0x10f424388748323))) (q (q (w 0x22ac243877c8327 0x6c43b880070f02 0x23c1708140832b 0x65424787508363) (w 0xb520cac0070f02 0x25f4151847f0016 0x2b040468713088a 0x1c3c082e1028e)) (q (w 0x2efc230400b832a 0x65423f8481082e 0x1e045f6877d087a 0x3a40058751000e) (w 0x6343c88bc70426 0x260048758800f 0x1bda005c35d0df9 0xd7437d418d86ba)))))) (q (q (q (q (q (w 0x84e1ae8528832b 0x221aec3f516c5 0xb6c46943f595ee 0x186e1f28b6e8a53) (w 0x2f82327c5831685 0x6456146f785c2 0x1bf630e8a148df7 0x1c82389c1151345)) (q (w 0x62459c47218b06 0x1d4611a8ba08e6b 0x252206c4e70819 0x1bf2049c0930022) (w 0x12e453240958ce6 0x1036212840c8dfb 0x192448485ed0a6d 0x46c19384df0c8a))) (q (q (w 0x1db62ba8ac88eb3 0x22b23b8c07f115d 0xb8c302477d8cea 0x187c266886c8f03) (w 0x1e2e1f686488f0b 0x181a3c8c423074d 0x4243e8479585be 0x1f4603f81348f33)) (q (w 0xdf421d812108e5 0x22ae24d851e90db 0x27d2457c37d0a91 0x234e23783a30862) (w 0x153a4c5c61d0bed 0x16a423989a380a6 0x1bd4347800b06fe 0x1c2f1840d077a)))) (q (q (q (w 0x27d602781c893cb 0x22c250ac12108e1 0x209423781210706 0x1c3427648b1800e) (w 0x1f8c4098a3f8dbe 0x29d6221848494cb 0x2b0e25c88ef089d 0x113c31a80311165)) (q (w 0x3e2459c00708a2 0x2b26003867d0d2e 0x51257bc22f0351 0x16f43384b398202) (w 0x2ace559851e9687 0x27e2456c6731159 0x1654228845506d6 0x191a5b1c0070c5e))) (q (q (w 0x13dc2424b6f89b2 0x94412c85d89743 0x2b7e2ef8ade976b 0x69a5dbc4871635) (w 0x1c35e868500da 0x20e614d8838977f 0x2e9a5e0c3170c69 0x5b40b7826f048e)) (q (w 0x120a123c18102fe 0x1394329426f80ba 0x286c28e4ba78c2a 0x139427386a69437) (w 0xa544164bc7800e 0x10b42158016905b 0x28e633a8a3897c7 0x11925f3c59f0c81))))) (q (q (q (q (w 0x1c4c44bed8be2 0x1dee003877a9313 0x19f24fdc00713f5 0x1c007467d800e) (w 0x1a060038680801f 0x1a3a4fcc00713f1 0x1c342468f800e 0x1a2e003868a8d0b)) (q (w 0x1b6a36cc0070db1 0x1c36a46db800e 0x1a2600386888dab 0x85a368c0070da1) (w 0x1c5064217800e 0x1a9e00386a6941b 0x29a251dc0071475 0x1c18d4a69800e))) (q (q (w 0x2b2e0038aca8637 0x1a0a3f0c0070fc1 0x1c3bb4683800e 0x1e0038b9a8eef) (w 0x2faa5cdc1070e31 0x23c3a24bef8afa 0x42c3ee4bf18ec2 0xb843b44bf381fe)) (q (w 0x2fde370870697eb 0x15325fcc68b0db1 0x15e42ad4bfb8702 0x1b025fec52b03aa) (w 0x30060d38bff8d16 0x300e36a86c90391 0xef2602c48d155d 0x111423f4c078d1e)))) (q (q (q (w 0x1e2e1f5878a9813 0x5ca605c5ef0c81 0x742606c24b0492 0xb744e541d18332) (w 0x30461378142981f 0x304e36e87010979 0xabc158802f1801 0x305e0dd8540982b)) (q (w 0x16bc32983fd0ba5 0x139c1bc846e9833 0xdfc00381949837 0x1a044324c1d86fa) (w 0xa4117877690cb 0x4cc09c82b50246 0x85e10b86e6983f 0x1572373c2db11e5))) (q (q (w 0x2b22610c1d70722 0x73c46c4c2381b2 0xb8c16b82d311b3 0xb5c46c87d6984b) (w 0x44416e896091b3 0x30a619b8670984f 0x30ae1f883e70a39 0x1192616c369180d)) (q (w 0xdd429f4c2f823a 0x30ce0e0899a9863 0x14ea61ac1d50abd 0x162c1e285390322) (w 0x7042af41918b1e 0x23dc61988ea986f 0x238261cc58f0b1a 0x18c2ac4c3b80ba))))))))) (q (q (q (q (q (q (q (q (w 0x163c2c68c3d8ab6 0x7744c1855e987f 0x1ba2620c58f0b1a 0x27dc16085f701c6) (w 0x1be2621c58f0b22 0xe442424c45831a 0x3126470855e988f 0x4d24c0c19f1301)) (q (w 0x15fc0c84c4b81ea 0x165c3534c4d8a86 0x16a42b3854e989f 0x17944574c519556) (w 0x31561be83a298a7 0x1fc0f489810749 0x1eac2b0858f0b16 0x315e40f88109303))) (q (q (w 0x14e262cc04506e9 0x87c5b6c53b16da 0x17a262dc58f0b16 0x6342f44c5d8876) (w 0x3186085814098bf 0x17da631c10d0281 0x134c2904c658862 0x31a610f829098cf)) (q (w 0x162c4674c6b844a 0x16344f948cf8b1e 0x45c1b049f38b1e 0xc545b7881098db) (w 0x12344704c6f8f7e 0x2ede21e8bb698e3 0x2ff2639c88308fd 0x163461a4c758b1a)))) (q (q (q (w 0x17744574c358b1e 0x31e62d4883718ef 0x315a63dc2e105ad 0x162c2c8830b062a) (w 0xabc14982d098af 0xcb429d819f03f2 0x13dc33d4c7d869a 0x163c2c58c7c98ff)) (q (w 0x315c0c84c7d84ee 0x13dc3384c5798fa 0x1efa63ec58d0b22 0x1ba2467cc57119e) (w 0x2cfa59cc0871672 0xd3259fc58d0b22 0xa6c16a4c57862a 0x31ee1968c7a9903))) (q (q (w 0xa42641c8291039 0x233e112821f119e 0x7a2642c4f91811 0x3fc3744c878346) (w 0x322e35e86d49913 0x323630884b70c61 0x1644647c4ff0ce1 0x1902648c32d0b1a)) (q (w 0xcfc4bf4c9389b2 0x2ca264bc591192b 0xaba64cc58d065a 0x220c2424c9b8526) (w 0x327e03f81e8993b 0x162c2c8829b18dd 0x273c1a682d50616 0x233c13b8c6b03fa))))) (q (q (q (q (w 0x233e077886483fb 0x7c602d81f103bd 0x163c2c581f303d5 0x1b6c39441eb83fa) (w 0x7f6031839683e7 0x1ca6247837d0ff1 0x1a9a635c19f055d 0xab41a94c6f8b5a)) (q (w 0x8940f58c689943 0x31a61718c5a83d7 0x31a2651c60f0c65 0x10c42284c6985be) (w 0x18242498190994b 0x31a62bb819198d2 0x1122653c32d16b5 0x32042fb81df0032))) (q (q (w 0xf3c11285910536 0x6442bb857d0b1e 0x20742f188ae9953 0x32b607a88889957) (w 0x32be0c8857d0f55 0x119a658c19f03d1 0x3222659c10f1152 0x325a644c145133a)) (q (w 0x16446494c978cee 0xdf46284c938b16 0x15dc64b88151006 0x1fe2628ccaf0322) (w 0xb4c2fa8c5108fe 0x20dc4b8832d09c6 0x205455788110c1e 0x6442bb8803192e)))) (q (q (q (w 0x148421185d8955f 0x23fc25a897109c6 0x20443078ca90f7e 0x124c2468c930fda) (w 0x200c2d48aaf0bf6 0xa1c0c885610aee 0x17ee64b8815195e 0x2abe2fd8abb0ec9)) (q (w 0xd32628c99d0671 0x2e343744ca98616 0x27343a48ac503be 0x200c0f08225133a) (w 0x1d9424c8caf050e 0x15dc55788150bf6 0x325c40a45fb8322 0x17ec2fe8c92955f))) (q (q (w 0x23fc3f64c938322 0x138c28f84b509a6 0x1efc307860112e2 0x31a440185fd05be) (w 0x17ec5578c931022 0xe5a0c8c7650322 0xa1c1a64aaf80c2 0x17ec172819098d3)) (q (w 0x17ee0cf853e8323 0x31aa51bc07f146d 0x3ac6034c938526 0x32be14a82ae992f) (w 0x32d634786f106d9 0x14724f9c9f31005 0x32de26984f9090e 0x283265cc4b714e5)))))) (q (q (q (q (q (w 0xcbc5304cbb852e 0xfec56f846e997b 0x33061938b6e997f 0x330e2c5859118b6) (w 0x33062c585911981 0x330c4c0899b0afd 0x163c2c688eb0382 0x1eac14381910eca)) (q (w 0x18cc2e58c389303 0x183c4118653068a 0x20342b88765050e 0xa1c61c499b8322) (w 0x64440685710eca 0x330e2e589ea9873 0x12d444c8631068a 0x138c61c84230a42))) (q (q (w 0x31324cdc60f1336 0xba4271842318ce 0x200c61cc5a912e2 0xa1c0c8880d1336) (w 0x4ca4cdc60f0f56 0x28ec06e8c4d81b6 0x31942f44a3b8b02 0x30e42c78591032a)) (q (w 0x1efc36d829b1476 0xd4452883150662 0x183c474899b06a6 0xa1c4c088110cf6) (w 0x1eac3b2864b0b02 0x1a9a4c0c191101a 0x16bc2ec499b894a 0x1fc1d44a3b87fa)))) (q (q (q (w 0x319666087be9873 0x323a662c25703cd 0x323e2c68591067e 0x26064c08cc7902a) (w 0x18c2648cc911029 0x2112664c611093e 0x1a3a665c8250256 0x18ca666c1210246)) (q (w 0x333e35386130622 0x17642d48c751005 0xddc61a4c759302 0x25c4668c46f1006) (w 0x334e4c086150872 0x1f8407881a50569 0x109c3ea85810d4e 0x33043df8c75197e))) (q (q (w 0x334c1978331068a 0x2ff440141a58eca 0x335e1898c6499ab 0x32fc66b84270d4d) (w 0x334c0d2835318ea 0xcbc19887d50b02 0x15842b189f2834b 0x64440681a519a7)) (q (w 0x19d464c41a59302 0x6960d288151933 0x196441485a919a1 0x20440d28cc71302) (w 0x33662d48cd4834b 0x26c06a84230bb2 0x53c05686e90116 0x6240c081850e92))))) (q (q (q (q (w 0x13e44c081eb0b1a 0x7ae3b28c7d102a 0xc2c2c5859116dd 0xcb440881eb06a6) (w 0x644669880c83d7 0x7ae0f58cd39302 0xd3466dc30b16dd 0x337e2d886d499bb)) (q (w 0x7ac2c5859119b9 0x69640881a50ff2 0x17740918c030a95 0x33862d4897110b6) (w 0x16042c6832f19aa 0x334c3b2898103c2 0x339664c881519c7 0x29344148ce119a1))) (q (q (w 0x260466981e10b02 0x9f46728cc70eca 0x2082668c8110506 0xa5c5df4cd385b6) (w 0x4e415882b50056 0x1d943ea80f5195a 0x334c3df89ad0fda 0x205419786d509f2)) (q (w 0xcb41a383431932 0x9f414189810b02 0x163466c8658977f 0x19d459f4c999302) (w 0x20545df8c98967f 0x8c43534bbf967e 0x33445df87f89933 0x338a0d2c811034a)))) (q (q (q (w 0x3244307833111d2 0x208c6634bbf834a 0x2efe0d28bbf1923 0x26042c6897119a9) (w 0xcb463e88150c1e 0x2efe0d28bbf0ff2 0x6965df8c910349 0xd325dfc1b30a7d)) (q (w 0x8cc2e94c7d8506 0x3d46324c918bb2 0x1b8438384be99a3 0x160466cc4e70e0f) (w 0x19a2670c1a50faa 0x338e2c685910cea 0x21ec42283db19c1 0x2054272876519a2))) (q (q (w 0x694271881119c6 0x304c1eb85d899c3 0x33963ea8581068e 0x2f1c1eb83df0ba5) (w 0xcbc67283530506 0x1f542c086510662 0x33960d284e509ce 0x11cc673c37f0d09)) (q (w 0x179c14b812b01e2 0x1a9c11b82af056a 0x33041ec87bf0df2 0x16041a385d90baa) (w 0x191c18587650faa 0x33a62c884d10b16 0x1a14091806f026d 0x160460f80f101d6))))))) (q (q (q (q (q (q (w 0x162c323830b0faa 0x1b54632859109a2 0xcbc67483530506 0x1d942c086510662) (w 0x338c40a84e509ce 0x191c18581a509c6 0x31962c884d10b16 0x185c14a814d05f1)) (q (w 0x1b8435386ab029b 0xe9a17cc7d50b02 0x1b52355c42706fe 0x1aac34286a9029a) (w 0x3c409880eb05f2 0x139427387d50b02 0x162c323830b034a 0x33043df859109a2))) (q (q (w 0x20dc66a414d8eca 0x1efc0a682b10bc2 0xd34141827d1982 0x191c1858c65069e) (w 0x205467087ed09a2 0x162c2c6859119c6 0x20440d284e31302 0xbe61ed8706829b)) (q (w 0x32b2355c34703d5 0xf7c1ed85db0692 0x9f436c46e187ae 0x16bc51d8a610506) (w 0x12fc38087090dba 0x12943ea85810dc2 0x33043df8cd1034a 0x1a9a370c8110eca)))) (q (q (q (w 0x16c42d78c7507aa 0x195466b8349061a 0x11542f385df0562 0x33043df86e108a2) (w 0x69425287d50b02 0x2cfc40a86ab19a2 0x1dda355c7651022 0x1efc44482b50066)) (q (w 0xcc466983430506 0x1f542c0832d03d6 0x334459f88151302 0xd3a0f5c7651022) (w 0x162c2c881eb19b6 0x33440998139009a 0x1fe435587651022 0x26b43f641eb829a))) (q (q (w 0x138c0a687f903d6 0x162c29f414d834a 0x15bc0a641eb8b1e 0x200a0a6c191101a) (w 0x1a3c1bb8387186a 0x4ac07680f31676 0x1aae4c087650faa 0x1aac42284b51155)) (q (w 0x139c2728ac3077a 0x323c40a867b0c1e 0x69427187d50b02 0x112c0c8814d0c56) (w 0xd52355c7f90866 0x2efa370c98101d2 0x162c24f8a7306ce 0x28ee0d289810b1e))))) (q (q (q (q (w 0x2052370c6e10f7d 0x1a1437c8c8f09ce 0x12e409081230056 0x21ec42281330272) (w 0x160451d86ab0dc2 0x1d943fc81a50faa 0x2602370c7bf029a 0xf5c2ed487b86aa)) (q (w 0x1fb408d887a9477 0x304a370c6e10f7e 0x139444c86330b2a 0x323c40a860f09ce) (w 0x6943ea85810d56 0x1b840a683150ff2 0x18c41eb85d28d57 0x339444c487b8b2a))) (q (q (w 0x19c440a4b3f829a 0x307c19680f5167e 0xc541a9834f04fa 0x1f542c0858d0b22) (w 0x1d943fc81a509c6 0x1aae35586e1029a 0x334c40a8ca71005 0xb6c14d8c8f172e)) (q (w 0xe8a370c14d1302 0x2b8240ac3fd0802 0x17940d388031492 0xdac15882b517fa) (w 0x121c3f680f5195a 0x12d424f85950a3e 0x23a433d88990c66 0x1f542c0858d062a)))) (q (q (q (w 0x138c4c081e10eca 0x1efc355862b034a 0x534307864b0dc2 0x1b620a6ccc70322) (w 0x5320d2c331065e 0x5360c8880d0ade 0x32a2355c9590309 0x31043d58c43050e)) (q (w 0xa6c0a682dd03aa 0xdf42d4854e8dc3 0xb540e086e11006 0x1b860a6829b05ba) (w 0x1d962d48991106d 0x26060a682dd1041 0x1b864c0832d0dc1 0x8940ef805b18c5))) (q (q (w 0x5244ce8b39029a 0x123c16a84f918a2 0xb7414d86e10ff2 0x2b0a112c14d0f1e) (w 0x4c1ba46e18866 0x17dc0cf844903d6 0x157c0e082cb03c6 0x12544708c5b0afe)) (q (w 0xf2c1e2858d0b22 0x1eac0c8858f079e 0x50a1e7c14d05c2 0x7040f3806713c6) (w 0x5342c7859105b2 0x7aa3c7c2a3050e 0x7aa4c0c043008a 0x26040a180390076)))))) (q (q (q (q (q (w 0xf3c3c789e38dd2 0xb843d58469050e 0xdd40f543cf829a 0x7ae0a683c5092a) (w 0x50c3c7c15d16dd 0x157c030805d02fa 0x162c2c6859103ba 0x2fda561c14d0b1e)) (q (w 0x286c27184bf197e 0x16043f68433108a 0x43c07484230faa 0x10a43a44ae1829a) (w 0xf6457081430106 0x16a44e98ba70bb2 0x6fc0f58ac31006 0x87c19683cf0022))) (q (q (w 0x1eac1128811050e 0xa1c66e814d05c2 0x162c2c882e10f56 0x7aa1e7c811029a) (w 0x7ae10f81e1037e 0x17740e089cf106d 0x1ca4561c8af0a9e 0x255a394c14d0b52)) (q (w 0xa1c0f581e71302 0x157c61a81c10f56 0x163447087291006 0x8940a6858f0796) (w 0xf2e0a68c8908d2 0x200c3d58579187d 0x44112872903d6 0x27342af880283d7)))) (q (q (q (w 0x21c3a487ab050a 0x5244c7805d0106 0x163c2c683cb03d6 0x20da0f5c3cf029a) (w 0x123c64243cb8c2e 0x123c4f143cf829a 0x19345d6458d829a 0x33740a6832d09f2)) (q (w 0x1eac14383cf0b1a 0x5342c5859105c2 0x1ba40718ab6879f 0x5244ce81451582) (w 0x1fe40a6848f079e 0x5ca0f5c81103d6 0x43c01a80bf0152 0x12dc3f6818b092a))) (q (q (w 0x1ad432985af077a 0xcbc0d28bc70db6 0x87c1a9834d0662 0x4a43ea8581078a) (w 0x2fe0a684b50c1e 0x194c32a832f178d 0x23a405f827d0b9a 0x22641ef87d50b02)) (q (w 0x1dea05fc60f0c66 0x2fa1e2c2b50342 0x18ac19587bf062a 0x7ac112821f0452) (w 0x87e142834c817f 0x13e4114c67b0a3d 0x53405f87f9091e 0x226425a862b0c96))))) (q (q (q (q (w 0x64411287bf062a 0x100c1de40bf83d6 0x7ae08c8944829b 0xb5c112c1c10a9d) (w 0x2fe05f8cc6879f 0x2fc0c885751019 0x6442b4880c8b03 0x16043d589f3017e)) (q (w 0x152a05fc0bf0ac2 0x16a44b881918bba 0x162e0468c608b03 0x163612b825d0a95) (w 0x12122c7c2a31291 0x24ca2c8c2d90bea 0x3dc34246e98916 0x1b409181348e53))) (q (q (w 0x101c1fe85d88e93 0x1efe0c489148f57 0x209423780551845 0xc223eac0090866) (w 0x840a78627066a 0x2d438c89050456 0x1dbc14d80ad0166 0x13fc51c4627817e)) (q (w 0x1fe620084728fdb 0x8d436c4803904a 0x7a4345825705de 0x48c1a8835303ce) (w 0x11ca406c12b025a 0x2046666868f070e 0x1bf637e85950bb5 0x2cea499c49f14e5)))) (q (q (q (w 0x71c1c381e7009a 0x17c13581de928b 0x2e4419f8949830a 0xbde17b84a892af) (w 0x162410a86d70bd1 0xd3c09588029303 0x17a425b82f30df2 0x1b643098a43061e)) (q (w 0x3cc219868b0d0a 0x128c2f4480381da 0x255e27f895693c7 0x12fa4f9c4031325) (w 0x11bc66684a50e16 0x114c1ed835708e6 0x12fa570c43308a2 0x161c4c043b5876a))) (q (q (w 0x1b5425b8a429303 0x12dc5334b398df2 0x84459c87ae967f 0x135c0b94b39841e) (w 0x54c38c809b002e 0x6140c080b5029e 0x1ec406084ff0e72 0x2640d281dd04b6)) (q (w 0xbbc18b82d90db2 0xd441a9832d0616 0xa6204cc0bf0f52 0xa62060c5e105ee) (w 0x9440e6425b85e6 0x1b72179c1e503d2 0x12fc57087010802 0x114422983db094a)))))))) (q (q (q (q (q (q (q (w 0x1b409a42f78866 0x792570cccd0d1e 0x83c14c4bbf80ae 0xbcc2f48c1f8352) (w 0x1f8436386c10946 0x1a2c0ca807f06f2 0x48c0908ccd0d02 0x30d61ed846f06b2)) (q (w 0x194e323860d0ca5 0x48400789811869 0x30d623783590246 0x2e4261fc37d06d6) (w 0x18ca620c81b0536 0x30fc2294c438c26 0x10cc23782a508a2 0x8340e64c3f904a))) (q (q (w 0xbcc57b81a903ce 0x8d4199834a98a3 0x2bdc0d4820f041a 0x1b041be8c508667) (w 0x4b4340868b0d8e 0x4841528c3f01e6 0x11bc1ac88250246 0xdf461a434b8866)) (q (w 0xff41de4c3588de 0x3334007898111ee 0x30fe236812106ae 0xbc453085450bd1) (w 0x316e14381e88a8b 0x30fc630c02b0066 0x114c252874907b6 0xd2c2198451054a)))) (q (q (q (w 0x11341d24c658fa2 0xd3a63ac46d025a 0x79419786170a8a 0x13b44068af714d2) (w 0x319463a834a8a8b 0x13941998c5a98eb 0x1a2c36086e5187e 0xcce15281230d02)) (q (w 0x2604386812b0a89 0x1a2c3608c51001e 0x48c09686810d8e 0xccc1d583af054a) (w 0xd2c2198c75089e 0x4b409580ed01e6 0x31940968b1918ca 0x185c2a386548667))) (q (q (w 0x1b1c3608c508697 0xdfc2a2c6810d16 0x2c34239807f06fa 0x1b9621980f301da) (w 0xcce1528c650666 0x26060f28af703cd 0xdf425f819513c5 0x3334345870b0532)) (q (w 0x2c66091812107b6 0x284115862708d5 0x5bc0b981b902a2 0xdac58c446b858a) (w 0x189e3cf82a50866 0x100c12e88e90d4d 0x183c25b89931046 0x1ea43cf8a4d0c4e))))) (q (q (q (q (w 0x11bc228845307b6 0x189e19988250866 0x2b644828b030e31 0x6040ee81db029e) (w 0xcfc5c884ff12ae 0xa6c3b786270f62 0x2af2313c0bf0666 0x7742168153029e)) (q (w 0x2e444ab87390302 0x1ec450d807b067e 0xff4273849b074e 0x17e466683bd07f2) (w 0x1e7c09484690896 0x114422983db0f52 0x11b425284e30866 0x2fc199829b0c4e))) (q (q (w 0xa6c3b7846a8c4f 0xdac313446b817e 0x4d2313c43308a6 0x189c50dc473073a) (w 0x114a313c43308a6 0x1ec250dc4331436 0x184430a87af0fda 0x6541de80c10bd2)) (q (w 0x11341be836906f2 0x1e7c34587a9054a 0x17a2060c43308de 0x128c3d8865704b6) (w 0xf5c28e83bd09fe 0xea424d81950846 0x113c25a837d06f2 0x112c2fc846f0182)))) (q (q (q (w 0x1ea4152843308d2 0x2a2060c79f0d16 0x5cc0de81b908d6 0x1ebc26c8327058a) (w 0xf4c1ee84ed11b6 0x138c14d83ab075e 0x255c13e809888d7 0x1ebc3d88a431166)) (q (w 0xef426c84a709ca 0x126c21183fd0a3a 0x17e4226846b074e 0x1ea421984690896) (w 0xa6c38a868b01d2 0x138c3cf867d0d2a 0x3334060846d074a 0x4a4091812b025a))) (q (q (w 0x189c07680f30f3e 0x1fb459c40998666 0x13942f487b10532 0x1a1400583bd094e) (w 0xdf41bf868b0d1e 0x10043d4879f0866 0x11cc4128369054a 0xa2c2ed40c18866)) (q (w 0x3b407980c088d7 0x30619980990c4e 0x1e7c1de837f0d1d 0x127c23984010f52) (w 0x742158420957b 0x1c6411585a7016e 0x53c0a880a90ba6 0x6e40b7817302a6)))))) (q (q (q (q (q (w 0x1ebc1938a35037a 0xf4c25c83d707be 0x30422784b5157a 0x3b407980e90ede) (w 0xddc41284e30c4e 0xccc219809908e6 0x95c1a64099817e 0xa9c36c8a6912d2)) (q (w 0xeec25185e9052a 0x2c570870b097e 0xdf417981a10d16 0x4841ce86810d8e) (w 0xf6c23783590246 0x20942298451186a 0x162445f40c18866 0x12dc3f082a78b06))) (q (q (w 0x209461a83790182 0x114c1ed846f06b2 0x1f12060c43308a2 0x302199c7c30fda) (w 0x306219845318c2 0x1ef4313c2871019 0x48406080f501e6 0x10cc2378359104a)) (q (w 0x126c58440c18132 0x4a4234846d11ee 0x12d42258a1b09c6 0x3042fc843308a2) (w 0x1c2e34582988183 0x1b943de87b30c4d 0x22aa313c0f501da 0x1b841de46e58896)))) (q (q (q (w 0x203627284e70c1e 0x30606080990c4d 0x10cc079836b08a5 0xde41de40c18182) (w 0x532313c359199a 0x69432b86590946 0xa4c18a82b0829b 0x2af63f688570f5e)) (q (w 0x1cc2570c68b0299 0x195c11687a7065a 0x1a2c251814d06fa 0x1ea43cf8ccd0c4e) (w 0x2fc091812107b6 0xad41a28928829b 0x4e40a680331232 0xbb455e87b1073a))) (q (q (w 0x1e7407a845108a6 0x264412843308de 0x53606085f90252 0xcc15a8315097d) (w 0xef436e8ccd0e02 0x286c55e87b109ce 0xf6c3d4879f05da 0x1294219845108a6)) (q (w 0x3043ce80f5029a 0x2662fc81290132 0x1da40a6c6751655 0x24ba313c7570ed6) (w 0x652497c5bd0682 0x1b246284abd8d86 0x2c0e36e86f90d72 0x2c0a584c6cf18a1))))) (q (q (q (q (w 0x2c0e1bc839d06fa 0x21f258cc4f11739 0x2c22595c10d05ba 0x2c2610981950d72) (w 0x3741ce837d0bd2 0x11bc02a800910ca 0x2ce42518b029673 0x11bc02a83db0012)) (q (w 0x2c0e1b58433104a 0x49259cc2dd05a9 0xc3c6214c358d1a 0xdac1bc8c06987f) (w 0x1144581845298cb 0x281a581c0990866 0xb741604c75850e 0x32260868c858616))) (q (q (w 0x2b82581cc751605 0xeb436a4ae18d1e 0x1ef4595880e875b 0x27444464c8f8ec6) (w 0x7742ae4ca98b02 0x183452f82d2997f 0x9c01781e89983 0x334616e8768998f)) (q (w 0x2ce261acc3514d1 0x2cac3134cd58536 0x16242c385e88c4f 0x11bc02a886499af) (w 0x336e00488250866 0x33760d083130569 0x233e00480f7119d 0x2192670c23303d1)))) (q (q (q (w 0x339602a8ce38012 0x196430a84030e0d 0xc42a24ce98cae 0x33ae2d886588a8b) (w 0x33b61ce837d05e5 0x33be02a80f710c9 0x336e07780f719b5 0x195a678c0ad00c9)) (q (w 0x175a30bc61705de 0x33ce13d81e704b2 0x15400481a310c9 0xac61a81e899eb) (w 0x33d4159829519ca 0x10cc237845300aa 0x2ed40f34c35904a 0x339613c839d0736))) (q (q (w 0x12fc38083790db9 0xdf40c64cf587b6 0x128c67285e90daa 0x10cc186831519ea) (w 0x3112251c1a10012 0xac2672c37906fa 0x30d414b82b30946 0x10cc237845108a6)) (q (w 0x289c18a880e8947 0x2c0c63a84a2986b 0x9ec36a44a38132 0x12dc37c4b038502) (w 0xc446574cf78972 0xdf41ce8544995f 0xed61d583b48a8b 0x24677c0d919dd))))))) (q (q (q (q (q (q (w 0x26466d4cf988de 0xa1c6634cdb8946 0x338a3eac7d519f7 0x2643ea4cfd81b2) (w 0x18da251ccdb0946 0x17ac2fd47d587ba 0xc2c14b86470566 0x12d40048683024a)) (q (w 0x1341d345fb86ce 0x17ee23685fb19b7 0x33fe1b4837f18c9 0x2efa680c61f1431) (w 0x1340f24bbf80a2 0x2efe5df847300a6 0xd341a782850315 0x340e0d082ad034a))) (q (q (w 0x114422984a505f1 0x341614387ab18ea 0x341e1ea83dd0bb5 0x28ee38383df1475) (w 0x7a45f1807d0e9d 0x67c12081bf0c3a 0x164c4f786490c82 0x2fc29084230bb6)) (q (w 0x34263f6876a93df 0x27be26c828713dd 0x14fc006c03f0019 0x342e32381730bd6) (w 0x7a460e82ab0bd1 0x2cc3a7807d074e 0x342c190833b030a 0xa9421985db0b26)))) (q (q (q (w 0x307605f879b01d2 0x79c239805310c9 0x3074685c3a10736 0x3bc07b80090866) (w 0x27bc26c867506ce 0xa94271849d094e 0x1b7a4f7c367050e 0x27bc276870d1a0e)) (q (w 0x27be14387ab0012 0x28ee3d5849f1475 0x17bc16c83a1170d 0x176c2ea85a70ce2) (w 0x14fc50082d8983b 0x2df2500c5eb0bde 0x280433885a71a16 0xa1c0048c1d0b26))) (q (q (w 0x27bc40d833f06ce 0x242198a3b089e 0x3bc07b828709c6 0x1c84189834c93df) (w 0x2df42ed865107ba 0x2efa500c2870f56 0x1bd435b80071a06 0x139450083d5077a)) (q (w 0x341451d89ef089e 0x10cc1438c750f56 0x27be25180990012 0x28060cd819905a1) (w 0xef260ec071074d 0x1a3c13c8d038f56 0xad40d18cdd0ef6 0x70a682c2b1052e))))) (q (q (q (q (w 0x1bd4353807114d2 0xff42038b7c8387 0xa5468281c31a0f 0xc5466e82b1144e) (w 0x26242a741c38c56 0x63438681c509da 0x341637c86df0d4e 0x114425284b90385)) (q (w 0x11ca0e1c4330012 0x1a04363886519da 0x3dc21982ab177e 0x1fe2676c00901de) (w 0x2efc3428cf710ca 0x2407780f70866 0x33b42278a271a17 0x10cc31582ab0552))) (q (q (w 0xf7468142a98386 0x290c5348b3f0c6e 0x1a2c2198cd7062a 0x3bc07b8009000e) (w 0x29a60e1844d0552 0x10041fe8cdb08e5 0x24681ca3f19db 0x2cfc3ea843319ae)) (q (w 0x29a45df82ad1132 0x70c21982a9089a 0x1f5604c84a313de 0x29a6200812508e5) (w 0x1c00783bd0d4a 0x3bc07b80090866 0xdfc03883a4801f 0xd340d284ec9a1b)))) (q (q (q (w 0x1bd436f870d050e 0x341c687c4b9093e 0xab42198cd70012 0x1f542278d0b0342) (w 0x2640e182a919ae 0x70e21989ef0946 0x11cc4e1839d18a1 0x1f5634780dd0553)) (q (w 0x494276834b08e5 0xbcc36f870d0d42 0x79400486f50d9a 0xcc015829904b6) (w 0x1b0436687d50006 0x129400486f5077a 0x10cc228845307b6 0xac36582f284b7))) (q (q (w 0x49443286a50066 0x101c239854901ba 0x1794004825b0802 0x307a06ec43308a6) (w 0xff460e425b8d82 0x2efc12d86f50802 0xf6c06e80050002 0x10cc2288453094a)) (q (w 0x70c25180990012 0x70c04c8c8e81bb 0xf6c51f40dd81ba 0x2466c80091a0e) (w 0x129406e8cd70132 0x114422983db0946 0x1bbc36040dd8866 0x2604029847284b7)))))) (q (q (q (q (q (w 0x1b041bf829980e2 0xd2e0008ced0dea 0x276a350c33f13a9 0xa6c4618917032e) (w 0x2fc3e1881b19a2 0x1b0436682a88d4b 0x151423942a981b2 0xc4004843310ca)) (q (w 0x1a9431383328a8b 0xaa42a2462781d2 0xc41b4834b0dea 0x113a154c0090866) (w 0x1a9614382a91476 0x1c2c461819f177d 0x1d8c66b82dd01b6 0x8560748009042a))) (q (q (w 0x242198c750d49 0x26431384e709ca 0x37606e81c30946 0x6fa313c5bd0ef9) (w 0xa1c2ed46a58b3e 0x8ae05f822a922f 0x2302448c0bf1121 0x2fc39848c1817e)) (q (w 0x234605f88d08e63 0x2412190c0bf0641 0x2fc45b4905817e 0x24ae05f892a916f) (w 0xcda387c0bf0e1d 0x2fc45c4337817e 0x260605f89f09173 0x1f5a4edc0bf13b5)))) (q (q (q (w 0x2fc00b47d7817e 0x7605f801c802f 0x2b92010c0bf0041 0x2fc5c149ef817e) (w 0x2b9605f8ba893e3 0x29da5c1c0bf1749 0x2fc5f14a77817e 0x91e05f8246974b)) (q (w 0x30a25d4c0bf1849 0x2fc0e84be3817e 0x2fe05f88d883a3 0x37246cc0091591) (w 0x6a260ec1e10c56 0xbc436b4c1f846e 0x1ae435f82130bd2 0x129c6648b3f183e))) (q (q (w 0x3740608a2b0552 0x2efc0028031089a 0x78425181c319da 0xe7458442f18866) (w 0x36406d84730bd2 0x70c06084330a8a 0xaa4253803103c2 0x78406081c30946)) (q (w 0x8543de42a985e2 0xaa467e87f8842b 0xc410a84a305e2 0x10cc0f080c10386) (w 0x1afc20082988553 0x85434b869b0dba 0x24002800101f2 0x339457d8a3e800b))))) (q (q (q (q (w 0x2b2423980db0802 0x29a214cc00919fa 0x1b1c36686df0d1a 0xc013802f05e6) (w 0xa6600280090532 0x2efc4a286bf15ed 0x10cc07c8ac90d36 0x78406080090386)) (q (w 0xbc600b872e81f3 0xaa407c80d91385 0x3e6219844f0062 0x308c2398401147d) (w 0x30400481c30866 0x12e40f084a3093e 0x127c25c800519f6 0x70c251843301f2))) (q (q (w 0x321207cc1e10182 0x1ef466b8a270526 0x30421980f90ec6 0x3a40f08c1d0386) (w 0xaa662f86d481f3 0xa640028c231385 0x70c272860f0dc2 0x30400480f90866)) (q (w 0x1667d81e10946 0x289c4f58343198d 0x10cc0028585042a 0x78460e81c30182) (w 0x1f40c5400581f2 0xd4a10ac6b501f3 0x341c51f42998316 0x128c25280c10012)))) (q (q (q (w 0x10cc00284510972 0x3184229454583c2 0x341234dc433000a 0x7a235fc30f062e) (w 0x9fc11b835301f2 0x339435f8d0f0c66 0x1b3c35b87d50bd2 0x139c307880d0d86)) (q (w 0x70c1a5869b0a8a 0x129422980c10012 0x1422884b90946 0x3222002c1e10866) (w 0x1ef466b8a270526 0x30421980050ec6 0x3740f08c1d0386 0x8438e400583c2))) (q (q (w 0x8400e872a8183 0x2643aa40dd802e 0x2b743b54099800a 0x7417840f98f8a) (w 0xe9a178c0210387 0x2ec4353406b80d6 0x2fe19f80be8697 0xcfc42b85ef0cd9)) (q (w 0x2cd441981848947 0x151637b833f10ae 0x1a6e1d583af09d9 0x1afe00b80210e31) (w 0x2042367c3e70c81 0x10cc3ab87bb01da 0x1f5616d80988daf 0x164c2f08c6b0a81)))))))))) (q (q (q (q (w 0x2dea408c6370c6a 0x26c0244833948a 0x251618a86368093 0x1f52534c5e1055d) (w 0x22943ab47d585ba 0x7406048a58ed2 0xc4c36c40c1802e 0x6e43eb4ac9861a)) (q (w 0x143b787b11186 0x1f5414d884501d2 0x1f5e42280e906aa 0x15242a085790ec1) (w 0xabc2008407033e 0x251418a8a3f0b26 0x22943ab85e10bba 0x10cc22783671466))) (q (q (w 0xe9a57bc0990fae 0x10041fe8473025a 0x10cc5198af7147e 0x1c5434d4af7908a) (w 0xddc5c786d70d37 0x11cc666869a8daf 0xf744a287570dae 0x113c0188a3315ee)) (q (w 0x2643eb88450866 0x2e3c4e187ba8daf 0x11b6219837708da 0x2c1a882570a9d) (w 0xe9c2f4827d0b96 0x48c345870b1166 0x11b4239812b025a 0x332445280ed01ea)))) (w 0x28cc04c86d7094e 0x10cc22780311486 0x236c7d7108a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544992735355641897),(3,15089819494550180372486),(4,548888),(5,27112816739),(6,98967322140813),(7,17614197995917986568899581444951810054),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(26,990910677895028869),(36,7231862348606625349765),(53,468418346409402375),(73,92369178460297),(74,1148557009912176828),(76,6198790622437203173461),(87,137451705696443),(95,1148519071593341090),(96,1135026966690889852),(110,1035947774888738918),(124,76773431058011906800001106),(166,17114833077),(171,1126021967399051411),(198,26643054691),(199,1153060609606910157),(200,554003234286264358),(201,139102651064468),(202,27381252195),(210,1819524075560099884),(211,1315075283132653572),(212,1315079681447600132),(214,8560068465856640852101),(216,92919001415825),(223,810742502202318980),(225,8043708269822869651508),(228,1324083581899038726),(229,1324114368224616454),(230,1324114368627269638),(232,1040433780048076967),(239,1035923583082487942),(245,120960776315013),(248,1035925232752582793),(249,1652879341253935148),(254,126457663250599),(261,130857454854319),(265,26106183779),(266,1823980391288209417),(267,4649056922773817245740),(271,34088887328785),(274,752161617890566214),(276,9372081032904891400408),(277,102266259734690),(291,999920074428203156),(301,2662693),(311,999917878961578119),(332,1297069681252958224),(334,1148555356550946997),(335,14429888659),(339,8389484597),(340,302089409883357692843901960236),(371,833250051756556328),(372,544996034964226096),(376,981897982156111924),(377,88859885123832280323784710),(378,14563614787),(379,2515281262856333965346260023148548),(380,37480611536681379444596802),(382,1135011022027194523),(386,124258908332187),(387,68727664451629),(397,37480611392548597437677612),(400,139100905914530),(409,98964503232564),(411,140200551743650),(412,8523395679932774629508),(421,170158797597617918186886011465999340421166),(426,12148088980),(430,16913375373),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,1459212463857246212),(442,116561924366468),(452,807168341448901064183173906457),(457,126458200178887),(458,1121523314164293758),(459,126457663250566),(460,17181909161),(470,32040297616812779986280454),(473,544996034964373574),(474,191323345494095),(478,15053020595190753755202),(480,923326993851793540),(482,262463237818372264576912883718),(483,932334193106534532),(485,69825901084731),(486,986377388634980484),(487,7010591470821185478726),(488,119860593524899),(496,1207024626471903236),(506,5704802357),(514,38387453479846891496267846),(517,12349489215),(518,8523538511),(547,1507491),(548,981902380739747986),(558,76775608134158308070506662),(565,59380607877137),(566,343029883744119016216515816624199310172245),(593,140754602934456),(594,52232909922324),(601,1126021967331868826),(660,99517144924293),(666,8597155632980245651604),(667,8744747599968431546516),(674,9408839377875559981204),(704,572014334193680422),(709,101166412406917),(710,468430992672546863),(711,14094074003),(712,999917328065347750),(717,1639378441399271468),(722,138554371571884),(732,13503584176538181550126),(737,139654017630414),(738,139654017630382),(739,131407076245678),(740,139654017433774),(765,208047409677401199345555350684212763315137341246595092),(773,1153058408301527209),(779,69825297096763),(781,9445872495206566863053),(787,1148557008704356527),(788,1144052860663316666),(806,122059146903687),(807,15053034108739421585474),(809,76473265944723366846775390),(814,1157563659545428159),(830,1751936540138848260),(831,1148555905367113890),(832,1769950938648330244),(833,1886474563802689492889026456379398),(834,1787965337157812228),(835,14899724475),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,945855437886095507),(844,3252501),(845,224308828561485),(846,3318037),(847,3186967),(848,140204511576175),(849,69825968529475),(850,9335119953376042066052),(851,262470492037476332793191841836),(853,999912379725963408),(854,3318043),(858,3318049),(859,3350817),(861,3219749),(862,3252517),(863,8043708269822064246824),(865,3350821),(866,3186983),(868,3252519),(869,3285287),(871,9445872513898734297293),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(876,1819512527466643500),(877,1842030525603495980),(878,14352044320389790793794),(879,14499618272979467206722),(880,563017029469773901),(881,122058542555271),(882,77380403040316905036644437),(883,103366241099940),(884,122060220833945),(886,3252549),(887,3318085),(889,3318087),(890,14942340130748496445506),(891,92919001415815),(892,14610298737421724516418),(893,126458334470291),(894,563007133730840624),(895,3187055),(897,3219805),(899,37480611536681379444654146),(900,3318109),(901,19949416080169151068422148),(903,105015844151461),(905,544758907138954726934582444164),(907,80273342496875),(908,756685010740740136),(909,954843394345042004),(910,1134987379439861884),(911,9371990951566763212966),(912,37480722203628425615786028),(914,1143994578694602878),(915,963850593599782998),(916,119989023840511190087385094),(917,1035908187637710950),(918,684627416702812184),(919,810728206269186100),(920,127006345199788),(922,34087612129297),(923,4563738641),(927,9187163169526385188888),(932,391835709247488007),(936,13429720619805472890917),(940,140754468642997),(941,54429382639636),(946,572014334193483838),(950,126455112474729),(952,83572547723273),(954,16980582553),(955,2150098844208105591415719610859524),(957,2150098844208105591415721020260358),(958,140204713033950),(960,140754200363177),(962,140754468692149),(964,139104932921557),(965,1153060606586691772),(967,1139548160517169301),(968,114905944997896),(970,140754200232117),(972,959367887847760019),(976,1117012568181407864),(981,57180980633648),(986,1044962122311188649),(991,4160954385),(996,98410317651988),(998,9445872513899875238061),(1000,22541666271252),(1002,6826110525332521672789),(1003,54708542462061280653664341),(1004,1035926876180766772),(1006,1116972980930379896),(1008,2150168177918503742550628370685956),(1010,1035926878865449012),(1014,2089213),(1020,427889798859579414),(1025,1393940870916546152728006705537325753765634054),(1030,1010197460063806521014512951362),(1032,8560172024453847810101),(1034,57180980633668),(1038,56631157776466),(1039,1139548160517644476),(1040,12752191669),(1041,69827377741886),(1042,51682885672982),(1043,563009333223923780),(1044,69825297276990),(1045,13892985007),(1046,382838957635182617),(1047,9408812373322977894598),(1048,56631157776406),(1049,88859885128367218314510359),(1050,1071984270166614182),(1051,69827176489022),(1052,103366241099924),(1053,1153061708313116883),(1054,122609238179892),(1055,51682885394454),(1056,1130524467246309524),(1057,1153061709319864540),(1058,50583374045204),(1059,103366240919692),(1060,1148557009912430812),(1061,71334740735372763992096820),(1062,990909030104211609),(1063,12950091770787864870978),(1064,977373488384475176),(1065,1153061709319733436),(1066,17114267814),(1067,17114267826),(1068,16711868626),(1069,572017632124526614),(1070,572017632124526662),(1071,1148557009912430780),(1072,17114267829),(1073,140204712886460),(1074,2435078316766309433348),(1075,101167016517767),(1076,120960709206164),(1077,104465954054279),(1078,56630687506451),(1079,140202229817554),(1080,3252503),(1081,84122639433780),(1082,1139529467276443796),(1083,101715093651496),(1084,101715094102056),(1085,563017031013433421),(1086,139100570427540),(1087,104465954103465),(1088,118761685827763),(1089,14161477798),(1090,139102919516314),(1091,12349390899),(1092,382843355748802580),(1093,140754468667600),(1094,69825901346878),(1095,140754468946101),(1096,1153040265822920901),(1097,4161085472),(1098,8560307153885360767068),(1099,121504424476732),(1100,69827377725500),(1101,1044959372391325892),(1102,127558517137613),(1103,136901613223960),(1104,990910679573217485),(1105,69827377725493),(1106,9297969744653612449816),(1107,743151116342337574),(1108,108308875313222),(1109,77380403040316905037136024),(1110,1148557009912447198),(1111,495453140528414807),(1112,1182079707477549035912689670677829907248103428),(1113,170161456337568176345753891790966115942406),(1114,262470492258846274375257702404),(1115,1135034664614461636),(1116,1139514621721690274),(1117,76473782453557429170470960),(1118,130300517498933),(1119,68727664902197),(1120,9298203972522273767557),(1121,101167217803412),(1122,1044959370243580068),(1123,1126021967399051474),(1124,16980336855),(1125,1139538264241840292),(1126,626464158473250091408106291333),(1127,3136185196506557620230),(1128,101167217787028),(1129,544757998046166471821327204422),(1130,137454121795771),(1131,124259512541371),(1132,1918569481602930360324),(1133,69827377856604),(1134,1139534965237235890),(1135,4026867744),(1136,117661570228358),(1137,68723033899040),(1138,57177356419080),(1139,2751774745),(1140,8389607469),(1141,26391030841369),(1142,4058752127208035762198),(1143,563017029805252677),(1144,7785354754356472332420),(1145,103366442524836),(1146,105011884277870),(1147,468418346409599001),(1148,103366442524845),(1149,136901345706132),(1150,67623992074260),(1151,563000536660877337),(1152,54407860551667615931891737),(1153,468412848717242393),(1154,103915996954786),(1155,68725651431484),(1156,77380587498732848476881044),(1157,140202498285778),(1158,1044959372122628260),(1159,382843355278901268),(1160,382843355278901273),(1161,756695457309204614),(1162,4161011729),(1163,59380607877161),(1164,382835108740366361),(1165,990895282047819909),(1166,136901815607460),(1167,1139548159443697837),(1168,92368640614409),(1169,16711663797),(1170,1139538264241578148),(1171,108307600261140),(1172,69825297104947),(1173,13691838654),(1174,120960776331472),(1175,1153061709319823535),(1176,972894631594008597),(1177,52232909922372),(1178,1044959372659425413),(1179,68723033841696),(1180,140204511707358),(1181,120958896734355),(1182,4026794001),(1183,936845491127328910),(1184,563000534983155732),(1185,12752191539),(1186,68726725247029),(1187,137454121820307),(1188,1035949972837957799),(1189,1745043),(1190,140203706269883),(1191,136904768684185),(1192,136904768659609),(1193,936832844864536709),(1194,120960977436820),(1195,140203169038504),(1196,113260906021007),(1197,14899372174),(1198,32988100558865),(1199,136904768675993),(1200,828761849185075333),(1201,127558517104804),(1202,990910679572709445),(1203,990910679707410631),(1204,468400752277372953),(1205,66527701630993),(1206,57179302404104),(1207,936844941103079560),(1208,69827176489054),(1209,127558852591782),(1210,136904701427878),(1211,990895283725566097),(1212,972895731106570438),(1213,120411020517574),(1214,118761685827731),(1215,140754603163838),(1216,9445881505701738938530),(1217,109413756452999),(1218,139654017376430),(1219,990895283725705364),(1220,314470321470415540720478142508),(1221,1148557008368713906),(1222,8486452634594114289798),(1223,972878685790216327),(1224,554003234286264390),(1225,69827377872990),(1226,140751985631440),(1227,140752388317400),(1228,140752186966231),(1229,17614197983535865760865219207527497748),(1230,118759605084293),(1231,136904701575352),(1232,57179168186376),(1233,4058752127206894526471),(1234,1071953480082833553),(1235,127005942497455),(1236,139105000169660),(1237,1126004373065261234),(1238,14899929301),(1239,120958897053844),(1240,124257968619629),(1241,1035945576267300947),(1242,1044962122310688903),(1243,69827377815646),(1244,130857387475110),(1245,140202229817542),(1246,1017921279804940452),(1247,468418346275381265),(1248,127005942497415),(1249,56630687973398),(1250,495453140528324646),(1251,122058542801041),(1252,131403989008559),(1253,12349513903),(1254,69825900970001),(1255,12349390911),(1256,12348547111),(1257,572016533284118576),(1258,1148555358832672879),(1259,101167016493119),(1260,14899675311),(1261,1148519072197345442),(1262,990895283188695173),(1263,1139531664621265005),(1264,792725353370058887),(1265,441403896880578610),(1266,21103644626024978965613222962850316292),(1267,7969952822021810364549),(1268,9445872513899606802629),(1269,69827377872958),(1270,138004548583588),(1271,77380661294714143345311906),(1272,9335178522162974072994),(1273,572025878461669447),(1274,1324083581899038729),(1275,846777897163571333),(1276,262468981064678267941168398340),(1277,2150190453584585897409895756611588),(1278,1153061709319749822),(1279,131398888128560),(1280,12752191651),(1281,7822234720708013883476),(1282,138003206561990),(1283,7181500464),(1284,950360688592978068),(1285,124804368728071),(1286,3173137230899041058820),(1287,50583642480660),(1288,617050326775963684),(1289,122604070322238),(1290,423386199231766547),(1291,936845489248206981),(1292,1144034165945630846),(1293,391859898503315476),(1294,130299510718544),(1295,1139510223473770644),(1296,792728651904909447),(1297,7181500496),(1298,572016533284118608),(1299,16912310332),(1300,990910679573217301),(1301,8389484636),(1302,118761685901510),(1303,68725651243067),(1304,69827176046639),(1305,6174711875),(1306,103366241058964),(1307,896273505820418073),(1308,17114833118),(1309,37480611586223725131350064),(1310,549493036112388155),(1311,38085074455495893286748226),(1312,68725651120160),(1313,8389361723),(1314,468430992672219143),(1315,382828510462550021),(1316,468430992672809039),(1317,8523702366),(1318,8523595835),(1319,990910129817288852),(1320,69827377455136),(1321,108312969494662),(1322,22542136057876),(1323,127006345150639),(1324,76170185763930494244798588),(1325,127006345150599),(1326,990910129817288885),(1327,105011884277854),(1328,69826370846779),(1329,12752142375),(1330,9371513495230343659596),(1331,68725651497020),(1332,67623992074276),(1333,139102516584612),(1334,69822209974304),(1335,981902380337037398),(1336,1148548762098712766),(1337,50583642480708),(1338,122060489285830),(1339,9335115471767049961634),(1340,936845489248256133),(1341,108308875231240),(1342,1121517267924459668),(1343,12349489191),(1344,139100570427413),(1345,9408965499558397796542),(1346,122060220809287),(1347,68722698330144),(1348,626461136084909589234153734276),(1349,1035943925121351814),(1350,131407076245695),(1351,9445881522747927675086),(1352,954847243642388564),(1353,990904630581035153),(1354,936845491261546636),(1355,139654017458350),(1356,959370086871089316),(1357,12752044083),(1358,468430992672694351),(1359,8120721449),(1360,9150566960191495512184),(1361,1148538315999994054),(1362,9187550532977523703934),(1363,9408961004756541432034),(1364,131407277514886),(1365,12752191527),(1366,120406859186310),(1367,126457663250575),(1368,140204444418232),(1369,140752254075087),(1370,1139529467276329108),(1371,14430126233),(1372,127556503502957),(1373,140204444156057),(1374,19663732835),(1375,7969822200040766210183),(1376,972895729361166471),(1377,55615273670720804790919238),(1378,972878684850626695),(1379,6913015887),(1380,1819512527668027438),(1381,21103644601263457986108502108830941228),(1382,626464158657640977000998150292),(1383,756688860038086696),(1384,56631157776469),(1385,136905037242564),(1386,959367887847833733),(1387,118761685950662),(1388,815243901531111464),(1389,136904701427847),(1390,414377900465627161),(1391,69825297277007),(1392,172881056573557672137484684199246769995780),(1393,990910679573217349),(1394,77380587633858430155210914),(1395,57179168251921),(1396,1035925232349929606),(1397,1153060608667197628),(1398,122058542735495),(1399,122058542874759),(1400,57179302469649),(1401,12349513901),(1402,131404458352765),(1404,137454457340082),(1406,990910679573217413),(1407,131406539243695),(1408,14026743875),(1409,1783483730447704105),(1410,122059683774639),(1411,140202162692249),(1413,47834259283990),(1414,5839020054),(1415,1153061708312993982),(1416,981901280825409620),(1417,120960776274015),(1418,122059818131646),(1419,544974042382540808),(1420,9408843893572164059160),(1421,1139529467276443844),(1422,140204713017564),(1423,8560239617486827618436),(1424,9408879933364501004454),(1425,112710277824657),(1426,13893091503),(1427,139654017433777),(1428,140754603065534),(1429,16980025497),(1430,140204713124015),(1431,1153043564894740625),(1432,118761685926095),(1433,136904097587413),(1434,828755250437587089),(1435,1148557009912316094),(1436,99517749051545),(1437,47834460635158),(1438,1076417492459208774),(1439,68725584339004),(1440,140754200355032),(1441,9408965504507206680751),(1442,972894631259308180),(1443,999917878962151559),(1444,8560307180278941778052),(1445,6308945987),(1446,9445881521098660233422),(1447,101165338525717),(1448,1139529467276443801),(1449,7674777876003038544008),(1450,138003609223383),(1451,1130524467044843668),(1452,127005539491903),(1453,69827377815614),(1454,140754602918096),(1455,990910679572709523),(1456,118761685901447),(1457,2535571103424693533490597085741062),(1458,120960776274127),(1459,118761551708308),(1460,6979870728),(1461,1153061706366836926),(1462,8707908162161353261224),(1463,139105000063164),(1464,990904630581084305),(1465,122060287901901),(1466,7382827025),(1467,138554371571901),(1468,122060489294039),(1470,60480119504937),(1471,68723033915428),(1472,122604070223934),(1473,9445881522748464136354),(1474,11946737727),(1475,752158315597078536),(1476,140204713017557),(1477,569517707850888870235747852436),(1478,12349390995),(1479,15503769769),(1480,17114218662),(1481,17114488998),(1482,563017030610559046),(1483,127005942497449),(1484,959367887847833764),(1485,7859069662060277170216),(1486,981897982155882520),(1487,117110136324243),(1488,140202162667718),(1489,140204712812734),(1490,119860794368133),(1491,69826371084375),(1492,1121500772364001442),(1493,563017029805056045),(1494,122060220711065),(1495,1017926228882333860),(1497,16040902799),(1498,57179973738535),(1499,139102651064516),(1500,136903694426260),(1501,16711360660),(1502,572011034853392434),(1504,68727664771117),(1505,954875284410507429),(1506,121504558719036),(1507,2576128491667288936085707345477676),(1508,1139538264241643693),(1509,140202162569369),(1510,490949539357368390),(1511,136903694680233),(1512,130306356584580),(1513,138003609215174),(1514,9408911456363406213310),(1515,140204444410040),(1516,122604070322279),(1517,140204444549304),(1518,131406002446470),(1519,70126220951341722831732870),(1520,828755250437587079),(1521,9408965508355497230498),(1522,70126220951341720818466950),(1523,1153060609606779053),(1524,15503532103),(1525,136904768684201),(1526,1022438075987951764),(1527,16711876777),(1528,8486263457566811160592),(1529,1116976830227726456),(1530,1135008822265348120),(1531,12876304794493026664514),(1532,262463237744553761983627837444),(1533,468430992672342023),(1534,15973802153),(1535,1319590975911280644),(1536,19948899517284195091136516),(1537,32038674249289998237229062),(1538,139104932782264),(1539,262470492037476332790507159556),(1540,122060287959187),(1541,1153060608667254963),(1542,130306893258900),(1543,12148138137),(1544,8191327264454321799303),(1545,32039965719555534293139522),(1546,163426221028544491710826299398),(1547,1062977068563013765),(1548,572024230133956687),(1549,69824827506767),(1551,1315111018065862660),(1552,8560329705974398263431),(1555,99517748945029),(1557,130307027828941),(1558,2150158272886700103058918511525892),(1559,8117526774614708363397),(1560,8707881132868618190980),(1561,1071983720074371111),(1562,16912310325),(1563,1071983720075411495),(1564,468418346275381273),(1565,117661570228361),(1566,1071984270166999175),(1567,8389492795),(1568,1135006623040782460),(1569,68726724984891),(1570,32040297801484556246286402),(1571,1040453574143393927),(1572,71939609680763667063554182),(1573,382835107062530056),(1574,229701174859841555),(1575,2535571103424878000936832075251758),(1577,495453140528324659),(1578,468430991934488644),(1579,68723637919792),(1580,116561924366485),(1581,57177356402696),(1582,549493036447842323),(1583,1787996129121157170),(1585,101167217713288),(1586,17614096576441723279861470218716069894),(1587,140752388268240),(1588,4161241129),(1590,7342619381939397869702),(1591,2251609940426824538008949281472556),(1592,1121515618052923526),(1593,999917878961963174),(1594,7181500457),(1595,554003234286264407),(1596,572014334193623102),(1597,92919873871935),(1598,4161241133),(1599,1157563659344142551),(1600,12349513894),(1601,572013783833829438),(1603,3837161484502867968005),(1605,1319612968828518444),(1606,68726725238869),(1608,60480119504941),(1609,98417364140085),(1610,17181958394),(1611,17614096554156082120614521895129235460),(1612,2150158270771006118243477641109550),(1613,98410317652004),(1614,999917328065298598),(1615,468400752277356569),(1616,238717171012993045),(1617,69827377856572),(1618,116004651442196),(1619,105011884302439),(1620,828732157404700766),(1621,495453140528382039),(1622,382843355748802585),(1623,68723436593188),(1624,743151116342337544),(1625,66498890031595287384555590),(1626,25390246427791075900964868),(1627,14430150864),(1628,68725584339012),(1629,25994340330651076257693700),(1630,8523726907),(1631,1044962122311188615),(1632,1130504673486168158),(1633,572025879468318782),(1634,3837206520499544596488),(1635,468400752277233669),(1636,68726725271643),(1637,3468402264857574121497),(1638,15089828501747556081668),(1639,20771378196846996932004104412875571244),(1640,1135008823070654488),(1641,12752167081),(1642,12148064409),(1643,7181320242),(1645,468418346409451527),(1646,29140078370836),(1647,14610393324560650289196),(1648,4021858607171692167176),(1649,108099036648620036),(1651,14647106646730057334788),(1652,2576173060833507544699557974130750),(1653,69825297104943),(1655,25692293401736050794225685),(1656,891803995416363143),(1657,3984965138266129244168),(1658,307041169708493865358073569346),(1659,119688268305299409180672066),(1660,232759024658543926704322306069),(1662,108099036849946628),(1663,262470492369558261266127536146),(1664,9372085538152712339582),(1665,20937491126550655555680635750346932231),(1668,139098422493208),(1670,468422194566078471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a36bca690c69 0xc541ee8b3f1a06 0x28cc3ce8af7928a 0x113c3eb846d0252) (w 0x2bee00288450866 0x1f5c27185450f89 0x2bec170884501d2 0x11b40948af708da)) (q (w 0x10cc422844f1466 0x1da45fa854488db 0x1f0c22880e901ea 0x11b43d7881b0fae) (w 0x11b627180050866 0x16ec57284d51739 0x1d4c3be89fd0b7a 0x2e723ebc6750c3a))) (q (q (w 0x2a042284a338b3a 0x2bde23684330faa 0xb0e0cd81970585 0x214a1a0c3411685) (w 0x1fb423648538642 0x2340a7872495f7 0x136437b8141048e 0x3e4170845101d2)) (q (w 0x2bdc57d87b10f36 0x138c002843308da 0x11b60d986e681f3 0x276a57bc7d510c1) (w 0xa2c51d49db95e6 0x2c2605980ca95f7 0x28fa429c67510a5 0x2dee07c8b43893e)))) (q (q (q (w 0x1cbc0458ba5142d 0x6140a78153015a 0xa2c19f873b0302 0x138c5bd87ab04ee) (w 0x12e4002879d0f66 0x1f6250bcaf701f2 0x8025d8c377171e 0xcdc2f981af137a)) (q (w 0x74c04382d705aa 0x42c229872f06ce 0xb843b980e901fe 0x19b419e8852977f) (w 0x19d4611c61d183b 0x30a619e8ae4984b 0x1dcc50b8c250f85 0x3e425a84e315ee))) (q (q (w 0xad41a48a3a942f 0xbdc01580330272 0x2fd42a287ae95ef 0x8aa2a2c1290f5e) (w 0x5cc0b7809f02a2 0x42c38e4c518642 0x215c2a2886b0546 0x4a43d78bf5067e)) (q (w 0x1c5400384528a8b 0x127c51f84ed07b6 0x22c5d280d497eb 0x8ac3968b9d014e) (w 0x53c0a980ad0166 0x60413b873302a2 0xcfc3d5828b030a 0x2e761fc84e30ea6))))) (q (q (q (q (w 0x19f411b86b9034d 0xad42f080330c66 0x48c0908cad0562 0x2e74630c00501ea) (w 0x28fc20083151676 0x12e404c8a17093e 0x2cee50b83f501f2 0x97a5cecd090ed1)) (q (w 0xc4c36286890396 0xa542a48349068a 0x100420484070e02 0x4e4159875b056a) (w 0xcc0008707097e 0x114c17b83db0056 0x2cec5ce80f507ea 0x3e424f80050866))) (q (q (w 0x1445fa41cb942e 0x97e40a83a90746 0x1a0a17bc44d1029 0xbdc229840999b6) (w 0xff420081290012 0xac4149885685ef 0x100417b84728d8b 0x2424f8433147e)) (q (w 0x3e425c81cb0252 0x151217bca17062a 0x138c00282f70fda 0x1fb43d741cb8396) (w 0x8aa2a2c00505ef 0x2bcc3adc33b066a 0x153c0e082d7142f 0x10042038b971012)))) (q (q (q (w 0x2dec59dc29b0f36 0x143d887c50faa 0x72c07c84b90fc6 0x2fd65c78808973b) (w 0x10cc5bd8c610ff1 0xc5407c84b90fc6 0x11ca3fccb9d0396 0x10041fe88150812)) (q (w 0x2e7418a87f9147e 0x12e43f1849f0866 0x114a204c1cb01f2 0x2cec074870707b6) (w 0x3e424f843310fa 0x206c3f180050f62 0x1fe63ea81cb0812 0x3e43f1840915ed))) (q (q (w 0x10cc07a84530396 0x72c3b587f90f8a 0xf5c1ed825e95ef 0x10cc3f1849f14ca) (w 0x3e40e587f90f8a 0x113450e85fa9677 0xed4380825f0d3e 0x101c1fe81290fc6)) (q (w 0x1f1459d840108e6 0x102440d8af70ff2 0x3e621980f90396 0x191a0d5c1ab0dcd) (w 0x53c12341cb981a 0x165c13e880284bf 0x100c2e985d90016 0x1a2c45883bd07f6)))))) (q (q (q (q (q (w 0x1541ac80f3199a 0x2094090843308de 0x41408b872c8017 0x21540ea87d8876b) (w 0x3e4219886108de 0x184425444098132 0x9f437e800a8bf7 0x17ec6658a410daa)) (q (w 0x3cc34286a90296 0x290c237835900aa 0x10cc412812108a2 0x2c63284528bf7) (w 0xccc2fd84b9096e 0x1543ea87570242 0x1024412846f06b2 0x2182005c0f90866))) (q (q (w 0x1cba204c00510ee 0x1f640468b970546 0x21dc5df86f70282 0x1cba2fdc79d0866) (w 0x91c0468087029e 0x17ea354c7730282 0x14219846f0812 0x3182005c0f90016)) (q (w 0x4a44674409862a 0x114c14b8cfe8bf7 0x1bf659f84330562 0x2dd22fdc3150bf6) (w 0x233c37e47f98b4e 0x1541fa83150812 0x13ec2788a328813 0x15407a88ce8dfb)))) (q (q (q (w 0x3e4412843308de 0xc2c43148038016 0x22c65c7880690c3 0x2643f6837706fa) (w 0x2094219846f0812 0x2e5a204c0f90016 0x242fd4a338546 0x3022fdc0550252)) (q (w 0x7435f4af7885a 0x11bc2fd85448d7f 0x102407c88250866 0x218434145458016) (w 0xdf445884b50012 0x114402a83770252 0x17ec2a2843308a6 0x102407c882508de))) (q (q (w 0x2e00584331006 0x102601983131801 0x1ec41bb837d17e9 0x2c219846f000a) (w 0xa6c5cb400b81f2 0xc844d7822a81f3 0x17ee0ea82d08a8b 0x8aa401c5f305a1)) (q (w 0x9434748618612 0x143b788d09163 0x2cee4ec88b8935f 0x26be04c810d135d) (w 0x30b25bdc4d904bd 0x21dc4d74b9d86d6 0x201a4d7c099000a 0x26ba43ec0f910fa))))) (q (q (q (q (w 0x1f544334bbf86aa 0x2e725fac3b50536 0x2fd450d81210246 0x114c1ab84e709ca) (w 0x2efc005843301d2 0x16c432a4bf5935e 0x30b600f825e9803 0xdfc239804d0749)) (q (w 0x21fe19d887e98c3 0x80645c82630401 0x31960eb8579040d 0x2fd45dfc10d177d) (w 0x21c467b88b297eb 0x183c41181250662 0x11bc02a8359149a 0x22ce00588250866))) (q (q (w 0x12dc1de80f31999 0xd6430786e11166 0x114c06c844f08de 0x22ce00588250866) (w 0x1f5422980e910f9 0x1f5407c487d8866 0x22cc43e4c6b8ec2 0x10cc60d846f06fa)) (q (w 0x6545de487d8016 0xdac67f8ccd0e16 0xdf4635887d0242 0x1541ac8a4d135e) (w 0x2fd4412843308de 0x1aa21accbbf0016 0xe8a385c79d10ee 0x126c28e84231762)))) (q (q (q (w 0x17e4234844b0e16 0xd6427180050f3a 0x113c25a845301d2 0x33fc4b6470b8866) (w 0x19c046872f01ae 0x2cd40a086f70e76 0x21dc27287b301d2 0xd64002879d0016)) (q (w 0x31943f2487d8e16 0xcb43ad8655035e 0x3fc397808710d6 0x1dcc30786a90216) (w 0x26145fe46a9896a 0x1aa438348b3971e 0x21dc1b4887d108a 0x138c002879d0f66))) (q (q (w 0xd6400584e709ca 0x333423946a98e16 0xdac1b483bd1762 0x1aa43ab87b30866) (w 0x1e7427284e70e16 0x1aa61ac800b000a 0x11bc1ac8bb10f39 0xd6600286a90866)) (q (w 0x1a4c1d48afb0101 0x3c34084b907ae 0x114c07a80ef01ee 0x1421983f518c2) (w 0x113c00584e506b2 0x8dc15746a98866 0x19542e6834c8e17 0x18cc18381a510fb))))))) (q (q (q (q (q (q (w 0x27aa4d7c60f062a 0x2ff43b04afb834a 0x2cd62e985a70b52 0xad43198237034d) (w 0x1a1c1154bbd862a 0x183c5de46878eb6 0x11341ac800b000a 0xef4361870706d6)) (q (w 0x2c27384e507b6 0xf3a5dec6a906ae 0x28c41a64bbf865a 0x29144598bf097eb) (w 0x11cc1d389e50852 0x2d3c0038cff00ce 0x192c219884501de 0x4a41ab83590016))) (q (q (w 0xda41b582e113b2 0xd5c2718369077a 0x139427386a9177a 0x1bd44d740078016) (w 0x13941ac860f0dc2 0x2c354835709ce 0x139c27282f88dc3 0x69a4f2c00b06ae)) (q (w 0x18cc15a82370066 0x16c42ea4bbd862a 0x1b0c2268bbc97e3 0x1aa43078357101a) (w 0x1b0e002800b06b2 0xa943618add1149 0x2c307862b000e 0x1aa2361c43306b2)))) (q (q (q (w 0x1e42406c6c313ca 0x126c239851d009a 0x10cc234844b19fe 0x139400783570bf2) (w 0x1da426c80ef0d52 0x1b0c2198add108a 0x138c0058007101a 0xf7459a400f86b2)) (q (w 0x2c354800f07aa 0x10cc1ac880d15ba 0xc840e54007800e 0x17cc16c833b0eb6) (w 0xcec57f400f8bd6 0x72e3da855b130a 0x26c059832102e5 0x108c214873912a6))) (q (q (w 0x11cc38c804d074e 0x2dec5ce8cff0096 0x114407480ef09b2 0x26437087af13ca) (w 0x1aa41ab80070ede 0x10cc27184e509ce 0x1e1ac800b000a 0x3bc07b868519ed)) (q (w 0x2ef204cc453089e 0x183c2268cf70d7a 0x1544c984030132 0x26621983f508de) (w 0x185c07780f717f1 0x26444c84511756 0x11bc4c9805504ba 0x183c41183f5104a))))) (q (q (q (q (w 0xd6400580050866 0x3d46774099800e 0xfd4412845308de 0x1aa600383590866) (w 0x219418982970551 0x33d419886150d06 0xf6c1ab843319d2 0xdf41b58a4d00aa)) (q (w 0xad411b85da8553 0x4e45708345068e 0xe7467482a90242 0xd5c005836b0736) (w 0x11bc02a83db089a 0xd6400388250866 0x1c72005c6a90132 0x33e4412409981fe))) (q (q (w 0x10cc2288add000e 0x69a003c3590016 0x2e15982b1046a 0x17ea154c3d70745) (w 0x22bc32a8801065a 0x1f542c385850b12 0x1400387a90536 0x20021acc0070f7a)) (q (w 0x16140e081d50a96 0xcfc168439d8b0e 0x204c00287a9073a 0x1ef43ea829b06b2) (w 0xe7454d4359800e 0x161c21985890bd2 0xcb400380050f52 0x16143f688130caa)))) (q (q (q (w 0x16241ac88bf101e 0x153a002c0070b06 0x7543dd8bb10fca 0x2f7c2ae40078382) (w 0xf5e33c839886b3 0x5122fdc57d17b5 0x9c44c246838932 0x1d6c48281aa8d53)) (q (w 0x74c64041ab8676 0xd5408281170fba 0xaf410046c3800a 0xaf621989c28403) (w 0x248c16a81990355 0x60a0d5c6c30536 0x1aa43da46c39766 0x17cc16b857b106a))) (q (q (w 0x329c16b46a985aa 0x192c35487bb0dc3 0x1e4600281ab0f82 0x19e426c833b15c9) (w 0x1e443e147d58ee6 0x1f0416a85ef0faa 0x1e4616b80050356 0x6ac3c888550f89)) (q (w 0x1e440d580068f23 0x142fd87c0800f 0x1e0d580070f8a 0x1f020d5c1af1249) (w 0x1400382e305b6 0x17ee26387a0800f 0x1e46215842d0f41 0xa76115867f0539)))))) (q (q (q (q (q (w 0x15023eac4fd0f41 0x2343ee480d8b4a 0x2882422cbe10282 0x16a44c84865810a) (w 0x26462cf822a914b 0x1c724f2c0870e49 0x14ea510c08d010e 0xdd254dc53d17a2)) (q (w 0x1145e84add9196 0x22ba570c53d0a76 0xa0c5e34b358b52 0x2196147886496f7) (w 0x825d5c595189d 0x182a5dec4c709ae 0x1e82305c6790932 0xffc2ea4bd182a6))) (q (q (w 0xc741624bdf8bb6 0x2fe619182c497c3 0x22da60dc6770c05 0x136428f4c4f86ea) (w 0x31ae2dd877c98cb 0x1e822fdc4d70bf5 0x70a642c4f109f6 0xbc20e1c4c7177a)) (q (w 0x2fd2644c4c509aa 0x23f445f4bf58662 0x9f45f84c8f862a 0x332e4ff855a97e3) (w 0x52434180ff1441 0x7543544a218932 0x336e66683bc99b3 0x22fc55cc3671571)))) (q (q (q (w 0x1d2a672c315195a 0x192c33d4ce98312 0x33be2dd88e099db 0x33d60c28bb30ce1) (w 0x215c2f7833f09fe 0x2ff433082d699f3 0x33b440c8cf903aa 0x25645c84ced800a)) (q (w 0x1e84338842d0bde 0x14740a98bb3082a 0xcfc27f8181030a 0x6bc462820499f7) (w 0xb6461d82a10456 0x2ff433085bb0b7a 0x2e3c295857903aa 0x112c24d867b19f6))) (q (q (w 0x23fc25a879308d2 0x1c67682e10ece 0x1f72462c005102e 0x144412f4ced829e) (w 0x1e4c0a288450a2a 0x21164e1876084bf 0x211267dc0331111 0x301a422c2e319b2)) (q (w 0xde41bf829719f6 0x12dc23982b1056a 0x211407a88ff0972 0x2c2c00383150866) (w 0x329c16948458866 0xdf44d188ce9617 0x3d466c87610b52 0x1952467c2e3000e))))) (q (q (q (q (w 0x2764343822d034a 0x16a44b884e70dea 0xb8c3a98cd90ec2 0x183c67249a38c1e) (w 0x2ea63ad8ba899ff 0x15f467f8197035e 0x12e425b89a3000e 0x1c18a88cf1282)) (q (w 0x241ab8cac919f 0x21140038315119e 0x6bc47e8ce4908b 0x1dac07a89d90d0e) (w 0x144424c88450f36 0x15f433b82e317d6 0x21164628007062a 0x114a467c2eb1441))) (q (q (w 0x139c27288fd973a 0x48c63b843312e2 0x201c2d482bd0242 0x3d43ef82e319b2) (w 0x1c40d88cf0ed2 0x21164628677108a 0x2e5c16b86611069 0x260c1b048c583aa)) (q (w 0x23162bd88c4919f 0x268e25c84b70d4d 0x1394090812311f9 0x2012510c9c309ce) (w 0xcb419d88b3106e 0x50407f87dd10d6 0x21ae170858b0c96 0xa2c5cb89cd1009)))) (q (q (q (w 0x23c3ee874b0546 0x162c4358c77810e 0x1440b860f05c2 0x128e27f84a28b17) (w 0x162c40c884505c2 0x24f22c5c0050ece 0x10b43a5893d8312 0x147c55984f30f42)) (q (w 0x4a466cc49b0a4a 0x33fe19d82d899cb 0x3392681c1d51166 0x11a422588ff096a) (w 0x21140038315000a 0x162e002858b102e 0x162e2c588450731 0x21aa422c4ff0a3d))) (q (q (w 0x167c09e86470c1a 0x1e4c343825f0642 0x276428a86751032 0x31ec41b425f8a22) (w 0x22bc2a785dd0382 0x97a435c5a906fa 0x267463b425f800a 0x19d440c825f0292)) (q (w 0x9c416b425f800a 0x75463bcbfd1166 0x201263dc81d100a 0x97c3b34d05903a) (w 0x18544b8425f800a 0x97c2c54d0789ca 0x191c2ce87a084bf 0x1d9c170825e9a17)))))))) (q (q (q (q (q (q (q (w 0xbe4228425f800a 0x10cc47e42f988a6 0xac4204891891fb 0x48447e440981ea) (w 0x343e27282f891fb 0x19d440c8d1189ce 0x3d43ed862b0866 0x1c12f80050b16)) (q (w 0x23f609188fc9a27 0x114a68ac28306a5 0x3d40f084330812 0x48c09087db000e) (w 0x201212fc00504be 0xa4c2f08d0312e2 0x19d440c882504be 0x97e0028d130b16))) (q (q (w 0x2012204c4d910a5 0x1440c886b1166 0xb8425184e313b2 0x214e002825f0ece) (w 0x1421987ed18f5 0x21ae002876705c2 0x21aa63dc30b02e5 0x3072429c58b10a6)) (q (w 0x3212435c61d0f26 0x187443586410b3a 0x5660ac822a90d7 0x4a4689c49b18c9) (w 0x19241858ce49a2f 0x13f427987a10b3a 0x97c234844b1a2e 0x142c584d910a6)))) (q (q (q (w 0x97c33c858a84bf 0x214e21387068b17 0x97a672c28b1399 0xe6268bc58b0732) (w 0x179400543998b16 0x34661a485da8b17 0x2b92596cb2d0811 0x27f43eb8627098a)) (q (w 0x2382313c7530c3a 0x17942a447d780c2 0x347620e89fc9a37 0x2072335c61d0cd6) (w 0xd5c5ce4d1f89c6 0x2e7603f8c4a86af 0x23e63ad88b911f1 0x24a24d5c9ab0455))) (q (q (w 0x6fa4ebc29313ae 0x2dc1154c4b8482 0x348e0ee87dc9a43 0x1a9629c86a50a79) (w 0x156a692c5710f61 0x15c43aa4d278b7a 0x34ae2b8879c9a53 0x26aa696c2670415)) (q (w 0x1e1a4d5c2d903b6 0x7446934d2f9166 0x13343224d278456 0x26ae3ad89aa9a63) (w 0x2aaa057c0af0455 0x14ea699c1e30eb6 0x191a69acb6d0476 0x218a69bc61f099a))))) (q (q (q (q (w 0x1dd43b0486389b2 0x181e17286069a73 0xa4269dc5bd1705 0x99606a80cd04ca) (w 0x52269ec75b0e61 0x69432c4d3f85ca 0x264631089909a83 0x191c2cf875b015d)) (q (w 0x63e2ce818e815f 0x2db26a1c5050d7d 0x274a6a2c6410bd6 0x48c4124d478ace) (w 0x3526198877a904b 0x4da6a5c3d90e41 0x12645a04d4d80da 0x8ac2df820a9a9f))) (q (q (w 0x18842ce859f1432 0x1e6c32286490c3e 0x35463cd84d90642 0x2db42d385930bad) (w 0x14ac2bb82190416 0x30ec069874e8baf 0x16fc13984230852 0x82c69685d712ea)) (q (w 0x11a42bb8d5103b6 0x2c7a2ebc2870ae6 0x66c00a8af906ea 0x63c2048b1f8aee) (w 0x14ac55385bd0c3a 0x175e2eb844b0aee 0xc8432289910c91 0x10bc2ce8d449323)))) (q (q (q (w 0x148405980bb0c02 0x31943ad818513b2 0x264456884e30432 0x175c404879b09b2) (w 0x2c663358b188baf 0x2cb22ebc7ed0bad 0x175e2eb87b10ede 0x25d26a8cd111039)) (q (w 0x76c67f4d539256 0x1d6c0ed8d529aab 0x191458f8be70642 0x1a9258fc4d9031e) (w 0x2b7600a819715ba 0x238400883750d49 0x35144ba85bf0b3a 0x264410c81db0416))) (q (q (w 0x15dc2958add1aa7 0x355e26c84690896 0x156c2ac81dd11c1 0x1e1c510881c9ab3) (w 0x288621987790f1a 0x1f3c4d4830b0789 0x70447543c59002 0x1d6c1e285ef05b2)) (q (w 0xa1c219881d104a 0xf1612782191442 0x13945b4843305f1 0x28844c883c509ce) (w 0x281c26c862b00fe 0x1d821e2c573050e 0x281c1e280091aa2 0x10cc3158573050e)))))) (q (q (q (q (q (w 0x138c28f43c58eea 0x175c6ab83c4904b 0x288632885d8878b 0x13642bb852b1aa5) (w 0x3d4234844b0ea6 0x2df26a8cd4f078a 0x355e2908d538846 0x16a440e8d5b89c6)) (q (w 0x1d842b98d5d89b2 0x34e26afc0f50866 0x136428f84e3103a 0x357c24c80f50866) (w 0xf162eb83c51aa2 0x26446aa85ef163d 0x34e62258b1f89b2 0xaf26a8c3c50ede))) (q (q (w 0x13943ba875511fa 0x35443d3881d09ce 0xf143cf87a90866 0x353c3aa45d78bae) (w 0x1264632477581ea 0x1dd43d3881d09c6 0xf142eb80f50eaa 0xddc23743c58866)) (q (w 0xf1633c83c48baf 0x2cb23bac27d1591 0x23f61e287c50ee6 0x34e2596c4d91321) (w 0x34e61e286790ee6 0x207427184d91aad 0x19e469c87e50f76 0xf143ce857311fa)))) (q (q (q (w 0x16f410543c58866 0x31be2d58c6e91fb 0xfda69cc33f19e9 0x6841574d4f8142) (w 0x355e0ba80cc9aa3 0x295e3ad8a5714ed 0x172248dc10b1235 0x10cc6884a7796ca)) (q (w 0x28440a14b658c56 0x284607a876701d2 0x206433a84d910d5 0x17bc6604d11878a) (w 0x8646afc0af1983 0xc2c3c982ed1a7a 0x35861e28d1109b2 0x76c49589ff0abd))) (q (q (w 0x2bc2c9859d0676 0x27fe29584d916de 0x29c12180a51861 0x77452f82d89863) (w 0x18e4618817317e6 0x18846aa8b2d0456 0x35844ff85ef0c1a 0x136418587930896)) (q (w 0x14ac14385731a22 0x11226b0c3c50f5a 0x3582072c0e5095e 0x202c3ed8d1116ca) (w 0x10cc5b28d05078a 0xf1468887db1016 0x8641948d5e895f 0x13643c982ed1a7a))))) (q (q (q (q (w 0x35525b2c3c51a22 0x27fe4ff83210f92 0x18e46188bf302e5 0x2cb4190822b03ba) (w 0x17bc3108d5505b2 0x2d941a6832d13fe 0x15cc14387930896 0x1eb425784d90a56)) (q (w 0x18ac68783c50f82 0x103421987db1016 0xc224ffc3c51a22 0xc2615088d501ca) (w 0x6925b2c07103cd 0xda437a8c6919ba 0x201440e84e508a6 0x344420684af13fe))) (q (q (w 0x1f043ed880b0866 0x1e82257c3c50f5a 0x1674288833b160a 0x1e4c3238645015e) (w 0x18e461849ff89b2 0x17bc6aa8b2d0456 0x20c3ee4b058a56 0xd40a180a91a0b)) (q (w 0x191c4ff859f0b3a 0x1e4c0a78153160a 0x27fe26c816f02e6 0x27fa687c1a10db1) (w 0x1364225816f02a2 0x12c3458d4093ff 0x14fc2d3837106be 0x30ec0cf81a10abe)))) (q (q (q (w 0x63c28881431422 0x13cc27e87a10b3a 0x3c2b9828708d2 0x3a43c984d903b6) (w 0x1d9c6aa82a30bde 0x1f6c07b80ef01ea 0x9cc6244a119016 0x28426a0c0bb016e)) (q (w 0x3c6a0818509c6 0xca4190875b03b6 0x3a43c9846913fe 0x1eb407a876709b2) (w 0xf143e084af1a22 0x7c613081f093ff 0x29d2508c10f1521 0xa6c6134a918a02))) (q (q (w 0x3e616d80f8984f 0x27e263ac57118e9 0x158c4e9435b86b6 0xa76482829c93a7) (w 0x2342462c2e31189 0x160c5d542c38586 0x27e62c28c6e91a3 0x8025d5c26b1a81)) (q (w 0x281c51d42018572 0xb1c26f8acc8573 0x30b2163c3270236 0x19d43134a3b81fe) (w 0x2be19080ae8c4f 0x2d8a007c19d001d 0x6e43ad4acd8b06 0x248c0cc88f896c7))))))) (q (q (q (q (q (q (w 0xa6c16f89cb05aa 0x1dc60343c5878a 0x17624e5c42711f3 0x6ac1154c079a96) (w 0x30b605785eb0c42 0x624637c07b0271 0x357e1eb83c49a83 0xb620e5c1d50395)) (q (w 0x13cc3ea4d618bde 0x60405d8bd08fab 0x2dbc2ce87d5030a 0x30b40e7833b1ac2) (w 0x2f463c9830b09b2 0xb62616c5651009 0x6ac3ad8bd10f92 0x15843c981d50a56))) (q (q (w 0x30b46af880b04be 0x202c257825f0f82 0x6ac05f44af9abe 0xb842b288050a56) (w 0x1eb205fc5610f26 0x4046914bd194aa 0x22e416182d513ee 0x1e4c40e8805181e)) (q (w 0x1752607c2dd0536 0x271c3434d238472 0x109c5e349c78eb6 0x22e44d388049ac7) (w 0x97c16d846d0aca 0xa6c3c9880b17a2 0x35966af8767095e 0xf8c16c81790a39)))) (q (q (q (w 0x14fc3ee837503ba 0x5cc0b881b9022e 0x18e4582822b108e 0x35540578b2d0c42) (w 0x10cc40e88050a56 0x11a424d829b0f26 0x12bc19384d90896 0x2cc0c148479abe)) (q (w 0x187c0a989f1015e 0x1474215842d0f42 0x1d2c26c884709c6 0x1d9c24d8d650312) (w 0x12bc3c9844b08d2 0x10cc60748479abe 0x303e6af84af108e 0x1f740dc875b15dd))) (q (q (w 0xafc16089f70202 0x303c27189d91172 0x1e4c14d884705ba 0xe9215fcd5f095e) (w 0x12be2b983a31396 0x6020f9c1f30b71 0x68c159484782a6 0x2bbe04481429397)) (q (w 0x14ac2bb85bb154d 0x357e2b981e8981f 0x359e03f8d65850e 0x14826b4c42b0a41) (w 0x14c6714d6b8faa 0x20126b6c8ed0a9e 0x10cc68889ff1aba 0x34461e287ad0ae6))))) (q (q (q (q (w 0x2a46b5842b0f41 0x19240b981bd0b3a 0xc9c3c282191212 0x34443c984d9165a) (w 0x2a61e282bf01d2 0xdf43d685731ad9 0x20644ff88050b52 0x3dc07780a90cea)) (q (w 0xf1415f87c101ea 0x67c03f8d5e8153 0x3a43b38327146a 0xf143d68287057e) (w 0x167c61843c58152 0xf1459580a89213 0xf162b087808153 0x19e405480f5000e))) (q (q (w 0xf1468b49ff857e 0x2a433c89ff0ec6 0xf14175860a878b 0xb6c05443c58152) (w 0x27fe54082be8c17 0x2a06141827d0db5 0x22cc618c5bf11c1 0x2fc37b8b8f17fa)) (q (w 0x3d43b38565100a 0x3a4054880b04be 0xf143e08469057e 0x2a205fc60b0153) (w 0xdd2054c0bf13fe 0x13cc28f40bf87c6 0x15bc002425f898a 0x1cc2054c0a9057f)))) (q (q (q (w 0x1eea1e2c20b04e2 0x17ac322460b8ad2 0x17cc1508d268e63 0x344613888b293ff) (w 0x83e107830d1829 0x11c2693c2970565 0x1e243d14d5d8246 0x13c0e64d5f8f5a)) (q (w 0x2b7433c8b1e9ad7 0x1e2458fc5770a56 0x1e4c69e4d6d8aee 0x35c6215851c9adf) (w 0xdbc22d87d50f42 0x27c69b853f02e6 0x67c6b7859f0652 0x2f440c4874b1ace))) (q (q (w 0x2a43f7852b09a2 0x357a5e8cd6d05da 0x2a45e887ad0aee 0x357e2bb878897a3) (w 0x2f443b38d6d8eba 0x110443a4bd18152 0x10c2334d73820e 0x210a6bac373126a)) (q (w 0x2ba3e6c61d0f9a 0xcb44a148438bde 0xb526bcc2b11aef 0x35ee0ee88439086) (w 0x29b26bec1db0455 0x1dd41a84a6d84f2 0x1a2a3bac1a5069e 0x8b43d8877500ea)))))) (q (q (q (q (q (w 0x1e7c3d48d3d05ee 0x484315813914aa 0x17e417684470246 0x29543ce4d7f97a2) (w 0x34f26bfc1331afe 0x2bae2238aeb0b3e 0x210a4c8c1db1321 0x1364421c1e70382)) (q (w 0x34f410c8571050e 0x8644214d81888e 0x111c6928d3d050e 0xbce0d182f29087) (w 0xbb46bf812f1b01 0x34f2097cbd10bf2 0x4640b94d25888e 0x4bc3e84d818136))) (q (q (w 0x4646bd8718825f 0x864194809f02e6 0x13443b78d3d1296 0x4bc3d181890e72) (w 0x2f442fc82ed0152 0x2d40c2412f9afe 0x14fa6bdc4fd0fa3 0x2baa6bfc59d06de)) (q (w 0xb52575c5f905da 0xc2c15882931322 0x13443ab875315d6 0xbb4054812f0eba) (w 0x62a4c8cbd10bf2 0x8545644aeb8d6a 0xd341a88c0103ce 0xb4c16a832d0382)))) (q (q (q (w 0x167c32385ef0c1a 0xd3210ac2871a7a 0x85418582b11aee 0x19d43b58d29050e) (w 0x1d8c3a987551322 0x2a43ae84d10eae 0x2f442fc82ed025e 0xb8c46286a8825f)) (q (w 0xd0405746a983aa 0x132426d87a0918b 0x2f4659382049323 0x2612694c2630455) (w 0x17bc2ad87b51aaa 0x1cc60ea86450e62 0x2f926bbc52b0395 0x15ec3c44be583aa))) (q (q (w 0x361628282f09b07 0x2f426c3c2830349 0xacc3da819f0832 0x75414985f3106a) (w 0x2f444da8be497a3 0x2f462348d030be6 0x2f42688cd1117f9 0x5742324bd18fda)) (q (w 0x9cc495817d07da 0x17d441a8c0b0f6a 0xc843ad8d550be6 0x1cc426881d50652) (w 0x1cc63f684d10ee6 0x2c6a6c4c7ed1a05 0x72c288883d07da 0x17bc2f985f50c8e))))) (q (q (q (q (w 0x36263f684d11b12 0x14440be815d10e9 0x17d441a81cb04e6 0xc843ad8a570be6) (w 0x7546c4863f0652 0x1cc43f684d10ee6 0x72e0548bd10f6e 0x19d420487cd1a75)) (q (w 0x4ba398c4d10813 0x361c1a941cb8396 0x18542544835869e 0x15e40e544a98872) (w 0x52c254412f825e 0x1c2437a8bc70982 0x176c56484270d5a 0xd24323859317e2))) (q (q (w 0x18ac1858313061a 0x834564414b8152 0x1a2c0e5c775106a 0x189c37e8b888953) (w 0xc2c1a488ba8983 0x1ab614a82b08c4f 0x169c19688030abd 0x11d442d882906ee)) (q (w 0x41c39746fd88e2 0x20d6083893a8eeb 0x206242dc42b1621 0x13446c187930812) (w 0xad411783528813 0x7447048bb8626 0x295e2bc8d769277 0x295a5e8c56f0ba5)))) (q (q (q (w 0x106449d4d3b8c96 0x7441b7855d0ab6 0x17b4310861f08ca 0x34ea0e8c5790a56) (w 0x297c6b0493b89c6 0x169c42e4d3b8c1a 0x21765c78bfd06ee 0x14da0e8c4d103a1)) (q (w 0x26d400e8205087e 0x22cc5f2841904ce 0x15e42958b8f17fa 0x217649d885c8a6f) (w 0x30e43b789a71659 0x11941b385210846 0x24ee26885ed0bde 0x1e4c59682191add))) (q (q (w 0x26d614281e8934f 0x35be32283291a49 0x15bc26880e91276 0x74010835e9277) (w 0x35de1b9836f07a2 0x63c5f383d11a79 0x13cc6bb84650bda 0x24ec5f3c4d109fa)) (q (w 0x4bc17689a701d2 0x4c403684a89277 0x24ea4d3c0eb01e2 0x63c588493b90ba) (w 0x13f42798d3b1a7b 0x2a42348d1309c6 0x138c4554d1383aa 0x7041a9812b0dfa))))))))) (q (q (q (q (q (q (q (q (w 0x269c0f481e7055a 0x1f1c23482870ae2 0xbb43d187ef0fd6 0x2a449d84d91a26) (w 0x34ec6b7493b825e 0x14644b283a89a27 0x2fb43da49658846 0xea41d3836706ee)) (q (w 0xe941b38bec8f6b 0x1a3c025837f17ca 0x11a43da8427077a 0x48c09584a89adf) (w 0x1a2a6c1c0eb01e2 0x361e0e5813700de 0x11d2586c12d1619 0x144443a4be997d2))) (q (q (w 0x35545d585f5030a 0x4c403784a89b13 0x13cc6bb84668953 0x2f941c785111b17) (w 0x14ac2bc8b8f14ae 0x3a426c864b08d2 0x15726c6c93b025e 0x7740324c319862)) (q (w 0xd7c049838f0172 0x1194052809f1aee 0x17b430f8173106a 0x276405783210a8a) (w 0x7a4156834c814b 0x280414389a7065a 0x363e3bc878d0ede 0x29428884fd1b15)))) (q (q (q (w 0x13640748d8f1b17 0x24ec176812f0ade 0x13640748d8a9b1f 0x36341768d8f0f26) (w 0x175249dc12f1276 0x19445e38b7d07b2 0xd3437e8331065e 0x79c15681a10382)) (q (w 0xa1c2b889a703d2 0x360c42e82ed0f46 0x24ec3e387eb0fde 0x1c6a37ec12f0152) (w 0x5cc04d893b829e 0x7044b449a782de 0xa1c2718d131b1b 0xbb43ce8d2b014a))) (q (q (w 0x1dcc09780e910ba 0x1bf43db84d10f82 0x48c6a64d138152 0x21741768d8a9a57) (w 0x1edc09780e909a2 0x344c37e87730152 0x187c21f88c68dfb 0x1aa43c0485d89be)) (q (w 0x1aa637e857b8af6 0x1bf23c0cca103d1 0x1aa437e8b1f1abe 0x1bf66988b108d53) (w 0x108c63384e317d1 0x137c204856f0f6a 0x127450c48c78af2 0x10942df80a11ade))))) (q (q (q (q (w 0x1ed44b289a501a2 0x1d3c628828d0166 0x15bc5b4879b1026 0x75426f84090cea) (w 0x292204c8c70af2 0x1e6a3dac4df17ce 0x4bc07487b50fda 0x1e6c6c547b585da)) (q (w 0xbb43da84df0cea 0x3a409881890812 0x4bc07580f10d52 0x6c39885368813) (w 0x7440c78be50c82 0x75426f852b0356 0x206229bc4690af2 0x1ec23dac7930e62))) (q (q (w 0x1fc29b876f0e62 0x2b246494537826e 0x2c9c12782d9040a 0x2ff44598d110832) (w 0x1a2c0ea8579171e 0x19c03f806f0f62 0x19d440987e3026e 0x1aa407484090a6e)) (q (w 0x102609780eb01e2 0x15e40d581d1031d 0x3c27e84f31432 0x74626f81d514ae) (w 0x14de17688430f61 0x3c459833b1b11 0x137c29b81d503a2 0x3a423487ed0f6a)))) (q (q (q (w 0x1aa4204812d025e 0x1364422400f825e 0x3c3f9849b0cea 0x3e35480a908d2) (w 0x3a0abc1570041 0x143445641d19abe 0x25437e44098b76 0x1dfc49784090642)) (q (w 0x7443f986730c3a 0x3e00786a90152 0x1cc204ac4db05e1 0x1f1405487b70ee6) (w 0x2520e8c00f0d52 0xec06640958992 0x10a403544098082 0x1acc1bf806b8316))) (q (q (w 0x3ec34b86990cfa 0xbb405245378012 0x11c42718a5709a2 0x3a4052c43b01b2) (w 0x2a43ae8753025e 0x49423846a983a2 0x1b7c34f84e50872 0x109c0c586b10d5e)) (q (w 0xc401383a91342 0x2a435485370002 0x15bc3b18009025e 0x7443b3876b081a) (w 0x3a405280fa8a6f 0x1d8c0e5869d0ea6 0x2a43ae85370ed6 0x2960e8812f0eae)))))) (q (q (q (q (q (w 0x1a76272843908e1 0x4941d484270dea 0xc0008031004e 0x15bc004812f014a) (w 0x1d8c0e5868d081a 0x1d5c3b3876b0a6e 0x1a5c07d400383a2 0x337a013c0090cfa)) (q (w 0x109c2ed85d90b32 0x35b2052c6f91606 0xe0e880030152 0x2a40e884c10eb9) (w 0x13c46bb40038006 0x164c211891681f7 0x2b2a092c6410a4a 0x109c32b88290c2a))) (q (q (w 0x4be2b78627068a 0x74666e8d490699 0x512260c10f0005 0x14c4665453785c2) (w 0x1472298c81f0b26 0x157c2118d77083a 0x50c033805d0752 0x1254233836703ba)) (q (w 0x1a7e01d81428d2f 0x1aa61968d7b1aed 0x8c298830b069a 0xd8c14387370332) (w 0x17b42b786970e32 0x1a7c29b83670be2 0x119c2308441087e 0x1a5a298c4d1092a)))) (q (q (q (w 0x14c43ee87ad0ae6 0x10fc34f85370be2 0x125423384610882 0xa2c39c453189a2) (w 0xb845194537850e 0x7541708c768d2f 0x130429880028d5f 0x157c20f80648983)) (q (w 0x2b40664531871e 0xd8c1af8b1a8dfb 0x15dc4a847b587a2 0x612260c0030982) (w 0x19145d588438a22 0x2424582875b0a8a 0x4fc0b7817302a2 0x4a4234852b042a))) (q (q (w 0x2a42b8877f0fd6 0x2c441e98bc6918f 0x183430f8d3b1802 0x358a484c0a90fd6) (w 0x2bc313812f049e 0x1dfc3f583511212 0x24ac032412f8152 0x191c057859d1756)) (q (w 0x11a4097832d1ac2 0x14c418580a90efe 0x2a43f981dd0a56 0x4a40048a110276) (w 0x15c41438313061a 0x2a426c86af0f46 0x1d043fc855e825f 0x24ec09dc08300ba))))) (q (q (q (q (w 0x5bc03381e70382 0x242601a82870286 0x14ac484812f0429 0x1dfc3f58129118e) (w 0x1e8c2b8830b0fe6 0x1fbc05484d90d5e 0x23438d412f8152 0xac407486f70282)) (q (w 0xb8434b8b970526 0x144427e8d3c842b 0x35840be818502a6 0x231c19081db1756) (w 0x2a4295877f08d2 0x13043f9832d0f6e 0x1dea34bc0030152 0x3a45088cdd0096))) (q (q (w 0x14fa357c1290012 0x49438d863f0076 0x67c6b0813b0546 0xc840f481db1aaa) (w 0x1abc0a1890900ce 0xa1c295877f0fd6 0x1a5c05482150f46 0xcb4198857109b2)) (q (w 0x8543d18287069a 0x1fcc3f787b7025e 0x4be05480030982 0x4bc24c86791681) (w 0x10fc230412f8006 0x85621f845e8277 0x10c451444c98992 0x1a5e41f84710562)))) (q (q (q (w 0x1d2a357c5e308dd 0x10fc2fb46f780f6 0x66c0ce83d1118f 0x24be30e8c289213) (w 0x24ee24a843f16a1 0x13224b2c4951565 0xd8a264c61f13d2 0x63c00e89e987a2)) (q (w 0x2c6c6b981eb0bda 0x1e9a508c4d11aee 0x31aa514c5730aca 0x1f44da4a3389f6) (w 0x295e0e08d60936b 0xa42130c26105b1 0x177c40e4ac9847a 0x97410b4acb92e2))) (q (q (w 0x164c2bf8d44960b 0x2c7e2fc854313a6 0x1752525ca4b1025 0x14ac2bf49d593aa) (w 0x164c0cf853f0a82 0x26fc2ed81e906ce 0x1baa144c28900fa 0x2b8c1d249bf8cfa)) (q (w 0x2e5e40e837d0862 0xdf42f1883308e9 0x7c416c4be7903a 0x1a863508b7c83e3) (w 0xdb25f4c2dd0585 0x30a61d383a30056 0x69a04bc09702e5 0x3ac347402f805e))))))) (q (q (q (q (q (q (w 0xb6c1634c6b81e2 0x328650e85389927 0x1d82665c0030ec1 0x15a44044cdf8ac6) (w 0x34c61be89029a27 0x1a9217bc62b05ed 0x149c0e383bd1162 0x1034457854f0b0e)) (q (w 0x21b447b836707aa 0x2e9c54f837d1a62 0x209456546a58b52 0x259449d86be904b) (w 0x22c62688b890b3a 0x125445888250f61 0x492412c4d10eaa 0x186c68048b18c3a))) (q (q (w 0x13445598525024a 0x8b46a54125892a 0x2c7c4e98b7d174e 0x49458fc5a9081a) (w 0x18ac24a82871162 0x2c7c684412589a2 0x18ac4128125050e 0x4962b7800909a2)) (q (w 0xbdc3d885a91585 0x68c65a42f786fa 0x23ac0f48333038e 0x23dc1ea82870d4a) (w 0xbdc54f807f1a62 0x2a4315837d10da 0x17e409482ed0afe 0x4963ac856f024a)))) (q (q (q (w 0x274c2ec83d90dbd 0x300c0e482830d8e 0x14c41b832f0662 0x23b42a78ba70bba) (w 0x1ec420685a9115e 0xbde1be879f0f52 0x178c2118b131039 0x2c6a352c8af16fa)) (q (w 0x164c1b385390be2 0x23e23acc9170746 0x178c21c843b148a 0x138c40e8831172e) (w 0x1d6421184270a3a 0x134424a86a50b56 0xcc65a46a586fa 0x23ac0f48427038e))) (q (q (w 0x21b403f8d3111ee 0x1a943b5482586fa 0x31d40548287104a 0x8e414c46a5953e) (w 0xf641de87210d6e 0x20945ba8ba716fa 0xa1c20685a913a6 0xbdc63a8a9f0d4a)) (q (w 0x19d42b780a90c56 0x4962fc857f024a 0x164c48b842316b9 0xa662688b890cea) (w 0x1a5c0e88cc719f9 0x11820e8c34d0ca2 0xc2c32385ed021e 0x1d642c9837f03a2))))) (q (q (q (q (w 0x1d8424a891716fa 0x202440084d1050e 0x6fa0e8c7cf0532 0xfdc0518541007e) (w 0x13cc06e8d770b3a 0x10a428e874509fa 0x15fc3dd81d10846 0x15bc3d384d10bf2)) (q (w 0x28e0928761092a 0x10ac069882b0521 0x1c4c3a280b10106 0xdcc5e48d770e6e) (w 0x2ad42f8843f06ce 0x12540518115109a 0x13442fc857f0ec2 0x28e09287870f4e))) (q (q (w 0x74648b8ab91871 0x52c1de84e51981 0xab409a8121199a 0x68c4e7834d06a2) (w 0x20043e782ed0f76 0x1fc0948287081a 0x16742a0414b8f4e 0x13f42798d7701ba)) (q (w 0x109c535814a85ef 0x7a40e0819f03a2 0x2024051807f11d6 0x4943d382870532) (w 0x17e42b7857f09a2 0x19d44978ba28147 0x52e2f2858c824b 0x1cb20e8c43f1215)))) (q (q (q (w 0x40c4f24299823a 0x12540a2899d0292 0x3c4158469785c2 0x1b1c36886810626) (w 0x20745f381230bce 0x11d2340c86d1062 0x2852352c123070e 0xe1c47646b78876)) (q (w 0x35dc55a43878246 0x19d424a89651276 0x743da471389a2 0x259449d81030226) (w 0x134433a84950e26 0x19b2389cb890b3a 0x19d42ce87131632 0x1daa3acc61d1712))) (q (q (w 0xcdc3ac46978d2e 0x2e24389859f0ea6 0xf3a34bc0a30d2e 0xcb41be82e10b52) (w 0x14742118cb2879f 0x13441be8c8309c6 0x28c34b83cf092a 0x1b7c2cc89d2879f)) (q (w 0x72460186c70506 0x1034476854f00a6 0xcbc2d48ba706fa 0x177441b81c98662) (w 0xf3c3b185a9115e 0x1a5c00480a303c2 0x161c0e443cf8ad2 0x72663c85a9115e)))))) (q (q (q (q (q (w 0x1d3c2f18d1f138d 0x16663cd8b75115e 0x932107c295041d 0x167c147809f0652) (w 0x2dd42cc874f035e 0xe9c36589f48b33 0x28fc27684270e22 0x270c2f184390a9a)) (q (w 0x30a276c37d1062 0x624145807b0852 0x271c0c2874f0156 0x29ea055c79b0eb6) (w 0x17ac342853f00ea 0x6bc2cf80af0daa 0x138c0558219045a 0x13b4091820f0d02))) (q (q (w 0x1e6c2cc85ad0b56 0x21b43f687e31026 0xf3c0f084d106fa 0x1a8c0e440ab8146) (w 0xc4c38589d28187 0x301c5f843cf8506 0x2aa276c20d04fa 0x2ae05181e10186)) (q (w 0x30c3158c930665 0x15bc05181e10156 0x40c043872a8157 0xb840a28149133a) (w 0x2ac0518761092a 0x148420980dc8187 0x13fc497890b0cde 0x167433a8787024a)))) (q (q (q (w 0x202405584d11712 0x3ac6c341258156 0x35ec2e1459981e2 0x73c19d82750d03) (w 0x1d1462880b3051a 0x1f3c07485990312 0x192c26887871002 0x9d421585c28b33)) (q (w 0xcec059828d12de 0x21943954275839e 0x20d42e1cd810456 0x9d405783210c42) (w 0x350409a874500ce 0x192c26887870b32 0x7fc0fd82f68b33 0x86413a887f138e))) (q (q (w 0x18842e141ff8f0e 0x1d140ff80af0642 0x16646c1894b1a82 0x13443c388010f9e) (w 0x30c09280a30c96 0x324c3dd40c38156 0x28e05580a30186 0x35406880591225)) (q (w 0x30e1b9853e8157 0x30a092c4c10145 0xa6c6aa40c3837a 0x9d6193812483ff) (w 0x23544a38a5b06c5 0xa6c1158621066a 0x6f4051852b03fe 0x1d6c16c40a38372))))) (q (q (q (q (w 0x28d217bc29b03ff 0x46c09282750146 0x65c53540a3824a 0x171a051c1250146) (w 0x121413685570832 0x19b433785ed1ac2 0x6cc16d8202824b 0x6ac19b89fc8407)) (q (w 0x1ef445f880f0cea 0x160c29585790406 0x75427b85890f1a 0x12342bb8c1a8357) (w 0x123460d42039026 0x80e10187f684eb 0x1ea450382770355 0x80c405856f18ea))) (q (q (w 0x6ae3fb88131002 0x190a101c78d13b5 0xcf4331859f0642 0x220c16b8485066e) (w 0x15242a583770382 0x1ef461a861d0ac6 0x161c2c2878d0406 0x80e3fb81ab1026)) (q (w 0x1fdc1018bd71015 0x8438b42039026 0x1ea219ac01d002e 0x5c38b44c198ea) (w 0x2de457284d5003a 0x27f430e878d1812 0x2e4c5d0459989ee 0x15242a583770382)))) (q (q (q (w 0x1614246880b0ad2 0xcf42cc45c38b0e 0x1df433a89fd0832 0x15222ccc9bb09ee) (w 0xb6c40587a90ad6 0x198e2c3858505be 0x198c34bc8bf0f79 0x26ec1bb8599101e)) (q (w 0x16662c485830b86 0x170e21e848708f9 0x204c3fb85990405 0x123c23f41ab8356) (w 0xb4c2fa84e30407 0x162447a864b1496 0x31d443c45998b0a 0xcb45c045998b32))) (q (q (w 0x2002331c2d718e6 0x161c2b0854b133e 0x1244172894f0b0a 0xb9424886630382) (w 0x166440546638b0a 0x64c3f545998cc6 0x202a331c0e901ea 0x1484246842317a2)) (q (w 0x16142c184d90a3e 0xcb46bd87468d97 0x202c2b7865516ea 0x16142c486cb0cf2) (w 0x1ea414385d48d97 0x1fdc36581aa8e17 0x19541a18a068d97 0x16142c485830c66)))))))) (q (q (q (q (q (q (w 0xb62388c56f101e 0x160c38547139b1a 0x15942468bef0b0a 0x20041c584828e17) (w 0x1c44405848d0e16 0x1c462bb85588e17 0x1fdc0d586cb0e15 0x31cc4cf81fc8d97)) (q (w 0x1a5a385c48d0906 0x16242c1870b05be 0xd0c0f34697901e 0x1ea40e0807f0aea) (w 0xcb414d8cd305b2 0x27ac31982a70f7a 0x1d8c2c285890b06 0x203c0d587f70b32))) (q (q (w 0x1b2c3fb86971016 0x3e41cb84848d2f 0xb6c14d8867088a 0x73c10082d081f3) (w 0x27dc29488b9006e 0xb6c43380f90e2e 0xcd207cc29b0f1a 0x1302100c4c509aa)) (q (w 0x13450640f981f2 0x1154099813906d6 0xac421b84bf068a 0x161c1d882930bd2) (w 0x1c34381862b0fa6 0x16142c4865509d6 0x1fac52583b70776 0x3e43de8663135a)))) (q (q (q (w 0x192c3b186cb0d2e 0x3e63fb81ab0b32 0x7541ce85691001 0x31d43d480f905b2) (w 0x16142c48655065a 0x1b3c19a40f98356 0x11f219ac5ed0886 0x108c2b08335146e)) (q (w 0xb8c28d86030f52 0x202c602848d0cf2 0x1b2c34b820101f2 0x1fdc0d585990ec6) (w 0x6ae6bb8bb681f3 0x3e2100cd7708bd 0xeca07cc7f709f2 0x175219ac5870b0a))) (q (q (w 0x18ca1cec2870ace 0x33dc01343b391a2 0x35c2013c0090d0a 0x2c5428e43b789fa) (w 0xff4357447d89fa 0x14241cb44c1953a 0x19d454745298902 0x1666262851e8b0f)) (q (w 0x22aa331ca85074d 0x217426285f91192 0x13403a8cba8d2f 0x1abe09981390562) (w 0x1b2e24a877f1839 0x1b3e16e8b3b0c89 0x2b9412481590301 0x19143bf861f0c82))))) (q (q (q (q (w 0x1f43a041598c3e 0xb840c288510166 0xe9c0ac89d90676 0x1b3c09787e906fa) (w 0x15bc36585210846 0x1254247877f0fce 0x1664262861f0d2e 0xb4c0e782ec82b3)) (q (w 0x17da322c33b05b2 0xb6234bc19b033a 0x2a43dc406380c6 0x2a438d46cb8f6e) (w 0x13cc0ac46cf8146 0x14ec1218b6c82b3 0x1c0e27c85208487 0x14ac2af81991af9))) (q (q (w 0x1d6649081388e17 0x1ed653780a91621 0x1f4e207801d072d 0x2eda412c4f90a3d) (w 0x7401083d106be 0x20ae2168ba51622 0x1662426c4f5165d 0x13e4632486789de)) (q (w 0x74626581d090f3 0x156243fc56518a9 0x3052458c5bb0716 0x9fc54348f58b2e) (w 0xc5c1878bc691f3 0x290452186d4925f 0xb640f782d29277 0xec10241ef8eb6)))) (q (q (q (w 0x1c424b2c1b50a7a 0x133c22f47118a56 0x35424edcd7712df 0x284c23f49e58632) (w 0x1dea4fac5ed0c1a 0x21a2509ccdd17ea 0xa8c07348698236 0x10a41444a15888a)) (q (w 0x1b6c391859a8513 0xc2c43982c08b37 0x15dc29e4a37854a 0xf1610c83c4948b) (w 0x292e309861111a1 0x15024aec18912b9 0xac40cf85e1117a 0x157245ec315056a))) (q (q (w 0xbc2535c199033a 0x1b2a53dc5070a02 0xf42542c7b90146 0x6642af4a87898e) (w 0xb942234a8f833a 0x111a54ec7530f26 0xb842234ab585ba 0x157411089849573)) (q (w 0x2b960cc819d0ab6 0x108c33a848f1115 0x81413b85d9162b 0x1c9c0cc8197011e) (w 0x15bc5ba80230d9e 0x2c6600d8015003e 0x2c6438c8b1516f9 0x7c00a86cf0e4e)))))) (q (q (q (q (q (w 0x169c572856f0036 0x6740cc87970ab6 0x2c562168b7295cb 0x2c660cc819b1709) (w 0x2032543c4d7150d 0x2a1c28e842d017e 0x65c10d84f7091e 0x8844c2838b0c56)) (q (w 0x169c5ba80230aba 0x7c0cc819d0ab6 0x20362b7801b002a 0x27ac583cb070e49) (w 0x156c2d38b19101a 0x6c00a819d0332 0x20363c38ae5003e 0x6740cc801b06b1))) (q (q (w 0x2b96269851c86b3 0x20363c3880d06b1 0x12542af840f15c9 0x6740cc882309c6) (w 0x1e5c2b080050e36 0x6c00a801f0d9e 0x1dcc43982c4963f 0x65c0cd830b062a)) (q (w 0x10e424f846e965f 0xaa61ed82a89677 0x2e425c0c5d11851 0x1c945c9c1990336) (w 0x2e5e00a801f0036 0x66c5cb8b85163d 0x312440687870332 0x1e1c0ce81990f06)))) (q (q (q (w 0xf7c6094b1f8036 0x208c271847e9747 0x5438d848b087a 0x2a225e8c01b003e) (w 0x65c5e887971afe 0x5438d843d033a 0x1c6c583801b003e 0x2e1400d801f002a)) (q (w 0x14fa544c1990336 0x2a1c583c51d017e 0x123c5bc83d11856 0x142c225819d032e) (w 0x2a3c1c58a890e4a 0x6c00a8b1f0f0e 0x30ac5834bd1803e 0x13e45bc83d109aa))) (q (q (w 0x65c00a8797091e 0x2c1e225838b033a 0x14fc33d80bf1121 0x22460ce8197002a) (w 0x2242427c84f09d5 0x123c5bc83d11856 0x138c315844b0716 0x2f443258b071046)) (q (w 0x2a3c1c58a890bf2 0x224658c8b1f0f0e 0x27aa544c4f70ef9 0x13e45d64a8f970a) (w 0x22444068aa9160f 0x188c4844aa98036 0x164c29f8d7706de 0x15e438c82870baa))))) (q (q (q (q (w 0x65c00d8015003e 0x169c2dd8561033a 0x2424547879a9213 0x1b3c00287970e36) (w 0x22442d38aa90f06 0x6640cd880d0ac2 0x1e1c00d8015003e 0x14f41b785a4901b)) (q (w 0x11bc2038a3e9123 0x183c30882a9115e 0x18cc31b85dd0bbe 0x15a41be878d0ef2) (w 0x7c00d86cf0f2e 0x125428e4909802a 0x18d423784b509c6 0x108c2a485dd0bc6))) (q (q (w 0x164c29f83670746 0x6740cb8b2f1212 0x1e5c2b480050e36 0x5400f801b0d9e) (w 0xd9c1d185cb06fa 0x65c48485930a7e 0x14597837d033a 0x203436787970ad2)) (q (w 0x6c00a801f153a 0x14a437449098ea6 0x5438d848b087a 0x20342a1801b003e) (w 0x6c00a801f0e4e 0x1d4c55a87728a53 0x2a3e2ce853e8dd3 0x2aa60ce857f15b9)))) (q (w 0x12e425b85b5109d 0xc5444c89eb1046 0x2e443cd8aa90f2e 0x150c2fc878d0ef2) (w 0xb6419682a50896 0x14a4406819b0332 0x5299572 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139537711398584407),(2,66527433515093),(3,761165517469425716),(4,548888),(5,10773137257317103992836),(6,98967322140813),(7,76473081297118850762317849),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,2535563671855190409825249164050436),(23,1315075283132653589),(26,990910677895028869),(36,7231862348606625349765),(49,109414159106183),(53,10625792999303070023687),(73,92369178460297),(74,9335047913926496256052),(75,120958896734221),(76,9297848145815211638908),(81,139102516093015),(82,8032148671856411522394792449753129),(84,16979255381),(85,62870636630570120156160140),(87,1139548159443583138),(95,116562259910788),(96,1135026966690889852),(97,1062973771169046661),(110,1035947774888738918),(114,117661972979867),(124,876630),(125,1148540514821849285),(146,1153061707239317694),(151,1144053409076641879),(157,990912329042010260),(165,468430990323638319),(166,17114833077),(171,9224371956932157210771),(172,1153060607525593172),(198,26643054691),(199,140754468946125),(200,554003234286264358),(201,139102651064468),(202,27381252195),(210,1819524075560099884),(211,1315075283132653572),(212,1315079681447600132),(213,1139530566922313934),(214,8560068465856640852101),(216,92919001415825),(223,810742502202318980),(225,995408781038223412),(228,38387859353261305942786088),(229,1819524075560017952),(230,1324114368627269638),(232,17114554581),(239,1035923583082487942),(245,120960776315013),(247,801738051995115682),(248,1035932379846680713),(249,311994441502579288907440308268),(254,126457663250599),(255,97868078956706),(256,8117549295912521187534),(257,122060220809369),(261,130857454854319),(263,2435235959247418310662),(265,26106183779),(266,990912329042010308),(267,4649056922773817245740),(271,34088887328785),(274,752161617890566214),(276,9372081032904891400408),(277,102266259734690),(289,8707908162161353228429),(291,999920074428203156),(301,2662693),(303,140754468692184),(304,104465551466671),(306,7674620246167789863048),(311,999917878961578119),(314,140204444549335),(324,1116985073544273937),(332,64381978300462753186365464),(334,1148517422460141730),(335,14429888659),(339,8389484597),(340,57180846399558),(348,4575260956874259316784),(350,56630687997974),(351,8120885333),(353,12349513876),(355,139102516609205),(371,833250051756556328),(372,544996034964226096),(376,981897982156111924),(377,727940178934488086356751859717),(378,14563614787),(379,99517346398370),(380,307041169597790880169370075156),(382,1135011022027194523),(386,124258908332187),(387,68727664451629),(388,75566202618122521378521275),(397,37480611392548597437677612),(400,139100905914530),(409,98964503232564),(410,66527634972742),(411,140200551743650),(412,8523395679932774629508),(416,1148555359436914863),(421,170158797597617918186886011465999340421166),(426,12148088980),(427,32039855016569794759639046),(428,127558852722851),(429,32039670540121858879045636),(430,16913375373),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,1459212463857246212),(442,116561924366468),(451,4058752127208035393543),(452,807168341448901064183173906457),(457,126458200178887),(458,1121523314164293758),(459,126457663250566),(460,9187239715325478625365),(462,60480388128809),(470,32040297616812779986280454),(473,309521885379608565241174507566),(474,815235105438089240),(475,120960776265873),(478,15053020595190753755202),(480,923326993851793540),(482,127558852477103),(483,932334193106534532),(485,69825901084731),(486,986377388634980484),(487,4686017986905543950381),(488,119860593524899),(491,16980582569),(496,1207024626471903236),(506,5704802357),(514,38387453479846891496267846),(516,936857034120347781),(517,12349489215),(518,8523538511),(547,1507491),(548,981902380739747986),(558,76775608134158308070506662),(565,59380607877137),(566,12617949353),(574,120960776265918),(593,17181958328),(594,52232909922324),(596,2576128482901322135574310887170052),(599,2150158270770784766324540019195910),(601,1126021967331868826),(608,3837386685927398170694),(612,77380587557297238369304789),(630,314474250737646763389399613487),(660,734170860021792821),(664,8523413689380193239175),(666,8597155632980245651604),(667,11275468849),(674,9335043388884110295188),(701,16711999657),(704,572014334193680422),(707,1148557008637247694),(709,10773344424549230477316),(710,468430992672546863),(711,14094074003),(712,999917328065347750),(716,1153060607727722712),(717,37480722275684918933962796),(722,138554371571884),(732,13503584176538181550126),(737,122060220833990),(738,139654017630382),(739,131407076245678),(740,139654017433774),(747,109407715909714),(765,136354274590840),(771,140754200232089),(773,1035926878462746676),(779,69825297096763),(781,9445872495206566863053),(787,76473782453511248071335969),(788,1144052860663316666),(802,1116991675581194392),(806,122059146903687),(807,15053034108739421585474),(809,76473265944723366846775390),(814,1157563659545428159),(817,8191322758102626467848),(821,1153061709319626942),(830,1751936540138848260),(831,1148555905367113890),(832,1144045712428220561),(833,136901546942612),(834,1787965337157812228),(835,122057469034658),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,945855437886095507),(843,16778936483),(844,3252501),(845,224308828561485),(846,69825095983126),(847,972885831676231813),(848,9408965499551484608553),(849,69825968529475),(850,463922444504342535),(851,262470492037476332793191841836),(852,981901829976760383),(853,999912379725963408),(854,32989308690452),(855,25994340362177373765050388),(858,3318049),(859,51682885181459),(861,3219749),(862,3252517),(863,981897982156013608),(865,1076486769678467226),(866,1148519064076197908),(868,3252519),(869,1139528367697461300),(871,9334710100518767632471),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,563000534983155748),(876,1819512527466643500),(877,1842030525603495980),(878,14352044320389790793794),(879,14499618272979467206722),(880,828753599425126503),(881,122058542555271),(882,77380403040316905036644437),(883,103366241099940),(884,10939170840),(886,3252549),(887,3318085),(889,3318087),(890,14942340130748496445506),(891,1116971880478351369),(892,14610298737421724516418),(893,126458334470291),(894,936828446482432135),(895,3187055),(897,140752254066896),(899,37480611536681379444654146),(900,3318109),(901,1071983718196265132),(903,105015844151461),(904,136905171460294),(905,7010564445921127768089),(907,80273342496875),(908,756685010740740136),(909,954843394345042004),(910,1134987379439861884),(911,9371990951566763212966),(912,37480722203628425615786028),(914,1143994578694602878),(915,963850593599782998),(916,119989023840511190087385094),(917,1035908187637710950),(918,684627416702812184),(919,810728206269186100),(920,1148557008704282786),(922,34087612129297),(923,4563738641),(927,9187163169526385188888),(932,391835709247488007),(936,13429720619805472890917),(940,756683904383131668),(941,12819202210),(946,572014334193483838),(950,126455112474729),(952,83572547723273),(954,7859123705255805616180),(955,2150098844208105591415719610859524),(957,2150098844208105591415721020260358),(958,140204713033950),(960,31434026881047496004640776),(962,140754468692149),(964,139104932921557),(965,1153060606586691772),(967,1139548160517169301),(968,1117012568382251128),(970,140754200232117),(972,959367887847760019),(976,1117012568181407864),(981,57180980633648),(986,9335034403677772824780),(991,4160954385),(996,98410317651988),(998,1153061709319733421),(1000,122059683774609),(1001,1035947775090065607),(1002,136354408792184),(1003,117661570228367),(1004,1035926876180766772),(1006,1116972980930379896),(1008,2150168177918503742550628370685956),(1010,1035926878865449012),(1014,2089213),(1020,16039870481),(1025,124807321944230),(1032,8560172024453847810101),(1034,57180980633668),(1038,56631157776466),(1039,1139548160517644476),(1040,12752191669),(1041,69827377741886),(1042,140752254075095),(1043,563009333223923780),(1044,69825297276990),(1045,76472601839430265340043348),(1046,382838957635182617),(1047,9408812373322977894598),(1048,56631157776406),(1049,88859885128367218314510359),(1050,120960574783635),(1051,69827176489022),(1052,103366241099924),(1053,1153061708313116883),(1054,122609238179892),(1055,51682885394454),(1056,1130524467246309524),(1057,141301808349326),(1058,140754602918104),(1059,14899962046),(1060,1148557009912430812),(1061,71334740735372763992096820),(1062,1153040266292748433),(1063,32040039506532928642973762),(1064,977373488384475176),(1065,37480611536681379645997122),(1066,17114267814),(1067,17114267826),(1068,16711868626),(1069,8043735294171023548500),(1070,139103120875733),(1071,1148557009912430780),(1072,619027450555899340452879679642),(1073,17114833084),(1074,95119098388615),(1075,1153060607526371543),(1076,120960709206197),(1077,9445881522749135618168),(1078,56630687506451),(1079,140202229817554),(1080,3252503),(1081,84122639433780),(1082,1139529467276443796),(1083,101715093651496),(1084,140754468667607),(1085,563017031013433421),(1086,572024230200721468),(1087,56630687957060),(1088,118761685827763),(1089,14161477798),(1090,139102919516314),(1091,12349390899),(1092,382843355748802580),(1093,140754468667600),(1094,69825901346878),(1095,140754468946101),(1096,76171071437371948993446052),(1097,4161085472),(1098,8560307153885360767068),(1099,121504424476732),(1100,69827377725500),(1101,1044959372391325892),(1102,127558517137613),(1103,136901613223960),(1104,990910679573217485),(1105,69827377725493),(1106,572024779621326918),(1107,743151116342337574),(1108,108308875313222),(1109,77380403040316905037136024),(1110,1148557009912447198),(1111,495453140528414807),(1112,9408884439714182652111),(1113,139653480300713),(1114,262470492258846274375257702404),(1115,1135034664614461636),(1116,1139514621721690274),(1117,29140078297108),(1118,1044942874078519316),(1119,68727664902197),(1120,9298203972522273767557),(1121,101167217803412),(1122,77078356178960822256238754),(1123,1126024166355148978),(1124,16980336855),(1125,1139538264241840292),(1126,626464158473250091408106291333),(1127,7342632901535245418628),(1128,37782953658532082238308398),(1129,544757998046166471821327204422),(1130,137454121795771),(1131,124259512541371),(1132,1918569481602930360324),(1133,69827377856604),(1134,1139534965237235890),(1135,4026867744),(1136,117661570228358),(1137,68723033899040),(1138,57177356419080),(1139,2751774745),(1140,8389607469),(1141,26391030841369),(1142,4058752127208035762198),(1143,563017029805252677),(1144,7785354754356472332420),(1145,103366442524836),(1146,2535571091334512887541831674511366),(1147,468418346409599001),(1148,68722496970784),(1149,136901345706132),(1150,140203303690415),(1151,563000536660877337),(1152,54407860551667615931891737),(1153,468412848717242393),(1154,103915996954786),(1155,68725651431484),(1156,10939457560),(1157,140202498285778),(1158,1044959372122628260),(1159,382843355278901268),(1160,382843355278901273),(1161,756695457309204614),(1162,4161011729),(1163,59380607877161),(1164,382835108740366361),(1165,990895282383364229),(1166,136901815607460),(1167,1139548159443697837),(1168,92368640614409),(1169,16711663797),(1170,1139538264241578148),(1171,108307600261140),(1172,69825297104947),(1173,13691838654),(1174,120960776331472),(1175,2576175536713622981926657091674158),(1176,972894631594008597),(1177,52232909922372),(1178,1044959372659425413),(1179,68723033841696),(1180,140204511707358),(1181,14610384314611676856352),(1182,4026736657),(1183,936845491127328910),(1184,563000534983155732),(1185,12752191539),(1186,68726725247029),(1187,137454121820307),(1188,1035949972837957799),(1189,1745043),(1190,140203706269883),(1191,136904768684185),(1192,136904768659609),(1193,936832844864536709),(1194,120960977436820),(1195,140203169038504),(1196,113260906021007),(1197,14899372174),(1198,32988100501521),(1199,136904768675993),(1200,828761849185075333),(1201,127558517104804),(1202,8560307160485383684229),(1203,990910679707410631),(1204,468400752277372953),(1205,66527701630993),(1206,57179302404104),(1207,972894631594926276),(1208,69827176489054),(1209,127558852591782),(1210,136904701427878),(1211,990895283725566097),(1212,972895731106570438),(1213,120411020517574),(1214,118761685827731),(1215,140754603163838),(1216,9445881505701738938530),(1217,109413756452999),(1218,139654017376430),(1219,990895283725705364),(1220,314470321470415540720478142508),(1221,1148557008368713906),(1222,8486452634594114289798),(1223,972878685790216327),(1224,9335169515514951745656),(1225,69827377872990),(1226,140751985631440),(1227,140752388317400),(1228,140752186966231),(1229,17614197983535865760865219207527497748),(1230,118759605084293),(1231,136904701575352),(1232,57179168186376),(1233,2535563671855448907461402672087084),(1234,1071953480082833553),(1235,66498742345049960996716628),(1236,139105000169660),(1237,9224412471734738190498),(1238,14899929301),(1239,1819524076835520565),(1240,124257968619629),(1241,1035945576267300947),(1242,57177356402705),(1243,69827377815646),(1244,130857387475110),(1245,140202229817542),(1246,1017921279804940452),(1247,1463706163987136516),(1248,127005942497415),(1249,56630687973398),(1250,495453140528324646),(1251,122057334734993),(1252,131403989008559),(1253,238718270792957957),(1254,69825900970001),(1255,12349390911),(1256,12348547111),(1257,572023680378134576),(1258,77078245372373042792824880),(1259,828753599424872499),(1260,14899675311),(1261,8043753310768959439053),(1262,990895283188695173),(1263,1139531664621265005),(1264,792725353370058887),(1265,441403896880578610),(1266,562979093835259945),(1267,7969952822021810364549),(1268,65894242622850078675615876),(1269,69827377872958),(1270,138004548583588),(1271,77380661294714143345311906),(1272,9335178522162974072994),(1273,572025878461669447),(1274,1130522268155240510),(1275,846777897163571333),(1276,33551491928950896100589612),(1277,2150190453584585897409895756611588),(1278,1153061709319749822),(1279,77077581330112742876848290),(1280,12752191651),(1281,7822234720708013883476),(1282,138003206561990),(1283,7181500464),(1284,950360688592978068),(1285,124804368728071),(1286,3173137230899041058820),(1287,50583642480660),(1288,9445872496306279850190),(1289,2576168109072317236878896542154758),(1290,118207835963539),(1291,105015709966498),(1292,1144034165945630846),(1293,391859898503315476),(1294,130299510718544),(1295,1139510223473770644),(1296,4685941421315644186672),(1297,7181500496),(1298,572016533284118608),(1299,16912310332),(1300,15436415081),(1301,8389484636),(1302,118761685901510),(1303,68725651243067),(1304,69827176046639),(1305,140204712976591),(1306,103366241058964),(1307,6789217068524472270909),(1308,17114833118),(1309,122060555886739),(1310,549493036112388155),(1311,38085074455495893286748226),(1312,68725651120160),(1313,8389361723),(1314,1121523315976470692),(1315,382828510462550021),(1316,468430992672809039),(1317,4612240021110173220910),(1318,8523595835),(1319,990910129817288852),(1320,69827377455136),(1321,108312969494662),(1322,22542136057876),(1323,16845881383),(1324,76170185763930494244798588),(1325,127006345150599),(1326,990910129817288885),(1327,105011884277854),(1328,69826370846779),(1329,12752142375),(1330,9371513495230343659596),(1331,68725651497020),(1332,67623992074276),(1333,127558852591779),(1334,69822142816288),(1335,981902380337037398),(1336,1148548762098712766),(1337,50583642480708),(1338,122060489285830),(1339,9372022470716170043566),(1340,936845489248256133),(1341,9408843898519966613556),(1342,1121517267924459668),(1343,12349489191),(1344,224857241894961),(1345,9408965499558397796542),(1346,1139528365549494324),(1347,14832746659),(1348,140204713033943),(1349,1035943925121351814),(1350,131407076245695),(1351,1139534964297597092),(1352,140202431144134),(1353,990904630581035153),(1354,936845491261546636),(1355,139654017458350),(1356,959370086871089316),(1357,1044959372592316548),(1358,10939727896),(1359,8120721449),(1360,9150566960191495512184),(1361,1148538315999994054),(1362,9187550532977523703934),(1363,9408961004756541432034),(1365,12752191527),(1366,120406859186310),(1367,126457663250575),(1368,140204444418232),(1369,140752254075087),(1371,14430126233),(1373,140204444156057),(1374,19663732835),(1375,7969822200040766210183),(1376,972895729361166471),(1377,55615273670720804790919238),(1378,972878684850626695),(1379,6913015887),(1380,103915728519336),(1381,69825901346903),(1382,309517956186227376959327993862),(1383,756688860038086696),(1384,56631157776469),(1385,136905037242564),(1386,959367887847833733),(1387,118761685950662),(1388,815243901531111464),(1389,136904701427847),(1391,69825297277007),(1392,1044959372592316565),(1393,990910679573217349),(1394,122060287942864),(1395,57179168251921),(1396,1035925232349929606),(1397,222653319413776),(1398,122058542735495),(1399,972861642084851845),(1400,57179302469649),(1401,12349513901),(1402,131404458352765),(1403,9298140912781171499132),(1404,137454457340082),(1405,14905541237436853338156),(1406,990910679573217413),(1407,131406539243695),(1408,14026743875),(1409,1783483730447704105),(1410,4649079464411789738028),(1411,14430027929),(1412,792729751416569992),(1413,828760196494893159),(1414,391850002898657289),(1415,1153061708312993982),(1416,981901280825409620),(1417,120960776274015),(1418,122060287877265),(1419,544974042382540808),(1420,1335359),(1421,1139529467276443844),(1422,140204713017564),(1424,9408879933364501004454),(1425,112710277824657),(1426,13893091503),(1427,139654017433777),(1428,140754603065534),(1429,16980025497),(1430,140754468323490),(1432,118761685926095),(1433,136904097587413),(1434,572014334193713239),(1435,1148557009912316094),(1436,99517749051545),(1437,51133398310982),(1438,1076417492459208774),(1439,68725584339004),(1440,140754200355032),(1441,38085074455497542554189890),(1442,972894631259308180),(1443,999917878962151559),(1444,8560307180278941778052),(1445,6308945987),(1446,9445881521098660233422),(1447,101165338525717),(1448,1139529467276443801),(1449,7674777876003038544008),(1450,138003609223383),(1451,1130524467044843668),(1452,127005539491903),(1453,69827377815614),(1454,140754602918096),(1455,990910679572709523),(1456,118761685901447),(1457,105015508508834),(1458,468400752277372935),(1459,118761551708308),(1460,6979870728),(1461,1153061706366836926),(1462,8707908162161353261224),(1463,139105000063164),(1464,990904630581084305),(1465,122060287901901),(1466,7382827025),(1467,138554371571901),(1468,122060489294039),(1469,2576128491667288936085707345502254),(1470,60480119504937),(1471,68723033915428),(1472,97927013247413577669197873),(1473,9445881522748464136354),(1474,11946737727),(1475,752158315597078536),(1476,140204713017557),(1477,569517707850888870235747852436),(1478,12349390995),(1479,15503769769),(1480,17114218662),(1481,2089123),(1482,563017030610559046),(1483,1335422),(1484,959367887847833764),(1485,7859069662060277170216),(1486,382835108136296470),(1487,117110136324243),(1488,140202162667718),(1489,32947139713126520442175554),(1490,119860794368133),(1491,69826371084375),(1492,136900741767330),(1493,1040455773099253903),(1494,122060220711065),(1495,1017926228882333860),(1496,810740847498289204),(1497,16040902799),(1498,57179973738535),(1499,139102651064516),(1500,136903694426260),(1501,16711360660),(1502,14832746643),(1503,6788897272265643180095),(1504,68727664771117),(1505,954875284410507429),(1506,121504558719036),(1507,2576128491667288936085707345477676),(1508,1139538264241643693),(1509,140202162569369),(1510,490949539357368390),(1511,136903694680233),(1513,138003609215174),(1514,9408911456363406213310),(1516,122604070322279),(1517,140204444549304),(1518,131406002446470),(1519,59380607868976),(1520,842272648067317908),(1521,9408965508355497230498),(1522,8560329705974331154566),(1524,12147957908),(1525,136904768684201),(1526,1022438075987951764),(1527,16711876777),(1528,69826236973103),(1529,1116976830227726456),(1530,69827176136751),(1531,12876304794493026664514),(1532,815249400700108948),(1533,468430992672342023),(1534,15973802153),(1535,1319590975911280644),(1536,69827176153135),(1537,32038674249289998237229062),(1539,2515291170608515828862765410680876),(1540,122060287959187),(1541,1153060608667254963),(1542,130306893258900),(1543,140204444541135),(1544,8191327264454321799303),(1545,32039965719555534293139522),(1546,163426221028544491710826299398),(1547,1062977068563013765),(1548,572024230133956687),(1549,140204444549336),(1551,1315111018065862660),(1552,8560329705974398263431),(1553,9445881522747390787746),(1554,1148557008100360354),(1555,12147957893),(1556,11953958580309893677126),(1557,130307027828941),(1558,136354877866089),(1559,8117526774614708363397),(1560,591805464999363113123002499206),(1561,1071983720074371111),(1562,16912310325),(1563,1071983720075411495),(1565,117661570228361),(1566,1071984270166999175),(1567,8389492795),(1568,1135006623040782460),(1569,68726724984891),(1570,32040297801484556246286402),(1571,1040453574143393927),(1573,851279296895164548),(1574,229701174859841555),(1575,9298203972522206658692),(1576,9335043388883439091857),(1577,495453140528324659),(1579,68723637919792),(1580,116561924366485),(1581,57177356402696),(1582,549493036447842323),(1583,1787996129121157170),(1584,468422195505823751),(1585,101167217713288),(1586,140754468716760),(1587,140752388268240),(1588,4161241129),(1589,15089733919008555704326),(1590,7342619381939397869702),(1591,17593863929873),(1592,1121515618052923526),(1593,999917878961963174),(1595,1144041311294529702),(1596,572014334193623102),(1597,120956212314173),(1598,4161241133),(1599,1157563659344142551),(1600,12349513894),(1602,1148554259388268664),(1603,3837161484502867968005),(1604,1139532215585505332),(1605,1319612968828518444),(1606,68726725238869),(1607,68726724927508),(1608,60480119504941),(1610,17181958394),(1611,17614096554156082120614521895129235460),(1612,2150158270771006118243477641109550),(1613,98410317652004),(1614,999917328065298598),(1615,468400752277356569),(1616,8560307171476540031056),(1617,69827377856572),(1618,116004651442196),(1619,105011884302439),(1620,828732157404700766),(1621,495453140528382039),(1622,382843355748802585),(1623,68723436593188),(1624,743151116342337544),(1627,14430150864),(1628,68725584339012),(1630,8523726907),(1631,1044962122311188615),(1633,572025879468318782),(1634,3837206520499544596488),(1635,468400752277233669),(1636,68726725271643),(1637,9334863232799689334808),(1638,15089828501747556081668),(1639,20771378196846996932004104412875571244),(1640,1135008823070654488),(1641,12752167081),(1642,12148064409),(1643,7181320242),(1644,5192910943293129417261690531577881),(1645,2150158273491163044391430960373764),(1646,29140078370836),(1647,1035911485299957784),(1648,4021858607171692167176),(1649,108099036648620036),(1650,8523669521),(1651,14647106646730057334788),(1652,1116971880478416921),(1653,69825297104943),(1654,1116977928732704888),(1655,9408915964910768808070),(1656,891803995416363143),(1657,3984965138266129244168),(1658,1148555359369806014),(1659,119688268305299409180672066),(1660,17114644664),(1661,3136216737647807332357),(1662,108099036849946628),(1663,11946811558),(1665,139653480333481),(1666,74959046177398833338679416),(1667,69825901322327),(1669,626473226892704305760928497784),(1670,468422194566078471),(1671,122105418752059091603234853),(1672,139653480439977),(1673,1144040757646008425),(1674,4026900512),(1675,761166618121920597),(1676,486445939729866785),(1677,495453140528185395),(1678,9445881522748531531966),(1680,837764099563708551),(1681,495453137709432877),(1682,15503655084),(1683,29139474219027),(1684,860289795288826018),(1685,391835709717291015),(1686,127558852419759),(1687,1144009974206455910),(1688,3837386685926525444121),(1689,55616934111874615582466084),(1690,8707908162161353302184),(1691,139104060399804),(1692,140204511641822),(1695,136903694426248),(1696,1677885457),(1697,9408843893572164190248),(1699,572016533216559145),(1703,8707854109071898083473),(1705,114906347929641),(1706,15503605935),(1707,7674705807413884321928),(1708,8781695141208057888974),(1709,9445723818137431564329),(1710,423386199231766535),(1712,16845881510),(1714,2751758344),(1715,2751758361),(1716,1153043565163176081),(1717,1324114368627269641),(1722,8560307184677793996933),(1723,119861063303365),(1724,828696970079412244),(1725,13893091473),(1728,990909028627521669),(1729,314468809722737113037111746581),(1730,9408843893572164288564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61420d841f17a9 0x1ca60778728901b 0x2a7448485290dd1 0x10dc22845298ea6) (w 0xe5a484c0ef0dd3 0x12643034a9d881e 0x2aa648384508c0f 0x258e0ce819712c5)) (q (w 0x2e6255ac53b0b4a 0xd6255cc1970336 0x86c55a4add8aee 0x209a55ac19d032e) (w 0x1dca413c3690b2a 0x66c07480f5143e 0x26c43184a1f832e 0xc5448e8772963f))) (q (q (w 0x119a597c1970616 0x13bc3144b9989a6 0x10f434b82271666 0x156c60d8984844f) (w 0x12345e8c57712ea 0x2b74110819d0332 0xfbc1f180d495bb 0xf9c06a4bd586ea)) (q (w 0x2f5429f85a506ba 0x2f5c49e802297af 0xa4429481290122 0x6741108ab50afa) (w 0x5400f821b032e 0x2cbe3cb8b2f0036 0x2cbc24984d31089 0x134c28f4be78cee)))) (q (q (q (w 0xcb42718a010bfa 0x1e6c3c18b5b1596 0x2cbc2498be7044e 0x2b743958797156a) (w 0x89e00d8015003e 0x1e242648ab31421 0x134424986790993 0xf42500c2270f13)) (q (w 0x2acc292853f07ce 0x6740cb801517aa 0xf446a0802287a3 0x15f4148809109b2) (w 0x287c09482210436 0x123430188670a52 0x28043bf80a90e4e 0x19e400d801f002a))) (q (q (w 0x158455a4227844e 0x180e261851e87a3 0x2e5a485c90b0cf5 0x1482500c6330c1e) (w 0x2e4c33d84f9017e 0x12d450085930a7e 0x18ac0ce81971552 0x2fe3bf8015044e)) (q (w 0xd54148809117ad 0x2fc074893d0046 0x8840ce81970436 0x7c00a862b0252) (w 0x1c5427540238036 0x12943d580bf8db6 0x1e6c30788231802 0x11a43c683451726))))) (q (q (q (q (w 0xd4210dc317061e 0x1c64143821b170a 0x66c16280e90dce 0x543bf8199032e) (w 0x8c185801b003e 0x1e1c23c855e8047 0x17544e9851d0b4e 0x1a5c31385930846)) (q (w 0x1f740ce81990c8e 0x6c00f8015044e 0x1c3421386de8437 0x16bc25284eb11ee) (w 0x121432a865706ee 0x13e410d85ed0c1a 0x2c64143834d06a2 0x218c3cd86e70e32))) (q (q (w 0x1e5c19384d9143e 0x1e343bc81970046 0x7c00a877f08d2 0x15bc3ee40238036) (w 0x6c00f8015044e 0x11e626988688437 0x8e294821b0046 0xa1c34bcb850699)) (q (w 0x66416d87190dcf 0x46c162830b1572 0x66c1e880050e36 0x8c3c186cf032e) (w 0x5400f82270fba 0x13946ae40238036 0x3ac25e868b0872 0x1c5638480f101ea)))) (q (q (q (w 0x284c3b781c91a5d 0xf4429f836718c2 0x164c110819d032e 0x165438a82b10bce) (w 0x1e344d7860f0c66 0x1de45c9879b1132 0x1b3c3cb8529062a 0x89c3ee80230e5e)) (q (w 0x67600d801f002a 0x164c1ae8c7b0c65 0x34445ad872a8393 0x111c16c8b1905da) (w 0x1e6c09481990336 0x89c29480231726 0x88600d801f002a 0x177c2538a4905f1))) (q (q (w 0x1cac41b888d0bba 0xbb43bf8d1101ea 0x2c6422389ad05b2 0x1e343bc81990336) (w 0x2e4c3cd821b0252 0x89c11080230e5e 0x67439384f90a52 0x6e00d801f002a)) (q (w 0x6c1b183610909 0x12dc31a402389f2 0x66e2cb8a4b0d4e 0x209a0cec4b508bd) (w 0x1094427421b8972 0x3cc3454221884e 0x134c22f40ed81da 0x156413685c8844f)))))) (q (q (q (q (q (w 0x122423142f98aba 0x1de62d2853e87a3 0xb4a3c6c48708bd 0xa6c3ca85f70cba) (w 0x124c58d836505be 0x6c1e6835f06c6 0x209e18182d28cbb 0x2bcc14d84ff13dd)) (q (w 0x1ed441386290cee 0xf041e680230cba 0xa6c2fb82df078e 0x19761b2801b06c6) (w 0x8c53787170731 0x6c1e683c1078e 0x6fc3bc43998aca 0x1de612089868e2f))) (q (q (w 0x12d4413cc0d0a7e 0xd94396811f11fe 0x1c74397844b06be 0xf040118a6f0152) (w 0x21a600d83c7079a 0x2aec16b8ca70e49 0x8640ef886905ca 0xd7c1b283990e2e)) (q (w 0x29bc054871d0cba 0xf341e083c70046 0x22da1ccc5430036 0xd941cc872b0aee) (w 0x8c53780a906be 0x6c1e683c1078e 0x197611d89bc8733 0xd7c113c493044d)))) (q (q (q (w 0xe6438d801b06c6 0x67c4d888be8733 0xc5415882b50bc2 0x1194074811b0e5e) (w 0xd8c1af836509a6 0x1c742b780050e36 0xf1c0118a6f0d9e 0x1f7400d83cd0782)) (q (w 0x12545cc43658732 0x177e2ef84728733 0xe2c2fb84b10041 0x2ddc51a46cf8a56) (w 0x1c5e29581bd0186 0x11942f6843f1a15 0x1fbc15d82b71322 0xc12434c0a90006))) (q (q (w 0x21a24c3cb9f0882 0x8ac38585bf1aee 0x21a63c986210c3e 0x7742ae8533103d) (w 0x14ac43489470fba 0x207e15b81b9037a 0x77417bc79305ed 0x231e31188c690d3)) (q (w 0x22da4c8c6750b31 0x16bc4c9489b9136 0x27be67b89bd8f56 0x28060d28ceb0db1) (w 0x78c15781c113ad 0xa9417683130342 0x25624ebc5f903c2 0x271c16c86870176))))) (q (q (q (q (w 0xd3419684f9030a 0x274c6b540bb8ea6 0x8d411c81e903c6 0x8b42b8829b0176) (w 0x28044eb8757041a 0x1d8c00482b9149a 0x143af85710d9a 0x243b1857113de)) (q (w 0xac407b81a68177 0x8361868295055e 0xae604480830e4d 0x2862366c6771089) (w 0x2ea23a9c42b085a 0x67c6b248458f36 0x1dac3d8807f0f62 0x27be2b68d3093af))) (q (q (w 0x105606a84150195 0x1e6c4a88b8b0a69 0xb940878497133e 0x14d61438c56892f) (w 0x125e40c849713ad 0xf424a8c43d07a1 0x11e21e80470086 0x125c40c81af1089)) (q (w 0x24c415a43d18fe6 0x1ec224bc3150dae 0x1fca422c7c50366 0xe3456b49318236) (w 0x137426587251432 0x286222cc459020e 0xdbc1c685f7095a 0x117c23f8ad70a5e)))) (q (q (q (w 0x11643928487087a 0x1f1415982930086 0x24c4083819f01d2 0x105c6bb44598fe6) (w 0x10f419c84810956 0x106420e84828a5f 0x1fcc21e8b669263 0x11663f9848708b2)) (q (w 0xd4a4bcc38b12f1 0x29924ebc2390466 0x20fc2398401093e 0x67c64f483f8256) (w 0xf442ba82871423 0x20fe2f3883e9427 0xd4c1a78253042d 0x1b5c1ef883f13ae))) (q (q (w 0x1f1418a8295056a 0x204c50987b10366 0x1fcc051881b033e 0x94e1e884590ffe) (w 0x1b5436981211899 0x284213cc2790692 0x1ec413c86d38aea 0xc3c3e2811b1072)) (q (w 0x18cc45f830b062e 0x206c40985e104a6 0x11643ff87f30146 0x15d464f425387a2) (w 0x94c5bf884484f3 0x1fcc051881b033e 0x1b5e1e884590ffe 0x15d403f8a6303c9))))))) (q (q (q (q (q (q (w 0x2dfc3e2829b0dae 0x28c40d819f04a6 0xf4422c87ff0fe6 0x1f143cd81b90eb6) (w 0x206c0cf825316fe 0xf4422c87ff0146 0x15d462d42538fe6 0x19c0cf808f0f62)) (q (w 0xa142ba81e88daf 0x1f123cdc0670f62 0x12542208799092e 0x1e6c0fd80870e4a) (w 0x67c01c86d70e9e 0xe63ff80a31036 0x7ee08784950285 0x1164129876b0072))) (q (q (w 0x5ca01cc3d10fe6 0xdb2129c16d05fa 0x109442942fd87aa 0xf562778b7887a3) (w 0x291222cc3671179 0x140c6bb44978a56 0x1c9626584608daf 0xe62024c3730091)) (q (w 0x8bc15a4399821e 0x14ac55247998462 0x19a42a889ba8f37 0x17b4437455189ee) (w 0x123433b85511073 0x20e624688388aa3 0x19a419e89310b8d 0x19dc2a888390cda)))) (q (q (q (w 0xcf613a84f7091a 0x12ac20883e505e1 0x15461b78b448823 0x20e6216842b05e1) (w 0x2b0a41fc6b10315 0x21162d485430fb2 0xb4c508c5f5156d 0x2b040114a13865a)) (q (w 0x1ee437d899d0292 0x227c4a78561108a 0x1f1424c81290a86 0x227a37dc6070cee) (w 0x1bec3dd899f0252 0x1c3db46fb8932 0x227e07f8682908b 0x19cc04a833f0cd5))) (q (q (w 0x2cdc3358d84812b 0x212c3e6859d066e 0x192c3b985f9012a 0x22b204ac7c30ce6) (w 0x133417885070b82 0x212c42f818f0642 0x187432587730bf2 0x1f0c04a86cb0ce6)) (q (w 0x22b413889808cd7 0x16742cf8a7b166e 0x25436586730ee6 0xb6204ac66b0f86) (w 0x15240e083771102 0x339439d466b8a96 0x166428d87cd9072 0x124c2688acb09c6))))) (q (q (q (q (w 0x2543e287b90d96 0x21e204ac7c30cf2 0x1f0c33c8095091a 0x1ee42468b40812b) (w 0x19e404a87bb0006 0x20e204ac7c30df6 0x166628f852509de 0x131c42684d705e1)) (q (w 0x2dd439d45998b32 0x1f143f285990d97 0x1eea19ecb41067a 0x7f416c484b9682) (w 0x120c0c285f50836 0x2d6c440c32d08fe 0x22b63dd848d012a 0x2aba4a7cbc50a41))) (q (q (w 0x21143dc4a198836 0x2b5a422c48d0926 0x142436b4a1f8722 0x29162b287ba8daf) (w 0x176a524c15305e1 0x5aa140c5730502 0x276c178416b82a2 0x11fc25685f6954b)) (q (w 0x14bc23140e181c2 0x14ac21e80e108c2 0x132c57e40e18026 0x1dcc0708a1f0e5e) (w 0x25e421e8aa5087a 0x11fa070c487087a 0x1bc34244ad94f6 0x143db452f80ea)))) (q (q (q (w 0x2aa624784950f72 0x70a557cb770a81 0x103c24141c392f2 0x70c22182f112f3) (w 0x70e1f284110a26 0x1ee400284d30f6d 0x70e2b781c3156b 0x5fa361c6c30ce1)) (q (w 0x20ec4174ab9815a 0x1f143f28b74905f 0x1f4c209873b105e 0x145c26382f11072) (w 0x70c2b783e50822 0x2dac17841c38a26 0x15bc0e18ab48823 0x104619f84108387))) (q (q (w 0x1cec14589cd1095 0x1f0428985171072 0xcf20e1c4c70386 0x131c208433d8ac2) (w 0x70c3e2851707ca 0x104c207882e8387 0x1b543768c2887cb 0x290c4fc82e904fa)) (q (w 0x127421187bd0f66 0x103e2b285950b2e 0x852208c4ef1665 0x103c3e084931152) (w 0x1edc0e185650846 0x1f142d48afa881f 0x1ee437a84871546 0x103c1bb87d906f6)))))) (q (q (q (q (q (w 0x1ef43d985970b2a 0x103e2a187b7093a 0xddc3ec8aa30f71 0x9f4601854c8a27) (w 0xc5c2ee85df009a 0x18c41d389170bb6 0x158c3de86371486 0x20bc25687b8905f)) (q (w 0x150c3db843f0a26 0x103c2118a250f8a 0x20ba256c3c30ac6 0x12b424387b90fb2) (w 0x103c2a187b70846 0x1ee43ec83a2881f 0xd9c2a184230822 0x15940e18493042a))) (q (q (w 0x1edc20787c1042b 0x144c33d8598881f 0xe8c43f87b9090e 0x10bc315842306ce) (w 0x1f042b183c30792 0x10463db8543042a 0x30a4015806f137d 0x21b443f82a9074e)) (q (w 0x121c3ab87b90fb2 0x1ecc208845f1552 0x150c21f81c30846 0x103c10a87c10ac6) (w 0x2874323402b8f6e 0x121c442887502ba 0x70c21187c50b52 0x2a142b1861f087e)))) (q (q (q (w 0x29ec2c342158f82 0x2543e08a85042a 0x1edc2a1802b0f86 0x3602015c3c30792) (w 0x142417842158616 0x13dc2c3440f8a06 0x117e04186fc8823 0x12b629585791841)) (q (w 0x70e29181c30a3d 0x11fa289c11313cd 0x122c207c43d081e 0xddc1d2458789ba) (w 0x10f423383670902 0x112c2b7858710e6 0x35da2c3c0670916 0x40c53e89510956))) (q (q (w 0x1204598805d0e5e 0x161c3e08b330a26 0x7aa289c48b087a 0x21cc0a1458789a6) (w 0x122e24585130896 0x2282289c1190ee9 0x103e20784dd087a 0x29222ccc6ed06d9)) (q (w 0x1dd60c28181016a 0x20be1d382fd0749 0x103a425c0ad01a1 0x188c5a6440f890e) (w 0x21fe1b98a4e90eb 0x9d613a86770679 0xcf61f483f30a39 0x19c2180c3011a51))))) (q (q (q (q (w 0x9c42e443e988f6 0x1041f7837487e7 0x19c42f782d08083 0xfee1fd84c087df) (w 0x11ee17d823d1a51 0x10ee21c843b095d 0x130647485e113c9 0x2df40f385a7186d)) (q (w 0x89416c4885850e 0x11fc24185f506ee 0x11bc2f18832844b 0x105c541483388ea) (w 0x28c3e348a191c2 0x9c416c48a98fbe 0x27960ed820b12a3 0x642958bdd0ab9))) (q (q (w 0xb3416049e7888a 0x2a6a160c29b05f6 0x14ac1848821056e 0x111422085ed0026) (w 0xb044f3855a85f7 0xb0629580e305f6 0x2b8217dc30305b1 0x1a4408488210576)) (q (w 0xb042fb83050606 0xb12160c29b0a56 0x6e429d8249020a 0xa6c29581db0456) (w 0xfca184c2c1003e 0x38c16c85f70cce 0x156c2ae84190536 0xb12071c52b0612)))) (q (q (q (w 0x9260dc853b0492 0x38c12489e50455 0xa6c295801f0582 0xe3c4f285c8803f) (w 0xa6c0ee855d0ab6 0x2a439340e38a56 0x38e00f80e30e36 0x2064160c5750009)) (q (w 0x76c618820a8613 0x6f457082c51172 0xa6c29580e30022 0x169418f822a81c7) (w 0x2b841b88249058a 0xd840de853d0a76 0x1564105819903ba 0x7c14d852b0ab6))) (q (q (w 0x39445c88608333 0x262c30e85bd066e 0xa6c2958bc901c6 0x2f0c29d40e38332) (w 0x11241e185a5116e 0xa6c295867f0bee 0x92238dc0e3003e 0xa6c29581b915c2)) (q (w 0x14ac0ee845c90c3 0xf1c17c41998332 0x7c295819906c2 0x16920ccc8610e36) (w 0x6f429e853b06e2 0x2184071852b0332 0x38e00d829b13ca 0x66629e893506bd)))))))) (q (q (q (q (q (q (q (w 0x15640ee8361037a 0xd6400f852b0ab6 0x6f41b2445d81c6 0x14f20ccc1990e37) (w 0x17dc0dc824908ae 0xb644c28667066e 0x6640ee855d13ca 0xd6400f829b0a56)) (q (w 0x662071c45d01c6 0x2c5a0ccc52b003e 0x6c0cc424980fe 0xd661c88cbe8333) (w 0xb1429d831f0b49 0xd7c0228a5306e2 0x6f4011435f8a56 0x2184115835f0a7a))) (q (q (w 0xa6c2ae8a6b03b6 0x38c1ac8199003e 0x18f42d2435f8a56 0xb1400b84430bee) (w 0x14f429d8ae106e2 0xa6c4308361037a 0x14ac1ac8199003e 0x7e071835f0716)) (q (w 0x540cb89631691 0x38c1ac8199003e 0x2d8c29f40158a56 0x38e15d8a14803f) (w 0x2a3a0cbc44311b9 0x6660de801706e2 0x1a2c53982870175 0x1c4257876b0d0a)))) (q (q (q (w 0x2ee54f824900ee 0x14bc32b89330df1 0x2ec3cf87550f62 0x2ee1d283a3084a) (w 0x2ec3b389030f59 0x34a05dc0d706ce 0x2ec00f42bb885a 0xf4c2ce832d0c1a)) (q (w 0xb7416c85f71316 0x8c5c684450042 0xa6c29581970332 0x6c2bc85770ac2) (w 0xe4400a855506ee 0x7e23480f90716 0xcdc05dc1b917f1 0xb642fb81550c52))) (q (q (w 0x14ac22281050d22 0x7fa0aac01b0536 0x6f408b82c50646 0x6c14d815506c2) (w 0xf0c1c880150aaa 0x2ddc29f4155803e 0x25844fb804506bf 0x14ac5c688cf037a)) (q (w 0x542aa801b0536 0x1176191875a88af 0x11416282d90036 0xa6c29581bd0a7e) (w 0x14fa257c0150aaa 0xdd422286cf01c6 0xa6c29584af0046 0x7c0aa84570722))))) (q (q (q (q (w 0x23dc211852081c7 0xb140828c6c88af 0x554071853316ee 0xe4400a801b0536) (w 0x2e34011401f803e 0xbf2071cc2705ba 0xcc11a81a904b6 0x9241a6827911ee)) (q (w 0xa9416c832d050e 0x1e8c3ae87ef0536 0x15841c880e3003e 0x15541bb85790aee) (w 0x10e4239401f802a 0x1bac37886dd199a 0xcc17e8427084a 0xa1c124827911ee))) (q (q (w 0x1fac1bb875d01c7 0x1fbc59c87e70f8e 0x15dc2b0829b0f46 0x7c00a85550af2) (w 0x542aa8c8082ab 0xadc193835e84b7 0x1e9464f875e856f 0xadc16242fd800a)) (q (w 0x23841df8375020a 0x1d2a15bc0130032 0x350411f824b0196 0x33542bb876705ee) (w 0x5fa1afc0150aaa 0x33a257c15309e6 0x1d6c211823f0496 0x1d7c6a0874311ee)))) (q (q (q (w 0xddc1af80050f4a 0x18402e80e905b2 0x96c15b811706c2 0x155466a801f02aa) (w 0x14ac14d85610af2 0x1fea125c0150036 0x9263d2875f0492 0x9240548b910c51)) (q (w 0xf0c22485f70606 0x92c29f836706ea 0xadc16c8377022e 0x335400f815504b6) (w 0x542bb85790aaa 0xb1200fc52b0536 0xb6400d801f08ba 0x2d8c14d80150aaa))) (q (q (w 0x6c2aa829b05b2 0x6e40ff401f802a 0xa6c67f41558536 0x6c48280150aaa) (w 0xa6c0aa8a9883ff 0x7c00a801b0aaa 0x142c314401f83fe 0x10f41b7846509b6)) (q (w 0x142401041558962 0x261c24284b102aa 0x10f42fb801f173e 0x2dda0aac52b0536) (w 0x30c162863b07e2 0xfca0ffc87f037a 0x157c16c841d0cca 0x7fa124c1dd090a)))))) (q (q (q (q (q (w 0x4240aa41ff823a 0x17dc12481ff0046 0x7c14d852b087a 0x6e419282c482ab) (w 0x1c2c0ed895083ff 0x7c00d829b0456 0xa6c4c380bb0493 0x1722125c52b0212)) (q (w 0x2ea12dc6290792 0xbec12440bb8536 0xade295829b0bee 0x1c2c17f871b0589) (w 0x2ec15b855303ba 0x17dc125801f002a 0x191a05dc52b0536 0x23943d242b789b6))) (q (q (w 0xbfe0dc8bae85f7 0xc0e2e4833714b5 0x6c14d81dd0abe 0x92411183bf003e) (w 0xd7e295836f05fe 0xd7c1b181bd17c1 0x6c14d80bb0492 0x14ac1b782ff0496)) (q (w 0xa6c11183028177 0x7742af82490036 0x6c05d811d0782 0xbfc1df824b003e) (w 0xfca05dc52b06de 0x231c1f94303866e 0x19ec633435f803a 0x136e3ff80a308bb)))) (q (q (q (w 0x13b436481cd05f5 0x1e943e580a500fe 0x162430a845d0146 0x136c4f58cbd0caa) (w 0x207c45c8a98814b 0x6c00f829b058e 0x542bb81550ff6 0x7344f58816839b)) (q (w 0x16ec20980a51032 0x9c41af83f9083a 0x158414d8543065a 0x169c02580bb0af2) (w 0x7c29581dd0abe 0x296c00a857702aa 0x231c00e40a58536 0x2d644f541cd8b76))) (q (q (w 0x1d7c3b580a30ed2 0x542bb80a50ece 0x157c0e685a702aa 0xa6c05d801f03ba) (w 0xb744e040a58a56 0x922052c29b014a 0x1c5c162859f063e 0xd9408e81bd0186)) (q (w 0xa6c29580bb014a 0x45c1b240a58496 0x30e4e083648177 0xc142588ba10c51) (w 0x5562228a150bee 0x157c16c82711209 0x23ac0cf81c1058a 0xa6c0aa875f05fa))))) (q (q (q (q (w 0x14ac5f48287000a 0x5400d85790ac2 0xb7406141cd803e 0xb62061c29b184e) (w 0x704298855f0606 0x7a40f1836500ce 0x14ac0cf81bd0372 0x5400d85610536)) (q (w 0xc8c124424b803e 0xbf616282c7863a 0xa1c14d81cd0496 0xa6c2958154839b) (w 0x13dc4a64155803e 0x92419b82d90aa6 0x92e00a801b0536 0x1ec42af8af505b1))) (q (q (w 0x6e41b2824b03ba 0x14ac16382c5037a 0x5543d7801f0536 0x158400285790f4a) (w 0xbf20aac1cd002a 0xb743ae8c9f033e 0x5543d182870586 0x15e405285610536)) (q (w 0x27ac3f94155802a 0xb645c885a7065a 0x1d7447581c10abe 0x19620e6c2870fe2) (w 0x2b346208721094a 0xcb42ea834d046e 0x109c2af82d90b4e 0x221402981c1084a)))) (q (q (q (w 0x1fc09a88eb193e 0xc0e54f82870536 0x17541a684251599 0xb642d3832d16fa) (w 0xed402581dd0abe 0xa6c54f83030ed2 0xa6c0e6828701d2 0x30e08080c2839b)) (q (w 0x17dc17f8431124d 0x92c2dd86670d7e 0xcb44f587b11522 0x7742af82d90b4e) (w 0x1ebc00287a515b2 0xa6c29581cd0f46 0x15e4052801f0ac2 0x55406180e9002a))) (q (q (w 0x2ee08280ba82ab 0x30e16e80c30585 0x39c0dc85ed1355 0xa6c163814f058a) (w 0x21a41b240e78036 0x542bb81bd0372 0x55414d80e705fa 0x3441ba865c81cf)) (q (w 0x172454b809f077e 0x2b42af8b9105ee 0x355408b80bb03ba 0x39c0748d410e96) (w 0x14ac0aa80c30ece 0x7c00a85770536 0x2a43af40e7814a 0x2a43d241058eba))))))) (q (q (q (q (q (q (w 0x29dc2af41558f46 0x7046aa8b9109b2 0xa1c44288eb0846 0xa6c24d810500fe) (w 0x1e2c17f41cd82aa 0x13d41248021064a 0x17dc24286210a22 0x7340cb844512fa)) (q (w 0x15e400f80a50186 0x39c00a85610aee 0xb62124c52b0536 0xd940ee855f07e6) (w 0x30c0e681970332 0x15dc2bc801f014a 0xa6c07380150ac2 0x191a0cbc2490a56))) (q (q (w 0x1d6a0ccc6430a2a 0xb6445c81990b3e 0x6c14d85530b7e 0x13d424184850bda) (w 0x39c06181cd032e 0x7c2958577014a 0x92e00a85790ac2 0x1ce2163c77111c9)) (q (w 0x105416387551a82 0xa44074803d006e 0x6640de859f058a 0x76c0ee88b906ca) (w 0x17b4125855f0382 0x6c27a84850906 0x7c05280c3039a 0x542b085770af2)))) (q (q (q (w 0x924295829b01ce 0x56073814d032e 0x1eb200fcd770a71 0x1f02052c56f0ae6) (w 0x143dc40c39552 0x612073c7b70f82 0x1fea0a6c33f09fe 0x5320cbc7ef0152)) (q (w 0x7361b2814d80c2 0x2c82124c5f512dd 0x1e52125c1dd071e 0xa6c17642f78cee) (w 0x22fa17ec2d905ae 0xbfe18a860f10fa 0xc0e0818113078d 0xc1626184cf0d7d))) (q (q (w 0xa6218ec2a10e1d 0x15dc3cd42998212 0xc9626c8c24863f 0xd321afc19f1361) (w 0x10d41978619147a 0x84c36e86890b72 0x1ef40d486b90dfe 0x13e44e343c78f66)) (q (w 0x175412c83c7045a 0x1dcc3dd852b06be 0x25a42fc844b01ce 0xda41b38287193e) (w 0x1cec21283a506d6 0x1fc2b783a70852 0x13dc19f83ee86bf 0x274c2ea87c50b4e))))) (q (q (q (q (w 0x150c2bf85410b26 0x39c1d2836706be 0x1fc0f085f90896 0x327c0cf89690382) (w 0x32721afc2870ade 0x7041af837709f2 0x39c14382ed12d2 0x17e40f0856f0896)) (q (w 0x2cf4338435f8eae 0x2c1a1e3c60d0bba 0x147464483ef8716 0x12c61ea8ba488bb) (w 0x13e4061833908ba 0x11762b785f90ee6 0x130e2c2840d0de9 0xaa446d83d91799))) (q (q (w 0x11bc21c84c289b7 0x130e36c8bc71326 0x26b2276c4991a7d 0x13c44c8453189f2) (w 0x144e08d85128a67 0xf9208ac1150531 0x1bec06142998a0e 0xf96286880c8187)) (q (w 0x166a2c4c42b1055 0x464024459b8b06 0x16e62b28b348093 0x2f422dfc56518f1) (w 0x3ac69346198a56 0x18ee022869e8c43 0x2e0231eca2b1275 0x78414445cf8b9e)))) (q (q (q (w 0x190e2b488068513 0x19963b480f50f85 0xc541b3844d1021 0x94c12081728ccf) (w 0x3034129400d801a 0x13cc290424186ba 0x6c19b4691898e 0x2e3c0a68be48d3f)) (q (w 0x5c1b246cf8a56 0x1c5e0a9814f0dff 0x1c6e66b8c450bd1 0x1c862ba80150f39) (w 0x1dc6308849f0c69 0x5ca3cac4f71849 0x1b323cdc4d9064e 0x2d7a406c4d30926))) (q (q (w 0x10b406e4811820e 0x26644268525103f 0x124c264482b891a 0x20ac3fa80a90fd2) (w 0x1fa2264c4d90cf2 0x1622415c0a90146 0x213626c85251332 0x20ac3fa81ab0fd1)) (q (w 0x6ae41587f51192 0x218605488c90fe9 0xfda40fc42b103d 0x1c1c22783670b3a) (w 0x196441486150b5e 0x18ac40087cf0cae 0x207c496470787a6 0x2a43fa84d910c2)))))) (q (q (q (q (q (w 0x2a427c87f490c3 0x2b4022872a90d3 0x61462883f701be 0x271c10c85a30302) (w 0x2843c38707065a 0x32f42cd85d281bf 0x1eac2d7827d0506 0x1e6c3dd4707884a)) (q (w 0x213a43ec0e901ea 0x21a406f8707094a 0x1f3c2b784111012 0xefc26c862b1002) (w 0x2014050887d07a6 0x21842478761091a 0x171206fc0a90fea 0xe340c2842104e2))) (q (q (w 0x2ec04d879a8823 0x6122e2c29f06ca 0x33401b817308f6 0x1caa383c09b14f2) (w 0x2d4208870712b6 0x37427a85210cea 0x13643c3881f01be 0x1fd446480a90fea)) (q (w 0x13d428e40df8152 0x20140d587078856 0x1364243884d0cf2 0x20120d5c0df0fd2) (w 0x6ac3fa80a30992 0x37206fc0df0fd2 0x1364559851f09e6 0x20ac40286790926)))) (q (q (q (w 0x186c3fa80a90fd2 0x20ac40284930cf2 0x14943fa80a90fd2 0x201424984d90cf2) (w 0x1fd405487e91056 0x190427c8b548357 0x123433c84d907ce 0x19e4246888a8993)) (q (w 0x13d463246418356 0x219c32084c901ba 0x13260d5848d0cf2 0x232428e897901b9) (w 0x372320c1ab09b2 0x6ac32084f509de 0x1cae27c81aa8c83 0x5fc6088b550f1d))) (q (q (w 0x30ac5838a9d00c2 0x190439581ab16e6 0x1ec43e81388f0f 0x1fa43c387610312) (w 0x2dcc19e83e3176e 0x37c3a286410e56 0xc2c49e433d8356 0x1d1426c83e70c92)) (q (w 0x123c3b0851901be 0xc6a1f3c1ab067a 0xcc41a9813901ea 0xd4418dc9d7065e) (w 0x2a24145880912d6 0x6241f380dd0826 0x1324402862b1002 0x1d8403d84870fd2))))) (q (q (q (q (w 0x1d140d5833d091e 0xf9e0d588c901be 0x1efc0c4831b12d5 0x200433a88090516) (w 0x148218dc07b0c56 0x1d8418d84d907ce 0x6ac24387e9091e 0x1d142648805067a)) (q (w 0x37e0d584f901be 0x264a0d5c40113e5 0xa4218dc3ff07fa 0x1e8a111c21d0446) (w 0x153a148c7af0146 0x24e219ec25704ba 0xf9e2d3854d14ae 0x180a1ffc505108d))) (q (q (w 0xa6429144c989e6 0x1fc42b28d168c07 0x15ec5f588070926 0x15f43fe87af101e) (w 0x12345e746418f5e 0x2cca320c7af0c82 0xb8c320472b89f2 0xfc456946418f5e)) (q (w 0x1484216874c8f0f 0x2b6c403478f8312 0x20c02e874d139a 0x267404c82e50292) (w 0x12641728287028a 0x190430386771036 0x1e5c50b88208133 0x207e04a87bf85be)))) (q (q (q (w 0xd5a251c6770945 0x341c1ab484d89ce 0x128c40d88f7084a 0x27bc407837d0ada) (w 0x128e32080990ed2 0x48456884e51099 0x21364f782bd0246 0x206c64a85ef12ad)) (q (w 0x48c25185ff109a 0x203c40382bd0242 0x12343fe864103c2 0x124c3f880990ed2) (w 0x30426b878e8947 0x1da427f8c950c46 0x303c09c86770132 0x2643b4864100fe))) (q (q (w 0x2c9c15d80c08f1f 0x774030855b095e 0x15dc17c8c711876 0x3d4251878f0a56) (w 0x123404c8769103e 0xdd23c7c4930fe2 0x10ac05a88b70812 0x6243a6878f077e)) (q (w 0x15dc24980990ed2 0x1fc09c84a30a56 0x2643b480f50c82 0x128e24987f1103e) (w 0x20843c7c32d0b7d 0x206c403872b0ffa 0x128c17b82df002a 0x207e3c782d285ef))))))))) (q (q (q (q (q (q (q (q (w 0x1c74056878f0309 0x1d34271881f0546 0x206c40389cd1596 0x128c1438ab1133e) (w 0x1b8c3a6481f8c82 0x218656589cd09c6 0x8645b681bf1121 0x218440385770c32)) (q (w 0xa8c16482cb0e3a 0x190414381e10be6 0xbde251881f05ee 0x15dc4f281dd0c31) (w 0x201c3c78860903f 0xbdc4a5871d103e 0xbde32084a3050e 0x161c17b880d1035))) (q (q (w 0x14c43fe42f78946 0x2a2a17bc2f70b0f 0x1e3e2fa899f1306 0x9bc1c68af70df9) (w 0x2d4204426f89f2 0x2dcc2fe80c1116e 0x9bc38e8ba5132a 0x271c2f8809f0f1e)) (q (w 0x21641ea84831812 0x1e5c0c4874d09f2 0x2643b4864103c2 0x1efc33281390946) (w 0xbdc3f8864100fe 0xb0a137c0990ed2 0x3a4332878f85be 0x1da452a86408ccb)))) (q (q (q (w 0x26417b87f10cca 0x1efe33b8c948ccb 0x2eac61d82bb1255 0x18644ba8d7b1a5a) (w 0x15dc4cf82cb0592 0x1efc40d884d100e 0x190440785ef0be6 0xbdc3f8826f0ffa)) (q (w 0x128c33281890e9a 0xbe215dc0990ed2 0xb346bd82c991c2 0x267c4f2881f0c32) (w 0x201a40fc5770a56 0x203c40d881f109a 0x1fc413787fd0c82 0x19940c4874d05ee))) (q (q (w 0xaec04c87690946 0x19dc5a089568133 0x19040f082bb0132 0x54c25940998946) (w 0x26415f881684df 0x444080871c8577 0x188c0a986c285ef 0x12ce0d1868e8947)) (q (w 0x233a320c12919a1 0x40614d81110202 0x114421a843706ad 0x16c640411188aa) (w 0xb0a320c64118c6 0x4a432082f719a2 0x123c222886e85ef 0x137e26f8a5c8c83))))) (q (q (q (q (w 0x7162d681c50a95 0x134c28e84af1071 0x20e2332c0ad0926 0x199428e85130276) (w 0x1f1209dc4d30926 0x138c04a880d1046 0x2fbc449879c8a27 0x4ec39d46658926)) (q (w 0x4ee28986650312 0x24bc4d18369089d 0x31a418783171802 0x1ef4307840d1046) (w 0x1edc21980950f66 0x148426b87748a27 0x1efc19f86231072 0xd440c4873b09fe))) (q (q (w 0x19dc14386fb0eae 0x1d5c09d85130f8a 0x15ec52245138df6 0x1edc289879d000e) (w 0x1e37d87570276 0x1eec5f785651089 0x90c055413b8af6 0x1cec211853b1a6a)) (q (w 0x17545ba85d90b26 0x2ae3ce8573050e 0xc7c38886510bad 0x14ac2bb80ab0b4e) (w 0x10cc09d86fb000e 0x2ca2121c4930f6e 0xc7e003832d0cee 0x4ec37d87e50155)))) (q (q (q (w 0x169c18f45138486 0x4ec28980ab0f8a 0x165c5e345138df6 0xcbc3f28acb073a) (w 0x2543d987bd0662 0x17ac3df45d78f76 0x175c2ca839c8ccb 0x1c33287c50fca)) (q (w 0x1eec09d879d012a 0x23442ea439d8486 0xcbc2068acb09ca 0x17bc3df45d78662) (w 0x175c3e282d30ccb 0x15cc003832d0f66 0x1e7414382430f76 0x144c30080950276))) (q (q (w 0xc7c3e2439d873a 0x90c1ce85a70fca 0xa1c3d985d68487 0x25409d879d0ace) (w 0x2563dd87e5000e 0x1f1433b84ff0385 0x24aa04ac243012a 0x7744708243877e)) (q (w 0x2ac2d387110ab6 0x11a42bb852b0df6 0x1c09d8095065a 0x25627c88ac800f) (w 0x12345a082750f8a 0x1ee209dc0070f72 0x19dc3e28007012a 0xdc424b40958276)))))) (q (q (q (q (q (w 0xe2c34382f10376 0xce4388820b07aa 0x14ac05585a709f2 0x12343b980950aee) (w 0x2fbc37d80070f72 0x1e00387b9091a 0x2562ee85271129 0x328a055c6c71065)) (q (w 0x15d447b413b8b96 0x22645d18ca284eb 0x2e9c65e86a6863f 0x2ec42d3824f09b6) (w 0x1ef44748bfd1166 0x10342b7860f0f66 0x1f1409480030f86 0x319a1cec0070f82))) (q (q (w 0x169c211899309c6 0xddc0e0855f110a 0xa1c071867b12d2 0xafc3db87b30f7a) (w 0x1f1400187c30ade 0x14ac03f80070f82 0xe761ce879d0252 0x99c15189650e5d)) (q (w 0x22cc2bc84ad1a06 0x1ee40ea852b17fa 0xd7c3db4267873a 0xe743dc840f06bf) (w 0x1c133879d0f82 0x117439d42678252 0x1f0454285750512 0xe761338757000e)))) (q (q (q (w 0x13e40e1c67b0385 0x99c3ab8007091e 0xe740e1445d873a 0x1d5c3db8495000e) (w 0x296c39741c384ce 0x44c08185f50a27 0x208c2a88aa5065a 0x138c41e84fd09e6)) (q (w 0xe743e187c50386 0x1f0415f87b7092a 0x1ee41338757000e 0x21dc63b410388ba) (w 0x1e740ea82670eae 0xa8c16c41038206 0x27fc0f741c38e5e 0x6d40d6808b040a))) (q (q (w 0x12b42bc87730386 0x2ff42d38b750e76 0x40c19f81d50206 0x1c2b787c0835b) (w 0x6b42bc86ce8387 0xbc20d6c1030386 0x23520e1cd77175e 0x1f020f7c22b0cfe)) (q (w 0x8160d680070e42 0x16ec2fa81c303dd 0x157c16881d10b7a 0x9e41bb81c1033e) (w 0x1ef43b980e312d2 0xbb429581030f66 0xa1c10280e7000a 0x1d5c0d687b90f3a))))) (q (q (q (q (w 0x338a102c0070f82 0x10ec1d2847300ee 0x1cbc1b380d71a1a 0xefc1fc88c1116e) (w 0x156c1bb81dd11c2 0x1e743d987bd0ab2 0x6b439080e70a56 0x1c3e087b9150a)) (q (w 0x92c6b088a084cf 0x4a413385550a56 0x2382133c103040a 0x99e0818267029a) (w 0x188c0e18287114d 0x1cbc220894703de 0x6b439080e70f3a 0x1c3e087730206))) (q (q (w 0x157c0ee81db0382 0x70a1cec52b04ce 0x1dcc311867f0376 0xbc406185508387) (w 0x39c1ce82050226 0x1c0d687c10e42 0x10fc25584648877 0xdcc0e186710876)) (q (w 0x814081839d0226 0x6b43e0872101ce 0x99c2af81db000e 0x12d458f41c38a56) (w 0x183433f84650376 0xdcc28686710bda 0x2ffc0d4439d8ee6 0x78c0f3807700e2)))) (q (q (q (w 0x11040f7822d050e 0xc0c1ce872f01ae 0x7040ed81dd0386 0x1ecc3b982670abe) (w 0x2a143e1879d0206 0x1c8407382050a56 0x1de00381ad0f82 0x188c17885a1003d)) (q (w 0x7742a9872f128e 0x35e08185bb0a56 0x1cbc39d808303f5 0x35c6b0894716ea) (w 0x39c295877303de 0x16f42d381ad0e42 0x1c3e0810300ee 0x110428940d7840a))) (q (q (w 0x1c8407380d70bea 0x35e00381ad0f82 0x14e41f880c31ae9 0x154c16c41c386e6) (w 0x17d421f82f10386 0x1c8407382050a56 0x35c00381ad0f82 0x1de08180770b76)) (q (w 0xdcc03b80c308c5 0x1c8407380d70226 0x6b400387c1040a 0x1dc070835e80ef) (w 0x1c3e081ad0f3a 0x12142ab867081af 0x19c42ab82d881c3 0x2f2c43785ed0bea))))))) (q (q (q (q (q (q (w 0x15d406b80c309ee 0x1c3e080770206 0x40c19f81ad0f3a 0x1d94196822480ef) (w 0xddc69c87c50fca 0x2adc27c8b070bda 0x1c3e08563091e 0x158c07380770f76)) (q (w 0x1dc3dd80070f82 0x42c57740c38896 0x90c326839681af 0x13643b980ae8207) (w 0x1f0c2fa86450bda 0xe5a0d6c0070186 0xcb40c28d7b015a 0x12120e1c3770eca))) (q (q (w 0x2dd439d81c3035a 0x1eec19984f90fca 0x1f0403b860b01ce 0x2520d6c0070896) (w 0x153c2a581ab1346 0x70417681f503da 0xcb419882d905a6 0x183c5ad8cbd11d2)) (q (w 0x1eec3d987bd0fca 0x1f0403b860b0186 0x2562fa81ad000e 0x30e19f850b19e9) (w 0x39c2f680950f8a 0x1f0403b860b0896 0x40c2424095800e 0x1b2a081c33f0a16)))) (q (q (q (w 0x26dc27184850386 0x25408187c50fca 0x112c30580e7035a 0x1c3e080770f76) (w 0x148401587cc812b 0x1eec5ec87b709a6 0x2a1433d87c30c1e 0x1c3e087b7081e)) (q (w 0xae03b80950c96 0x1d403789bf1851 0x1f042b487b3074e 0x21b45a183fb000e) (w 0xaa401587b30f7a 0x1edc20787b906fa 0x1c3e08569012a 0x672073c0770f76))) (q (q (w 0x20546094103892a 0x39c3ab810306ce 0xaa424f87b30f7a 0x1edc20787b906fa) (w 0x1c3e08569012a 0xe8a073c0770f76 0x15a428e842315c6 0x271a081c0070f82)) (q (w 0x38c397879d10ca 0xdf41e38635042a 0x14c419f894b0f72 0x1ef43b981890e76) (w 0x1f1404a87b70f66 0x1dc3dd85690056 0x40a0cec0070f82 0x122c24a87b906fa))))) (q (q (q (q (w 0x2543db819d0eae 0x39c03b87bb09c6 0x40e04a87b709a6 0x292a0cec4d11849) (w 0x18dc13e85dd158e 0x1a6a0d6c3530c6a 0x70e13e86a70db6 0x176c2ea842713f1)) (q (w 0x18443168ac70386 0x1ef410b41c38bba 0x1f6429887b883db 0x290452181ed067a) (w 0x138c0ce87c30206 0x2543db802b0f8a 0x1dc3dd85690ee6 0x7b607380070f82))) (q (q (w 0xddc3ec85c30f71 0x173c376863c83eb 0x16540f6835104fa 0x1ef40d681c30c62) (w 0x40c5208a430f66 0x15a43b9819d0f86 0x39c00387c10f76 0xac3e284e303ea)) (q (w 0x39e03b80950f6e 0xd4412882550a9d 0x14c43db4103867a 0xf9c457419d812a) (w 0xdf440e85e3067e 0x1f0403b87bb0ad2 0x39c01587c5000e 0x1f1427f819d0f72)))) (q (q (q (w 0x2340a3402b8056 0x1e7443b88f10226 0x1edc01584410ee6 0x1dc3ec40e7812a) (w 0x1edc015843d0f72 0xd9c1cc4113812a 0x15ac0fd8067074a 0x1f0403b87bb01ce)) (q (w 0x2543db8495000e 0xbb44c640e78226 0x1ec024873a8227 0x1f64305882f036a) (w 0x1ecc012867d0dd6 0x10c44e1812310da 0x1c3e080770f76 0x1edc015843d0f72))) (q (q (w 0x44c0738757012a 0x1dc00387730022 0x1e72089c0e70056 0x182c3d987bd01c6) (w 0x1dc3dc87570fb2 0x2543db802b087a 0x1e00387c101ce 0x2e4419685bf0f89)) (q (w 0x1dc3dd85f505b2 0x1edc015843d0f72 0x7dc29e4077812a 0x1cbc08981b506e6) (w 0x17c4003807703a6 0x2543db802b0882 0xae2cb8280800f 0x18ca03bc0750751)))))) (q (q (q (q (q (w 0x25621385951a32 0x38e31982310ba9 0x114a073c3c910e9 0x1354537411386b6) (w 0xf6c4774147898a 0x13c427d8a6e833b 0x70e0848a58835b 0x25a0f6c6230cd9)) (q (w 0x3a449e80c50616 0xa2c0c4807b0272 0x25e2158b5280f7 0xf820fac4cb12a9) (w 0x1f6a016c239005a 0x5400341f785ea 0x8564528970840b 0x8963fe82bb0fe1))) (q (q (w 0xd92121c50101cd 0x9ba083c119020e 0xc44517425189e6 0x99e2808b7884ab) (w 0x9be0ef8ae91611 0x1fca140c29718b9 0x2c42178c7ff057e 0xb5a17aca6f057e)) (q (w 0xafc3f4430380b6 0x8dc15a43338fea 0x1da21afc3191946 0x20ac3fa439d85ee) (w 0xf9e0788c9687c3 0xb5a1f8c30d1059 0xdcc3c343fb83ba 0x15dc2958d751182)))) (q (q (q (w 0xac40758c14881f 0x251c20783648877 0x16945b6445d8a56 0xb4c2ff866c88c7) (w 0x19fc19b85f508ee 0x15dc29588fd03de 0x122e47e81ee88ef 0x294c151844515f1)) (q (w 0x12ae2bb852b06b2 0x6fc1df80110591 0x2b4c24b88b7048a 0xad2164c5770a56) (w 0x328a256c31501ea 0xd646b3876b0e7e 0x125c0cf80990a56 0x15dc4af8ad30b26))) (q (q (w 0x1d5425687a28997 0x1c4af80990996 0x9140df8047033e 0x15dc24b801515a6) (w 0x19e42468866895b 0x9140df859d002e 0xe2c24b801515a6 0x14062fa82d88997)) (q (w 0x23f40f78337072a 0x14ac26584ad0c96 0x125c122801b0aee 0x197c241439595a6) (w 0x15dc2ac84771682 0x123449844778a56 0xe542ac847705f2 0x14ac5698497048a))))) (q (q (q (q (w 0x5a1cac5770036 0x19e4314447786e2 0xfb42fb8b6d043a 0x11dc1b28375088a) (w 0x267c16583d51aee 0xe5400a83591682 0x15641c58aa70ab6 0x12b6246852b0aee)) (q (w 0x864502865b1309 0x14ac29d8b6d0956 0x12ae5a080150aee 0x118c17c82191309) (w 0x12ac1f686791836 0x12b42468b411262 0x542bb852b072a 0x17dc0728186872b))) (q (q (w 0xb3420e841f08ba 0x172412d8adb0596 0x86410e89850c32 0x14ac33c8463030f) (w 0x2d0400a8577133e 0x61c5b644ab87da 0x2d0429586790956 0x19dc00a8577133e)) (q (w 0x122c16441879682 0x22dc20783c30892 0x4c00d85770a56 0x545698245037e) (w 0x4c627440f892e 0x18a42fb845d0892 0xefc1e48463043a 0x2a9c0ee82cb11c2)))) (q (q (q (w 0x103c0c3855b0ab2 0x14ac5a0899f0cf2 0x6120c3c0150aee 0x18a42fb82cb859e) (w 0x118c009821d0892 0xf2420d841706ea 0x124c63882c9077e 0x156c0ee8559002a)) (q (w 0xb3e0c3852b0aee 0x2be2207c41918e1 0x4c12d84490596 0x107c2318c4f043a) (w 0x76c1df83c9083a 0x15dc295855d05f2 0x118a009c493002a 0x261410c8b6d07da))) (q (q (w 0x15dc29582c90026 0x4e0c382cf002a 0x14ac553814d081d 0x13c40f6421d8aee) (w 0xb2600b8c4e84b7 0x14e41f583e30a41 0x6c336867f0b42 0x96c16484ff0cee)) (q (w 0x19dc10e855d059a 0x303c47e849317b6 0x61c2bb852b0026 0x13640b94013872a) (w 0x32b4185878b18b2 0x8763f383670082 0x15cc10e8cb1092d 0x1d7c143849300fe)))))))) (q (q (q (q (q (q (w 0x126400186790f4a 0x1c1ca81870026 0xd92009c57b002a 0x14920c3cd81106a) (w 0x1364324421d885a 0xb2e258851c8593 0xb3626b84c7002d 0xb0a167c90502e5)) (q (w 0x45c50142f98236 0xf2607a8a1a872b 0x50c06b808306c5 0xfae1838cce86c7) (w 0x2c3a1f6c4230df9 0x8c3da440f8b76 0x134400b801d0042 0x10fc392402389aa))) (q (q (w 0x106e3398c22882f 0xb361668bbd06c1 0x2c9c2e4827301a1 0x5e00b89e884e7) (w 0x131c20ec01d0dfd 0x107220fc4d7177a 0x10b428e40218042 0x5b404d842e883b)) (q (w 0x213a224c0110e2e 0x7400b445d8c2a 0x122e2d788d0802f 0x2124611859d0359) (w 0x8a24bc6790f06 0x13c40104023899a 0x12ae10e851f1566 0x2042256c4bd1455)))) (q (q (q (w 0x221c15844b189a6 0x26740748365131e 0xc541728145113e 0x132e05480990932) (w 0x1c173810d0289 0xb9e24c85f90996 0x132e009866512ad 0x35da266c4d70439)) (q (w 0x105c2338513876e 0x1e922b5c49309a6 0x15de27184f91596 0x54c25780c702d9) (w 0xedc28e8b150d7e 0xcc45bd85d6818f 0x1e945658655197a 0x12d425c80c7091a))) (q (q (w 0x183c3d4879f1202 0x28a42d486790132 0x1e9c33b87b10aee 0x1e8c3aa82c30026) (w 0x2b3a2b5c6830ad6 0x77a2bdc499158a 0xa8c16982d50676 0x144c113460b8e32)) (q (w 0x17d414d811f09a6 0x6405684af1616 0x19e404c87a70c16 0x15ec00986770f62) (w 0xdc13786e0844f 0x2641138011007a 0x19dc3d887a70cf2 0x175c5ad403d8026))))) (q (q (q (q (w 0x146406a87a504ee 0x1e7c01e8037091a 0x1e9c2d485650136 0x1eba01ec56b0026) (w 0x19dc3d8803d0cf2 0x2b2420f8172807b 0x102406a80b3016a 0x89e04d80450076)) (q (w 0x1692137c23f182d 0xdc0b9854109ae 0x9bc132832b1226 0x9be04d80110446) (w 0x107c0b68177018d 0x29e406a80b5006e 0x89e04d822704de 0x1140218aaf02e1))) (q (q (w 0x10ac21684490e2e 0xb7c2fe82270a2e 0x19e401e85ff05ca 0x94201ec09b0022) (w 0x2ddc29f85eb0be2 0x464022804302aa 0x107c38b844902e2 0x44215842d174a)) (q (w 0x2b2c3d840438136 0x802022c4e309fe 0x13c40734227860a 0x14346a140e78026) (w 0xcae28687d084df 0x102603a80f10269 0x24fc065805d1539 0x1e92278ca19013e)))) (q (q (q (w 0x2e6a286c7a3000a 0x11e400345138232 0x145e08d800688f3 0x1e3c003457b862a) (w 0x1a2ebc5170b4b 0xc544a04619821a 0x18b649180068c53 0x169231ec2e5157d)) (q (w 0x11ec06545a5862a 0x2b438b40cb8306 0x35ec0c08185162a 0x1e8c051867a8c8b) (w 0xb3a324c7ad057e 0x11ec0be411b8236 0x26e43d342cf82ba 0x13fc3d882730aee))) (q (q (w 0x16c02e81851af6 0x1082139c0ad0dfa 0xfdc32486bf0cc2 0x32dc249845b0f4a) (w 0x147437e84af00ba 0x8fc0af81790a42 0x3443b782730602 0x17b4323445b815a)) (q (w 0x126c19f867b090a 0x116c08f891d0aef 0x1c3c28e8521047e 0x54413981790602) (w 0x117c008801902be 0x2b437e80d100ba 0x13f435f42738ede 0x9cc0b8817f09ae)))))) (q (q (w 0x992139c0ad095e 0x116e0b380d5047a 0x19260568acf0121 0x59c3b782cf01a1) (w 0x12ba167c45b0c92 0x10ac21686bf0192 0x55c5bb89ec8193 0x2b6438c83211896)) (q (w 0x32406580ad0166 0x10b421586bf09e6 0x1dbc0b48167059e 0x16c451885d88193) (w 0x5a6510835082cf 0xb3e40780a30fd5 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1139537711398584407),(2,66527433515093),(3,1474612),(4,548888),(5,10773137257317103992836),(6,9298149904034957664404),(7,76473081297118850762317849),(9,2040039),(10,1892533),(11,981900731069595794),(13,163),(14,119860593524871),(15,8707908162163903733966),(16,14631420108),(17,16980353230),(19,2535563671855190409825249164050436),(21,68724845813801),(22,1207024627612819469),(23,1315075283132653589),(26,990910677895028869),(28,139649050722388),(30,9482747942562633392168),(32,14228693133),(33,7896147808238517133352),(34,1004395082793279528),(35,1121514519010779269),(36,959356890315292805),(49,109414159106183),(53,10625792999303070023687),(59,468418346275250181),(61,120951647969297),(73,92369178460297),(74,563017030610559009),(75,932341339865071752),(76,16913473660),(81,139102516093015),(82,16644374633),(84,16979255381),(85,118478567708923435212652584),(87,1139548159443583138),(93,12147925126),(95,262472003637517751442032934956),(96,1135026966690889852),(97,140204511641815),(99,67103500528874239820963880),(100,485329623343645504021334097960),(101,549702505165124347232349421704),(107,118757524643973),(110,1035947774888738918),(111,16980426854),(112,631424986422665533904655990951),(113,4612235518062315241517),(114,117661972979867),(115,140754603155675),(118,14942245541958624911366),(124,876630),(125,1148540514821849285),(128,7342632903184512917653),(129,468430990793367584),(130,1139528367697231896),(131,14295408774),(136,3911124121526621863942),(137,262468980880201815603684622340),(138,959366236432547864),(141,8117526758670313209996),(146,1153061707239317694),(151,1144053409076641879),(157,572025879602536508),(163,1139532216122589270),(165,468430990323638319),(166,17114390663),(170,1139528367697362984),(171,9224371956932157210771),(172,1153060607525593172),(179,572024229865324591),(180,4685941421315644063776),(181,103366643581068),(195,990909028627521670),(198,26643054691),(199,140754468946125),(200,554003234286264358),(201,139102651064468),(202,27381252195),(203,1139547059529613432),(204,1139548160517677244),(205,20771398479255089426400010074128334894),(206,68727664648261),(210,1819524075560099884),(211,1315075283132653572),(212,1315079681447600132),(213,69827377619015),(214,1148540514888941654),(216,92919001415825),(223,810742502202318980),(225,9298118379386046562428),(226,468430992672415785),(228,9298226487217513013370),(229,1819524075560017952),(230,140201088401540),(232,17114554581),(239,1035923583082487942),(245,120960776315013),(246,1153061707239350462),(247,9408857406568056324258),(248,1035932379846680713),(249,311994441502579288907440308268),(250,120410818969748),(251,16644776003),(253,14295441544),(254,126457663250599),(255,1139510223473844372),(256,8117549295912521187534),(257,122060220809369),(258,1892404),(261,130857454854319),(262,10773281377453854785576),(263,2435235959247418310662),(265,26106183779),(266,572014334193680454),(267,4649056922773817245740),(269,8389304397),(270,1153042465383096465),(271,34088887328785),(272,3911137635074820415554),(273,12550807720),(274,138552828133500),(275,65894427121819315724419112),(276,9372081032904891400408),(277,102266259734690),(288,1135037412990681236),(289,1153061707776221399),(291,999920074428203156),(292,972894631259308211),(293,1148544913740783751),(296,16779010258),(297,9298149904035225960588),(298,68725651234869),(301,140754602909886),(303,140754468692184),(304,104465551466671),(306,7674620246167789863048),(307,140202431152343),(311,1148540514217558056),(313,515039882055017206764123775016),(314,544979540074897433),(316,544961945942655001),(320,549493036447866899),(324,136346421501969),(328,6198664521646495924264),(332,9445881502405955821775),(334,1148517422460141730),(335,14429888659),(339,8389484597),(340,57180846399558),(347,9335178530960543686844),(348,7895895594564756512854),(349,138546787311701),(350,56630687997974),(351,8120885333),(352,66526292647977),(353,12349513876),(355,684626315177173030),(356,140754468831420),(357,8191345279406747820165),(358,995408780702531718),(359,558512881428783188),(371,1121480425693945896),(372,544996034964226096),(376,1144031967324389497),(377,727940178934488086356751859717),(378,8043744303019680432249),(379,138550613057660),(380,14295695541),(381,7895963125465462652936),(382,1116997172468170904),(383,69827377479733),(384,860284847150874779),(385,104465953792135),(386,995412629463040040),(387,68727664451629),(388,9372062951427111821353),(397,69827377635407),(398,105015374389413),(399,314474552821464660763698806844),(400,139100905914530),(402,140204712902818),(405,140201625632913),(409,1035945576267456614),(410,66527634972742),(411,140200551743650),(412,8523395679932774629508),(414,468430990793498671),(416,1148555359436914863),(421,170158797597617918186886011465999340421166),(426,12148088980),(427,32039855016569794759639046),(428,1044962122311327879),(429,32039670540121858879045636),(430,16913375373),(431,572025875709927444),(432,896305396087570564),(433,65289779514856343071768721),(434,9798992004),(438,1459212463857246212),(442,116561924366468),(451,4058752127208035393543),(452,807168341448901064183173906457),(457,126458200178887),(458,954862636805177428),(459,126457663250566),(460,14295793817),(462,138550612819992),(470,32040297616812779986280454),(473,309521885379608565241174507566),(474,815235105438089240),(475,120960776265873),(478,15053020595190753755202),(480,923326993851793540),(482,127558852477103),(483,77077212210552893074104390),(484,391859900382388246),(485,69825901084731),(486,986377388634980484),(487,4686017986905543950381),(488,4575269962973801226306),(490,14698610903),(491,16980582569),(496,1139537163924217958),(498,140202162643134),(499,2150158270771006118239077379776518),(500,77078245444445487419154622),(501,20771662155538044358540889757403488302),(502,653098920910577745),(503,127008023109785),(504,46733204037657),(505,139654017433791),(506,5704802357),(509,127006345199751),(511,17114554558),(514,38387453479846891496267846),(516,29138736037893),(517,12349489215),(518,8523538511),(519,1153061707843231934),(520,628943061382923777836328272007),(522,932341889620869256),(523,120411020501140),(525,9408979025201693687970),(526,999920078052499601),(527,1810638),(541,163426221028544491710826356742),(547,1507491),(548,8117508758017712226437),(555,77379443800554091546222617),(556,1044903837657636884),(558,314473948358577372546760015938),(559,936832844864520327),(561,76170886942897517291208872),(565,59380607877137),(566,12617949353),(571,119860593467525),(572,14430150708),(573,105016045478050),(574,120960776265918),(581,314474553006017673191443873838),(587,9408979025201559421014),(593,1148544363716632766),(594,52232909922324),(596,2576128482901322135574310887170052),(597,1153061707105108113),(598,12839496884085181808716),(599,1794190),(600,14497259667),(601,123615100264526885496700934),(608,68723033874473),(609,21104029996755581210448554417069604908),(612,140752186966229),(613,17114800296),(614,140751985549457),(621,572025879132741702),(623,1139528917520515253),(630,16711360648),(632,1035937327514755217),(640,14161526950),(646,7896161319035788394536),(649,959359089606967336),(651,14295408692),(660,1335320),(663,1787965337627672585),(664,1761493),(665,140204712878296),(666,68723637919785),(667,11275468849),(674,9335043388884110295188),(680,118761551667348),(693,77682671217543332177780776),(699,349851484049792451170572963956912953983128),(701,117107988602941),(704,572014334193680422),(707,138552760303702),(708,9335034404227326812244),(709,10773344424549230477316),(710,468430992672546863),(711,14094074003),(712,999917328065347750),(716,1787975236655292420),(717,4575283464424686731308),(722,136899130794045),(732,69825901379671),(735,69825901289534),(737,122060220833990),(738,1139528915372613766),(739,131407076245678),(740,139654017433774),(743,11953981098307762044977),(747,16711852084),(751,67625804152854),(765,136354274590840),(769,9445881505704557863119),(771,17181909145),(773,8486331028605800316968),(779,69825297096763),(780,10268876852),(781,9445872495206566863053),(784,29139474259987),(787,76473782453511248071335969),(788,68725651185684),(790,16711663668),(797,118760477499525),(798,9187451424093672472711),(800,140202162200723),(801,1135033558257049705),(802,122060287754385),(807,15053034108739421585474),(809,76473265944723366846775390),(814,124257968726189),(817,8191322758102626467848),(819,8559852246888528388117),(821,65289927214886079861416034),(830,1751936540138848260),(832,1144045712428220561),(834,1787965337157812228),(835,122057469034658),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,17181663440),(843,97867675435056),(844,3252501),(846,69825095983126),(847,17114325164),(848,9408965499551484608553),(849,69825968529475),(850,463922444504342535),(851,262470492037476332793191841836),(852,981901829976760383),(853,999912379725963408),(854,32989308690452),(855,25994340362177373765050388),(858,3318049),(859,51682885181459),(861,3219749),(862,3252517),(863,981897982156013608),(866,1148519064076197908),(868,3252519),(870,140204444451032),(872,1769972931565568044),(873,743160462191173657),(874,1783483730447679532),(875,122609976647877),(876,1819512527466643500),(877,1842030525603495980),(878,14352044320389790793794),(879,14499618272979467206722),(880,828753599425126503),(881,122058542555271),(882,77380403040316905036644437),(883,97867675435049),(884,50583239294995),(887,3318085),(889,3318087),(890,14942340130748496445506),(891,1116971880478351369),(892,14610298737421724516418),(894,936828446482432135),(897,140752254066896),(899,990910679707410577),(900,3318109),(901,1071983718196265132),(903,105015844151461),(905,7010564445921127768089),(906,8214690354359640390107274043138069),(907,113263389139078),(908,756685010740740136),(909,302088200514816231442559287346),(910,1134987379439861884),(911,9371990951566763212966),(915,963850593599782998),(916,14647097636781151133702),(917,16711868629),(918,684627416702812184),(920,1148557008704282786),(922,34087612129297),(923,4563738641),(932,391835709247488007),(936,13429720619805472890917),(937,1144034166146474110),(940,756683904383131668),(941,12819202210),(946,572014334193483838),(950,126455112474729),(952,68725852823612),(955,2150098844208105591415719610859524),(956,120957890240660),(957,2150098844208105591415721020260358),(958,140204713033950),(960,31434026881047496004640776),(962,140754468692149),(964,16980582613),(966,990910129817403588),(968,1117012568382251128),(970,1148557007966101666),(972,29140346839060),(973,139100368830604),(976,1117012568181407864),(981,57180980633648),(986,9335034403677772824780),(991,17114808569),(996,98410317651988),(1001,1035947775090065607),(1002,136354408792184),(1003,117661570228367),(1006,1116972980930379896),(1008,2150168177918503742550628370685956),(1014,2089213),(1020,16039870481),(1025,124807321944230),(1030,17114800341),(1034,57180980633668),(1038,56631157776466),(1040,12752191669),(1041,69827377741886),(1042,140752254075095),(1043,1017934475219542164),(1044,69825297276990),(1046,382838957635182617),(1047,11953958580309222031364),(1048,56631157776406),(1051,69827176489022),(1053,1153061708313116883),(1055,215506493833232),(1056,1130524467246309524),(1057,141301808349326),(1059,14899962046),(1061,936845489248239751),(1063,32040039506532928642973762),(1064,977373488384475176),(1065,37480611536681379645997122),(1066,17114267814),(1067,17114267826),(1068,16711868626),(1069,8043735294171023548500),(1070,139103120875733),(1071,1148557009912430780),(1073,17114833084),(1077,9445881522749135618168),(1078,56630687506451),(1079,140202229817554),(1080,3252503),(1081,84122639433780),(1084,140754468667607),(1085,563017031013433421),(1088,1035949974583173183),(1089,14161477798),(1092,382843355748802580),(1094,69825901346878),(1095,140754468946101),(1099,121504424476732),(1100,69827377725500),(1101,1135034664614502596),(1102,127558517137613),(1105,69827377725493),(1108,558512880086581315),(1109,77380403040316905037136024),(1112,9408884439714182652111),(1114,262470492258846274375257702404),(1115,1135034664614461636),(1116,1139514621721690274),(1117,29140078297108),(1118,1044942874078519316),(1119,68727664902197),(1121,101167217803412),(1122,77078356178960822256238754),(1124,16980336855),(1125,1139538264241840292),(1126,626464158473250091408106291333),(1127,7342632901535245418628),(1128,37782953658532082238308398),(1129,544757998046166471821327204422),(1130,137454121795771),(1131,124259512541371),(1132,1918569481602930360324),(1133,69827377856604),(1135,4026867744),(1136,117661570228358),(1137,68723033899040),(1139,2751774745),(1140,8389607469),(1141,26391030841369),(1142,4058752127208035762198),(1145,103366442524836),(1146,2535571091334512887541831674511366),(1148,68722496970784),(1149,136901345706132),(1150,140203303690415),(1151,563000536660877337),(1152,54407860551667615931891737),(1154,103915996954786),(1155,68725651431484),(1156,50583239565331),(1157,9482761497347014484178),(1158,1044959372122628260),(1159,382843355278901268),(1160,382843355278901273),(1161,756695457309204614),(1162,4161011729),(1163,59380607877161),(1164,382835108740366361),(1165,990895282383364229),(1167,1139548159443697837),(1168,92368640614409),(1170,1139538264241578148),(1172,69825297104947),(1173,13691838654),(1175,2576175536713622981926657091674158),(1176,131406136795343),(1178,1044959372659425413),(1179,68723033841696),(1180,140204511707358),(1182,4026736657),(1183,936845491127328910),(1184,563000534983155732),(1185,12752191539),(1186,68726725247029),(1188,1035949972837957799),(1189,1745043),(1191,9445732879214299815996),(1193,936832844864536709),(1196,113260906021007),(1197,14899372174),(1198,32988100501521),(1203,990910679707410631),(1204,468400752277372953),(1205,66527701630993),(1206,57179302404104),(1208,69827176489054),(1209,127558852591782),(1211,990895283725566097),(1213,120411020517574),(1215,140754603163838),(1216,9445881505701738938530),(1220,314470321470415540720478142508),(1223,972878685790216327),(1225,69827377872990),(1226,140751985631440),(1227,140752388317400),(1229,17614197983535865760865219207527497748),(1230,118759605084293),(1232,57179168186376),(1233,2535563671855448907461402672087084),(1234,1071953480082833553),(1235,66498742345049960996716628),(1236,139105000169660),(1239,1819524076835520565),(1241,1035945576267300947),(1242,57177356402705),(1243,69827377815646),(1245,140202229817542),(1246,572025879132758064),(1248,127005942497415),(1249,56630687973398),(1250,495453140528324646),(1251,122057334734993),(1252,131403989008559),(1253,238718270792957957),(1254,69825900970001),(1255,12349390911),(1256,12348547111),(1257,572023680378134576),(1258,77078245372373042792824880),(1259,7315234848),(1260,14899675311),(1261,8043753310768959439053),(1262,990895283188695173),(1263,1139531664621265005),(1264,792725353370058887),(1265,441403896880578610),(1266,127558852427951),(1269,69827377872958),(1270,138004548583588),(1271,463918594938707993),(1272,9335178522162974072994),(1274,1130522268155240510),(1276,33551491928950896100589612),(1277,2150190453584585897409895756611588),(1278,1153061709319749822),(1280,14905541226990418739244),(1283,7181500464),(1284,950360688592978068),(1285,124804368728071),(1286,3173137230899041058820),(1287,50583642480660),(1288,14429872281),(1289,118209849270335),(1292,15436669071),(1295,1040450275608535175),(1297,7181500496),(1299,16912310332),(1300,15436415081),(1301,8389484636),(1302,118761685901510),(1304,69827176046639),(1305,140204712976591),(1306,103366241058964),(1307,6789217068524472270909),(1308,17114833118),(1309,122060555886739),(1311,38085074455495893286748226),(1313,8389361723),(1315,382828510462550021),(1318,8523595835),(1320,69827377455136),(1321,108312969494662),(1322,22542136057876),(1325,127006345150599),(1327,105011884277854),(1328,69826370846779),(1329,12752142375),(1330,9371513495230343659596),(1331,68725651497020),(1332,67623992074276),(1334,69822142816288),(1335,981902380337037398),(1336,1148548762098712766),(1337,50583642480708),(1338,122060489285830),(1343,12349489191),(1344,224857241894961),(1347,14832746659),(1348,140204713033943),(1350,131407076245695),(1353,990904630581035153),(1354,936845491261546636),(1359,8120721449),(1360,9150566960191495512184),(1365,12752191527),(1366,120406859186310),(1369,140752254075087),(1371,14430126233),(1372,122056126636167),(1374,19663732835),(1376,972895729361166471),(1379,6913015887),(1381,69825901346903),(1383,756688860038086696),(1384,56631157776469),(1386,959367887847833733),(1387,118761685950662),(1388,815243901531111464),(1391,69825297277007),(1392,1044959372592316565),(1394,122060287942864),(1395,57179168251921),(1397,222653319413776),(1398,122058542735495),(1400,57179302469649),(1401,12349513901),(1407,131406539243695),(1408,14026743875),(1409,1783483730447704105),(1410,4649079464411789738028),(1411,14430027929),(1412,792729751416569992),(1414,391850002898657289),(1416,981901280825409620),(1417,120960776274015),(1422,140204713017564),(1425,112710277824657),(1426,13893091503),(1427,139654017433777),(1428,140754603065534),(1429,16980025497),(1430,140754468323490),(1432,118761685926095),(1433,136904097587413),(1437,51133398310982),(1439,68725584339004),(1443,999917878962151559),(1445,6308945987),(1446,9445881521098660233422),(1447,101165338525717),(1448,1139529467276443801),(1450,138003609223383),(1451,1130524467044843668),(1453,69827377815614),(1454,140754602918096),(1456,118761685901447),(1458,468400752277372935),(1459,118761551708308),(1460,6979870728),(1461,1153061706366836926),(1462,8707908162161353261224),(1463,139105000063164),(1464,990904630581084305),(1466,7382827025),(1467,138554371571901),(1470,60480119504937),(1473,9445881522748464136354),(1475,752158315597078536),(1476,140204713017557),(1478,12349390995),(1480,17114218662),(1482,563017030610559046),(1486,382835108136296470),(1488,140202162667718),(1489,32947139713126520442175554),(1490,119860794368133),(1491,69826371084375),(1493,1040455773099253903),(1494,122060220711065),(1497,16040902799),(1498,57179973738535),(1499,139102651064516),(1500,136903694426260),(1501,16711360660),(1503,6788897272265643180095),(1504,68727664771117),(1507,2576128491667288936085707345477676),(1509,140202162569369),(1513,138003609215174),(1514,7822306793146197016708),(1517,140204444549304),(1519,59380607868976),(1521,9408965508355497230498),(1524,12147957908),(1526,1022438075987951764),(1528,69826236973103),(1529,1116976830227726456),(1530,69827176136751),(1531,12876304794493026664514),(1533,468430992672342023),(1534,15973802153),(1536,69827176153135),(1537,32038674249289998237229062),(1539,2515291170608515828862765410680876),(1540,122060287959187),(1541,1153060608667254963),(1542,130306893258900),(1545,32039965719555534293139522),(1548,572024230133956687),(1551,1315111018065862660),(1553,9445881522747390787746),(1556,11953958580309893677126),(1557,130307027828941),(1558,136354877866089),(1559,8117526774614708363397),(1561,1071983720074371111),(1562,16912310325),(1566,1071984270166999175),(1567,8389492795),(1568,1135006623040782460),(1569,68726724984891),(1571,1040453574143393927),(1575,9298203972522206658692),(1576,9335043388883439091857),(1577,495453140528324659),(1579,68723637919792),(1580,116561924366485),(1583,1787996129121157170),(1587,140752388268240),(1588,4161241129),(1589,15089733919008555704326),(1591,17593863929873),(1593,999917878961963174),(1598,4161241133),(1599,1157563659344142551),(1600,12349513894),(1602,1148554259388268664),(1603,3837161484502867968005),(1605,1319612968828518444),(1606,68726725238869),(1607,68726724927508),(1608,60480119504941),(1610,17181958394),(1612,2150158270771006118243477641109550),(1613,98410317652004),(1614,999917328065298598),(1616,8560307171476540031056),(1617,69827377856572),(1618,116004651442196),(1620,828732157404700766),(1621,495453140528382039),(1622,382843355748802585),(1623,68723436593188),(1627,14430150864),(1628,68725584339012),(1630,8523726907),(1633,572025879468318782),(1634,3837206520499544596488),(1635,468400752277233669),(1636,68726725271643),(1637,9334863232799689334808),(1638,15089828501747556081668),(1641,12752167081),(1644,5192910943293129417261690531577881),(1645,2150158273491163044391430960373764),(1646,29140078370836),(1647,1035911485299957784),(1648,4021858607171692167176),(1650,8523669521),(1651,14647106646730057334788),(1652,1116971880478416921),(1653,69825297104943),(1654,1116977928732704888),(1655,9408915964910768808070),(1656,891803995416363143),(1657,3984965138266129244168),(1658,1148555359369806014),(1659,119688268305299409180672066),(1660,17114644664),(1661,3136216737647807332357),(1662,108099036849946628),(1663,11946811558),(1666,74959046177398833338679416),(1667,69825901322327),(1670,468422194566078471),(1671,122105418752059091603234853),(1673,1144040757646008425),(1674,4026900512),(1677,495453140528185395),(1678,9445881522748531531966),(1680,837764099563708551),(1681,495453137709432877),(1682,15503655084),(1685,391835709717291015),(1686,127558852419759),(1689,55616934111874615582466084),(1691,139104060399804),(1692,140204511641822),(1695,136903694426248),(1696,1677885457),(1699,572016533216559145),(1703,8707854109071898083473),(1705,114906347929641),(1706,15503605935),(1707,7674705807413884321928),(1708,8781695141208057888974),(1709,9445723818137431564329),(1712,16845881510),(1716,1153043565163176081),(1723,119861063303365),(1724,828696970079412244),(1725,13893091473),(1729,314468809722737113037111746581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e222dc23713a5 0x3c41a282b30052 0x29a2014c6850876 0x275c1a988bf045e) (w 0x11ec068422f8626 0x5e401080a102e2 0xedc28e84f302f6 0x4bc2df87e882f3)) (q (w 0x2324159c7e702f7 0xedc0bc842d1622 0x13643f9832d0efe 0x1f9c152817a8877) (w 0x21cc24d417b8fe6 0x5ec003832702de 0x232434886750cf2 0x5ee26c832d02a6))) (q (q (w 0x17418085a30aed 0x21cc0ba86fd01a2 0xc9c3cd81710176 0x2843bf84d9000e) (w 0x47a180c5110cf2 0x3341318c51006e 0x98e0a7817501a2 0x2c441c682710841)) (q (w 0x56c050836518a2 0x5d40a782630136 0x27c4e3415b8efe 0x11ec54a41758efe) (w 0x56c0ba81710642 0x146426c877f0936 0x56e33c82a50a22 0xcb40ad848f0565)))) (q (q (q (w 0x56e33a87f3054a 0x31444d38083012d 0xc9c26c877f021a 0x542084083816a) (w 0x2d4041849b0b8a 0x56c00383011622 0x19d433c85190a22 0x148405681850107)) (q (w 0x13e446485890b8a 0x10b442d409789b2 0x4c22f849a821b 0x2b2c01087e90142) (w 0x4343f384e309fa 0x1484041884282b7 0x1fcc26c810d02b6 0x1c04b832710c6))) (q (q (w 0x14640bd4097815a 0x13cc0a987850306 0x25e00380ad012e 0x25c0bac0bb134d) (w 0x25e26c8007064e 0x13fc0adc15b0fe5 0x136442186910a42 0x13e40c24263815a)) (q (w 0x56a131c0ad04c6 0x20c29084ff09f2 0x56e26c826302f6 0x2b40ad84af0219) (w 0xdc05980ca82b7 0x26a404d84490642 0x5640ab87ef06ca 0x143c08687170c3e))))) (q (q (q (q (w 0x1dfc21685190856 0x602065c15b09b2 0x55e065815302f6 0x2d41908b710041) (w 0x820acc1830166 0x2d4628822b119a 0xd940c2809b0166 0x20c0ac8151029e)) (q (w 0x14840ad877f02ae 0x1fa2041c0cb09b2 0x1fcc3f3812f1596 0x20c27184ff09f2) (w 0x4ba041c097054a 0x1f9c56587e9002a 0x138c27f84f90fe6 0x2b44f88182802b))) (q (q (w 0x1dfc003832702ea 0x147408681530c3e 0x25e00a84d90106 0x25c152843b0c89) (w 0x20c00a851f0cea 0x109c1d4401589b2 0xc8c0034083833a 0x32e0db8006812f)) (q (w 0x1a0abc821000d 0xb14003415985be 0x47e152811e82b7 0x1a08bc117000d) (w 0x47400341098212 0x5d616d8006823b 0x1a0bdc2dd000d 0x6cc00341838536)))) (q (q (q (w 0x6ce0dc8006833b 0xbb20dbc1bd000d 0xa940df41b9854a 0x6fe1938006837b) (w 0x2402131c8f3000d 0xb0c0034271854a 0xace48280068537 0x1a161c8fb000d)) (q (w 0xa7c00342c59172 0xb6e51a8006853f 0x1a16ec88f000d 0x2bcc00342df95b2) (w 0xc061aa800685db 0x1a191c8c3000d 0x334c0034327985e 0x1086595800686ab))) (q (q (w 0x1a21dcc41000d 0xa7400343b5876a 0x11b62368006853b 0x3a23dc2a516d9) (w 0xa94097400f854a 0x15de1528cca825f 0xa2c4ca37000d 0xa941294003854a)) (q (w 0x36152800c84a7 0x1a0ffc1ff000d 0x2ec0034115822a 0x168e56a80068177) (w 0x1a120c2a50481 0x320400345c58f36 0xbde17b80068c93 0x1a26fc4df000d)))))) (q (q (q (q (q (w 0x404003464d9412 0xe761ce80068203 0x1a17cc2f9000d 0x70c003465b97d2) (w 0xe561ca80068387 0x1a152c2a508c5 0x179c48c40078236 0x4c3f4411b88a6)) (q (w 0x123c13344638fde 0x208c203884e8cbf 0xad2330c60f0caa 0xa22332c0f719f6) (w 0x1a0e2b7867f8bf2 0x1a6e0f38c33074d 0x183c6468c1907d5 0x1b0e0d082b487d7))) (q (q (w 0x15e40cf82790f49 0xdbc295801f0a7e 0x26dc2c985cd0fea 0x1b1e5378ca31326) (w 0x3262365c0f11395 0x175466482ef1462 0x264c4f58ca31832 0x1c9a367c60f10f6)) (q (w 0x17c424246eb931e 0x141e1c585071162 0x118e23180a90fe9 0x1bb615989770539) (w 0xf0237dc9c90b8d 0x6043d080ad029e 0xcfc251832b030a 0x10f410046ff8036)))) (q (q (q (w 0x12540a24201890e 0x165c6458c1e8e23 0x1c860bd81568e2f 0x226465187711745) (w 0x1cbe0a783648e4b 0xaea39dc5870fe1 0x284417e42bb8152 0xf546bb473f85b2)) (q (w 0x10f42438bb71662 0x1dce22182508eaf 0x180a32ec65d127d 0x1c34274460389ee) (w 0x144424244e98dbe 0x68467044818902 0x42c07f83c08dbf 0x1dd601b8bba8783))) (q (q (w 0xc2c18a82c90ff9 0x13b63ba84ec8593 0xb4c16b82a30dd5 0x1ffc1728b5b065a) (w 0x181c33c86770ffa 0x13b424c80130fea 0xc2c42f44ed8ff6 0xdcc193460791be)) (q (w 0x186630c865a864f 0x68c2f281c50eed 0x71615a82b10342 0x5e220843f002d) (w 0x10fe2968b7705b5 0xdcc08c852b104d 0x17c343836503be 0x1dbc17e818504d6))))) (q (q (q (q (w 0x252c26984ff067e 0x11f46bb42fd8252 0xbf43aa88510732 0x112c19f84d303a2) (w 0x1ea415f8c1285fb 0x18d465183df0f3e 0x14b64c985b50c1e 0x2aa148c2bb0521)) (q (w 0x8ac127892f0da2 0x136c269816f02a2 0x1dbc3d4837d0ad2 0x6cc18b830f0f3e) (w 0xc54185857b05b6 0x1e7c3d487250522 0xafc3d1899309ce 0x1db42a640ab8522))) (q (q (w 0x10e429683171806 0xdf4352846f0bc6 0xcc419780ab0ca2 0x2ae14885430f52) (w 0x1db439284db125d 0xdf427385b7057e 0x150c055882313d6 0x2ae148879f0f52)) (q (w 0x2d9a237c3150409 0xeda296c43d090e 0xd9c573454d89a6 0x1d5449e857b08ce) (w 0x19c0a145e38522 0x43c1cc83671342 0x153439c84d30bc6 0x15362b785310f4a)))) (q (q (q (w 0x119c1f1801708c1 0x178e182810f07c7 0x8400b890b0991 0x3a46a08739085a) (w 0x17e42f1875507c6 0x1e942a683050146 0x1143d343e38a62 0xa4c572817914b6)) (q (w 0x144c6a082b10e72 0x1dbc074857b0a2e 0x1e94148854d060a 0x19ea022c3e30a62) (w 0x3ee572852501f6 0x28c2fc804508ce 0x14c43d2854d060a 0x3ec1cc404587c6))) (q (q (w 0x28c2fc80450eaa 0x14c43d2854d060a 0x17e417e404587c6 0x5e623787a681f7) (w 0x6e41bf89430051 0x81426186d5065a 0xf7c35b8a4d1046 0x2fd444c8ca30e4a)) (q (w 0x2ac47487a702f2 0x1ea43d8860f081a 0xa442fc844b0f3e 0x14c43d284950eaa) (w 0x56a014c0fb008a 0x6cc0ad40458196 0x32e0bd82f88157 0x1eb207dc4dd1525))))))) (q (q (q (q (q (q (w 0x89a0bcc0291666 0x10f40bc84f509de 0x5e601487ad0912 0x341c27383310765) (w 0x1e7c4b88cbd0caa 0x16a430781790f4a 0xa43d680130f4e 0x89c2bd85a4844f)) (q (w 0xa4601487ad044f 0x1eb4148880d0f61 0x134428f42918052 0x124c14880990cf2) (w 0x9ba148c0290f5a 0x1ec430e8673031e 0x1eb400987a71596 0x1e9414884e30052))) (q (q (w 0x89c3d7417982f2 0x1ec401487ad02f2 0x60a014c29109fe 0x15c16c8c03079e) (w 0x70412b85e1065a 0x29344b88659042a 0x16a43d485630b02 0x1eb4246866a82f3)) (q (w 0xcb44b885dd02f2 0x5e63d285a90cb2 0xa0c15782370ba9 0xaec0bc42158626) (w 0x300a0bcc0290f46 0x26dc0bc422780ae 0x5520bcc5431452 0x556014876f0f2a)))) (q (q (q (w 0x146c14c8b551699 0x1482137c4f7091a 0x2d342f5857f113a 0x150c1df826f09ee) (w 0x10ac03d87388523 0xa6627b85210846 0xa643aa848f0a3d 0xa4412186bf09ee)) (q (w 0x1c1c35f42438a86 0x21ba148c48f04ce 0x14742bf889d0be2 0x1ea14cc4f7091e) (w 0x107439c851d0846 0x25ac01680c485f3 0x1ce43ac89210852 0x31617c8754805b))) (q (q (w 0x299a03dc42900f5 0x1c6217cc6a71346 0xd341b8832d0dc6 0x164c2e8829f07ee) (w 0xa43d18c43105a 0xddc5e942fd8142 0xd34196833d0ce2 0x150c127827d0b8e)) (q (w 0x1ea417e82f8860b 0xa43d183d30f3e 0xcdc30689d485fb 0x8b447485970506) (w 0xefc18282fc86ff 0x1dbc2a1876d06fe 0x5cc13980ba85fb 0xbf4139c30b062a))))) (q (q (q (q (w 0x1ce405084f7084a 0x19dc3d687af00f6 0xbf60bc87b102aa 0x19c33885ed0cc5) (w 0xcb406880d51766 0xece1a9834f04ee 0xfdc17c85931885 0xea41d3836706f6)) (q (w 0xb7c37643cf87a6 0x33437e87770166 0x19c03a806f0262 0xecc1bf8305079e) (w 0x1ce405082fd04e6 0x1d54062851900f6 0x1dbc3d483bf0532 0x1e8c3d784f70f3e))) (q (q (w 0x19dc3d6876d0052 0x5e43d881550486 0xcb453840c58a86 0x8ec11f834d0a76) (w 0x3541328bb304ee 0x90421f4273819a 0xec01b853d0a82 0x120201dc0911226)) (q (w 0x4402e8c4f0be2 0x1c3c1f4403b8076 0x152406985a70446 0x12042a183771432) (w 0x15042f585f10a4e 0x88e020835d116e 0x14742bf803b04e6 0x24f439c812909ee)))) (q (q (q (w 0x19dc3d6876d0052 0x9ce2a181550486 0x146421582670d7d 0x24f439c827304cf) (w 0x1db411142738486 0x15fc13387ad0052 0x1502111c6770a86 0x5cc11d823f18b2)) (q (w 0xec11180d504ca 0x13dc133851d0afe 0x150c12186770052 0x554139830b0252) (w 0x1a542d686888077 0x14dc3d4802d16ea 0xec016c7390312 0x1ebc1398317061e))) (q (q (w 0x90c33b87ad0eda 0x28b201dc54302aa 0x147432f842f0fa6 0xec3aa848f0522) (w 0x1ec427b8543018a 0x3d46a040c582f2 0x3d422c8cac82f3 0xb9c3d64223862a)) (q (w 0x8fe01487a3057e 0x1e8c0628ad10f49 0x188c3b940c58052 0x6e407a86c48487) (w 0x5543d78205062a 0x4c01487a30eaa 0x99e41682f884cb 0x185c3178a0f0915)))))) (q (q (q (q (q (w 0x16c42d783eb04ce 0x3d44c9821b06be 0xd14297813884cf 0x18542f48657052e) (w 0x1142139c0f5086a 0x9cc35384bf15be 0x1c2407a86d5031a 0x9ce52683131402)) (q (w 0xe22148c33119d5 0x9cc1d58369084e 0x141898a010de6 0x24a2139c291149a) (w 0x9cc15882930816 0x81407a82670372 0x1e8c3aa879f0f52 0x1e9c00987ad0052))) (q (q (w 0x66e0cd8ca284cf 0x29413282670f61 0x99e06287a70026 0x1afc10e8c7f0839) (w 0x1c1c315801307aa 0x14341338273891e 0x1e9c00987ad014a 0x1cfa14cc029018a)) (q (w 0x315c19684f90d56 0xa6429b820507de 0x1eb4052850d04ce 0xa406287a70026) (w 0x18342d7871a8533 0x31f217ec6470ca6 0x16bc17e86a70616 0xa4432c89291052)))) (q (q (q (w 0x14742aa889c8523 0x4c19684f90e7e 0xf541f786bf0a56 0x185414842fd891e) (w 0xbf458342918cae 0x29341e9859d0522 0xfbc3d883d50d7e 0x1e7c3d48155091e)) (q (w 0x143413382990f5e 0x1e9c00987ad014a 0xfaa062c029018a 0x99e26d86cf0b62) (w 0x167411588d70d7d 0xa46295876f0b3e 0x101c14cc4250ba5 0x323410d826709d2))) (q (q (w 0x81410582910f5e 0x3143cf87a9014a 0xa43d1801308d2 0x14ac2ac838b06ee) (w 0x24443aa420b8b26 0x294c1028c09091e 0x14e429d8367033e 0x1e8c06284e30416)) (q (w 0x82e2958c3d0052 0x14ea133c2230ea9 0xce40858241001a 0x1dbc3d88265091e) (w 0x18ac29580c509c6 0x172410c82a4801b 0x123c28e8413113a 0x18ac006864b04ce))))) (q (q (q (q (w 0x1e8c29580c509c6 0x46a006c20b0052 0x14e429d8367033e 0x8842e9411b81ea) (w 0x3d4252811b0b26 0xa43d1879f0f52 0x174c2c9847a8443 0x14742e484230432)) (q (w 0x123c5ba87390e0e 0x55405282210eaa 0x314271800d0f5e 0x169c009852b08d2) (w 0x1472006c2050416 0x123c19c897b174a 0x314271876f04ca 0xe4456781448417))) (q (q (w 0x1ec4132820b091e 0x55413987ae8417 0x4c3d8820b0372 0x17b449c420b840a) (w 0x2dd43aa85a70406 0x814105873902f2 0x158406284e30f62 0x82e01487a3001a)) (q (w 0xd344fa86270f5d 0x1d54328848f05fe 0x5e42148b7502d2 0xa43d187390a6e) (w 0x123c165833882d3 0x120c2aa8c728443 0x1a24127829084cb 0xc4c18686b90332)))) (q (q (q (w 0xac400587af0616 0xa4c2f7802505fe 0xb5c16a8719065a 0xe441c58555171a) (w 0x1eba012c2050f52 0x76c19682ff015e 0x17b42fa888305a6 0x3d41328025090a)) (q (w 0x82c0b482210eaa 0x314102876f09c6 0xa43d1800d0ac2 0x1dbc0b482210372) (w 0x342b080c509c6 0x3610280130416 0x17642e982330da1 0x213c27584270e1a))) (q (q (w 0x1594234879f0f52 0x209c4e340258b52 0xe6c39c85490a4e 0x1594271876f0852) (w 0x29cc1b384a501d2 0xa43d180c5093e 0x5a600687a70b52 0x8cc2cd834305f1)) (q (w 0x19540b485d90ba6 0x1ea401283af094e 0x3142d485650f3e 0xa43d1800d0f4e) (w 0x8cc0278c02804b 0x1eac2a783a70ba6 0x1ea40128401084a 0x1e9c2d48565018a)))))))) (q (q (q (q (q (q (q (w 0xf2c3d34025801a 0x2ed40c8404f865e 0x213a0b3c5a902ce 0x59c1fe842702d2) (w 0x1594234879f0f52 0x3402780250f4e 0x15fc29c4025818a 0x5543d786310b26)) (q (w 0x342fc80250f62 0xff42bf8ca0809f 0x101c2a485270bf2 0x31440a83670802) (w 0x5a600687a70ad2 0x1ec4006867704dd 0x2a4c01d4191804a 0x2f045218569005a))) (q (q (w 0x1dc418580e9094e 0x86c274849f094a 0x1e7c3d4846902d2 0x1ec40aa87af018a) (w 0x1e9c0c887ad004a 0xb601487a3001a 0x1d5446c86411415 0x6dc2f480db005a)) (q (w 0x164c02785410a4e 0x3234333836706d6 0x127c25384a514e6 0x15fc10d84e9086a) (w 0x1ebc0c887ad02d2 0x3401287b102aa 0x1e8c3cf87a908d2 0x1e92006c0c50052)))) (q (q (q (w 0xa43d1800d057e 0x9426587ac804b 0x1e9417387a2805b 0xa400680250f5a) (w 0x1ce429b89cc8077 0x27c0648170809f 0xdd435f89c702a6 0xf41db80c7083a)) (q (w 0x31e014876f0a3e 0x644e3811f05d9 0x17fc01e860b0ad6 0x1e9c02780c70ede) (w 0xb43d8803b0026 0x138c01287ad0052 0x3240b6403b818a 0x271c0a9809f02e2))) (q (q (w 0x10b421583750d7e 0x13c01d85210086 0x1ec400987a70ede 0x3401287ad005a) (w 0x3606284e30052 0x12d444c83150cb5 0x123c5a38acf001a 0x1afc26c87af09ea)) (q (w 0x9600684d7098e 0xc541b381b70a81 0x165c46882f914e6 0x2dd44b585ad0b26) (w 0x1e7c3d487390a6e 0x86c00684b51486 0x15fc06b80290f46 0xfe426c87af0f4e))))) (q (q (q (q (w 0x13d45a386410e32 0x180c33b80a50f5a 0x3426b84c70d7e 0x1e9401287b1091e) (w 0x8fc3d283ef047e 0x3426b84c70d7e 0x1d541388204804b 0x1e8c25a84d90f5e)) (q (w 0x19a2016c00d0052 0x18d43d8860d0b82 0x1dbc18582b31132 0x6cc34f81248077) (w 0xb7c0258110807b 0xa43d187a901d2 0x13e2db89ea8087 0x1212052c1a50db2))) (q (q (w 0x3b408840c5888a 0x29406287190096 0xf43d8860f1782 0x1ea401d82db036e) (w 0xafc3d284f50f3e 0xb43d380431486 0xfe43aa82710f5a 0x1ebc26b84c70d7e)) (q (w 0x12d401487a309b2 0x1c62016c00d0a2a 0xec16d81b7053e 0x13d428a802d071a) (w 0x1eb402182bf0f4a 0xfe4012875504e2 0x1ebc26b84c70d7e 0x12d401487a309b2)))) (q (q (q (w 0x17045f1402d801a 0x226431a87b10c1a 0xb6c18582b3012e 0x1dbc6048719036e) (w 0x3425a875504e2 0xb45a380290f46 0xafc3d284f50086 0x131c35f83f90f5a)) (q (w 0x13643d7827109ae 0x943aa800d096a 0x1d6a016c0290f46 0x564316803b85da) (w 0x13643d782710ede 0x1e8c3aa800d096a 0x36012802d0052 0x131408883f90041))) (q (q (w 0x2d92012c4b509aa 0x13f46b440298aea 0x1e8400980dc805b 0x10e2ce8020807b) (w 0x62a052c0150e81 0xcdc68e40c78d66 0x24dc3b440c99706 0x3761028cde81b7)) (q (w 0x21ec65e8331178d 0x23a42d48b5b136e 0x8143b041118c1e 0x2406e8111024b) (w 0x10120aac76b0ec6 0x5a618d85b509ce 0x4120aac1550ed1 0x55623481550146)))))) (q (q (q (q (q (w 0x56a0c8c1d919fd 0x78c02f819f076a 0xb6427c81c1030a 0x20da0dbc183065a) (w 0x8143b08d4713be 0x6fc06e8287036e 0x2ff400640dd89b2 0x16a417f8124836f)) (q (w 0x1a9a092c32d13d6 0x17542e9827d084a 0x76e3b1800913f2 0xc2c105c46d0019) (w 0x290c22686ac8443 0x346c1574233861e 0x3dc39481a7070a 0xcfc3b5423f8d7a))) (q (q (w 0x27ec5fd4125824a 0xa5414b81a3038a 0x15b415882b50bca 0x13dc41d847e838b) (w 0x2a32132c677091a 0x4c24682651262 0x1fcc05487fe84cb 0x156c677855c84cf)) (q (w 0x2064565880484df 0x2a43a142718ff6 0x1d6c16942738e82 0x1e0c0c182630366) (w 0x32131c1bf02b2 0x167c064419d833a 0x1e0c24b8607028e 0x1fd2064c679001a)))) (q (q (q (w 0xb242c980131a8e 0xa1c06487ff11be 0x3261318679001a 0x51e10c8783138d) (w 0x302c06681f101a1 0x842ce80a1085a 0x2cc19d814709e6 0xb40098783165a)) (q (w 0x1d7c0c4874309b2 0x19e406485f909da 0x87401040c987ae 0x126c3a18ab304be) (w 0x51e06481290312 0x10a12fc42908d5 0x108c3a1802d0d22 0x164c2b7825f0bb6))) (q (q (w 0x1b42131c0c90ff6 0x62c35886bb041a 0x98c143828304fa 0x97c22581470fee) (w 0x3243fd85930ade 0x351c0c680c6828f 0x1ffc0d8800d050e 0x19d407a80e90e86)) (q (w 0x3243fd856f04be 0x31e22580f5020a 0x18542f482930bed 0x1f2c3fb844f07a2) (w 0x1c402b83a4841b 0x14ac106835b0052 0x19d43ff8d4707c2 0xa1c48b8bdf084e))))) (q (q (q (q (w 0x1fec2b787f70c56 0x6c400640718192 0x39406380710363 0x3d407b816f020a) (w 0x97c3a1844b01d2 0x164c31f86390ade 0x1c606487fb028e 0x189c21a8bdf10a5)) (q (w 0x222422a84530692 0x1f2c3fb862b00e2 0x51c2b786390b26 0x195a038c0c90ff6) (w 0x2f7c3538615094a 0xd241a2830d0626 0x298c17d40c797e2 0xe8419683e117fa))) (q (q (w 0x176c1a689d30b4e 0x15bc15882930baa 0x24a207bc0c90ff6 0x3dc1a382831336) (w 0xac42f082951832 0x1fdc3ff8bf1018e 0x3243fd856f0f96 0x164c0a3867506d2)) (q (w 0x3a40d840c780e2 0x2354495870a81ef 0xab42958c69065a 0xe841f085a703d2) (w 0xa1c48b8d470baa 0x39433a87ff01ee 0x3a407a810502de 0x16742cf8071018e)))) (q (q (q (w 0x18e42b7825f0e86 0x112c2c981470c7e 0x1f72038c0c90ff6 0x158c00240c78dc6) (w 0x2064689800481cb 0x21e043800c81ef 0x1c4201ec9db0079 0x15f40064105821e)) (q (w 0x6c6103800c828f 0x33b2103c2ef14c1 0xcc4600420d815a 0xa0e1ec859a84c7) (w 0xa462b2856f1009 0xcfc1aa894905b1 0xa96102818309fe 0x1d0c3a582bf0e81))) (q (q (w 0x5560aa875e855f 0xee223803b02ad 0x1a1a0abc0a10df9 0xed439682b3008a) (w 0x13e40c2805f04d6 0x4940c182d9053e 0x5643b381550a52 0x11615286190076)) (q (w 0x55402280dd0739 0x186415287670ed6 0xec0ba800d02b2 0x17ac2bf8924808b) (w 0x86405782050366 0x136401d815902ea 0x29bc2ce865281bb 0x16a427184f3057e))))))) (q (q (q (q (q (q (w 0x99c6bd89c7002a 0x1d6c26c82af032e 0x35842ce82b682ab 0x151459281d90042) (w 0x6fc0aa851703ea 0x1d6c52d80df09b2 0xfc39741558306 0x2ec2e282db02de)) (q (w 0x1a1a0cbc4d9037e 0x65c0aa84f90322 0x56415280dd0306 0x6c02281890076) (w 0x271c04f816c81bb 0x54c1e68aad022e 0x55627c829f098e 0xcec3ad80a7000d))) (q (q (w 0x65e10287448323 0x1c0bb826101a1 0x840508b230322 0x6c0c185210d22) (w 0x19ec269802d0a2e 0xec0ac82a501ba 0x54c2798ab8800f 0x10b4224802106ca)) (q (w 0x145c4a5802d000e 0xec0ac867b09a6 0x552003c2a501ba 0x13cc455817f015a) (w 0x126a0aac15902a6 0x8410e842d0e06 0x6c0ac841f02aa 0x271c11d82da82ab)))) (q (q (q (w 0x5940b1815f01a2 0x2d4016842b02fe 0x6c30c815509fa 0x56406e82a50cf6) (w 0x65a003c0070076 0x15c413a8b7d0a8e 0x264c1a2813a81a3 0x108c29084e31046)) (q (w 0x186420f82c701a2 0x15c406e874d0cf6 0xa943a78175001a 0x1140c480070e96) (w 0x236a068c03b02b2 0x253c25a83451986 0x65a09dc4230a42 0x13f409d8b7d0b52))) (q (q (w 0x1d3c3a6857101a2 0x37433d80070e96 0x5d40068159054a 0x1e02281890076) (w 0x3201dc9ed0c8d 0xaec45440458602 0x37615d82ce81a3 0xe52007c129001d)) (q (w 0x13dc0d6413b8a2e 0x39e33b80e682ab 0xb320afc3e108c5 0x5ec0804163950e) (w 0x5962c281f28203 0x1c5a0c8c3150b11 0x141425141978b06 0x6ce3078bf4835b))))) (q (q (q (q (w 0x173a0b4c38302d1 0x2e420841f38b2a 0x72631581c88173 0x3210ec2eb0019) (w 0x15e40064261851e 0xa96171800c851f 0x32146c28d0019 0x234006408f811e)) (q (w 0x22e045800c811b 0x32042c0850019 0x5d400642b785c2 0x73e0e7800c82eb) (w 0x320ebc1d70019 0x6bc00641d583aa 0x6d60da800c835f 0x320fcc1f90019))) (q (q (w 0x82400641d383a6 0x77e0f081de801b 0x24a0dec1e10379 0x7842bf409383c2) (w 0x2460f080908413 0x14f20dcc1e10371 0x7542ae41e1833a 0x14f412281bc8597)) (q (w 0x2e341b242458a72 0x312166c2b7011a 0x214045871d09f2 0x143c53a80c0859f) (w 0xb3c06a842d0856 0x98404f84f10906 0x8943cb84f9138e 0x5e43a685430896)))) (q (q (q (w 0xcfc1f286aa8183 0x22c06a42cf9722 0x2f404ec09d04c2 0x14641c88361030a) (w 0x11fc24284190372 0x25fc33881ef0406 0x17cc2fa82a30682 0x215416c843b1ac2)) (q (w 0xcfc32580130f2e 0x704473876885b7 0x2eb216fc2db03aa 0x80a170c6710aae) (w 0xb6c16f82e10bda 0x1ba434542db867e 0x13e43f340ed81da 0xb8e21e878c85bf))) (q (q (w 0x7341f98c9b00c5 0xb2c6ac88e10032 0x6d40ce8817062a 0x14f42b9859d033e) (w 0x15841df852b0a72 0x15bc267836f05c6 0x124c2b78c2d0926 0x1d2c37b896c85cf)) (q (w 0xbaa17dc79105d7 0x77a17ec80506fa 0xdbc6a74301815a 0x20ba182c42d099e) (w 0x4645ab43398de2 0x206427f89390dfe 0x20142ea8d470b4e 0xb9c1828593050e)))))) (q (q (q (q (q (w 0xc1624984cf06de 0xb9c18282fd0ff5 0xdbc17184950ece 0xbaa17ec493099e) (w 0xb9c1be87670142 0xb8c3fd8805092a 0xfdc24984cf06de 0x1d9c402837d05f6)) (q (w 0xdbc17187fb092a 0xf0c24982e7099e 0xa662d5829885d7 0x145c23281750c99) (w 0xbee30888bf033a 0x1be437884251851 0x1d4037852f0d1e 0xc2c28b8172860b))) (q (q (w 0xa646098637128a 0xbec3ed880b0896 0x2a5217dc493102e 0xd7417d4343851a) (w 0xf4c17585930b3a 0x124c17e880505ce 0x238a173c4cf06de 0x184067874b0516)) (q (w 0xefc16588e100ba 0x7ba067c28f0a56 0x34b40fc8b271106 0x205c0ea80cf1ab2) (w 0x14f42ce835d0b42 0xa3c00f889d03c2 0xb8c2958793077e 0x124c17383c3099e)))) (q (q (q (w 0x24dc40b40cf86de 0x33c1028767001e 0x133c1b782e30ff6 0x3e24982e7092a) (w 0x17403080cd19d1 0x16741ae82cb11c2 0xefc147801f113a 0x3492067c52b0786)) (q (w 0x10b405083f70b42 0x33c0dc81890e96 0xb8c24a8767001e 0xb9c24984cf06de) (w 0x33e01f81bc801f 0x3e173800f0409 0x7863fe8ca30ffd 0xd9201bc0370121))) (q (q (w 0x14fa048c1490606 0x177c1b381c917da 0x112c01c837d13de 0x1da4051875c8393) (w 0xc051815e83f3 0xbc158415f88d2 0x1b441888295195e 0x3fc1b2402f8d76)) (q (w 0xb9e1898c7c85c7 0x5240a28ac105c5 0x15409a42e3933a 0x142c167405580a2) (w 0x110431e8364859f 0x6d449a42eb8bea 0x2b5a17dc28f0a56 0x11c16142fd919e))))) (q (q (q (q (w 0x7541664047823a 0xb4c13481de823b 0x1602134c2a3171a 0xc7400642c38ace) (w 0x8aa006c2d705aa 0x51c30242cd839e 0x5446908364863b 0xd260c08185029e)) (q (w 0xbae23081eb05d5 0x8b40d0827f1a65 0xd566038d4684ff 0x1d921adc5a90ada) (w 0xc8a1aec5a9177e 0xc44356419d833a 0x32bc25983bc8647 0x174a1b0c8d10b2a))) (q (q (w 0x3432015c02b02ca 0xd8437c80010b32 0xa3c4b941658b2a 0x64446f436183aa) (w 0x5ee003817b0306 0x13a006c00d0361 0x1cc643404f8662 0x406080865a80e7)) (q (w 0x24320c8c0231845 0x842de822b035e 0x19b40f6866f0c4a 0x27b20f6c52b0036) (w 0xda62d081bb06e2 0x96e207825b0041 0xc021b7ca1902fd 0x1b2c3f043018166)))) (q (q (q (w 0xdc640e85e70872 0x9321bfc4fb0041 0x9360d7809f04c2 0xe0e2cf81af0a75) (w 0x21e043808d06c9 0x2360ba81d30c91 0x2b1c11f86bd0b15 0x8fe4fc86a70daa)) (q (w 0x3321c2ca810779 0xf82066c09b0116 0x12844f143898ad2 0xe5627b8a38871b) (w 0x19d4192818f02a9 0x37c403418f8c3a 0xe8c0288080864b 0x30fc11985d10752))) (q (q (w 0xa2c017823f0d26 0x24471822f04fa 0x86c18a8b3f0cca 0x20615b8cf880a3) (w 0xafc0c780c10ed1 0x201a060c0810036 0x8fa060c0c10fda 0xac42cb85e50b1a)) (q (w 0xc5459f8323191e 0xa641c08026831f 0xc1c2cb83c70c6e 0x1ac41c0806a804f) (w 0xc5411f802f041e 0x17941c088f480d7 0x8442c6833d03b6 0x63c077802700d6))))))))) (q (q (q (q (q (q (q (q (w 0x86c18a8b3f07ea 0x9f4017883e804f 0x9c62b82e70516 0xc543328051024a) (w 0x1ae456386dc804f 0x12e411b85e5034e 0x23fc64782b1056a 0x19941fa802701ea)) (q (w 0x1762013c315167e 0x1a24212827d0b66 0x8dc0d386b90dba 0x3d41f88c8f056a) (w 0x2cfc1fa87610436 0x13dc013402f862a 0xb9c13e823e804f 0x3d41f8818f18ae))) (q (q (w 0xbc013875f0436 0xa9c18a8665167e 0x2041fa82bf0182 0x187416e40278ade) (w 0x146112802f8cea 0x34c05080b10041 0x10ac010406b9096 0x1ae03580b1885a)) (q (w 0x6142f68a191741 0x2ea060c4f719ea 0x9e0138045011a 0x1d72022c33f0181) (w 0x6b408640818102 0xf1c31a84b50a3a 0x1fb43f884ff067e 0x4a449e849b0e82)))) (q (q (q (w 0xdf42b785f90102 0x1fc2040c7e90fce 0x204185831510c6 0x3060e089c48177) (w 0x88401380450101 0x9e01380450176 0x1161ff832b0041 0x85a040c59f0499)) (q (w 0x2ee19182b10296 0x34c05080b505e9 0x4045e540d381aa 0xab422840ef8036) (w 0xadc08e800c8203 0xa3c295835903aa 0x1a7c28081ee823b 0xa3c47e852b0706))) (q (q (w 0x146404e414b83aa 0xa8c0f7847f06ca 0x13dc0ea82d90bea 0x14ac147835911fa) (w 0x15bc0f68b750e66 0x47427b8769024a 0x156c2d385070296 0x63e29581d5051e)) (q (w 0x63c147822305b5 0x13dc013801b0296 0x123c15b8c72831f 0x25cc0a6826e835b) (w 0x9c0ea852b051e 0x814013414d831e 0x3520a6c14d031f 0x6420edc09f04c2))))) (q (q (q (q (w 0x33c20c8c4f70cea 0x75e1c881d7010a 0x52e013801b0295 0x320d6c4f70359) (w 0xa3c4b9826f00ba 0x6b4006c1d50a56 0x6b601381d5056e 0xa8c1b2810d0139)) (q (w 0xb640eb89c70486 0xc5449e8741067e 0x9c0ea801b09ee 0x52c3f881ad0eba) (w 0x126c32241ed829a 0xc5449e87410bf2 0x1fc40f6833f09fe 0x5340d6875d0296))) (q (q (w 0x138c3f0414b831e 0x35841808958829b 0xcfc06183e5030a 0xb6413681de8187) (w 0x14d20c7c0630ce2 0x13dc06141ad865a 0xb220f6c14b0187 0xcb42ea8c690b26)) (q (w 0xa1c3be89fd0b4e 0x9ac0ef41ef8cea 0x35840c28aed041f 0x52c19682119a72) (w 0x1fb4112853509fe 0x3820f6c14b03da 0x2312070c8550bea 0x142c49c85bb0046)))) (q (q (q (w 0x86e30e81ed0036 0xcfc110c2e105b1 0x13dc10185ed0bea 0x86c16d422f83da) (w 0x38210dc4f703da 0xcb4070c8570bde 0x13dc2fc81b90a6a 0x8bc0f6821b0296)) (q (w 0xc540dc86c48437 0x8ce2ce8b1c845f 0xb042b881ef02aa 0x8e519814b0046) (w 0x27b40aac5531271 0x67c1b382d9117a 0xac415a88890526 0x34a11bc33f062a))) (q (q (w 0x2dd421182af0572 0x34e2b885f916fa 0x17bc1b48a5b06c9 0x8f406985a71272) (w 0x168411b80e902e6 0x211c20f82f5014e 0x2eac3438181029e 0x89419f81850a56)) (q (w 0x13fc00d81ed0046 0x8e10d814b0582 0x8c6bd8683055d 0x52c10d833f0bf2) (w 0x27b40aa82d08047 0xd9c149819f117a 0xac415a8593065a 0xc546478c571112)))))) (q (q (q (q (q (w 0x3d427f81ef044a 0xa1c011875f0372 0x52c2fc85710582 0x56a011c21b03da) (w 0x2aa069c11713ba 0x17b40c74097812e 0x2ae27b886f1376 0x8c0a582050185)) (q (w 0x6a407686c0822f 0x79c0f1862f00da 0x85c12e82570baa 0x1441778287062e) (w 0xcb4390875f148e 0x15c432588df06a2 0x1c14387f70f96 0x45c011814b0582))) (q (q (w 0xe9c2018b7c8047 0x642028c07f084a 0x2aa036ca891262 0x1fc429a832d0442) (w 0x80c2f685f500da 0x13dc00d848f01de 0xd44196871280db 0xa1c10d8183000e)) (q (w 0x52c2b8806d0eba 0xc34582406d8046 0x2464ce80908157 0x1fc2015ccf30055) (w 0x83a076c0230fda 0x11dc1fb405f80be 0x2b428a85a106ca 0x19146bd8045021a)))) (q (q (q (w 0x1a0c3438741013e 0x8c036801b1756 0x6040a7818507fe 0x52c27f82110a56) (w 0xda40568364808b 0x2604336825b0e82 0x14ac5d580450d06 0x6040c2814f0422)) (q (w 0x14d4196801b09fe 0x52c076802300da 0x1b63068896808b 0x8c022817b01d9) (w 0x3be011875d0296 0x25c04f86fd0275 0x19c03c84230e82 0x97414e81e716fa))) (q (q (w 0xc3c10b824f04ae 0x1c46f8351062e 0x1fac00d864b050e 0x3bc0a580ed0ae2) (w 0x8e02280230306 0x1160008cc70ef5 0x130418b800711bd 0x14d4003835080f3)) (q (w 0x214045836481db 0x1260da80488117 0xa6a077cc130695 0x45e04681750386) (w 0x4ee03f878114a9 0x1212070c33f01c1 0x14c4011414b89e2 0x95c4fd83ac82ab))))) (q (q (q (q (w 0xd4466382ef046a 0xa1c46f896904f2 0x44a0bdca550aea 0x36400541138742) (w 0x14244e3400b8d0a 0x6464f081de831f 0x2a4c0cf80e9121d 0xd9c1ba84e11196)) (q (w 0x63c01041a9848a 0x6c2ce859f1192 0x2df45828534831f 0x209c067803a836b) (w 0x191c0b985eb0082 0x9ac50c85908083 0x2152067c33b030a 0xa84166417383aa))) (q (q (w 0x70e16982d7045a 0x26c04f83370691 0x17bc32341e38036 0x2be00d80ae83db) (w 0x33c20f7c89d0041 0x14ea042c08503a6 0x70c0d24203851e 0xb4a0d2c01b065a)) (q (w 0x6c3ad822b0542 0x83e08787608387 0x86e24882e505c5 0x13dc5aa82650cd9) (w 0xe3425f42218cee 0x51c1528608845b 0x2061948080846b 0x21e211bcd530a35)))) (q (q (q (w 0x9a211fc48d0cf2 0x1212126c0130032 0x271a127c15306de 0x6c22185030296) (w 0x26dc3d5884e8297 0x17f444e425b8ace 0x259c0fe87d318e6 0x21641ea84830be2)) (q (w 0x123428e851f0026 0x1fba0fec4b509f2 0x1fba12ec1fd0a62 0x8ec0c842658eae) (w 0x7b42f58ae105aa 0xca404f891f18a2 0x1d2c0c789c713b2 0x112c2a1820902f2))) (q (q (w 0x8ec5ea41918036 0x249429c874b0376 0xdc19685550e6a 0x270416982d50902) (w 0x2cb40f680410bda 0x2764194859f123e 0x13e40dc87671a4a 0x644402801b0a56)) (q (w 0x1d9c0dc844b09f2 0x7f425a825d0323 0x13c4062808a8377 0x6c4e3826103b6) (w 0x3344ad8364818b 0x2e605a80b9019b 0x54408f809d0455 0xc846288171029e))))))) (q (q (q (q (q (q (w 0x2e401080a10686 0x2e600d88c90f22 0x1054035809b06c9 0x284010406b8116) (w 0x22c3c8806b01aa 0x1d2c27c80b880d7 0x192c3b3844b02f2 0x7f40dd84b504ba)) (q (w 0x33627c80cc823f 0x54404581db0455 0x840508171029e 0x33405980b50642) (w 0x6c46481d70f22 0x75e0bc874a819b 0x6ec08f80cd819a 0x7f43b3825d096a))) (q (q (w 0x31642aa889a823f 0x5b4056839705aa 0x12bc24285eb0bde 0x10b4221825102a6) (w 0x1d2c3c8809f005a 0x14844ec81c302f2 0x6e433d844b09f2 0x192c3b3825d096a)) (q (w 0x2b820ddc1fd023e 0x17ac0b6814b051e 0x54c130809f035e 0x1e444e3844304a2) (w 0x13e4290893d0e96 0x1d9c12e844b096a 0x19ec0dd8817062a 0x6c32581fd023e)))) (q (q (q (w 0x6e407080c2823f 0x7f408f881909ee 0x1d2c3c880c481c3 0x205c18a8767127a) (w 0x52e27b8243072a 0xb2c151809d0399 0xa3c0ea8b91138e 0x1d2c3c8801b0a56)) (q (w 0x205c18a814b127a 0x1d9c27b8243072a 0x7f408f881901c2 0xc846aa80ce813b) (w 0x17d4167867b0c8e 0x33e00d847f0bda 0xf543c880211856 0x2c1c28f851d12ce))) (q (q (w 0x274070c48f09f2 0x1c7a04ec1fd096a 0xa34584411f93ca 0x5b618c86c28297) (w 0x6ee1bd838107cd 0x802019c03306d9 0x93a0e1c4ef09ea 0xdac03b41fd8886)) (q (w 0x10e1c5804280ef 0x12142fa805f05b1 0x6c115405f9432 0x8ae00d83208403) (w 0xb1211dc01b0565 0x6c12342438036 0x93e00d875a848f 0x2cb2128c01b0d0d))))) (q (q (q (q (w 0x6c4e3425d8036 0x9a600d873084c3 0xd8a136c01b18a1 0x6c1e042998036) (w 0xa7600d841a8537 0xbf2150c01b0691 0x6c13f42a38036 0x9fe27c82608037)) (q (w 0x13e406680b903ad 0x192c22584d90ece 0x2e61ca881904ca 0x33629888ff0fdd) (w 0x1d9c04e80b9102e 0x13640c882648173 0x27406640b98172 0x2e605c88170ece))) (q (q (w 0x21a02fc05f0309 0x3360a4814501fe 0x17ec0a18b6117e5 0x51605c848f01c2) (w 0x51450c895b010d 0x51605c84f9160e 0x26520a4c48f16c1 0x135c26c87d30cf6)) (q (w 0x123c1ea80e1160e 0x30e0a280c30172 0x52c115816b0401 0x2c1c1c585fa828b) (w 0x2e606180b901c2 0x2e2061c1c70a9d 0x2e411a80e1891a 0x64647f87e882d7)))) (q (q (q (w 0x2e20e3c8ff0fe5 0x8fc05c41d78e56 0xcb416f805e847f 0x996234819116b6) (w 0x99407a8ca510b1 0x8fc04c81c70026 0x75c05c816b013a 0x13e426c8236813b)) (q (w 0x3842d485730cf2 0x2e4009876102d6 0x2d6c27c888082d7 0x1d843b5816b0132) (w 0x2e400980e1013a 0x86c05c80e10442 0x22743ea409d8172 0x1b8205cc5250a3e))) (q (q (w 0x12ea060c5a90182 0xaa424f84e717ee 0x202c3ed837d1596 0x201414887fb0576) (w 0x2743fd88170006 0x1b9460940e19032 0x2b2c15484e3093e 0x1f6c402829106fa)) (q (w 0x2743fd84b51016 0x183c1ef88be82d7 0xe3c00787a0838f 0xa3c4b987dd0172) (w 0x19ec0ea852b05f6 0x94a05cc94b0c56 0xdcc29f8827007e 0xfe08383650482)))))) (q (q (q (q (q (w 0xfc0ee81ad05ad 0x252c05c81b90a56 0x1fbc0e38c13093a 0x5ac25a880b0fb6) (w 0x2064070862b0cf6 0x2e42258cd88173 0xc54315867b096a 0x2e60708767013a)) (q (w 0x2e42d784e71325 0x2743fd881901c2 0x20604082608173 0x32f41c289cd0e96) (w 0x2b2c27384e30b52 0x1fec40b8003100a 0x1f6c4058819013a 0xd6c36f8d4681c3))) (q (q (w 0x139c3ed807f050e 0x20143b38acb0522 0x2743fd88170006 0x202070c81901c2) (w 0x16a4070842716fa 0x1d2c565829109c6 0x205c001880519ca 0x341c04e87fb1032)) (q (w 0x206440b8003100a 0x18d2001c09d0ff6 0xc18a860f0172 0x3c2a840039032) (w 0x29c2d083f6801f 0x29e29582028103 0x24fa05cc19f0b26 0x134443540e1847a)))) (q (q (q (w 0x1e820b5c0030cea 0x14ac007803f0496 0x1ac3a541c789a6 0x23aa035c2770516) (w 0xd8414381b91556 0x35ec0c280ad11c2 0x2743b3893d0e96 0xcfc0b58817062a)) (q (w 0x75e402800309fe 0xc5446f806b06a5 0xdcc5f6803e80d7 0x1d2c37f80110232) (w 0x252c0e8806b0312 0x13fc2a1881709a6 0x1ae4a5803e8023 0x5ac0eb80110005))) (q (q (w 0xcfc0c040118ece 0x14743a5879102a6 0x12d418a849b127a 0x1d9c47f800309fe) (w 0x1fec00887ef0576 0xcec5924003813a 0xd042f58baa8023 0x5ae04381408233)) (q (w 0x31e51d891b018d 0x6140c080d70419 0xadc4a5816a81af 0x224682416b821e) (w 0x186c3c8842e8113 0x75e26885251566 0x13242928ab31541 0x80e0a9824683bb))))) (q (q (q (q (w 0x6c414785bf1009 0xb5c196824f035e 0xadc0a08bf303a6 0x506001809d0ff6) (w 0x220c67281d51009 0x23c09e858f0e96 0xadc0668141010e 0xddc1b040878006)) (q (w 0x21e0438818827b 0x21c15b817319f1 0x46405e40878006 0x80c3d0405980b2) (w 0x4bc40240bd8faa 0x22433d874b19ca 0x12543fd894b03ba 0xc1cc84d31032))) (q (q (w 0x1fbc00181fb013a 0x19d429981d6825f 0x32140e38d388283 0x21042a884b1082e) (w 0x4bc269810f0282 0x4be00187ef092a 0x33dc0a0c29318bd 0x2fcc09f86291382)) (q (w 0xc40587db01d2 0x2743fd82bb0866 0x1fe434d413f900a 0x10a467288050a56) (w 0x5ce143857300fa 0x201413885a91ab5 0x94a0d7c8190ae6 0x2a4c290817701c2)))) (q (q (q (w 0x2f42168b230142 0xb40d78543027e 0x19ec20681730e96 0xaec40c860f0152) (w 0x2743fd812f010e 0x2f425a88a2817b 0x2743fd82bb1032 0x1e4429140bd825e)) (q (w 0x1d2c26687d5132e 0x206405e867b02e6 0x1fec09780a9010e 0x2e1c6b040a9813a) (w 0x10a4350807d0ae6 0x13fc14385730e96 0x8f406a40bd867e 0x1e4404481e3018e))) (q (q (w 0x6040a783ff017a 0x103a044c33f09fe 0x844044841f0a2a 0x1f22044c33f09fe) (w 0x25640a18b9101d2 0x16619f818500b2 0x10a402c85bb0d35 0x22406b874b00fa)) (q (w 0x614295811904a2 0x15cc27f833f0422 0xc0548315050e 0x2743fd812f0576) (w 0x77c6b04003810e 0x12c414c846080b3 0xc7203ec10f092a 0x13b43af40878cee)))))))) (q (q (q (q (q (q (w 0x16a468383548113 0x341c18f40a9850e 0x23446a340bd881a 0xcc4197840d09ca) (w 0x31e1438acb16b6 0x262064c0c90ff9 0xdfa06ac0030f12 0x99c073829d0466)) (q (w 0x138c130874081af 0x86406b8acb19ca 0x4c06f84d904ba 0xaec06a80990cf2) (w 0x32604e80030192 0xa06ac5650181 0xc24980d7846a 0x466406876a81c3))) (q (q (w 0x704097c24905b1 0x13cc16180211aee 0x35dc097413f89c6 0x14740a98959085e) (w 0x4fc0c081850c8a 0x134c5ad832d08fa 0x12ac49e8742825f 0x1fd409787ff0cee)) (q (w 0x4c24984d3013a 0x38406483150006 0x93c2fe8302825f 0x28404082450dfa) (w 0x846bb85f10a4a 0x2b4257803d0162 0xd9449e8745076e 0x124c25884d303d6)))) (q (q (q (w 0x32418a80030026 0x354c28e403d81c2 0x2062d48acb09c6 0x92442581f10df9) (w 0x2c40108d770142 0x2b429a84af065a 0x1d3c0f583b706ca 0x134c18a893d0102)) (q (w 0x15cc24984b1101a 0x4fc32240818026 0xf209fc4d308fa 0x384064812f0102) (w 0x1de40de403d8006 0x35dc55985fd0a76 0x11842f8841703d6 0x414120849309a6))) (q (q (w 0xbaa040c10f0732 0x4160098761041e 0xcb409f8b750e65 0x124c08c85a916b6) (w 0x134c04041198ae6 0x38401e81050232 0xc24980c90c56 0x2f1c4b8403d89a6)) (q (w 0x1bea040c60f0972 0x148433785ef16d6 0x19dc27f8c95067e 0x76c13040e18026) (w 0xdec1d38067020b 0x26da08cc565084a 0x12dc25c8119109e 0x144428c87ff11fe))))) (q (q (q (q (w 0x35c152831d17b6 0xc5449e8743028e 0x1fd43fb87cb0192 0x13b43af80030026) (w 0x35e04e803d0fce 0x51c5ed80d50fe5 0xc00987e9054a 0x35606b80c9007a)) (q (w 0xa541c281a50699 0x33dc37a818d0bd2 0x12e4219831509ce 0x46630788ff096e) (w 0x22c0a78a5f0301 0x183c08c826103b6 0x181440485110a32 0x51c152823501c2))) (q (q (w 0x1f3c400893d0e8a 0x23fc25a83150026 0xac42f285b88233 0x323a097c0f5062a) (w 0x10941d3413f8b06 0x5ce1be8565028f 0x19c0b983571959 0x484091826103b6)) (q (w 0xc7428885190792 0x23fc25b82350e9e 0x21c18a893d054a 0x4fc08c812f054a) (w 0x32400180d501ea 0x87406640d581ae 0x4c3b081198932 0x159415280c08247)))) (q (q (q (w 0x32406b80d50246 0x4643b540c18006 0xc06a82a5010e 0x12dc12d40878182) (w 0x1f9c07a89410972 0x2743e587f70fea 0xa1c0648315007a 0x3060018013010e)) (q (w 0x12dc0398cdb1739 0x1fa40c8840d0972 0x2f2039c7cf1002 0x1cc09787eb0f8e) (w 0xa1c18a803d0182 0x4c04385730192 0x2c45ae40738006 0x39c25a87430183))) (q (q (w 0x1ffc47f81790cee 0xf4001809d0fce 0x1d1206ac0730192 0x12d433b80e70182) (w 0x1fa40c8880902f2 0x1b429040c18026 0x1d0405884ff0f7e 0x1fcc4ae867701ce)) (q (w 0x10942d58b7c80db 0x27bc503812106ae 0x12dc3a48287057a 0x30403688ff01ea) (w 0xc5401e807301aa 0xc04385730192 0x33dc0a082d480db 0x19c0f386290382)))))) (q (q (q (q (w 0x2ee469f82e501d2 0x26cc3b08499081a 0xa1c01e88010fd2 0xc00980870ae6) (w 0x224064860f0012 0x324063809d00da 0x1b40448009010e 0x6b40484013813a)) (q (w 0x12645dc82e501fe 0x104c0f7403d8ed6 0x2ca430085210bd6 0x19dc07084ff0f7e) (w 0xcfc306889701ce 0x6b45b540738f7e 0x1cc3668523083e 0xc5401e867709fe))) (q (q (w 0x21c001806d0026 0x333419c40038192 0xf602b882e8027 0xe9a02bc2311a45) (w 0x7b202ac06f00aa 0x14c3bd406d831e 0x27444b4407392d2 0x1a2c01e81e4810f)) (q (w 0x18d436c82ad0dde 0xc54f857504aa 0x9ec6628c00807b 0x14418a819a8113) (w 0x20c54f80f50646 0x15d403f860f0112 0xf8440340518006 0x27621c8a3e8123)))) (q (q (w 0x3061bc842504e9 0xa1c29a81b9010d 0x31e0428364810f 0x10244e184391169) (w 0x3562118cb68193 0xe8c1bb84f90b85 0x15bc39d8bb706ce 0x35606a844b0006)) (w 0x35e21284270225 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,983093),(2,66527433515093),(3,426017),(4,548888),(5,8052839589581887424102767588851716),(6,1148544912935288872),(7,117111746887800),(8,1695919),(9,2109586025736634433587199432785924),(10,139102449180756),(11,117112150016204),(13,828719509597954089),(14,119860593524871),(15,8707908162163903733966),(16,14631420108),(17,17114497145),(18,9335047855094502686726),(19,1148544363044741160),(20,544961945942671367),(21,20937876502239365777486196234363674632),(22,140752254001297),(23,17114832948),(25,1459212463857246245),(26,990910677895028869),(27,684629066171596841),(28,139649050722388),(29,9335115471768526487716),(30,11419342031399800816760998730594809599937950580740),(31,76170665554951980532678709),(32,626468994619281941137495334953),(33,9335119981416944427207),(34,17614380478175136118235019674200121349),(35,1121514519010517044),(36,959346444350824488),(39,69827377815599),(40,38388006936211196987383833),(42,468418343389528071),(43,60480119349293),(44,9261301457381772804137),(47,1035949974515859497),(49,109414159106183),(53,9298176947625974087733),(54,9335043411425172545681),(56,626469296850745795914722877473),(57,1182081063954110177940121855353220253735903252),(59,468421095859625989),(60,8388976681),(61,14764154897),(62,120960574496913),(64,172884213733461340495813698186902864511020),(65,563017030610558984),(66,108861383041064),(67,74959009189312548118536217),(68,4686022491054524407816),(69,80274080735272),(70,9060122664),(71,84122371432488),(72,1035945570361876582),(73,83572548509737),(74,563017030610559009),(75,97868145918004),(76,16913473660),(78,311992929939408849755072725058),(81,139102516093015),(82,139102448680976),(83,129757875568680),(84,2576173060229376649265071570386985),(85,38085258972461381735325740),(87,139104999932078),(88,14631444625),(92,127000908202021),(93,20937876497287605657161592192580812820),(94,314474552821523209208524718140),(95,262472003637517751442032934956),(96,544983388969574425),(97,4058752127206894673927),(98,8486502191235129810984),(99,891793000300052520),(100,144296839149701272321487439205699233718294),(101,14295441460),(102,118759605084200),(103,636376142301364691175942578320),(104,68177841807427),(105,990895284060987444),(106,968391026195218485),(107,32039670531082769290805252),(109,9297843589432784191512),(110,68177841971287),(111,16980426854),(113,4612235518062315241517),(114,66527366406229),(118,68723637878825),(119,170158797557038243699111246054806048358446),(123,9372063008604333727829),(124,876630),(125,959379433189441681),(128,3394583760614954803237),(129,468430990793367584),(130,999913476217438248),(131,14295408774),(132,117107988783156),(134,981901281026252884),(136,38388006936221645703667778),(138,959348643239198744),(139,1135024212407648296),(141,8707908162154976944153),(142,127008022667304),(143,9371990951566763245734),(146,105013562023960),(157,3837161484502868164633),(158,15502729256),(162,76470904437199120226123816),(163,57179906818056),(164,118211392774279),(165,788209658779205672),(166,4523239812106692031279054350131204),(170,17114521721),(171,936861432166809735),(172,16711622708),(173,846774597487591476),(175,9334737114967692730421),(177,121509860925574),(178,11419197076558004331482905152866599042129389232146),(179,572014334193565743),(180,572025879065714767),(181,14295441448),(182,562979093499682836),(186,12415565864),(189,299613528476436697106964692998),(193,1466420),(195,990909028627521670),(198,26643054691),(201,139102651064468),(202,27381252195),(203,37782953514402599168942084),(204,1139548160517677244),(206,101165002293288),(211,1315075283132653572),(212,42041541445338989430181579878560079913),(213,69827377619015),(217,69827377463343),(218,2555893127110303321360942743519273),(219,15973802024),(220,1116994422614433833),(221,2150190460838805019495259122638869),(223,16980090932),(225,122610312208597),(226,262474420603596157827177324564),(228,345763442882077277980503196504808394792982),(229,1819524075560017952),(230,140201088401540),(231,11745419304),(232,17114554581),(233,11208286248),(234,15503515688),(237,936843839980765224),(239,1035923583015108649),(240,9372081014205542219836),(246,1139540462862303411),(249,11954053169646232191025),(250,120410818969748),(251,16644776003),(252,5608368711287790272536),(253,14295441544),(254,126458737156311),(255,1139508573870653492),(256,12483674284),(258,1892404),(259,69826370838587),(260,136355080093737),(261,12616892456),(265,26106183779),(266,495453137172578349),(267,4649056922773817245740),(271,34088887328785),(273,1044903838731378713),(274,138552828133500),(275,32039153918680209994088487),(276,9372081032904891400408),(277,16980091054),(278,12839492375537953374258),(279,77078171270109036219277332),(282,16711876648),(285,12685000756),(288,1135037412990418997),(289,139100905914420),(293,1148544913740783751),(294,136901546893353),(295,1564844),(298,68725651234869),(303,7248609297),(304,14899576977),(305,8523825199),(307,1144053407936053374),(308,140204712976597),(310,1139531663681945745),(311,77077581330138584218648710),(313,1139528367697166352),(314,544979540074897433),(316,544961945942655001),(319,14429814929),(320,549493036447866899),(321,4575283467173465800748),(324,136346421501969),(326,97318524297256),(327,15638257704),(332,7969943783486474305681),(333,112710210723974),(335,14429610036),(336,122058542776452),(337,65289927318509558187573380),(339,8389484597),(347,12416393256),(349,8322211925),(351,8120885333),(352,66526292647977),(355,684626315177173030),(367,122609774280788),(372,544996034964226096),(374,12349448244),(376,1144031967324389497),(377,727940178934488086356751859717),(379,138548733771828),(380,20771337580030681127386425495774412844),(381,127007888285736),(383,69827377479733),(386,17614380537603512407500278220688867337),(387,68727664451629),(388,9372062951427111821353),(397,69827377635407),(399,314474552821464660763698806844),(401,68723436593172),(402,15436054630),(403,990909030103818292),(409,1035945576267456614),(410,66527634972742),(412,15053011584692426702852),(414,468430990793498671),(429,2576173059926665538476502904307753),(430,828732157404700742),(431,572025875709927444),(432,15503769640),(434,9798992004),(440,17614360265098335838291605338993270809),(442,116561924366468),(449,1139538264241578024),(451,4058752127208035393543),(452,1139537163924217961),(457,126458200178887),(460,14295793817),(470,32040297616812779986280454),(482,127558852477103),(483,77077212210552893074104390),(490,14698610903),(502,653098920910577745),(504,46733204037657),(506,5704802357),(509,127006345199751),(518,8523538511),(528,16979796020),(555,77379443800554091546222617),(557,4686017986905208365093),(558,314473948358577372546760015938),(559,936832844864520327),(572,14430150708),(594,52232909922324),(596,2576128482901322135574310887170052),(598,12839496884085181808716),(599,1794190),(600,14497259667),(608,68723033874473),(609,21104029996755581210448554417069604908),(621,572025879132741702),(623,1139528917520515124),(651,14295408692),(662,14430150804),(663,1787965337627672585),(664,1761493),(666,68723637919785),(680,118761551667348),(699,9334737104521325355032),(707,138552760303702),(717,4575283464424686731308),(721,959367887646138420),(732,69825901379671),(740,139654017433774),(747,16711852084),(751,67625804152854),(780,1253428),(784,29139474259987),(788,68725651185684),(790,16711663668),(797,118760477499525),(801,1135033558257049705),(807,15053034108739421585474),(809,76473265944723366846775390),(814,8338865177802960937102),(816,314474552821464661863076216894),(830,1751936540138848260),(831,66527433138193),(832,1144045712428220561),(833,8120508433),(834,1787965337157812228),(837,1823994134176776196),(838,3318039),(843,97867675435056),(844,3252501),(845,589329282504320495348472946696),(846,69825095983126),(849,69825968529475),(851,262470492037476332793191841836),(852,981901829976760383),(855,25994340362177373765050388),(858,3318049),(862,3252517),(867,296761785124608901901661215263528757723161),(868,3252519),(871,38388006954238243437871170),(873,743160462191173657),(874,1783483730447679532),(875,122609976647877),(876,1819512527466643500),(877,1842030525603495980),(881,122058542555271),(883,97867675435049),(887,3318085),(892,14610298737421724516418),(894,936828446482432135),(900,3318109),(906,8214690354359640390107274043138069),(911,9371990951566763212966),(915,963850593599782998),(923,4563738641),(925,138546787303508),(932,391835709247488007),(936,13429720619805472890917),(937,1144034166146474110),(939,16980304085),(952,68725852823612),(957,2150098844208105591415721020260358),(964,16980582613),(972,29140346839060),(986,9335034403677772824780),(1002,136354408792184),(1003,117661570228367),(1006,1116972980930379896),(1014,2089213),(1025,124807321944230),(1034,57180980633668),(1038,56631157776466),(1042,140752254075095),(1047,11953958580309222031364),(1048,56631157776406),(1051,69827176489022),(1056,1130524467246309524),(1063,32040039506532928642973762),(1070,139103120875733),(1078,56630687506451),(1080,3252503),(1084,140754468667607),(1085,563017031013433421),(1094,69825901346878),(1100,69827377725500),(1114,262470492258846274375257702404),(1117,29140078297108),(1119,68727664902197),(1124,16980336855),(1128,37782953658532082238308398),(1129,544757998046166471821327204422),(1135,4026867744),(1137,68723033899040),(1140,8389607469),(1141,26391030841369),(1142,4058752127208035762198),(1148,68722496970784),(1155,68725651431484),(1156,50583239565331),(1162,4161011729),(1163,59380607877161),(1165,990895282383364229),(1167,1139548159443697837),(1173,13691838654),(1182,4026736657),(1189,1745043),(1191,9445732879214299815996),(1193,936832844864536709),(1204,468400752277372953),(1208,69827176489054),(1220,314470321470415540720478142508),(1225,69827377872990),(1233,2535563671855448907461402672087084),(1234,1071953480082833553),(1239,1819524076835520565),(1242,57177356402705),(1243,69827377815646),(1246,572025879132758064),(1249,56630687973398),(1250,495453140528324646),(1255,12349390911),(1257,572023680378134576),(1260,14899675311),(1269,69827377872958),(1271,463918594938707993),(1276,33551491928950896100589612),(1277,2150190453584585897409895756611588),(1286,3173137230899041058820),(1289,118209849270335),(1295,1040450275608535175),(1297,7181500496),(1299,16912310332),(1301,8389484636),(1311,38085074455495893286748226),(1320,69827377455136),(1322,22542136057876),(1330,9371513495230343659596),(1334,69822142816288),(1343,12349489191),(1359,8120721449),(1369,140752254075087),(1371,14430126233),(1374,19663732835),(1379,6913015887),(1381,69825901346903),(1394,122060287942864),(1397,222653319413776),(1398,122058542735495),(1400,57179302469649),(1407,131406539243695),(1408,14026743875),(1409,1783483730447704105),(1411,14430027929),(1414,391850002898657289),(1417,120960776274015),(1426,13893091503),(1437,51133398310982),(1445,6308945987),(1447,101165338525717),(1448,1139529467276443801),(1450,138003609223383),(1453,69827377815614),(1460,6979870728),(1463,139105000063164),(1466,7382827025),(1470,60480119504937),(1475,752158315597078536),(1476,140204713017557),(1480,17114218662),(1482,563017030610559046),(1486,382835108136296470),(1491,69826371084375),(1507,2576128491667288936085707345477676),(1537,32038674249289998237229062),(1540,122060287959187),(1542,130306893258900),(1545,32039965719555534293139522),(1557,130307027828941),(1562,16912310325),(1571,1040453574143393927),(1577,495453140528324659),(1579,68723637919792),(1587,140752388268240),(1588,4161241129),(1589,15089733919008555704326),(1591,17593863929873),(1607,68726724927508),(1608,60480119504941),(1614,999917328065298598),(1617,69827377856572),(1620,828732157404700766),(1621,495453140528382039),(1628,68725584339012),(1630,8523726907),(1635,468400752277233669),(1638,15089828501747556081668),(1646,29140078370836),(1651,14647106646730057334788),(1658,1148555359369806014),(1662,108099036849946628),(1667,69825901322327),(1671,122105418752059091603234853),(1674,4026900512),(1682,15503655084),(1685,391835709717291015),(1691,139104060399804),(1696,1677885457),(1699,572016533216559145),(1707,7674705807413884321928),(1723,119861063303365),(1724,828696970079412244),(1729,314468809722737113037111746581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x136400a807b0e81 0x84c384822c802b 0xf6c0d386b90d82 0x188421b890908a6) (w 0x1dc02a8a0d052e 0x15607a80030ade 0x154037807501ad 0x3d409981391176)) (q (w 0x5600a87f080ab 0x46a06bc0d500aa 0x14ac14783610086 0x62405280df1192) (w 0x98410c871e8087 0x13e4295828f03aa 0x62402188070e9a 0x41a021c0d501ae))) (q (q (w 0x1f7c3e38193143e 0x10c3e781f707ea 0x82021c0030bf2 0xe3c06ac0b102ae) (w 0x61c0568085095e 0x1c9a042c6af0616 0x1a2c0a5804b0136 0x3a407880eb04da)) (q (w 0x1d0c4a5808b010a 0x13443e581cb00f6 0x21740588104810b 0x41a04dc94b0116) (w 0x2840ed81450dfa 0x13f427980210162 0x1d0c4a5808b0136 0x1ff43fa80850312)))) (q (q (q (w 0x14ac147811a810b 0x1f9c26c805500e2 0x1f2c3fa87fd010a 0xea021c0430ffe) (w 0x114c2c9830b06ce 0x95c21b85d518d2 0x941d68a0d04b2 0x3d45ce83f100a6)) (q (w 0x25a454f80f9014a 0x9e40d181a1033e 0x15bc143813b0312 0x17bc48f40258006) (w 0x134469282d50652 0x25a40e080df004a 0x15bc2fc82870372 0x9600180f90086))) (q (q (w 0xe441c5816308ad 0x70427c8c9d06ee 0xa1c0dc867b12d2 0x10c01288070ffa) (w 0xc2b785f901f2 0x121c2698824804b 0x18ac00185f90cf6 0x6ac32789928077)) (q (w 0x1bbc0f985cd0db6 0x238c52881b31132 0xc1c18a89af117e 0x1f2c22580438c1e) (w 0x1b1a029c03b0ffe 0x12d424e8771005a 0x22643a18709097a 0x6244d780950cf6))))) (q (q (q (q (w 0x1ffc3078053062a 0x15bc2fc844b0076 0x17a201dc62b0006 0x188421b81a7157a) (w 0x1bc03a8a0d052e 0xc1c07a81330272 0xfd43e340538c1e 0x154029804280ab)) (q (w 0x88a029c0250076 0x1c640487f3051e 0x14e012803b00a6 0x1d0424e810d129d) (w 0x26f417c831f05be 0x19ec0d98347065e 0xc540c482ff012a 0x15bc2fc860f060e))) (q (q (w 0x9401d80550c56 0xec03880530006 0x17e4043403b804a 0xec01280030ade) (w 0xa1c18a80728077 0xc54f856f026a 0x30d401d405380fe 0x2a012c0250c56)) (q (w 0x1b5435e852f052e 0x1abc0378075040e 0x2e2d481390266 0xee07481930e75) (w 0x1aba02ac44b0016 0x15bc02a80570076 0xee22585a90006 0x1094213845d1119)))) (q (q (q (w 0x15bc0b3833104c6 0x1abc02b800a80ab 0x15401d801501ea 0x562d480030ade) (w 0xc3cc845b0569 0x134c0e18ae48077 0xc2b78c910846 0x2692037c4870b52)) (q (w 0xa3419d81cf0d02 0x150c00580e904da 0xc2b786a300aa 0x15c68a400b89b2) (w 0x1ff45ba87430016 0xc2b786a3002a 0x152a005c0250b52 0x20da00ac549044e))) (q (q (w 0x17942ee82b1068a 0x1c62b78cbd002a 0x1ce00180550b52 0x62439d81930149) (w 0x1ce03980e901ea 0xec07a80a50fe1 0x324402b806f0852 0x16a4001856f00e6)) (q (w 0x16a4038800280df 0x1a2c1c0882e80e3 0x3d407880eb0262 0x15bc36c86ef00e2) (w 0x1c62d48003197a 0x25c43f384e30135 0x85401d85e101ea 0x6243a1807100ae)))))) (q (q (q (q (q (w 0x1a8c02a806f0ffa 0x942d480030ade 0x15c01d400b8016 0x23243a980c48077) (w 0x150c637874f00df 0x1fca039c7ff09f2 0x1d607480f50326 0x1ba039c7ff00e6)) (q (w 0x6243a7854309f2 0x1ffc40d80731036 0x1aba005c0250016 0xc141d3406f862a) (w 0x26dc42781bb0636 0x15bc2d4860f10f6 0x1ce07580f50006 0x21603780f50085))) (q (q (w 0x183c183804f00e1 0xc2b786a3010a 0x1be3f1806e809f 0x3a407a852d0fe5) (w 0x13c3ff806f00e3 0x3140fe80b080df 0x150c27c81890e9e 0x2c02787ff00de)) (q (w 0xe04061400b804a 0xee2d4803a809f 0x2df44e984270ea1 0x1c8c0938621050e) (w 0x81c36c86db0d1a 0x1fc09a803b0ef6 0x1542b785a9009e 0x9e2037c003153e)))) (q (q (q (w 0x1a2c1438cbd1a1e 0x15403780f101d6 0x15bc2d4804f153e 0x1b416a404f8006) (w 0x7140e084d90616 0x62466e88eb0e9e 0x1d452a81b9050e 0x17e402787ff1036)) (q (w 0x2c0018a9f004a 0x1cc24f803c809f 0x14402980f101d6 0x26dc30783070112) (w 0xc03f8a9f0ade 0x5b418a81c4807b 0x1c40018a9f00a3 0x2c027803d0ffe))) (q (q (w 0x1ff2005c0f9004a 0x96001815504d2 0xc5415882931721 0x942fc822f03aa) (w 0xf600580030046 0x2c44a5808b0209 0x55403d8743009f 0x8c0e884d309fe)) (q (w 0x92c6bb40538006 0x14ac0cf853f007e 0x252c120828704f2 0x3a426981d100a6) (w 0x8c012862b007a 0x5543fa800b0006 0x1ff2012c0030016 0xf600181550fda))))) (q (q (q (q (w 0x315c13e85cd0029 0xac42cb85e50176 0x192c2b78315191e 0xf419181550fee) (w 0x1fdc01e80510006 0x9400581550f96 0x2c463340158006 0x1d0c33a84ff10ba)) (q (w 0x1ff45c4859304be 0xf600181550ade 0x67c0e088030a75 0x6e4143827911d6) (w 0x14c104833f0482 0x134c07485430bf2 0x9400a803d0c56 0x2e00580030046))) (q (q (w 0xa4c295828f023d 0x35200ac1d50562 0xc2c0c380ad095e 0x252c016808b002a) (w 0x19ec6a0874d09a6 0x11a411280910bf2 0x56001800b02be 0x9636482f30d09)) (q (w 0x1a6c2af805d07d9 0x27c29585c9007e 0xb469281c10432 0xa1c33d81b911d6) (w 0x1a0c3a684d31296 0x244112801500fe 0x11a42b785f902be 0x206a00ac0030016)))) (q (q (q (w 0xf623482f10146 0x98c10380a91805 0xe1c2f285dd0562 0x10342dc803b138a) (w 0x34400a803d0b52 0xc005856f01ba 0x14bc2e583a8802b 0xcc25e83b9174e)) (q (w 0x6cc37787090daa 0xc542b78005135e 0x16542cb8003054e 0xcc05388088067) (w 0xad42c98297033e 0xc5464786290562 0xeec25640338646 0x95c62b403f8762))) (q (q (w 0xfc36a8b0311d6 0x4d409080250e0a 0x1fc012c16d0e92 0x15bc0028033153e) (w 0x2072019c0030646 0x179c56385b914ca 0xac42ca8b3b0bca 0xdf418a8c8f0c52)) (q (w 0x5600580150066 0xd8400f87d7095d 0xce112852b051e 0x108c213814d18cd) (w 0x3ac07884a880a3 0xcc1ee891680a7 0x1a7402883a9116a 0x1d3401680531b06))))))) (q (q (q (q (q (q (w 0x134c03d867b0482 0x17e40af8091044a 0x3a42b7800508d2 0x34406e801501e2) (w 0xc005803d081a 0x31ac09683388067 0xdf42d4838711da 0x14068803d0066)) (q (w 0x3c4001856f0016 0x339c1d24033802a 0x20c01ec8b50df2 0x146001856f000a) (w 0x2262029cb0d16d1 0x26bc02180950e2a 0x15bc0298005062a 0x19f2021c60f0006))) (q (q (w 0x1c043a381870096 0xfc21484b50616 0x288c3f58a2b144e 0x3ac07880050086) (w 0xc2b780530c56 0x109c2ca802a807f 0x14028803d0c26 0xc060807f0ade)) (q (w 0x10e43b884708057 0x29c46f802b0256 0x202426983150482 0xfc40982f10072) (w 0x3c4074800508d2 0x14c019862b01d6 0xc2b7800b002a 0x136c18280508073)))) (q (q (q (w 0x14307840d1a0e 0xc1be83350ade 0x1241c980c6807b 0x252c33d808b005a) (w 0x150c31585f909a6 0xf43a7846905e2 0xc2b7837d15e2 0x1fc00981c8805b)) (q (w 0xf417884d3005a 0xcc029803906fa 0x5407480f101d6 0x15bc005800508d2) (w 0x13fc02740158006 0x35043a6802d83a2 0x2c00a80230146 0x134c03540338006))) (q (q (w 0x2b400180230a56 0x1d3419f84ff030a 0x11a404880330d06 0x2c00a80230146) (w 0xb401140338006 0x2bc43a6802d8006 0x8c051856f06fa 0x2b402c40398006)) (q (w 0x138c0c28cf50166 0x9d42138371067e 0x2bc43a680390182 0x15bc019854306fa) (w 0x37400a80230146 0xce001800b01a2 0xd8413780190399 0x6629582fb051e))))) (q (q (q (q (w 0xe60ea80030046 0x2dd448a83130155 0xc2b78189127a 0x11a401c8090807b) (w 0x1aa463440398006 0x67c15681d10a7e 0x14ac120828704f2 0x1a0c3a684d301d2)) (q (w 0xcc05180910072 0x54011800b08d2 0x4ac06440398006 0x9d421382870276) (w 0x1d3401689ef0182 0xcc01c837d15e2 0x15bc00280dd01a2 0x2c00a80230146))) (q (q (w 0x35043a240338006 0x323c05c82b48073 0x6201cc039062a 0x1b8c0c3401983aa) (w 0xfe26984ff067e 0xcc00a802d0071 0xf601e87448073 0xa3c1b2824b003d)) (q (w 0x7444a5852b05f6 0x28c269803d0482 0x192c00182a70046 0x5401c80e9005a) (w 0x9200fc0330016 0x2a7c2b780050646 0x652012c07f0006 0x1dc423885e9199a)))) (q (q (q (w 0xaac01586110872 0xc54f8279055a 0x9414380eb01e2 0x54325801f054e) (w 0x51a00fc0330016 0x18d459d8c13060a 0x13fc19f83c7172a 0x21b4002873d062a)) (q (w 0x15bc1be8af1066a 0x2b1c60940258006 0xac42ca8b3b0bca 0x15bc0028c8f0c52) (w 0xae001837d066a 0x241c2d58b951825 0x270c47685df0ee2 0xcd42b780051062))) (q (q (w 0x4a016c00306fa 0xc2c01f4013825a 0x3ba015c02b0073 0x16ac2d68b950622) (w 0x177c01685e70872 0x15bc00289c311da 0xb6001837d066a 0xb401580f10025)) (q (w 0xdf4001856f000a 0x2d2c2718ae48057 0x9401581f71602 0x54011800b0bf2) (w 0x2e00f80330006 0x13e406288c90161 0x1a9c19e89ea802b 0x341c26d835f1312)))))) (q (q (q (q (q (w 0xc8c1be856902d2 0x9fc399401f8006 0x6dc1c185a716ea 0xc2b7852b051e) (w 0x9600587610ed2 0x1364136821904fd 0x2c012875e8057 0x13e457f871e804b)) (q (w 0x754295828f036e 0x1dac01282ff065a 0x2c3b0875f02aa 0x4f426140258006) (w 0x6cc19788e90b2a 0x2417f860f1946 0x1da418a87610ec6 0xb600580250aee))) (q (q (w 0x1d7401680190ed5 0x1d840128469057e 0x5200cc00b0006 0x2dd439987690a86) (w 0x1d7c0aa876b0b52 0x2c001856f0032 0x253c0588732802b 0x19ec0fe8b75062a)) (q (w 0x5431589b709c6 0x16a42b785430bf2 0xc3af81550ed6 0x44200ac0190016) (w 0x7e42b787630012 0xc005801901ca 0x27e46294025802a 0x33f2016c3230562)))) (q (q (q (w 0xe9c4768031009a 0x28fc21285ab102a 0x234a019c37d0012 0xce0198cab0b96) (w 0x12d459d802d01d2 0xc1c45f8b950c6a 0x49418a84ff078e 0xdf42b787630012)) (q (w 0x6407281f90eba 0x943b580150006 0x35e463440158016 0x2c401b8d568033) (w 0x17bc30f8c4705a6 0x5c432384f90bda 0xc2c26c8041013e 0x1a0c2cf87330032))) (q (q (w 0x34942988003002a 0x29fc16340258016 0xca40158c0d03da 0x349401280e909b2) (w 0x17e400a81b90ade 0x2c3b087690006 0xc54058894e804b 0x13e40c0867b02a6)) (q (w 0x18ac3418733024a 0x1d7c0aa876b004a 0x2c00a80030bf2 0xae57589ae804b) (w 0x11d200cc3150031 0xe7c67e8473013a 0x109c12b81e70052 0x240da8217084a))))) (q (q (q (q (w 0xa1c66385350982 0x12d403540298006 0xfec00c802904aa 0xcb429582890056) (w 0x17e40dc80db0a6a 0x1d8400a87630ade 0xafc3ae85770ed2 0x660058003004a)) (q (w 0x2402a801b0b35 0x274c2fc81b90ec6 0x2df42138cbd050e 0x1d7c0aa876b0b52) (w 0xc00a856f0032 0x3940fc401b8016 0x6400580030036 0x26dc271805e8037))) (q (q (w 0x1d7c0aa876b024a 0x642a180150016 0x592012c01b0006 0x1b3c476833d01b2) (w 0x341c00f85a916b6 0xdf400180e5081a 0x12d459d8032803f 0x71431a863301d2)) (q (w 0xf1c1838b950072 0xa24399837d09fe 0x4942fc80e50eba 0x6c012801f0ed6) (w 0x15bc3b180150032 0x2e00580090006 0x5640481550fe9 0x17a00cc0a30149)))) (q (q (q (w 0x1405e401b89f2 0x7e18a80030ad2 0x1fca012c02304cd 0x1a8c08840298046) (w 0xae0018563054e 0xadc50982ff0649 0xb600180150016 0xce00582b70199)) (q (w 0x1c7a01bc11d0015 0xe615b81d5078a 0x192c295828f0016 0xadc006403d8fea) (w 0x1fd401e87ff001b 0xb401b803d8016 0xa3c01c402d807a 0x11a4005800d0a56))) (q (q (w 0x5ac199400d805a 0xb4006800b08d2 0x5ac005400d8006 0xde2a1800c805b) (w 0x9c2fc80f70fe5 0xe60018037005a 0x2c0948009003d 0xc00682bf0fd6)) (q (w 0xd72006c039005a 0x2c15b856906fa 0x3401b80910072 0x6ac1ae400d8006) (w 0x1fdc0948009109e 0x18d425b84b9056e 0x183c3f383150ad2 0x2c01680270ffe)))))))) (q (q (q (q (q (q (w 0xc01b800d0fea 0x9c3ff87f5136e 0x340018037005a 0x129401d80be803f) (w 0xd746548b4f0802 0x1f9c094800900aa 0x2c2d48cbd0fee 0x2dd4139808f0006)) (q (w 0x7c2d482b7044a 0x343ff87f50016 0xc01b802d004e 0xb411280370712) (w 0xca006c003003e 0x36006800b091e 0x1d343f881011369 0xc5401a84b509b2))) (q (q (w 0x7e005800d0616 0xc0aa85f90451 0x9e27c800b091e 0x24ac3a6832d043d) (w 0x9c25a84d71132 0xb60058b07001a 0x21e401a863f019d 0xa6400f802d09b2)) (q (w 0x174604843106ca 0x2c1c29884f9156e 0x123c0a180030bf2 0x70434b402d8016) (w 0x1d3c14281e7003e 0x17d421883650532 0x13e455b805d1812 0x19c0168b070a62)))) (q (q (q (w 0xc0aa800d0286 0x9a00fc00b091e 0x135c615815d16de 0x1845aa801d02fe) (w 0x52458384f907aa 0x7c07f810b06ca 0x342ba800b091e 0xcec057401d8006)) (q (w 0xd940fd805b05b2 0x2d44420863b0bea 0x125408783990962 0x1f9c3fe84d10016) (w 0x2c4c329401f803a 0x351c5be85930846 0x136400682870b52 0xc33f800c804f))) (q (q (w 0xce27987b4805b 0x6a42c985eb0331 0xccc1048d47004e 0x3414380250bf2) (w 0x246c001801d0896 0x982012c00b09b2 0x9e2cf859d0066 0x1ed4050845f0535)) (q (w 0x9c69b80410162 0x2c26c801d001a 0xdd432e8260804f 0xefc27e842b016a) (w 0x246c012852b004e 0x96225800b09b2 0x5844a9845f06c9 0x13cc0be80b1029e))))) (q (q (q (q (w 0x8ac12782610166 0xb413980250652 0x743fe801f0896 0x2e4433d401f8016) (w 0x1c9c0fd8ab300b6 0x118425885f5002e 0x134c24a855106e6 0xc2fc810f0732)) (q (w 0x74005801f0c56 0xa1c4de88d0804b 0x12e40d98661065e 0xbc40f08899096e) (w 0xc5401280230fce 0x3400581290012 0x18ac00e87f70006 0x3ec010401d803e))) (q (q (w 0x1cdc006401f83ea 0x86005839906ce 0x843a684d300f9 0xc00e80a30016) (w 0x7ec02d86e68043 0xdcc23083650bea 0x43c1cc84d30962 0x12540108315001a)) (q (w 0xb400c40218016 0x7400280210fe2 0x1a45c340198006 0xa04149868b05b2) (w 0x1b5421c818d0bd2 0xcb4197831f0316 0x237c4de80450d6a 0x26bc01584c10a6a)))) (q (q (q (w 0x183c18a81b3050e 0x2c09480090032 0x1fac01187f3001a 0xc00e80050042) (w 0xe00680030aea 0x1600182f70842 0x4a005c003022d 0x29541be81370062)) (q (w 0x2c006c07f13de 0x81400380910c86 0x1da4225858708d2 0x2e00187df000a) (w 0x6742d1810906c9 0xc0c18175011a 0x73c4e7834e8027 0x82c1858243000e))) (q (q (w 0x66001800b02ea 0x1214031829f06c9 0x93c21e83730dae 0x7fc26f80030306) (w 0x863ab800a803b 0x145c0df86d302b5 0x1d7c14381830006 0x28c00280190042)) (q (w 0xa8a002c0030016 0x60c0ac8047049a 0x1440b8489046a 0x145c00e400b8006) (w 0x2e00181830016 0x5d410589d90485 0xc4028acb09c6 0x205c00587fb040a)))))) (q (q (q (q (q (w 0x206200cc003000a 0x205c00c801d805e 0x237a00cc003000a 0x13942ea835b0472) (w 0x1c4028acb0b52 0x103414387db040a 0x2c3fd80030ae6 0x205c00e80050032)) (q (w 0x264002c003000a 0x2c3c480048017 0xc30c875e800b 0xb5c0e981148017) (w 0x140ba819d024a 0x32a00cc16b0006 0x11e4005401d8006 0x294435340218006))) (q (q (w 0x40c0b48d0709b6 0x85c076402586fa 0x9446f8287061e 0x2400388f90206) (w 0xc1be87630aea 0x7400182050ec2 0x260108019000a 0x21c407e8001024d)) (q (w 0x4dc36a80d90d32 0x295447c8a6d14a2 0xc03f80f9000e 0x3644fd40018896) (w 0x4dc4758cc7061e 0xa1c03c8a5511be 0x1fc0008015000e 0x4c1028005153e)))) (q (q (q (w 0x600180f90012 0xe4c00f809300c9 0x80400881d9016e 0x134c28b816f02a2) (w 0x20040bd40058006 0x34ac09b800d0242 0xc54f807f000e 0x4c102844b0002)) (q (w 0x4c2ba80030012 0x400e87668003 0x429887fa8013 0x1406987dc801b) (w 0xc4a584d30306 0xa8400b8326800b 0x145c00784d3164a 0x1f54002823b0006))) (q (q (w 0x145c04b800f049e 0x4c09482050306 0x4004800d08d2 0x600185d70006) (w 0x18b2002c0030305 0xc11d40098006 0x3e00182ec801b 0x562008c0030409)) (q (w 0xc0cb40138006 0x1e0018006802b 0x82a00bc00302e9 0x234407140038006) (w 0x115465c84251346 0x661b580f300ee 0x1ffa00ec0290fdd 0x5200fc7fb0046))))) (q (q (q (w 0x22465e8d470032 0x16a403f857303d2 0x264a00ac60f050e 0x663188595178e) (w 0xcb416b81cf0019 0x5c001830b069e 0x15c1414003800e 0x29b465e82e91a8e)) (q (w 0x159c143800711be 0xd42006c5a90006 0xcb400d4017800e 0xc1438011002e) (w 0x4457681de802f 0x3c127401b8006 0xa004c0130012 0x3e000801d0612))) (q (q (w 0x1fec00f80150019 0x1f9c07c87cb0fea 0x5c00880010016 0x444006400b8006) (w 0x1fbc00e80030ace 0x43f587c70fd2 0x62000c00b0022 0xcc419788e90102)) (q (w 0x1c2d4860f06a2 0x202c3ed82bb050e 0x2c00082c1100a 0x6a000c0030022) (w 0x1416c818504d6 0x400784ff067e 0x90016 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h32 h36 h44 h56 h58 h59 h64 h75 h78 h79 h91 h96 h100 h112 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1036,(R u37 Z1969 37),Z3098⟩,⟨Z162,(R u56 Z1195 56),(R (R Z2220 u75 75) u123 123),Z3319⟩,⟨Z488,(R u85 Z1487 85),Z2420,Z3742⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1775 36),Z2700,Z3997⟩⟩,⟨⟨(R u65 Z32 65),(R u85 Z1065 85),Z2009,(R u121 Z3138 121)⟩,⟨(R u78 Z288 78),(R u121 (R u91 Z1274 91) 121),(R u37 Z2281 37),Z3424⟩,⟨Z516,(R u78 Z1536 78),(R u112 (R Z2485 u80 80) 112),Z3816⟩,⟨Z894,(R u36 Z1831 36),(R u114 Z2798 114),Z4021⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1107 85),(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨(R Z374 u136 136),(R Z1337 u122 122),(R (R Z2355 u14 14) u48 48),Z3495⟩,⟨(R (R Z612 u75 75) u80 80),(R u79 Z1599 79),(R (R u114 Z2593 114) u122 122),Z3907⟩,⟨Z936,(R u101 Z1890 101),Z2852,Z4047⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1156 85),(R Z2166 u122 122),Z3246⟩,⟨(R u65 Z440 65),(R u91 Z1428 91),(R u78 Z2375 78),Z3560⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1698 65) 101),Z2647,Z3933⟩,⟨Z989,(R u37 Z1915 37),(R u57 Z2925 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4153,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1040,(R u37 Z1973 37),(R (R Z3102 u122 122) u123 123)⟩,⟨Z178,(R u56 Z1201 56),Z2252,Z3323⟩,⟨Z495,Z1496,(R u79 Z2426 79),Z3747⟩,⟨(R u32 Z794 32),Z1791,(R u37 (R u21 Z2720 21) 37),Z4005⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1073 85),(R u56 (R u36 Z2030 36) 56),Z3155⟩,⟨(R Z296 u69 69),Z1294,(R Z2299 u173 173),Z3445⟩,⟨Z565,(R u78 Z1546 78),(R Z2511 u50 50),Z3825⟩,⟨(R Z908 u50 50),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u56 Z2811 56),Z4028⟩⟩,⟨⟨Z87,(R u85 Z1111 85),Z2112,(R Z3210 u122 122)⟩,⟨Z386,(R u91 Z1368 91),Z2361,Z3501⟩,⟨(R (R Z616 u75 75) u80 80),(R u32 Z1620 32),(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),(R Z2856 u120 120),Z4082⟩⟩,⟨⟨Z147,(R u85 Z1166 85),Z2170,(R Z3258 u123 123)⟩,⟨Z459,Z1436,(R Z2403 u48 48),Z3613⟩,⟨(R u78 Z716 78),(R u36 Z1723 36),(R u36 Z2655 36),Z3938⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1935 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4159,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨(R Z191 u100 100),(R (R Z1230 u96 96) u120 120),Z2259,Z3328⟩,⟨Z499,Z1507,(R u112 Z2467 112),Z3754⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u101 (R u85 Z2746 85) 101),Z4011⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1078 21),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z333,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3470⟩,⟨Z576,(R u32 Z1562 32),(R u114 Z2579 114),Z3868⟩,⟨Z923,(R u37 Z1876 37),(R u56 Z2815 56),Z4033⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3231⟩,⟨(R Z403 u80 80),(R (R u91 Z1389 91) u123 123),(R u112 Z2367 112),Z3517⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2626,Z3920⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4090⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z473,(R u21 Z1452 21),(R u112 Z2411 112),Z3641⟩,⟨(R (R u78 Z721 78) u80 80),(R u114 Z1757 114),(R u56 Z2665 56),Z3983⟩,⟨Z1021,(R u101 Z1939 101),(R u121 Z2942 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1996 101),(R u57 Z3124 57)⟩,⟨(R (R Z272 u5 5) u14 14),(R Z1256 u27 27),(R u112 Z2268 112),Z3415⟩,⟨(R u78 Z503 78),Z1518,(R u112 Z2478 112),Z3769⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1815 u100 100),(R u56 Z2769 56),Z4015⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R u57 Z2076 57),Z3186⟩,⟨(R u79 Z344 79),Z1326,Z2346,Z3488⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1595 79),(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨(R u114 Z927 114),(R u37 Z1882 37),Z2832,Z4040⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1142 21),Z2156,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u112 (R u78 Z2371 78) 112),Z3524⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1672 1) 37),(R Z2641 u123 123),Z3926⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4094⟩⟩,⟨⟨Z158,(R u32 Z1187 32),Z2198,(R u112 Z3302 112)⟩,⟨(R Z480 u14 14),(R Z1470 u157 157),(R u112 (R u79 Z2415 79) 112),Z3665⟩,⟨(R u79 Z766 79),(R u36 Z1770 36),(R u114 Z2677 114),Z3991⟩,⟨Z1026,Z1958,Z3052,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4149,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1037,(R u37 Z1970 37),(R (R Z3099 u122 122) u123 123)⟩,⟨Z172,(R u56 (R u32 Z1197 32) 56),(R (R Z2221 u75 75) u123 123),Z3320⟩,⟨Z489,(R u85 Z1488 85),(R u79 Z2421 79),Z3743⟩,⟨(R (R u79 Z774 79) u80 80),Z1782,(R u37 (R u21 Z2710 21) 37),Z3998⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1066 85),Z2011,(R u121 Z3143 121)⟩,⟨Z289,(R u121 (R u91 Z1277 91) 121),(R u37 Z2284 37),Z3425⟩,⟨Z521,(R u78 Z1543 78),(R u112 (R Z2486 u80 80) 112),Z3817⟩,⟨Z897,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2799,Z4023⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1108 85),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨(R Z378 u136 136),(R Z1338 u122 122),(R u112 Z2356 112),Z3496⟩,⟨(R (R Z613 u75 75) u80 80),(R u32 Z1608 32),Z2594,Z3908⟩,⟨Z942,(R u101 Z1891 101),(R Z2853 u120 120),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),(R Z2167 u122 122),Z3247⟩,⟨(R u65 Z441 65),(R u91 Z1429 91),Z2382,Z3602⟩,⟨(R u78 Z706 78),(R u101 (R u65 Z1703 65) 101),(R u56 Z2652 56),Z3934⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z2926 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4156,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,(R u37 Z1974 37),(R Z3103 u123 123)⟩,⟨Z179,(R u56 (R u32 Z1202 32) 56),Z2253,Z3325⟩,⟨(R u78 Z496 78),Z1500,(R u79 Z2427 79),Z3749⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1808,(R u101 (R u85 Z2736 85) 101),Z4006⟩⟩,⟨⟨(R u1 Z39 1),(R u85 (R Z1075 u69 69) 85),(R u112 Z2046 112),Z3158⟩,⟨Z300,Z1296,(R u101 Z2304 101),Z3446⟩,⟨Z566,(R Z1548 u96 96),(R u121 (R u114 Z2516 114) 121),Z3854⟩,⟨Z920,(R u37 Z1873 37),(R u56 Z2812 56),Z4029⟩⟩,⟨⟨Z88,(R u85 Z1112 85),Z2117,Z3211⟩,⟨(R Z400 u80 80),(R u91 Z1369 91),(R u78 Z2362 78),Z3503⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2616 u59 59) u179 179),Z3915⟩,⟨(R Z960 u27 27),(R u101 Z1896 101),(R u56 Z2862 56),Z4083⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1167 85),Z2183,(R Z3259 u123 123)⟩,⟨Z462,Z1440,(R (R Z2404 u15 15) u48 48),Z3632⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1727 36),Z2656,Z3939⟩,⟨Z1016,(R u101 Z1936 101),(R u121 Z2939 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1053 21),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨(R Z192 u100 100),Z1235,(R u112 Z2261 112),Z3352⟩,⟨Z500,(R u32 Z1511 32),(R u112 Z2472 112),Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1812 u100 100),Z2753,Z4012⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1080 21),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3471⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),(R u114 Z2580 114),Z3895⟩,⟨(R u114 Z924 114),(R u37 Z1878 37),(R u56 Z2816 56),Z4036⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1131 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u112 (R u78 Z2368 78) 112),Z3519⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2627,Z3921⟩,⟨(R u91 Z970 91),Z1905,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4091⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨Z474,(R u21 Z1458 21),(R u112 (R u79 Z2412 79) 112),Z3649⟩,⟨(R (R u78 Z723 78) u80 80),(R u114 Z1758 114),(R u56 (R u36 Z2666 36) 56),Z3984⟩,⟨Z1022,(R u101 Z1940 101),(R u121 Z2943 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u101 Z1997 101),Z3129⟩,⟨(R u78 Z284 78),(R u121 (R u91 Z1265 91) 121),(R Z2273 u100 100),Z3417⟩,⟨(R u78 Z504 78),(R Z1525 u14 14),(R u112 Z2482 112),Z3773⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1819 36),(R Z2778 u50 50),Z4016⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1103 85),(R u57 Z2080 57),Z3192⟩,⟨(R u79 Z346 79),Z1328,(R Z2350 u48 48),Z3489⟩,⟨Z605,(R u91 (R u79 Z1596 79) 91),(R (R u114 Z2589 114) u122 122),Z3901⟩,⟨(R u114 Z928 114),(R u37 Z1885 37),Z2849,Z4043⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1143 21),Z2158,Z3239⟩,⟨(R u1 Z414 1),(R u91 Z1422 91),Z2372,Z3525⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1677 1) 37),(R Z2642 u123 123),Z3927⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4097⟩⟩,⟨⟨(R u36 Z159 36),(R u56 Z1189 56),Z2201,(R (R Z3312 u96 96) u120 120)⟩,⟨(R Z481 u14 14),(R u85 Z1475 85),(R u112 Z2416 112),Z3666⟩,⟨(R u79 Z770 79),(R u36 Z1771 36),Z2682,Z3992⟩,⟨Z1029,(R u37 Z1959 37),Z3095,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4151,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u37 Z1971 37),(R (R Z3100 u122 122) u123 123)⟩,⟨Z173,(R u32 Z1199 32),(R (R Z2222 u75 75) u123 123),Z3321⟩,⟨(R u78 Z491 78),(R u85 Z1490 85),(R u79 Z2424 79),Z3745⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1784,(R u37 (R u21 Z2716 21) 37),Z4003⟩⟩,⟨⟨Z35,(R u85 Z1068 85),(R u56 (R u36 Z2017 36) 56),(R u121 Z3144 121)⟩,⟨(R u78 Z290 78),Z1288,(R u37 Z2287 37),Z3427⟩,⟨(R (R Z533 u15 15) u27 27),Z1544,(R u112 (R Z2487 u80 80) 112),Z3818⟩,⟨Z900,(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2803 u120 120),Z4024⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨(R Z379 u136 136),(R Z1339 u122 122),(R u112 Z2358 112),Z3498⟩,⟨(R (R Z614 u75 75) u80 80),(R u32 Z1609 32),Z2607,Z3911⟩,⟨Z943,(R u101 Z1892 101),(R Z2854 u120 120),Z4049⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1158 85),(R Z2168 u122 122),Z3251⟩,⟨(R u65 Z450 65),(R u91 Z1430 91),Z2394,Z3608⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1704 65) 101),(R u56 (R u36 Z2653 36) 56),Z3935⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1933 101),(R u57 Z2927 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4157,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R Z1983 u167 167),Z3105⟩,⟨Z181,Z1214,(R u112 Z2255 112),Z3326⟩,⟨(R u78 Z497 78),(R u32 Z1501 32),(R u79 Z2428 79),Z3752⟩,⟨Z830,Z1809,(R u101 (R u85 Z2742 85) 101),Z4007⟩⟩,⟨⟨(R u1 Z40 1),Z1076,(R u112 Z2052 112),Z3167⟩,⟨(R u79 Z331 79),Z1305,(R u101 Z2316 101),Z3447⟩,⟨Z567,Z1553,(R u114 Z2574 114),Z3865⟩,⟨Z921,(R u37 Z1874 37),(R u56 Z2813 56),Z4031⟩⟩,⟨⟨(R u1 Z90 1),Z1128,Z2135,Z3225⟩,⟨(R Z401 u80 80),(R u91 Z1372 91),(R u78 Z2365 78),Z3505⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3916⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R u56 Z2863 56),Z4084⟩⟩,⟨⟨Z149,(R u85 Z1168 85),Z2188,(R Z3260 u123 123)⟩,⟨Z463,(R Z1446 u96 96),(R (R Z2406 u15 15) u48 48),Z3635⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1737 u50 50),(R u36 Z2657 36),Z3981⟩,⟨Z1017,(R u101 Z1937 101),(R u121 Z2940 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨(R Z193 u100 100),(R u57 Z1242 57),(R u112 Z2262 112),Z3372⟩,⟨Z501,(R u32 Z1513 32),(R u112 Z2473 112),Z3757⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1813 u100 100),(R u56 Z2767 56),Z4013⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1081 21),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3473⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),(R u114 Z2583 114),Z3898⟩,⟨(R u114 Z925 114),(R u37 Z1879 37),Z2823,Z4037⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1133 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z405 u80 80),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u112 Z2369 112),Z3521⟩,⟨(R u78 Z650 78),Z1659,Z2630,Z3922⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4092⟩⟩,⟨⟨(R u36 Z156 36),Z1180,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u112 Z3293 112)⟩,⟨Z475,(R u21 Z1462 21),(R u112 Z2413 112),Z3661⟩,⟨(R u79 Z764 79),(R Z1760 u100 100),(R u36 Z2667 36),Z3989⟩,⟨Z1024,(R u101 Z1941 101),(R u121 Z2944 121),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1062 85),(R u101 Z1998 101),(R u121 Z3132 121)⟩,⟨Z285,(R u121 Z1268 121),Z2276,Z3418⟩,⟨Z505,(R u78 Z1532 78),(R u112 (R Z2483 u80 80) 112),Z3774⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1822 36),(R u114 Z2796 114),Z4017⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1104 85),(R u121 Z2093 121),Z3193⟩,⟨(R Z349 u69 69),Z1331,(R (R Z2351 u14 14) u48 48),Z3491⟩,⟨Z606,(R u91 Z1597 91),(R (R u114 Z2591 114) u122 122),Z3904⟩,⟨(R u114 Z929 114),(R u37 (R Z1888 u5 5) 37),Z2850,Z4044⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1144 21),Z2161,Z3241⟩,⟨(R u1 Z420 1),(R u91 Z1423 91),(R u78 Z2373 78),Z3557⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1678 1) 37),(R Z2644 u123 123),Z3929⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),(R u57 Z2923 57),Z4098⟩⟩,⟨⟨(R u36 Z160 36),(R u56 (R u32 Z1191 32) 56),(R Z2217 u123 123),Z3317⟩,⟨(R Z484 u14 14),(R u85 Z1481 85),(R u112 (R u79 Z2417 79) 112),Z3668⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u36 Z1773 36),(R u114 Z2688 114),Z3995⟩,⟨Z1033,(R u37 Z1960 37),Z3096,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4152,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,(R u37 Z1972 37),(R (R Z3101 u122 122) u123 123)⟩,⟨Z175,(R u56 (R u32 Z1200 32) 56),(R u112 Z2250 112),Z3322⟩,⟨(R u78 Z492 78),(R u85 Z1493 85),Z2425,Z3746⟩,⟨(R u79 (R Z776 u75 75) 79),Z1785,(R u37 (R u21 Z2719 21) 37),Z4004⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1069 85),(R u56 (R u36 Z2023 36) 56),(R u121 Z3150 121)⟩,⟨(R u78 Z293 78),Z1293,(R u37 Z2290 37),Z3428⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1545 78),Z2488,Z3823⟩,⟨(R Z906 u50 50),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2806,Z4027⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1110 85),(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨Z383,(R Z1340 u122 122),(R u112 (R u78 Z2359 78) 112),Z3500⟩,⟨(R Z615 u75 75),(R u32 Z1614 32),Z2613,Z3912⟩,⟨Z946,(R u101 Z1894 101),(R Z2855 u120 120),Z4081⟩⟩,⟨⟨Z141,(R u85 Z1159 85),(R Z2169 u122 122),Z3252⟩,⟨(R Z455 u75 75),Z1434,Z2399,Z3610⟩,⟨(R u78 Z714 78),Z1712,(R u56 Z2654 56),Z3937⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z2928 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨Z184,Z1220,(R u112 Z2256 112),Z3327⟩,⟨(R u78 Z498 78),(R u32 Z1504 32),(R u112 Z2466 112),Z3753⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u101 (R u85 Z2745 85) 101),Z4008⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1077 21),(R (R Z2060 u100 100) u120 120),Z3178⟩,⟨Z332,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3469⟩,⟨Z570,(R u32 Z1557 32),(R u114 Z2577 114),Z3866⟩,⟨(R u114 Z922 114),(R u37 Z1875 37),(R u56 Z2814 56),Z4032⟩⟩,⟨⟨(R u1 Z91 1),Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3227⟩,⟨Z402,(R u91 Z1378 91),(R u112 Z2366 112),Z3506⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3917⟩,⟨(R u91 Z967 91),(R u101 Z1901 101),(R u56 Z2872 56),Z4089⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨Z469,(R u21 Z1449 21),(R u112 Z2409 112),Z3639⟩,⟨(R (R u78 Z720 78) u80 80),(R u114 Z1755 114),(R u56 (R u36 Z2664 36) 56),Z3982⟩,⟨Z1020,(R u101 Z1938 101),(R u121 Z2941 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4165,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨Z247,(R u57 Z1245 57),Z2265,Z3412⟩,⟨(R u78 Z502 78),(R u32 Z1515 32),(R u112 Z2475 112),Z3765⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1814 u100 100),(R u56 Z2768 56),Z4014⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1083 21),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z343 79),Z1325,Z2335,Z3475⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1592 91),(R u114 Z2586 114),Z3899⟩,⟨Z926,(R u37 Z1880 37),Z2824,Z4039⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1140 21),Z2152,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z406,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u112 (R u78 Z2370 78) 112),Z3522⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1666 1) 37),Z2639,Z3923⟩,⟨Z972,(R u37 Z1907 37),(R (R u56 Z2882 56) u184 184),Z4093⟩⟩,⟨⟨(R u36 Z157 36),Z1182,Z2197,(R u112 Z3296 112)⟩,⟨Z479,(R u21 Z1464 21),(R u112 Z2414 112),Z3663⟩,⟨(R u79 Z765 79),Z1765,(R u114 Z2675 114),Z3990⟩,⟨Z1025,Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1064 85),(R u101 Z2000 101),(R u121 Z3137 121)⟩,⟨(R u78 Z287 78),(R u121 Z1271 121),(R u37 Z2278 37),Z3422⟩,⟨Z509,Z1533,(R u112 (R Z2484 u80 80) 112),Z3814⟩,⟨Z883,(R u36 Z1825 36),(R u114 Z2797 114),Z4020⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1106 85),(R u121 Z2096 121),Z3199⟩,⟨Z353,(R Z1336 u122 122),(R (R Z2353 u14 14) u48 48),Z3493⟩,⟨Z607,(R u91 (R u79 Z1598 79) 91),(R (R u114 Z2592 114) u122 122),Z3905⟩,⟨Z930,(R u101 Z1889 101),Z2851,Z4045⟩⟩,⟨⟨(R u65 Z126 65),(R Z1154 u151 151),(R Z2164 u122 122),Z3245⟩,⟨(R u65 Z437 65),(R u91 Z1424 91),(R u78 Z2374 78),Z3559⟩,⟨(R u78 Z704 78),(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3930⟩,⟨Z985,(R u37 Z1913 37),(R u57 Z2924 57),Z4099⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1193 32),(R (R Z2219 u75 75) u123 123),Z3318⟩,⟨(R u78 Z486 78),(R u85 Z1482 85),(R u112 (R u79 Z2418 79) 112),Z3670⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1774 36),(R (R Z2698 u100 100) u120 120),Z3996⟩,⟨Z1035,(R u37 Z1961 37),Z3097,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
