import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2695792 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 876611) (lf 57349) (lf 57349)) (lf 7449468967) (lf 6510223377) (lf 2039929)) (node (lf 112711552868493) (lf 103366241173668) (lf 68725718605909) (lf 3350935)) (node (lf 14765490316) (lf 516151) (lf 59380406698052) (lf 3228003)) (node (lf 1384489) (lf 745539) (lf 139104396091565) (lf 1335382))) (node (node (node (lf 1597575) (lf 131955623329876) (lf 1597575) (lf 1597575)) (lf 3288719401) (lf 6107603027) (lf 16980598971)) (node (lf 2951695242168969052168) (lf 1107986675685277862) (lf 15101305045) (lf 3178785)) (node (lf 1368227) (lf 1597507) (lf 127008828350631) (lf 3219847)) (node (lf 128104984289417) (lf 7315529805) (lf 1080995317913600174) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 990910679573217476) (lf 141304224653501)) (node (lf 14161240211) (lf 4501284810151336230938) (lf 12913153249393756520526) (lf 3162411)) (node (lf 95119098552453) (lf 55531042086981) (lf 136904835899561) (lf 131951059927056)) (node (lf 1532077) (lf 1695823) (lf 132507057856721) (lf 116560312827956))) (node (node (node (lf 1122313) (lf 16644923512) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 136354476007636) (lf 141304224751841)) (node (lf 14497022088) (lf 8389107765) (lf 123709890961617) (lf 3162443)) (node (lf 30239321546759) (lf 127007486173319) (lf 1941613) (lf 1925278)) (node (lf 12685025453) (lf 13893165199) (lf 679987) (lf 15436529718)))) (node (node (node (node (lf 155655) (lf 16107044931) (lf 155655) (lf 155655)) (lf 11879702695) (lf 132506252353743) (lf 1153058410315186392)) (node (lf 918828891648401540) (lf 34638307680279) (lf 68725718556749) (lf 3227925)) (node (lf 104464276209806) (lf 105015911309471) (lf 59380406452260) (lf 3195245)) (node (lf 22542538801160) (lf 1679555) (lf 130307497500845) (lf 15302156388))) (node (node (node (lf 1089541) (lf 15301640278) (lf 1089541) (lf 1089541)) (lf 3288703017) (lf 14698586323) (lf 68727732019293)) (node (lf 936828446616682632) (lf 12416639157) (lf 14832804045) (lf 3293473)) (node (lf 29140078370853) (lf 811075) (lf 8781695141208057757862) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 6241755149) (lf 62129856946225) (lf 11274993704))) (node (node (node (lf 2617319431) (lf 15772450916) (lf 2617319431) (lf 2617319431)) (lf 797232803100295312) (lf 120960776315076) (lf 1153060609606910140)) (node (lf 1243022085866012676) (lf 16845873339) (lf 122610177917086) (lf 3309867)) (node (lf 125905424130181) (lf 125908377247941) (lf 1117020816129425576) (lf 1335454)) (node (lf 1925295) (lf 6375989319) (lf 132506789224625) (lf 15436513332))) (node (node (node (lf 2751602697) (lf 138554572243056) (lf 2751602697) (lf 2751602697)) (lf 1482805) (lf 8255168603) (lf 141304157634784)) (node (lf 14698143899) (lf 12685107381) (lf 1153045214564942040) (lf 3293515)) (node (lf 96218610196615) (lf 5436399625) (lf 68727060930637) (lf 11274616867)) (node (lf 11611185293) (lf 8781650092566125265038) (lf 2023635) (lf 136351656640566)))) (node (node (node (node (lf 548883) (lf 16912449603) (lf 548883) (lf 548883)) (lf 12819226791) (lf 123709085556881) (lf 1153058409375531192)) (node (lf 96217938927759) (lf 34088551858198) (lf 123709890978005) (lf 3162391)) (node (lf 6509830161) (lf 4228358193) (lf 130307497435301) (lf 3211631)) (node (lf 101716168335525) (lf 1794255) (lf 1957999) (lf 1335403))) (node (node (node (lf 2483200005) (lf 16107044950) (lf 2483200005) (lf 2483200005)) (lf 62125695672337) (lf 1744981) (lf 68727664902204)) (node (lf 1204243) (lf 16711622839) (lf 1826911) (lf 3260709)) (node (lf 55528088969221) (lf 1859779) (lf 132506789404901) (lf 13087408144)) (node (lf 385069) (lf 14027432077) (lf 62129655382064) (lf 11275165736))) (node (node (node (lf 4765048839) (lf 1884267) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 51682885648454) (lf 8255299679)) (node (lf 1252030384766599174) (lf 12550824091) (lf 53332689952801) (lf 3309875)) (node (lf 125906229436549) (lf 1026937276964839618) (lf 893035) (lf 1294403)) (node (lf 3288703013) (lf 7449731087) (lf 9445818464107209818288) (lf 136351522422836))) (node (node (lf 11342520455) (lf 32988906012708) (lf 14967070931) (lf 3187075)) (node (lf 12684845197) (lf 139100905971885) (lf 1859683) (lf 3178845)) (node (lf 127004935774343) (lf 4698177544) (lf 68726792429613) (lf 12214255651)) (node (lf 15906218125) (lf 62128917192783) (lf 2056371) (lf 704579)))) (node (node (node (node (lf 1335429) (lf 125358553464916) (lf 1335429) (lf 1335429)) (lf 16040583343) (lf 1008921229322190992) (lf 8389615675)) (node (lf 113810124955783) (lf 105015642841255) (lf 14832853205) (lf 3293463)) (node (lf 319523) (lf 4161241136) (lf 1062975421309026468) (lf 3309935)) (node (lf 128104447402121) (lf 1053962173398220994) (lf 132507192058063) (lf 16644333688))) (node (node (node (lf 11074084997) (lf 15436873824) (lf 11074084997) (lf 11074084997)) (lf 7583703057) (lf 46734747664404) (lf 141304224768237)) (node (lf 5570207763) (lf 16711622825) (lf 6510338135) (lf 3227943)) (node (lf 88253503491431971867082756) (lf 5167947781) (lf 132506789404841) (lf 125353990062096)) (node (lf 876603) (lf 15906611405) (lf 141303419363561) (lf 138549740404776))) (node (node (node (lf 11208351879) (lf 16913318012) (lf 11208351879) (lf 11208351879)) (lf 92484965266054652776169490) (lf 136904298930389) (lf 8188182590)) (node (lf 1769608) (lf 4094124085) (lf 53332622835744) (lf 3178821)) (node (lf 8412526040113556504708) (lf 1630279) (lf 1941739) (lf 15033679968)) (node (lf 7315234853) (lf 16040730831) (lf 1007699) (lf 116560447045686))) (node (node (lf 756683911430455428) (lf 103916265447589) (lf 9224371956933029675162) (lf 3260675)) (node (lf 12617728140) (lf 1564735) (lf 59930162520133) (lf 3342685)) (node (lf 127005875298439) (lf 630851) (lf 139104396091621) (lf 1597603)) (node (lf 4228259887) (lf 62128917192781) (lf 1126035161941164210) (lf 15301640259))))) (node (node (node (node (node (lf 155653) (lf 1925187) (lf 155653) (lf 155653)) (lf 4228243471) (lf 7583965201) (lf 141303956185305)) (node (lf 11610988677) (lf 103366442524836) (lf 53332555767885) (lf 3211529)) (node (lf 105014032031887) (lf 516143) (lf 59380406698020) (lf 3309923)) (node (lf 26940786663461) (lf 876635) (lf 132507057627309) (lf 15033172003))) (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 62125695688745) (lf 5704933395) (lf 16846119099)) (node (lf 114908697059469) (lf 1107989974287311014) (lf 139103322218701) (lf 3211553)) (node (lf 1466531) (lf 565315) (lf 131407143297191) (lf 10604380176)) (node (lf 128105521160329) (lf 6241755205) (lf 1076488969238724782) (lf 11274838056))) (node (node (node (lf 882795696314450053) (lf 138553498501216) (lf 882795696314450053) (lf 882795696314450053)) (lf 132503030833321) (lf 120960776315090) (lf 141304224522429)) (node (lf 115460667555987) (lf 12819341499) (lf 123710025195679) (lf 3195179)) (node (lf 125905692598437) (lf 46734412128261) (lf 136905372803241) (lf 136349106503696)) (node (lf 1925293) (lf 5436465223) (lf 141303419347121) (lf 12080300084))) (node (node (node (lf 22541129293831) (lf 16912449643) (lf 22541129293831) (lf 22541129293831)) (lf 12282388627) (lf 6376104027) (lf 141304224686305)) (node (lf 155037179535378) (lf 8389107757) (lf 141302345474265) (lf 3195211)) (node (lf 10846892702916925472774) (lf 113263053914246) (lf 68727060930661) (lf 16107421808)) (node (lf 11879686285) (lf 16040845519) (lf 67076786634802) (lf 12214689846)))) (node (node (node (node (lf 286727) (lf 16107724912) (lf 286727) (lf 286727)) (lf 12819243183) (lf 123709085573265) (lf 1153058410315186360)) (node (lf 87420906365063) (lf 30239992635415) (lf 12839366271999406669900) (lf 3277077)) (node (lf 122056462254222) (lf 105015642808479) (lf 130307766132933) (lf 3309933)) (node (lf 26391030841352) (lf 1794253) (lf 8855504637150434525356) (lf 1884195))) (node (node (node (lf 1409359877) (lf 1884246) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 14295916691) (lf 68727731888189)) (node (lf 936845489248256140) (lf 136901614297269) (lf 16980353237) (lf 3326241)) (node (lf 55528357437477) (lf 1614019) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 62129789829200) (lf 123156577386536))) (node (node (node (lf 4764803079) (lf 131956697071716) (lf 4764803079) (lf 4764803079)) (lf 1080961229026328744) (lf 52232641470487) (lf 1153060609606779068)) (node (lf 1243039678052057092) (lf 12819325107) (lf 1843297) (lf 3326251)) (node (lf 99517413499013) (lf 117111747289221) (lf 1117024664621465768) (lf 11275583528)) (node (lf 1925307) (lf 7449731143) (lf 9445818464107210014928) (lf 12080472116))) (node (node (node (lf 9740061023700435124228) (lf 138555109113976) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 33538661834773) (lf 6376087579) (lf 141304157569248)) (node (lf 12550627475) (lf 139100906021045) (lf 1153045214564942032) (lf 3342667)) (node (lf 127005338443943) (lf 5436383241) (lf 68727060930605) (lf 11275624488)) (node (lf 15906218149) (lf 1712209) (lf 2023603) (lf 138550679928886)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 132505178579089) (lf 2056315)) (node (lf 113810124972175) (lf 30239925518358) (lf 139103322218715) (lf 3211543)) (node (lf 158336117121040) (lf 4228358177) (lf 1062977070778040516) (lf 3244399)) (node (lf 92919941079177) (lf 1925327) (lf 7584211023) (lf 1925283))) (node (node (node (lf 4630683653) (lf 16643981398) (lf 4630683653) (lf 4630683653)) (lf 3288670225) (lf 51132995510293) (lf 68727664771132)) (node (lf 1543675923) (lf 12416622761) (lf 53332690034775) (lf 3309861)) (node (lf 29140078338053) (lf 1613893) (lf 136904835916005) (lf 116557896908816)) (node (lf 483373) (lf 14832738501) (lf 141303419363565) (lf 15771959336))) (node (node (node (lf 9597689991) (lf 1925350) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 51682885648406) (lf 8255168575)) (node (lf 1252047976952643590) (lf 16845856923) (lf 53332555735073) (lf 3178813)) (node (lf 6641602578041397330052) (lf 954875284410613892) (lf 909419) (lf 1597598)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 9445818464106941382832) (lf 138550545711156))) (node (node (lf 9731907717) (lf 32988906012692) (lf 14967070875) (lf 3195139)) (node (lf 14832328845) (lf 16980091061) (lf 13060772240729089523746) (lf 3195229)) (node (lf 100617059360903) (lf 5369282568) (lf 110016382146554406048989228) (lf 12215148598)) (node (lf 8707709976289488437388) (lf 62127843434513) (lf 1859795) (lf 1597526)))) (node (node (node (node (lf 1597573) (lf 15436775508) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 1080978823360118928) (lf 1007707)) (node (lf 113811198828687) (lf 855785096552530086) (lf 16980353243) (lf 3326231)) (node (lf 417827) (lf 4161241120) (lf 1062977070777794724) (lf 3342703)) (node (lf 101716168319113) (lf 1679437) (lf 132507192058031) (lf 16912449571))) (node (node (node (lf 13221568645) (lf 15033262176) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 414377900465750036) (lf 141304224768221)) (node (lf 3422740499) (lf 1116994424628740264) (lf 6510338127) (lf 3260711)) (node (lf 88255274378863047984037892) (lf 6778691653) (lf 136904835915945) (lf 15436218384)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 141303419363537) (lf 100067638165556))) (node (node (node (lf 13355835527) (lf 16107044971) (lf 13355835527) (lf 13355835527)) (lf 12282405043) (lf 15101272277) (lf 8188051518)) (node (lf 1769656) (lf 8389107771) (lf 53332488618016) (lf 3293509)) (node (lf 1368103) (lf 5839118407) (lf 1958123) (lf 15302115428)) (node (lf 7315365933) (lf 14027448463) (lf 1007667) (lf 12214517814))) (node (node (lf 9731940485) (lf 846777897163571364) (lf 1810525) (lf 3293443)) (node (lf 14765211788) (lf 4228341815) (lf 59930162520101) (lf 3211615)) (node (lf 6715398561535624495238) (lf 745549) (lf 132507057823949) (lf 14227767331)) (node (lf 7449485359) (lf 53331750395921) (lf 16712130791) (lf 15302418532))))) (node (node (node (node (node (lf 286725) (lf 1597547) (lf 286725) (lf 286725)) (lf 7449600047) (lf 62128917192721) (lf 141303956185273)) (node (lf 13758472325) (lf 1499191) (lf 68725987057749) (lf 3260681)) (node (lf 122606218076303) (lf 4228341815) (lf 55531914428452) (lf 3342691)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 139104127590605) (lf 15033720928))) (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 7583703087) (lf 6107619411) (lf 1135045110511911098)) (node (lf 114908697043081) (lf 1107989974220161190) (lf 15101305037) (lf 3244321)) (node (lf 1859747) (lf 581699) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 1974385) (lf 13087604776))) (node (node (node (lf 1105927) (lf 15436906596) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 118761551708356) (lf 139104127525053)) (node (lf 46732801122323) (lf 12685107379) (lf 123710025097375) (lf 3244331)) (node (lf 99517145063557) (lf 55531042021381) (lf 1117024664621465828) (lf 138548129792016)) (node (lf 1433763) (lf 6376005711) (lf 141303419314385) (lf 123157382692916))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 12550824083) (lf 8255152219) (lf 141303956250849)) (node (lf 10671579283) (lf 68723570810925) (lf 141302345441489) (lf 3244363)) (node (lf 10846928735012479320070) (lf 5436399685) (lf 62129722662989) (lf 16644292728)) (node (lf 15906250925) (lf 14966972559) (lf 2056439) (lf 15772074038)))) (node (node (node (node (lf 548871) (lf 16643981379) (lf 548871) (lf 548871)) (lf 11879702671) (lf 132505178595473) (lf 1153058410315055288)) (node (lf 96216999387271) (lf 34638307581975) (lf 12839492374438441861196) (lf 3293461)) (node (lf 122058542669978) (lf 105015844192430) (lf 130307766132901) (lf 3342701)) (node (lf 26391030824968) (lf 1925325) (lf 9298240007368015970476) (lf 1884323))) (node (node (node (lf 2483101701) (lf 876630) (lf 2483101701) (lf 2483101701)) (lf 3288702993) (lf 14698569875) (lf 68726792364093)) (node (lf 936845489248256136) (lf 12416639145) (lf 16980353229) (lf 3178789)) (node (lf 29139809902597) (lf 1630403) (lf 9076870068535266164902) (lf 100065222246416)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 62129789829168) (lf 125355600674856))) (node (node (node (lf 2617434119) (lf 136354743648356) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 47834326425623) (lf 1139548160517701820)) (node (lf 47832446984211) (lf 12819325083) (lf 53332690051153) (lf 3195187)) (node (lf 125906229502117) (lf 125907840311429) (lf 1117024664621449384) (lf 12080889908)) (node (lf 1053944579064430754) (lf 5302181903) (lf 9445818464107210014896) (lf 15772057652))) (node (node (lf 9731907719) (lf 29140480991253) (lf 14967087323) (lf 141303889133792)) (node (lf 14698111123) (lf 16980091067) (lf 1153045214564909264) (lf 3211601)) (node (lf 100616656707719) (lf 5369282628) (lf 62129722466349) (lf 12080021539)) (node (lf 12684992653) (lf 6510223439) (lf 2056419) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 14227783764) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 132506252353681) (lf 1024123)) (node (lf 113811198713999) (lf 34088551759894) (lf 15101305051) (lf 3227927)) (node (lf 1335331) (lf 4228259873) (lf 1062977070778040484) (lf 3260783)) (node (lf 101716705222823) (lf 1794243) (lf 7584210991) (lf 16107044899))) (node (node (node (lf 4630814725) (lf 16912449622) (lf 4630814725) (lf 4630814725)) (lf 7583703081) (lf 50583239802948) (lf 563017030879117372)) (node (lf 1812111379) (lf 136901614280873) (lf 6510338139) (lf 3326245)) (node (lf 55528894341157) (lf 5704884293) (lf 128108608659625) (lf 9664380944)) (node (lf 483375) (lf 15906480325) (lf 132507192107217) (lf 131952670539816))) (node (node (node (lf 11208302727) (lf 16108011632) (lf 11208302727) (lf 11208302727)) (lf 3959873587) (lf 47834259308566) (lf 7449862207)) (node (lf 14564139145) (lf 9224227824150620029082) (lf 53332622934096) (lf 3277117)) (node (lf 8412526040113757855906) (lf 1026932878448541828) (lf 876643) (lf 14228373588)) (node (lf 7315267629) (lf 14027448519) (lf 9445818463007429755056) (lf 12214362166))) (node (node (lf 11342520453) (lf 29140413874196) (lf 14698569883) (lf 3227907)) (node (lf 14832607387) (lf 16980091053) (lf 15504023779) (lf 3277149)) (node (lf 127005875364007) (lf 5369266184) (lf 110016824881924623630434348) (lf 548899)) (node (lf 1433647) (lf 6510223437) (lf 1859763) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 14227955796) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 1728595) (lf 1007675)) (node (lf 927837190414786694) (lf 9076653869361651925158) (lf 123709890928845) (lf 3195163)) (node (lf 811043) (lf 4161142816) (lf 135805726957799) (lf 3252619)) (node (lf 128104447385737) (lf 5436448837) (lf 132507191861423) (lf 16912769148))) (node (node (node (lf 11074117765) (lf 15772418144) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 50583239688212) (lf 141304224768189)) (node (lf 5570224147) (lf 4228358203) (lf 6376087639) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 5704818693) (lf 136905372803301) (lf 9664552976)) (node (lf 1433773) (lf 15906480269) (lf 141303419363505) (lf 12080144436))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 16711885013) (lf 7382745150)) (node (lf 14497022088) (lf 68723570860085) (lf 141302345490653) (lf 3293511)) (node (lf 30239724216359) (lf 5839052807) (lf 1925347) (lf 1884318)) (node (lf 3984766962290204639244) (lf 14966972615) (lf 811091) (lf 123157516910646))) (node (node (lf 11611021453) (lf 103366442524850) (lf 53332555817045) (lf 3318163)) (node (lf 14765490330) (lf 516155) (lf 55531981545509) (lf 3318163)) (node (lf 8486322024707362447522) (lf 647235) (lf 132507057823917) (lf 14228414548)) (node (lf 4228243495) (lf 62127843418129) (lf 16712130743) (lf 1884227))))) (node (node (node (node (node (lf 548869) (lf 1925315) (lf 548869) (lf 548869)) (lf 4058562945784431820814) (lf 101553901350691461298487312) (lf 141303956054201)) (node (lf 13758734477) (lf 34638307680295) (lf 68725987057741) (lf 3178773)) (node (lf 122608365592731) (lf 4228309039) (lf 486444291670442020) (lf 3178861)) (node (lf 26391030841380) (lf 1695949) (lf 139104127590573) (lf 15301640227))) (node (node (node (lf 873787397950718084) (lf 15033172054) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695688721) (lf 5839151123) (lf 2072701)) (node (lf 792713258540826760) (lf 101717107974313) (lf 16980386013) (lf 3277089)) (node (lf 1351717) (lf 680003) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 8560118009301034123428) (lf 7315628109) (lf 62129856946257) (lf 116559507521576))) (node (node (node (lf 1543577607) (lf 15301697636) (lf 1543577607) (lf 1543577607)) (lf 132503030800529) (lf 120960574963908) (lf 1153060609606910172)) (node (lf 46732801122309) (lf 12685107355) (lf 123160269373646) (lf 3260715)) (node (lf 125906229469349) (lf 97926681115943859833552900) (lf 1080992019110461608) (lf 1294371)) (node (lf 1532079) (lf 7449747535) (lf 141303419314353) (lf 125356405981236))) (node (node (node (lf 2751537157) (lf 136355548954736) (lf 2751537157) (lf 2751537157)) (lf 6863008549520194945170) (lf 6376087635) (lf 141304157634800)) (node (lf 12550660251) (lf 11658900734477227950124) (lf 1013431976714764496) (lf 3260747)) (node (lf 100617059377319) (lf 4765294601) (lf 62129722662957) (lf 16912728188)) (node (lf 12684992677) (lf 16040714383) (lf 2023651) (lf 131953610063926)))) (node (node (node (node (lf 286739) (lf 16644595832) (lf 286739) (lf 286739)) (lf 16040468655) (lf 132506252353741) (lf 1121531562716496056)) (node (lf 113809185431687) (lf 34088551858214) (lf 12839492372788973043788) (lf 3326229)) (node (lf 122058542669966) (lf 105015844126878) (lf 128108474179749) (lf 3162479)) (node (lf 97318121824421) (lf 1695939) (lf 9298226494919463764140) (lf 1925155))) (node (node (node (lf 4630585349) (lf 1925206) (lf 4630585349) (lf 4630585349)) (lf 7583703085) (lf 981901281160872082) (lf 68727664902236)) (node (lf 936845489248239752) (lf 136901614297257) (lf 9298167940976811344076) (lf 3227941)) (node (lf 55528894308389) (lf 1728707) (lf 9076870067985174806694) (lf 9664225296)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 62129789599792) (lf 15436415016))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 3691421747) (lf 52232641372183) (lf 1153060608667254972)) (node (lf 47832446984199) (lf 16845889723) (lf 53332690051105) (lf 3227955)) (node (lf 125905692565637) (lf 125908377182341) (lf 1925227) (lf 12215107638)) (node (lf 1417261) (lf 7449862223) (lf 8892402629997261095088) (lf 131953475846196))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 14832853147) (lf 3162371)) (node (lf 981886983952621714) (lf 12685058221) (lf 1153045214430691536) (lf 3260753)) (node (lf 127005875314855) (lf 43985163288584) (lf 68726792429645) (lf 12080930868)) (node (lf 15906349229) (lf 7583965263) (lf 2056403) (lf 14228676692)))) (node (node (node (node (lf 1204357) (lf 123159530176596) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 1080987069898670284) (lf 8389615707)) (node (lf 96217938911367) (lf 101717107957927) (lf 139103053766869) (lf 3277079)) (node (lf 303139) (lf 4094042145) (lf 1044961022799544484) (lf 3285391)) (node (lf 101716168335497) (lf 1925339) (lf 13503521126143666798638) (lf 16107462768))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 62125695639569) (lf 50583239802900) (lf 68726725247036)) (node (lf 3422724115) (lf 16711622837) (lf 53332690001999) (lf 3211559)) (node (lf 55528894275589) (lf 6778626117) (lf 136905372803303) (lf 123154966773776)) (node (lf 876591) (lf 13758931085) (lf 132507192107185) (lf 136350717116456))) (node (node (node (lf 13355786375) (lf 16644882552) (lf 13355786375) (lf 13355786375)) (lf 3691405331) (lf 51682885550102) (lf 8188182622)) (node (lf 1507464) (lf 1548349) (lf 53332622934048) (lf 3350935)) (node (lf 8412490009117514285188) (lf 1026937276495052932) (lf 1007723) (lf 1294422)) (node (lf 4094009381) (lf 14966989007) (lf 1007715) (lf 13087719478))) (node (node (lf 11342585993) (lf 32988905898004) (lf 16846119067) (lf 3252619)) (node (lf 14832607373) (lf 1135011022429913260) (lf 1876069) (lf 3293533)) (node (lf 127005338427527) (lf 647245) (lf 110016824868412175078228012) (lf 1335363)) (node (lf 3288719399) (lf 7583965261) (lf 1728691) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 15772319828) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 5839167571) (lf 16980599003)) (node (lf 1187857) (lf 1107989974287311026) (lf 139103322218709) (lf 3326235)) (node (lf 1351843) (lf 4026925088) (lf 128108608413863) (lf 3187075)) (node (lf 128105521225897) (lf 6241787981) (lf 131407143362735) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 121510599237829) (lf 139105067180253)) (node (lf 12013756563) (lf 4094124083) (lf 6376054863) (lf 3326247)) (node (lf 99517413531813) (lf 6778560517) (lf 132506789388457) (lf 15771762704)) (node (lf 1417379) (lf 8707854109071898083468) (lf 141303419347177) (lf 13087703092))) (node (node (node (lf 891803995215036551) (lf 16643981419) (lf 891803995215036551) (lf 891803995215036551)) (lf 12148170899) (lf 16711950553) (lf 141304224751857)) (node (lf 14497022088) (lf 4094074925) (lf 141302345490649) (lf 3342663)) (node (lf 25841275035655) (lf 12027664488512300269574) (lf 2056427) (lf 1294443)) (node (lf 11879686309) (lf 16040714439) (lf 811059) (lf 125356540198966))) (node (node (lf 13758505101) (lf 101167217918116) (lf 68725987057755) (lf 3326211)) (node (lf 120958896783500) (lf 4228309039) (lf 59930162274341) (lf 3162467)) (node (lf 8486285992611741450374) (lf 745551) (lf 139104396091597) (lf 704547)) (node (lf 3154436111) (lf 7584096337) (lf 16577781943) (lf 1884355))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa8a436c4ab0c99 0xa0a14dc29b0bd6 0xa7a151c14b05de 0x514141486f84b6) (w 0x21ce30a865a90e3 0x10d243ac41f08a5 0x142243bc62f0bb2 0x21ee2b188798676)) (q (w 0x43a43ec5d90cb5 0x71c10580ef098a 0x22061db808890ff 0x6ec183815d051d) (w 0x19dc35686c50276 0x4c33786750ce2 0x17ac2fa85269107 0x221e2148442910b))) (q (q (w 0x196c444c5db0521 0x131426183989117 0x223e2f08452911b 0x191c448c5ef0885) (w 0x225612782909127 0x9f244bc41f086d 0x3e20cdc2810336 0x1c5c35d489981ca)) (q (w 0x20942bc88188d77 0x1794323489b9042 0x227e39086e2913b 0x22863d3845b0f55) (w 0x228e15982b70f6d 0x195a452c5dd0a09 0x176432b48a78c2a 0x10e2455c4511153)))) (q (q (q (w 0x185432c48ad883e 0x1e7c15c87d0915f 0x21240e648a39146 0x22c608f813f028e) (w 0x1854459c3010cb5 0x1a76390869c916b 0x9f245bc69301a1 0x1a4c06948b98bd6)) (q (w 0x22f612782749177 0xa3a45fc02d0056 0x19320ffc20303fe 0xbe418e48c1877a) (w 0x23162bc864e9187 0x1ba233ec67d0d31 0x6ec1c286c90dfa 0x231e12f827c8d33))) (q (q (w 0xf361e683d11155 0xf460dd86810d95 0x1412365c87d08a1 0xbcc32548ab8bbe) (w 0x1ea415987c29193 0x1a5638e86949197 0x9f2466c4ab0885 0xab43dd48cf84b6)) (q (w 0xaa43d048d18f3e 0x1a6a468c8d10566 0x234e068869b8d02 0x9a46ac1df0399) (w 0x1fa2407c799101e 0x193a46bc2ad0572 0x9f246cc4ad0afe 0x59c14d48db85e6))))) (q (q (q (q (w 0x237e12d88da91bb 0x6aa470c2b50c15 0x193a471c11f0242 0x186c32d48e58ac2) (w 0x17a42fb82a091cf 0x23ae2ed865a91d3 0x10e2476c47b0c95 0x1b240dd48ef8bc2)) (q (w 0x23c625388c88d93 0x3b621680ed08f1 0x23ce2c082430ba9 0x9a47ac87d08a5) (w 0xa523a4c7490ea6 0xc0418d47538602 0x23e6127827291ef 0x23ee18082350639))) (q (q (w 0x38247ec6150c65 0x43c3ab48ff80c2 0x240e30a86309203 0x1f02482c2e111f9) (w 0xadc3dd4907856e 0xc0414749098562 0x24361da858c9217 0xf74487c473098d)) (q (w 0x1142488c10f0212 0x227c38849138972 0x245e2cb8915870a 0x22ca48cc127030d) (w 0x12e448dc90b0bb6 0x247e38e8674923b 0x1632490c0130d8a 0x248e289851703d6)))) (q (q (q (w 0x16340f281eb035d 0x249e17881cc924b 0x249a494c5610b61 0x249e13e82eb85d6) (w 0xe14009891f0dc9 0x24ae2b08630923f 0x9c2496c48709a9 0x175c281492f849e)) (q (w 0x24ce12d827e9263 0xa3a49ac5850a29 0xbd40e64937849e 0x4bc282493985da) (w 0x42c166830c9277 0x1a0433f493d821e 0x1a0612f80c28cff 0x145c0f285c31219))) (q (q (w 0xad40a38515035e 0x10d42ee85008b87 0x24fe00080c8921b 0x9f418481e70399) (w 0x250612d886f04fe 0x196a4a1c2610bf1 0x4bc0c349458c26 0x252613081cc928f)) (q (w 0x18ba4a5c41f08a1 0xc0449b494d8c2a 0x25460978508929f 0x254e3ef85630fcd) (w 0x2556104819502f5 0x1f9a4abc3ff06e5 0x15ac3184959923a 0x18c24aec2e112b7)))))) (q (q (q (q (q (w 0xffc2d8495f8b52 0x258e20284d892c3 0x10f24b2c5fb0c15 0xcec21a49678676) (w 0x19dc33a801292d3 0x19de17086328ceb 0x17342e983af0b1d 0x25b619d837092d7)) (q (w 0x4324b7c1c10c49 0x12e43ab497181ce 0x25d619d87c692e7 0x1f7a4bbc3d10e35) (w 0xe9431749798676 0x5d44a4829e92f7 0x96c13d49498242 0x98416785f892fb))) (q (q (w 0x5d409081cd1292 0x21c412f802692ff 0x5ac0e6498184fa 0x261617c86589307) (w 0x24ca490c9210375 0x100426d49878556 0x262e1ff836c9313 0x1402362c6c50375)) (q (w 0x1b941c2498d8bae 0xbbc17481cc8dcb 0x10d42ec8632931f 0x264e2f882809323) (w 0x265e17989959192 0x9f24ccc235128d 0xb5c13d499b83ce 0x2fc133499d849a)))) (q (q (q (w 0x267e03d8100817f 0x10e24d0c5870a29 0x23ac48549a38666 0x269e2418434934b) (w 0x19be338866f0025 0xe62338c41f1225 0x246428b49a981d2 0x255609089549233)) (q (w 0x25da4d5c32d06c5 0x196c102859705fa 0x12ac32749778cae 0x26be48e87d8935b) (w 0x250a4d8c24f0525 0x26024a1c1cd0c72 0x4840b582b505d6 0x5ec12d892685d7))) (q (q (w 0x24743d449278242 0x26d61a785169367 0x5442c785cf0cd5 0x9f4141825f004e) (w 0x4bc0c449b78c16 0x26ee02e89aa9373 0x2aa4dec0e501f9 0x176c31949bf80fa)) (q (w 0x270e12280aa9383 0x25fa4e2c34f0891 0x25be2f7855f12de 0x30a4bfc4b90f51) (w 0x272613189c781ca 0x185431a49cb8856 0xadc48e87c28c6b 0x117430789cd9212))))) (q (q (q (q (w 0x273e28f85fb02b6 0x29c056807f082d 0x274e0ad89cc93a3 0xd643e086710f85) (w 0x19c43ec49d5939e 0x2b439a49d7923a 0x20c44ab806100d2 0x5d432f89d70f52)) (q (w 0x56c17589270412 0xf841ea839306b2 0xbae196805d06c6 0x249e0ad891d0fd5) (w 0x79c0e682c310dd 0x96c0ba898704fa 0x27541758835124e 0x4844e983630726))) (q (q (w 0x273c02e832d0bf6 0xbac4e6860a85d7 0xbae28f85fb02b6 0x2a2493c0c1085d) (w 0x19c441a49cd80e6 0x10bc4a149cf86b2 0x10400b85151342 0x17e24a1c35106a6)) (q (w 0x98400b89d9885e 0x18e42c381cd02a6 0x255a4edc5130a2e 0x1ea4418873500d2) (w 0xac401b80d693bb 0xa6448880ee93bf 0x40431d85f904c2 0x277c090893901f2)))) (q (q (q (w 0xf842658017085e 0x1741b18391139e 0x17ec196852102ea 0x394075830e8c77) (w 0x1844ab876281d7 0xa7c075810b01ae 0x197c31d802704c6 0xf740ba8121139e)) (q (w 0x174196836307c2 0x3ae15885fb06b2 0x276c11a89471031 0x1e9c32f89431042) (w 0xe1c1c880eb104a 0xcb4090815b06c6 0x5bc0ba826900ba 0x17ec28f852105d6))) (q (q (w 0xac428f85fb0c16 0x18ee22e860e81d7 0x18ec075839306c5 0x17419685fb0562) (w 0x18406c40eb8a3e 0x26ce4d987a09287 0x275a4acc9591061 0x1f6a4e7c35902b6)) (q (w 0x18ec0ad89cf129e 0xbac28f85fb0572 0x2b439649cf81d6 0x24744ab806100d2) (w 0xf741ac89591202 0x174a480c3e107aa 0x844480891d8cbe 0x273c0bd89b30412))))))) (q (q (q (q (q (q (w 0x148c28f812102b6 0xcb41b183d501d6 0x3a407e490180ba 0x26ce0ad894e92b3) (w 0x39408449cf8fd6 0x24044e782ea93af 0x158c31740eb81d6 0x39414c89d885d7)) (q (w 0x25bc196810b1222 0x249c2fc429987c2 0x42c16680bf0c4a 0x43a480c32d1222) (w 0x25be10989278422 0x3ac4e7c4851209 0x276e459874e93b3 0xd8c1c883dd0531))) (q (q (w 0x17ec158863b0eaa 0x148428f805d065a 0xa6607586270996 0xd8c1c883e11201) (w 0x48431d881f0eaa 0x9a4265805d065a 0x5ec4b789da9203 0x17409089010572)) (q (w 0x25be1ee89ba9203 0x24024edc2b90c75 0x147c2fd829912de 0x3ac30a86270a42) (w 0x24443ab429993b2 0xae40bd82130422 0x17ec090863b0562 0x2054265851f00ba)))) (q (q (q (w 0xa664ec82990972 0xb4e16982d10bf1 0x1bea290c06101ad 0x273237dc385113e) (w 0xb1c17b489f80f6 0x25be109809c9203 0xc7a4e6c0e50215 0xadc30749d98466)) (q (w 0x274e14c89d293bf 0x26ba14cc29913a9 0x4844c7815b02ea 0x17419683630726) (w 0xa644e9863b102a 0x26da4d7c5fb0a3e 0x9c0bd814b0412 0xa0c13e825f04b6))) (q (q (w 0x18da4c0c1211302 0x19ac2e789b78ac2 0x121410482d70c4e 0xe1c1ea8981135e) (w 0x274c14c83630726 0x147c29184cb0c4e 0x3ac2fd832d00ba 0xe1c1ea8981131e)) (q (w 0x274c14c83630726 0x17419685fb0242 0x189c26585230a3e 0xae4305429981d6) (w 0x1742fd812102f6 0x195a4c0c2990a3e 0xac430549af8b2a 0xa6428f85fb13a7))))) (q (q (q (q (w 0x278625c88b493ab 0x117430449e38fb2 0x279440a89e313cb 0x2b433889dc93c7) (w 0xf542e9860b01aa 0xcb41ac85fb06c6 0x1744f182130c12 0x27544c0820902d6)) (q (w 0x17ec28f85230532 0xf844d440eb81d6 0xcb4446810f021a 0xd8e22f89de8533) (w 0x139a28fc3330891 0x148e25083dd07aa 0x140a4c0c2b1053d 0x275613a89a98bbe))) (q (q (w 0x18324eec0910159 0x199430549e388b2 0x14aa4f3c5fb0a6e 0x27a62fd853309ea) (w 0x27ae28085d70c5d 0x16824f6c05d0541 0x7a408049ef87be 0x27ce02a80de93e3)) (q (w 0x27d6070803904fd 0x19224fbc3650869 0x22343a649f98ac2 0x10e2446c7bf0f9a) (w 0x13b24fdc41f12ea 0x158c31849fd8812 0x28061ac852e93ff 0x1422501c2f910e5)))) (q (q (q (w 0x14cc3074a058ac6 0x100c1ba4a078bf6 0x872505c0691413 0x17c413e4a0d8122) (w 0x27e42844a0f8c96 0xa0c13e81270be2 0x28460ba829c93f3 0xb52509c4a70c95)) (q (w 0xccc28242d581ce 0x285e01c8282942b 0x192250cc0e701f9 0x82c46a4a1b8af2) (w 0x287602b852a91ab 0x9fa50fc5f504f5 0xebc2774a218bea 0x19fe33f80129447))) (q (q (w 0xdd2512c1e50a31 0x2440874a2780d2 0x28ae161830e9453 0xa82516c15104fd) (w 0x28be12d886f0422 0x21ba518c5ff1421 0x28bc5154a338bfe 0x266c13f4a2b90de)) (q (w 0x28d617c829a9337 0x28de11a82330e81 0x28e614d8213021d 0x100c2d84a3b8616) (w 0x28fe20a80ae947b 0x28aa520c03d0201 0x96c13e8a2f1282 0x15402c80a69457)))))) (q (q (q (q (q (w 0x291624f84429487 0x1492523c3330085 0xec2224a4989ea 0x29362f685189497) (w 0xcec4274a4f8c8e 0xf40f4815694a3 0x220601f888094a7 0x294a4b7c05912dd)) (q (w 0x4840be4a53823e 0x99e091826682fb 0x168a312c55f0c49 0xcac1a845a38ab6) (w 0x10be197842e86a3 0xd521a9c32b06a5 0xcac1ab43558656 0x5ee090817a86af))) (q (q (w 0x16820bfc12102fd 0x15642c545a18ab6 0x16362ac858c8b17 0x55a2c7c5590b1d) (w 0x47c0a94157823e 0x56608f815882a7 0x2fa0aac11f02a9 0x47c46a40bf85a2)) (q (w 0x23562ad89ee85a3 0x15d22bbc5510aed 0x15442b945758aa2 0x59608c81648ae7) (w 0x9620b1c11902c5 0xc8c1a342598236 0xd7e192835e868f 0x165a09cc1170271)))) (q (q (q (w 0x155427945978aa6 0x4ee08b813a89e7 0x233a09ec1170279 0x17f44c048cf8556) (w 0x25262ff89489303 0xf32492c5591249 0x83443f43cd897e 0x21fe5178940841b)) (q (w 0x4a441c1171105 0x19cc009467b8cf6 0x4e33c80128ce7 0x6ea33cc6c10375) (w 0x1b1c0dd46c18d86 0x1b0e36782588377 0x962363c6cd04b1 0x1b841c242598da2))) (q (q (w 0x1b3e37183848d9b 0xe12368c6e70709 0x1bac1c246e18dd2 0x1b8e38084f2870b) (w 0x13ca373c70509e5 0x1bfc27946e98e06 0x1a4638f869089e7 0x19e2375c71f0e1d)) (q (w 0x1c7c36646798e3e 0x13ce38f84f28d9b 0x1c22379c7210de5 0x1c8433946ff8e42) (w 0x1b0639086c08ce7 0x1b3a363c7210d8d 0x1c7434446cf8e42 0x1abe38e86ae8d13))))) (q (q (q (q (w 0x1b0a35cc71d0d71 0x1c7437146c38e3a 0x1ac638b86b08dc7 0x1a12380c7170e29) (w 0x1c5c37746858e2e 0x4e38b80128ddf 0x1b420ddc7170375 0x1bf434646d18e2e)) (q (w 0x1aa637e86a88d1b 0x1b7236dc6fd0db5 0x1bf437b46dd8dfa 0x19ee37e867a8def) (w 0x1ad2370c6fd0dc1 0x1b5c34f46b58dae 0x1afe36b86be8d3f 0x1aaa347c6d70d1d))) (q (q (w 0x201c01346ab8dae 0xe3e1c780268daf 0x9a197c32f004d 0x2014013432b8656) (w 0xc8619080268dfb 0x9a196c32d004d 0xe2401343318662 0xe561ca80268713)) (q (w 0x9a381c7a5004d 0x1fbc01347058ff6 0x1c3e40980268e13 0x9a38ac80b004d) (w 0x1f5c01347178fe6 0x1c7e3ff80268e3b 0x9a390c7f7004d 0x1cc401347a58f7e)))) (q (q (q (w 0x960128398804f 0xe62398c7790731 0x841cc401b8036 0xe663c987308043) (w 0x2fa36bc7930dad 0x1e4437e40bf8246 0xc863bb83208dfb 0x1b9a198c1250661)) (q (w 0x47437446e7823a 0x13ce08e84f28dd3 0x1c0a371c11d0dc5 0x1e2438247038ed6) (w 0x1c263be87088e0b 0x1c52387c79d0e1d 0x1e0438b47158f2e 0x1c763b9871c8e2f))) (q (q (w 0x1c8238fc78d0e3d 0x1dbc3d247218f0a 0x9e39380268e63 0x832393c9490535) (w 0x15042e1420d803a 0x1de609789d48b87 0x4bc3c9c8ab04e1 0x94c12889208f4b)) (q (w 0x9dc139812d0f7f 0x266c01c81568faf 0x9440747ef84fe 0x1fce430801b0042) (w 0x14aa3fbc9a904e1 0x1ffe0b787fb8bfe 0x20162bd840f0b95 0x201e2c581ef0c95)))))))) (q (q (q (q (q (q (q (w 0x110c22483b50bde 0x204e24f880b9126 0x218611c85631479 0x115c213835d0ce9) (w 0x8e418e494188a6 0x26a60a2827e9293 0xcaa403c8070c8d 0x275622484430856)) (q (w 0x9c24f7c16f0a4d 0xccc2234a55825e 0x27fc2ed8a5494af 0x82c10b80a694b3) (w 0x297611a831e94b7 0xa0c52fca530201 0x108c210891e94c3 0x298e1ff8374923f))) (q (q (w 0x177414181270a09 0x7ac2c54a65886a 0x29a62c885ac94cf 0xe12535c4b511cd) (w 0x19321f8c3f107f2 0x1fc140858b0be2 0x29b60808a5300fa 0x1b4e33c86d305cd)) (q (w 0x29be2a885530b59 0x29c608c8117030d 0x15de370870b0aed 0x135a539c2570521) (w 0x239253ac47d096a 0xee42c548e588f6 0x29e6310864a94ef 0x123a4a2c9450c95)))) (q (q (q (w 0x118c53dc6cd0de2 0x29fe020835494fb 0x2ba540c3b50502 0x176c1474a8380f6) (w 0x18742418698950b 0x197432d84d50b26 0x5841494a8794d6 0x2a2e23d84369513)) (q (w 0x1402521ca4300bd 0xca43fc88110ac6 0x18c44314a8d8646 0x27fa547c5510aae) (w 0x1fc1aa4a918c2a 0x2a5601f83549527 0x2a5e0808447076e 0x2a5a54cc6190c65))) (q (q (w 0x40452982810bee 0x2a762b1894c9537 0x2a7e0fc81fb0cb1 0x2a8619383230869) (w 0x2a8e0fc81fb0cb9 0x2a962ab85530cb1 0x154436687070ae9 0x7dc5428a9e954f)) (q (w 0xcc2844a8583f2 0x2aae0ea85749553 0x140a506c30b1419 0x7e41474aad8aaa) (w 0x46408b8188955f 0x18de0e986369563 0x2ace2b783411219 0x27aa55ac2db1531))))) (q (q (q (q (w 0x14124f5c56f073a 0x4c45544ab78066 0xe8c1d385089553 0x2aac1e8870c9573) (w 0x154c32b4aab8aa2 0x187432d4abb8aae 0x140255fc2fd157b 0x15843234ac1874e)) (q (w 0x2b162b885089587 0x12ec26c83c70cad 0x2ab62a88aac958f 0x178a564c2fd0635) (w 0x18c2565c62909f6 0xfb41b94acd931a 0x2b46020832a959f 0xa92569c69d01c5))) (q (q (w 0xc40c44ad582ea 0x94010870495af 0x75431b4ad98036 0x2b6e181831c8c6f) (w 0x136256ec1790549 0xbe432d4adf87da 0x2b4608f8ad095c3 0x2432571c2d711f9)) (q (w 0x165a572c39d0742 0x12ec32d4ae78e26 0x15442aa850095d3 0x2bb630e865895d7) (w 0x2612577c3b30085 0x56c1524af18b22 0xe741d0887695e7 0x1b84385857290ef)))) (q (q (q (w 0x165a57bc1db15eb 0xb8c4904af98e36 0x2b2616d8ac89243 0x2bee11082290d91) (w 0x2bf62cd81750a4d 0x9400d80210e2d 0x2afc34c4aff905e 0x2c0e21084349603)) (q (w 0x1fca582c6210c99 0x8540e64b078c3e 0x17b4310852b0a4a 0x2c26327864b0b02) (w 0x2aa585c2f910f9 0xecc1aa4b0d80f6 0x5c587c443088a 0x24c20680a89623))) (q (q (w 0x2c5631086489627 0x2b1258bc59b0a59 0x57c0c54ac58256 0x2c6e00d83549633) (w 0x2c7625d84b50dc9 0x136a58fc3d5082d 0x100426c43fb87f6 0x48c08f827a9643)) (q (w 0x2c9624287ea9647 0x2c9e53282d71321 0x243624285631219 0x1c52594c23f0155) (w 0x2cae42e80250042 0x222a596c6170c5d 0x8540bd488b8602 0x402597c52b0a4a)))))) (q (q (q (q (q (w 0x2440554b3180fe 0xc2c5084b33847e 0x2cd64c7827c9423 0x2cde3d682a70fbd) (w 0x2ce619b856f0a01 0xd5259dcaa10fd9 0xc8c1b64b3d876a 0xeac3f94b3f864a)) (q (w 0x2d0e17086309683 0x15ca167c2cf0c49 0x3425a2c6790e0e 0x58a5a3c0130d2e) (w 0x56c14d4b49819e 0x2d36330860c9697 0x191a5a7c5630b59 0x8e451e4b518cc6))) (q (q (w 0x117c2fe8b4c96a7 0x2d5e24f844896ab 0x2c9a5acc5790c8d 0x15450e4b278676) (w 0x2d6e4f982a0943b 0x1c0a5aec3ff09b1 0x143c0ab4b5f80da 0x288428b4b618082)) (q (w 0x9fc4cd815696c7 0x165430e869896cb 0x114432e865b0796 0x2da6214844696cf) (w 0x2dae2be814d0a29 0x2db62fd85370c15 0x3ae29280eb0a4d 0x14525b7c30b1301)))) (q (q (q (w 0x1a3c1c24b7189ea 0x14f43054b7387da 0x2dde03980d696eb 0x2de629984f50a25) (w 0x5ec0488209014d 0x2df60bc89e896f7 0x3aa5bac65f16e9 0x2dfe2fd853309ea)) (q (w 0x2e062fd85330c15 0x164c1ad83cd07a5 0x15e444e8b74879b 0x2dd64cd8b6087a7) (w 0x119e2318467086d 0xa425c1c4f50bf1 0x3a43a84b858602 0x2e261708a58970f))) (q (q (w 0x3825c5c6150bc5 0x12145504b8d80ea 0x9f412f8ad0971f 0xdc25c8c4470506) (w 0x19625c9c323064a 0x93c2f1495f92be 0x18541948327172b 0x2e662c88b7e972f)) (q (w 0x19845cdc45f09d1 0xca41938b8a973b 0x2e8622d8442973f 0x262e19183251315) (w 0x23da5d1c26f0a09 0x14025d2c64d05ae 0x2cfa5d3c3290646 0x10542754ba987d6))))) (q (q (q (q (w 0x26c0874bab8cc6 0xacc0a38282975b 0xc9c1928912975f 0x24c209801a9763) (w 0x1cc03d80a7015e 0x8d411988090e5e 0x29a5d9c21f1006 0x2ec43f84bb5847e)) (q (w 0x139a5dcc7f5176f 0xdc25ddcb3f07d6 0xc9422a4bbd80c2 0xec06c4bbf864e) (w 0xc8c1928bbc9783 0x1a14201806a977b 0x123433186f51012 0xde400680071022))) (q (q (w 0x1854342c4cb0702 0xacc3de824f0bc6 0x2f0e19483270f46 0x169434586ef080d) (w 0xdf431386670192 0xdf61bc8011000e 0x8d418c82d7133d 0xdf440886631012)) (q (w 0xaec39782690602 0x2cfc5e1818100d2 0x1804191832506e2 0xdb2377c7d50996) (w 0x1bbc5e2c4eb07d6 0x22b459d8bbd01ae 0x1fb42588323064a 0x11442588bbb08b6)))) (q (q (q (w 0x2ee43f88327064a 0x1bbc07283208ddf 0x116c59d46ef8ea2 0x6c1904bc788f6) (w 0x11ec5504bc9804a 0x2a8425087ec9543 0x43a377cbb90dde 0x3943a84aa187b6)) (q (w 0x2f365de80d89797 0x2f3e19483231275 0x111a5e8c1eb02a5 0x2f042244bd38a22) (w 0x2f56190845d0956 0x178a5ebc2b704f9 0x2f6619483270c26 0xde080803701b1))) (q (q (w 0x1fb419286710fe1 0x2f76180831897b7 0x2f860538bdf843e 0x1bbc4068bd517b5) (w 0x13141d7801a97ab 0x198422f8b9d09de 0x2e745ec8646973b 0x129c17987bd049e)) (q (w 0x198440182c701de 0x18845ce80ee858f 0x200c253864f0c96 0x2f543fa82c70cc2) (w 0x1bbc4068b870faa 0x1dc06b40ef8642 0x2e1e2fd8608858f 0x1112077cbcb01dd))))))) (q (q (q (q (q (q (w 0x1ef25cec4430766 0xc725e5c2b7172e 0x11443f84bd58466 0x117c5e580da97c7) (w 0x281c5464bcb9022 0x2f2c3ea4be58ffa 0x2ee407786ef101a 0x17ec29b860881df)) (q (w 0x2f2e2998b868ddf 0x825f3c49d0891 0x15e428a4be987ae 0x24d41a9851697d7) (w 0x16262c4815297db 0xadc5f24bef8a2e 0x20444048b970f7a 0x2ec43fa86610cca))) (q (q (w 0xc9c5c58810972f 0x1fe25f2c24f0652 0x14ec29987a31276 0x17ec19483230c12) (w 0x17ec30682b70f7a 0x24ee3f887d5172e 0x2e5e5ed845f0fe9 0x2e5a5edc24f1709)) (q (w 0x24ee49d8b9788ba 0x19725f8c2790a29 0x24ec3fe4bf38602 0x2fd62f7864a9277) (w 0x2fde23a846f0885 0x13aa5fcc3eb09a9 0xc9422884b11752 0x2edc3fa84a7064e)))) (q (q (q (w 0x1b410680ac97f7 0x73404480991752 0x4041de81f10042 0x5440187770c82) (w 0x2ff607380e9094e 0x44c16b82390631 0x1fd42538ba50c9a 0x3241278bd917fa)) (q (w 0x123437c868f0d56 0x20241808b3b0ea2 0x1c5fd8663115a 0xe041bc83230022) (w 0x2edc3fa87d501de 0x2fa2003c4310c4e 0x191c27784e9076a 0x1cbc50587a2974b))) (q (q (w 0x202406c806d00e2 0x2d5c2f78ba50cc6 0x1fb422d8bf70886 0x3bc1918803000e) (w 0x1fc45db87f5094e 0xaec134837c800f 0x13ac5e1818100d2 0x2f1c59f837107d6)) (q (w 0xc9422884b11676 0x1fb445680d7064e 0x2f343f8832308b6 0x1c4088bb70fea) (w 0x1e5de87d51276 0x60415d898f01f9 0x35c27582171786 0xfac030810d0216))))) (q (q (q (q (w 0x2cfc1b887510962 0x1ddc1928b3b1296 0x180400383231006 0x2f1c22d87ed0fe2) (w 0x22d440840ef8faa 0x24ee215844286fb 0x2c525d2c0211791 0x13143a84b158af2)) (q (w 0x2e964018ba49787 0x1d425e3c1f10b19 0x13d428b4bc98986 0x2f8e2588be297b3) (w 0xc9c1928ba909ce 0x3bc59d847b17d3 0x2fdc2508be897ef 0xc945f140ef81de))) (q (q (w 0x17bc3234be3864e 0xeac1d7844117d3 0x2fee25284e697ef 0x19845fd84b106f9) (w 0x2f921bec4a509de 0xb8c4ad4be58cc2 0x3bc1be880c92b7 0x100c2d7437d8faa)) (q (w 0x2f0c5d24bfb8472 0xdf61be84ed1792 0x2a325e1c1ef0b19 0x125423c4bfd8a66) (w 0x2ff65fe836288f3 0x20243de87fd0bf6 0xdf4330866517ca 0xdf6077880d0faa)))) (q (q (q (w 0x20243de8bfd0ff9 0x1f54274866517ca 0x1254077880d0c4e 0xdbe034836e97fb) (w 0x2ffe5d2840b0e5e 0xfac191832517fa 0xc945ff4bfd86fa 0x11e2600c3eb0646)) (q (w 0x2ff400385e50bd2 0x2ffa003c37d1802 0xfac19183250926 0x2044330837d09d2) (w 0x1e077880d000e 0x2e925fec5fb0ff9 0xdf400383d71792 0x2e9629d860e800f))) (q (q (w 0x2f943de82b50ffa 0x2f2415c860c9793 0x1e8c077880d0faa 0x3bc4068bfd000e) (w 0xae45fe860c800f 0x1e8a3eac0ef101a 0xc8c19287d506de 0x1c208872f07d6)) (q (w 0x2de4546436f86fa 0x20241b786610ffa 0x1c1d5840f075e 0x117c077880d06fa) (w 0x16ba003c0ef101a 0xb8413840ef846a 0x1694313866a86df 0x1f5615c860e86fb)))))) (q (q (q (q (q (w 0x2ba546c2b701b5 0x23125e4c41300fe 0xf642e64be585e6 0x12ac2204bfd8baa) (w 0x30062ce85cc97ff 0x2ee2601c03b06a9 0xbcc07e4007800e 0x301e158860e980b)) (q (w 0xa82604c15b0315 0x2f442894c0b84c6 0x23fc5c94bd18a2e 0x303e494864c981b) (w 0x2f32608c111063d 0x14845c94b97972e 0x189c07382f69727 0x1bcc246810101f6))) (q (q (w 0x34459d869308f6 0x11543fa845b0ea2 0x3419383251226 0xa141c083790022) (w 0x54c01e87f1000e 0x7ac5c982a9055a 0x2f3400385170a26 0x1bcc2464c1389ea)) (q (w 0x34433386930c4e 0x114423d84b109d6 0x2ea43f88b3b08aa 0xc944c587f508b6) (w 0xde4008800d064e 0x202400382850702 0x2e5c60985310de7 0x198c462498b979a)))) (q (q (q (w 0x2ea6570829a972f 0x18324c5c98b0ff9 0x11ec5614c1388ba 0x197c3054ac38a02) (w 0x1ef45e787a2982b 0x1e9260bc2a9055a 0xab43d18c1985c2 0x1fe400383231726)) (q (w 0x127c2204c1b9316 0x1e8c15680de983b 0x1fe40038bbd179e 0x1a142754bbd9316) (w 0x2cfc23d84b107d6 0x2cec5e7845106e2 0x306c1918327064a 0x1fd45de845b0fe2))) (q (q (w 0x1a164c587f9176e 0x9fa59dc16f0541 0xca41918505024e 0xaa412d898b0ff2) (w 0x1a1600386850f7a 0x18ea06ec03b01b9 0x2ee24c5c5fd0562 0x2ef66068bb788b6)) (q (w 0xc7a5e7c5ff0ff9 0x134433e8ab515f6 0x2efc22880d1099a 0x2f3422d87f50fe2) (w 0x1ef43d182e1167e 0xc945de82a9055a 0x344008775064e 0x2ef600382850022))))) (q (q (q (q (w 0x2f8c24f8bb71775 0x2ede5dc8bbd1022 0x9fa5dcc5371829 0x305c5c94bbb828e) (w 0x3445df4bbd800e 0xa14008800d0fe2 0x12343788691000e 0xc8c21a838106f2)) (q (w 0x465db87ed064e 0x61c1c0c6b902c9 0xbf4136895b0d8a 0xc645cf86150606) (w 0x344008775046a 0x10e415687a3050a 0xc9c5db87ed0646 0xaa43de801105c2))) (q (q (w 0xa92006c0071726 0x445cf824d179e 0xc825e7c2f9000e 0x56c02c81871766) (w 0x43c07480e5179e 0xbe43a88be3021a 0x2e7c13682ad0f46 0x1ef419184390022)) (q (w 0x1fb40038b930552 0x2d12190c327176e 0xc8418c82210452 0x2e7c30a82510c62) (w 0x1e8c1bc88010eea 0x441708bbd055a 0x1c5c982a90f7a 0x7a40a9400d801a)))) (q (q (q (w 0x145408080410023 0xc7c27a853105ae 0x1bcc26985790ffa 0xab43428bcd167e) (w 0xaa4191843508f6 0x2edc3f68b8f1022 0x2e4c1588bbd0ff2 0xc86003800d064e)) (q (w 0x1f401f81530a29 0x1ff405784f50a62 0x1a1406a8b3f07d6 0x8d44048579043e) (w 0x8cc3978b8f1022 0x1fe415687a30642 0x2edc3f6800d177a 0x2f340038b930552))) (q (q (w 0xc86153827c801b 0xde615381471265 0x8400d80250e11 0x1fc07d44d3903e) (w 0x83c2d04685894a 0x51c12e827a8de7 0x166c11e85cc84f7 0x6b2397c64f1272)) (q (w 0xa723a8c16b047a 0x107c22a47758bfe 0x20064d585288fdb 0x2cfe1d384630709) (w 0x2d1618283070d31 0x54a5c9c48509ad 0x144c0f38b9f8082 0x17b45dbc5151767))))))))) (q (q (q (q (q (q (q (q (w 0x197c2bc88c50c8e 0x2f3627a87fe977b 0xfdc31783a306d9 0x4443914bcf8ad2) (w 0x73449c8b0497c7 0x314063867e960b 0x26462428990981b 0x73260bc42b0d01)) (q (w 0x6c5954c1b8586 0x1efc1394b2b90ba 0x307e17286328f7f 0x2d1a610c46101b5) (w 0x9dc1278253006a 0x2f325a3c43304e6 0x2a2409d4bcd8a6a 0x1b1433d86af019e))) (q (q (w 0x71c17b4c238d92 0x14422a4c25837a 0xdba613c0cf0526 0x36a614c1170236) (w 0x242c3b84c2b8562 0x30b608d81191856 0x1dfc3bd841f0bc5 0x46c30a8c2d08ba)) (q (w 0x2ac43b44c2f823a 0x35c3928061058e 0xffc25c84d90222 0x197c3ca86070efe) (w 0x1c966168c2f0f36 0x1c943c1845f1859 0x1e3c08a898e8e4b 0x1e3e17c8980822b)))) (q (q (q (w 0x1112538c23514e1 0x11ec47e4ab188ba 0x30be19d8504985b 0x111a618c11d022e) (w 0xc2c14d4a15942a 0x9f408a81671867 0x4563a382a704b6 0x6223a3c4150159)) (q (w 0x1da408b81190a42 0x114a08ac2a9022a 0x4644854c359152 0x4543b88c378236) (w 0x30e62fb827e822b 0x268261dc53b0f15 0x14dc3c54c3d829a 0xb5c3264c3f8f2a))) (q (q (w 0x310e1d2836c9883 0x30fa622c3b506a5 0x17ac13f4c3f94e2 0x185425c8656988f) (w 0x312e2b986309893 0x225a626c2b3058d 0x5ac58b4c4f890a 0x14a41ea8800962f)) (q (w 0x314e1ef89aa98a3 0x1c406b4c558a4e 0x454614876c98af 0x316620e84429853) (w 0x316e2fd85370c75 0x184262ec94f0ee1 0x30c43c34c5f88be 0x162a630c66316b2))))) (q (q (q (q (w 0x3152631c3bd03e2 0x17fc5e684f50a6a 0x30c43c5878702de 0x29c43b482ad18ae) (w 0x31843ca894f0ee2 0x30a43cd8119094e 0x47408d85e30c26 0x1e2e20f81150eda)) (q (w 0x622618c4311841 0x118406c4c6180c2 0x3184633c43118cb 0x1da43c581170232) (w 0x31841568c5c98c3 0x1db43c581191862 0x46c13a4119822a 0x1e2e08a876d022e))) (q (q (w 0x182a62ec4b909a9 0x30ee2fe82af1876 0x1dc44e9c5fd13a5 0x1da461f8119186e) (w 0x46461b87711876 0x2d5208cc1190e4a 0x12ac32547258562 0x17bc2234b5585ae)) (q (w 0x301e2fe8c069877 0x291261fc23b13b9 0x2fd622d849f17ea 0xccc2b085070f0d) (w 0x12ac223864f118a 0x47408b8b550bde 0x1e6c08c877b05ae 0xc4c5ae45079852)))) (q (q (q (w 0x2d5430984b90cb6 0x4643bd8c290f36 0x46c13885070f2a 0x141e08a876d022e) (w 0x2fd23c3c3d709dd 0x141c3c1827105ae 0x30a43cd81170236 0x4543b681190ef6)) (q (w 0x2fd622d80da8a0f 0x1da415681190ef6 0x1e6c331879514e2 0x141c61b87711852) (w 0x1da630d85e28a0f 0x47608e811b084a 0x1dc618980d111e9 0x12e4007800b09b2))) (q (q (w 0x1e561cf848e8ef7 0x1dec3ca877109ad 0x1a4437c84b9023a 0x9c406586870d1e) (w 0x30dc28387830f16 0x3c00580050236 0x1db408c8c29022e 0x17644894005822a)) (q (w 0x16c2005cac70786 0x4561d3800f873e 0x23f208bc26105a9 0xb844814119890a) (w 0xb5c472411b8ac6 0x141e0f08248823b 0x12b4348c04106a5 0x17b432785150a26)))))) (q (q (q (q (q (w 0x1841ba476d9436 0x3a431285f88ee3 0x1dfa05fc2d3017e 0xca43744005800a) (w 0x1b8e19486e28dd3 0x13ca373c3290dcd 0xef45e343298652 0x3ae2fd80ea89e7)) (q (w 0x2fda3bdc5ff1421 0x17ec5c1477f875a 0xf4e32f83d28f07 0x2cfa3a8c5390ea1) (w 0xacc5dd478b8aa2 0x239629c8b168f37 0x221a508c2ad18ad 0x12245594497892e))) (q (q (w 0x8361c8820c910f 0xf322bbc5510aed 0x14e439743cd897e 0x14a42f3852c8e5f) (w 0x14b612f879a8a53 0x2b923cdc42b1621 0x14f45de4a71873e 0x27ae1cf89ea9567)) (q (w 0xf3243bc48910ed 0x4bc45e43cd87de 0x11f4241838495cb 0x2c5e2538be49623) (w 0x193c4ca85ef17a5 0x2cfe17984ab0c96 0x17bc22380411679 0xbcc46489950c9e)))) (q (q (q (w 0x4744a84b838956 0x40208ec7a512d2 0x2ef63278bbb98c6 0x178a5e3c3670a09) (w 0xa2433f8bd38dce 0x114c439835d019a 0x14142800708a2 0x10d420f833b067a)) (q (w 0x4dc13a4289883e 0x2fde20f896897cb 0x30a62fe82af0c15 0x30de2c082450ba9) (w 0x2322630c59901d5 0x3052464c61f0936 0x15e43b64c638a86 0x2dd413f476d8cbe))) (q (q (w 0x18342f485eb088a 0x1a425bac45d056e 0x31ae28a8c698766 0x25a421c8c0d1621) (w 0x150c6144c6d800a 0xaf415f828e98df 0x104287835498e3 0xdb420e8a568a1f)) (q (w 0x212456c4c7388a2 0x1604178864e95b3 0x31de37086e898eb 0x6aa63cc2b304f9) (w 0xa4a63dc07102da 0x10d263ec0cd04ae 0x248263fc48912f6 0x10dc21a86330066))))) (q (q (q (q (w 0x1a1c0644921800a 0x3082640c0050cde 0x74409e4c838566 0x321e1aa8446990b) (w 0x8400d8025004d 0x1e1c2744c898e7e 0x3340678c808f0f 0x3236253864c9917)) (q (w 0x16ba647c4a509d5 0x15da648c1f70402 0x324e2d585af03aa 0x18ca190c25b0641) (w 0x19ac6094c9585c6 0x85c0f68c1a9827 0x43408580fb01fa 0xa3c02680d283db))) (q (q (w 0x159c34c40d38522 0x142828503074a 0x186c25e86569837 0x22264448658992f) (w 0x1a62545ca8b09cd 0x326600284bd097e 0x135a64dc5f3088d 0x25da64ec4d9073e)) (q (w 0x145434977800a 0x1f5e00287d6950f 0x4a337c0050cdd 0x143394013800a) (w 0x247e002891e8ce7 0x19d233fc0050cfd 0x1433d4675800a 0x1b2600286c88cf7)))) (q (q (q (w 0x1b121e8c00507a1 0x1433c46c5800a 0x1b0600286c08cf3 0x25020ddc0050375) (w 0x145804941800a 0x1a6600286989603 0x1b4a57dc00515f5 0x1455546d3800a)) (q (w 0x2d9e0028b669557 0x2d1a5a2c0051689 0x143df4b47800a 0x30360028c0c8f7f) (w 0x1a62002c0051845 0x11744194c2387da 0x1c40b681ac993f 0x14ec2a0884482db))) (q (q (w 0x328e2fd87e09943 0x2082652c0770e75 0x2082653c8250cbe 0x197c6374ca988ba) (w 0x19ec35e816298df 0x32b615687ea9957 0x1e563ca86d10de9 0x1c4a657c67b0d91)) (q (w 0xf2c1ae85970cea 0x327c40a4cb19226 0x14ec42a4c9f8c02 0x22141504cb38a86) (w 0x5bc29a8526996b 0x4bc3d44cb789ea 0x10043a24cb99052 0x32f62d185ce9977))))))) (q (q (q (q (q (q (w 0x188415081670399 0x1aca65fc5e50be2 0x37a660c13b0cf6 0x16ba661c74300ee) (w 0x11f426b4cc587fe 0x12e432e4cc78966 0x6c01087209993 0xe12665c83d004a)) (q (w 0xd6c1b64ccd8cfe 0x4bc13a4ccf87da 0x6b401c81a699a3 0x33562f8864699a7) (w 0x7be0f881ef0201 0x14a40f8c1211305 0x335e1548a2e9307 0x336636686f10915))) (q (q (w 0x9c413980311981 0x195c1e285aa9983 0x9bc2844cdb8b26 0x114266ec33b0872) (w 0x1b9a66fc4bf06b6 0x22da670c35d181a 0x4d413848b78ce6 0x33960598c8099c7)) (q (w 0x339e25b84b30dc9 0x28b2674c1fb0b2d 0xebc2734a2d8552 0xcd46664ceb8772) (w 0x2cee2ff8b3a99db 0x2802677c3530a31 0x129c3274cf182b6 0x33d60b7852e99e7)))) (q (q (q (w 0x33de2ac855f0c91 0x21ca67cc5ff196d 0x12e44394cfb92e6 0x33fe02b89aa99fb) (w 0x6324f7c5ff13dd 0x1742924d01825e 0x15742ad8d038a4e 0x5e44f6852e9a0b)) (q (w 0x14ba4f6c55d0ab6 0x12e41444d079356 0x33dc43242898c2a 0x342e0678ccc9a13) (w 0x14a2686c56b0d31 0x17fc1524d0f86b2 0x344e43688649a23 0x191a68ac12f0f99))) (q (q (w 0x38268bc5590abe 0x207c22e84491806 0xe3426a847b090a 0x2b640348d009807) (w 0xe5c1c9838d0a62 0x14545cf85129a33 0x15742ac81c3173f 0x347621385e29a37)) (q (w 0x43a68fc0cd08a5 0x21cc4324d2180b2 0xc6416b82809a47 0x349e1c989aa9a4b) (w 0x15742af841d0bf1 0x34ae6828d269a53 0x2a2c21a80331915 0x128440f841f0fda))))) (q (q (q (q (w 0x12c417084e708f6 0x20bc18088b50632 0xd6469585ff0fca 0x198c432821f1006) (w 0x156c2ac84150b96 0x7240e182490496 0x1d84258893c8fdb 0x1f940bd88b500b2)) (q (w 0x157429285290bfe 0x10542e5866310ca 0x924125855b0ab2 0x24f2545c1c90386) (w 0x1d844d58d2d80b6 0x34ac1c981c90bfe 0x172c54587ed09be 0x92c2ac855b082a))) (q (q (w 0x9260e481c30492 0x1fb612d82a904fd 0x43c3b04a8b8f9a 0x131c693805b1a5f) (w 0x72c69585ff061a 0x9240e483970726 0x131c02c8d2e9a4f 0x14a42ff830d02f6)) (q (w 0xe4c0e5855b0a4a 0x724124855d072e 0x20040e48d2c8493 0x92669382489a57) (w 0x61c093812f1515 0x96c1548b649517 0x63409787cd1a4f 0x3422697c8490f66)))) (q (q (q (w 0x1152684c2d705c2 0x17841298d31916e 0x349c3e68d0904e2 0x349c68a82851006) (w 0x540228d2f00ce 0x87c1c983591356 0x345641788490f66 0x3454297815b1515)) (q (w 0x87c2ae855b0bfe 0x14c442485c70f66 0x7240e1824b0492 0x34564018c809517) (w 0x334697c2571709 0x47417088649a67 0x34cc68a8d358f4a 0x19419d841f0872))) (q (q (w 0x1f942e3882f00ce 0x92429888491516 0x1ecc0e481c30496 0x17ac1808d249a2b) (w 0x49c097852f0f9a 0x34540c5818d02b6 0x1f9410f855d0ab6 0x14c442487b31516)) (q (w 0x7240e1824b0492 0x32046728d2e9a2b 0x19403388030872 0x1f943d9833b06e2) (w 0x212468a83591516 0x7240e1824b0a62 0x6144854d258492 0xcec2f085dd0a0a)))))) (q (q (q (q (q (w 0x61469a8d24830b 0xcec68a835906e2 0x212454587e50b8e 0x70c12582490a62) (w 0x1f920c2c7b30392 0x13aa68aca8b17be 0x12e44174d258942 0x12c46928d2f907a)) (q (w 0x33dc432830110e6 0x61440f8d1505ae 0x171c2e48a8b0fca 0x7240e1824b0492) (w 0x158c3238864830b 0x19b426a85b108f6 0x14e4424885d07fe 0x15642af853b0a6a))) (q (q (w 0x34bc41e8185043e 0x15742ad89ee8493 0xe4c69585288b93 0x156c12485c90ec2) (w 0x26924f7c1850aba 0x34bc18089ef02b6 0x9240c285c90fca 0x2f744ce890a8493)) (q (w 0x87c0ad8195031e 0x34b4400418f830a 0x156c0c785290ec2 0xa142ae83930392) (w 0xb846468864831f 0x157c0cac31905ae 0x63c3e6821f0ab2 0x35a0c7c3010492)))) (q (q (q (w 0x6140c7819f0342 0xbe40ca87cc831f 0x26ac4f6829b04b6 0x5bc2e4852f033e) (w 0x9240c787e50bfe 0x15641c9855b0abe 0x63e0c2821f0aba 0x6560c784b11751)) (q (w 0x17640ca88b30fc9 0x12c40c2819f08a2 0x20bc02e818f06b2 0x1f9418086ca832b) (w 0x61441781950b92 0x6561ac818f0962 0x306c35b81d70d81 0x16542eb861b02c6))) (q (q (w 0x1974459804d0b26 0x26944458bdd157e 0x87c401854f0602 0x21240c784b10302) (w 0x61429c885d0a6a 0xe4c0ca89aa833f 0x156c2ff8cf4832b 0x67c29441a18aba)) (q (w 0x6140d087e50ab6 0x67c0ad891a833f 0x12c40c281a10fca 0x6164298195031e) (w 0x344a0c7c2ad0535 0x15642af82d705c2 0x75c0ed8502832b 0x92616b8282833f))))) (q (q (q (q (w 0xf422e4c10701f9 0x1b7a365c2d905be 0xb8c34c46df8cfe 0x267609788489237) (w 0x22ee12b86731175 0x27b630b84810c5d 0x22da4f7c2d704f9 0xf4438d4a8b818a)) (q (w 0x149c682817a9753 0x3ac41e4cf58bf6 0x156c67a4cf790a6 0xae4429855d0392) (w 0x3ac4294cf58562 0x157422f8cf69a27 0x33d667a86110ab6 0x33da68ac5e91199))) (q (q (w 0x15742ad8cf50cc2 0x15742ad8d1299ef 0x349625084429a27 0x1f32695c5fb10a5) (w 0x117c69589df0236 0x344c41e866510ba 0x33d667a8cf710ca 0x33d442487d51a35)) (q (w 0x20f422f8d2b13be 0x49c13b47d59a26 0x12e41ff84d499eb 0x344e03b873e99ef) (w 0x34ae3ea853710a5 0x159434c4d2d90ba 0x11ec5fb4d2f8ace 0x1174323881f1a67)))) (q (q (q (w 0x157c41780db0c06 0x300c43287d50ab2 0x12e469683ff1092 0x14cc4294c03905e) (w 0x36a601c7d51806 0x300c41e8d2d88be 0x34d616b83189807 0x217469bc2350631)) (q (w 0x1f341808d091a56 0xae415b87e50f66 0x1f5460186050562 0x300e19d84388fab) (w 0x2c9a684c47f09a9 0x22c36b4b27890a 0x34e612882709a57 0x2c0e19d84811605))) (q (q (w 0x2a7c69dc6790e0d 0xc7c1d381d50ae6 0x18542a788fd0c62 0x2bec18f4d3d9592) (w 0x4ac114818c9a7f 0x4c41a285049a83 0x351625f83849a87 0xfd41ba83a309b5)) (q (w 0x345e23d8d169a8f 0x15642af82f31919 0x352e2d388ae9a93 0x35361e285930b5d) (w 0x19d26a7cd490f99 0x25826a8c6c502c2 0x8d42d84961846a 0x185c231862e9aa7)))))))) (q (q (q (q (q (q (q (w 0x186416e86309aab 0x1a626acc6991aaf 0xd640d04d5b890e 0xb7c6a74d5d90a6) (w 0x357e16b8c8c9a9f 0x16543624d618632 0x11ec16b864e9ac7 0x359e0b7829a9acb)) (q (w 0xb8c6b4c22f0631 0x35b61f884d89ad7 0x1bd636886f50919 0x38c1604d6f897e) (w 0x35ce19b836c9ae3 0x136a6bac3a30de9 0x3cc0854d778906 0x15742ac851881e7))) (q (q (w 0x35ee25586469af3 0x16aa6bec6c10d6d 0x35fe2b4862f073e 0x36061e283c906d9) (w 0x16546becd7d02c5 0xc0c17e86c89b07 0x9f411a8d349b0b 0x96c154816f0f66)) (q (w 0x96c15482a110a6 0x361e2ff88529a6b 0x35244324d359a6a 0x36266c3886e9a93) (w 0xbe469a4d8b8552 0xbe46c44d359b16 0x31340bf4d898552 0x43c2ff8d2112de)))) (q (q (q (w 0xe4c0e4886f0536 0x24546744d218552 0x18440f818b18fe 0x56c06d80d708b6) (w 0x153c2ff8d290542 0x34a612d82a91006 0x7240bf805501ad 0x18c411485729b17)) (q (w 0xb5c383818d09ee 0x9f436680610fde 0x153c20f8c7f01ae 0x1ecc12d82a91006) (w 0x207c22d8d249b1b 0x23a413f81271b1a 0xaa43d98d291b16 0x2cec4294d2984b6))) (q (q (w 0x96c1548d291b17 0x12fc30a86591a6a 0x35246c48873097a 0x3c3174d29905e) (w 0xc6416d8c990ad2 0x16544ad88030a9e 0x207a007c6150cb2 0x3264274848908b6)) (q (w 0x18c431782db08f6 0x1654333800f0b52 0x200c2a785a512b6 0x1f5430a86590c4e) (w 0xb433a400f8962 0x31f40c3818b019e 0x165c6748201052a 0x153c37286cf0e22))))) (q (q (q (q (w 0x107c63f4d359006 0x1b5c298879a98ff 0x27420a80730b9e 0x156c22d80d900a6) (w 0x6142ac83930392 0x31fc40f81c9127a 0xf3c25888531a6a 0x217425e86150cb2)) (q (w 0xc0445a8761001e 0x3e6a48d290fca 0x313406b80710139 0x24f415983930392) (w 0x3c3d98d898392 0x1f9445a84b10ec2 0x362007cd491a52 0x3c4174d2980e6))) (q (q (w 0x352619e867e801f 0x251c0ad880110a5 0xe4c2ad88490a9a 0x16943d987d50aba) (w 0x35e400b83529003 0x61c2fc8127085e 0x17fc297815b052e 0x26ac4008d1b0a96)) (q (w 0xe342ad855f08b6 0x1f542ae83970726 0x169415687b30f9a 0x56c4a1818a9003) (w 0x361c1318235054a 0x6346bc899c9b0f 0x36403080390076 0x8d44008d870dae)))) (q (q (q (w 0x200615687b30f9a 0x1cfc1198d1910a5 0x198c2e685d1082a 0x26760c285590ab6) (w 0x56c42985ff0a4d 0x35e4424854d128e 0xe342ad845b06a6 0x34663d987d50aba)) (q (w 0x5e4297805701b1 0x214c2ae855b0bfe 0x200400a81531a32 0x217411a81c305f2) (w 0x3c3e68865133a 0x358415687b3107a 0x1ecc4ce885d046a 0x1f342ac855f055a))) (q (q (w 0x2006432883d001e 0x60411a81531a31 0x34662d287cd0386 0x8d46b0c5210315) (w 0x14bc0d0815b0f66 0x156c4d588530bfe 0x214a0d0c55d0726 0x26742e687b30a72)) (q (w 0x6142ac855b0cc6 0x1736432800f0f9a 0x14d403881590349 0x1ecc2ff81791a0a) (w 0x6140e18d1910a6 0x14ba4cec015001e 0x15c4298d058bfe 0x6844ce80df13e6)))))) (q (q (q (q (q (w 0x2174400855d0ab6 0x32420d0c83d0b9a 0xb6408986c50806 0x153c5ee831d1a9e) (w 0x3c3e6894f0602 0x8940b14801907a 0x19d435086b71002 0x253c401866f0ce6)) (q (w 0x200641e800f0f9a 0x2004063833d1159 0x334067845b103e 0x1f3412783010522) (w 0x362400c83d001e 0x357c5ee82391a26 0x15642af81811002 0x20f42e6885d10ca))) (q (q (w 0x4b409788829003 0x2f740c68d4f05b2 0x1ecc15d82350a42 0xa4406780cd1002) (w 0x6843f2824f0602 0x200c2a785cd10ba 0x1f5441e800f0f9a 0x360c32e41a190ca)) (q (w 0x6860d0882e8b9b 0x27c400c0890201 0x207c089845b006e 0x195c2c983850902) (w 0x361464c83d10d52 0xc7c18c830305fa 0x200c2a7838d0386 0x267641e847b0c2a)))) (q (q (q (w 0x195c32c82fd1931 0x256c4ce82250b52 0x23f41d388030a9e 0x36124cec6150c62) (w 0x1a418c818d0252 0x1ec6954d138466 0x394689873f0e8e 0x337c07e81010dc2)) (q (w 0x35440f841f0902 0x614401854f08b6 0x18c447e83a708f6 0x1f343b082e10c2a) (w 0x34444294747801e 0xc6417c818b02b6 0x15240ad8d049a33 0xc5469e84f71372))) (q (q (w 0x173c27384b110e6 0x8cc39f84151356 0x98c06c80611a32 0x15641c9855b0dae) (w 0x23f423d81850aba 0x1f5400787cd05c2 0x1f5a682c7b310ba 0x200268cc2770252)) (q (w 0xe340e180d900da 0x1b406c480188f6 0x23f44008d049a57 0x1d1c00787cd05c2) (w 0x200642e82ad0f66 0x2002682c03b0891 0xab43d98747006e 0x1f3417088fd08f6))))) (q (q (q (q (w 0x34fa3a3c85d001e 0x1aac68981131592 0x120466f83850dc2 0x153c22d881f083e) (w 0x18c447e83a71006 0x1f340d082e10c2a 0x1ecc06d883d001e 0x1f34170899d0e8e)) (q (w 0x70c0e5862705ee 0x200641e81a1001e 0xbe469ecd6710a5 0x196467483189a7f) (w 0x1b8438c8d3f1a9f 0x207c20f848119be 0xe9c401854f08b6 0x1d1c30a863111fa))) (q (q (w 0xbdc3e682e1133a 0x3c0e181cb0c4e 0x36c400883d0342 0x1f34170899d0e8e) (w 0x72c0d0862705ee 0x20bc41e800f0386 0x1346068cd88e8f 0x19641e784630f16)) (q (w 0x253c45a88f90522 0x1d1c3f2824f0602 0xb8431888fd074e 0x200c2a781a10c2a) (w 0x3e41e800f0f9a 0x4020d0c3cb0709 0xb5c3244747807e 0x157c45a8bdd10ca)))) (q (q (q (w 0xbe4691455f8ab2 0x1f941548d2111be 0x8d433687610abe 0x16943ea800f0996) (w 0x200623d8cf68abf 0xe4c26584c70abd 0x157e00784b9072e 0x149429887ef01ad)) (q (w 0x244c1ac88530bfe 0x156c69082f910fa 0xe4c26584c70aba 0xaa400784b9072e) (w 0x157c42e876104b6 0x39436b483d8f66 0x43439f80290116 0x1c440888673127a))) (q (q (w 0xf2c69a8597193a 0x1974535815d1226 0x3343b089a510fa 0xc344458301019e) (w 0x72c0e4883d0fca 0xe4c26584c71006 0x157c00784b9072e 0x96c6c541c98f66)) (q (w 0x1d822afc1c90566 0x132c263855f1b12 0x72400783970726 0x135c6b2831e8393) (w 0x2a1a2afc00f0ab2 0xb7c40f8b6707f2 0x29ac18c8595032a 0x200c2a7887d0cba))))))) (q (q (q (q (q (q (w 0x2a0a1fcc00f0972 0x39420b86d700e6 0x157c088873f0116 0x132c0c28393071a) (w 0x157e086810f001e 0x11fc4ae85931ab5 0x18541708c4911fa 0xbe4181855f10ca)) (q (w 0x169411a866d07f2 0x132c26388030a9e 0x7243e683970726 0x3c25c87d5157e) (w 0x291c3d243f98f66 0x171468d884902aa 0x1b5c039807b015e 0xc4c39f80e50116))) (q (q (w 0x3c0c281c30222 0x1a620aac7b30f9a 0x65416f881f14ea 0x65600788030a9e) (w 0x8a434c861b12ed 0x32741f68195063e 0x43c086815509b2 0x200c2a782f90606)) (q (w 0xe5c1c984cb098e 0x217400784b9157e 0x7243e687b307f2 0x26e40978bc682ab) (w 0x14bc298815b1092 0xd6442985ff0a4a 0x21f432d89130bae 0x3c25c855d0ab6)))) (q (q (q (w 0x157619d87a4832b 0x17441f58d1709a9 0x15642ad819502aa 0x1f3400784b9030a) (w 0xfe442e87b30392 0x43c051810082ab 0x174417c847b0832 0x19a4170887311fa)) (q (w 0x21740aa886505ee 0x72c2ad81c307f2 0x131c0c28559071a 0x12e41cb83930996) (w 0x1f540e487cd001e 0xfd419c83748147 0x244c1e58d351962 0x1974535852107f2))) (q (q (w 0xc04066815d10fa 0x1f9415d888b129e 0x200c3d987610146 0x1f343ea800f0972) (w 0xab469e40a38392 0x21f46ae891282ab 0x3c25c815505f2 0xb7c099827082ab)) (q (w 0x58c35b86c10ce6 0x334067865d0402 0x93c445894f0602 0x12e455f88030a9e) (w 0x5543f2400f801e 0x1f340518181001e 0x1d406b400f8392 0x4ce24383fa8147))))) (q (q (q (q (w 0x24da0aac0cf0ce9 0x20ba0c2c3190306 0x934579400f801e 0x70e1388187032b) (w 0xc6449b818304e1 0x4c34b4183849e 0xcf421e41c981a6 0xbde0ed85b08397)) (q (w 0x25a41c6c33b1149 0xe5e0888bd48727 0x25a44b385dd1745 0xfee063867487f3) (w 0x21d4228804f19c9 0x63220cc00d083e 0x23c22a7c02b0262 0x2b0421a45598cc6))) (q (q (w 0x129c4cb455b8682 0xf2c453455f8cc6 0x1cfe25f84510daf 0x1b5a3b0c37f0919) (w 0x107c60146d78792 0x1f366748aec8f67 0x1b143eacd85097e 0x1c4c3e686c48fcb)) (q (w 0x156c2eb86588f9b 0x200e38d838519d2 0x1c442ef855b0d9d 0x2bb430e85970582) (w 0x200c34f83d101c6 0x2bec11a87d481c7 0x1a7e53884da8ab7 0x10d2401c5710c61)))) (q (q (q (w 0x7dc0b2481f8682 0x622417c189031a 0x67c401483d80a2 0x1232424c4bd168a) (w 0x6cc12c48538de2 0x184c32b485d827a 0x198c58b48658c9a 0x23c630c8c4a914b)) (q (w 0x120436686990e0e 0x267630c8630932f 0x4f40c581b102c9 0x214a09ec82f190a) (w 0x23c2429c6cd132e 0xc0432c48f185b6 0x1adc359813c932f 0xe12523c6730cf6))) (q (q (w 0x22242a98a83866a 0xf245df84bd0602 0x62a543c41f08aa 0x632560c189190a) (w 0x155c5a14af383ae 0xf2c34c4b678aa2 0x2e8e19288a71576 0x156a4fdc4f713f5)) (q (w 0x19ec12c455b8452 0x2efe25e8d4484b3 0x12fc30a8c7f0709 0x4d413b4bc7897a) (w 0x11940d04bd585be 0x19ec6c2865b0cba 0x21cc1028ba28343 0xb8c4014ba3914e)))))) (q (q (q (q (q (w 0x28ce1548a329007 0x4f2625c2550d91 0x1b3437286ad0d72 0x345e15488de990b) (w 0x346e2f1828b1581 0x1b9c35686bf0279 0x119464243298652 0x291c05d83290bc6)) (q (w 0x1acc2328d1a8653 0xb6c4294c858dce 0x2672429c4810d32 0x23c4360499d85b6) (w 0x8d441786b70dfe 0x6340c481f70452 0x1bfe1d1802f006a 0x23c619e835b1999))) (q (q (w 0x107c19e835b0651 0x11441b3804f0746 0x3212194c875083e 0xcf4478867f0cf6) (w 0x13c0668367083e 0x107c22883290746 0x10dc21c800d10ea 0x29ba194c7b3083e)) (q (w 0x2aec1944c85846a 0x68633f81a08653 0xa7a1c0c3810d89 0x346e2f2861315c2) (w 0x63256bc02b15ad 0x33a2690c02b0062 0x348411a82291752 0x26941e582010832)))) (q (q (q (w 0x107c22883010cba 0x1faa20ccabf1576 0x19f40684d238552 0x13c0598d2115f6) (w 0x2aec55f841919ca 0x11440278329001a 0x178a194c875083e 0x218a20cc5570aaa)) (q (w 0x9da69ac551129a 0x23aa69ec12905be 0x9d413b818d0622 0x2a2a69fc02f006a) (w 0x35160068a8b818e 0x34f41d18d3f0341 0xb7c5ee41a18872 0x19d433d86c515f6))) (q (q (w 0xf2c30d83849a7f 0x6326adc65d0cb6 0x3445b4d5d83aa 0x11446b2c04f1abf) (w 0x356a6b3c875083e 0x35e6110831107a2 0x197430d83cb0de9 0x5940c54d838cb6)) (q (w 0xc0c36286b906ce 0x2afc6bccd791b06 0x23c418288e69b0f 0x22f409781291106) (w 0x1144027824f019a 0x10dc21c83a310ea 0x35e413948e7883e 0x2afc69e81a104a6))))) (q (q (q (q (w 0x1144027800d11ce 0xe8c55d862710ea 0x35e620f84370872 0x10dc6bc80030341) (w 0x107c228804f001a 0x1da26bccabb10ea 0xcec19a88f119c2 0x34fa670c0c5083e)) (q (w 0x3455f894f02ba 0x21d420f8451009e 0xca406280c71576 0xca46bc8d451a7f) (w 0x21d420f8451009e 0xcc19d8a469af3 0x33960068ce4948f 0x76c2ba4d89809e))) (q (q (w 0x362e097877904ee 0x239e45e812d11cd 0x20ba6c6c5950cb9 0x31c45b4d8f86ce) (w 0xcec08e4d91809e 0x364e1828abc823b 0x4bc12781291105 0x31960308c649107)) (q (w 0x21d4228804f1b0d 0x107c21b84390746 0x2e8a6c3c2731576 0x9cc6c3848105ba) (w 0x4b40948d6704a6 0x10e41d18451001a 0x6825d1c41f086e 0x2e8c0d0c27504a6)))) (q (q (q (w 0x1144027800d1576 0x2e8e20f843710ea 0x361e2a988a710c5 0x13c0068a8b1745) (w 0x2e8e43a841f08a2 0x361c5d18d3f11cd 0x2e8e00683291af2 0x196a69fc08b00bd)) (q (w 0x19726bcc61d057a 0x2a8c0c58d850402 0x2aec370869906ce 0xd6c6bc848308fa) (w 0x4a46b3825304e6 0x10e4228800d025a 0x10dc0d0841f086e 0x11440278abb001a))) (q (q (w 0x345458875083e 0x21d420f8451009e 0x165c2418cf68343 0x19746ad815d0796) (w 0x303438d8301126e 0x3419481a111ce 0x107c228804f1576 0x1b320d0cba310ea)) (q (w 0xe8c24686f106b6 0x239e1ad8c768653 0xe8c194862b0bc6 0x2a8e37485e29517) (w 0x2e8e11582230d89 0x359e24484810dc9 0x291a69cc2dd1a71 0xddc3b04a4786ce)))))))))) (q (q (w 0xe1435f81648ec3 0x129c3b34d8786b6 0x31c09688bc9b2b 0xb5c67a8a4e9b2f) (w 0x293e2bc8b970cc6 0x23c267ac4a71075 0x1d82478c33506ba 0x2a9c38584b70dee)) (q (w 0x119c69e8ab90aea 0x4bc20f84370ef2 0x20f6025883c8aeb 0x115402680470311) (w 0x293c431483d907a 0x1bd441d884710b6 0x10e423d83330746 0xa4f886e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,436896998047211552),(6,67),(7,235),(8,810740302977540228),(9,1805979735667294212),(13,1053962173398220933),(16,1053962173398220935),(18,1053962173398220947),(19,657604719426961424),(27,120960776110213),(81,12349415557),(95,623996137076612135549507199131),(105,10256777048639016419346),(110,118760477753477),(113,83818033465760762475904014894526145268758723384672274),(117,9187550532977523703905),(118,1126021967399051411),(119,62129789599785),(121,999920623982592141),(138,62128648724528),(139,9224227824150620070047),(140,68725986992188),(141,68727060865077),(142,77380586962747861326274601),(153,563003284902903825),(156,10773132750418941878276),(157,10773348923201055662084),(158,5963751410681671739656444114419716),(169,810742502202318980),(170,119989097627488584571437060),(171,1026915284316102788),(172,1026919682631049348),(177,1324083581899038726),(178,1324087980348203014),(182,8560118013149794607239),(189,819750800968704134),(190,1035927981531660455),(191,1035923583082487942),(193,279256165937225769),(194,2287666511357753499685),(199,104465886945446),(202,1107989974219120679),(205,846776247694729353),(207,55531914371117),(208,51682885673001),(221,1806001728584532012),(225,609123930056617366231785480228),(228,212945636320753039272520499204),(229,50583239294981),(246,8634076146570498400410),(247,15906603181),(248,8634116660276118233255),(255,30239925592079),(262,8301967175610688299143),(292,101167217803325),(300,163425616602537183589726994436),(307,837769598330101906),(317,8449455565305607004329),(324,4612122918174616887351),(332,8634089648575770771615),(333,104465954168998),(337,101167217877125),(355,12349415569),(359,138555311210687),(360,1053947328648847525),(361,1108009767241474203),(362,9224227824150620029087),(373,563017031214735452),(379,508950742452011053),(400,103366375415977),(404,2515281263158786803708347927797826),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(419,11953940565911115702276),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,125358554259588),(431,1468220762757849094),(433,1121531562716569781),(439,68723033915428),(444,125906363785385),(446,141302277578865),(448,32038674285319895036256262),(450,15053020595190753755202),(452,923326993851793540),(454,55531042136100),(455,932334193106534532),(457,55531511914532),(458,986377388634980484),(459,53330475032593),(460,119860593524899),(486,7584014415),(488,1842030525603495980),(489,9335174030110769250488),(504,123314603042287727034376258),(508,3726656680788855595061),(509,119989023840511190087385094),(524,7181320242),(535,119860996235410),(563,52232909922324),(572,9224385468831423414426),(587,139102919524565),(617,981901280825409620),(633,138554573168781),(643,851277648030400656),(647,128106796458149),(655,120960776314949),(656,1507337),(657,1013428677710045383),(660,1071984270166769830),(662,125906229469331),(679,454889953395122181),(684,1139548160853287093),(685,122115011275173295179571241),(686,454910295635566633),(687,1139543211976859812),(697,13429734148748914294828),(698,20605305814634408151075465580241035284),(699,307042076661112988414421516332),(708,71637304344289428509073540),(709,1080994217999302828),(710,1135039063399170220),(711,1135037413527748780),(715,1648379043718479918),(720,131957436039342),(721,131407076245678),(737,5213203265182545509298726564601992),(740,1004423676002009247),(742,2292174756913011676966213927624710),(786,138555311210682),(794,68726725247036),(795,68725651152941),(797,1121531562716471480),(823,1751936540138848260),(824,53332153114694),(825,1769950938648330244),(826,1787965337157812228),(827,68727664771125),(828,1751958533056086060),(829,1823994134176776196),(830,3318039),(831,1842008532686258180),(832,115460868882579),(834,123708816703633),(836,3252501),(838,3318037),(839,3350805),(840,116561924366501),(842,3252503),(844,262470492037476332793191841836),(845,3350807),(846,3219739),(847,3726679202636424126496),(852,3318049),(853,3350817),(855,3252517),(856,3285285),(858,3350821),(860,3252519),(861,3285287),(863,3350823),(864,1769972931565568044),(865,14646976032994075500562),(866,1783483730447679532),(867,14499402080404399087634),(868,1819512527466643500),(869,1842030525804879918),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,37480611392548597437677612),(875,8389255239),(877,3318085),(878,3318087),(879,1472713363241877508),(880,14942340130748496445506),(881,26643038307),(882,14610298737421724516418),(883,27381235811),(884,27112800355),(885,3187055),(887,1153058409979633880),(889,131957436039345),(890,307041169819187842248950251586),(891,3318109),(893,12950091770787864870978),(894,80273342496875),(895,2535563673971364199153188223369221),(896,3285359),(897,756685010740740136),(898,1026900988382969956),(900,954843394345042004),(903,1134987379439861884),(906,1080944183911415920),(907,80273342496854),(910,819735405523927094),(911,126453636186244),(912,1008886589873487968),(914,139104932864183),(915,8634116662475946909868),(919,5192923329041194579903115133526178),(920,810728206269186100),(927,68725315878991),(931,120959501041797),(932,86871217586308),(936,8892371076208741654664),(937,3691298838),(944,1567320846489067599),(948,53882177339442),(950,76473745654669071571648700),(952,9194569796),(954,8523251547150365376678),(956,486444288650321940),(957,8523224525002509770911),(959,9445872495206566863053),(961,9224493560170953719986),(963,1153045214430691535),(965,15053034108739421585474),(967,136901480038463),(969,454900949786730532),(970,2515281262251981731508037960171586),(973,125358822826131),(978,454900949786730537),(985,55531176370196),(991,2150098844208105591415719610859524),(998,980482364948031445822507171884),(1002,8194999685837865836478956311027756),(1003,2150098844208105591415721020260358),(1010,67134046527547260234115343921787027500),(1014,12282405028),(1015,8412544059460740776073),(1017,1117012568181407864),(1019,486444289120182308),(1021,8560329705973257527462),(1023,8560329705973257527465),(1024,121503618965591),(1025,68727664844845),(1026,77380144857964065217847501),(1027,77380587633869427754893516),(1029,77380587588826833874518229),(1031,1116972980930379896),(1033,77380587588826834210062549),(1039,454914145604223053),(1047,10846928732263498711046),(1054,391858250309730311),(1060,1393962650317541074501219551772384223501475895),(1065,1393949039022843949600712671279358296499535916),(1070,8194816467083355486296141260275716),(1072,68727060865041),(1074,9335115471767988977758),(1078,1139548160517644476),(1079,1107989974287311029),(1080,846777897163497605),(1081,8389378110),(1082,51682885672982),(1083,68725181653069),(1084,59380406591524),(1085,563012082606972964),(1086,6308913214),(1087,74357571811289139212730527),(1088,108313439240333),(1089,17613609726801645568886776846857846788),(1090,1071984270166614182),(1091,68726255427661),(1092,60477300727830),(1093,6308683798),(1094,1013432525396541492),(1095,51682885394454),(1096,138003475005653),(1097,9445872506202152960213),(1098,34088551882774),(1099,50583374045204),(1100,103364764524684),(1101,8744711522236567945300),(1102,1153060609405583580),(1103,114358941237381),(1104,977373484559269928),(1105,101712879058984),(1106,1139543212245655733),(1107,8389509214),(1108,7382745171),(1109,55529901023268),(1110,47834460618772),(1111,8389509182),(1112,6863004042621361627236),(1113,8188051511),(1114,8389378103),(1115,2435213424755130548228),(1116,135802304004277),(1117,25994340339658275512434692),(1118,30240126828564),(1119,30240126607365),(1120,9335178522163913654413),(1121,12818186272),(1122,9445872508951536042172),(1123,103366442524819),(1124,140754468692149),(1125,101710597357608),(1126,139102718173394),(1127,136901815623861),(1128,101708449873960),(1129,1842001935952134150),(1130,131957435981998),(1131,101716167950390),(1132,1153060609002676412),(1133,139100570427570),(1134,855785096552505513),(1135,139100570443957),(1136,9445854497302006636713),(1137,1044936279962443912),(1138,9076883578782177681577),(1139,262473515126851682402793218114),(1140,116010826260646),(1141,6308741171),(1142,1153060609606516829),(1143,46733808001044),(1144,262470492369558261266127536146),(1145,77380587593332631719485609),(1146,51682885484566),(1147,4026982432),(1148,32989040254996),(1149,62126098292768),(1150,8389361724),(1151,14497021961),(1152,1135011022027194523),(1153,8389492796),(1154,8389361717),(1155,1121512867863625780),(1156,136901613240372),(1157,3691397158),(1158,4612194980717128228932),(1159,123160269275291),(1160,1008915730689941646),(1161,53332153090118),(1162,13540387581146570522690),(1163,277332120402534598015944507438),(1164,70126147164355522254413862),(1165,2535563670948496279326199804018734),(1166,76473745654672370307825840),(1167,262468981064678267941168398340),(1168,170161456337568176345753891790966115942406),(1169,623994323983129723818510745796),(1170,623994324093810174514053849224),(1171,999895335752163470),(1172,130299711848496),(1173,130300517498940),(1174,563003286044147789),(1175,32989040255012),(1176,67627213692964),(1177,101167352160420),(1178,9335097462319832735908),(1179,34088551882790),(1180,1139539361270186146),(1181,120960776315027),(1182,999899184512622734),(1183,1243022085866012679),(1184,14647138180723541983236),(1185,1769481),(1186,9445872497403911454782),(1187,454892702644117542),(1188,62126567981073),(1189,51682885673030),(1190,8389492828),(1191,3691421734),(1192,486444289657053225),(1193,8855464076159572877366),(1194,833265998501306502),(1195,62128917102600),(1196,120960977436831),(1197,68727664943149),(1198,563017031214342189),(1199,4612235519708495314993),(1200,62129655521321),(1201,508960090515308561),(1202,1153058409375654072),(1203,55531511914516),(1204,55531511914578),(1205,5192920853161189796119410466226348),(1206,55531042029576),(1207,113260906021007),(1208,122058542899359),(1209,10603995231),(1210,1026919676791791668),(1211,4501510015423821234220),(1212,1026920776303419446),(1213,563017029805252677),(1214,846777897297813668),(1215,92365487071272),(1216,136901949841586),(1217,589330189420618157237992784041),(1218,12818792558),(1219,136901480063140),(1220,53332488224785),(1221,136904768659639),(1222,67627213692996),(1223,1053946228801650850),(1224,563003285440069692),(1225,138001327235236),(1226,9445872497403912167588),(1227,8188182583),(1228,508962286787174438),(1229,101167217918125),(1230,8389492795),(1231,120958896709765),(1232,9335097462319832473764),(1233,108307600261140),(1234,51681207705638),(1235,436895898602676292),(1236,828761849185247365),(1237,13826056326),(1238,1153060608667197628),(1239,67077793366063),(1240,30240126844950),(1241,11207630901),(1242,8560320698775009263749),(1243,130300517253180),(1244,454892702174330888),(1245,13826056359),(1246,120958896824467),(1247,936845491127328910),(1248,68725651243059),(1249,8892267487367984693388),(1250,1031445275444158597),(1251,115460667596947),(1252,115461003141267),(1253,117110270582931),(1254,122056462196878),(1255,68725986992181),(1256,72543814246061062355009672),(1257,140754200363191),(1258,8117540287060575830148),(1259,104464276152462),(1260,32988100558865),(1261,1121531562716471465),(1262,7674638264415529607304),(1263,1121531562716496053),(1264,68725987008567),(1265,9445854497301537136824),(1266,1153058410315186389),(1267,1121528813870391480),(1268,1121523316177813670),(1269,68726255394893),(1270,68726725238869),(1271,101167217918013),(1272,120958896939173),(1273,118759605198983),(1274,972878686729945221),(1275,414377900465856583),(1276,77380587354615461377253444),(1277,6641282777932263489556),(1278,9445818456959444779215),(1279,563017031214735420),(1280,9076870067985174544455),(1281,12818817118),(1282,563012082606833700),(1283,1121523316177961144),(1284,62126970511368),(1285,62126970707985),(1286,71937838568131166416920721),(1287,9445872497403912192181),(1288,12282306695),(1289,1153060609606820028),(1290,8117526774608332341284),(1291,846777897163235461),(1292,120958897053855),(1293,9445872513900143747260),(1294,9076843046387410083975),(1295,1022420481855627428),(1296,124806919266468),(1297,9445800442560801079501),(1298,8449626707038779580580),(1299,43985028849681),(1300,999903582626242705),(1301,9076852027745256251554),(1302,1031424932129947781),(1303,1107986675685302447),(1304,8523251547150365376687),(1305,127006345191605),(1306,101167352037439),(1307,131951059410985),(1308,8191210153823593423007),(1309,999900284628361375),(1310,62129655119889),(1311,8892344050210917417096),(1312,120958896873605),(1313,59848321977938110600773767),(1314,1139534415280120018),(1315,14124487677152265108091739270434406406),(1316,9076870068535266418886),(1317,972894631594369157),(1318,1130533264211607716),(1319,168798665213205138756731551152248600305684),(1320,1135032458745126981),(1321,125355601207437),(1322,454896551270432809),(1323,120960574963781),(1324,4612194980714644938793),(1325,860283745827127432),(1326,62126433837088),(1327,1026941673937371301),(1328,8412706192896019570856),(1329,62128917086216),(1330,56826302738913760392159300),(1331,1080994217999302821),(1332,131399223705648),(1333,6510305342),(1334,626470203840285489745257365649),(1335,7584178224),(1336,55531042119757),(1337,34088551628819),(1338,53332421550112),(1339,1080994217999442092),(1340,1153060607593251003),(1341,307041169708493863709275947074),(1342,307041169782294350802996265026),(1343,125358017388709),(1344,8744783619967881224370),(1345,123314344715806503187554370),(1346,3691388975),(1347,123313938873926082091212822),(1348,247725470047715335),(1349,1182075624421513838254412732019336950718111794),(1350,16711876789),(1351,16912310332),(1352,68727060865084),(1353,1026929026667749508),(1354,125358017388685),(1355,1026941675615436988),(1356,68725651243067),(1357,8412706206640183353512),(1358,68727060865116),(1359,8187682863),(1360,999914030134444191),(1361,1819521326378532914),(1362,876606),(1363,307042983687519092713074475052),(1364,486444287844851717),(1365,307042983687456031321362907180),(1366,7181475876),(1367,247725470584791078),(1368,136903493566660),(1369,76473745654667421699965096),(1370,8389361723),(1371,454917440850272261),(1372,55531578957860),(1373,876638),(1374,6308741179),(1375,770107),(1376,88255274414892394825711620),(1377,77380587633793002971570244),(1378,563005483322286121),(1379,67076719501344),(1380,8389091360),(1381,37782953708079925550268453),(1382,563009333827764284),(1383,53331616120840),(1384,108312969494662),(1385,216060074876946),(1386,9076838520244908998831),(1387,22542538678277),(1388,1026940575633997924),(1389,3221610528),(1390,9076838520244908998791),(1391,53332622827552),(1392,12818792542),(1393,12684599388),(1394,454893802491289620),(1395,1783487032539594798),(1396,67076719501374),(1397,7181475908),(1398,7382483003),(1399,8154384208672582598789),(1400,16040583290),(1401,274745968568901640),(1402,2271899778577775274351287710793772),(1403,2271899778577775274351287710793789),(1404,1837530228068040750),(1405,1819512527466668073),(1406,74357830281905344559374511),(1407,119860593524822),(1408,262471701406026817888745537580),(1409,68726255476821),(1410,76473266007791356970631330),(1411,9335183041156771053688),(1412,348491185552477204878943435650418651660450),(1413,12818563155),(1414,936845489248256133),(1415,1026939476592181380),(1416,123314344747336099095494722),(1417,8892262976071775912072),(1418,9445872508951535780027),(1419,9445872508951536083125),(1420,216198623388565511),(1421,8634103167071704154309),(1422,14610298741271156064322),(1423,1080987069898653895),(1424,53332622442513),(1425,103366442524835),(1426,9297978721614351212598),(1427,6789217039383924580437),(1428,8892267488467496321164),(1429,1080983771162443888),(1430,68726725247067),(1431,609136625549358428175966994566),(1432,120960037912721),(1433,8892267488468435869836),(1434,8633904988345255444642),(1435,8412548563055132721192),(1436,68726255534157),(1437,1040432681274720425),(1438,130307430326404),(1439,1153060608197435573),(1440,9150566960191495512184),(1441,68727664902197),(1442,262470492037476332793527459884),(1443,230282539526695494737429979142),(1444,88859257722867340760375319),(1445,104465954168871),(1446,9335174032859279851704),(1447,563012083211083824),(1448,9335178533710866424028),(1449,7584186385),(1450,1153060609606721597),(1451,1139534415280120004),(1452,9445872513900143747292),(1453,9076770962951963558023),(1454,62128917299232),(1455,6198763614035793444904),(1456,1049447026616762533),(1457,8560320682280388829348),(1458,8412544059460740776068),(1459,8389484597),(1460,120960977641668),(1461,8892375604550803300525),(1462,1153058409979633848),(1463,1121496924476006559),(1464,1062977070912282788),(1465,83722024154955344087973954),(1466,9445854490153905987752),(1467,12349218949),(1468,1121526065091354820),(1469,450660955346230907172350394502),(1470,9187519006128649724039),(1471,1121527164602982497),(1472,1153058409308528824),(1473,1153060608130326709),(1474,3691397142),(1475,1153058409375654104),(1476,563012082606710825),(1477,68726054076466),(1478,118759605215365),(1479,68725986992195),(1480,66498779337639293068157062),(1481,563003286044188704),(1482,549493036112338997),(1483,9335137994716412084412),(1484,1121523316177100897),(1485,1153058408905818332),(1486,118761551708365),(1487,71335183677961894102401192),(1488,123709823819986),(1489,14610330271413866733609),(1490,9187586561223779877033),(1491,7248584771),(1492,1652879341253935148),(1493,9335137992517187502225),(1494,999912929481842847),(1495,125906699329705),(1496,6510272579),(1497,584377824689863841435209760933),(1498,8892118853186917335176),(1499,71335183677961894706446504),(1500,9335174032860353716408),(1501,1080994217999433916),(1502,9445872508401713119420),(1503,15053020597940136804418),(1504,14497128581),(1505,1135039063399170237),(1506,9445746397716003995716),(1507,123315045764144396350693442),(1508,1085480221950484616),(1509,1153058409308528856),(1510,1040457421293019305),(1511,563017031214538822),(1512,70126147164355531113824388),(1513,1837535724888014898),(1514,55528894341140),(1515,136901815607474),(1516,1044962122512498852),(1517,3691421718),(1518,4026982448),(1519,11878760503),(1520,5350195369497797820471),(1521,86871083065377),(1522,454892702778163205),(1523,1013428677710028996),(1524,1153060608667254995),(1525,9335137996365948010660),(1526,76473118411324070242320516),(1527,4807505549463016331527576549130372),(1528,71335183677961894706487477),(1529,7382745143),(1530,15101239480),(1531,55531511930965),(1532,114905475432540),(1533,7584202769),(1534,9445818463007429746864),(1535,1139529467276443844),(1536,77380144848956864486310063),(1537,55531042127892),(1538,139102986346650),(1539,136904768684215),(1540,91812442480648),(1541,1107986675685179539),(1542,15089819494550180372486),(1543,76473782453557429774450736),(1544,53330340872209),(1545,76171514222287810125799608),(1546,9335174032860353724600),(1547,117110136324243),(1548,563005483322351657),(1549,18777495625973433720823837405930176548),(1550,9335065929974743187652),(1551,563017029805056045),(1552,136354475966648),(1553,2150175605558518084890695901233196),(1554,138551150149807),(1555,391858251249369095),(1556,1153058409375260841),(1557,16711876791),(1558,14832083004),(1559,55531914567716),(1560,136354475737173),(1561,828762948495523999),(1562,60479448473622),(1563,77380587593332631719485585),(1564,116010826244260),(1565,138003474981060),(1566,9335097462319832539309),(1567,7674633757517367353480),(1568,1139548160517701693),(1569,59928753053766),(1570,130306356584580),(1571,135802035544228),(1572,68726859505751),(1573,14905446623357811671084),(1574,12148088977),(1575,563003285574426644),(1576,71939646596776409890603142),(1577,16040648838),(1578,74357498236005667568926854),(1579,12349415559),(1580,120960776314963),(1581,1121528813870293176),(1582,53332488675408),(1583,1153058409375604920),(1584,75264524646616316440600673),(1585,9335174032860353331369),(1586,136354475966473),(1587,136354475343957),(1588,121510263562405),(1589,71335183677961896854192325),(1590,17614319707706164455336192668613386246),(1591,1139547611097129129),(1592,33539064520742),(1593,8117526710835718258758),(1594,9445872508950931742893),(1595,32040224014508261408079938),(1596,103366241173673),(1597,8560118013149324804231),(1598,47832447107091),(1599,563017029469773901),(1600,2435204416456364179460),(1601,1117015867118756009),(1602,7584178217),(1603,8412706206641659936900),(1604,981897982155816976),(1605,26296571794562482562048004),(1606,1139548160517742780),(1607,1153045214564843725),(1608,62127776063527),(1609,2515298598550835422096582739853378),(1610,68727664771117),(1611,7382720599),(1612,262472003526792244406432153644),(1613,124809335447748),(1614,53332622811168),(1615,136903760986196),(1616,136904835407972),(1617,136905775038518),(1618,126455179714576),(1619,9482747966750479745108),(1620,1121528263174127700),(1621,19948973304261589440970756),(1622,1135008822265348150),(1623,262463237744553761983627837444),(1624,2271904727617369670358159113469956),(1625,136904835407984),(1626,74357719601440899483492518),(1627,9076870067985376010409),(1628,1026913079789002789),(1629,1134986279256858705),(1630,596758434119235748101247860910),(1631,626473528607488226524034048162),(1632,2028404386586195586886435954900998),(1633,9150557939245861765136),(1634,62129789739056),(1635,436899197473169440),(1636,60479649800254),(1637,1008926177124515936),(1638,262470492037476332790507159556),(1639,53332153065540),(1640,454892702778335252),(1641,8560118009301034123397),(1642,1153060608667254963),(1643,135252212621487),(1644,262472305979671137239970709570),(1645,67077793480783),(1646,3984951630218375176245),(1647,5839142991),(1648,17614035724256920669063082248016928774),(1649,454896551270432813),(1650,234199826416320516),(1651,119687567288493311217205314),(1652,1648379043718479921),(1653,1067476821644869837),(1654,2150158272886700103058918511525892),(1655,71335072983978957992132740),(1656,9076870067985173766183),(1657,1153060608667295932),(1658,139103052849248),(1659,62128917282903),(1660,1071983720276615337),(1661,86869807996990),(1662,68725987008574),(1663,13826056329),(1664,454892702644117512),(1665,9076870068535266394247),(1666,990910679572619397),(1667,74357719596934552553308294),(1668,563003286044237904),(1669,17614096576439607659654618920056406020),(1670,20771479616327491572077834781940203566),(1671,1071984270166507591),(1672,1040435979809603750),(1673,14905446626106724917265),(1674,139104798572757),(1675,16980041909),(1676,262463237818372264576912883718),(1677,1130504673822130270),(1678,549493036447842323),(1679,423386199232012307),(1680,26391030702085),(1681,1135008823070654518),(1682,123709555384530),(1683,1026921332502495364),(1684,14496702597),(1685,14496702599),(1686,16711950520),(1687,2292182188181463838263381710028846),(1688,215426352397799705313294729220),(1689,121502813577301),(1690,16912310364),(1691,62126568210473),(1692,68723436593188),(1693,1643872141999194156),(1694,29140078370836),(1695,7305658338148032249991),(1696,55528357437448),(1697,454917444138770437),(1698,3136189716049103593478),(1699,53331481591816),(1700,15089819496200320204806),(1701,563012083143811134),(1702,62128782958640),(1703,13503566162687817138236),(1704,17613609726801645310645872814238875652),(1705,62129655382057),(1706,68726725271643),(1707,68726724976693),(1708,20771378196846996932004104412875571244),(1709,123314344733815953424924734),(1710,490917101146767368),(1711,243207025469734916),(1712,101158291316774),(1713,14610330274165867102252),(1714,319785261900906500),(1715,119688268305299409180672066),(1716,62126568210477),(1717,68727060545581),(1718,1010193228122421062065237540896),(1719,2515281263158860604197091989356610),(1720,698235057715145910666859528210),(1721,55530706542662),(1722,307041169819187842248950194242),(1723,436895898468458528),(1724,6308732987),(1725,1153060609606910165),(1726,32038674249289998237229062),(1727,563017031214809165),(1728,6375989316),(1729,2515281263158823710701246915035198),(1730,222108462866476),(1731,17614096576439003012277370320161398790),(1732,319784162389303300),(1733,901257829432690471489281269780),(1734,62128715710511),(1735,88858667490111774951505926),(1736,210471267547026247648842784786),(1737,6308716599),(1738,123709890478204),(1739,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695792,get4 s2695792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc1378d13080d 0x1bb44788065107a 0xe1437086cf181a 0x44a689c0c5083e) (w 0x361418c831b0466 0x70a6ccc12904de 0xbe439e85e50466 0x9b41358bab16b2)) (q (w 0x1f8c67a86590cc6 0x154c41d8419108e 0xcd468941c38aae 0x3222689c00d0e7b) (w 0x1ce42048b590c3e 0x289c3318bab09d6 0x10d423d81a10962 0x31941ba4c89883e))) (q (q (w 0xe7c21886011912 0x344c21a86f50736 0x12fc52784b10386 0x340d084b9097a) (w 0x216c39e41c3883e 0x78c185824a98cb 0x24c05680a9021e 0x289c03087410816)) (q (w 0xe6c1cf8b2b06ea 0x3a463284350dea 0x1f9c3b184a703da 0x70c42d8797107e) (w 0x12f425f8a4f0962 0x107c00681a10972 0x218c39e41c3801e 0x88411487e48e7b)))) (q (q (q (w 0x14ac6cc815b030e 0x1c6c27a85ff0a62 0x19d433d88590d42 0x1941ac866f0cfe) (w 0x12e4006837506da 0x1bd41cf886910c6 0x213c3f5873d086a 0x31c06281c310c6)) (q (w 0x12e4006841f149e 0x70e0d084bf097a 0x19fc1c28ab9103d 0x2ab441e80c7018a) (w 0x12fc0e1812f0aea 0x684006841f097a 0x16c426686f48387 0x119c69e83a30aee))) (q (q (w 0x353464284370872 0xe942d84575846a 0x45608a86f48e7b 0x452008c03d0021) (w 0xe1208acd4d08c6 0x15da1f8c3f10e7a 0xc7c26885b1074a 0x303441e812904de)) (q (w 0x8d46a68c8507e2 0xfc6259841f0aea 0x303418f826f1079 0xfc421a8b11099e) (w 0x15d411a8d4d190a 0xb7c18c43f1883e 0x16c432a83a50aee 0x1cf611a8d4d01de))))) (q (q (q (q (w 0x1aac6068d991079 0x1cf41ce83850dc2 0xfc408a8435097a 0x8d46428d4d0aea) (w 0x70c0d0800d083e 0xfc603283728387 0x19fa2bacc4104e5 0x9d41a2878b04a6)) (q (w 0x4bc21b84390ef2 0x1de61e48d308e7b 0x9d439e834504a6 0x4bc006841f0872) (w 0x118c673848c8e7b 0x1be419d84351572 0x31c0628c0d0cea 0x4bc556883d0e7a))) (q (q (w 0x684006841f0386 0x1154066866e8387 0xe8c24683290de2 0x10dc21c84670972) (w 0x93c61384191b2e 0x12fc54147e5883e 0x107c1278419097a 0x2f4a527c00d181a)) (q (w 0xdb2541c2910ca6 0x12341cf8a83089e 0x1be4527843508c6 0x309c0d087e5181a) (w 0x340e1841f049e 0x12323f2c1a10972 0x2efa527cab908c6 0x106452784350682)))) (q (q (q (w 0x1be4097841f049e 0x207a527c00d181a 0x293c25b8ce71622 0x22f40628c0d0cea) (w 0x106461387e5025e 0x107c0e1824f1b2e 0x15ca0e1c1a1001a 0x88438383851a9a)) (q (w 0x34f43eb866f0cfe 0x9cc1298277025a 0x19457d8b188fcb 0x19e240fc6e10d32) (w 0x15cc0c587070442 0x11540778047009a 0x207c1e483c5079e 0x176c12886310fca))) (q (q (w 0xb8469e8273151e 0x11c1b947e58c4e 0x293e22a83c5103f 0x10dc23384890fc9) (w 0x11523f2c41f001a 0x19cc35b88b71b1e 0x31c20f826d107a 0x359a58cc00d018a)) (q (w 0x107c41e86750ef2 0x1de600680c5018e 0x9ac58c8435151e 0x1f9420f862704da) (w 0x2c666068bc684db 0x107c1368419001a 0x9bc47e4bbf8fca 0x107c2198bbf107a)))))) (q (q (q (q (q (w 0x1f960d081c30fca 0x2efe1e480d108a9 0x303400983850d2e 0x314063800d083e) (w 0xd7403283708027 0x185437185e29883 0x10640068d6718cb 0x1f9421a84bf083e)) (q (w 0x107c0e181a104da 0x1cf43bc896884db 0x9b40978aad107a 0x9b60e181a1083e) (w 0x33439ec67f0dcd 0x18ac54585e308aa 0x10e42338273090a 0x309c20c8d97086e))) (q (q (w 0x3458c841f049e 0x309c20c81c30342 0x18ae136841f049e 0x5744a381f9126d) (w 0xb74172867b0d92 0x4bc45e8271018a 0x365c20c8c270c56 0x107c0e1826d049e)) (q (w 0xd9c09e41c3801a 0x19fc05d813d88aa 0x1b8435e882e83f3 0x7e401a802f001a) (w 0x1b841c286b30d7a 0x10e41d18467001a 0x20ba136c41f086e 0x1a5c01a802f0d76)))) (q (q (q (w 0x115405d80d1116e 0x10e4006826d0792 0x1acc42e426d883e 0xf241e283f086cf) (w 0x441e83670dc2 0x119c1d1826d0012 0x3420f84370872 0xd9e25c81a084db)) (q (w 0x9b60e1826d0341 0x1f2c4318d170fc5 0x1f3a136c26d0386 0x2a8a1f8c7c50cc6) (w 0x346b7462b8ca2 0x684233826d0832 0x107c21b84390746 0x1aee1e48a4e84db))) (q (q (w 0x194560804d08a9 0x1b84359835d0ef3 0x9b235dc0010d76 0x4f2136c1a10972) (w 0x4f605986b30d7a 0x107c45b8a4708a9 0x1b8409e8033001a 0x107c01983350d76)) (q (w 0x289c395413d801a 0x13ac5d583eb0d67 0xfc409e843508f6 0x1f2c258841f0f9e) (w 0x45421a43f18f8a 0xfc409ec235027a 0x12f4006841f0f96 0x49c41e43f1897e))))) (q (q (q (q (w 0xaa405b82591266 0x6e600681b90832 0x1f9a12cc5ed0a25 0x1f9a3f2c7dd0cc6) (w 0x345c3ef87dd162e 0x217468b87e490bb 0x321409e43f187e2 0x12f4006841f07e2)) (q (w 0x17fc42c413d897e 0x348c499811f10fe 0x4f43e987eb0ece 0x9b40e181a1001e) (w 0x178a09ec1a10972 0x14c4289426d8ca6 0x21760668a7287e3 0xd4017855b0319))) (q (q (w 0x1b841c287190cfe 0x217455284bf0d76 0x9b442e455b8602 0x1ba46a4826d84ae) (w 0x119c2ad4a47883e 0x107c21b84390746 0x3484640455b801a 0xdd2527c00d046a)) (q (w 0x161c0a94a738056 0xa540b0867e9517 0x2a1e180885d150e 0x2a8e00680331916) (w 0x1c4469082290d81 0x154c52785971902 0x222412a816102ba 0xc040068291052a)))) (q (q (q (w 0x1a9c089831a954b 0x178c30e81bb0da6 0xa2c20c87cd0dc6 0x62411082290466) (w 0x322c01580311a42 0x217455280cf149e 0x3420f84bf0602 0x6840e1813d0ab6)) (q (w 0x6ee27a83f0827b 0x1c9a0e6c00f0399 0x3c43f428b801e 0x156e00785c287e3) (w 0x24e22e1c00f12d5 0x3c4c746a7801e 0x1f3600789228e4f 0xb4214cc00f0531))) (q (q (w 0x3c51542d1801e 0x6e007801a90ff 0x92010c00f0041 0x3c5844025801e) (w 0x24e60078b1a9247 0x1cba4b5c00f1669 0x3c582472f801e 0x7b600781ec931f)) (q (w 0x7c24c1c00f1305 0x3c65f41f1801e 0x28ae1cf836c801f 0x189c09e4a4f8dea) (w 0x2b5c0644ac18302 0x12e45604b0598fa 0x346404ac18342 0x3405988b69613))))))) (q (q (q (q (q (q (w 0x1f2c0dc87e2962f 0x1ac41e487788373 0x6e4343868b0d9a 0x3400480010192) (w 0x2dc4738b8a8d17 0x3458b8c8108aa 0x1b3c33e8bbe8d63 0xc441786b70d7a)) (q (w 0x3435880030056 0xd7422a40038d16 0x19fc5e3468b819e 0x19641158ce88ef3) (w 0x9541438d211932 0x1c6413685e31902 0x1b84371816102ba 0x12246b3868f160a))) (q (q (w 0x70c20f8bc70c2a 0x6040d08463001a 0xa1e5a5818884db 0x291a473c01b0e61) (w 0x107c5e386e10d76 0x12fc25e800d0386 0x291e24481810342 0x2ad464a8c7f0d31)) (q (w 0x185463f8002960b 0x68420f81c3097a 0xc4469040038302 0x154c0dc8a8f115e) (w 0x2b040e1841f0006 0x154c13640038302 0xc045518659086a 0x107c25f86150006)))) (q (q (q (w 0xe0c081c30342 0x122421c86bb0dfd 0x70c0018467086e 0x107c0c0800d0342) (w 0x9b603481128373 0x7e437fcc770bc5 0x18545e386b50d7e 0x70c35d81b9097e)) (q (w 0x6842338439001a 0x107c00184370912 0xaa44f741b98302 0x10643f18a8f049a) (w 0x70c20f81b90f96 0x1b220dcc1811582 0x291c21c41f985fe 0xc0dc841f086e))) (q (q (w 0x25c4c2810e8373 0x5340a881cd0dfa 0x3f407380e50502 0x2a3c3af824d05ae) (w 0x154c3e58419108e 0x11ec0dc87910aae 0x70c20f8003086e 0x60456081a10962)) (q (w 0xc25c813c8007 0x1152001c1810342 0xa09ec18b008e 0x2dc2f141b997ee) (w 0x253434784f90192 0x10d41a28615178e 0x340e181a1083e 0x1aee44b80030302))))) (q (q (q (q (w 0x261610081fd115d 0x291e30a8a9f030e 0x40158031105d 0x12144b4482f8192) (w 0x2b060018aa3883e 0x2bec1e4815f0279 0x1a1c34686cd0cf2 0x4f600680c91902)) (q (w 0x61c18c81fd1b0d 0x1a2435c882e82bf 0x20be19d80028d13 0x18b464c87d502bd) (w 0x142452385710ac6 0x118c25f86e10e32 0x62c136831c82bf 0xb6c34c8afb0402))) (q (q (w 0x2b2c6c28acd0cb2 0x2dc22a815f0256 0x2441784390166 0x1b8430a8ac1083e) (w 0x118c0018887097e 0x345e386ab0372 0xb6c36140098342 0x13f427f85e30c62)) (q (w 0x10e41a28675107a 0x185437280090d12 0x107c0dc8463097e 0x221c00681c30342) (w 0x922004c1810006 0x2a3c154815f824e 0x243e587e3155a 0x189c00181810386)))) (q (q (q (w 0xcec5628b448013 0x33442e84550792 0x24443800d083e 0x9260d084630006) (w 0x3420f883d0ef1 0xd1435d82490342 0x343bc426d8006 0xd1435d82490342)) (q (w 0xf2442446898006 0x58422a85db052a 0x13f434480cf184e 0x221c006841f04da) (w 0x9b60d080030012 0x3420f8b4501c5 0x38e0018009110e 0x1a8c34e8d710d81))) (q (q (w 0x1154146831b0226 0x88411980e30792 0x177c640854f15ae 0x340e18505107a) (w 0x6040d08463090a 0x107c13684390492 0x158c2b886290012 0x38e35d862d0006)) (q (w 0xc456582550279 0x221c0e1857101c6 0x9240c081a108c6 0x107c13684390d76) (w 0x4f2004c0030012 0x2b3455482db05c6 0x92413684390012 0x68420f86bb08c6)))))) (q (q (q (q (q (w 0xc44381810386 0x38e19d8aea8013 0x2832004c0030012 0x4f60ba823f0b36) (w 0x35a124cd170fb9 0xd04538826d8ee2 0x348c231800d0dea 0x2400181c30fa6)) (q (w 0x68425f81b906ce 0x157c3f3454f8302 0xe9c0938d530fda 0x92437a8ab914e2) (w 0xd9c0048003001a 0x68425f81b908c6 0x2eac359455f8a9e 0x29c41d38d530f9e))) (q (q (w 0x1f1423d86f50682 0x118c25f854f0abe 0x12c400681c30372 0x60400480030342) (w 0x9438741b986ce 0x94010871e8a9f 0x342c543455f8036 0xc00683450682)) (q (w 0x21740d084bf097a 0x2ae2314c1b90602 0x2a9437a8c8b0062 0x217431484350872) (w 0x6e425e84bf0602 0x70c0d0841f06ce 0x240018181001a 0x309a001c00301c6)))) (q (q (q (w 0x14fc5b14009849e 0x8447340e3828e 0x14520dcc0250343 0x70e29f81430afa) (w 0xd9e091811f04fd 0x14fc0a1857d0a35 0x6c01287028c53 0x1a7603d80428d13)) (q (w 0x2f62359c4ff0275 0x842a746bb8a6a 0x74418c454f8036 0x1b22361c2711982) (w 0x146a3b8c2d905be 0x2eba3bcc53f0af2 0x162a3eac84b05e6 0x404326807d00fe))) (q (q (w 0x8c00c871c8b17 0x734041871c905f 0x40407e80e701ca 0x6c381482f905e) (w 0x51c35d48498042 0x291e04880a691cf 0x29c611e82430399 0x20be3b986a7105d)) (q (w 0x3f403e80e70399 0x452543c6a70202 0xc240e64aa58472 0x51c2c543098616) (w 0xbcc13e82830be2 0x19341de80889553 0x17c409f85590b16 0x31e45d781010506))))) (q (q (q (q (w 0xef615982f310e2 0x107c22889f709a9 0x1e8468b879e8ab3 0x2b060f7864c93ef) (w 0x1144562c04f1a89 0x2bae07281ec9597 0xccc3f380e312f1 0x216429a85169633)) (q (w 0xccc52881471442 0x2cd616f8ce29637 0x1a225a5c2631675 0x96c59d46898042) (w 0x1a9c50c81cc96c7 0x2cec2fa87fe9433 0x2242f888c09717 0x40413e8aa9027e))) (q (q (w 0x1dd2460c8710506 0xb5c495477582de 0xc82554c5151257 0xc1c0b1432185e6) (w 0x23725d5c2910526 0x1dac43f48dd8612 0x58a5dfc0031172 0x222414a8bd98402)) (q (w 0xd745df87a10602 0x2f1c35f841f08aa 0x19d25dfc0030f46 0x9343d08c27019a) (w 0xcf4613c27d10fe 0x113c06b806106e2 0x1dac20f88b9177e 0x12fc30a8c7f0dca)))) (q (q (q (w 0x2efe00187a3097a 0x1e82640c5ff19ad 0x1ebc0b18c810ea6 0x7d435f845506ba) (w 0x1e8417c8a388ea7 0x214c1168bdd0632 0x13ac33385a5080e 0xdc41b9833b07d6)) (q (w 0x1d4c22780d700c2 0x23f423d872703ea 0x1b3c3768bbf05ae 0x189c30a8bc718fe) (w 0x1dac3d18601083e 0x1d2c25f84bd0962 0x8b600184b90f56 0x93412d8b850f41))) (q (q (w 0xc11687b911b6 0x1e8c45c8c26880f 0xcf437282f30ed6 0x35c0308371066a) (w 0x8b43dc8407089e 0x12fc25e87a3083e 0x8bc08a422d8006 0x2f1c1a18597086a)) (q (w 0x1b3c33986c10e36 0x1440b186b70d7e 0xa4414a820104aa 0x101e20f84551112) (w 0x12fc25e84b90f46 0x1bb6001830110ba 0xcf421c802b06e1 0x107c5e3867f0ea7)))))))) (q (q (q (q (q (q (q (w 0x2baa429c0030f46 0xcf467648db894e 0x28e452784349473 0x12f43d1841f10a6) (w 0x33c00184b9097e 0xc0442e86ed089e 0x8b6001822d11a2 0x1e8443f85ff0f5d)) (q (w 0x29ca376c76b11a2 0xd0c2cb843907ee 0x1afc36786730e36 0xf2c10081630d6e) (w 0x33432e89a50c36 0x13c00183011166 0xd0e43a841f08a2 0xc3d1822d0dda))) (q (q (w 0x1bb612d89a8845b 0x22c2429c8df109d 0x1c9c07e828301ce 0xde41b3875b1476) (w 0x12e400184069163 0x217400684bf097a 0x288455444078602 0x165432c48df8506)) (q (w 0xcec6c28573149f 0x10cc64a8b05129a 0x185463f86e10e16 0x18c43a8895294e7) (w 0x1ac416b872709ee 0x1c74014807510e2 0x1d3c3f08c5715d6 0x1ac615984b10ee6)))) (q (q (q (w 0x14ba376c6ed0e3d 0x17fc0b7829d15e2 0x2dc2f184f10dda 0x1c7a14ec25b0162) (w 0x2d8c3ae878d15d6 0x284414e80c90052 0x11541ac835d0d62 0x12f430a82b30962)) (q (w 0x2cc49f80d0853b 0x29cc21a847b053a 0x12fc25e822d083e 0x1a6c347861518fe) (w 0x22c214ec00d178e 0x14d446f468f8566 0x1a3c4bc87e1028e 0x2baa347c2b30676))) (q (q (w 0x11ec34746b18046 0x185414e88970872 0xa7611684b1083e 0x1bd41cf82b304d9) (w 0x11c1b8468f801a 0x1a3a376c35d08aa 0x12fc25e84b90866 0x214a438c29d045a)) (q (w 0x324c3ea8b1901c6 0x178c58d83650ca2 0x32405980b708aa 0x1b8436686e90d0e) (w 0x12fc25e83350676 0xa74006822d0566 0x21c421a80330666 0xc8452840b7883e))))) (q (q (q (q (w 0x100c39640e386f2 0x14b4051871c8643 0xacc071897918ae 0x63e184818e81c7) (w 0xa7405b80e30871 0x10e205bc22d083e 0x107c51c87531916 0x113c067830110ba)) (q (w 0x3405b80e3880e 0x248205bc4bd097e 0x34418186951ace 0xc9455f861510e6) (w 0x21d420f8451009e 0x165c2d38508853b 0x178c6ad82050dd2 0x1c041bd8465192e))) (q (q (w 0x10d434783750d8e 0x1a4c34b869b0cfa 0x34419e802b0062 0xc9455f822d116e) (w 0x2cc14e8451009e 0x2dc20f8cdf10ea 0x15644698b10853b 0x13c19280b3053a)) (q (w 0x337c05b887508a2 0xde4382429d883e 0x35c62b80750e3a 0xc9445b80b10566) (w 0x10e419e833b009e 0x21d420f8451053a 0x1da2116c22d016e 0xd0c116429d8dce)))) (q (q (q (w 0x107c05b8451064a 0x98c59d87c8816f 0x35c50880750e62 0xc3cf87bb11a2) (w 0x235465b422d816e 0x6e21bcc5ff179a 0x38a1bdc4c3098a 0x8b41a184bd097e)) (q (w 0x9b205bc0b70f7a 0x1bb421c8013073e 0xab425e80b7083e 0x5ac0b8882e81c7) (w 0x1cbc2da8528845b 0x1f943f384eb0a72 0x8b455287dd0ee6 0x1a0c1ac87e100d6))) (q (q (w 0x19cc22a87eb06ea 0x31c6a28489073e 0x1bb421c8013018a 0x12c405b8003083e) (w 0x12e4006847b097a 0x107c21a80e30e9e 0x9b60ec827081c7 0x361432c85a90631)) (q (w 0x1854170863112ba 0x198c20484ea880f 0x15645a987b48ab3 0x1ee41ba806b1092) (w 0x1e2c1cd839f0d06 0x30340098673178e 0x2bac0f680e90dda 0x10d406280c708f6)))))) (q (q (q (q (q (w 0x1dac3d5874b0872 0xc20f80e30f46 0x12f425c84b1016e 0x76409d4013897e) (w 0x1ae17082770c62 0x38e18489710399 0x2dc001861500d5 0x1ae19d833d0866)) (q (w 0xe1435a84b90dea 0xc8c25f84bd0746 0x1ad4035439f8026 0x12fc25e83a3070a) (w 0x2a7c18c406b8646 0x16d627c8c768b4f 0x9ac2f18c7f129a 0x107c30a88fd112e))) (q (q (w 0x1c3a328c323016e 0x19f657584eb0cc6 0x18a407283090219 0x19f42538a510e1e) (w 0x1e22314ca110666 0x18a408f879d0ef2 0x236c38a46298666 0x284431488690f2e)) (q (w 0xde4652462980ea 0x18a42d284030e72 0x23c4030837307d6 0x225c06280d7058e) (w 0xab451d8323016e 0xe7c32884b10676 0x18a625e84bf0026 0x1d8a328c905016d)))) (q (q (q (w 0xfac20184eb0cc6 0x18403b83730e46 0x31406b88f11b2a 0x1d9c19180b7112e) (w 0x12c41cf86290ca2 0x18a61568013097a 0x18a415686011861 0x12fc25e8d748c53)) (q (w 0x4a328c4b90646 0x16d42f1406b80d6 0x23f444b894d04d6 0x107c30a8c7f00d6) (w 0xc8c25f84bd016e 0xc843f3406b8026 0xdcc021877900f6 0x1c7402380750292))) (q (q (w 0x23c44bc804508aa 0x12fc25e841f1472 0x31400983230666 0x225c25880b711b6) (w 0x1f7403587eb073e 0x18a43b9874f0972 0x76401a86b284d7 0xc86170863104ee)) (q (w 0x2b021cfc5950b59 0xa9418583090d4e 0x4022dac5ed0bea 0x227c03d80910d4e) (w 0x198c3da84030e52 0x11c1b983eb09d6 0x23c402284550e06 0x31425388db1472))))) (q (q (q (q (w 0x1ac3dc8651086e 0x9ac3b587ab0e96 0x12f425f80130646 0xc20f84b10972) (w 0x19d46b34013816e 0x10e421a80c5018e 0x359c357832080d7 0xf2c03586150866)) (q (w 0x34228804f114e 0x31c657406b883e 0x307c6bc826b818a 0x81403588fd086e) (w 0x21d422888a7009e 0x107c30a8873001a 0x1ae00980b70006 0x1e32190c04f162d))) (q (q (w 0x2e2a314c1231676 0x3146c846518a72 0x3443a843908a2 0x19f600980b7083e) (w 0xb7c12983d117a5 0xc0c30d8b47116e 0xc8c20f8d830652 0xcf455f804f0746)) (q (w 0x15e412c43298676 0x114212ccb590a7e 0x4c43a841f0652 0x4ec13a4329816e) (w 0x22dc35a82df04a6 0xc1948b11168e 0x13c2198323016e 0x337c19d833d10ea)))) (q (q (q (w 0x1ac009841f08a2 0x2b2c43a406b8cfa 0x1ac20f84370026 0x33746714013816e) (w 0x1b043c585e30dce 0x1afc0fe8653060a 0x2eac14982910d6e 0x1c127841f089e)) (q (w 0xe12035c4bf050a 0x33433f8a391456 0xc03584550ea6 0xa14003841f0012) (w 0x12fc25e80b70026 0x24dc5ec865c80d7 0xa1400383428277 0x19fc14e43298026))) (q (q (w 0xa7619e833b1472 0x28e2035c06b0651 0x2421a84bd097e 0x10dc0628285000e) (w 0x2dc009841f00d6 0xca4670894a8653 0x93c0358435086e 0xa14003841f0012)) (q (w 0x1dd2004c013016e 0x155c32c885105f2 0x1ec412d82a90aa6 0x265a009c0030012) (w 0x1ae00485530aae 0x1f2c03580130fc5 0x5bc42840138012 0x934688885080d7))))))) (q (q (q (q (q (q (w 0x178c12787e300d6 0x4c2aa841f0aae 0xbe400480030f62 0x242ab85530cb2) (w 0x1dbc4c387988007 0xc244374009823e 0x1c9c141813f1172 0x315429540139476)) (q (w 0x149a05bc53b00d7 0x17f443f432991aa 0xd0e00487650e9a 0x28bc43787270b91) (w 0x266c46e87268b93 0x1fcc25285c91172 0xd0c00984c50986 0x1412009c25b0012))) (q (q (w 0x4a1a1c84f14a2 0x4e2188c210006 0x31e40048a2f0e4d 0xc00985fd04b6) (w 0x4e3308a128013 0x90c2e4ccff0359 0x86446a83df039a 0xa6c29d88850ffe)) (q (w 0x17f415082610bea 0x1f443b787c90ca7 0x1f2233ec0030012 0x26004867d02de) (w 0x268233ec53b12c9 0xa9c3e846838286 0x260018009055e 0x215c153c59b0a4d)))) (q (q (q (w 0x9fc393819d0326 0x30c2f485f30336 0x203c433825f01ca 0x35c3a1807510c2) (w 0x66e3cc8c57058e 0x1d92347c4950fe5 0x26220cdc0030336 0x8f40d746958222)) (q (w 0x1ace26287f28d5f 0xef22acc4c50ab1 0x210443583bd894e 0x10c464146b58006) (w 0x12e443a46c78996 0x1ad636386b48dd3 0x1ad2363c0030ec9 0x1d4407419b8336))) (q (q (w 0x14b435acc5701ae 0x66e0cd8003109a 0x2d62380c2f30505 0x14fc28a47538cc6) (w 0x161c0e647698af2 0x1de6105810e8eeb 0x9ec50f89a10399 0x6ac0d7820905e6)) (q (w 0x1e2e332861084f7 0x34b40cd47d58a86 0x1fac55187dc8fcb 0x1aba417c7e50012) (w 0x28c39046af8a86 0x18cc2428c571093 0x9fc12f828305ae 0xa9c41c48538c2a))))) (q (q (q (q (w 0x1c9c0c985e90be6 0x39446380d70d02 0x5143ac8c570e42 0xa26242828890e3) (w 0x67443d8871107d 0x214c093828901ae 0x6761b3882f0fca 0x214e03a80710e1d)) (q (w 0x19ac470853b10b1 0x17ac12f88530d5e 0x1e74141827f0e4e 0x21c625c88b28d5f) (w 0x13dc43885d70685 0xd0e42186af024e 0x1c9c0e6825d18f1 0x20bc0ce83428d5f))) (q (q (w 0x26da0cec19b0fca 0xb5c3ee8515090a 0x51c5d78d2d1442 0x182a1a1c7df0a82) (w 0x1c842f580750ab6 0x14b462b8a2104fe 0xa2441b8541028e 0x14541da858c8ab7)) (q (w 0x34b42ad47e58a2e 0x6740cd80090686 0x156e62285148687 0x824417c7270505) (w 0x14b442981af0356 0x1e744278541028e 0x6760cd819d0686 0x191a1a1c45f1699)))) (q (q (q (w 0x6b2438c8071446 0x149c05b820f00e2 0x1abc63c816b0bea 0x4444b1420f85e6) (w 0x6b411d873b1163 0x1c425c80d90c06 0x97c38f89f902d2 0x215417986af18f2)) (q (w 0x51409f811f1072 0xd0c0ce819b0676 0x66c0ce870118c6 0x4fc08f820e8d5f) (w 0x1644293420f8a76 0x83c35748b78cb2 0x1abe0cd819d0e02 0x1abc46ec2f31171))) (q (q (w 0x83c42246af833a 0x66c38086af11ba 0x190428a420f833a 0x9ea357c2831442) (w 0xd4a13dc14711c6 0xcc45f648df926a 0x14b413d807500e2 0x10c41078541028e)) (q (w 0xe7a0cdc19d0336 0x17ec5d2419d953e 0x238e0fa81cc841f 0xa0c12e813f0399) (w 0x248639388f184fa 0x1f1249fc5691a19 0xa2400187d11a5a 0x260cd80090f76)))))) (q (q (q (q (q (w 0x252e24a84a50049 0x260cd80090fa5 0x1f224b1ca070f91 0x1f4400486610cfa) (w 0x1caa4b2c0030336 0xffc16384d90222 0x66c4b287c50972 0x1f242fd8c630f9e)) (q (w 0x66c00187d10012 0x66e56184348013 0x2400181811145 0x259610086588013) (w 0x1fca4b8cc911955 0x1d1c1a9497981d2 0x261e1a987cc8e8f 0x1f524c4c3350de9))) (q (q (w 0x311c47047d588be 0xcc24dbc541028e 0x9ec3b4807500e2 0x284e0a3852d0a7e) (w 0x26da347c4a50d1d 0x252c0d049b7856a 0x14e442b41a1892a 0x334c40744958006)) (q (w 0x2cec121826302da 0x5b60b78799031e 0x5b40c7cbdb0fd1 0x29c42e4416d8eca) (w 0x1944130888507be 0x10e21efc16f1676 0x12042448385181a 0x194625f88b48b93)))) (q (q (q (w 0x1fa42e4c0cf0b92 0x18cc42b816d07be 0x1e64406841f0676 0xb840018615092a) (w 0x5b6001884d0012 0x172224acbdb11ad 0x169a2e4c33b083e 0x172446b45a78606)) (q (w 0xb844068633092a 0x5b400180090c2a 0x21ac3338003109a 0x8941cf416d8006) (w 0x252e5348526892b 0x14a250fc2b91a59 0x5bc3294a238b22 0xae4696816c8ca7))) (q (q (w 0x2bac35a416d82da 0x138c26f86b58f32 0xc271c76501b6 0x3343614a2f855a) (w 0xb841808bdb019e 0x13dc0c08a51849e 0x243f4880d14e7 0xc4358a2f0006)) (q (w 0x5bc05b416d82da 0x5b2517c5fd09ea 0x2a96334816d943e 0xae43c286531071) (w 0x2417081191553 0x9c427d86309583 0x17243194ac38bc6 0x93c30a8ac28b93))))) (q (q (q (q (w 0xb8420f87dd106e 0x2bae4e780089587 0x5b40048ac11586 0x44426c4ac1954a) (w 0x2c6665d8745160b 0x5b442184b9058e 0x2b0458dcaa50572 0x5b45548aa49583)) (q (w 0x22552c009139e 0x2b040b687dd14e6 0x5b65758aa5000e 0x2dfc2c884b917e5) (w 0x5b60b68b1a94e7 0x1a62552c5930d31 0x15ca560c4890902 0xde442b4b1b9a76))) (q (q (w 0x2d4e15680d6968f 0x203c1318b3b10ad 0xab40518b5300e2 0x29425c2c00316c7) (w 0x2f6c30a82e10b92 0x20340c08b850fd2 0x1726001800910d6 0xa925c2c4090fe5)) (q (w 0xae43ea4ba58616 0x2eae2a08c288fab 0x3ea5dfca1f0b91 0xabc33e4bc781d2) (w 0x244e7883897a7 0x2efc2e4816d17a6 0x13dc561800897a7 0x29443ee4ac395d6)))) (q (q (q (w 0x244e780070302 0x29465e98bbf1586 0x5b415c867d10b1 0x69a0b6ca510b92) (w 0x2da2e4c11f0242 0xd6451140b78bf6 0xc271884094a3 0x2b0e0888b2089c7)) (q (w 0x118425c80031986 0x138e21884e30996 0x33e41bc82190535 0x16ba575c85702de) (w 0x4444a44405880a 0x1d0c04980ac9293 0x1fcc18c821f0472 0x7b413784e501d2))) (q (q (w 0x1bd41cd8ab901b2 0x1e6440689690872 0x12f4590c33b1082 0x189c20f84b1097e) (w 0x235c3b283010012 0x129c271866310ce 0x2efe001884102da 0x186c590876112d1)) (q (w 0x36437c84df1166 0x21d406787b3181a 0x2034313841f177e 0x235c3b283010012) (w 0x129c271866310ce 0x1be6001884102da 0x197467f8a2310ad 0x203c46d84b1098a))))))))) (q (q (q (q (q (q (q (q (w 0x68c03a8071032e 0x1d9418087990df2 0x138c46b816d1082 0x2f6c00446f98006) (w 0xe1451584348ec3 0x33c2278c0d1472 0x12f425f841f0ec2 0x10da3b0c009018a)) (q (w 0x1d8446dc4391312 0x12fc0b68627083e 0xc0409d4761897a 0x31c4c4c6730d6e) (w 0x21d406680cf0302 0x19043a34a238012 0x49c28a89350a2e 0x13d429a8a23117a))) (q (q (w 0x10c4253876110ae 0x138c46b880d0012 0xc37c884d1082 0x2b0c3a144e382da) (w 0xc06c80770df3 0x10c426584610972 0x8ec0e644e389c6 0x60409d47478482)) (q (w 0x33c33986b70602 0x2406280c70dd2 0x24d62d2866c8277 0xc4c1e88cc71ad9) (w 0x1ad43b24b2185be 0x63c25384b1055a 0xc420816d0012 0x124c25187f2831f)))) (q (q (q (w 0x129c19d8bc48d6b 0x21040c7844f0962 0x12e400184e302da 0x2d8c51187e8831f) (w 0x1ecc001818f101a 0x7e617d81f8831f 0x15643a9840f160d 0xc42684eb168e)) (q (w 0xc241f3810e960f 0x15e420488f30b96 0x128c3f98b470a7e 0x1d9451d8b070926) (w 0xc258884d0f32 0x23ce00187e911ae 0x2104479880d0ec1 0xc0b684e3031e))) (q (q (w 0x1d4c2f6876891e7 0x2c1c0a1800e960f 0x2bac253857916a2 0x1fa446b80030f32) (w 0x288a007c0031082 0x2134479800f101a 0x23ce001816d031e 0x145a575c2d70201)) (q (w 0x13d429a81271346 0x213420f8857117a 0x3c47980090006 0xc0b6818f109a) (w 0x3082479c4b9001f 0x3c265843111ae 0x184c45948d78006 0x319a5a3cb59160f))))) (q (q (q (q (w 0x25243a180770996 0x21345a38b5190ce 0x23cc0b684e3031e 0xc46b8301001e) (w 0x1a9c5388c0091e7 0x29c45fe4b4785da 0x14fc2bc8b47162a 0x138c0c7884d16a2)) (q (w 0x126c3f983010f32 0x235c0b688f3095a 0x732007c003001e 0xa942fa8261054e) (w 0x2aa20c7c5ff0612 0x138e0b6800f0cc2 0x138c3ee87f50ec1 0x235e007816d0cc2))) (q (q (w 0x237a479c7f51445 0x49c41b86bb09ea 0x20e445e87b31942 0x198415c84310146) (w 0x235c27187dd11e6 0x5b400786610012 0x215235dc4b909c7 0xae43cb87e70ca6)) (q (w 0x237e35d887491af 0x194a479c41f1595 0x2c1439d4653855e 0x194c35d84e3058e) (w 0xffc00782af0c52 0x2c14396462989c6 0xae41ff86bb058e 0x235c31484e3001e)))) (q (q (q (w 0x138e0b6800f0cbe 0x33c00680cd1311 0x60427186bb11be 0x107c21c8009018e) (w 0x235e19e89888c53 0x3435d81810c52 0x138c46f80cd019e 0x117c41c44e38012)) (q (w 0xae433e86110c53 0x1f8439288388d77 0x26261fb86f491bf 0x237a554c45f09d9) (w 0x3c565c2b90cfa 0x1d8425c84e302da 0x2b2a3b0c4b9001a 0x138c007816d1446))) (q (q (w 0x1f820b6c761001a 0xae433e8cb31852 0x34271800f0276 0x21d209dc16d0ec2) (w 0x1d863b0800911e6 0x2524479c2c70e75 0x4ec0b687610602 0x3c27182b90cfa)) (q (w 0xcf419d873c8277 0x21120b6c4390bc6 0x1f845d5873d9806 0x138c00782b90cfa) (w 0x1aea3b0c41f0276 0x138c00787b31942 0x33446b44e38276 0x12e437488ad019e)))))) (q (q (q (q (q (w 0x2409d818109c6 0x4ee3b08285000e 0x138e08f87690f2d 0xd0a35dc12d1105) (w 0x1d863d787ab0bf6 0x1da641c8b81106d 0x220e588829d0869 0x10cc327856112a1)) (q (w 0xd6422a48d788f6 0x2b2e02d89aa9447 0x167c1f183e71279 0x86c48889e8960b) (w 0x2c562d082150432 0xf34489835d18d9 0x289a5a3c33b083e 0x14f44224b518802))) (q (q (w 0xcec4fc4b638a6e 0x27e629b8b630f92 0x2cba58acb051629 0x2b442894bbf98a6) (w 0x38c07285871342 0x167c1f383e30216 0x27a21f3c4f50a66 0xf9c2d089ab042a)) (q (w 0xa6c18588d487cf 0xf9e1f3817916fa 0x28e2348c4a30d21 0x294c4c943238646) (w 0x2df660188469327 0x25e25e2c61f0c95 0x25e607e87650ab2 0x114a5e9c21b1221)))) (q (q (q (w 0x165434c4bd9819e 0x144c545851697db 0x5662bc81589517 0x14aa5fec3290a55) (w 0xa5c44281cd17a6 0xe640e6429784c2 0x1884075859b0b32 0x15fc2c085ed0c3e)) (q (w 0x2f4e2c081cc8aff 0x277260fc1750d4d 0x17fc65a49dd847e 0x3a404387f2984f) (w 0x732614c0fd0202 0x4c41c4117822e 0x13d46358b788027 0x2edc50d4c318a7a))) (q (q (w 0x197c2bc85e50bce 0x77c28a4a1b8a7a 0x126c3264bb7973e 0x56c5284c458c3e) (w 0x11ec4b48b6298a7 0x315632f89d3083e 0x1e343ae83091301 0x160462a864b0be2)) (q (w 0x315632f89d30a6e 0x11ec20f89691089 0x274c29b8c550c9e 0x56c4dc4c558cbe) (w 0xb5c2ae88449373 0x197c4e9853718aa 0x197c4e985370f92 0x15fc476896898ab))))) (q (q (q (q (w 0x4bc43c48ed8cbe 0x318e23d896890f3 0x23b64768c678c9e 0x107c43c856118cd) (w 0x220a633c65f10f3 0x2b641e08897181a 0x15fc325847b0936 0x12e41278bd9108e)) (q (w 0x33432f88d9083e 0x318456c457f8dd2 0x15fc3248c450bda 0x319c3ef88d9108a) (w 0x2d8a2bfc0070cbe 0x15fe32f857f10f2 0x1ce411f8bf91239 0x1a9c25c84d70222))) (q (q (w 0xd6c48948798f12 0x2f641398c0d1622 0x220e20f84b9049e 0x166c4418b6310f1) (w 0x1e243ef86a7108a 0x15fc16b855d108e 0x14dc476457f800e 0x1f1c32f841f0f92)) (q (w 0x17b4278819a90f3 0x14dc353859b01d6 0x1f1c4ba88790f92 0x107c62a857f0ede) (w 0x844488419b8cbe 0x7341f082a70aff 0x187c31085811996 0x192c32789230bda)))) (q (q (q (w 0x23643c285fb18c6 0x20e429b865f083e 0x179400942a78eb2 0x197c22f8b870c12) (w 0x17042774879854e 0x21e422f84a70c9e 0x1e92153c65f054e 0xcec15385c185ae)) (q (w 0x2e1c42242a78336 0xa9c41b845f16c6 0x2e1a153c19b0cbe 0x1f2443cc53708be) (w 0x66c15387c511db 0x14f43b6419b8cbe 0x1cec0488bb4854f 0x3dc25c84d70222))) (q (q (w 0x11ec3c6875d0d4e 0x14f4305860901aa 0x18a421882a70cbe 0x18242bc8ab31862) (w 0x10c432f8a1b0a7a 0x14dc3d7419b8336 0x1a22304c65f13a6 0x11ec1e0864b0c3e)) (q (w 0x1ba4067896918da 0x1e8c3d8865f11b2 0x18243d0841f0676 0x33c655890a8c53) (w 0x7d406380c50dd2 0x1dac31486a70872 0x107c127833b0f46 0x1eba304c6090f42))))))) (q (q (q (q (q (q (w 0x197c30487ab10f2 0xf5c08546098f3e 0x1a242ce809b0b96 0x3d4256849b0d4e) (w 0x14f455982a70e96 0x1dac30487ad0af2 0x3d6218865f0336 0x66e6678c4118d9)) (q (w 0x217c2cec33b083e 0xcec2e045cb901a 0x182446c89788c13 0x172c42084a70cc6) (w 0x173c2c888648b97 0xd4c1d584ad0c13 0x14545db82f50082 0x14c427a8b9f0a26))) (q (q (w 0x215c25c85790862 0x1edc2e5884d1082 0x2312314c0f50fa2 0x198c2e5884d094e) (w 0x2e7c29888568edb 0x129c17a8b590bda 0x198c2e5884d0af2 0x1f443db86290eda)) (q (w 0x14c45b840f581ea 0x17f4158860c8b97 0x1db61848ad48c53 0xa5a432c3090515) (w 0xa5e43283090bea 0x197243cc5f11a35 0x19ec3b8491d9b0a 0x25d60ae89989247)))) (q (q (q (w 0x2f6433d877104e1 0x25d4127812f083e 0x195c2ca8aa492f3 0x141416f82d90bae) (w 0x10cc241847d0f4a 0x3425c812f1576 0x1dc41a087a49437 0x31c606867b070a)) (q (w 0x2f6a1a0c00d018a 0xd064ba8341019e 0x45a3bac6210ee9 0x45e32685870612) (w 0x2a962c284ad0c8d 0x237a5b8c3030fad 0x1aec1384bb597b2 0x12e41818b2097f3))) (q (q (w 0x2dfa590c2d9001a 0xe842bb4c31962a 0xec01c851698ab 0x319e0ae894e98c3) (w 0x201a635c67b0ee2 0x1dd43274807875e 0x191a3bac6a70c96 0x15846a94807900e)) (q (w 0x11ec1ff8c6d8c8e 0xac468d4c77912e 0x164c51c4c798be2 0x22b45ec865d019a) (w 0x31e43ef83010dd2 0x212c44b847d18ee 0x12e420f8c03108e 0xc043a74a39801a))))) (q (q (q (q (w 0x274c2c88c310cba 0x31de25c853316fe 0xcf433d4a399472 0x22b45ec8771019a) (w 0x2dbc3f088830dd2 0x7d43ae8c6d0be2 0x11ec428878d0eea 0x3442a889707fe)) (q (w 0x107c60184b9108a 0x26cc29348ad9472 0x274c3ee8759162a 0x20dc2fd853309ea) (w 0x12fc25e88da9367 0x22b44d9883891b7 0x2e92456c41f1806 0xd4c54549b382ea))) (q (q (w 0x2f64066816c9473 0x12c4127861310ea 0x2f2c27487df10e2 0x129c22f8725001a) (w 0x5b6456841f1806 0x149c29281791355 0x107c39e4ba58b42 0x4c16b8d188e7b)) (q (w 0x7d458388510ffa 0x2ed43c688df0eea 0x1cf422f84e90962 0x5b4265841f094e) (w 0x16744254013915a 0x216c41f8c7702db 0x286c5fb459d801a 0xe146208c0c8e7b)))) (q (q (q (w 0x10cc241847d079a 0x1cf4423843399ee 0x34cc41b473d801a 0xb5c46b48ad8e7a) (w 0xcec20f89690f4a 0x167439e883711af 0x5ec1f0857e8b3b 0x149c292805d1356)) (q (w 0x31dc4e98759162a 0x16742fd853309ea 0xd74489457f8026 0x11f41e68385181a) (w 0x3420f8cf70906 0x15fc42a883910a2 0x22cc3ef457f8026 0x13a430984b111ae))) (q (q (w 0x1c945e584a710e2 0x16762bf801308be 0xc040fa87710631 0x211446f867b0eea) (w 0x12c45da88d70f1a 0x31c20f84a709d2 0x117c265800d018a 0x167442a823510a2)) (q (w 0x1d2a009c0130afe 0x1eb429989d31862 0x1e8c3d887ab168e 0x12c4459457f8f6a) (w 0x167643884e90c26 0x1c942538bcb0f42 0x4c3d7857f08be 0x30c415883e68027)))))) (q (q (q (q (q (w 0x20fc5bf87970aff 0x20fc42a876302da 0x4c330885b1012 0x1cf611a8cc482db) (w 0x34f43708d850631 0x16542c986e10ee2 0x120c23e873d0aa6 0x235e11a800d112e)) (q (w 0x16b42b089a316f1 0x235c41b8235083e 0x268246fc41f1806 0xe3c49e80e3029e) (w 0x42c48880e50422 0xf841ee805d0f0a 0x149c02e89ab0eb2 0x237c4e9c5910a4a))) (q (q (w 0x20dc2fd853309ea 0x107c601866111ae 0x734130898091bf 0x237c41c4a1b8612) (w 0x10ca46bc66111ae 0x10ce25c8abb001a 0x1e9416b88790c99 0x1f7415889510ac2)) (q (w 0x3406280c712f2 0x13dc456833b1076 0x287403c48798866 0x4042f6807d0106) (w 0x180c35381ef0c9a 0x35c06d8a3b10ca 0x1f742fe82b11072 0x12c425e87590682)))) (q (q (q (w 0x13dc1e688ad10f2 0x1984219883b0f0a 0x15dc0e78b9e8683 0x3bc2d683f70ac2) (w 0x3431385ad846a 0xd642284879879a 0x107c43c85910a4a 0x274c64b487989ea)) (q (w 0x17ec29984f510f2 0x21e621988371072 0x189c29984f50b59 0x12f41e68837001a) (w 0x235c219834110f2 0x274c009866102da 0x20e42fd853309ea 0x235c2198341106e))) (q (q (w 0x5b6009866102da 0x2dfc3b5857f0e95 0x8943b843418f56 0x1eb41a087ae8aff) (w 0x1e8c3da87ab168e 0x4c330816d0f62 0x1eec48483e68027 0x164432e874d0602)) (q (w 0x1dbc4fd87c716fe 0x298a0b6c7c90972 0xd0648480d700c2 0x1ba41f3cd211915) (w 0x8d43de833b0682 0x2dfc2c88cc48683 0x8d40b683410f8e 0x1dd20b6c7cf0f92))))) (q (q (q (q (w 0x117c5e54341894e 0xcec1ba45ad8f8e 0x2aa4251837a90f3 0xdee22f866109de) (w 0x21e606c806110f1 0x117c3a6837b07d6 0x19842d6816d0f8a 0x4c3cf816d0f8a)) (q (w 0x4e07a80130f92 0x1db20b6c12904e1 0x2b544c74297852e 0x236a1bdc5ff0612) (w 0x6322d6c627083e 0x19723b6c0d900c2 0x2c84241847d17da 0xb7c1e684b9112e))) (q (q (w 0x29a4297447d85b2 0x161418581750532 0x129c64681170ac2 0x26ca456c5ff09ea) (w 0x20c67748d78bfe 0x40446dc08703d2 0xd0446fc1cd0c72 0x22b42f8862111ae)) (q (w 0x129c16b87990862 0x219c11a847d1082 0x13d442f880d01ea 0x1f443db8c03109a) (w 0x10ba4bcc013083e 0x1d92060c0c108ea 0x16b223ac01312f2 0xa7421c447d88fa)))) (q (q (q (w 0x93c5ec8875019a 0x107c1e684750fd2 0x1f4407a886708fa 0x215c009885f101a) (w 0x17c446b429d8026 0x1fa43ba8c6d08eb 0x220c336847b0eca 0x217c26583ff112e)) (q (w 0x300c4268799101a 0x9ca23ec867083e 0x22b435388d7049a 0xd0435388de8b5b) (w 0x16b42f8862111ae 0x8d43cc84310eca 0x300c42684f510ce 0x11f442084a7083e))) (q (q (w 0x3d43e887b7053a 0x1940c5447d8026 0x1fa423e88568b5b 0x4c3e8829d11f2) (w 0x5e41b0852a853b 0xdec5d28083101e 0x32342f685f111ae 0x3942ff84a70f32)) (q (w 0x4042a68bbb0eca 0x129c16b837b81fa 0x1edc43384331082 0xc2c5d687f288fb) (w 0x192c08b858509be 0x220e25387990c9a 0xd040e6863911b5 0x18e627a85f111ae)))))))) (q (q (q (q (q (q (w 0x22444bc06d101d 0x161c2c2803701b2 0x3a431c864d1106 0x3f4080879901ca) (w 0xb4c3b28883894e 0x3042ff847d09ea 0x210425382d701fa 0x10c43db88670866)) (q (w 0x107c3458c6a88fb 0x1fa423e8856915b 0x1edc406885f115a 0xa7406280c701ea) (w 0xdea23ec0130fa2 0x39c441437b894e 0x129c21880fd06f6 0x1edc2ae884c86f7))) (q (q (w 0x11433d891c9107 0x14642c8834d0656 0x33fc09381290a5e 0x2a9426f80d90eda) (w 0x130c26287f30b0a 0x17fc0ba85b5046a 0x1e642198841094e 0x1d9446b82630be2)) (q (w 0x217c40680c7018a 0x25c10d8d06808b 0x12c402248ad8136 0x16d444188ad021e) (w 0xbd4353830902ea 0x129c3cc85ff06f6 0x219c3b284331082 0x2f743f440458f6e)))) (q (q (q (w 0x219c11a847d008a 0x1f4414e87b701ea 0x96c51640458026 0x11f61568c7a86f7) (w 0x2bf2271c12509c5 0xc9c48f48838bfe 0x237e0ea8aaa864f 0x284a48ec3671241)) (q (w 0x2c8c478491f8566 0x24862a8893e91e3 0x22b249fc5511a5d 0xd9c43f42138426) (w 0x230617988c0915b 0xf7a4bcc30515d9 0xd746c343df8a72 0x274e1928d5a9367))) (q (q (w 0x25da116c16f0459 0x29bc08a49779576 0x16d62f385b4822b 0x231a4fdcaad1835) (w 0x5459e4a1385e6 0x17dc22385111722 0x12ac13e85f10c9a 0x110a516c2f30506)) (q (w 0x278c24f84590bd2 0x2cfc5c149e38cc2 0xc9619289b294d3 0x45a4d9cabb13a5) (w 0x4942da41178d4e 0x274e2fd8bb88b6b 0x283e17984a7141d 0x2aa64e98d170fc1))))) (q (q (q (q (w 0x30c43ef8d3314c1 0x1d3c3ee87e105e6 0x24245548d171557 0x23741a14aa984d2) (w 0x2aa613489091552 0xbcc46e89f91829 0x27e615b865f04d2 0x2b5658880670cfd)) (q (w 0x2bf619d8bf714c6 0x180c0ab81eb0c91 0x36c06b80eb0072 0xc0425c865d0b22) (w 0x180c60188368c07 0x1c045eb85f10bea 0x2aa415b841f05e6 0xfdc0338ccc8c07))) (q (q (w 0x12e45cc865c962b 0x1c8450e80d69643 0x1c0450981511642 0x13d429985fb056e) (w 0x2cfe62a85ae9647 0x2aa41808b230c05 0x33c0668afc8c07 0x214441c86e9108a)) (q (w 0x1c7a57ec855079a 0x284c06b815100da 0xc044a4873b0e02 0x2bf441c8b4790aa) (w 0x344fc82b70c06 0xadc5074aa99552 0x2aa65548a0f8cc2 0x1d8257ec26913ed)))) (q (q (q (w 0x2aa430184cb056e 0x180e0098aa90f5e 0x192c327862117a5 0x20ec09d47618d4e) (w 0x15045be813a9553 0x7c3294b7d883e 0x211c4288a2f945e 0x107c09d87e31806)) (q (w 0x15545ca87ca9707 0x2e0c20f813b0aae 0xae462f45558c06 0x51c35789b68aaf) (w 0x211c09d42b5856a 0x15545be82b50f66 0x17c415242b58c06 0x130c35945558bca))) (q (q (w 0x217c007829c8c07 0xf3434c429d856a 0xa7668b829c8d5f 0x1fa2359c00f0f6d) (w 0x38a14ec2b5053a 0x144a3d9c3091452 0x14c420f84f51346 0x215c601884d0af2)) (q (w 0x268e15a8867083e 0xc8c4dbc61b1165 0x10e443a80cf019a 0x268c1e6885f083e) (w 0x10e2514c2b5053a 0x3340678b7d8646 0x5845be4b83883e 0x12f45c1885d052a)))))) (q (q (q (q (w 0xc0442f841f1452 0xad44d183cd053a 0xdb458a8370853b 0x217c14e86b29347) (w 0x3a4086429d856a 0x1ace68b8012856b 0x290a514c2b71555 0x1d8c3a0809900da)) (q (w 0xffc2008b2b0e2a 0x311423d84ad09aa 0x77c0f583590c9a 0x19c2f8815706e2) (w 0x2f5c5298029067a 0xbcc38088c719ca 0x21d406782b704d2 0x290e4fc8a290972))) (q (q (w 0x11ec39482f314d9 0x1eb41808bf71292 0x27e452187b50f42 0xc045918b469487) (w 0x27e452182b71452 0x298423d8a6493f3 0x28a641b833b05e6 0x28a41808b231071)) (q (w 0x1acc15b89f90fba 0x219a359c29d0026 0xa743e880f50866 0x16fc32640f58f6e) (w 0x17ac2f885f5143a 0x3941408995101e 0x11ec08080fd14a6 0xbcc01480d912d2)))) (q (q (w 0x10c4230885719ca 0x33c134829d083e 0x1fa43b284b910ea 0x213442080f51a2e) (w 0x348467244338d66 0xa742198867046a 0x12e443a80cf04d2 0x1edc07a8d170fd2)) (w 0x219c6b31082 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1182075622925584638699248678375628351238979588),(3,1491011),(4,92914571714612),(5,436896998047211552),(6,67),(7,1116985623434682453),(8,98967322140813),(9,76473745379914302614069333),(13,119860593524869),(16,119860593524871),(18,119860593524883),(19,657604719426961424),(27,120960776110213),(34,76473081297127649070211157),(53,9076843046387410321542),(81,12349415557),(91,9187519004477435986054),(95,623996137076612135549507199131),(96,14228807835),(105,10256777048639016419346),(110,118760477753477),(113,8191178623127905386655),(117,9187550532977523703905),(118,1126021967399051411),(119,62129789599785),(121,999920623982592141),(122,626472619920803063357833404501),(138,37480869804611960046108720),(139,626473226191728011716364353695),(140,68725986992188),(141,68727060865077),(142,77380586962747861326274601),(153,563003284902903825),(156,10773132750418941878276),(157,92915846799445),(158,8892371075658985758865),(169,810742502202318980),(170,119989097627488584571437060),(171,1026915284316102788),(172,76473450488720902581428356),(175,101167216959525),(177,1324083581899038726),(178,1324087980348203014),(182,270245118056177705),(189,819750800968704134),(190,1035927981531660455),(191,1035923583082487942),(193,279256165937225769),(194,2287666511357753499685),(199,596757225156310956348273868959),(202,1107989974219120679),(205,17614319707706769028944478823967531049),(206,67077793480751),(207,55531914371117),(208,8302030241950336450612),(220,981897982156111924),(221,1085497268072390852),(225,1085493419445690537),(228,212945636320753039272520499204),(229,50583239294981),(230,102266259734690),(246,999920074428244122),(247,15906603181),(248,1040433780048076967),(252,1819512527802261548),(255,30239925592079),(262,8301967175610688299143),(263,1121523315305283753),(265,9076838540035581272207),(278,76473081477272187075551286),(292,1139533863174537270),(300,77380587593330983257538729),(307,837769598330101906),(309,2150145887743171664255145149112326),(310,490925348289396781),(317,76473118411300978417803400),(323,7010591510949131485192),(324,563003285574426679),(325,1040435979876753580),(331,4990047236500270389083384348688543),(332,1013422079700615327),(333,104465954168998),(334,1139476682261569556),(337,101167217877125),(339,9335174030110769184956),(346,122060489080991),(355,12349415569),(359,138555311210687),(360,105015844151461),(361,1108009767241474203),(362,9224227824150620029087),(373,563017031214735452),(379,508950742452011053),(388,860288145685758111),(400,319785261900931076),(401,32039855016569794759639046),(402,262470492369517728868474404903),(403,32039670540121858879045636),(404,609139043437913678974176051366),(405,887298196832829572),(406,896305396087570564),(407,950348591616016516),(408,124804368744580),(416,9445872502354197463202),(417,1139547611433017528),(419,11953940565911115702276),(424,125358554316997),(425,116561924366468),(426,125358017388676),(427,125358554259588),(431,1468220762757849094),(433,1121531562716569781),(435,12349513891),(439,68723033915428),(444,8855477612800871088297),(445,125906363785349),(446,141302277578865),(448,32038674285319895036256262),(450,15053020595190753755202),(452,923326993851793540),(454,55531042136100),(455,932334193106534532),(457,55531511914532),(458,986377388634980484),(459,53330475032593),(460,119860593524899),(463,62129655119919),(478,139103321890985),(486,7584014415),(488,1842030525603495980),(489,9335174030110769250488),(495,8892371076209278525602),(499,215421516141055870893534928917),(504,9076626847213997539487),(508,3726656680788855595061),(509,119989023840511190087385094),(514,508967237542346769),(515,1819522976518586421),(524,7181320242),(535,119860996235410),(537,76472970814821590417203285),(563,52232909922324),(570,1130530512345358495),(572,9224385468831423414426),(574,1044935730206638215),(586,7584186415),(587,139102919524565),(617,981901280825409620),(625,1139536611148849264),(633,138554573168781),(643,851277648030400656),(647,128106796458149),(655,120960776314949),(656,1507337),(657,1013428677710045383),(660,1071984270166769830),(662,125906229469331),(679,1135026966690889852),(682,138001461469350),(683,1153058409375604905),(684,9335137992517053178015),(685,70126147164364328347664516),(686,454910295635566633),(687,126458468614348),(697,13429734148748914294828),(698,76473782525632611971645460),(699,307042076661112988414421516332),(703,14905478176593420918833),(708,71637304344289428509073540),(709,76473782543651419735949457),(710,1135039063399170220),(711,1135037413527748780),(715,1648379043718479918),(718,633901773527669425849100861495),(720,131957436039342),(721,131407076245678),(723,8187772975),(726,26391030841351),(730,9335074939371007557791),(736,851235859474063401),(737,633901471333153050184327233708),(740,1044936280432255139),(741,1085497268072390820),(742,2292174756913011676966213927624710),(769,9150598493085333971064),(772,5132046388157991807970758341558366),(786,138555311210682),(788,140754200232119),(789,14905469166097913233458),(794,68726725247036),(795,68725651152941),(796,344407464538161139751875642345475376668813),(797,1121531562716471480),(808,68725315854391),(809,1121523313090568354),(823,1751936540138848260),(824,53332153114694),(825,1769950938648330244),(826,1787965337157812228),(827,68727664771125),(828,1751958533056086060),(829,1823994134176776196),(830,1153058409308160169),(831,1842008532686258180),(832,115460868882579),(833,9335097462319832473769),(834,123708816703633),(836,981897982156013608),(837,47834259185671),(838,3318037),(839,1117016417478754424),(840,9335065932723455041701),(842,6510313489),(844,262470492037476332793191841836),(845,3350807),(846,882795696649994373),(847,3726679202636424126496),(851,139100905914530),(852,3318049),(853,3350817),(855,2292174755705008275632159359090732),(856,122060555935891),(857,76473745578072686218371157),(858,9335169517714511872120),(860,3252519),(861,2150098843603716500108249126813702),(863,3350823),(864,1769972931565568044),(865,2028404387190916764624879892971526),(866,1783483730447679532),(867,136350045757525),(868,1819512527466643500),(869,1842030525804879918),(870,14352044320389790793794),(871,14499618272979467206722),(872,14794766178158820032578),(873,37480611392548597437677612),(875,8389255239),(877,3318085),(878,3318087),(879,1472713363241877508),(880,14942340130748496445506),(881,26643038307),(882,14610298737421724516418),(883,27381235811),(884,53332153114646),(885,3187055),(886,47834259292167),(887,1153058409979633880),(889,131957436039345),(890,307041169819187842248950251586),(891,3318109),(892,1116971880478941278),(893,12950091770787864870978),(894,80273342496875),(895,2474716445160298565976895856853042),(896,139100570427556),(897,756685010740740136),(898,1026900988382969956),(900,954843394345042004),(903,1134987379439861884),(906,1080944183911415920),(907,80273342496854),(910,819735405523927094),(911,126453636186244),(912,1008886589873487968),(914,139104932864183),(915,103915996954786),(919,633901773564598946092073427106),(920,810728206269186100),(926,62129789739049),(927,68725315878991),(931,837766848812695697),(932,86871217586308),(936,8892371076208741654664),(937,9335178533710396661980),(944,9445872508950931685538),(948,9445854485204156842080),(950,118750477361188),(952,1819512527668027438),(954,9445872502353861918882),(956,999896435800662158),(957,8523224525002509770911),(959,9445872495206566863053),(961,9224493560170953719986),(963,1153045214430691535),(965,9187564043776003080376),(967,136901480038463),(969,454900949786730532),(970,2515281262251981731508037960171586),(973,125358822826131),(978,454900949786730537),(985,8191178622027722645649),(991,2150098844208105591415719610859524),(998,76171182117838041390874820),(1002,136905372737705),(1003,2150098844208105591415721020260358),(1010,76171182117838041390612644),(1014,12282405028),(1015,8412544059460740776073),(1017,1117012568181407864),(1019,486444289120182308),(1021,8560329705973257527462),(1023,8560329705973257527465),(1024,121503618965591),(1025,68727664844845),(1026,77380144857964065217847501),(1027,77380587633869427754893521),(1029,77380587588826833874518229),(1031,1116972980930379896),(1033,77380587588826834210062549),(1039,43985162919943),(1047,828761848916770978),(1054,391858250309730311),(1060,8264970100271846834272),(1065,1135000024628928636),(1070,47832917008403),(1072,68727060865041),(1074,8523224525002107011231),(1078,1139548160517644476),(1079,1107989974287311029),(1080,633901773896658352168423358680),(1081,8389378110),(1082,51682885672982),(1083,68725181653069),(1084,118754034491472),(1085,563012082606972964),(1086,6308913214),(1087,1107986675685302434),(1088,108313439240333),(1089,8892375605650314944687),(1090,1071984270166614182),(1091,68726255427661),(1092,60477300727830),(1093,6308683798),(1094,1013432525396541492),(1095,51682885394454),(1096,138003475005653),(1097,9445872506202152960213),(1098,34088551882774),(1099,9150242665829321703544),(1100,103364764524684),(1101,8744711522236567945300),(1102,1153060609405583580),(1103,114358941237381),(1104,977373484559269928),(1105,101712879058984),(1106,1139543212245655733),(1107,8389509214),(1108,7382745171),(1109,55529901023268),(1110,135252279746741),(1111,8389509182),(1112,62128917299217),(1113,8188051511),(1114,8389378103),(1115,74357498236005665353973822),(1116,135802304004277),(1117,25994340339658275512434692),(1118,30240126828564),(1119,30240126607365),(1120,9335133486166230605993),(1121,12818186272),(1122,9445872508951536042172),(1123,103366442524819),(1124,140754468692149),(1125,101710597357608),(1126,139102718173394),(1127,136901815623861),(1128,101708449873960),(1129,1842001935952134150),(1130,131957435981998),(1131,1040432131183337631),(1132,1153060609002676412),(1133,8707894651364618641549),(1134,139104798310581),(1135,37480832969660160073408558),(1136,9445854497302006636713),(1137,102266125434927),(1138,9076883578782177681577),(1139,1040457421158785193),(1140,116010826260646),(1141,6308741171),(1142,9445854494552757796916),(1143,46733808001044),(1144,846777897163538601),(1145,126456186609680),(1146,51682885484566),(1147,4026982432),(1148,32989040254996),(1149,62126098292768),(1150,8389361724),(1151,14497021961),(1152,1135011022027194523),(1153,8389492796),(1154,8389361717),(1155,1121512867863625780),(1156,136901613240372),(1157,3691397158),(1158,4612194980717128228932),(1159,123160269275291),(1160,1008915730689941646),(1161,53332153090118),(1162,13540387581146570522690),(1163,277332120402534598015944507438),(1164,70126147164355522254413862),(1165,2535563670948496279326199804018734),(1166,101167217885353),(1167,1139543212245295273),(1168,309519165997544756919495245870),(1169,262463237855265752722788368388),(1170,623994324093810174514053849224),(1171,999895335752163470),(1172,130299711848496),(1173,130304812490874),(1174,563003286044147789),(1175,32989040255012),(1176,67627213692964),(1177,101167352160420),(1178,141303889002609),(1179,34088551882790),(1180,1026940575633998021),(1181,120960776315027),(1182,999899184512622734),(1183,279807395833728110513388732462),(1184,14647138180723541983236),(1185,1769481),(1186,9445872497403911454782),(1187,454892702644117542),(1188,62128917037073),(1189,609136625549358410579149946928),(1190,8389492828),(1191,3691421734),(1192,486444289657053225),(1193,8855464076159572877366),(1194,833265998501306502),(1195,62128917102600),(1196,120960977436831),(1197,68727664943149),(1198,563017031214342189),(1199,4612235519708495314993),(1200,62129655521321),(1201,9187509991781629853748),(1202,67074370428967),(1203,55531511914516),(1204,55531511914578),(1205,828761849185288354),(1206,55531042029576),(1207,113260906021007),(1208,279798629830038617867136581636),(1209,10603995231),(1210,4169419054460850004009),(1211,549500733499228204),(1212,7382458423),(1213,563017029805252677),(1214,846777897297813668),(1215,92365487071272),(1216,136901949841586),(1217,71939646596761015184359593),(1218,8388993063),(1219,623994323909329235074583462020),(1220,2515298597341762042045660530327618),(1221,136904768659639),(1222,67627213692996),(1223,9335115471767049961634),(1224,563003285440069692),(1225,9261292449083476476045),(1226,9445872497403912167588),(1227,8188182583),(1228,508962286787174438),(1229,101167217918125),(1230,8389492795),(1231,120958896709765),(1232,9335097462319832473764),(1233,18777495598732707489532599266479063046),(1234,51681207705638),(1235,436895898602676292),(1236,828761849185247365),(1237,13826056326),(1238,1153060608667197628),(1239,67077793366063),(1240,30240126844950),(1241,1837520330114523198),(1242,8560320698775009263749),(1243,6308978743),(1244,752156666665181192),(1245,13826056359),(1246,120958896824467),(1247,936845491127328910),(1248,68725651243059),(1249,8892267487367984693388),(1250,1031445275444158597),(1251,115460667596947),(1252,115461003141267),(1253,117110270582931),(1254,122056462196878),(1255,68725986992181),(1256,72543814246061062355009672),(1257,1139547611097522360),(1258,8117540287060575830148),(1259,104464276152462),(1260,32988100558865),(1261,1121531562716471465),(1262,8892267488468435869832),(1263,1121531562716496053),(1264,68725987008567),(1265,1139547610023633080),(1266,1153058410315186389),(1267,1121528813870391480),(1268,1121523316177813670),(1269,68726255394893),(1270,68726725238869),(1271,101167217918013),(1272,120958896939173),(1273,118759605198983),(1274,972878686729945221),(1275,1139503068325773352),(1277,2292162378722577750530310229311524),(1278,9445818456959444779215),(1279,563017031214735420),(1280,9076870067985174544455),(1281,12818817118),(1282,563012082606833700),(1283,1121523316177961144),(1284,62126970511368),(1285,62126970707985),(1286,71937838568131166416920721),(1287,139104932864181),(1288,12282306695),(1289,139100570427539),(1290,8117526774608332341284),(1291,846777897163235461),(1292,9335043388884110295199),(1293,9187302803108221173919),(1294,9076843046387410083975),(1295,16711950505),(1296,124806919266468),(1297,109407246106646),(1298,8449626707038779580580),(1299,43985028849681),(1301,51132458647620),(1302,139102516609205),(1303,1121523316177690793),(1304,8523251547150365376687),(1305,127006345191605),(1306,101167352037439),(1307,131951059410985),(1308,5132024103121443089840328007811204),(1309,999900284628361375),(1310,62129655119889),(1311,8892344050210917417096),(1312,120958896873605),(1314,1139534415280120018),(1315,6494042131301458346120),(1316,9076870068535266418886),(1317,972894631594369157),(1318,1130533264211607716),(1319,67077793103919),(1320,1044962118283944007),(1321,125355601207437),(1322,454896551270432809),(1323,120960574963781),(1324,4612194980714644938793),(1325,860283745827127432),(1326,62126433837088),(1327,1026941673937371301),(1328,8412706192896019570856),(1329,62128917086216),(1331,1080994217999302821),(1332,140754468642997),(1333,6510305342),(1335,7584178224),(1336,1085469776657326242),(1337,9187519006121870942263),(1338,53332421550112),(1339,1080994217999442092),(1340,1153060607593251003),(1341,307041169708493863709275947074),(1342,307041169782294350802996265026),(1343,125358017388709),(1344,8744783619967881224370),(1345,123314123377393965998686230),(1346,3691388975),(1347,9335043388883439181969),(1348,247725470047715335),(1349,626467786025566774630070681732),(1350,16711876789),(1351,16912310332),(1352,68727060865084),(1353,1026929026667749508),(1354,125358017388685),(1355,1026941675615436988),(1356,68725651243067),(1357,8412706206640183353512),(1358,68727060865116),(1359,8187682863),(1360,999914030134444191),(1361,563005485268787285),(1362,1153060609606852813),(1363,307042983687519092713074475052),(1364,1008899231706701909),(1366,7181475876),(1367,247725470584791078),(1368,136903493566660),(1369,76473745654667421699965096),(1370,8389361723),(1371,454917440850272261),(1372,55531578957860),(1373,876638),(1374,6308741179),(1375,770107),(1376,2535563671855448907461402672087084),(1377,6510329873),(1378,3136266277794537988117),(1379,67076719501344),(1380,8389091360),(1381,13826056335),(1382,563009333827764284),(1383,53331616120840),(1384,108312969494662),(1385,216060074876946),(1386,17614238568164229386743444048581828614),(1387,22542538678277),(1388,1026940575633997924),(1389,3221610528),(1390,9076838520244908998791),(1391,53332622827552),(1392,12818792542),(1393,12684599388),(1394,454893802491289620),(1395,1783487032539594798),(1396,67076719501374),(1397,14765097021),(1398,7382483003),(1399,8154384208672582598789),(1400,16040583290),(1401,274745968568901640),(1402,2271899778577775274351287710793772),(1403,2271899778577775274351287710793789),(1404,1837530228068040750),(1405,1819512527466668073),(1406,1139510222801780776),(1407,119860593524822),(1408,262471701406026817888745537580),(1409,68726255476821),(1410,1076487318427582623),(1411,16845094967),(1412,234198726703366148),(1413,12818563155),(1414,936845489248256133),(1415,1026939476592181380),(1416,123314344747336099095494722),(1417,8892262976071775912072),(1419,243207025671061508),(1420,1134986279256858718),(1421,277331515939669825596911108140),(1422,14610298741271156064322),(1423,1080987069898653895),(1424,9187519006121870942270),(1426,9297978721614351212598),(1427,6789217039383924580437),(1428,8892267488467496321164),(1430,68726725247067),(1431,609136625549358428175966994566),(1432,120960037912721),(1433,8892267488468435869836),(1434,55528894382125),(1435,8412548563055132721192),(1436,68726255534157),(1437,1040432681274720425),(1438,130307430326404),(1439,20605326119331164229889256190315462700),(1440,9150566960191495512184),(1441,68727664902197),(1442,262470492037476332793527459884),(1444,88859257722867340760375319),(1445,1040432681274646675),(1446,9335174032859279851704),(1447,563012083211083824),(1448,53330877685777),(1449,12282306696),(1450,1153060609606721597),(1451,1139534415280120004),(1452,9445872513900143747292),(1453,9076770962951963558023),(1454,62128917299232),(1455,6198763614035793444904),(1456,1049447026616762533),(1457,136905372803172),(1458,8412544059460740776068),(1459,8389484597),(1460,120960977641668),(1461,8892375604550803300525),(1462,1153058409979633848),(1463,1121496924476006559),(1464,2150098845115058242068922226606086),(1465,83722024154955344087973954),(1466,9445854490153905987752),(1467,12349218949),(1468,1121526065091354820),(1469,450660955346230907172350394502),(1471,1121527164602982497),(1472,1153058409308528824),(1474,74962293160180313788874872),(1475,1153058409375654104),(1476,563012082606710825),(1477,8560329690579155214505),(1478,118759605215365),(1479,68725986992195),(1481,563003286044188704),(1482,549493036112338997),(1483,9335137994716412084412),(1485,1153058408905818332),(1486,118761551708365),(1487,71335183677961894102401192),(1488,123709823819986),(1489,14610330271413866733609),(1491,7248584771),(1492,1652879341253935148),(1493,1153058409173934249),(1495,125906699329705),(1496,6510272579),(1497,584377824689863841435209760933),(1499,71335183677961894102442152),(1501,1080994217999433916),(1502,9445872508401713119420),(1503,609138741206458775315741474950),(1504,14497128581),(1505,1135039063399170237),(1506,1153060607593504956),(1507,120960977199244),(1508,1085480221950484616),(1509,1153058409308528856),(1510,1040457421293019305),(1511,563017031214538822),(1512,70126147164355531113824388),(1514,55528894341140),(1515,136901815607474),(1516,423386199232012295),(1517,3691421718),(1518,4026982448),(1519,11878760503),(1520,5350195369497797820471),(1521,86871083065377),(1522,454892702778163205),(1523,1013428677710028996),(1524,1153060608667254995),(1525,9335137996365948010660),(1527,4807505549463016331527576549130372),(1528,71335183677961894706487477),(1529,7382745143),(1530,15101239480),(1531,55531511930965),(1532,17613609731754312494234035557071208454),(1533,7584202769),(1534,74357793388417197140197542),(1535,1139529467276443844),(1536,77380144848956864486310063),(1537,55531042127892),(1538,139102986346650),(1539,136904768684215),(1540,91812442480648),(1541,1107986675685179539),(1543,76473782453557429774450736),(1544,53330340872209),(1545,76171514222287810125799608),(1546,9335174032860353724600),(1547,117110136324243),(1548,563005483322351657),(1550,9335065929974743187652),(1551,9335092936727086817442),(1552,136354475966648),(1553,2150175605558518084890695901233196),(1554,138551150149807),(1555,8781695141205239062694),(1556,74961518311344329976963192),(1557,16711876791),(1558,14832083004),(1559,55531914567716),(1561,828762948495523999),(1562,60479448473622),(1563,77380587593332631719485585),(1564,116010826244260),(1565,138003474981060),(1566,9335097462319832539309),(1567,7674633757517367353480),(1568,47833319546887),(1569,59928753053766),(1570,139104060399804),(1571,135802035544228),(1572,68726859505751),(1573,14905446623357811671084),(1574,12148088977),(1575,563003285574426644),(1576,71939646596776409890603142),(1577,1044962114592628775),(1579,12349415559),(1580,120960776314963),(1581,1121528813870293176),(1582,53332488675408),(1584,1044961022799061125),(1585,121502813560914),(1586,1787997778254381106),(1587,30240126918697),(1588,121510263562405),(1589,2150098844510410864819219732676612),(1591,1139547611097129129),(1592,33539064520742),(1593,8117526710835718258758),(1594,9445872508950931742893),(1598,47832447107091),(1599,563017029469773901),(1600,127005875413167),(1602,7584178217),(1603,8412706206641659936900),(1605,26296571794562482562048004),(1606,1139548160517742780),(1607,1153045214564843725),(1608,62127776063527),(1609,2515298598550835422096582739853378),(1610,68727664771117),(1611,7382720599),(1612,262472003526792244406432153644),(1613,124809335447748),(1614,53332622811168),(1615,136903760986196),(1617,136905775038518),(1619,9482747966750479745108),(1620,1121528263174127700),(1621,19948973304261589440970756),(1622,1135008822265348150),(1624,2271904727617369670358159113469956),(1628,1026913079789002789),(1629,1134986279256858705),(1630,596758434119235748101247860910),(1634,62129789739056),(1636,60479649800254),(1637,1008926177124515936),(1638,262470492037476332790507159556),(1639,53332153065540),(1640,454892702778335252),(1642,1153060608667254963),(1643,135252212621487),(1644,262472305979671137239970709570),(1645,67077793480783),(1647,5839142991),(1650,234199826416320516),(1652,1648379043718479921),(1653,1067476821644869837),(1656,9076870067985173766183),(1657,1153060608667295932),(1658,139103052849248),(1659,62128917282903),(1660,1071983720276615337),(1661,86869807996990),(1662,68725987008574),(1663,13826056329),(1664,454892702644117512),(1665,9076870068535266394247),(1666,990910679572619397),(1668,563003286044237904),(1671,1071984270166507591),(1672,1040435979809603750),(1674,139104798572757),(1675,16980041909),(1678,549493036447842323),(1679,423386199232012307),(1680,26391030702085),(1681,1135008823070654518),(1682,123709555384530),(1683,1026921332502495364),(1684,14496702597),(1685,14496702599),(1686,16711950520),(1690,16912310364),(1691,62126568210473),(1692,68723436593188),(1694,29140078370836),(1695,7305658338148032249991),(1696,55528357437448),(1697,454917444138770437),(1699,53331481591816),(1701,563012083143811134),(1702,62128782958640),(1703,13503566162687817138236),(1704,17613609726801645310645872814238875652),(1705,62129655382057),(1706,68726725271643),(1707,68726724976693),(1708,20771378196846996932004104412875571244),(1710,490917101146767368),(1711,243207025469734916),(1712,101158291316774),(1713,14610330274165867102252),(1714,319785261900906500),(1716,62126568210477),(1717,68727060545581),(1721,55530706542662),(1723,436895898468458528),(1724,6308732987),(1725,1153060609606910165),(1726,32038674249289998237229062),(1727,563017031214809165),(1728,6375989316),(1730,222108462866476),(1732,319784162389303300),(1733,901257829432690471489281269780),(1734,62128715710511),(1737,6308716599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b44fcc3b70201 0x14c427a851306a6 0xbcc218857910ae 0x33c1348ce50052) (w 0x12e43f48875053a 0x8d46904a299a2e 0x10cc6728a2910ce 0x345c3f48875019e)) (q (w 0x210425c80f504d2 0x3d614e86b30f6e 0x13aa219ca5f1329 0x283c07a46b38816) (w 0x11442b40138026 0x129c21940458026 0x264c646443385e6 0xbcc2538bbb0202))) (q (q (w 0x3d4219c4330cc6 0x1de449e4993808a 0x1ad430189fc8ef3 0x103c30146b58946) (w 0x1ad635a84ef09d2 0x1fca4fec60309d5 0x161404489fd0816 0x2654327810102a2)) (q (w 0xd0417988c9037a 0x3d40228799094e 0x4c3b289930026 0x23261f388748683) (w 0xa4246dc58711b5 0x5446458281049a 0x2656134880d0052 0x17c29780d511b9)))) (q (q (q (w 0xec404448dd9446 0x237406c84e7014a 0x5dc087821907ce 0x7344ca880f012e) (w 0x107c21884f511b6 0x39408089930f32 0x129c17980fd01ce 0xc043b288c90962)) (q (w 0x1141348d170fd2 0x1edc3318867046a 0x3d41a0829d101a 0x4e00988570026) (w 0x2aea022c65f0ddd 0x4c09d883b0972 0x4ec67a887081eb 0x155c5a685410bca))) (q (q (w 0x132c33087d508be 0x3d600982b901ea 0x4a14ec2f311e1 0x3e07a885f001e) (w 0x244c4d28c530cb9 0xc00740138972 0x3d61808012801f 0xd062f385f5053d)) (q (w 0xec627a8bb30b95 0x164415282f90cb9 0xd6429585290bea 0xf9e25c85ff1226) (w 0x3d44898d6508a5 0x29e40e645578972 0x33fc4c145e785e6 0x1d460e3859b0ea2))))) (q (q (q (q (w 0xde23eac5ed0c95 0x35044bb43798432 0x12ac09e876090e3 0x237621589c69193) (w 0x2f5413b81370f7d 0x23c602481648f7f 0x19742ca83811331 0x9dc16c82df0626)) (q (w 0x12e40c6812f00ca 0x2e5a4c1c235025e 0x264e29885790762 0xa824cac42b1199) (w 0x13624fec1230242 0x15fc18e4a0f8016 0x20da2bfcd850636 0x27f44324a238eea))) (q (q (w 0x24c08748658bfe 0x134a514c4c513fb 0x2b2249c4930946 0x24c08784a387ae) (w 0x297e0ba87749487 0x732532c1750439 0xfdc2d54a6d8416 0x29e646b86a68b57)) (q (w 0x1dc4073808311c5 0xa433d80fd0202 0x8be1178d8491c7 0x149a555c4b916b9) (w 0x17b4309855515e2 0x17fc0c785810c9a 0x13d40a489b495e3 0x164444282a4962b)))) (q (q (q (w 0x176443e865705f2 0xf9e2ff84b907ce 0x1ffe198832d0ffd 0x1efa1bcc37919f1) (w 0xc7a3dfc3030626 0x16aa117c31b045e 0x16ae64b83850aca 0x1dc2442c3ab06a9)) (q (w 0x8be2bf822f0362 0x12f437083f71ae5 0x1bc69f457f889e 0xb5c18b8c0e80df) (w 0x2cae12882729647 0x21f42c88a0108a1 0xca44f44a018cba 0x173655f85cc8653))) (q (q (w 0x4e25c887d0025 0x33c149805108ad 0x2f6c5a4894e8527 0x2d1e033867493d3) (w 0x22da5a4c59f0a5d 0x22de2f285ed0c26 0x202a5a6ccff0a51 0x17c4688480b8956)) (q (w 0x1fda570c61315c2 0x8cc0c647f7825e 0x84012832a96fb 0x2e0e1a783490732) (w 0x24e4012832f088d 0x24e61cc80210036 0xf9a5c8c1750ec1 0xbd44324b9982de)))))) (q (q (q (q (q (w 0x2e425d2cae10c96 0x14e45cc4b918242 0x139428f8374975b 0xd5461d44e587d6) (w 0x25041e58ae69767 0xd1a4a0c457186a 0x3943844ae78db2 0x2ed607e810100f6)) (q (w 0x2b825dcc5f711ad 0x81443e4bd382ea 0x2fb64a08c3508a6 0x1609781290009) (w 0x198422c8bcb1025 0x2eca606c459008a 0x4044cf858b00fe 0x93c0024bb38956))) (q (q (w 0x2fea002c285000e 0x8946554c0f8b22 0x2f744a780cf046a 0x2fa42234c1b97b6) (w 0x114a5f4c3ab075e 0x30d625e8c31884a 0x27a636286b913d1 0x10945f6832108a1)) (q (w 0x32a190c00d097a 0x2fb6006866f0d0e 0x16c42d7856d1ac5 0x15b63728ba307ee) (w 0x2e8e5f6803104e1 0x255a629c4271a3d 0x114a4abc35d00ca 0x31565f68b17084e)))) (q (q (q (w 0x8d469084b912ae 0x56c528891298bf 0x12e4485887d0cba 0x2cc5f64a518602) (w 0x2f6c69080cf18db 0x1c406f4c77846a 0xfac6a94c79855a 0x31ee32384ef0ac2)) (q (w 0x34f45b8cb710631 0x322615680da9907 0x2ecc2b0850b1295 0xb5c5b8494b90da) (w 0x34f409080271296 0x1c0c19782351416 0x10ac2f985ef0dfa 0xf8c2734b718666))) (q (q (w 0x153429783eb1706 0x18450e805706ea 0xccc2ff817901b2 0x2e0a645c45b0892) (w 0x1c143a482f91452 0x94c16b8a550632 0x34840138bed1296 0xcbc11a8a0b0242)) (q (w 0x1bb46458b710e06 0x17bc2ff800d001e 0x322419985f3083a 0x110c21584291782) (w 0x1bb624f845b0892 0x2f043768c8b0e29 0x10ac2f984491912 0x116c24f84430852))))) (q (q (q (q (w 0x252e1568b4a8ddb 0xab44a58a111091 0x1dd418585549093 0x131a514cbbd0c96) (w 0x43c29780e907c6 0xc2410989110212 0x16d451482f50d4e 0x266451143e38bfe)) (q (w 0x1d641f1815b02ea 0x1e1425588490f56 0x19433d4849907e 0x1bb433688489447) (w 0x10ac5e087308ddb 0x212622d8b57148a 0x21245ad82ad1915 0x29142fb85f30852))) (q (q (w 0x1f1422d849f0bfe 0x22c05446ed8dda 0x23ac30985749093 0x68c03545758cb6) (w 0x17a4197812101b2 0x1d406c4a298be6 0x1c406c4b4b88b6 0x29142158b4b1452)) (q (w 0x36c37682bb08b6 0xc460d4a2988b6 0x33412788f904e2 0x142c2234b4b97b6) (w 0x193c5de85ef116e 0x12ac5a582d70c96 0x253c180866d02b6 0xf425b8c83f001a)))) (q (q (q (w 0x21746298a8303fa 0x1aec21380cd18fa 0x23e40eb824f15ca 0x33c54441fd917a) (w 0x7f612781fd1507 0x18aa544c42b088d 0x21740b0844b0cf6 0x31c45768d790522)) (q (w 0x2b9409681fd060a 0x18aa60dc24f117a 0x2bb4148865b0896 0x1aec33d83050c3a) (w 0x1f72315c24f1506 0x1bb451487c516e2 0xcbc1958c1c8ddb 0x8400d80250732))) (q (q (w 0x13bc3c38497081e 0x125e331845b093e 0xab41ef4a298dda 0x192c23a876095db) (w 0x111c5dc81cc96e3 0x111a5dcc03f0106 0xd842f78ccb076e 0x16fc2dc852f10da)) (q (w 0x1c840bc8af10b6a 0x39c0748b711772 0xb5c4e5810101fa 0x1fda2dcc5ff0f0a) (w 0x2d6432388370ac2 0x191e52b87a48b7f 0xc8466f883d1999 0x17841298033066e))))))) (q (q (q (q (q (q (w 0x4bc52a87a504ee 0xec40804321801a 0x172c2988b9f03d2 0xc8441b84f50af2) (w 0xa1441d85a50b72 0x1d643c28aed0f56 0x70404445b98956 0x147e28f87a48fef)) (q (w 0x2be2578c8910c99 0x7a40ac4af987a2 0x1c445b81a910da 0x34820acc53914e2) (w 0x2fb403687370466 0x1eac15d81fd01ae 0x238c073872102b2 0x12ac07e89bd0202))) (q (q (w 0x3400782d705b2 0x21743ac87851076 0x56c5ed80cf0602 0x5662dc87dd129e) (w 0x2dc61278ba311f1 0x2f6c42e80cf02b2 0x16e43ee800f0602 0x1f120acc6ed1452)) (q (w 0x5663768159092e 0x2222dcc45d1855 0x21b439081ef1a56 0x11242f7803f076e) (w 0x12ac08088cd132a 0x83a044c45d05ae 0x2f743ee420f8572 0x1eac11a80890b72)))) (q (q (q (w 0x1174022883f041e 0x1c220acc159181a 0x28a605186ed9422 0x2e8e4a582ad001e) (w 0x1ccc2c58475150d 0x2064097818d00d2 0x11d641082350efa 0x192c10984df021d)) (q (w 0x236c31c83091432 0x13d407e810101ce 0x205c3be875508ea 0x1db223ac00f0bfe) (w 0x14ba2c5c235025e 0x1b402b8733181e 0x1c2407287548c73 0x1840c5815b0c72))) (q (q (w 0x8d42ff80d901fa 0x206427a88db806e 0x1e9c16b84750b16 0x208440b84a71746) (w 0x252c514458b801e 0x6544a34a29855a 0x2a94269419594aa 0x43c07484df098a)) (q (w 0x5d410985550212 0x17fc3be84750d4e 0x1f04007881709ea 0x3c0ac875505f2) (w 0x190401d851888eb 0x18e41318c7b0e12 0x5d446b81270aaa 0x236c03086a7031a))))) (q (q (q (q (w 0x206427a877d01b2 0x28a43d38235032a 0x129c23a800f0bfe 0xbe40ca87551032) (w 0x28a43d382350632 0x17fc40b88210b16 0x65600781590f82 0x1d542ac80e909a5)) (q (w 0xb5c25388d901fa 0x144a23ac663001e 0x14c44c985cb0d22 0xc8444d881909ea) (w 0x169457687a708ea 0x20743138285032a 0x5643e088170efa 0x1aac0894195801e))) (q (q (w 0x8bc2ca8bfb0b56 0x12fc006857f0ee2 0x208440e8819045f 0x158424a89e88aab) (w 0x155429a88b70c9a 0x56c40e87a70b9a 0xb7c16c82d7129e 0x33c5b88817094e)) (q (w 0x2084180885d17b6 0x34845f64555801e 0x155411a81fd0aff 0xb6440e800d1042) (w 0x21745ed80cf16e2 0x2dc423a800f0602 0xc045ed885d019e 0x205c3e081950fb2)))) (q (q (q (w 0x2ef20cac00f02b2 0x48452f41fd8956 0x12e4255864b15c2 0x314c0b0857e88eb) (w 0x2aec0068c1b129e 0x28c3a44555846a 0x252c1568a11174a 0xa5c353457f83e2)) (q (w 0x15fc3b5874b0a9a 0xa5e17a82ed0bfe 0x27442f285ed1691 0x2445f48807163e) (w 0x1dc5438c3f0476 0x1d3c396877303e2 0xbb417a82970f42 0x2d2c45884ab03fa))) (q (q (w 0x12e4265866d001a 0x93c59a89e883e3 0x1a9c2bf81f50fce 0x12ac0fe82ed05ea) (w 0x1ed43cb8abf1576 0x19b425c81f11096 0x5d41f141f18996 0x1dac3a58775052f)) (q (w 0x11d417682f50afe 0xbb625584b90996 0x105c58f859f0a51 0x1dc5438c3f17d2) (w 0x1cb43b98535045a 0x12ac17687a10e9e 0x132c0068b4b1162 0xc0400942ed8972)))))) (q (q (q (q (q (w 0x14d45cc87e707c7 0x19b40f882ed0f6a 0x48460f41f18996 0x6040fe854d07ce) (w 0xcc0248bec85db 0x1e9413b818d04a6 0x1f7c097899914aa 0x3c11a8b4b05da)) (q (w 0x93c52a42ed801a 0xbb4425832108eb 0x1842176c4b91576 0x14c41d8457f96ea) (w 0x114a2c5c5790763 0x100439d45ab98b2 0x1a4652b89508c73 0x1d2620e85dd1429))) (q (q (w 0x290c084890f021d 0x17f465148d78122 0x243e21f851291b7 0x2d6412c861f1705) (w 0x2e0c30f8b5884b3 0x2dfc5bc8599087e 0x15fa4c9c0450af2 0x16fa2bfc45d056e)) (q (w 0x1a422dfc6470bde 0x192c32785ef0ac2 0x9fa2dfc5bf05ae 0xaa46938b570082) (w 0x1d92323c45b04b6 0x1412348c45b0d6a 0x732282c131067e 0x18843418a711802)))) (q (q (q (w 0x1a0e29f85790bda 0xd5235ac6b90e25 0xacc5ab85f71352 0x1c4e24f845b1742) (w 0x1f3a12cc68304b1 0xd84297468394d2 0x2fc24d4c59f02ee 0xf4c4628ab30bda)) (q (w 0xf4e29e857916b2 0xcba2d1c5a30ba1 0x31d42f343998732 0x2a2c1c383528bcf) (w 0x1ebc5aa8a549423 0x28a641e867a942b 0x244c1e5820115f1 0x253c55f887d0cba))) (q (q (w 0x2cd425c8abb0602 0x24442974a43849e 0x1d84109859b0616 0x295e2558b910b6a) (w 0x1ebc3d085ff0e96 0x337c4bb4a5f8ed6 0x12ac32587490c26 0x169419082d705be)) (q (w 0x297c09784b91576 0x16fa190c5a51486 0xc8619087ab0956 0x337c2cb82df1751) (w 0x2a0c43e865d16e2 0x93c633830118a6 0x17fc52b45bf957e 0x1d6c42285bf0fbe))))) (q (q (q (q (w 0x211c3c487ad0972 0x16940078321106e 0x16fe53487c48643 0x175c10085051961) (w 0x314c43e865d134a 0x1e7c25c83011166 0x1d26110831c8a0b 0x342d28a690a09)) (q (w 0x290e30d89768a0b 0x2b40308d411602 0x1d840fa823f0122 0xfb4200847b0e56) (w 0x136426b8c9d07d6 0x1d343e5876f0b4a 0x1cc252bc7bd0972 0x235c0398a5f80da))) (q (q (w 0x1d844e5830b047e 0x295c088872b0956 0x1eec3b7879f0e9a 0x1416190850514d2) (w 0x19cc36080671a81 0x337c10085970e22 0x33c43e865d134a 0x2afc445830118a6)) (q (w 0x2a2e0348b7c94af 0x141619085050b7d 0xc842828a690f8d 0x14166908c548643) (w 0x2fe23a4c3030e91 0x93c5418c53060a 0x2a0c55e86ba954b 0x93c6298aa504e2)))) (q (q (q (w 0x87c2e84aa59576 0x2af626c831f07d6 0xf5c206810f0e45 0xa94396472387b6) (w 0x1dca570c209047e 0x2b843ba8121054a 0x2af408887230ba2 0x195c45982f90b22)) (q (w 0x111c5c184b90cb6 0x17bc2f2857919aa 0xb5c5ac861f0c26 0x2af619084ab118a) (w 0x20e2570c23f0399 0xc8455e82690b16 0x23122dfcabd0b7e 0xc8619085bf0956))) (q (q (w 0x357a2dfc8f1030d 0x94c4478033107a 0x4bc52a82770bc2 0x1eba462caa50f4a) (w 0x1804534879f03e2 0x212c4628682957b 0x1eec53c87c88d07 0x2112576c76f0e9a)) (q (w 0x335457688c505da 0x2f743008d530ac2 0x12e45d88683046a 0x2ec434183ff05ae) (w 0x12ac16b8abd0972 0x2582176c32114d2 0x1a0e255864f0ac2 0x7f619082ed03f9)))))))) (q (q (q (q (q (q (q (w 0x36140058a430dc1 0x8a418d84d9193a 0xb5c176c4b9063e 0x23163da885b1012) (w 0x227c054806d0e29 0x3a407884c707ae 0x1ecc18489cb0212 0x1f3c0488aa50fce)) (q (w 0x12ac53482f50eea 0x231408887630e82 0x20243cb87b50972 0x202616b81fd0642) (w 0x320a462c2110a4d 0x8d4006895718be 0x8d45ee8a6f001e 0xb5c4048321157a))) (q (q (w 0x12ac14b87c892af 0x1d343b787bb0d4e 0x2af411a8bdd12ae 0x29a4404832105ae) (w 0x1f9c5e98854852f 0x73425c86131166 0x193c32585870c42 0x12e43cb84d708f6)) (q (w 0x202619081fd052e 0x187c01089a910a9 0x1f5438a85850bca 0x1dd44de864f0c96) (w 0x1d8c3a084ab133e 0xa5c3cb88090222 0x25120fec32103fa 0x2aac55e83130956)))) (q (q (q (w 0xa5c0fe86830972 0x56441c41fd8642 0xfc20fec1fd14d2 0x22ac59a42978552) (w 0xc861b28977026a 0x186c48988b313ee 0x13640058795084a 0x3c3138c9d09ae)) (q (w 0x25fc2d287b10f46 0x235c0398b5e8017 0xc643d082f91396 0x103405643f197ba) (w 0x1c0c03f806d0042 0x267c08089bd01d2 0x13c5f6468381fa 0x9c448980b3026e))) (q (q (w 0x23ac47a887d0aea 0xbcc1f8879f062a 0x8fc34182d70c82 0x1d2c3948a870122) (w 0x12ac3b5800f0222 0x2c26581fd12fe 0x7f4300866d0f5a 0x1b406b400b8996)) (q (w 0x12ac5dd886c87e3 0x63402485048aeb 0x19060978d8b128e 0x272c46b807b14bd) (w 0x2a1c185823f1666 0x1dbc3a687bb0956 0x12ac54d47758e56 0x19043ba87d585e6))))) (q (q (q (q (w 0xfac55f8a5715f6 0x135c26a87070222 0x189c53d86cd0dc2 0x1694006800b001e) (w 0x1afc47846418996 0x4ac6a0871b030e 0xc5445989770b2e 0xda443848098606)) (q (w 0x29ac64b880909b2 0x190421284510c36 0x25da320c5a50016 0x21c609588098bae) (w 0xe9c55c83a30a02 0x140443885089157 0x22ac26a83a1073a 0x2aec2d2800b0c82))) (q (q (w 0x11ec1ad8c728c83 0x244a438c64109aa 0x21c41e183c71152 0x321442d43c38c82) (w 0x18041e1866c8c83 0xf0e25c84cb03fa 0x1f1c17682df12ed 0x119445987df1a2e)) (q (w 0x189c50784d714f6 0x1fe4423800b001e 0x2e1e184b90b4a 0xbe42c88a650fbd) (w 0x29ac64b88b3108a 0x211c26a8a7b08ca 0x1c12176c4b90ff2 0x1fc03683551512)))) (q (q (q (w 0x8fc599889f015a 0xd6c17647f98122 0x2443fc83eb18e6 0x1d6c39c8a87047e) (w 0x3c313800b0222 0xf0c25584b90f12 0x3ec03d83548017 0x2b6421480e9088e)) (q (w 0x1ce454387f9081a 0x12ac3c481110eb6 0x12e4005839b193a 0x7f4300866d0786) (w 0x2edc304400b8996 0x15e429884f50b16 0x195c102859685db 0x18262ec887d0787))) (q (q (w 0x146428d84f50a95 0x6341998561024e 0x8dc0348a270b62 0x19c22689408ff3) (w 0x195c102837518e6 0x111c199887d0bb2 0x2bf41764847883a 0xc7a176c7af1166)) (q (w 0xbb44bb822915e6 0x1094232845106d2 0x3c31383ed0f2a 0x1804336800d0016) (w 0x2aec64e84cb03fa 0x13641f584d708f6 0x7f430089350972 0x162c3d742ed8996)))))) (q (q (q (q (q (w 0x2c11f868305e6 0x1dac2558a870122 0xbb408887290e96 0x132c0fe86010cda) (w 0x109c032866e8d07 0x1bc42288373005e 0x29ec247835b199e 0x2b440bc83e6891f)) (q (w 0x3d428980b10e9e 0x14c427a85cb0aae 0x8fc46b40f58eba 0x1cec08b83090aaf) (w 0xbcc2c582bb0f1a 0x1ca62bc886d05ea 0x34f409382810ee9 0xc4c62a81dd0e46))) (q (q (w 0x25dc5c182f9062a 0x18f4223865b1166 0x17bc2f886130c3e 0x211c06b80f50e52) (w 0x31041ba806100ce 0xddc1d383a90746 0x3c31384d5091e 0xbb400681110c02)) (q (w 0x2aec00585790d06 0xc9207ac4cb03fa 0x2a1c0fa859717e6 0x172c3c686390eba) (w 0x2bec0c5818d024e 0x2aec2bc8369157e 0x77638c83f507da 0xccc6208b4706e1)))) (q (q (q (w 0x114420e8427088e 0xfd437086e503ba 0x1a0c00680f507da 0x1f2207acabb0016) (w 0x49c2e587e11a2e 0x1c6c35f8165030e 0xc5428285971a7a 0x195c45989770606)) (q (w 0xdfc2bc800f0cb6 0x10942288453009e 0xbb400580f50c36 0x180433684ab0d06) (w 0x180449a84cb03fa 0x2e25c84cb03fa 0x211207ac2a91159 0x29ea0b2c7df175a))) (q (q (w 0x340078627136e 0x327426b8a0f1576 0x197410089e883bb 0x2dc44a7830105be) (w 0x31ca176cabb157e 0xc961f585bb1a1e 0x3c127829305d9 0xa4e629800b0302)) (q (w 0x337c0b186b50b2d 0x197443e80cf0402 0x604180888b134a 0x11421bfc5a50016) (w 0x109430d81650642 0x136426b8c9d0f2a 0xc8655d85a5141e 0x1d3c1d4c07716a5))))) (q (q (q (q (w 0x2adc58b441d97c6 0x2cd45ea81350bbe 0x114c2288977009e 0x2632247c4250c36) (w 0x1efc5ea865b154e 0x13c1b280d10166 0x1c44304845308a2 0x29ec367869709aa)) (q (w 0x2aec006848f0da2 0x109c0238d5e81a3 0x337c22b8373067e 0x3441f6835b199e) (w 0x3419085a502ca 0x140409a880881a3 0xe9c1d181651572 0x3441bb83f509aa))) (q (q (w 0x313439640d18b4a 0x2eb431c41358f76 0x136420082c7026a 0x1cea0b2c18111a2) (w 0x23441638135175a 0x3440b281110302 0xdfc005800f0c4e 0x1f9c1d4874081a3)) (q (w 0x5965ae8401026b 0x77426c80d10016 0xf5c07881ec83bb 0x24411d89d1014e) (w 0x1dc5438bb3187e 0x1d8c08884ab0e82 0xbb2190c4cb0f2e 0x314c0058181001e)))) (q (q (q (w 0x19b458388068753 0x1cac03b8a87187e 0x2302247c76f0e9a 0xea424785058566) (w 0x132c3008c7306ba 0xc841ff84d508f6 0x774088800b01a2 0x2ecc16b81f08643)) (q (w 0x1804156872d0fc2 0x9a0f8c00b0302 0x1cb439d894b0146 0xea60888c57058e) (w 0x6041d481f111a1 0x34419081110016 0x12ac28240d183ba 0x14d41f141dd8f9e))) (q (q (w 0x135423d85050f92 0xdfc14981dd07fe 0x1f220eec0d10016 0x60446887bb07be) (w 0x173c10f831e83e3 0x325c4bb859105be 0x7c455d8a7b08ca 0x135c64e83eb07da)) (q (w 0x34007862709b2 0x138c48f85790a7e 0xc9461f41f18b4a 0x1dc543872f02d6) (w 0xa4e255872d0fc2 0xa4c15683df11e5 0x169427185790a7e 0x2c0f88111083a))))))) (q (q (q (q (q (q (w 0x13620f8c1dd01a2 0x86446b416582ca 0x1dc54385290476 0x1f843968535045a) (w 0x23ca116c7730e9e 0xd6411682ad179a 0xffc26a847b18e6 0x7c40b28111026a)) (q (w 0x34400584cb03ba 0x34606681548017 0x2942005c4b90015 0x125c41c4135849e) (w 0x19b40fe41558016 0x30720b2c60102aa 0x158419985130be6 0x2eca0eecd5306da))) (q (q (w 0x7c642287a505ae 0x1cec0f8833316ad 0x8d4097818d00d2 0x7c622d8855108a) (w 0x2f7416b8a810c99 0x1f845ab85ef0bee 0x7c43e486471742 0x215411a849f08b6)) (q (w 0x7c60aa81650f5e 0x2f6c5a5844f0aa9 0x320c6908b16845b 0xa4e18c86550b56) (w 0x8b414982d715e1 0x3bc0ee856106ba 0x8d422d800f1aa6 0x7763fe8851093e)))) (q (q (q (w 0x20428d803d02a5 0x157c5c18585077e 0x139c39d84c50986 0x1d740ee83eb0806) (w 0x127c300854b0f92 0x5543d7885503e2 0x3f2040c16508b6 0x2b412582f3041a)) (q (w 0x1cec047806d0816 0x30f45c18a0b13aa 0x17cc2148333069e 0x116c0408ba116ae) (w 0x1ebc24f86010a96 0x5540b288550f1a 0x154152408183e2 0x127c12c8752811f))) (q (q (w 0x59633185a509c6 0x6c41128b3f0929 0x13411785cc8363 0x253c5ed830105be) (w 0x2e3438f41dd9696 0xab422d8c79132a 0x6040ee81f18fc2 0x20e442887fd0102)) (q (w 0x21140aa88550016 0x6b45ef87e083bb 0x1c45ad816905ae 0x17dc1a5838904fa) (w 0x1e6c5ab829d0bd2 0x1f245d082b30e26 0x18040aa854503ba 0x116c24f878d0102))))) (q (q (q (q (w 0x6c20aac00b1072 0xbb44f484bd0b2a 0x13406682d905be 0x7c44a78bdb1696) (w 0x6040078627079a 0x215427b88510ffa 0x554005883902ca 0xacc61c41658102)) (q (w 0x5943e481471742 0x20e424f808102aa 0x26ec29340818016 0x67c36941558a4a) (w 0x2c0ca808082cb 0x28b20d8c7d5033f 0x6c60d8819f0566 0xa020eeca1d01b1))) (q (q (w 0x15d20f8c64d14ce 0x144414042258bde 0x1c82117c64d045b 0x54445b89bd02ee) (w 0x145443687591432 0x14c42bc8301187a 0x6c4124878509ea 0x19b400582f30102)) (q (w 0x12ac0fe819f0c02 0x9ec038872083fb 0x2c540cf82b30a5a 0x6c400581fd0a6a) (w 0xd3c28c400b8102 0x17dc179822e8103 0x116c5d08b570bde 0x54404041fd893e)))) (q (q (q (w 0x2c0fe819e8103 0x34544f2400b8362 0x2c42b419f88ba 0x31aa0cfc19f0363) (w 0x23e40c681fd80ce 0x31dc11a80cf019a 0x211442a812f17b6 0x1ebc3e4800d10a2)) (q (w 0x3c0cf88570cbe 0x262c3f0419f8016 0x110a0cfc19f0362 0x93c50a85ef0c7e) (w 0x35ec2f788cc8363 0x11743e488450362 0x67c2a485470cbe 0x197c22e86290fc2))) (q (q (w 0x67e0cf85490a8e 0x67a0d8c45b1025 0x190c221422f94d2 0xadc4ef85e91172) (w 0x8bc32f854708ba 0x67e0cf800b10ae 0x238c49c89a9101d 0x12ac3b088d9137a)) (q (w 0x2d542f285ed0c3e 0x1e6442f880d05ae 0x1d9406780cd04e2 0x8be005824f17b6) (w 0x1d0c11f8a0d0ec9 0x1d842cd84d90802 0x12e43cc84ab1722 0x1f44097822f0fd2)))))) (q (q (q (q (q (w 0x1d92124c00b109a 0x92408887431192 0x67c3cc822f0fd2 0x1edc42687d1025e) (w 0x260a117ca690016 0x1f44555813518be 0x213442f800f14d2 0x2c3db800b10ce)) (q (w 0x21040cf822f0a9a 0x2a1a09ac66d0016 0x1d94255813d827a 0x12e456187430f32) (w 0x2a4c07d422f8016 0x203c21580e5088e 0x12ac06b807300da 0x1d0c11782bb0eca))) (q (q (w 0x2c0cf82691586 0x1f543e8422f8972 0x2c4208135045e 0x14dc2fd89e4826b) (w 0x8be09a865f033e 0x4d4117845d1015 0x11145ce8a7e8493 0x11741418bd70bee)) (q (w 0x17dc5b0827e8497 0xbc432184430892 0x18ec0ac845d0496 0x4d4124819f0bf6) (w 0x93c0448a5482b3 0xadc15887c50fba 0x4d43d5883702b2 0x56618087a08113)))) (q (q (q (w 0x17dc43683b503e1 0x181c46684490bde 0x7c62558a2d05e6 0x1814075859101dd) (w 0x92e2f983ff01b6 0x212c3e785c10ae9 0x23342f781f10496 0x117425584490666)) (q (w 0x167c263810e8497 0x3ac3a582190436 0x15d406d86a70c0a 0x23342f785f30852) (w 0x11740cf824b0ed6 0x4d4124822f0112 0x224606819e8113 0x6c60d88088826b))) (q (q (w 0x22409a800b0d21 0x28744ea41b18362 0x110c2f985e90076 0x67c5ab80d90437) (w 0x198c2a68799093e 0x116c00581350362 0xb6413840898112 0x32ac35b81370d82)) (q (w 0xa440678b3502c6 0x4de127893710ba 0x12ba0cfc33b1219 0x4bc61741b188de) (w 0x92608889d8845f 0x1664524424b85ae 0x9ee32f899284b3 0x139a149c15d1aa1))))) (q (q (q (q (w 0x15ca14ec4c51542 0x1740bd42ed874a 0xb52178c5270a4a 0x10e2190c5e50bd6) (w 0x65440d4325867a 0xdfe10c830c867b 0xea63e0800f0f85 0xefe005800f0e11)) (q (w 0xf8e57f800f09a5 0x107625d85930cb9 0x119617182db1931 0x5b20fcc1f90631) (w 0x11fc1c2416d85ca 0x12f425f8cd888df 0xc43989e1091f 0x12be33286ee892b))) (q (q (w 0x138e29c86690ba9 0x14163ed800f0fb1 0x21fa288c4030ff1 0x146e2fe82b10efa) (w 0x1c222a2c5330a2d 0xbd403e85479132 0x35c432806d00e6 0x12e456187330eaa)) (q (w 0x205c15880db193e 0x20645c488250e4a 0x1f0429d87a70a66 0x146e29b88210a36) (w 0xac42fe866b0c15 0x132c2d2851b0a93 0x864613454b8c4e 0xa2e0de81750516)))) (q (q (q (w 0x1f403680730a8d 0x35c3aa873310ca 0xffc35384d90222 0x1df425c854b104a) (w 0x2054158851b0516 0x151c69688168a8f 0x280c14f45478562 0x20946158c9f0972)) (q (w 0x20844f3881713a6 0x152e2fe82b10a8e 0x155607585911891 0x209428d854b0bea) (w 0x327c4f3881713a6 0x30ac15885471042 0xb8418c451b9036 0x152e59c86988a8f))) (q (q (w 0x32f22bac03b1249 0x1ffa2cbc3870756 0x5bc0d5847d00ea 0x205a23ec94b055a) (w 0x173a2cfc00f0016 0x1774601458f8b1e 0x2c1d4422f845e 0x14cc1aa45ab8f86)) (q (w 0x40439883b7143a 0x128401b844901b2 0x10ac2f985e905ae 0x170629e8bd08b77) (w 0x2e243c485330fc9 0x49408f81bf0c4e 0xadc1b341bf8f2e 0x149c2cc89aa86cf))))))))) (q (q (q (q (q (q (q (q (w 0x1e342fd85370a56 0x7c3cc81250242 0x48400f80b68b9b 0x14cc19440b7824a) (w 0x3c38481350653 0x2dc38181bf0f3a 0x1cc42e6878d0bf6 0x4843cc878106ce)) (q (w 0x6401181c5024a 0x15e42e540b7803e 0x1e741df8716826b 0x6fe00f80230032) (w 0xbe415283010e39 0x48400f806a838b 0x1284273406b824a 0x1e14628845b06cf))) (q (q (w 0x21cc00985910962 0x7c0928121115e 0x1734001877c8b9b 0x1ac2ff871d0602) (w 0x643c681bf0f02 0x9a035c023003e 0x199c28884ed0816 0x14d429887030f2e)) (q (w 0x9e00f80190046 0x9c1aa84a10881 0x116c1c380190bd2 0x14bc1ea8366804f) (w 0x12e43c2845b004e 0x49409088730962 0x1e7400187090c02 0x7c00c8023077e)))) (q (q (q (w 0xb84140876e804f 0x6fe08f812305ae 0x1c721b3c3a31455 0x9c17c83011a22) (w 0x1ac3c681210246 0x9e00f80190046 0xc0431883a70929 0x17fc38e861511fa)) (q (w 0x6fc01389ab0a5e 0x4843c083bf0f3a 0x1e343c88777024a 0x9e011801f0032) (w 0x1302092c3a719b1 0x71445741bf8df6 0x11061808888838b 0x1e041df81c50f39))) (q (q (w 0x1ac01385910a3a 0x6401181210246 0x6605b878d003e 0x72200fcb9d06a9) (w 0x8e12780c5018e 0x10da013c0c507f5 0x30b2035c0c50846 0x11fc59640b785ae)) (q (w 0x48e25084488243 0x13a20e2c5fb0651 0x257c5ee41c98922 0x193a194c6150602) (w 0x18ca1fdccd514f2 0x8542d044958902 0x300a10ac52b0a4a 0x121426a44c18bb2))))) (q (q (q (q (w 0x14ae23d84468a3b 0x16942fd853b0429 0x641c7832d0662 0xb3c14f452f8e3e) (w 0xcac1978ab0859f 0xf8c16745cd8032 0xe3c1c483950b9a 0x17f412d85f90556)) (q (w 0xb3e1988019065e 0x15842b18b7915b1 0x182615b8d2c8c0f 0x181c31784851996) (w 0x1c2419583e30e1e 0xe541c4838f0b9a 0x1c1419d898d0032 0x17ec3038b2f0a66))) (q (q (w 0x14bc196832b0662 0xe241ca83e30e1e 0x17343848019071e 0x27c2167c71f059e) (w 0x7bc28c85cd83ce 0x2e2409d87028c0f 0x2bfc007870f0dfa 0x641ca8389071e)) (q (w 0x1f32305c2cf0e62 0x1c7c3058ad90a66 0x3c19583310b4a 0xe541c4838f15fe) (w 0x77c512460b8032 0x17ec29d89da83bf 0x2245c4870e8c53 0x17ec10a85330e0a)))) (q (q (q (w 0xcb419885a50e3e 0x182c38482cf0e62 0xe3c57f852f0e06 0xcb600c83950712) (w 0xcc62128d5508a1 0x14be1ff84b309a9 0xe241c78cf715fd 0xcac2958019072a)) (q (w 0x2bfc0018709065e 0x641ca8389071e 0x1122295c32d101e 0x1c242958ccb08b6) (w 0x2bfc196880f0006 0xcac1ca8389071e 0x14ac66584a10032 0xe3c57f80030e12))) (q (q (w 0x203c00c83950712 0x116c091432d865a 0x35342c988a68247 0x36146c686c88a57) (w 0x1cc03687168c17 0x1c403a87168c73 0x2e7428784448c7b 0x295231fc2830a1f)) (q (w 0x7c55846439382 0xd6c370401f88ba 0x1a0e02084488c8f 0xf6e05783db014d) (w 0x151a348c235030d 0x6f42d04547846a 0x76c0ea831e8d2f 0x1ad627a87fa83b7)))))) (q (q (q (q (q (w 0x402377c2dd0525 0xd1a37dc0fb1202 0x14f4308439d873a 0xfbc4c446fd8cca) (w 0x151627a85448e07 0x1a72384c4990885 0x82469f469d869e 0x1c46045891111ae)) (q (w 0x1c4e242887709b5 0x22cc32d878f0f75 0x1c662fb84b10c2a 0x682391c34917cd) (w 0x1f1a392c40f0812 0x1cbe3e78729953a 0x102c0dc474191da 0x2f2c3e447638822))) (q (q (w 0x1a8c089477388be 0x12c445a47758d82 0x26ac29183528eef 0x1f3406c8a1d165e) (w 0x13d410785fb0cca 0x117c3e48533180e 0x712291c7730cc2 0x26ac5cf805d037a)) (q (w 0xe1c27a8533076a 0x7145f78b78838b 0x19942918387042a 0x117c10785fb0ee6) (w 0x7163e484f50a66 0x13d40e28c6101b1 0x71622f87c90a66 0xb5c01b847b1299)))) (q (q (q (w 0x19843e98a910ac6 0x117c2578b870f9e 0x23b201bc1c50f8e 0x1f22291c7cf0cca) (w 0x2241d44037806e 0x71469682b90f86 0x11ec39447738fa6 0x1ca629181c50ee6)) (q (w 0x1cc39582371479 0x21420d478d8ac6 0x1e1c16b899f0202 0x3843028a9109de) (w 0x7143e3845f0f1a 0x16943948773006e 0x1e7c29d87c881c3 0xde291803701c2))) (q (q (w 0x137423d81c50e81 0x1f4c24f83a881c3 0x2fdc3e040e181c2 0x103c1aa81230f86) (w 0x1f1c22f866509de 0x106e0708037038a 0x185420d82eb0f9d 0x110a20dc1c50f8e)) (q (w 0x1376070845f0e32 0x164c16d82e31581 0x1c6611a8b4f1522 0x13743e08615135e) (w 0x7143e384b10836 0x1f0a20dc7bd0f96 0x1f0420d879f0012 0x1f4a20dc52309ba))))) (q (q (q (q (w 0x112226ec41b0752 0x117c26e8893167a 0x19840708037038a 0x2e6c01bc41b0fa6) (w 0x11ec0e2872e81c3 0x3861d487d301c2 0x38401b84a109d1 0x110a01bc8ed08be)) (q (w 0x253438c87c10b76 0x1f242b187cb0f7a 0x117c5a785951522 0x7143e386610fa6) (w 0x180469688a3046a 0x38601b86650f9e 0x158c070847b0c5d 0x19943e787d30c2a))) (q (q (w 0xdc33081c50f8e 0x60430088a2806f 0xea431487c881c3 0x14cc31d41c58fa6) (w 0x71404487c90bf6 0x24220e2c7d30752 0x1f245bf859117e6 0x1f4c1d484b90112)) (q (w 0x3860e280e1038a 0x71614588d5184d 0x1f12070c0e10f85 0x38607083a9806e) (w 0x18ba20dcc2d09d5 0x15d2245c9210916 0x52428a8517076a 0xffc28e80e089bb)))) (q (q (q (w 0x148e06082d28a3b 0x2ba2bac2550525 0xd441ab83b70076 0xd5e28e87c086a3) (w 0x2552115c22b0b61 0x176292852700ba 0x189205fc0c1017d 0xb4e16985f908ee)) (q (w 0x30a23bc0e701f1 0x15ec0dd451d84ca 0x1f0c00187c08b77 0x14a43e445f988b6) (w 0xf5403c81a3032e 0x5c3b181b907b2 0x110c1d68491003a 0x1f0421580db01b2))) (q (q (w 0x5e01b87d10006 0x1f1a0cbc3ad0341 0x28242d884ff0a22 0x1e7c11b8069031a) (w 0x152a0d0c7cf0c02 0x185c30c82270462 0x158c17585b10bae 0x5c58a838e8347)) (q (w 0x5c43e180030f82 0x68c3e385350a52 0xfac3b787cb0f7a 0x1cac1ea83d90782) (w 0x102c39581a10816 0x11ec1f584e1032e 0x5e2d587d30f9e 0x1f3c00b88010f89))))))) (q (q (q (q (q (q (w 0x1f0a00bc7250f86 0x5c623d83eb18ba 0x5e3e480170f8a 0x1f1400b80370fa1) (w 0x158c6a9401782e2 0x65e19a89a682e3 0xdb20d0c3c30cb5 0x12ec1f686570796)) (q (w 0x3842d587d08347 0x2122113c6270373 0x12c1af423180da 0x135211bc36d06ea) (w 0x13a21afc4bb07da 0x48a00bc4ed002e 0x35e448d43c38076 0x185432d88a7040a))) (q (q (w 0x13fe24c8bc689c3 0x48a2a5c1d30639 0xc041cb46259102 0x1c961668a6c8e33) (w 0x1ca601f83b706a5 0x29b2397c2b90f71 0x268a3a0c2c303c2 0x5b23b1c425084e)) (q (w 0x33623b9c95b0bb6 0x163a3c6c94d0662 0x23943a8838707aa 0xc41a458f847a) (w 0x1b1c3aa4751904a 0x1e4600188168f1f 0x146238ac32d0e29 0x2b723cac151069a)))) (q (q (q (w 0x17fc07a47978bfe 0x1e9c00787a88f33 0x1efe5c185128f37 0x1f0a2fcc5f90fa1) (w 0x1f563e087d10006 0x1f96411800f1065 0x2e0c3df85890a89 0x245a2c4c53309ea)) (q (w 0x7ec2d483cf08c6 0x2a3c18c865b0cb2 0x18545a183a70c4e 0x1a222d4c2e111fa) (w 0xb423fcc491093a 0x27ac23242d184c2 0x18540b889ff0b2a 0xe1c1c584c682e3))) (q (q (w 0x6ec63481348ff7 0x5ac39347fd8af2 0x51c6238baf0a4e 0x1ffe29c82b309ea) (w 0x18c46a783a71229 0x18cc231861511fa 0x22bc43983cf0c2a 0x136423f8c229003)) (q (w 0x6fa403cc9d09ae 0x2ea2404cd4d07ee 0x1392405cce9150a 0x36400b84e700c2) (w 0x18043ea84a10bf2 0x1f1430a88b30962 0x1f4c3e187bb13c2 0x75431844e58b56))))) (q (q (q (q (w 0xdb2409c2e30632 0xf341e38573067e 0x310a19fc5530dc2 0xd9e1b3894d0742) (w 0xcfc1e3881f0ce9 0x114421284270d32 0x326438688a708ae 0xcfe36483d10d8a)) (q (w 0x207e4398205114d 0x962249c49f0925 0x116c06c42598a62 0x17e601b85f8908f) (w 0x165a424c55315f1 0x31c1924597876a 0x216e2ff82a0864b 0x1382011c00d0045))) (q (q (w 0x60428844e19576 0x21c65ee87da8a23 0x4437d81e70201 0x13cc0f786fa8023) (w 0x21fe44086fa90ef 0x6ea444c66709dd 0x10241f448a38ac2 0x106620c86fe9153)) (q (w 0x13d447381470ab5 0xec2db81ae8ab7 0x51c2ad87ff0a2a 0x16de15984f511ce) (w 0xb9448181d9125d 0x1bc430a848a8dff 0x1214319448b8d9a 0x20a400788188de3)))) (q (q (q (w 0x22ae1fa8d768fff 0x1bec08081e70085 0x4020f3c3ad0756 0x61a460c4a705e6) (w 0xaf414848c9955e 0x102433342bd857e 0x2ca215fc78709ce 0x2c40d48e3882a)) (q (w 0x130c3ae48e5801e 0x129c3c384e90abe 0x239442b866108b2 0x1dfc415800f1036) (w 0x239442b84590cc2 0x13bc415800f1036 0x215c22c84a70cc2 0x20ac007881b11ca))) (q (q (w 0xf1c1e288a68eff 0x9840e181cc878b 0x2c3d341c38bea 0x12dc53d42618f72) (w 0x44426d43c78966 0x1bec3a28cbb08f6 0xd42476c1bd0122 0x79c1a6809d0e8e)) (q (w 0x10c00a83870696 0x10e0e680830282 0x136c18d847b15d5 0x24c3a28cbb0222) (w 0x73404180430a9e 0x116c3a840438f3a 0xc040218843013b 0x32b407382b5021e)))))) (q (q (q (q (q (w 0xacc15c886b01b2 0x434072885301ae 0x129447688428087 0x26c2a780850df6) (w 0xad40878043037a 0x39442980d70566 0x323c4214043821a 0x21643486671292)) (q (w 0x29c433484e30b45 0x1e740e680850b06 0xeb4575831a810b 0x21c6568301010a) (w 0x73415a80990042 0x444073879d012e 0xae4435809d1086 0x1d1442980d701b2))) (q (q (w 0x394021870f0116 0x1832021c10f021a 0x130c0e44085856e 0x26e431813a812f) (w 0x3820e4c72f1a59 0x11420f3c45f151a 0x153c1cd83011366 0x19fc3b384c3098a)) (q (w 0x20442588bd9019a 0x21d420f81e7064a 0x27e409141e78962 0x72215ac49d05ae) (w 0x48a1a6c24f14aa 0xad41a6884f0692 0x209469682b70fa6 0x130c262854f03ce)))) (q (q (q (w 0x149442c41e78ece 0x18142a783d507b2 0xeac2f485f30852 0x48c22184e709d2) (w 0xad641281e70942 0x26aa0eec1dd165d 0x28740858b2f07c2 0x17ec27a8533017e)) (q (w 0xa140c080d910b2 0x79c42781c90862 0xd320f3c6090ece 0x31433d8c670ee2) (w 0xc940f3833b0872 0x107c30487d30d16 0x7260e4881110c6 0x117c0e482b51a59))) (q (q (w 0x30ac3f541c9906a 0x22b20e4c45f0392 0x79e07082b70bfa 0xad625e84bf0645) (w 0x1d12192c0e908f1 0x35c0398a170496 0x10b4340424b8f72 0x7342a7870f01ce)) (q (w 0x1e7404880930116 0x202a1a6c07f00fa 0x218c2d2883519be 0x21a42588d930452) (w 0xc6443e865d046a 0x4240f682f90962 0xb5c3ce80f101ee 0x1c9c0488be10122))))) (q (q (q (q (w 0xd463b3879d05ae 0x1de21cdc3ad0202 0x42223cc54f07ae 0x11e407480f90e82) (w 0x1e7406b82bb0736 0x29c14287b90c02 0x2bba054c7670152 0x3a40e6854f0296)) (q (w 0x3e4080870f01ce 0x52e3ce87271132 0xe6e08181050085 0x3ec1d68bdf015d) (w 0x8a23cc0f905ae 0x225449b804d0006 0x11b4412804305f2 0x23e423c854f09fe))) (q (q (w 0xe6c07c80fb05ae 0x35c0a587d30576 0x1d9c04580930122 0x612021c2850c02) (w 0x1c9c3e9892f0602 0x1ee407280f905ae 0x10c03980770e1e 0x1d9c04580910f3a)) (q (w 0x52e13189808087 0x21aa0c2c4b915bd 0x11e60e4839b8006 0xe6c23c8a731085) (w 0x84c10c891089c7 0x544c3421391aa 0x13d410a8b2f070e 0x160e4ba87708a4b)))) (q (q (q (w 0x25a22d1c9ab165d 0x19fc338835b1622 0x334067841f0262 0x2c441c946098dd2) (w 0xf442c889788c1b 0x35040ad815d0a52 0x183433f80670312 0x334067835906b6)) (q (w 0x213c33886090dd2 0x210c408886309c6 0xe6c29b87b908f2 0x2b540c644e390b2) (w 0xf34427860909aa 0x33c06683ff1642 0x8d425c86e90602 0x11e4421881110c6))) (q (q (w 0x21a442c839b0f72 0x14dc42c44e389c6 0x79c3f546098736 0x29a0f3c39b09c6) (w 0x164122807d00aa 0xa845b7830902fe 0x17f42fa84f50682 0x28742cb40598562)) (q (w 0x28ec35880af15a2 0x1fec1d58bb70a2a 0x1ca41a983b50766 0x2ddc2fe80590b82) (w 0x26e415040598562 0x184036870f04c6 0x2b0c3a28b7701ae 0x29e15885fd109e)))))))) (q (q (q (q (q (q (w 0xd0623c8b191085 0x10c43ce80590ecd 0x79c053834104d2 0xe6c3dc84e30fd6) (w 0x182423c88430972 0x218c19d819a814f 0x11e4421841f1022 0x21620cdc7b9109e)) (q (w 0xe6c0f3819b0a66 0x1fac2a4839a8337 0x66c053847909c6 0x79e155860e8337) (w 0xf1a04dc09b0335 0x44426c84db1a8e 0x204443187451976 0x1a0407287668337))) (q (q (w 0x66c036870f0856 0x1c3a0cdc0610862 0x2d921a0c07300da 0xe6e503801f0bee) (w 0x24ea1e3c14d0501 0x3641a084798942 0x138e15b886b013a 0x2a6c2fb83c70c49)) (q (w 0xb5c25084430202 0x138c3a282330632 0xacc3dc8d230602 0x27615b886b013a) (w 0xf1e21484911741 0x276421809d17e9 0x124621580e50d01 0x136c6a383c914f9)))) (q (q (q (w 0x32ec08884d906e6 0x18424883410e8a 0x2044431876701b2 0x30e2248c09d0862) (w 0x2a226cca4b0072 0xf5469f40438086 0x153c38780ad0422 0x3a40728725039a)) (q (w 0xd34085810f059a 0x10c03f807b00fa 0x1e7418083970e8a 0x274691876701aa) (w 0x117443582b30f72 0xf7469f40a98922 0x12644d2854f02b6 0x41c60b80fd0e1e))) (q (q (w 0x1c440e641078962 0x42407280e70e1e 0x1f41a68351020e 0x1d14021807f00f6) (w 0x354265879d072e 0x1ee404e8d230ece 0x124422e886b0566 0x10e69183010152)) (q (w 0x92c054c19b01ad 0x41e04e8043106a 0x20d404e80a30151 0xc8a021c1070086) (w 0x10f421b84210846 0x209404d8834813b 0x34a021c0430153 0x108c1c28b450d36))))) (q (q (q (q (w 0x289a083c5e10842 0x66e41484010676 0x256a125c4b9103d 0x6e43e942cd8c2a) (w 0xda460485288373 0x1f0c198854d06b2 0xe7c2c889eb0d32 0x267466d8b4f1aa6)) (q (w 0x1f2c3008615059a 0x16940c084f70f7a 0x8d40dc87c90ac6 0x6e42b185b0859b) (w 0x6e41ff83a88373 0x6e616687d1046a 0x18ba166c36508a1 0xdd2191c56f0912))) (q (q (w 0x2b3a198c33713d6 0xd2c224433786b6 0xd361228ae08697 0xd4667f8a1d165d) (w 0x38401b89e10f89 0x304a1b2c9090f86 0x1f241d4c5fb18b6 0xdc1b280e10c4e)) (q (w 0x1f0c0708aa30f82 0x258c3e380370f8a 0x73c4bb436586ca 0xd6c3e4874d10ca) (w 0x19c41ab87bb1212 0x38430a84b90512 0x11743e080370f8a 0x27b201bc3650f86)))) (q (q (q (w 0x38638683850ae6 0x270a0edc1db1205 0xd9c3c6435780fa 0x267c398806f06b2) (w 0x11ec16b872b1396 0x2a744ff856310c2 0xc3e087bd0f96 0x185401b87d1079a)) (q (w 0x271450e873080df 0x13d406c84a10d62 0x199c29887c108b6 0xdc11385ff002e) (w 0x223200bc7c108b6 0x116c3a680170e46 0xdc3e880030f82 0x36200bc7c50f86))) (q (q (w 0x12c44bb43658786 0x1274207835b09ce 0x48c199835506e2 0xd9430a80d900c2) (w 0x17e430a87c31006 0x5c3e381b90f9e 0x1f543e282270fa6 0xcfc4814017806e)) (q (w 0x201c1bb86d70626 0x1f2c0dc88031092 0x92c62486150f7a 0x6e625c8abf10e6) (w 0x11fc24386af0ae5 0x1c3418988fd1206 0x21cc12583d1100e 0x172a113c4b9157e)))))) (q (q (q (q (w 0x1f3c23d85610022 0xb8c4ad8c951206 0x18540dc87c7044e 0x5c3e185ab0fa6) (w 0x1f443de87cb0302 0x280c14d4017806e 0xa1446887c30972 0x6e600b879f02de)) (q (w 0x1f440dc85ab0fa5 0x1bc3a641b9806e 0xf7c3e783790f8e 0xa14468876f0536) (w 0x6e400b879f02de 0x1f442d587d30f86 0x18ba00bc7c9006e 0x1be24384d50742))) (q (q (w 0xbe01780350319 0x24820dcc56b0455 0x7d4178422785fe 0x5c272422b9092) (w 0x10e200bc0370fa2 0x5744644037864e 0xdde1d1897a86cb 0x33142c98a6b127d)) (q (w 0xc041278a5505b2 0x25843f8823512ea 0x205427c843a86f3 0xadc3368a690bc6) (w 0x2cc05e863901ae 0x133c14880d30162 0x158c41a88270b4a 0xc64173861d1b26)))) (q (w 0x1b3c36886930daa 0xc0411a87f1105a 0x1cd42b385630aca 0x23ec1bc80170222) (w 0xc04535841d104e 0xb1904e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,17614035657403322253988199937570127876),(3,1491011),(4,92914571714612),(5,139102516093015),(6,67),(7,16979255381),(8,1135028064457392293),(9,8560329635047307460663),(11,1474612),(12,163),(13,119860593524869),(15,1121521665836728452),(16,119860593524871),(17,25995041347460474903633926),(18,119860593524883),(19,14647097636781151133702),(23,37936372719621),(27,262468980880201815603684622340),(33,16912916604),(34,1139547611097522392),(44,2776770847971031470022989585412783682264227985),(46,609138438975003871658649239729),(53,50583239565331),(55,563017030140936269),(64,8707894651364685815941),(66,1153058410315055285),(68,1139536064345866327),(71,9076653868811560231047),(75,9445746396066469290143),(77,138546787311701),(78,3911124121526621863942),(81,12349415557),(83,9298244473027109249109),(84,16913170556),(88,554631293776099595342731165737),(91,14832607357),(95,623996137076621142748761940123),(96,14228807835),(104,14647106643980540108804),(105,10256777048639016419346),(110,118760477753477),(112,67793163363561775000773786327532978220),(113,8191178623127905386655),(117,9187550532977523703905),(118,1126021967399051411),(119,62129789599785),(121,999920623982592141),(122,16510279861),(131,2150148369366570327995353840148524),(138,37480869804611960046108720),(139,626473226191728011716364353695),(140,68725986992188),(141,68727060865077),(142,77380586962747861326274601),(144,68726725288027),(145,15101239492),(146,269902968640626434002379194434),(153,563003284902903825),(154,1139543212379906212),(155,2150185508171584537843269493964840),(156,10773132750418941878276),(157,92915846799445),(158,626470506182420855094754140305),(165,136901949841555),(169,810742502202318980),(170,9076870068535266394318),(171,1026915284316102788),(172,100066832932904),(175,101167216959525),(177,1324083581899038726),(178,307041170003677785039921643566),(182,562979093835259945),(184,2535581008456939957900914641616937),(189,819750800968704134),(190,1035927981531660455),(191,1035923583082487942),(193,279256165937225769),(194,53332153065504),(199,596757225156310956348273868959),(202,1139537711398125655),(203,53332018872397),(205,8412152194060115058705),(206,67077793480751),(207,563012082607071317),(208,1648384541343858766),(209,67076719501380),(216,9298167940976408625307),(220,563012081197359145),(221,1085497268072390852),(223,262472306053458114634320543810),(225,72846230064824316528500898),(226,72544109506568879393398950),(228,138555177050236),(229,50583239294981),(230,102266259734690),(237,68723503636512),(238,609136625549358438072645501096),(239,1031448572636569773),(243,9187586561773535682741),(246,999920074428244122),(247,15906603181),(248,77682819084269485421142197),(252,14905446626106859192364),(254,2150098844510410864819219732701190),(255,30239925592079),(262,8301967175610688299143),(263,136904701575337),(265,609139043696168096007787700383),(266,74357793388417197140459718),(269,574474001812039479450957791369),(274,9335133490566223519932),(275,2535581007851886648684505389809719),(277,2743315646784873053811024410635182906408386604),(278,8744788123567508594866),(279,454910295165706260),(280,936836143399403655),(283,1468220762892124228),(292,53330340814865),(293,68725987008559),(300,9076883578784258318534),(304,6198664521646495924264),(307,837769598330101906),(309,2150145887743171664255145149112326),(310,490925348289396781),(317,76473745654668521815842913),(323,7010591510949131485192),(324,563003285574426679),(325,1044962119492493487),(329,2150098843603716459575852614696964),(331,1107986125795115167),(332,1013422079700615327),(333,104465954168998),(334,8302025743848468627615),(337,101167217877125),(339,9335174030110769184956),(346,32040039493021579400593414),(350,33539064520726),(351,76171477234214174658855119),(355,12349415569),(358,423386199232225349),(359,9187293780513253261425),(360,860288146155643045),(361,9298267022916855414939),(362,9224227824150620029087),(373,563017031214735452),(374,13429734148748914237484),(376,609138438975003871658447847592),(379,508950742452011053),(388,860288145685758111),(400,1112493574183149727),(401,563017030409297997),(402,9224385468831423414431),(403,32039670540121858879045636),(404,68727060529207),(405,887298196832829572),(406,80273342496881),(407,950348591616016516),(408,68726255362056),(411,53332153065480),(414,9335007363380525326420),(415,20771398479255693815495819495978942508),(416,1134987380178100348),(417,1139547611433017528),(419,11953940565911115702276),(421,990910679573176453),(422,1085469776657268881),(424,609136625549358432574013505673),(425,116561924366468),(426,125358017388676),(427,1085481871016599694),(431,6510313551),(433,1121531562716569781),(434,247725470450524196),(435,8389238854),(439,68723033915428),(443,68727664648261),(444,34155881083312610061230121),(445,125906363785349),(446,141302277578865),(447,131404458836150),(448,32038674285319895036256262),(450,15053020595190753755202),(452,923326993851793540),(454,55531042136100),(455,932334193106534532),(457,55531511914532),(458,986377388634980484),(459,53330475032593),(460,65894242622850078675615876),(461,616563963000154929464977195140),(462,11953940565911451246596),(463,62129655119919),(468,9298280536465456406712),(472,72846488535441619373424808),(478,139103321890985),(479,9334710100518767632471),(482,8389271631),(483,15101288661),(486,7584014415),(488,1842030525603495980),(489,77380587629366377950445736),(493,932341889620869256),(497,1139530566720929996),(499,8560329682331609342039),(504,12349218951),(508,3726656680788855595061),(509,633901773380108981307044020383),(514,508967237542346769),(515,1819522976518586421),(524,302087596051906424127971934258),(525,9445746397715199139900),(526,62128917176382),(535,119860996235410),(537,1139536065151279272),(544,7382425622),(562,309517049860838085356178350126),(563,52232909922324),(567,1010196854899879905402200621122),(570,454896551404675113),(571,103366643671180),(572,123709555384467),(574,8560329682331811217570),(581,170159960956082823346942273597896275738670),(583,262472306053471625983361122370),(585,1139534415615606868),(586,563017029738209340),(587,139104395993301),(593,8228180198764080906376),(599,1121528813870391512),(608,67626743799828),(617,981901280825409620),(620,7969952807730373795973),(622,623994323909329235072704127109),(624,37782400256209871622914109),(633,138554573168781),(639,120410818732172),(642,139102449483830),(643,851277648030400656),(647,1049457474729033893),(648,9150666050372171538449),(653,136903426236500),(654,115461271535763),(655,66498890031566697129222185),(656,1507337),(657,1108009767375691931),(658,41875671934268693385341596796362080424),(660,1071984270166769830),(661,68727060684848),(662,125906229469331),(663,508960090381574231),(674,1121523316177797284),(675,563012079989465129),(677,34088954470432),(682,75264192600716634483335255),(683,72846045628906576794493064),(684,9335137992517053178015),(685,70126220964851420994281604),(686,454910295635566633),(687,126458468614348),(694,980482667179540401472563265577),(697,13429734148748914294828),(698,2150098842696874520912291057254404),(699,307042076661112988414421516332),(703,1153058408100176040),(705,1000289707808156016120263254057),(708,41376907172466382389112919395623305348),(709,76473450461726243993059496),(710,1135039063399170220),(711,343045504505826401399146769872893322297513),(718,633901773527669425849100861495),(719,1139533859148005463),(720,131957436039342),(721,609136625549358432574013505670),(723,8187772975),(724,68723906428981),(726,26391030841351),(730,9335074939371007557791),(731,596757225156518143922372157602),(732,16711852215),(733,1085494519158907076),(735,88858040206233278605459465),(737,633901471333153050184327233708),(740,1044936280432255139),(741,1085497268072390820),(742,14765367461),(755,77380587593326032837787810),(769,9150598493085333971064),(771,1031448574247338157),(773,14905478176595635552300),(788,136904701550761),(789,17614299400532016624078208918446292996),(794,68726725247036),(795,68725651152941),(796,80274080735318),(797,1121531562716471480),(798,92918531563606),(799,70427898945374173921738933),(800,16107003945),(801,4612140932571314167849),(803,122407650351096630683951170),(808,68725315854391),(809,1121523313090568354),(823,1751936540138848260),(824,53332153114694),(825,1769950938648330244),(826,1787965337157812228),(827,68727664771125),(828,1751958533056086060),(829,1823994134176776196),(830,1153058409308160169),(831,1842008532686258180),(832,115460868882579),(833,990910679572848773),(834,123708816703633),(836,981897982156013608),(837,47834259185671),(838,3318037),(839,1117016417478754424),(840,62125158744100),(842,6510313489),(843,131957436039341),(844,262470492037476332793191841836),(846,8449568142649289932933),(847,3726679202636424126496),(851,139100905914530),(852,3318049),(853,3350817),(856,122060555935891),(857,9445746397716005118097),(858,8560329707622524969126),(860,3252519),(861,2150098843603716500108249126813702),(863,3350823),(864,1769972931565568044),(865,2028404387190916764624879892971526),(866,1783483730447679532),(867,136350045757525),(868,1819512527466643500),(869,1842030525804879918),(870,14352044320389790793794),(873,37480611392548597437677612),(875,8389255239),(877,3318085),(878,3318087),(879,1472713363241877508),(880,14942340130748496445506),(881,26643038307),(882,14610298737421724516418),(883,27381235811),(885,3187055),(886,7822243738903190208596),(887,170158797070203461017491916287379673071620),(888,563017030140862524),(889,131957436039345),(890,307041169819187842248950251586),(891,3318109),(892,1116971880478941278),(893,1135028064457425036),(894,9187564042126735638712),(895,68723168157741),(896,139100570427556),(897,307043285808320561773151920194),(898,1026900988382969956),(900,120411020501202),(903,1134987379439861884),(904,67706856449384599109304455),(905,563003285440143392),(906,131951194325124),(907,80273342496854),(908,53330005270545),(910,819735405523927094),(911,126453636186244),(912,1008886589873487968),(913,1031448024223228109),(915,103915996954786),(916,14228693133),(926,62129789739049),(927,68725315878991),(928,105016045478050),(932,3154452512),(937,9335178533710396661980),(944,9445872508950931685538),(945,18777495591306578706251749383349805062),(948,9445854485204156842080),(950,118750477361188),(952,1819512527668027438),(953,563012079385419817),(954,32040076255883895471611920),(955,14966300727),(957,8523224525002509770911),(959,16980426977),(961,9224493560170953719986),(963,1153045214430691535),(965,9187564043776003080376),(967,136353670217815),(968,1008922872884494423),(969,454900949786730532),(970,8707894651364148945029),(971,1040435979809603719),(972,15503646901),(973,139102449369128),(978,454900949786730537),(985,8191178622027722645649),(991,71335183677961896652873934),(998,76171182117838041390874820),(1003,2150098844208105591415721020260358),(1010,139104865648760),(1014,12282405028),(1015,8412544059460740776073),(1017,1117012568181407864),(1019,918837137985609860),(1020,8302030245798761267240),(1022,9335137995816192155860),(1023,139103523471460),(1024,4612190479864199364668),(1025,68727664844845),(1026,77380144857964065217847501),(1028,2292174757518692216020673917108272),(1031,1116972980930379896),(1033,68727664525357),(1039,8389378095),(1047,828761848916770978),(1054,391858250309730311),(1059,15101239432),(1060,4132570614954423861292),(1069,1040432681274720422),(1070,47832917008403),(1072,68727060865041),(1074,1040432681274671263),(1078,1139548160517644476),(1079,1107989974287311029),(1080,100061329981488),(1081,8389378110),(1082,51682885672982),(1083,1135039063399301300),(1084,118754034491472),(1085,563012082606972964),(1086,6308913214),(1087,9298149913381611864208),(1088,108313439240333),(1089,8892375605650314944687),(1090,125358352932996),(1091,68726255427661),(1092,76171477301769818336854224),(1093,6308683798),(1095,51682885394454),(1096,138003475005653),(1097,9445872506202152960213),(1098,34088551882774),(1099,9150242665829321703544),(1101,8744711522236567945300),(1102,1153060609405583580),(1103,114358941237381),(1104,977373484559269928),(1105,1085494519158833261),(1106,1139543212245655733),(1107,8389509214),(1108,72846562295392469364818062),(1109,53332018831392),(1110,135252279746741),(1111,8389509182),(1112,62128917299217),(1113,8188051511),(1114,8389378103),(1115,1130531065322324030),(1116,135802304004277),(1117,25994340339658275512434692),(1118,30240126828564),(1119,30240126607365),(1120,139103321890956),(1121,12818186272),(1122,74357719601440902302130351),(1123,103366442524819),(1125,101710597357608),(1126,139102718173394),(1127,136901815623861),(1128,101708449873960),(1129,1842001935952134150),(1130,131957435981998),(1131,67706856453896995769294984),(1132,1153060609002676412),(1133,16712130614),(1134,117109935038611),(1135,37480832969660160073408558),(1136,9445854497302006636713),(1137,8892344049661161619596),(1138,139103656943703),(1139,1040457421158785193),(1140,116010826260646),(1141,6308741171),(1143,46733808001044),(1147,4026982432),(1148,32989040254996),(1150,8389361724),(1151,14497021961),(1153,8389492796),(1154,8389361717),(1155,1121512867863625780),(1156,136901613240372),(1157,3691397158),(1159,71335183677961896854233301),(1160,1008915730689941646),(1161,53332153090118),(1163,277332120402534598015944507438),(1164,70126147164355522254413862),(1166,101167217885353),(1168,309519165997544756919495245870),(1169,262463237855265752722788368388),(1171,999895335752163470),(1172,130299711848496),(1173,130304812490874),(1174,563003286044147789),(1175,32989040255012),(1176,67627213692964),(1177,101167352160420),(1179,34088551882790),(1182,999899184512622734),(1185,1769481),(1187,454892702644117542),(1188,62128917037073),(1190,8389492828),(1191,3691421734),(1192,486444289657053225),(1193,8855464076159572877366),(1196,120960977436831),(1198,563017031214342189),(1200,62129655521321),(1202,67074370428967),(1203,55531511914516),(1204,55531511914578),(1205,828761849185288354),(1206,55531042029576),(1207,113260906021007),(1208,279798629830038617867136581636),(1209,10603995231),(1210,4169419054460850004009),(1211,549500733499228204),(1212,7382458423),(1214,846777897297813668),(1215,92365487071272),(1216,136901949841586),(1218,8388993063),(1221,136904768659639),(1223,9335115471767049961634),(1224,563003285440069692),(1226,139102718173331),(1227,8188182583),(1228,508962286787174438),(1229,101167217918125),(1230,8389492795),(1231,120958896709765),(1232,9335097462319832473764),(1233,18777495598732707489532599266479063046),(1234,51681207705638),(1236,9076838540037728886919),(1238,1153060608667197628),(1240,30240126844950),(1242,8560320698775009263749),(1246,120958896824467),(1247,936845491127328910),(1250,1031445275444158597),(1251,115460667596947),(1252,115461003141267),(1253,117110270582931),(1254,122056462196878),(1255,68725986992181),(1256,72543814246061062355009672),(1257,1139547611097522360),(1258,8117540287060575830148),(1259,104464276152462),(1261,1121531562716471465),(1262,8892267488468435869832),(1263,1121531562716496053),(1264,68725987008567),(1265,1139547610023633080),(1270,68726725238869),(1271,101167217918013),(1273,118759605198983),(1274,972878686729945221),(1277,2292162378722577750530310229311524),(1278,999912929481711761),(1280,74357461319966529617059902),(1282,563012082606833700),(1283,1121523316177961144),(1284,62126970511368),(1285,62126970707985),(1288,5132024103121443089841977275252868),(1289,139100570427539),(1292,9335043388884110295199),(1293,9187302803108221173919),(1294,9076843046387410083975),(1295,16711950505),(1296,124806919266468),(1297,14942159959821339664388),(1299,43985028849681),(1300,1002757728983297929059017834500),(1302,139102516609205),(1303,1121523316177690793),(1304,8523251547150365376687),(1305,127006345191605),(1306,101167352037439),(1307,131951059410985),(1308,5132024103121443089840328007811204),(1311,8892344050210917417096),(1312,120958896873605),(1314,1139534415280120018),(1315,6494042131301458346120),(1318,1130533264211607716),(1319,67077793103919),(1321,125355601207437),(1322,454896551270432809),(1324,4612194980714644938793),(1325,860283745827127432),(1326,62126433837088),(1328,8412706192896019570856),(1329,62128917086216),(1332,140754468642997),(1333,6510305342),(1338,53332421550112),(1339,1080994217999442092),(1345,391843407506776071),(1346,3691388975),(1347,9335043388883439181969),(1349,2751758353),(1350,16711876789),(1352,68727060865084),(1354,125358017388685),(1355,1026941675615436988),(1356,68725651243067),(1358,68727060865116),(1359,8187682863),(1361,563005485268787285),(1364,1008899231706701909),(1365,62128917241888),(1366,7181475876),(1369,76473745654667421699965096),(1370,8389361723),(1372,55531578957860),(1375,770107),(1376,2535563671855448907461402672087084),(1377,6510329873),(1378,3136266277794537988117),(1379,67076719501344),(1380,8389091360),(1381,13826056335),(1382,563009333827764284),(1384,108312969494662),(1385,216060074876946),(1387,22542538678277),(1388,1026940575633997924),(1389,3221610528),(1393,12684599388),(1394,454893802491289620),(1395,14315123807345938309124),(1396,67076719501374),(1402,2271899778577775274351287710793772),(1403,2271899778577775274351287710793789),(1407,119860593524822),(1408,262471701406026817888745537580),(1409,68726255476821),(1410,1076487318427582623),(1412,234198726703366148),(1413,12818563155),(1414,936845489248256133),(1415,1026939476592181380),(1417,8892262976071775912072),(1421,277331515939669825596911108140),(1422,14610298741271156064322),(1425,76473782453516195873660961),(1426,9297978721614351212598),(1427,6789217039383924580437),(1429,32989308690452),(1432,120960037912721),(1434,55528894382125),(1435,8412548563055132721192),(1437,1040432681274720425),(1438,130307430326404),(1440,9150566960191495512184),(1441,68727664902197),(1442,262470492037476332793527459884),(1444,74357461319989076585472166),(1446,8781695141206715318409),(1447,563012083211083824),(1448,53330877685777),(1451,1139534415280120004),(1452,9445872513900143747292),(1453,9076770962951963558023),(1454,62128917299232),(1457,136905372803172),(1459,8389484597),(1460,120960977641668),(1461,8892375604550803300525),(1462,1153058409979633848),(1463,1121496924476006559),(1464,3099323250600973582342),(1465,83722024154955344087973954),(1467,12349218949),(1468,1121526065091354820),(1469,450660955346230907172350394502),(1471,1121527164602982497),(1472,1153058409308528824),(1473,1031444175731146949),(1474,74962293160180313788874872),(1476,563012082606710825),(1477,8560329690579155214505),(1479,68725986992195),(1481,563003286044188704),(1482,549493036112338997),(1483,9335137994716412084412),(1487,71335183677961894102401192),(1488,123709823819986),(1491,7248584771),(1493,1153058409173934249),(1495,125906699329705),(1498,66498742345056008310669396),(1503,609138741206458775315741474950),(1504,14497128581),(1505,1135039063399170237),(1506,1153060607593504956),(1508,1085480221950484616),(1509,1153058409308528856),(1510,1040457421293019305),(1511,563017031214538822),(1515,136901815607474),(1517,3691421718),(1518,4026982448),(1521,86871083065377),(1522,454892702778163205),(1525,9335137996365948010660),(1526,378313914779222020),(1530,15101239480),(1534,74357793388417197140197542),(1535,1139529467276443844),(1537,55531042127892),(1538,139102986346650),(1539,136904768684215),(1540,91812442480648),(1541,1107986675685179539),(1543,16039944209),(1544,53330340872209),(1546,9335174032860353724600),(1548,563005483322351657),(1552,136354475966648),(1554,138551150149807),(1555,8781695141205239062694),(1556,74961518311344329976963192),(1557,16711876791),(1558,14832083004),(1560,51683154124822),(1561,828762948495523999),(1562,6107619350),(1563,77380587593332631719485585),(1564,116010826244260),(1565,138003474981060),(1570,139104060399804),(1571,135802035544228),(1572,68726859505751),(1573,14905446623357811671084),(1574,12148088977),(1575,563003285574426644),(1577,51682885427219),(1580,120960776314963),(1581,1121528813870293176),(1582,53332488675408),(1585,121502813560914),(1586,1787997778254381106),(1587,30240126918697),(1590,378315014492176388),(1591,1139547611097129129),(1592,33539064520742),(1593,8117526710835718258758),(1599,563017029469773901),(1600,127005875413167),(1602,7584178217),(1603,8412706206641659936900),(1606,1139548160517742780),(1608,62127776063527),(1609,2515298598550835422096582739853378),(1610,68727664771117),(1611,7382720599),(1612,262472003526792244406432153644),(1613,124809335447748),(1615,136903760986196),(1619,9482747966750479745108),(1620,1121528263174127700),(1621,19948973304261589440970756),(1628,1026913079789002789),(1634,62129789739056),(1636,60479649800254),(1637,1008926177124515936),(1640,454892702778335252),(1642,1153060608667254963),(1643,135252212621487),(1644,262472305979671137239970709570),(1645,67077793480783),(1647,5839142991),(1650,234199826416320516),(1652,1648379043718479921),(1653,1067476821644869837),(1656,9076870067985173766183),(1657,1153060608667295932),(1659,62128917282903),(1661,86869807996990),(1662,68725987008574),(1664,454892702644117512),(1665,9076870068535266394247),(1666,990910679572619397),(1668,563003286044237904),(1675,16980041909),(1678,549493036447842323),(1680,26391030702085),(1682,123709555384530),(1684,14496702597),(1685,14496702599),(1686,16711950520),(1690,16912310364),(1691,62126568210473),(1692,68723436593188),(1695,7305658338148032249991),(1696,55528357437448),(1697,454917444138770437),(1701,563012083143811134),(1705,62129655382057),(1706,68726725271643),(1707,68726724976693),(1708,20771378196846996932004104412875571244),(1710,490917101146767368),(1712,101158291316774),(1716,62126568210477),(1717,68727060545581),(1726,32038674249289998237229062),(1727,563017031214809165),(1728,6375989316),(1730,222108462866476),(1732,319784162389303300),(1734,62128715710511),(1737,6308716599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695792 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95418c8a4f02c9 0xde405885db0bbe 0xc0411a882d0ac6 0x14c45b540b1904e) (w 0xc14160416589ea 0x2062160c61d04aa 0x3d2173c00b0006 0x1dc15d40f58bd2)) (q (w 0x1c121d0c0d901b6 0x39c07281cd0e22 0xe8e03e87890212 0x1e2418489e10fbd) (w 0x10a416280c28787 0x22c56c81cd0e0a 0x1e2408480930122 0x130c2628ad8858b))) (q (q (w 0x1fc03e82c487bb 0x213a162c0f100f6 0x2b21efc2e713c2 0xcbc56c83d700da) (w 0x1e2464384290856 0xc34048810b0122 0xb1418487410586 0x1f43c480f101ee)) (q (w 0xfa2161c07b00fe 0x83405640a5814a 0x15c052420d8816 0x17c1ea80ac814b) (w 0x86402fc20b014a 0x3a4010810f0422 0x3cc4de80fd0e0a 0x244161807b00fe)))) (q (q (q (w 0x1ec10583a2814b 0x12644ac40f38122 0x1b407980ac8417 0x2b641eb83dd0122) (w 0x29403f82c30416 0xf7c00f884c81e7 0x1c144e5842b0fbe 0x2941ee883701e6)) (q (w 0x7e03d807f1052 0x1b4587842b0e09 0xf7c426845d01b2 0x4243c483090fbe) (w 0x3f425088371052 0x1e2400f81cd01ce 0x2b64049807b00fa 0x7e03f82c30416))) (q (q (w 0x206441480031099 0x3940368704814b 0x1fc1ee81090746 0x11c428e40f380f6) (w 0x41456c81cd0e0a 0x1e2404980910116 0xb0e03d807f00fa 0x1f416183c301e5)) (q (w 0xf7441b800f109e 0x1fc414801f1032 0x99407b82d4803f 0x734382862301da) (w 0x24c048808b15b2 0x1ec03f807d0f12 0x3b600f810f003e 0x7341bf821100bd))))) (q (q (q (q (w 0x24f202fc7890612 0x1e24184805f038e 0x2b64074810a80bf 0x3b400f807f00be) (w 0x2734382405f80fa 0x7e00f807b00be 0x1c1421682cb0185 0x22c0818ad9039a)) (q (w 0x3b400f80930122 0x1e2403e807f00f6 0x17e15c82c6803f 0x1a9c23d88fd109d) (w 0x24407c80fb05ae 0x3b6072801f0f12 0x2ac1d683d715b1 0x3e407d874108da))) (q (q (w 0x7c076810b0f12 0x52c05240ab81ca 0x2b6425487770fbe 0x213c049810d08da) (w 0x39408480910d4e 0x39400f80fb0f12 0x7c07280f90156 0x2ae24e834a814b)) (q (w 0x2e4a076c2570ae9 0x130c19240f38972 0x21cc0378b4481ef 0x81a07dc6150dfe) (w 0x3c410410b950a 0x81e434814b8016 0x99608683e50211 0x134a161c2531a39)))) (q (q (q (w 0xa6a162caff0006 0xc40d42cb80aa 0x14e423e42d59056 0x5cc046821c864b) (w 0x240c0ec8276811b 0x3c3aa417385ca 0x20aa1a5c75703b3 0x167c413437f91ca)) (q (w 0xb9e17388288747 0x14121d6c45f0fb9 0xae450343c388ba 0x13d42aa87dc87bb) (w 0xf7e3f587db0a66 0x21dc008c0110a29 0x235429243e98942 0x14cc27a85fb05e2))) (q (q (w 0x3fa178cbcb0cca 0xee467584c9017e 0x13cc2c683870716 0xbc40de8c25173e) (w 0x17ec1ef866507d2 0xf745e5853309ea 0x3fe3948100817f 0x281c05f82691211)) (q (w 0x17ec10981dc817f 0xf743a784f501d6 0x2f2c33087dd0cbe 0x117405fc533017e) (w 0xbc63fe83d283bb 0x174a0eec1dd0a09 0xeb405f405d80ba 0xeb6299855a817f)))))) (q (q (q (q (q (w 0x16440ee8c490fd5 0x14cc27a80bf01d6 0x14cc27a8554817f 0x2fe05f87da83bb) (w 0x2a213dc27b05e1 0x70c59d42f19316 0xee629982f08387 0x2eac2de85c90385)) (q (w 0x13d42998883055e 0xf7622e851a8387 0x92439a80590ead 0xf7421881dd0f52) (w 0x3ac26581c30032 0xee417084f50a66 0x14cc6038799002e 0x70e3358b8080b3))) (q (q (w 0x16602c84cb0562 0x2f320eec3d9082d 0x14cc157816f038a 0x16840a78a10838b) (w 0x1d5c432828b1342 0xac428d81c5001e 0x14cc27a80eb0f32 0x14cc4c580bf00b2)) (q (w 0x31bc13d414f817e 0x2fc02c814f0cbe 0x31bc2c582a680b3 0x176c5a1414f8f32) (w 0x9ee2998c06838b 0x70a153c1c91085 0x2fc13d82b108be 0xee600788268387)))) (q (q (q (w 0x70c22f898b0a36 0x2fc02c853304f6 0xf4c487814e8387 0x13d432f8579008a) (w 0x14cc4c5414f8a66 0x117c50d875884f7 0x2de42a2857d023e 0x47e27a85331106)) (q (w 0x286c080857d0761 0x11ec3c288830eb2 0xa9c22f8729120a 0x14cc3cc8017029e) (w 0x301c08f827b09ea 0x16405f85330386 0xa6a02cc0bf145e 0x2e2a05fc16f055e))) (q (q (w 0x14ec157821911aa 0xabc0b78c27017e 0x4ec3ed40bf8a76 0x17ec3f189db0fb2) (w 0x2fe05f811f8a76 0x1f9c5c480890fd5 0x1643ef80bf0f42 0x242209dc9090fb6)) (q (w 0x1f6c007809b1712 0x1643ef813b0fb2 0x4ee05f87a10fce 0x1f7c0078aa30135) (w 0x34b43ee414f80b2 0x53e3ed813b029e 0x37622280dd161d 0x2e2400b89f50735))))) (q (q (q (q (w 0x2243f580dd0bee 0x1643ef845d0fb6 0x1f643f380bf0f42 0x34b206ec13b029e) (w 0xf4209dc0dd0562 0x714139414f85c6 0x71655c8cd88387 0x86628f847b0c85)) (q (w 0x643bd8727119d 0x22b213dc25b0556 0xec62fd82af8556 0xf4e00780891041) (w 0x20fc4c082f919f9 0xf4c06e813b10d2 0x21a21ecc059017e 0x1ed4425812f06de))) (q (q (w 0xe4a1eec24d07a6 0xf741ec43df825e 0x2fc06e83b1002e 0x3721ecc83100b2) (w 0x17ec45643dd8562 0x94416c8a5487d3 0x22464f80da885b 0x4ec1ee83a90a36)) (q (w 0x37428d8059017e 0x2ddc052832c8753 0x92439c875b07e2 0x20a4007884f05c2) (w 0x8d4290818c865b 0xf741d4832d025e 0x1e6a196c05907b2 0x3721d4c7a90112)))) (q (q (q (w 0x2a8c3d344398b72 0x1ea41d487b90872 0x2fc02c832d0f5a 0xcb41f48016865b) (w 0x1d62196c0dd07ba 0x2e243d5427b84f6 0xea613d8017106e 0xea61d483b91085)) (q (w 0x209c0448b89054d 0x20dc13d80170f56 0x3741ec83a9102e 0xcb409d8059017e) (w 0x3764c58816817f 0x29c09dc33b1831 0x209c06e8181001e 0x20dc3ee80bf0a6e))) (q (q (w 0x1e1432940a780b2 0x29e3ee80a70f56 0x1f7405383b1002d 0x2fc22f84ae814f) (w 0x1c9c08040a7814e 0x10d420f87da81bb 0x1f6419d80a7090a 0x86213dc0590fbe)) (q (w 0x1f7c22e821985c2 0x316a02cc27b00b2 0x9ec05f80591212 0x16408f87a080b3) (w 0x2fc1e1804480b3 0x2db202cc0590fd6 0x47e05f80590562 0x9ee24d84ad09a5))))))) (q (q (q (q (q (q (w 0xcb64bb835b067d 0xbc21d4c8ad002d 0x47c32f80590a6e 0x14dc4c5411f817e) (w 0x146a05fc059017e 0x185402c80bf0de2 0x29e08f82e1014e 0x29c00b82af00b1)) (q (w 0x313c04d40598bf6 0x6c407c40a7801e 0x17cc50e832e817f 0x34a4036832e823f) (w 0x12cc61841b181b2 0x13d426e83ac855f 0x276c41042f18a76 0xec60fb8136875b))) (q (q (w 0x281c40c8a910759 0x17ec15c82e113b6 0x276c40a43b98a76 0x205a1e1c53b0bf6) (w 0xee21ecc66513c2 0xf0c1ec866b08be 0x17ec4ed862700b2 0xee615c867d0a76)) (q (w 0x5c1b1837d11c1 0x163a1bec53b0bf6 0xeb448e81bd0b36 0x5c31382b906fa) (w 0xdf629d85fb0772 0xae41be85b705e1 0x5c29d86270032 0x14ec2fd89db0772)))) (q (q (q (w 0x44402f873285e3 0xeb440b8c9f1556 0x20944e98343041e 0x14ec2fd82f10c52) (w 0x25746ac405f8572 0x17c1448058841f 0x287c554882685e3 0xbc6178834380be)) (q (w 0xb8402c811111ed 0xb1e163873486fb 0xdf615c801706fa 0xdf462686950e69) (w 0xd0c02f848505e2 0xdf6026802285e3 0xc045ed894f04ea 0x252416343ad849e))) (q (q (w 0x274c02c83011062 0x2a41a1800f0572 0x17e02f843105e2 0x93c148837d051d) (w 0xa440768294851f 0x162076c285000e 0x2243aa42c78602 0xcec56642f1801e)) (q (w 0x49c43d43438ac6 0x15fc1418769102e 0xb5c1708017056e 0x189c2d2866b00be) (w 0x17c3d582c71a6e 0x1a94013827286fb 0x1c127868b0226 0x33a21dcc41f050a))))) (q (q (q (q (w 0x1bac2d189790782 0x1a8c35083f10d82 0x13d441d82850226 0x5c15b8737106e) (w 0x8cc11482210772 0xb1c2fd83190636 0x20fc29b805f0f56 0x205c413805906fa)) (q (w 0x245c4cb43b988ba 0x298439381f50ca2 0x11ec2408017056e 0x13dc319855d0646) (w 0x117441388170772 0x20ec00c8285000e 0x185402c805f0f56 0x60c00b43b986fa))) (q (q (w 0xb1c2fd83b913be 0x14dc02c805f0f56 0x8aa1dcc37d107e 0x19442fa89970b22) (w 0xb6c00b882717ae 0xee416b82e105c6 0x18541be883f0a6e 0x16402f82850bf6)) (q (w 0xadc0ca88268457 0xdf62fd8537182a 0x2334014811f01b1 0xa4c3ac84ab137a) (w 0x5c16c82df129e 0x217440b845d13be 0xa1400385fb001e 0x47e16b80591076)))) (q (q (q (w 0x205c08f85330111 0x9aa08fc7ab001e 0x251c4ba8cd102c2 0x1c12782d905be) (w 0x209a135c235050a 0x20fc11a8319023e 0x8ac15387ab06fa 0x47e163801900be)) (q (w 0x2f2c02284a70b39 0x8ae02c845f0cc2 0x1641bec2e10305 0xb1c08f822b054e) (w 0xee425787b48773 0xee602f811f08be 0xee41e1ca8d002d 0x47a1dcc11f08be))) (q (q (w 0x14cc00843d99a5a 0x158423d87ad09ea 0x18545a186331522 0xa9c15b801705c2) (w 0xf6415b80170a8e 0x47c11582a70772 0x1bba008c05f058e 0x47e142800705ca)) (q (w 0x3ac2cc835101b1 0x17c02c82850bf6 0x1c22115c5370022 0x29438a43b98852) (w 0xf66180837c814b 0x9743c182c917ad 0x10bc335859b039a 0x54c15b8b810c76)))))) (q (q (q (q (q (w 0x64265805f0bf6 0xe2c0088b7f0a66 0xf7618089488593 0xfa600889e100b1) (w 0x2de428a82c906a5 0x18ec5c081650b66 0xadc5df8015003a 0x14cc0088b7f00be)) (q (w 0x17ec02c828509ea 0x132c15b8b810cd6 0x441f488290c4e 0x5c1ec80588593) (w 0x17c1f487a90592 0x17c1be87a88593 0x2efc075442f80b2 0x17c02c82850bf6))) (q (q (w 0x296c10e40eb8022 0x1c9c2cd823f0122 0x1fbc5eb8a5316f6 0xfc407585f51442) (w 0x277c64f819b0e6a 0xb1c2178017056e 0x6414285fb0a6e 0x1ea416484f70022)) (q (w 0x3ae3ab805900be 0x327c1cd84d901bd 0x5c15b819f102a 0x1ea407588311712) (w 0x3ae164801100be 0x3aa0cdc9311685 0x22440c40eb87d2 0x164439e8010833f)))) (q (q (q (w 0xc044bf865c843b 0x17c02c85910022 0x2b451b421d843a 0x12e4418423f843e) (w 0x16442cc821d0cba 0x87600880590602 0x213c414800f033d 0x17c10e8b7f033f)) (q (w 0x67a10ec01101d6 0x20520cfc0eb00be 0x2dfc2c883011992 0x1622163c0590022) (w 0x84163845d13be 0xa142fd85a3002a 0x13d410e805f00b2 0x1a5a163c19f0a66))) (q (q (w 0x20c2164cb9f1566 0xb2415b89d30e7a 0x16140078b790766 0x17c05483e30f36) (w 0x14cc27a821d01d6 0x440cf8b7f0b22 0x1e0a10ec2c70862 0x168421481c704ce)) (q (w 0xa14022861f1472 0x13d41c5839100b2 0x332441a41c78a66 0xc0407589df038e) (w 0x740088b7f0b22 0x13d429985a3002a 0x17c10e8391033e 0x762fd8059050a))))) (q (q (q (q (w 0x8fc18e821317c5 0x1bcc0ee805b015a 0xd4c5bc8579042a 0x7422e80a90f36) (w 0x17ec2d18351002a 0x3ac02f84cb050a 0xe2c1c880590602 0x2dfc29984f5043a)) (q (w 0x2c3a00ac011033e 0x1d141158d290be6 0x2a441a84b91586 0x3ac00a84f70022) (w 0x21a411a876c803b 0x10c00b812f003a 0x54075805f0f72 0x31c5118582803b))) (q (q (w 0x8bc52a818d018a 0xa14003824f025e 0x67e09783ac80b7 0x71e00a82351a01) (w 0x11400788211286 0x77448380da83bb 0x17c00e879b001e 0x49c47f818c83bb)) (q (w 0x8d400b82b70e02 0x8d402d80451062 0x7744168831102a 0x5402c805f0f36) (w 0x9f202dc01d008a 0x277c15b863f0bee 0xde418c801705ae 0x1ea441882350602)))) (q (q (q (w 0x74022805b0112 0x16402f80110bf6 0x258200ec01509ee 0x1163cd84cb0162) (w 0x274c15b819f002d 0x5464f80451062 0x7422e80a90f36 0x4402c805f01d6)) (q (w 0x15842788502808b 0x18842cc864900ba 0x1a9c3b081cd04f6 0x274c61b80d513ba) (w 0xffc6548ca70a6e 0x4414285fb07d6 0x117405480590032 0x317202dc01501d6))) (q (q (w 0x2c64ee876108f6 0x103413d8bc509a5 0x274c46c80d50162 0x4400c8ca9194e) (w 0x3ac22e80a9001e 0x2c40fe81c68163 0xa140038a5505ae 0x16c06780cd103a)) (q (w 0x93c25c8ac30e66 0x4bc02c801117b6 0x3c00a805f0f36 0x16e075845d0152) (w 0x284c1f88b77059d 0x274c1e989490e66 0xbc402d8017120e 0x441808045001e)))))))) (q (q (q (q (q (q (q (w 0x2a400a84f700b2 0x17c075801d08ba 0x5600d83988023 0x6fa00ec5f70459) (w 0x57c5024045879e 0x179a02cc33b0686 0x16e2cc859b0926 0x5a02fc15d1091)) (q (w 0x8400a40b18e4e 0x3ae2c98920802b 0x242a0afc4bb09a9 0x1b3457341bf9afa) (w 0xb941368630838f 0x7f65608a9c83bb 0x5a109c0110f5d 0xf140af421584fa))) (q (q (w 0x12fc183848a82bf 0x229c45789791afe 0x253210ec615192e 0x12141b386f115ee) (w 0x8ae25d84b50c2a 0x9820edc1db1b09 0xf1c344422d8006 0x10c445084e7081e)) (q (w 0x337a11fc7ab0ff2 0xedc37d426198b2 0x21240918a33039e 0x98424b85a50f5e) (w 0x21cc17e830305f2 0x56424b87b9114e 0x12c4261868910e6 0x1fe421888a1047e)))) (q (q (q (w 0x5663d584970f72 0x2d6a11fc25f002d 0x116c055425f8562 0x165454f85ae8157) (w 0x218c005881c84c3 0x132c134833c84cf 0x301400b426d902a 0x9ee25380e904da)) (q (w 0x1fc13ec8c1002d 0x2ed4036820c858f 0x129c3be8a8701fa 0xb1c269809305e6) (w 0x9b613d826d002e 0x1a6424583ff0371 0xddc1fb837484f7 0x106405d8454858f))) (q (q (w 0xda41b586750ec6 0x9842b68d7f169e 0x18540db8595153e 0x340338065079a) (w 0x9ec1fb8d52836f 0xf340db8921190a 0x158c37141b7801a 0x19ec05d85e31aa6)) (q (w 0xda40dc86c90d8a 0x12f4228881f08a6 0x18540db8383084a 0x2ee006806700ca) (w 0x5a0dbc4a1057d 0x4fc00b427b85de 0xade15b8016827f 0x5a13fc27f002d))))) (q (q (q (q (w 0x21bc00b42a38546 0xaae15580168593 0x5a140c281002d 0xacc00b42838506) (w 0x5160a280168567 0x5a154c2a9002d 0x97400b425b84b6 0xb3e174801684bb)) (q (w 0x5a0a3c147002d 0x54400b414d829a 0xaee13482ba82a3 0x5a0a9c26902a5) (w 0xbcc00b427984f2 0xbbe4be801685d3 0x5a178c363002d 0x288400b42f39336))) (q (q (w 0xd0e3f78016867b 0x5a1a8c96b002d 0x2ebc00b4363966e 0xe0e340801686d3) (w 0x5a1c5c933002d 0x229400b43918a5a 0xe6e53480168733 0x5a1e9ccd7002d)) (q (w 0x2c9c00b437b86f6 0x10be68b801687d3 0x5a21cc8e7002d 0x231c00b443b9902) (w 0xef61de801688a7 0x5a236c8b9002d 0x311c00b4471905e 0x1246380801688fb)))) (q (q (q (w 0x5a249ca2d002d 0x284c00b44338866 0x65613481948937 0x5a040c081002d) (w 0x28cc00b449d93de 0x7c60f88016895f 0x5a264c2690df5 0x1e5400b4297852e)) (q (w 0x1366134887e89a7 0x5a26ec55b002d 0x9a443b44e38f32 0x10e021801689cb) (w 0x5a278cc39002d 0x79c00b44f38fda 0x3d607a801683cf 0x5a134c2690741))) (q (q (w 0x21400b416582ca 0x7600e8016810b 0x5a02cc059002d 0x37400b405b80b6) (w 0xd144778be4802f 0xd1620980ae81bb 0x208c1d0c0111035 0x27b40ce820e8827)) (q (w 0x221c30a856319b6 0x19640228872841f 0x1b5c1b940458c2a 0x180428844f9878a) (w 0x33c41b9451d8b4a 0x6640bf451f8316 0x5fe06f82a113e6 0x20aa0ecc00b03b1)))))) (q (q (q (q (q (w 0xa02290c413001e 0x53a167c25d059e 0x16b433d414f85b6 0x312410e45258526) (w 0x21cc4098c98843b 0x754481452d8c2a 0x75609482e5030e 0x26fa04dc00f0135)) (q (w 0x4a46ae41df83be 0x10f41d281068a67 0x144441843a5886e 0xe9c2b945378c02) (w 0x151656386988a77 0x152615b847d0109 0xb5c1708cf31069 0x155615b8d2c8a9f))) (q (q (w 0x20cc2adc0111055 0x15242f4850e8acb 0x159e093827e8a93 0x24da2b5c2e90429) (w 0x16bc102c201040a 0x8fc46e456d8446 0x15d63ab87170ae7 0x15fe0a880730d39)) (q (w 0x1c5c1f88a8b0e69 0xa0c229812702a2 0x1cd41f885748b07 0x36c22d88270492) (w 0x16262c182d702a2 0x36c22d8c11104d 0x1c5c1f887350466 0x11ec47e88348b17)))) (q (q (q (w 0xd3c04084470c8a 0x13c413f823f0b16 0x160c16b8589067a 0xe4431e80d68103) (w 0x20604087a90723 0x1ea22c1c2d70b05 0x160e16b858306d2 0x18e40c4823f0acd)) (q (w 0x23da0c4c0d700c2 0x1ff43a945678b06 0x14c440088b7106a 0x20ac11a83151062) (w 0x624093815b031a 0x18431c823f04fe 0x1fc441680d71842 0x2042c183910f52))) (q (q (w 0x159e2b385650c02 0x159c39a823310e1 0xa141c887a90b06 0xa6c0ad8d608acf) (w 0x1626119831905f2 0x8d410b88e31061 0x3c40ad818d0536 0x18431c83830162)) (q (w 0x3d410a8189024e 0x1e041c580d71842 0x1f6c2c4873504b6 0x160c1c887a90ace) (w 0x2062b286010102 0x34e46ab812f0a75 0x128442141898366 0x127c1d1421785c2))))) (q (q (q (q (w 0x10ac21480148707 0xe4603784e0802b 0x138617c830919f5 0xafa0edc1db0635) (w 0x1804250874b098a 0x56215fc7a90016 0x1d2c15f87a90996 0x14ee00a844282b3)) (q (w 0xafc3fc84490756 0x2c30088888757 0x1ea40ac82bf0ff2 0x185419641598756) (w 0x56622d8158857f 0x1eba0a6c14d0501 0xbcc27083511462 0x1dac11681590f56))) (q (q (w 0x27843d088d104b6 0xcb60ac87ab045a 0x3ac03787b1122d 0x2d0c17088fd08fe) (w 0x92c55f832d0c2a 0x8b40ac87ab1892 0x77415f43ab8f46 0x3ac1d5873f0bc2)) (q (w 0x23f455f8b4308fe 0x1854125806f05c2 0x1e8c3d8897f1892 0xcb40ac87ab045a) (w 0x776564854482b3 0x8b625a847f09ad 0x1ea2196c4a91661 0x84c3db415982b2)))) (q (q (q (w 0x79a0acc1590427 0xb6459541e78bfa 0x13861818d8c8757 0x24ba2a2c66309d5) (w 0xfd41b641d183a2 0x152c18d43f5866a 0x1e9c00182128a97 0x13444a415982b2)) (q (w 0x11ec4824213926e 0x1ca41d980be8acf 0x12c06386de817f 0x10f453182370846) (w 0xffc19a819707ea 0xece013809c832f 0x1c0a144c2890135 0x31c06e458387fe))) (q (q (w 0x5660ac87a881bb 0x157a2c4c4c50d65 0x1f922afc7f30022 0x5441a9458b892e) (w 0x1c29286c88b1b 0xae44f14525850a 0x165e0ca88568b1f 0xef42b2858f0996)) (q (w 0x1f9400885208b1f 0x48c40a458f8b1e 0x25b22cec3330676 0xa3a028c04900a2) (w 0x253c0288cab05fe 0xa1400380dd018a 0x167e1098caa80a3 0x2914215863d01b1))))))) (q (q (q (q (q (q (w 0x604028881508b6 0x110c24b822480a3 0x20c2112c4a708b6 0x198c6c086f70c16) (w 0xe9c2a786f5091a 0x177421085010ac2 0x89440a8c03087a 0x14413982d705b2)) (q (w 0x132c14280070b3a 0xef41278b350c4e 0x146416858f05ce 0x1441bf84cb0329) (w 0x104a028c3bd0b1e 0x1442b2800f0112 0x6540288432877b 0x12361de84cb06fe))) (q (q (w 0xb6455c88df0a49 0x25441b280c504d6 0x2cd423a83f901ba 0x5641278cb9045e) (w 0x2054219833b105a 0x1441738627091a 0x125c41840dd877a 0x8921fcc23504d7)) (q (w 0x2c1fc887105ae 0x1440ac828501ba 0x16c1bf4051877a 0x226c33184150ba2) (w 0x189c10f82350296 0x16e007800b0efa 0xa4416b824d0501 0x63409383010632)))) (q (q (q (w 0x1444410405b80b6 0x1cca06ec00f0732 0x13dc5ed80dd00b6 0x2c007860100a2) (w 0xd2c007826c80b7 0xb6414942258016 0x62c5b88129025a 0x1ccc11980dd031a)) (q (w 0x16c06680cf044a 0x18040288285000e 0x3c31382670016 0x1754298837e80b7) (w 0x226c3998663082a 0x87c11a82330296 0x2c02884f70c4e 0x1a9408940dd801e))) (q (q (w 0x1a403380650cea 0xc0442e831d00b6 0x132c142800701ba 0xb5c0ca836880b7) (w 0xdfc26583010632 0x376028805b02b2 0x10e401d82b3035d 0x14d40ca84dd028e)) (q (w 0x132c06e821f06fe 0x14402d81590016 0x16e07a8ba08077 0x192a044c0770111) (w 0x24da06ec64914ee 0x1252112c30712ca 0x12c584426d8c2e 0xae1ba836d0056))))) (q (q (q (q (w 0x1f62025c3010b51 0x2fc0804293964a 0x1f6400187da817f 0xdb60e784c886d3) (w 0x9b437284fb0dc5 0x31fc5ca892f1686 0x194420f82e10c2a 0x1ccc007873484db)) (q (w 0xef602887da8733 0xd3428382090549 0x103c40285d10a7e 0x16443ab855915fe) (w 0x188432d865705f2 0x227466a86130c3e 0x198c2bc878116b2 0xfe62ac87568413))) (q (q (w 0x12c410488b30fb5 0xfe457f840f0a8a 0x129c5ac86130c3e 0xaa43ed42098cc6) (w 0x129c5cb43f98102 0x10bc3ed42098412 0xa82207c20900a2 0x1a9c65c82ad02ce)) (q (w 0x193c44e8cd50f26 0x129c41487810a9e 0x56409383248867 0x15844a8850906fe) (w 0x198c3c0840f0866 0x205419d80510fb6 0x15941048829092e 0x53c54f8ada864b)))) (q (q (q (w 0x8b4370838503b6 0x53e30a81110266 0x8520d7c1af02b1 0x51c0ac41db8bea) (w 0x103e11f827e828f 0x41e006815f020d 0x31ca0afc5f10429 0x21021e2c4bf078a)) (q (w 0x1c40ac44338006 0x6ae0d5815880e3 0xfbc1ce844d1345 0x47c2b686d91362) (w 0x4b409780050cde 0x1094213824f1506 0x191c1b8411f85ba 0x1b240338033058e))) (q (q (w 0x47c45e836517da 0x109c2128b7105ba 0x5b4541800d0bb2 0x185c370411f849e) (w 0x1b9c1ad83f70bc6 0xcc1b88375140a 0x35540e2437180ce 0x178c373856305d6)) (q (w 0x314c22a83c90c2a 0xf441b8867501a2 0xd9469c86c50d92 0x93c0b68a83117a) (w 0x93c63286c4838b 0xec449b42eb825e 0x66e097819a86cb 0x265c1b8c3cf1091)))))) (q (q (q (q (q (w 0xe762ed88eb06eb 0x632181c303149d 0xc463643b18b7e 0x1cca21cc2130063) (w 0x113639a87430006 0xbcc0938309050d 0x640ac825b0716 0xa1e15480d700c2)) (q (w 0x18f405180030dd9 0x36c22d80d7050e 0x28e07a89c90552 0x96c16582f30611) (w 0xc2423e82c8850f 0xa1c40782a30072 0x35c07a89c90146 0x28e00c82a91a5a))) (q (q (w 0x96c1a1878f0101 0x1d5a151c45b0552 0x116c05187550012 0x36c15182a901b6) (w 0x35c05182a91a5a 0xf4c23840098552 0xaa406b803908fa 0x272439040a38032)) (q (w 0xaa406b80f5050e 0x17f41d442878032 0x2414387588547 0xc540c642878146) (w 0x1dc2ba815919fa 0x28c39d806100da 0x10bc02180d70222 0xd4421d84f3024e)))) (q (q (q (w 0xa1c154801904b6 0xaa41518c208147 0x422004c0090146 0xd6c1e240a38116) (w 0xc4c6a5894c850f 0xfac275841b08f6 0x1f6c00585048547 0xd0e526864c862b)) (q (w 0xafa195c0190655 0x8b458042bf957e 0x11745ff422d958e 0xcac38b800b0fe6) (w 0xe241ca838f065e 0xe541f1870f0032 0x641c783890e1e 0x99e04d82668717))) (q (q (w 0xe6a1e2c37f0a41 0x17f412f41f183e2 0xf4e2a88b1a84bf 0x245a20dc2e10939) (w 0x154457a443b8aa6 0x25604a820c88ab 0x3aa106c6510135 0xb840e140eb8b2a)) (q (w 0x3ce079809a8387 0x1223ac6150b4d 0xae40ac4005825a 0x562246c6110573) (w 0x9040ac44958a86 0x90e12181588483 0x5620a0c14102b1 0x15040ac413f827e))))) (q (q (q (q (w 0x127629f8158892f 0x56226ec53502b1 0x91c0ac44fb8a72 0x8f611e8158848f) (w 0x56211dc23b02b1 0x1d40ac407780ee 0x5160a2815880eb 0x562156c2ad02b1)) (q (w 0x59c0ac41998332 0x5a60b4815882cf 0x5620b5c16b02b1 0x50c0ac416f82de) (w 0x5260a481588287 0x5620c8c19102b1 0xacc0ac41938326 0x69e0d381588567))) (q (q (w 0x5620d2c1a502b1 0x6a40ac41ad835a 0x5f60c0817c82b3 0x55a0bdc18102f5) (w 0x6040a941578302 0x6a60c0854c82a7 0xaea03cc18100f1 0xc10e41818302)) (q (w 0xaee2d28510843b 0x141617285331205 0x111a283c1470a2d 0x144600c832f0656) (w 0x1854288847b0ced 0x20f45f645118716 0x9dc2f082530066 0x14860978a550f4a)))) (q (q (q (w 0x85612d82a90429 0x1c8410a89e10e39 0xcbc222871708b6 0xe2c288832b0032) (w 0xe2c223847b15c6 0xb141958019065e 0x641c783950712 0x3245b9802a858b)) (q (w 0x259c4b481310172 0x121419d83931606 0x117c3c5402b910e 0x1c7a05cc2b9092a) (w 0x326162880f0022 0x9dc2ef862d0a05 0x8041ce42c584ea 0x200c148829504aa))) (q (q (w 0xcbe30a8301132e 0xe7a1c4c03b0745 0x91c1a2438f8446 0x217c0088850868b) (w 0x133413086988727 0x98630a84870976 0xe5603282010701 0x3221cec2e111f1)) (q (w 0x1d403881991816 0x6c0644199855a 0x54a00dc0250042 0xf40a9402183d2) (w 0xe7e4818834804b 0xa8417c85f51401 0x11162ff816f0536 0x2d0a266c0710191))))))))) (q (q (q (q (q (q (q (q (w 0x185417088fd024a 0x25cc0ec87670ebe 0x341568445097a 0xd741c04511879a) (w 0x15a419f80bb0316 0x11d43b982fd046a 0x185417085a91686 0x14440ec87670ebe)) (q (w 0x1d3a19fc00d050a 0x340ec87670096 0x7663ae8003067e 0x112219fc2df1ad1) (w 0x3221aec4a90692 0x97e2fb842b04be 0x137427a81491369 0xe0615982828293))) (q (q (w 0xadc04285490c21 0x14460a28282810b 0x79c279825f0a1d 0xb440d641e786f6) (w 0x6ba12fc29b0542 0x9b404d42438486 0xb46008883884db 0xab43fa8a350b51)) (q (w 0xa82287c83902de 0x5bc15685ff04b6 0xe8c421850f1072 0x1d62287c2d11082) (w 0x20e42ff8785052e 0x49c348883e852f 0x13d41a785190376 0x18545a185610f22)))) (q (q (q (w 0xbe42ff82a502b6 0x143c3fa82970b52 0xb4442083a31086 0xb4421945339072) (w 0x10ac16980c28867 0x14cc0648433102e 0xbe43cb85ff09ea 0x20e43fa82970b52)) (q (w 0xb4442083a31086 0xafe64c82be85a7 0xe9c5c484339006 0x185417086331686) (w 0xc16180ca8a67 0xf44096868d0dce 0x5b41b782731b0a 0x14cc41b82d3049a))) (q (q (w 0xb842d482fd08ea 0x20ec3fa850f052e 0x21041d188430c2a 0x1fd4025429785a2) (w 0xe8c42182970fba 0xcaa169c2d11082 0x141c207847d1a06 0x13740a482b3028e)) (q (w 0xca4400414989ea 0x17c0c5432b8602 0x17e03482330576 0x13d4298840d00b9) (w 0x2ec163852c80bb 0x24f215dc6150b2a 0xaec424836f83ea 0x1cdc1968ccb0126))))) (q (q (q (q (w 0xb5c16d820b00be 0x12fc2c881490656 0x22cc4cb88130962 0x1fd440b82d30602) (w 0x1d6441c86151076 0xe8c42182970fba 0x210400182d11082 0x32640d0405f85a2)) (q (w 0x18542b785630293 0x10ea0d0c3d10e36 0xb6c4ce83290ade 0x6d630a8997036a) (w 0x265c19484751091 0xaee18086151026 0x14240b881270701 0x14b442481a106ee))) (q (q (w 0x5c625f86151026 0x21c06480991995 0x3a407381cd0106 0x1e144de810101fa) (w 0x3642548460810f 0x32404c80531996 0x14e49e80e501d2 0x3e418683bb0fed)) (q (w 0xa404f8053021a 0xe14355867f0226 0x21c23d894d0ade 0xcbc18e80cf127a) (w 0x5c40fa8595150a 0x12fc0da82bb05ae 0x265c42e84b1097a 0x20dc16983011166)))) (q (q (q (w 0xa5c3ee875900be 0x210c41d87f50c2a 0xa616888410746 0xc6442e83650d85) (w 0xbfc12781830426 0xd401988bc80a7 0x17e08f81c4806b 0x22f447c82dd0009)) (q (w 0x27e16e8b2a810f 0xaa412d841b14b9 0xb6c3ba40f98012 0x68624a8c1482e3) (w 0x6ba0d5c25f0355 0x5a402a81cd027e 0x4bc1c6811c82d3 0x1060208152823b))) (q (q (w 0x172a0b4c169034d 0x3220a1c1430afa 0x6d603881a780ea 0x666156819901bd) (w 0x209a0e2c2630369 0x74c17b425f8052 0xa5e5b3886283a7 0x1ca44c882d7017d)) (q (w 0x69c0d740bf8666 0x11c4167823d02d2 0x51c159840f093a 0x69e159808082d3) (w 0x298a0d7c0930035 0x101215dc035117e 0xf4c0e142398472 0x4fc12141c3813e)))))) (q (q (q (q (q (w 0x7cc1d784168487 0x2be03e80af07b6 0x1c15d83ff12e1 0x2f0c14141f3850a) (w 0x51c28a8517076a 0x6b2168c4f509ba 0x6b627d823d02d6 0x1bc2169c3b51785)) (q (w 0xb3a17bc2dd0c32 0x8440e68187024e 0x290414042ff82b6 0x53613d814c861b) (w 0x178a0e5cd210395 0x1f5a1b2c2570846 0x29721c0c0011a42 0xe163b982e30012))) (q (q (w 0xe362a380090639 0x12144c882ed0c69 0x18c424483d285db 0x93c0b643a38c66) (w 0x136c1f680e0875f 0x1c1c17683170e26 0x121455a867907a2 0xb7454c40e1971e)) (q (w 0x18dc11080e085db 0x1c01580e1890a 0x12143138d35050a 0x8a4171831e8057) (w 0xd1603f8344876b 0x2b21ddc2ad01ad 0x6a0d7cbc9035e 0x2f240d783db881a)))) (q (q (q (w 0x24a432741af848e 0x6d21f6c2d7062e 0x81432e440581ca 0x1014086440f860e) (w 0x10f401a8672821b 0x84c069828f0d26 0xd6035824f001a 0x1b7437384fd046d)) (q (w 0x1af435f85e304ea 0x7cc0b180bd0166 0x1ae648824f0c3a 0x164403282350a3d) (w 0x12d458e8c930766 0x13dc1af84d5032e 0x8e2059c3ff09ea 0x2f645883970caa))) (q (q (w 0x1a62069c01907f5 0xdcc23383c90406 0x28413782d905be 0x1a42008ac31156) (w 0x8cc12483971516 0x941a140a18222 0x4042f687290c0e 0x84c49140258c9a)) (q (w 0x65e63383010306 0xf4a101c0e704c9 0x33120b6c16d14aa 0x68a111c5950446) (w 0x4b422a86db068e 0x62469c8a550e16 0x6cc1288d5705ba 0x62623f84870c2a))))) (q (q (q (q (w 0x212206fc1b501bd 0x137428a41a383f6 0xfc45bb80c88367 0x8de5ae886683f7) (w 0x17b45f580410a25 0x1f62020c57916b2 0x14f402042398a36 0x1dfc41c40418cbe)) (q (w 0x102c208801a84a3 0xb7603b834484eb 0x291a1a2c2ad01b5 0x121441043478476) (w 0x121440d435f90d2 0xf94251437390b2 0x7fc648810a8767 0x126400d410b860e))) (q (q (w 0xcd422a41ff8952 0x10dc21e862f0842 0x73600c81cc860f 0x2c219ac0190d4d) (w 0x641a840b18032 0xf2600c898e86a3 0xc220f6c01903d9 0x6423843098032)) (q (w 0x38e00c80e287cb 0x45a0c7c019031d 0x6450c41178032 0x101600c87b287f7) (w 0x4f220bc019150d 0x6410d413d8032 0x106e00c87408437 0x6c21a6c0190699)))) (q (q (q (w 0x6400b41b18032 0x108600c89d4802f 0xbfa0b4c01902d1 0x2ddc40740198032) (w 0x11dc0e642ff87e2 0x2ba1f8c347066a 0xfc419a82410282 0x1f82057c07b068e)) (q (w 0x4442a41418022 0xfc6008875c8483 0x1f841ecc3d910b1 0x10de07381cc8847) (w 0x1464303803d0991 0xf638a84e5069e 0x26fa0d9c4f50365 0x23421b41e183c2))) (q (q (w 0xd5c586880f04ca 0x2362cc840d0126 0x185447e81250c61 0x64e0c980d6824b) (w 0x10de48883e11595 0x105a21ec1b501ad 0x1ac438a445591ae 0x27441ea83d71a7e)) (q (w 0x2bc11d816b015a 0x2be20b809100ee 0x17d466a850b1189 0x22422381090bd6) (w 0x164421580e50186 0x60432e82ff01ae 0x12ac20b8091015e 0x252442b87650e86))))))) (q (q (q (q (q (q (w 0x1f9418082850972 0x19b4433883310d6 0x49c49740af8996 0x111c1aa849d02b2) (w 0x6bc108807b0852 0xb7403b8455068e 0x2b0c3a18247082e 0x1f9425580af0972)) (q (w 0x20cc265876510d6 0x6d40d786f88187 0x30c16b89bd0416 0x1f9425580af0972) (w 0x30e419876510d6 0x2240de81530269 0x35c255841716ee 0x30c0c088570df2))) (q (q (w 0xa1441984b90eca 0x2784057886b0fca 0xab422240899066 0x20cc42b84b9015f) (w 0x11cc5a484c68187 0x24420285b50212 0xfec3a1843702ea 0x8dc0f781110612)) (q (w 0x19b425c84ab01a6 0x20cc3b288570bfe 0x8d41c641598996 0xbf4496869882d7) (w 0x229c684859502d6 0x5ae1ff861512ba 0x5ac43581590fc9 0x203443380c3079a)))) (q (q (q (w 0x2243f484b910be 0x7140d540c39066 0x17fc27d816f0542 0x272c21e4159855a) (w 0x5e469f4175855a 0x10dc585845082f3 0x1cc44b41ab86b2 0x716255813c80e7)) (q (w 0x2365e4808d0fe5 0x9142648b1303fd 0x21ac43982f9011a 0x32403d84ff038a) (w 0x30c4e5807302f2 0x2243f481ab0e86 0x132c25c87651586 0x46404d408d9066))) (q (q (w 0x23604688331046 0x105a08cc30b0aad 0x23442b41c58956 0x1d9409e86f8811b) (w 0x30c04487e90972 0x21ac3f284ab1066 0x22642b808d05c2 0x7e2046c09113ad)) (q (w 0x354c0dc85690dc2 0x8d41ff84b3096e 0x1dc0d740c385c2 0x13bc3c38b40835f) (w 0x43406c41b9812e 0x7e61368822821b 0x139a11bc45b04d1 0xfc30184ff170a))))) (q (q (q (q (w 0x48c250845b0156 0x211c23c81b48157 0x224420823b88b6 0x7b607481ec848f) (w 0x217c406824703f1 0xd120fcc7e91066 0xeec0fc424788b6 0x23a40b7885685ff)) (q (w 0xab417f81b51392 0x208a0fcc76503f2 0x217c406826d17ea 0x1fa404488411066) (w 0x1fca17fc1f90302 0x199a0f6c60303da 0x116c41981b90b2e 0x22442081230942))) (q (q (w 0x147a0dcc8230eca 0x215c2ff84f5181e 0xd1611a80690806 0x13ac08281e10991) (w 0x1044342807f1662 0xd143a1858903da 0xbfc3338b89109a 0x7e4433809b001e)) (q (w 0x22442088330372 0x1d94419809b0ace 0x6c422141b98372 0x28fa0f0c45b08f2) (w 0x1014039807d048a 0xd5c20241ed8d62 0x1a3c3b286030126 0x106c0804245894a)))) (q (q (q (w 0x15f42e7829903c6 0xbfc2ff853104b2 0x2244208409070e 0x38c42b81b90b32) (w 0x6e429884f51106 0x1ad2071c2ff10ae 0xbe40878acb12de 0x213429880e30632)) (q (w 0x1a442b82e11a02 0x21ac3a187650466 0x21040fc81b90b16 0x229a071c2ff0112) (w 0x14c427a81550b22 0x12c42628d01109a 0x8cc03488570bfe 0x162c43587430eca))) (q (q (w 0x22442081f90372 0x30b4071406985fe 0x162c43582e100d2 0x1a604488410372) (w 0x1a14264810506ad 0x1d940f6860300fe 0x1a420a858b05fe 0x9140dc80891082)) (q (w 0x21040dc8069082a 0x2162034c2ff0112 0x15dc1c7407f8022 0x11744ca80de8113) (w 0x37e00888590572 0x16e439d83dd0fc1 0x117446689950362 0x1fc12f80690022)))))) (q (q (q (q (q (w 0xf1441240e380d2 0x156c04d801101c6 0x1a4008885500d2 0x123424b805081c7) (w 0x41611c845f0cc2 0x38c26582510391 0x36a071c0690022 0x1a2087c45d0572)) (q (w 0x43c03441b988ba 0x30ac06187e08393 0x89a061c011001a 0x1f841be8d5305f6) (w 0xf040618d090b72 0xee41ff835d0036 0x2e240068011108a 0x38c2b281b916ce))) (q (q (w 0x90412f81c900d2 0xae45fa40c380d2 0x54a0dcc0c300d2 0x1e1c30285150b9a) (w 0x17cc1dc89c51706 0x211422c84a10886 0x189c0918bf509ca 0x6e40088b890942)) (q (w 0x30e061806901c6 0x30e061824100d1 0x30c31383731209 0x97c07180690022) (w 0x9b461587e081c7 0x30c428881b08be 0x34034801101c6 0xbd402040c38aca)))) (q (q (q (w 0x1a432f84ab135a 0x206a020c0c30af2 0x38e0348011021e 0x224c2248d051679) (w 0x197c02084ab01b2 0x1a422e80e30186 0x10461584228083 0x1a422e80e30022)) (q (w 0xf62020c0690742 0x26a071c0690022 0x43e2b28041139e 0x1a408780b904bd) (w 0x3c07140b98186 0x3e02080b90aca 0xac4308855d16c5 0x30c33280110fc2))) (q (q (w 0x10404d82e10172 0x1a422f800f0aca 0x5fa007c10f04be 0x17f4008804196de) (w 0x81408540698562 0x84c6be40b9849e 0x38e23488088187 0x42e2c984bb0cad)) (q (w 0xb8447e84cf02d5 0x42e30a810b001a 0x14ba087c37f10b1 0x22434c415388fe) (w 0x5ae1b386e48113 0xc0c05c80e3081d 0x11ac56940e3950a 0x2afc35b88f9016a))))) (q (q (q (q (w 0x35f40b182d90582 0xc0419f821301c6 0xbaa05ac24f1216 0xebc45e809f023e) (w 0x30d420c40e398ce 0x4b43158427019a 0x93c481892f0ad2 0x9bc02f411f8c2a)) (q (w 0x296408f405f801a 0x341e680e300be 0x38e0b783e680bf 0x47e17285711205) (w 0x185454f89850315 0x154c624883a825b 0x5fe68180c882c7 0xa3a0dcc3150fd5))) (q (q (w 0x7445ee41c98602 0x10e414841d185be 0x78e12783051a72 0x24bc10981c90061) (w 0xb841808bdb073a 0x1a1c09686788393 0xcc5f680cb00ca 0x9c413b87a504a6)) (q (w 0xbb2065c12f1a72 0xe9c15f412d8312 0x240c47e847505fa 0x167c49b41899002) (w 0xc04061894e83db 0x7e6133882c8187 0x29ac07582611299 0x11ba102c8af10e6)))) (q (q (q (w 0x5cc0e14227890e 0x70e3cb80c882e7 0x20d2122c4b31a11 0x12a128c25f064a) (w 0x12c3ed4261801a 0x20c40ac882a84db 0x20c4128800d04da 0x7ac0f281a484db)) (q (w 0x17c4131864d036a 0xab443282a105ea 0x129c3ab816f0bfe 0x97c414811b106a) (w 0x97c08d8835077a 0x696136882b1052 0x2d6416800d0169 0xbe4156816f0535))) (q (q (w 0x3402585a90fb6 0xa2c5fe404b9056 0x137415685ff02de 0x2d43ed41b589ea) (w 0x9b42d2882b036a 0x47c0c440b5834a 0x3417081590fbe 0x3c05a800b052e)) (q (w 0x79612387ea834b 0x2d40058029034a 0x91c3f341a5801e 0x69605a8029034a) (w 0x694410815906d1 0x69600780b50006 0x24f407e81030219 0x103c16b82170962)))))))) (q (q (q (q (q (q (w 0x1d9c09b81f500a6 0xc04130884f04ce 0x3c0058285001a 0x69405a802908b6) (w 0x40e0ca80a880a7 0x14c05a810d84c2 0x91c4a94053834a 0x2d401482e11206)) (q (w 0xa400581e50b4a 0x13b20d2c00f016a 0x324427083eb0962 0x213c1338137129e) (w 0x199c0d2830104c2 0x2c2d2800d0c02 0x2d4014845b001e 0x46c081413780a6))) (q (q (w 0x14c09b8819016a 0x14e00780b50006 0x6ec14e83490a75 0xbe45a1874f0ac2) (w 0xb8447e85a908f6 0x116c00681b90c2a 0x13640914103801e 0x84c42e86c3042e)) (q (w 0x40c1278301046e 0x34300814302b2 0x2d400584f70052 0x1efa081c00f00a6) (w 0x11ec2b080970f0e 0xb8447e890303b2 0x199c22d81b90fce 0x25e00786010016)))) (q (q (q (w 0x1843a283331411 0x1c8c06c82690f9a 0x6d404b826110d2 0x13d426e86010206) (w 0x116c029800f0016 0x6d204bc0b50052 0x434007836902b2 0x14e05a8053012e)) (q (w 0x3c029823b05a9 0x1d5a029c0b50052 0x145204bc7db02ea 0x158406b85290322) (w 0x240c2c880770356 0x2b0c1708c490e5a 0x12e4071874f0372 0x14c26584f509ba))) (q (q (w 0x62205ac00f012e 0x6e4170811f0236 0x2d425c80af0fbe 0x2c0298297001a) (w 0x9ca04bc00f012e 0x1cd2018c2710062 0x20d44b980b5838a 0x80418e865d0222)) (q (w 0xb6406181f503ee 0x242c109882d0062 0x10c4029889503a2 0x16a404b8301049e) (w 0x38e04b8301001a 0x269427d81f310d1 0x12e400980cd019e 0x38c0058bdb13c2))))) (q (q (q (q (w 0x25c00780530602 0x93c0678030812f 0x14c4f0804a81c7 0x89426088288207) (w 0xeac09380c3026a 0x84c40a8023075a 0x7e418081d10026 0x14c27d81030152)) (q (w 0x7b2011c00f012e 0x12e442e82bb09c2 0x3c029800d0296 0x2e434c40c38602) (w 0xffc20e806b0906 0x30c40a8831006a 0x2f6c485821314d6 0x2a40fc830103a2))) (q (q (w 0x93c00680230206 0x8e007809700a6 0x8c05789cf0fb1 0x12c02984b9012e) (w 0x17d40cc8bfc8097 0x21940ac82a1037a 0xab40b785ff0696 0x118402580a90372)) (q (w 0x14c26580230c02 0x21d2011c00f012e 0x12e25c80a7158a 0x8c3f081750eb9) (w 0xe9c247406b93c2 0x240c47e88730aa2 0x25e18082e1001a 0x8c087806b00a5)))) (q (q (q (w 0x1ae011882b001e 0xc5ed82e101c5 0x29e007806b06d2 0x8c053810f001d) (w 0x206c0258670814f 0x29c142806b0046 0x8e011882b00a6 0x3c3ab800b0ecd)) (q (w 0x332419b88488097 0x26f431c4053906a 0x3c00584ab0e6a 0x14c15d80d080d7) (w 0x1b14030806b106a 0xc416b82d901ae 0x2f6c180871902c2 0x3463381d1129e))) (q (q (w 0x93c0fc84310046 0x6e40c0804b001e 0xc600780230c02 0xc4029cbf504bd) (w 0x3c01186010302 0xc44f081c88063 0x13c4698226814f 0x94c44789130e7e)) (q (w 0x11fc075816d0bc2 0x23f4481806f05fa 0x185467e8c490972 0xb84011800d0496) (w 0x2be2908022809f 0x2d9c053804f0fb5 0x18040c080530062 0x27a018c00f0046)))))) (q (q (q (q (q (w 0x1b5c07d405383c6 0x2b5c14682af08ae 0x314c36280870cea 0x33f425c816300a6) (w 0x132c1d7800d18ce 0x14e011824f1506 0xeb41e281270269 0xb9a043c0a9102a)) (q (w 0x20544188087033e 0x2a400783690046 0xf2c48940878062 0x364c32e887d1092) (w 0x21c25c81d10602 0x97c1b4802318ce 0x724043c00f0062 0x27e007803106d2))) (q (q (w 0x21c04f800300a5 0x3c018836904be 0x21e128883080a7 0x132c05483c5032a) (w 0xda204fc03100a6 0x27c00780310392 0x29c0018096814f 0x14c265809f06d2)) (q (w 0x222029c00f0062 0x107401a82d90906 0xc041bc818314d6 0xda4011800d03a2) (w 0x2054416825f00a6 0x2e5201ac00f0062 0x25343738569020e 0x121417b820f07a2)))) (q (q (q (w 0x319c01a83af0c2a 0x8c006882d102a 0xc412f805306d2 0x348445e4035801e) (w 0x314c0028235032e 0x207463384b91b26 0x3412f80350006 0x3c01883690046)) (q (w 0xfcc044400580a6 0x184c30d8b2307fa 0x1aec37383650226 0x1aa401388bd15ca) (w 0x1b2c3b884a70d8a 0x5840c1831d05b2 0x253c18082350152 0x20b440a81c903a2))) (q (q (w 0x319c2658053001a 0x8c0188369000a 0xe240544035801e 0x207402f800f0996) (w 0x1426580350006 0x8c018836900a6 0x1ac0564005801e 0x2642e285c70e6a)) (q (w 0x2e0c5f5838b16a2 0xd0c2f6803f0666 0x26b44368c450202 0x20d425585790046) (w 0x462018c0051396 0xcd412487350c72 0xd612f802305ae 0xc461d803f0041))))) (q (q (q (q (w 0x272c01a886d0202 0x8c00284ab0096 0x97c40a88350af2 0x2d403581188043) (w 0x272c01a8a8b0e6a 0x8c41a80050096 0x8c01082e7025e 0x20c440a8835001e)) (q (w 0xc62b080d28043 0x354c336810f0096 0x8c2d280050c02 0x97c1ff84ab001e) (w 0x8640a8021106a 0x4bc185811705cd 0x3c011818d0096 0x18402a82a5000a))) (q (q (w 0x17a42fb80c9108e 0x11e446688911782 0x127c22d80050246 0x8c11a8815106a) (w 0x8601084cb010e 0x97c011800d0141 0x14e0128022807f 0x23202fc5790862)) (q (w 0xbd419a80350612 0x39431c80d8806b 0x10341ab830904ca 0x17c25683e30126) (w 0xe642308035188a 0x20b4300834b007e 0xd62bc800f0862 0x17e23d813d0789)))) (q (q (q (w 0xd2c1cc82e707be 0x20b4002803f006a 0x84218800f0046 0x11ec0694035906a) (w 0xf142b085ff0166 0x20c400683ff1aa6 0x8c1a586010cda 0x20b401a825f001e)) (q (w 0x1441a80210862 0xfc08e82e6807f 0x8c41a86010cda 0xd601a800f0042) (w 0xfe007851d0045 0xb52035c4c307c5 0x1012044c00f0862 0x942c3858500d6))) (q (w 0x1012012c4a70046 0x102c049835303be 0x13d40128387098a 0x14253899f0112) (w 0x258862 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,1490997),(3,1491011),(4,12281348129),(5,139102516093015),(6,67),(7,983093),(8,2040039),(9,8560329635047307460663),(10,117112150016204),(11,120957957144628),(12,7047430947105667416105),(13,14631420108),(14,8744788131264694026292),(15,1026908135946821732),(16,68175492972597),(17,434216),(18,626466879183456953939358556213),(19,14647097636781151133702),(20,15033172055),(21,309518863323345464849712160809),(23,37936372719621),(24,77380587548290036698177645),(26,123153624514613),(27,262468980880201815603684622340),(29,1139534408903745591),(30,5111761500558420021534521681821749),(31,125901665116177),(32,5050929128237009810362858623877279),(33,16912449588),(34,309517049897745089800708833342),(37,117108592574517),(39,4612163453320042037301),(40,139103523577911),(41,76473265985273361384046645),(44,6788964831207721967668),(45,1013430876733104180),(46,42540285934638844789093680070411075729),(47,76473450376132560292028509),(52,9187528006180072210591),(55,563017030140936269),(56,9195020328),(57,1116972981668618360),(58,9195003944),(59,9731907624),(60,648593671881523241),(63,16913473660),(64,125906430115892),(66,1153058408301764660),(67,68177237901398),(71,9076653868811560231047),(74,68009715093584563504480391),(77,8322211925),(78,3911124121526621863942),(81,855771350710755463),(82,72543961608327426376499300),(84,16913170556),(85,74962293160177561653780600),(87,454911396757864501),(88,12685000756),(91,14832607357),(93,37783101218977171030482953),(94,62128916865041),(95,76170591731938091172896853),(96,14228807835),(100,9798992004),(101,309517050082185494644845281321),(104,14647106643980540108804),(110,77380587633869427754631340),(111,136903492861992),(112,309518863655454435262853423145),(118,32038821863774984626946052),(119,62129789599785),(121,53332153114656),(122,14161469492),(123,1126023616599310495),(124,824227458869264425),(127,120960507748540),(130,9335174021313534263336),(133,453123837479753733323520024609),(135,15436054649),(138,37480869804611960046108720),(140,72846045597381379402899592),(143,68726255165485),(144,68726725288027),(145,15101239492),(146,309517049897745088701331423292),(150,309518863323340967297868537897),(153,563003284902903825),(154,1139543212379906212),(156,10773132750418941878276),(157,563005484463202345),(159,95118829191208),(160,16711598134),(162,90718635196456),(163,125905154768936),(164,498193658171081975671772407441691391672364),(165,1139542655241158743),(166,125906028175412),(167,4612163453319438155793),(168,125905155432500),(169,563012082338586711),(170,9076870068535266394318),(171,1026915284114505769),(175,138001327259700),(177,123153691795543),(178,1085494519158644788),(179,100617059360808),(180,132506519502888),(181,119688268305297759443402818),(182,20771459333908819869865572055300554793),(183,127005875298344),(184,309517049897614463419134779408),(185,37783064384031420385181716),(188,69822771817644176536830087),(189,819750800901324841),(190,1035927981531652137),(191,74357719601440902301761668),(194,53332153065504),(196,37783064411059066335887404),(199,72846340961463739788607647),(201,101166278287400),(202,1139537705760907317),(205,563009333827641385),(206,67077793480751),(208,9335174032860353331240),(209,4132570614954423885868),(211,125899853168680),(212,1117024664621449257),(213,1008915728609034327),(214,8892371076208741384232),(215,1085487367635214376),(216,118761416966289),(217,1062976521021718568),(219,76171477234214174390395087),(220,100063880618038),(221,1085497268072390852),(223,262460819782252083782787334150),(225,8523251546600273756292),(227,2150183033198864486649485104529412),(229,414377898183827461),(230,12483674284),(233,62127776178221),(234,562979093499682854),(237,124807187726388),(238,20771662150583564118296223044008771616),(240,123709823819921),(243,9187509991783576035380),(247,15906603181),(248,9335174029560946270260),(253,12349227153),(254,20771479608898339994623588610886451244),(255,14832804046),(257,113812205691039),(258,309519165886895811077291327532),(259,1080932088410931287),(260,1139543212245655638),(261,120410818969759),(262,47834460708919),(266,12617965620),(268,7969952775289411379241),(269,70126220924321225518915721),(270,309521583996848026154640621623),(273,62128916914217),(277,2535578531065482733678795216699458),(278,20771662150583564265870175633685184544),(279,454910295165706260),(280,936836143399403655),(284,136903425425462),(285,15101239336),(286,132503030849576),(287,12013690932),(288,16712073328),(289,72846340749789057327202344),(290,563003285842878544),(293,68725987008559),(296,132499473432662),(300,9076883578784258318534),(301,12282388532),(302,12550823988),(303,1835104),(307,68177841971287),(309,1139534415077965910),(314,123709689569425),(316,103916265316404),(317,12684992564),(318,139103321554996),(319,101167016476724),(320,103366039732276),(321,103366442385460),(323,990909024399188047),(324,53332153114679),(329,9298113876332685008950),(331,16912310325),(333,104465954168998),(337,77379554490037280816373793),(339,138555176222816),(340,12416639028),(341,136901614297140),(342,12416639016),(345,12415565864),(346,32040039493021579400593414),(347,16711622708),(348,16711622696),(350,33539064520726),(353,549493036447866899),(354,4612140933120600080404),(355,563017031214538760),(356,1107989974287310900),(357,855785096552194183),(358,423386199232225349),(359,12550701108),(360,76171182113334438943686696),(361,1135039063399112893),(362,15436775545),(366,132504909652008),(371,139103522725988),(372,16980090932),(375,846777897297674292),(376,1121531562716569652),(377,101167016550452),(387,20771662165439751357913012604575776788),(388,105015642783903),(390,990895284060987444),(394,139100435718198),(400,1112493574183149727),(401,563017030409297997),(402,139104395993174),(403,32039670540121858879045636),(404,68727060529207),(405,563008231967260727),(406,117111747215505),(407,563011532850913302),(408,68726255362056),(410,16980091054),(411,53332153065480),(414,124806919127092),(416,1134987380178100348),(421,16980279454),(422,132503634845841),(424,101167016558644),(427,1085481871016599694),(431,9298239993615932465245),(433,8412548518521824772136),(436,116560447348790),(438,1135028061772095533),(439,999899183505850415),(440,4132570624300272697388),(442,36876369996792554896867372),(443,68727664648261),(445,125906363392052),(448,2150098844208105600424019988127749),(449,1139532216054784096),(450,824227458869207081),(452,1139477232621379639),(456,309521885637935053062493716541),(457,983147),(458,274854727395639739822928879625),(459,53330475032593),(460,139102449172496),(461,140754468642868),(463,138545713561660),(464,16711843924),(465,2535603291679657116643798167175212),(466,18112881605794428115308804302784790548),(468,135252279746612),(472,10846928736112460767268),(473,1004416528169443464),(474,68722496970784),(476,14698610901),(479,9334710100518767632471),(481,16711876660),(483,15101288661),(484,1139540462862188716),(486,7584014415),(488,1842030525603495980),(489,33853944789819433645621292),(493,1085487370991141009),(495,454914145603985449),(497,1139530566720929996),(498,101166748041268),(499,8560329682331609342039),(500,6788964824610383765556),(502,77380587498691610012000289),(504,2039966),(506,53332018831430),(508,125899853185076),(514,999899734134218897),(515,1819522976518586421),(521,14228062292),(523,1139531663682035857),(524,302087596051906424127971934258),(526,62128917176382),(528,990910679572594820),(534,55529297059881),(535,16980041780),(537,170161456459304730276561241101089445986350),(539,123158658531487),(541,33854018531760832929873966),(544,7382425622),(546,8523224524996871905320),(550,136353670103056),(553,103366442246196),(562,309517049860838085356178350126),(566,135802304004148),(570,8389099567),(572,123709555384467),(574,135802035404852),(581,170159960956082823346942273597896275738670),(584,139100570288180),(585,139102516609076),(586,136905372803112),(587,136904835899432),(589,139100570148916),(599,127006345191476),(614,80273543823400),(617,8707894651364148551732),(620,9298149913381074763829),(622,128108608659496),(624,7584071727),(625,15503646772),(632,116010826104884),(633,12282265652),(636,8389255176),(637,132506789404712),(639,120410818732172),(642,562979093499682824),(648,846777893941313576),(657,1108009767375691931),(658,2150079035656135283372299070357508),(660,1071984270166769830),(661,68727060684848),(667,8855468546221477797905),(675,563012079989465129),(677,4161118240),(682,16711950388),(685,2039894),(687,119860593524856),(690,983126),(693,139100570402868),(697,117108659871796),(699,307042076661112988414421516332),(703,1031441422388076596),(705,37480869849646856606982210),(708,9445746396615620681873),(709,1139547061341659256),(710,8449563661043385016372),(733,1085494519158907076),(737,633901471333153050184327233708),(741,1085497268072390820),(771,1031448574247338157),(796,80274080735318),(800,16107003945),(828,1751958533056086060),(829,1823994134176776196),(833,990910679572848773),(839,1117016417478754424),(847,3726679202636424126496),(852,3318049),(856,122060555935891),(860,3252519),(866,1783483730447679532),(867,136350045757525),(868,1819512527466643500),(873,37480611392548597437677612),(880,14942340130748496445506),(881,26643038307),(894,9187564042126735638712),(904,67706856449384599109304455),(907,80273342496854),(908,53330005270545),(913,1031448024223228109),(916,14228693133),(932,3154452512),(953,563012079385419817),(957,8523224525002509770911),(963,1153045214430691535),(978,454900949786730537),(991,71335183677961896652873934),(1010,139104865648760),(1022,9335137995816192155860),(1023,139103523471460),(1024,4612190479864199364668),(1025,68727664844845),(1033,68727664525357),(1059,15101239432),(1060,4132570614954423861292),(1069,1040432681274720422),(1072,68727060865041),(1074,1040432681274671263),(1078,1139548160517644476),(1081,8389378110),(1084,118754034491472),(1086,6308913214),(1088,108313439240333),(1090,125358352932996),(1091,68726255427661),(1093,6308683798),(1096,138003475005653),(1103,114358941237381),(1105,1085494519158833261),(1108,72846562295392469364818062),(1111,8389509182),(1113,8188051511),(1114,8389378103),(1115,1130531065322324030),(1117,25994340339658275512434692),(1121,12818186272),(1125,101710597357608),(1126,139102718173394),(1128,101708449873960),(1133,16712130614),(1138,139103656943703),(1150,8389361724),(1153,8389492796),(1155,1121512867863625780),(1156,136901613240372),(1157,3691397158),(1164,70126147164355522254413862),(1168,309519165997544756919495245870),(1171,999895335752163470),(1173,130304812490874),(1182,999899184512622734),(1187,454892702644117542),(1190,8389492828),(1193,8855464076159572877366),(1211,549500733499228204),(1212,7382458423),(1227,8188182583),(1228,508962286787174438),(1230,8389492795),(1231,120958896709765),(1234,51681207705638),(1236,9076838540037728886919),(1246,120958896824467),(1251,115460667596947),(1252,115461003141267),(1253,117110270582931),(1255,68725986992181),(1262,8892267488468435869832),(1264,68725987008567),(1265,1139547610023633080),(1277,2292162378722577750530310229311524),(1278,999912929481711761),(1282,563012082606833700),(1285,62126970707985),(1299,43985028849681),(1300,1002757728983297929059017834500),(1307,131951059410985),(1314,1139534415280120018),(1319,67077793103919),(1322,454896551270432809),(1326,62126433837088),(1333,6510305342),(1338,53332421550112),(1349,2751758353),(1352,68727060865084),(1354,125358017388685),(1355,1026941675615436988),(1358,68727060865116),(1366,7181475876),(1372,55531578957860),(1375,770107),(1376,2535563671855448907461402672087084),(1377,6510329873),(1380,8389091360),(1384,108312969494662),(1396,67076719501374),(1409,68726255476821),(1410,1076487318427582623),(1415,1026939476592181380),(1425,76473782453516195873660961),(1432,120960037912721),(1438,130307430326404),(1442,262470492037476332793527459884),(1446,8781695141206715318409),(1447,563012083211083824),(1451,1139534415280120004),(1460,120960977641668),(1473,1031444175731146949),(1488,123709823819986),(1491,7248584771),(1511,563017031214538822),(1518,4026982448),(1526,378313914779222020),(1530,15101239480),(1537,55531042127892),(1539,136904768684215),(1540,91812442480648),(1556,74961518311344329976963192),(1561,828762948495523999),(1562,6107619350),(1572,68726859505751),(1573,14905446623357811671084),(1585,121502813560914),(1592,33539064520742),(1602,7584178217),(1606,1139548160517742780),(1610,68727664771117),(1612,262472003526792244406432153644),(1613,124809335447748),(1620,1121528263174127700),(1636,60479649800254),(1645,67077793480783),(1650,234199826416320516),(1659,62128917282903),(1662,68725987008574),(1664,454892702644117512),(1665,9076870068535266394247),(1680,26391030702085),(1682,123709555384530),(1684,14496702597),(1685,14496702599),(1686,16711950520),(1691,62126568210473),(1692,68723436593188),(1695,7305658338148032249991),(1696,55528357437448),(1697,454917444138770437),(1705,62129655382057),(1717,68727060545581),(1732,319784162389303300),(1737,6308716599)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695792 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3c444f82310191 0x130c084827501ca 0xcd418484050122 0xfc1cc802505ea) (w 0x132c04380050696 0xd441a80210862 0xb7c27086c4804b 0x8bc3d28115004e)) (q (w 0x634024833b07be 0xb9c0978999085a 0x20d4416800d004a 0x8c0078021046a) (w 0x8601a84cb010e 0x94c690806517d9 0xf4c0b682290a0a 0x240c096848702e6))) (q (q (w 0x8c006847511fa 0x8421884f705c2 0x66c2b880ca804b 0x8c21880251052) (w 0x9601082e1105a 0x8401289cf1029 0x42c52e402584be 0x20b4002802305c2)) (q (w 0x96012825f0042 0x70415284c5061d 0x136402a84e7037a 0x1c5c0d888470812) (w 0x11e42f485f7002a 0x48c391834f0886 0x8a013c45b0942 0x199c3c340358432)))) (q (q (q (w 0x1c8c0138443002a 0x128422d80351052 0x84313800f0c02 0xec200ac005004a) (w 0x31c024867b0d7a 0x8a428281d5018a 0xa141d181730252 0x11417e86150276)) (q (w 0x23f4240848908ea 0x8c006881505c2 0x14265882d0042 0x2482013c015004a) (w 0xbf401382350a56 0x12042448475008a 0x5440a839f11fa 0x3401284cb05c2))) (q (q (w 0x84313882d0046 0xc2410181cc802b 0x86049840d06ae 0x96105832d0035) (w 0x1ec18480a30191 0x272c07484ff00fa 0x101464d8606804f 0x7fc01384c71706)) (q (w 0x1d141a081190042 0x12e40258ac31396 0x54005825f000a 0x4bc5454027801e) (w 0x46401040358046 0x12c4e580250682 0xd43a280af05ae 0xc0028027109e))))) (q (q (q (q (w 0x8600780150016 0x4bc42785cb021d 0x13640f78a8b024e 0x2c43480230e8a) (w 0x48c250800f002a 0x21a401084a103c2 0x8600780150016 0x97c01180bd0e89)) (q (w 0x13d40bc803c804f 0x33dc0d5810f08f6 0x272c1a085a50972 0x9c002825f0096) (w 0x9e00780150016 0x43c4cc815b07cd 0x97c013884f0352 0x5400580050c02))) (q (q (w 0x9e01185a5001e 0x48c1998a0b0045 0xf625081e0806b 0x8401380350e8a) (w 0x8600780150016 0x14142804f04bd 0x540058297004f 0x1cea01ac021001e)) (q (w 0xc641198a3704b2 0x15c02a82a505f2 0xf42f485f7108e 0xd3c5c184430192) (w 0x48c25084790772 0x841708023000a 0x62201ec03508b6 0xa5c00684d9039e)))) (q (q (q (w 0x128409182e10016 0xd4010800f002a 0xf4c00f836c807f 0x11d455f875b074e) (w 0x139c258890311fa 0x212c250803f082a 0x864170800b007a 0x3c00a803508b6)) (q (w 0x211a00fc0210046 0x3242f485f7011e 0x116c1a784790886 0x282a01ec4a10246) (w 0x8c00f81230666 0x34a4052403f806a 0xfc39c875b1a56 0x116c10c8005007a))) (q (q (w 0x151c17c85a5006a 0x7e0118021003e 0xefa010c57900a6 0x464084806d01ca) (w 0xbd419a83090122 0xd6002800f002a 0xd401087fd1035 0x118456183991a52)) (q (w 0xd2c25c88210c02 0xc00f882504be 0x17a010c00f002a 0x332201ac005003e) (w 0xc4c6808947072a 0xb7c01a84d7062e 0x206456180af0732 0x12e455f834b0042)))))) (q (q (q (q (q (w 0x8c002828504be 0x7c4108825103a 0x8600780150006 0x209401ac19505a9) (w 0x3c00a8003003e 0xd2010c0210996 0xc46a940358996 0x206c67b83ff08f6)) (q (w 0x97c1a586010cda 0x209401085a50046 0x3c00a8003003e 0x7c4128035000a) (w 0x8600780150006 0xc00f881d004d 0x9e010800f002a 0x73c0ea815b031d))) (q (q (w 0x3416a81890a62 0x843aa82e1103a 0x7c41080050046 0xc600780150006) (w 0xcc2f082531451 0x29541628d390d92 0x34097811f0f4a 0xb843198475103a)) (q (w 0x54001801f0c2a 0xce010800f0046 0x19ec15280631811 0x1b8c2f182c3049a) (w 0x44c2ff86c5084a 0xb5417c82fd024a 0x297429583810d52 0x8d420387730a8e)))) (q (q (q (w 0x132c01988190062 0x18541708475004e 0x8c002800d0042 0x54001801f103a) (w 0x12ac10d4005801e 0x8444fe400f81b2 0x22cc3df81cd0962 0x184c30f8621116e)) (q (w 0x9e4007843f0c9a 0x13d40b281350376 0x1d5c39a810f0a62 0x9440dc83010e32) (w 0x69c04082a90af2 0x3e00280430016 0x56265866d0735 0xba4436401f800a))) (q (q (w 0x180400f4021800a 0x84174801c803f 0x2244224801d800a 0x97c1c18ba108b6) (w 0x14021800f003e 0x166c6818ad0801f 0xba41e489bd0bca 0x6ec00280210956)) (q (w 0x14c427a8165026a 0x142bc88570eca 0x197c22e8084803f 0x1400a801f000a) (w 0x1422e81e6802b 0x5422e83c2803f 0x224400e4015800a 0x116c24f8b57148a))))) (q (q (q (q (w 0x10c007801504be 0x17dc140400f800a 0x5600282e9119a 0x7625588910041) (w 0x69a011c0050735 0x140b44027800a 0xce4f0800e8063 0x8ec12f4035804e)) (q (w 0x24c1b74035806a 0xb5c16d80251092 0xa1400385a51002 0xf618086151026) (w 0x20c410282db1a6d 0x12ec39a8813007a 0x21cc1cb87570962 0x1c180882d115e))) (q (q (w 0x3c01a8615050a 0x21cc25881b6807f 0x116c1e387230036 0x3c3138301104e) (w 0x142b9403f807e 0x14a400c83208093 0xecc1b0821f069a 0x5940128b0500ba)) (q (w 0xa0200cc0050a62 0x242c0c3824d024e 0xb6c0d1884902ba 0x154c400881305ae) (w 0x18541428007115e 0x1694025c0050602 0x1c8c1e3801b0782 0x16c2027c00f08b6)))) (q (q (q (w 0x2f7415182db1242 0x12f42ca8235063a 0x21cc457804b0962 0x1c313804f0cce) (w 0xf1c00d83c1050a 0xcc014845b0e46 0xd401f8301001e 0xd6143843a8053)) (q (w 0x954148844b0831 0x185414280070916 0xaf405d403f897a 0x2f3c1638903089e) (w 0x1854439803f0ad2 0x1c10e8595079a 0xb4c28b403f850a 0x3c31384dd0366))) (q (q (w 0x312a027c005028e 0x14e14a829102ba 0x1d2456483751169 0x2d1402940558c2a) (w 0xce414280070dc2 0x10ea029cc3501da 0x135c0c2824b08fe 0x185425c8c4900de)) (q (w 0xc402787e080af 0x23442798283067a 0xfe2027c005028e 0x17e014805d800a) (w 0x24f4058801902f9 0x1b404587111a7e 0x15fa00cc005086e 0x24846a94063800a))))))) (q (q (q (q (q (q (w 0xffc0a9859300cb 0x18c06480190fce 0x1d3c56180490e5a 0x12e433482f905fa) (w 0x97c624824b19fa 0x3c313805f009e 0x71a00cc029001a 0x289c0998245005e)) (q (w 0x1cb420082330222 0x35c030833703f6 0x1f8c3a784310092 0x13c006825f0032) (w 0x3c02f84f70052 0x5c4d487e08033 0x17cc2f481b11102 0x10842fb814d000a))) (q (q (w 0x128423c834f1742 0x116c391801b0246 0xa400c8005078e 0x6605b805a802f) (w 0x11ec23f80f90069 0x92c25c88fd00de 0x85416b86151892 0x3412f800f000a)) (q (w 0x17c0148017009e 0x1400c82148037 0x3c00b801b0033 0x97a00bc55b001f) (w 0x5c00780330aaa 0x5040074017800a 0x7c0074017802e 0x14159400f802e)))) (q (q (q (w 0x51c2488042802f 0xd7a00dc005002e 0x189c47e82930652 0x3c14182d7003f) (w 0x5c0a3801b000a 0x3b2014c0050062 0xf6c4ee402f9b12 0x1417484171662)) (q (w 0xd600284908067 0x2fc24288a31299 0x14265800f0086 0xba407f81ba8093) (w 0x20ac02485790ffa 0x126002800f102a 0x72c115802f060d 0x814410835f01c2))) (q (q (w 0x7c574881305b6 0x13dc1808615116a 0x3c00380430c82 0x36241d2401f800a) (w 0x11ec1fa82bd0396 0x74c1f685770da6 0x189c1ff82231aa6 0x107418e8005046a)) (q (w 0xc0411a8a6b1a6e 0x190400f88151062 0x19b4014800709ee 0x1742658049001e) (w 0xc0400988e4803f 0x278405488e50a62 0x7c0078369001e 0x6c4f083688053))))) (q (q (q (q (w 0x74c369401b801e 0x5745ee8d9307fe 0x99c0a58235134a 0x3c4f083010152) (w 0x1f62017c0050972 0xa400d802f0006 0x1fa200dc00f003e 0x3c00d88230512)) (q (w 0x3c1d0401b803e 0x6c15b80810512 0x6c00887e1000a 0x7e04d855a8037) (w 0x241c014c45f0df9 0xc92017c005001e 0x12600280430076 0x4040ae87291231))) (q (q (w 0xb6c17181a31092 0x200443983cf05ae 0xc0440e8007115e 0x208440d853109ea) (w 0x16340dd404f801e 0x12944a685610b96 0x6c40b804f08f6 0x1400788211036)) (q (w 0xbc41180310092 0x6c0078821102e 0x126002827a805f 0xb22027c00504fd) (w 0x14140405b800a 0x18e002823e80bf 0x96a035c0050271 0x1412e406d800a)))) (q (q (q (w 0x206002815080f7 0xba2044c00504f1 0x14465408b800a 0x23e00282ee811b) (w 0x2c2048c0051211 0x141784093800a 0x27e00282f2812f 0xd42050c0050da5)) (q (w 0x141b140a3800a 0x29e002837a814b 0xfa2056c00519c9 0x1421740af800a) (w 0x2ce00283a88163 0x11b205ac00508a5 0x141f240b7800a 0x2ee002847c8173))) (q (q (w 0x12ba05ec0050935 0x140f840bf800a 0x31600284d28187 0x9f2063c00509c5) (w 0x1427840cb800a 0x10e002804281a7 0x592070c00501e9 0x1424940e3800a)) (q (w 0x3a600282a881cb 0xada075c0050555 0x1402c40ed800a 0x3c600282ce80b3) (w 0x51a07ac0050ad5 0x140ed40fb800a 0x40e002815e81ff 0x22083c0050289)))))) (q (q (q (q (q (w 0x1409f4009800a 0x21600280848213 0x1442085c0050429 0x1407c410d800a) (w 0x44e002824281f3 0xc3208bc00505a1 0x140154119800a 0xa60768028800b)) (q (w 0x97a015c0bb012d 0x26c104411b8036 0xb8c1b8411d8086 0x200443988af05b6) (w 0x47c0fa817a823f 0x16442a985271a06 0x17a092c007115e 0xb5c0c38129824e))) (q (q (w 0x47c400822102ba 0xc0409285eb0602 0x20ac41684f50a62 0x4740038003004e) (w 0x322092c02f0236 0x4b62f585e9138e 0x340c1f0892702f5 0x166426282590a4e)) (q (w 0x2641b088a8825f 0x2d3204cc4c50b32 0x22406b859b02ee 0x172c080812d0126) (w 0x15ec2dd83b7018a 0x14c427a868f0abe 0x17a407b802910ae 0x24ac02f40898bca)))) (q (q (q (w 0x26409680810b96 0x215c30a85eb0112 0x148c07e40818052 0x5542cd81cd0126) (w 0x38c27a800f0d1e 0x1b1c040812f0a62 0x215c018853109ea 0xbc08e85650052)) (q (w 0x45a018c1250236 0xc4184081802e 0xc442a801110ce 0x118c32d402f805e) (w 0x17ac02f40318c36 0xda401487e88113 0xbc3ee87e7001e 0x3c40d40298036))) (q (q (w 0x1ee03d81cc805f 0x160a062c2a710d5 0xdac19384350062 0x164c05081d307ee) (w 0x164c07740318b2a 0x176c48540e387de 0x3be180815d149e 0xb5204ec1150139)) (q (w 0x6c00783890102 0x9e01380290b4a 0x9c3f2808110ad 0x9e01485a5001e) (w 0x9c24b82b90055 0xda013c11b01f6 0x634033836b015a 0x1ca41fb8517024e))))) (q (q (q (q (w 0x3c25381011646 0x58445b82d7046a 0x34dc11a831d02b6 0xb5427a80e30602) (w 0x75c292402b801e 0x61c638806704ae 0xc201bc18b1216 0x49c018c18d00ce)) (q (w 0xaf42c885270112 0xb5c003802b0882 0x56c08d82d509ea 0xc0469b803702c2) (w 0x9c014823501de 0xd2a015c00f0152 0x32404a83e301ee 0x7342f880630c72))) (q (q (w 0x2cc44cf80f100be 0x14dc39a80cb00fa 0x129c07e80c10b4a 0xa469b82d70152) (w 0x3c08d8301004e 0x2b404e88b280c7 0x63464680670c26 0x1c03181270a1a)) (q (w 0x58416b80e30036 0x3bc1808d37006e 0x2a40138029046a 0x2054416811b0056) (w 0xaf4018402b801e 0x18c01581270882 0x34dc01b8161000e 0xa411a80ef0602)))) (q (q (q (w 0x3c40a882d004e 0xac6b581708057 0x14dc18e80ef1a6e 0x20b44198301046a) (w 0xa401385a50036 0xfc32a88b28057 0x20740548615043a 0x3c27b80030712)) (q (w 0xa4013801b000e 0x2b0415a84348037 0x185420f80ef1166 0xb6c06680cf041a) (w 0xa442f800705c6 0x208c3f280a9004e 0xc6015800f0036 0x10d201bc3011a6d))) (q (q (w 0xc407780531582 0x83401b82db05c6 0x217c054841f0602 0xac00d87e51046) (w 0xa40138007001e 0x9e01d87e48037 0x46c014c0ed1a59 0x5043f4401b8036)) (q (w 0x3e00d800f06d2 0x6e00780c7005d 0xae007828500b9 0xc24165812d0165) (w 0xc3b2809f01ae 0x3c07480a700da 0x117c0208096805f 0xac017801a8063)))))))) (q (q (q (q (q (q (q (w 0x3c063875c805f 0x31c0368030806f 0xdc00780eb0bfa 0x6c01780f304be) (w 0x3e00780090056 0x7422486831679 0x5600784ab002a 0xf200dc4cd01ad)) (q (w 0x22d44578ae90962 0xca00ec3010c2a 0x54255820b01aa 0x1cd400e80430116) (w 0x20b4418808d0e32 0x13fc54a8b68802b 0x1cd40d782dd0932 0x20d430a8ae9029e))) (q (q (w 0x3c180882d01ca 0x39400e88348057 0x5401587190e6a 0x1f6c40a8831105a) (w 0x2a5a00ac757000e 0x76007808b0956 0x13a00ac015104d 0x17fc415402b820e)) (q (w 0x3d2017c0e90166 0x52018c2ad00da 0x26741024015805e 0x10a019c5631ad6) (w 0x20b401980238046 0x205400783011052 0x1c2d2866d0fb6 0x10a019c827002a)))) (q (q (q (w 0xb5c52e8a910062 0x3c41480090216 0x25e200ac0150066 0x2b2018c0a10876) (w 0x348414a818b008e 0x47c57483a502ba 0x121464a862f000a 0x16180882d0c2a)) (q (w 0xce58188870089 0x37201bc4830d3d 0x5c01a81030212 0x10a01ac00f0116) (w 0x43400d403b8162 0x6e00b808b017a 0x10c400d80af0151 0x6e00780171052))) (q (q (w 0x2b4601403d904e 0x26942eb804d1a86 0xc0432d887d1116 0x3c00a803d1052) (w 0xdc11a8030807f 0xc6c18e87490a96 0xc04535882d0fe2 0x21e2018c00f1052)) (q (w 0x12ec01884d108c2 0x10c401e8829007e 0xc60078015104e 0xc42428a9d0009) (w 0x5441487f1007a 0x772002c00f104e 0x29d430a8485192a 0x6c3a480370076))))) (q (q (q (q (w 0x2441688290fe2 0x143ed800f104e 0x392002c55b002a 0x13ec0094015802e) (w 0x54002881b0602 0x4e002809b0086 0x10c009814b10cd 0x1ec0514013800a)) (q (w 0x5627d81ad0226 0x104a00dc9e10009 0x278400940318512 0x2c40dc4013800a) (w 0x1fa201dc043006f 0x4c021803b0162 0xf62ff80b28077 0x1dc396811100ad))) (q (q (w 0x5600b87e1002a 0x5600a800900ad 0x5442a803d0fcd 0x216a00ac00d002e) (w 0x5c036885702de 0x1400a803a807b 0x59c61940138026 0x37c0094015855a)) (q (w 0x6842f580f48077 0xae401d80a91042 0x2c3a01dc013003e 0x17a42f5800f0056) (w 0x117424a82b90c1e 0x32a433580848057 0xec31380130056 0x1804018402b8862)))) (q (q (q (w 0x4c0158031800a 0x1f8400484d6807f 0x8e424280110972 0xfc01580050083) (w 0x55a009c0130076 0x8402f81190b02 0x12ac00e85ef0bee 0x2c433800f0116)) (q (w 0x2e0098043000a 0x36442480611a81 0x574228846106b6 0xc044d28cc910fa) (w 0x1ffc55f80b1062a 0x2c41180130152 0x3c00284b90136 0x92c1da822c8017))) (q (q (w 0x7625c861500de 0xc4c3ef84331205 0x2afc037801d0012 0x27840b1824b10e6) (w 0x3430a80050972 0x934094401d801e 0x2c00e80128043 0x3b422e80da8017)) (q (w 0x7c1d040138016 0x1f8404880b2803b 0x141d0828911b6 0x2e009800b0022) (w 0x219a009c1b90fd1 0x19b4011401f840e 0x34da011c00b0b4a 0x27ec01a812b0142)))))) (q (q (q (q (q (w 0x2afc4598a6b0bae 0x207418084e1083a 0x1c01180a91032 0x169433684b9050a) (w 0x3c002809b0016 0x2134173884e8057 0x11140874035801e 0x4640e1403b855a)) (q (w 0x1d5417c881b137a 0x8d452e831d05ae 0x2426b847b0076 0x4c03680231046) (w 0x1425c809b0056 0x6e00d80138016 0x336c54881210721 0x158c00686150972))) (q (q (w 0x28c3bd88448047 0x1f7c052806d0eb6 0x1400d8023001e 0x1f7a015c0130016) (w 0x6c011800f01f2 0x4c00580050056 0x1694061807e8027 0x6e00780130016)) (q (w 0x19ac009845d0109 0x2c2d2801b0c4e 0x2c00e80128017 0x2c01880128037) (w 0x4c005801b0082 0x20a2002c25f000a 0x3b44f1400b801e 0x1442780350ffe)))) (q (q (q (w 0x5c06d4013801e 0x7611d80048037 0xc0402584bf10e5 0xc40c801d0047) (w 0x4e00780130016 0x4c3ef80e901b5 0x14001881908b6 0x2112005c00f0016)) (q (w 0x46426800f0022 0x242a005c00f0016 0xb5c0ae81870042 0x154400811f062e) (w 0x7445785531006 0xc0413580430c2a 0x4e005800d000a 0x1f6a010c4cb010d))) (q (q (w 0x1400980210032 0x6601080048027 0x8600284cb0065 0xc0440a882d0016) (w 0x8641680208057 0x16c14d81930175 0x5c005802105f2 0x340158369102a)) (q (w 0x22ea015c0190026 0x61c485802d008e 0xcbc110815d0316 0x640068301023e) (w 0xae005802b105a 0x8417c80bf1055 0x3440a802b06d2 0x159400c80130016))))) (q (q (q (q (w 0x3fc05a817e8027 0x13ec16b810d016e 0x22bc2c882d51002 0x3418080270086) (w 0xc00b8bf5103a 0x219200cc013000a 0x5416a80b90212 0x2fd400c83690eaa)) (q (w 0x4c00b80050006 0x665fa8004802b 0x43406b80b50999 0x1ac40644021802e) (w 0x170c03a807109be 0x5c27d859b035a 0x11ec42b800f047a 0xb5c04980490c66))) (q (q (w 0x1f94002801b0042 0x208c3b2809b0c2a 0x5600a8013003a 0x3c00280510085) (w 0x8602180370037 0x2212011c0230025 0x12c416b84e70232 0xa1c2fb89770312)) (q (w 0x200c09184a11a4a 0x1422d800b0c2a 0x8c3f1800f0026 0x3400a802101d2) (w 0x3440b540278032 0x113c0ae81870262 0x12fc25e82db0346 0xcac4cb832f023e)))) (q (q (q (w 0x18544018301116a 0x522015c00b0026 0x35c030833109f2 0x185440183d10e36) (w 0x1d24009800b1592 0xac1b480e90012 0xc0068027103a 0x9e00980150042)) (q (w 0x55a015c0e917e9 0x40408c805f03d2 0x162c002402d801e 0x139c25888728063) (w 0x2ac2508123110a 0x1d94007800508b6 0x9c18080310086 0x30a404c80c88067))) (q (q (w 0x40407381cd0106 0x318c04986b101fa 0x12c425e843b03ea 0xc04002865b132e) (w 0x1854191820d0eca 0x208c42b800b083e 0xc402187e90066 0x2e013880d0026)) (q (w 0x2ea00cc0e90031 0xb2c14f80790072 0x113411988c300da 0x272403940318012) (w 0x1d9407080d70062 0x5400580e90032 0x17dc016400b804e 0x2c0148004802b))))))) (q (q (q (q (q (w 0x7c011823a8017 0x1443380031042 0x1f9a00cc00b0026 0xc41080190056) (w 0x2c009800510ce 0x1f6a005c00b0482 0x116c27440138036 0xb8c23d8ac1102a)) (q (w 0x16542c984b105b6 0x22bc439839f129a 0xc04414882d0ac6 0x189c333800d000a) (w 0x3c00585a50026 0x362ad802f0fb6 0x4e33c86ad00d5 0x206200cc2f9017d))) (q (q (w 0x3c0068003003a 0x177c00081be8007 0xddc55c85010026 0xb8c2a985951932) (w 0x240c457887305b6 0x18540068563129a 0xc18080210016 0xb6c15180648003)) (q (w 0x12c425e8d37063a 0x22bc439852b0b2a 0x141808001046a 0x2c2d28667001a) (w 0x630080210c4e 0x218439685890049 0x240c23d82d70e9e 0x1f7c4a98369129a)))) (q (q (q (w 0x199c00280070002 0x84313800b0b4a 0x16c2000c00f0c02 0x11944398311059a) (w 0x2ab42818ab90bba 0x158c30a819d140a 0x4e005800d0042 0xb5c0098127011d)) (q (w 0x158c4a68ba71206 0x8400582ad0006 0x3a404740038002 0x1b1435c83b1024e) (w 0xb5c16d8749190a 0xc11a8385063e 0x2c00082850012 0x3c00880018042))) (q (q (w 0x4602887e88007 0x34c19981271409 0x2c2508d250892 0x42009c00508b2) (w 0x4600780050002 0xb5c25080151a49 0x4422d80c51522 0x1400180010996)) (q (w 0x312008c00b003a 0x4407689e30026 0xc00280010996 0x31408288228023) (w 0x3400284cb0136 0x5c02c40138002 0x2c000884d1046 0x3e00780110026))))) (q (q (w 0x3c00b8d2d0009 0x16542c981fc801f 0x2a445a7839305c6 0x104c04d8563133a) (w 0x4400782350006 0x1c000800d0016 0x1e000803d0007 0x8d400180090639)) (q (w 0x215c00c800b000e 0xfc4000c0010006 0x117c0348c06800f 0x4001806d000a) (w 0xe 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h80 h96 h100 h107 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695792 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4091,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u36 Z2029 36),Z3052⟩,⟨Z289,(R (R Z1339 u74 74) u122 122),Z2335,Z3328⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R u63 (R u32 Z1560 32) 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3769⟩,⟨Z989,(R u37 Z1882 37),Z2794,(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1187 32),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨(R Z378 u136 136),(R Z1391 u75 75),(R u78 Z2368 78),Z3469⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,Z2636,Z3868⟩,⟨Z1034,(R u37 Z1908 37),(R Z2856 u127 127),Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R Z2164 u122 122),Z3199⟩,⟨(R u65 Z450 65),(R Z1470 u157 157),(R Z2404 u15 15),Z3517⟩,⟨Z921,Z1729,Z2688,Z3914⟩,⟨(R u85 Z1062 85),Z1958,Z2897,Z4039⟩⟩,⟨⟨⟨Z141,Z4157,Z141,Z141⟩,(R u121 Z1274 121),(R (R Z2270 u100 100) u107 107),Z3302⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R u32 Z1513 32),Z2472,Z3661⟩,⟨Z944,Z1810,Z2753,(R Z3976 u15 15)⟩,⟨(R u85 Z1104 85),(R u101 Z1997 101),(R u57 Z2928 57),(R Z4058 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4095,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1156 85),Z2045,(R Z3099 u122 122)⟩,⟨(R Z296 u69 69),Z1353,Z2346,Z3415⟩,⟨(R (R Z771 u75 75) u80 80),Z1591,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3811⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1890 101),Z2798,Z4002⟩⟩,⟨⟨⟨Z35,(R Z4125 u107 107),Z35,Z35⟩,(R u32 Z1193 32),(R u121 Z2096 121),Z3166⟩,⟨(R Z401 u80 80),(R u76 Z1423 76),(R u78 Z2373 78),Z3473⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2643,Z3900⟩,⟨Z1038,(R u37 Z1914 37),Z2863,(R Z4024 u107 107)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4143,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1229 u96 96),(R (R Z2169 u74 74) u122 122),(R Z3206 u122 122)⟩,⟨(R (R Z480 u12 12) u14 14),(R u85 Z1482 85),(R (R Z2434 u107 107) u127 127),Z3524⟩,⟨Z925,Z1755,(R Z2697 u100 100),(R Z3962 u15 15)⟩,⟨(R u85 Z1068 85),(R u37 Z1969 37),Z2904,(R Z4043 u51 51)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4163,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1288,(R u37 Z2290 37),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u78 Z648 78),(R u78 Z1532 78),(R Z2484 u80 80),Z3668⟩,⟨Z968,(R u36 Z1825 36),Z2767,Z3981⟩,⟨(R u85 Z1108 85),Z2009,(R u121 Z2937 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4099,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1166 85),Z2052,(R Z3104 u122 122)⟩,⟨Z334,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2356,Z3422⟩,⟨(R u32 Z797 32),(R u32 Z1608 32),Z2586,Z3820⟩,⟨Z1017,(R u101 Z1895 101),Z2806,Z4007⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4129 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1198,Z2117,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z406,(R u76 Z1430 76),Z2382,Z3493⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2674,Z3905⟩,⟨(R u21 Z1044 21),(R u101 Z1935 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4148 u51 51),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3225 63)⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1490 85),Z2444,Z3560⟩,⟨Z929,(R Z1759 u100 100),(R u37 (R u21 Z2710 21) 37),(R Z3967 u15 15)⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),Z2909,Z4047⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3318⟩,⟨(R u78 Z705 78),Z1544,Z2488,Z3742⟩,⟨Z972,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2771,Z3985⟩,⟨(R u85 Z1112 85),Z2019,(R u121 Z2941 121),(R Z4083 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4116,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1170 85),(R Z2059 u100 100),(R u57 Z3112 57)⟩,⟨Z344,Z1378,(R u78 Z2362 78),Z3428⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3824⟩,⟨Z1025,(R u101 (R Z1904 u69 69) 101),Z2838,Z4012⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4134 u51 51),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1202 32),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3186⟩,⟨(R u1 Z415 1),(R u76 Z1440 76),(R u63 Z2388 63),Z3501⟩,⟨Z904,(R u36 Z1725 36),Z2680,Z3910⟩,⟨(R u21 Z1057 21),(R u101 Z1939 101),Z2890,Z4032⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4152 u51 51),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1256,Z2261,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80),(R u32 Z1501 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨Z934,Z1765,(R u101 (R u85 Z2736 85) 101),(R Z3972 u15 15)⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),(R u57 Z2924 57),Z4054⟩⟩,⟨⟨(R Z190 u100 100),Z1325,Z2325,Z3323⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),Z1553,Z2547,Z3749⟩,⟨Z982,(R u37 Z1874 37),Z2790,Z3992⟩,⟨(R u21 Z1131 21),Z2025,(R (R u121 Z2945 121) u122 122),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1143 21),(R u36 Z2030 36),Z3095⟩,⟨(R u78 Z290 78),(R (R Z1340 u74 74) u122 122),Z2340,Z3352⟩,⟨Z764,(R u63 (R u32 Z1562 32) 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3773⟩,⟨Z990,(R u37 Z1885 37),Z2795,Z3999⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1189,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨Z383,(R Z1392 u75 75),Z2369,Z3470⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),Z2639,(R Z3897 u15 15)⟩,⟨Z1035,(R u37 Z1910 37),(R Z2858 u127 127),Z4020⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4139,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1221,(R (R Z2166 u74 74) u122 122),Z3200⟩,⟨(R (R Z455 u74 74) u75 75),(R u85 Z1475 85),Z2412,Z3519⟩,⟨Z922,Z1730,Z2691,Z3915⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),Z2900,(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z147,Z4158,Z147,Z147⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3304⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u32 Z1515 32),Z2473,Z3663⟩,⟨(R Z959 u51 51),(R (R Z1813 u100 100) u107 107),Z2764,(R Z3977 u15 15)⟩,⟨(R u85 Z1105 85),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4096,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1157 85),Z2046,(R Z3100 u122 122)⟩,⟨Z331,Z1355,(R Z2351 u14 14),Z3417⟩,⟨(R (R Z772 u75 75) u80 80),Z1596,Z2579,Z3816⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1891 101),Z2802,(R Z4003 u51 51)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4126 u51 51) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,(R u121 Z2100 121),Z3168⟩,⟨(R Z403 u80 80),Z1424,(R u78 Z2374 78),Z3475⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2644,Z3901⟩,⟨Z1039,(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4025⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1230 u96 96),Z2183,(R Z3207 u122 122)⟩,⟨(R (R Z481 u12 12) u14 14),(R u85 Z1484 85),Z2435,Z3525⟩,⟨Z926,Z1756,(R Z2698 u100 100),(R Z3963 u15 15)⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),Z2906,Z4044⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4165,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1294,(R u37 Z2291 37),(R (R Z3314 u96 96) u127 127)⟩,⟨(R u78 Z650 78),Z1533,(R Z2485 u80 80),Z3670⟩,⟨Z969,(R u36 Z1831 36),Z2768,Z3982⟩,⟨(R u85 Z1109 85),Z2011,(R u121 Z2938 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),Z2053,Z3105⟩,⟨Z335,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,Z3424⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u32 Z1609 32),(R Z2588 u122 122),Z3821⟩,⟨Z1018,(R u101 Z1896 101),(R u63 Z2814 63),Z4008⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4130 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1199 32),Z2135,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R u76 Z1434 76),Z2383,Z3495⟩,⟨Z900,Z1712,Z2675,Z3907⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),Z2887,Z4029⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4149 u51 51),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z3227 63)⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1493 85),Z2450,Z3598⟩,⟨Z930,(R Z1760 u100 100),(R u37 (R u21 Z2716 21) 37),(R Z3968 u15 15)⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),Z2910,Z4048⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3319⟩,⟨(R u78 Z706 78),(R u78 Z1545 78),(R Z2511 u51 51),Z3743⟩,⟨Z979,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2776,Z3986⟩,⟨Z1128,Z2021,(R u121 Z2942 121),(R Z4084 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4117 u51 51),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),(R Z2060 u100 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z346,(R Z1388 u75 75),(R u78 Z2365 78),Z3430⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3825⟩,⟨Z1029,Z1905,Z2839,Z4013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,(R (R Z2142 u58 58) u170 170),Z3187⟩,⟨(R u1 Z420 1),(R Z1442 u96 96),(R u63 Z2390 63),Z3503⟩,⟨Z906,(R u36 Z1726 36),Z2682,(R Z3911 u51 51)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),Z2893,Z4034⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1265 121),(R u76 Z2262 76),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80),(R u32 Z1504 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3639⟩,⟨Z936,(R u36 Z1770 36),(R u101 (R u85 Z2742 85) 101),(R Z3973 u15 15)⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),(R u57 Z2925 57),(R Z4055 u107 107)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1336 u122 122),Z2329,Z3325⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R u32 Z1554 32),Z2548,Z3752⟩,⟨Z983,(R u37 Z1875 37),Z2791,Z3995⟩,⟨(R u21 Z1133 21),Z2026,(R u121 Z3027 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4093,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1144 21),Z2031,Z3096⟩,⟨(R u78 Z291 78),Z1341,Z2341,Z3355⟩,⟨Z765,(R u63 Z1566 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3774⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),Z2796,Z4000⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1191 32),(R u57 Z2076 57),(R Z3155 u127 127)⟩,⟨Z392,(R Z1393 u75 75),(R u78 Z2370 78),Z3471⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),Z2641,Z3898⟩,⟨Z1036,(R u37 Z1911 37),Z2859,Z4021⟩⟩,⟨⟨⟨Z88,(R Z4141 u51 51),Z88,Z88⟩,Z1224,(R (R Z2167 u74 74) u122 122),Z3204⟩,⟨Z469,(R u85 Z1478 85),Z2417,Z3521⟩,⟨Z923,Z1732,(R Z2694 u100 100),Z3916⟩,⟨(R u85 Z1065 85),(R u37 Z1960 37),Z2902,Z4041⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4159,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1280 121),(R u37 Z2284 37),Z3307⟩,⟨(R u78 Z645 78),Z1518,Z2478,Z3665⟩,⟨(R Z962 u51 51),(R u36 Z1819 36),Z2765,(R Z3978 u15 15)⟩,⟨(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z2935 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4097,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1158 85),Z2047,(R Z3101 u122 122)⟩,⟨Z332,Z1358,(R Z2353 u14 14),Z3418⟩,⟨(R (R Z773 u75 75) u80 80),(R (R Z1601 u96 96) u127 127),Z2580,Z3817⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2803,(R Z4004 u51 51)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4127 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u32 Z1196 32),(R u121 Z2109 121),Z3178⟩,⟨(R Z404 u80 80),(R u76 Z1428 76),(R u78 Z2375 78),Z3488⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),Z2645,Z3902⟩,⟨Z1040,(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4145,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2185,(R Z3209 u122 122)⟩,⟨Z528,(R u85 Z1487 85),Z2437,Z3555⟩,⟨Z927,Z1757,(R Z2699 u100 100),(R Z3964 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z2907,Z4045⟩⟩,⟨⟨(R u76 Z172 76),Z1296,(R u101 Z2304 101),(R (R Z3315 u96 96) u127 127)⟩,⟨(R u78 Z651 78),(R u78 Z1536 78),(R Z2486 u80 80),Z3690⟩,⟨Z970,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2769,Z3983⟩,⟨(R u85 Z1110 85),(R u36 Z2016 36),(R u121 Z2939 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4114 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2057,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z336,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3425⟩,⟨Z830,(R u32 Z1614 32),(R Z2589 u122 122),Z3822⟩,⟨Z1020,(R u101 Z1898 101),(R u63 Z2815 63),Z4009⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4131 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1200 32),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u1 Z411 1),Z1435,(R u63 Z2385 63),Z3496⟩,⟨Z901,(R u36 Z1723 36),Z2677,(R Z3908 u107 107)⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),Z2888,Z4030⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4150 u51 51),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R u76 Z611 76),Z1496,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3602⟩,⟨Z931,(R Z1761 u100 100),(R u37 (R u21 Z2719 21) 37),(R Z3970 u15 15)⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),Z2911,Z4051⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3321⟩,⟨(R u78 Z707 78),(R u78 Z1546 78),(R u121 Z2516 121),Z3746⟩,⟨Z980,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2777,Z3989⟩,⟨Z1129,(R u36 Z2022 36),(R u121 Z2943 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,Z2064,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z349 u69 69),Z1389,Z2366,Z3443⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2625,Z3854⟩,⟨Z1031,(R u37 Z1906 37),Z2842,Z4014⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3188⟩,⟨(R u1 Z421 1),(R u21 Z1449 21),(R u63 Z2394 63),Z3505⟩,⟨Z908,(R u36 Z1727 36),Z2684,Z3912⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z2894,Z4036⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),(R u76 Z2265 76),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),Z1507,Z2464,Z3649⟩,⟨Z941,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),(R (R Z3974 u15 15) u51 51)⟩,⟨(R Z1102 u150 150),(R u101 Z1995 101),(R u57 Z2926 57),Z4056⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1337 u74 74) u122 122),Z2330,Z3326⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R u63 (R u32 Z1557 32) 63),Z2551,Z3756⟩,⟨Z984,(R u37 Z1878 37),Z2792,Z3996⟩,⟨(R u21 Z1140 21),Z2027,(R u121 Z3029 121),(R Z4089 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4094,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1154 u151 151),Z2035,Z3097⟩,⟨(R u78 Z293 78),Z1352,Z2343,Z3412⟩,⟨Z766,(R u63 Z1571 63),(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1889 101),Z2797,Z4001⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4124 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1192,(R u57 Z2080 57),Z3158⟩,⟨(R Z400 u80 80),Z1422,(R u78 Z2371 78),Z3472⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2642,Z3899⟩,⟨Z1037,(R u37 Z1913 37),Z2862,Z4023⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4142,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1227,(R (R Z2168 u74 74) u122 122),(R Z3205 u122 122)⟩,⟨Z479,(R u85 Z1481 85),(R (R Z2429 u107 107) u127 127),Z3522⟩,⟨Z924,Z1737,(R Z2696 u100 100),(R Z3961 u15 15)⟩,⟨(R u85 Z1066 85),(R u37 Z1961 37),Z2903,Z4042⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4162,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1282,(R u37 Z2287 37),(R (R Z3312 u96 96) u127 127)⟩,⟨(R u78 Z647 78),(R Z1525 u14 14),(R Z2483 u80 80),Z3666⟩,⟨Z967,(R u36 Z1822 36),Z2766,(R Z3979 u15 15)⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),(R u121 Z2936 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4098,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1159 85),Z2051,(R Z3102 u122 122)⟩,⟨Z333,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3420⟩,⟨(R (R Z775 u75 75) u80 80),(R (R Z1603 u96 96) u127 127),Z2583,Z3818⟩,⟨Z1016,(R u101 Z1894 101),Z2804,Z4006⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1197 32),(R Z2112 u107 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z405 u80 80),Z1429,Z2376,Z3491⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2646,Z3904⟩,⟨Z1041,(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4027 u51 51)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1239 57),Z2188,(R Z3210 u122 122)⟩,⟨Z532,(R u85 Z1488 85),Z2439,Z3557⟩,⟨Z928,Z1758,Z2700,(R Z3965 u15 15)⟩,⟨Z1076,(R u37 Z1972 37),Z2908,Z4046⟩⟩,⟨⟨Z173,Z1305,(R u101 Z2311 101),Z3317⟩,⟨(R Z670 u69 69),(R u78 Z1543 78),(R Z2487 u80 80),Z3692⟩,⟨Z971,(R (R (R u36 Z1841 36) u52 52) u164 164),Z2770,Z3984⟩,⟨(R u85 Z1111 85),(R u36 Z2017 36),(R u121 Z2940 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R Z2058 u100 100),(R u57 Z3111 57)⟩,⟨Z343,Z1369,Z2361,Z3427⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1620 32),(R Z2591 u122 122),Z3823⟩,⟨Z1023,(R u101 Z1901 101),(R Z2829 u51 51),Z4010⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4133,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1201,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R u76 Z1436 76),Z2387,Z3500⟩,⟨Z903,(R u36 Z1724 36),Z2678,Z3909⟩,⟨(R u21 Z1052 21),(R u101 Z1938 101),Z2889,Z4031⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4151 u51 51),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩,⟨Z932,(R Z1762 u100 100),(R u37 (R u21 Z2720 21) 37),(R (R Z3971 u15 15) u107 107)⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u57 Z2923 57),Z4052⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3322⟩,⟨(R u78 Z717 78),(R Z1548 u96 96),Z2541,Z3747⟩,⟨Z981,(R u37 Z1873 37),Z2778,Z3991⟩,⟨(R u21 Z1130 21),(R u36 Z2023 36),(R u121 Z2944 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4119,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨Z353,(R Z1390 u75 75),Z2367,Z3449⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2630,Z3866⟩,⟨Z1033,(R u37 Z1907 37),Z2851,Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4137,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,Z2154,Z3192⟩,⟨(R u65 Z449 65),(R u21 Z1452 21),(R u63 Z2399 63),Z3506⟩,⟨Z920,(R u36 Z1728 36),Z2686,Z3913⟩,⟨(R u85 Z1061 85),Z1957,Z2896,Z4037⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4156,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u121 Z1271 121),(R u76 Z2268 76),Z3301⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u32 Z1511 32),Z2467,Z3651⟩,⟨Z942,(R Z1791 u51 51),(R u101 (R u85 Z2746 85) 101),(R Z3975 u15 15)⟩,⟨(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z2927 57),Z4057⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1338 u74 74) u122 122),Z2332,Z3327⟩,⟨(R (R u78 Z721 78) u80 80),(R u32 Z1558 32),Z2560,Z3765⟩,⟨Z985,(R u37 Z1879 37),Z2793,(R Z3997 u107 107)⟩,⟨(R u21 Z1141 21),(R u36 Z2028 36),(R u121 Z3040 121),(R Z4090 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
