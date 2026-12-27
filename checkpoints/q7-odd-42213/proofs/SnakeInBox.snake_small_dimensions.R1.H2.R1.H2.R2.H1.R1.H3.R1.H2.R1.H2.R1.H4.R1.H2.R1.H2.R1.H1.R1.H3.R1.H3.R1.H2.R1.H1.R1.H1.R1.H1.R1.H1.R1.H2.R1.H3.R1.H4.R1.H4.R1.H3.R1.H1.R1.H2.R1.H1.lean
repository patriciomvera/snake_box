import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2595794 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 1810525) (lf 17249018097)) (node (lf 1216014783430647814) (lf 68723570860085) (lf 128108608413863) (lf 3293511)) (node (lf 1532059) (lf 5436383241) (lf 140203773452495) (lf 14362001443)) (node (lf 11342766245) (lf 132506252353743) (lf 16712016089) (lf 17047576702))) (node (node (lf 1409359877) (lf 1466419) (lf 1135030266232520908) (lf 3244303)) (node (lf 792713258540826760) (lf 16980091061) (lf 8121098345) (lf 3342687)) (node (lf 19328139297) (lf 1925339) (lf 132507192107185) (lf 98967321215016)) (node (lf 1532077) (lf 6107619411) (lf 9372081034554964132026) (lf 1532077))) (node (node (lf 2617319431) (lf 9002857884217955877012) (lf 53332622934096) (lf 3244321)) (node (lf 7748434236364146507923) (lf 1548465) (lf 1941613) (lf 3309947)) (node (lf 12148088997) (lf 15906611405) (lf 811091) (lf 136351522422836)) (node (lf 15906250925) (lf 52232641372183) (lf 9335178535360133824700) (lf 15906250925))) (node (node (lf 2751537157) (lf 16711491737) (lf 1099008067021586628) (lf 3309867)) (node (lf 10268893319) (lf 5302181895) (lf 69826572574823) (lf 11275534376)) (node (lf 88859811084653856798556166) (lf 13893165199) (lf 1859795) (lf 138552827412566)) (node (lf 7449600047) (lf 136354476007638) (lf 141304359002361) (lf 7449600047)))) (node (node (node (lf 286739) (lf 11879702697) (lf 6510321741) (lf 3162371)) (node (lf 113811198713999) (lf 1423205656064114732) (lf 9076870068535266394278) (lf 3244363)) (node (lf 14832328845) (lf 57179973926920) (lf 8855513644349823500462) (lf 15435874339)) (node (lf 15637749925) (lf 123709085556881) (lf 8389615707) (lf 138555109113976))) (node (node (lf 4630683653) (lf 483379) (lf 69825498701911) (lf 3162391)) (node (lf 936845489248256136) (lf 8523341871) (lf 16175145191) (lf 3342691)) (node (lf 417827) (lf 6241787981) (lf 132507191877809) (lf 126455112319016)) (node (lf 1925295) (lf 981902380672499858) (lf 68727731888189) (lf 1925295))) (node (node (lf 4765048839) (lf 4228177943) (lf 53332488618016) (lf 3195173)) (node (lf 1243022085866012676) (lf 1614019) (lf 1639371844329504812) (lf 92368640737296)) (node (lf 11611185285) (lf 6376005711) (lf 2023669) (lf 15033983072)) (node (lf 12684992653) (lf 51682885550102) (lf 69827243532351) (lf 12684992653))) (node (node (lf 84122371432581) (lf 4094124083) (lf 1099008066618687652) (lf 3244349)) (node (lf 14429642887) (lf 56630687883271) (lf 69826572574767) (lf 15033630816)) (node (lf 783718705347707014) (lf 6510223439) (lf 16980582645) (lf 131956428636256)) (node (lf 16040468655) (lf 1794139) (lf 141304358969585) (lf 16040468655)))) (node (node (node (lf 1597573) (lf 11879686313) (lf 12839492374438441861196) (lf 3252619)) (node (lf 927837190414786694) (lf 16980091067) (lf 9076870067985174806694) (lf 3178833)) (node (lf 120958896783508) (lf 181425459019852) (lf 62129856946257) (lf 16107044899)) (node (lf 368675) (lf 1008921229322190992) (lf 8255135803) (lf 368675))) (node (node (lf 11074117765) (lf 12550824083) (lf 12913153249393756520526) (lf 3293463)) (node (lf 5570207763) (lf 1564847) (lf 132506789404841) (lf 3342701)) (node (lf 1466531) (lf 7315628109) (lf 9445818464107210014896) (lf 138549740404776)) (node (lf 4094042157) (lf 6241689621) (lf 68727664771132) (lf 4094042157))) (node (node (lf 11208417415) (lf 4161060886) (lf 140752589652184) (lf 3211559)) (node (lf 12147925125) (lf 1613893) (lf 16175177901) (lf 123154966773776)) (node (lf 3154452519) (lf 5302181903) (lf 2007219) (lf 16644595832)) (node (lf 1433647) (lf 972895731106496662) (lf 69827176415294) (lf 1433647))) (node (node (lf 95117487743109) (lf 4501284810151336230938) (lf 61029808365607) (lf 3244351)) (node (lf 14563877013) (lf 127007486173319) (lf 13503584177088541343790) (lf 16644243576)) (node (lf 22542605918217) (lf 6510223437) (lf 2007221) (lf 15772467302)) (node (lf 12819226767) (lf 8255168603) (lf 17249067233) (lf 12819226767)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 139103322218701) (lf 3326211)) (node (lf 2951695242168969052172) (lf 16980091053) (lf 62129454243881) (lf 3277149)) (node (lf 12751945878) (lf 1695939) (lf 4169459615997977296944) (lf 16912449571)) (node (lf 483363) (lf 1728595) (lf 16980598971) (lf 483363))) (node (node (lf 13221798021) (lf 32988906012708) (lf 53332690051153) (lf 3293467)) (node (lf 3025491222364862709779) (lf 17114325167) (lf 1941739) (lf 3342703)) (node (lf 29139809902597) (lf 15906513101) (lf 9445818463007429755056) (lf 123157382692916)) (node (lf 7315365933) (lf 6174572564) (lf 9445872513900345131228) (lf 7315365933))) (node (node (lf 1122313) (lf 12148088985) (lf 1859683) (lf 3162411)) (node (lf 5838659591) (lf 112163408068740) (lf 16980484269) (lf 138548129792016)) (node (lf 56627600613383) (lf 14027448519) (lf 2023603) (lf 126458199326806)) (node (lf 4228243495) (lf 136904298930391) (lf 1153061709118619838) (lf 4228243495))) (node (node (lf 13758472325) (lf 12550824091) (lf 495453140528414758) (lf 3350935)) (node (lf 155035032051730) (lf 5436399685) (lf 132507192058031) (lf 11275624488)) (node (lf 468396903785332744) (lf 6510223377) (lf 17114783975) (lf 139653412798566)) (node (lf 1450033) (lf 14832853147) (lf 141304224686305) (lf 1450033))))) (node (node (node (node (lf 155653) (lf 62125695672361) (lf 6510321755) (lf 17249018081)) (node (lf 9731956871) (lf 68723570810925) (lf 127008828350631) (lf 3342663)) (node (lf 1794203) (lf 57179973926980) (lf 140203773452463) (lf 14362632278)) (node (lf 11879653543) (lf 123709085573265) (lf 9445854497302812360920) (lf 136355548954736))) (node (node (lf 2483101701) (lf 434227) (lf 53332690034775) (lf 3178773)) (node (lf 936828446616682632) (lf 16980091053) (lf 66528037642281) (lf 3195235)) (node (lf 1335331) (lf 1053962173398220994) (lf 132507192074449) (lf 13087604776)) (node (lf 1925293) (lf 5839151123) (lf 2072701) (lf 1925293))) (node (node (lf 4764803079) (lf 4228276263) (lf 53332622934048) (lf 3293473)) (node (lf 1220629) (lf 2105533) (lf 68727060930637) (lf 3342715)) (node (lf 11342749829) (lf 15906480269) (lf 811059) (lf 138550545711156)) (node (lf 12684992677) (lf 51682885648454) (lf 9445872510601273245884) (lf 12684992677))) (node (node (lf 2751602697) (lf 136351522816152) (lf 1099008067021586596) (lf 3326251)) (node (lf 14429659287) (lf 6912925767) (lf 62129856897103) (lf 12080840756)) (node (lf 127005338443943) (lf 16040714383) (lf 1859763) (lf 139652339056726)) (node (lf 4058562945784431820814) (lf 123159866687640) (lf 141304359002353) (lf 4058562945784431820814)))) (node (node (node (lf 1161947396767268868) (lf 132503030849705) (lf 8389402717) (lf 3187075)) (node (lf 11745222791) (lf 12685107381) (lf 8781695141208057757862) (lf 3260747)) (node (lf 14832607387) (lf 57179973910536) (lf 9372026984762365821102) (lf 15436374118)) (node (lf 15637815465) (lf 132505178579089) (lf 8389615675) (lf 139654620758136))) (node (node (lf 4630814725) (lf 417811) (lf 69825498701903) (lf 3211543)) (node (lf 936845489248239752) (lf 1432213954964701230) (lf 16712016103) (lf 3178861)) (node (lf 811043) (lf 7315529805) (lf 141303419314385) (lf 15771959336)) (node (lf 1053944579064430754) (lf 6241804357) (lf 68726792364093) (lf 1053944579064430754))) (node (node (lf 10134560903) (lf 4161159206) (lf 123709890961617) (lf 3227941)) (node (lf 10268876947) (lf 1630403) (lf 1639378441399271468) (lf 98965710602256)) (node (lf 12148056197) (lf 7449747535) (lf 2056437) (lf 15436636262)) (node (lf 15906349229) (lf 119311441649815) (lf 69826438225983) (lf 15906349229))) (node (node (lf 92919001391241) (lf 8254890043) (lf 1099008067021340836) (lf 3309885)) (node (lf 10268893333) (lf 12027736550504854511622) (lf 69826438291535) (lf 15436284006)) (node (lf 1035923583015338118) (lf 7583965263) (lf 2040053) (lf 136354475212896)) (node (lf 12819226791) (lf 6376104027) (lf 17249067257) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 132503030833321) (lf 139103322218715) (lf 3260675)) (node (lf 1187857) (lf 1548469) (lf 1908841) (lf 3211601)) (node (lf 120958896734348) (lf 1695949) (lf 62129856946225) (lf 16107462768)) (node (lf 483373) (lf 1080978823360118928) (lf 13946306041455445753914) (lf 483373))) (node (node (lf 13221601413) (lf 837768498751226002) (lf 12913288357932669026382) (lf 3326231)) (node (lf 1812127763) (lf 17114325167) (lf 16712081641) (lf 3211631)) (node (lf 1859747) (lf 6241755149) (lf 8892402629997261095088) (lf 139649252048936)) (node (lf 7315267629) (lf 6174687300) (lf 68726725247036) (lf 7315267629))) (node (node (lf 13355901063) (lf 1482921) (lf 140752589652176) (lf 3227943)) (node (lf 810731505810817156) (lf 630853) (lf 139104396091597) (lf 15771762704)) (node (lf 56628003282983) (lf 7449862223) (lf 2056439) (lf 16913031292)) (node (lf 3288719399) (lf 1108004270019068054) (lf 69826371108926) (lf 3288719399))) (node (node (lf 11611021453) (lf 12819341499) (lf 56631493189671) (lf 3277119)) (node (lf 14563877001) (lf 127008023044231) (lf 13503584176538181550126) (lf 16912679036)) (node (lf 26940786663433) (lf 7583965261) (lf 17114800375) (lf 131956831289446)) (node (lf 16040583343) (lf 4501428942933745877018) (lf 141304224751857) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 16174686377) (lf 15101305037) (lf 3350935)) (node (lf 114908697059469) (lf 2072765) (lf 8121032807) (lf 3342685)) (node (lf 12751945870) (lf 1794255) (lf 508967238012370992) (lf 16912769148)) (node (lf 1342104577880981538) (lf 712787) (lf 17114816731) (lf 1342104577880981538))) (node (node (lf 7231862348606289805445) (lf 32988906012692) (lf 53332690051105) (lf 3326235)) (node (lf 10403111059) (lf 1564861) (lf 1958123) (lf 3252619)) (node (lf 10773096719422698307588) (lf 14832738501) (lf 1007715) (lf 126455917625396)) (node (lf 3984766962290204639244) (lf 1761367) (lf 9445872513900345131196) (lf 3984766962290204639244))) (node (node (lf 1140924423) (lf 1384601) (lf 194620404031522) (lf 3195179)) (node (lf 1252047976952643590) (lf 1630279) (lf 15906480301) (lf 139647641436176)) (node (lf 6912598055) (lf 16040730831) (lf 2056419) (lf 15772336214)) (node (lf 3154436111) (lf 123709622509721) (lf 1153061709118554302) (lf 3154436111))) (node (node (lf 13758734477) (lf 16845856923) (lf 468430992672604198) (lf 3211591)) (node (lf 155037179535378) (lf 7047012421) (lf 140203907735759) (lf 12080021539)) (node (lf 468400752277372936) (lf 7583965201) (lf 17114783959) (lf 16108052592)) (node (lf 26941189333009) (lf 14698569883) (lf 17249050865) (lf 26941189333009))))) (node (node (node (node (lf 155655) (lf 62125695639569) (lf 68725987057755) (lf 17248952545)) (node (lf 11745239183) (lf 1423171021246464044) (lf 131407143297191) (lf 3162443)) (node (lf 14698373275) (lf 43985163288584) (lf 131407143362735) (lf 15033172003)) (node (lf 11879653541) (lf 132505178595473) (lf 2056315) (lf 138554572243056))) (node (node (lf 4630585349) (lf 3959857203) (lf 69825498701915) (lf 3227925)) (node (lf 7674638247921714299016) (lf 1564735) (lf 7584161833) (lf 3228003)) (node (lf 303139) (lf 1679437) (lf 132507192074417) (lf 117659019165736)) (node (lf 1433763) (lf 14698602707) (lf 68727732019293) (lf 1433763))) (node (node (lf 2617434119) (lf 4228276247) (lf 436900847076114464) (lf 3326241)) (node (lf 3556941843) (lf 2105521) (lf 68727060930605) (lf 10201726992)) (node (lf 99517413499013) (lf 1695823) (lf 679987) (lf 139650057355316)) (node (lf 11611185293) (lf 51682885648406) (lf 2089087) (lf 11611185293))) (node (node (lf 9740061023700435124228) (lf 1531963) (lf 1062977070576468132) (lf 3178801)) (node (lf 118207768879239) (lf 5839052807) (lf 62129856897071) (lf 1597592)) (node (lf 127004935774343) (lf 1071971074416623758) (lf 1728691) (lf 126458870415456)) (node (lf 11879702695) (lf 136354006220952) (lf 141304359002337) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 11879702673) (lf 68725987057741) (lf 3195139)) (node (lf 13892706439) (lf 1548475) (lf 9076843046387410583718) (lf 3293515)) (node (lf 103364428988556) (lf 647245) (lf 9372022478413690945710) (lf 1925155)) (node (lf 8560081976655523119240) (lf 132506252353681) (lf 8523833435) (lf 139654889193596))) (node (node (lf 9463472261) (lf 12550840499) (lf 69825364451415) (lf 3227927)) (node (lf 1543675923) (lf 1564859) (lf 15638257833) (lf 3195245)) (node (lf 1351843) (lf 6241755205) (lf 141303419117745) (lf 131952670539816)) (node (lf 1417261) (lf 6241804309) (lf 68727664902236) (lf 1417261))) (node (node (lf 13355786375) (lf 4161159190) (lf 141302345474257) (lf 3309861)) (node (lf 12147925139) (lf 1728707) (lf 16980517101) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 2007267) (lf 1925315)) (node (lf 15906218125) (lf 118211661586583) (lf 69827176546398) (lf 15906218125))) (node (node (lf 1155085) (lf 4228341787) (lf 1892455) (lf 3326269)) (node (lf 14563877015) (lf 127008023109831) (lf 69826438291503) (lf 1925272)) (node (lf 1384489) (lf 62128917192783) (lf 2072821) (lf 138553498501216)) (node (lf 11745419407) (lf 8255152219) (lf 141304358904033) (lf 11745419407)))) (node (node (node (lf 1335431) (lf 11879686289) (lf 15101305051) (lf 3293443)) (node (lf 26940249612297) (lf 16980091061) (lf 66528037642343) (lf 3178845)) (node (lf 10403111055) (lf 1679555) (lf 508967238281003088) (lf 16643981347)) (node (lf 385059) (lf 1080987069898670224) (lf 17114833147) (lf 385059))) (node (node (lf 11074183301) (lf 1482805) (lf 12913288357382577635406) (lf 3195163)) (node (lf 3422740499) (lf 2089151) (lf 16175145129) (lf 3285391)) (node (lf 1351717) (lf 14027432133) (lf 9445818464107209818288) (lf 13087703092)) (node (lf 4094009381) (lf 6174687252) (lf 141304224719069) (lf 4094009381))) (node (node (lf 13356032135) (lf 1482905) (lf 140752589619408) (lf 3309863)) (node (lf 1237015) (lf 565253) (lf 139104396091565) (lf 131951059927056)) (node (lf 2751782919) (lf 7449731087) (lf 2023651) (lf 17047249022)) (node (lf 4228259887) (lf 1108004270018969750) (lf 1153061709118619886) (lf 4228259887))) (node (node (lf 13758505101) (lf 12685107355) (lf 61029808136231) (lf 3309887)) (node (lf 972861642219094152) (lf 963883583311200390) (lf 140203907735783) (lf 17046896766)) (node (lf 26940786647049) (lf 62128917192781) (lf 16712130791) (lf 136354877866086)) (node (lf 16040452239) (lf 14832853203) (lf 141304224751841) (lf 16040452239)))) (node (node (node (lf 873787397950718084) (lf 132503030800529) (lf 16980386013) (lf 3178761)) (node (lf 114908697059465) (lf 12685058221) (lf 66527500754985) (lf 3211615)) (node (lf 12751913102) (lf 1925327) (lf 508966138500743216) (lf 17046683683)) (node (lf 1433773) (lf 745555) (lf 17114816699) (lf 1433773))) (node (node (lf 1105927) (lf 29140413874196) (lf 53332689952801) (lf 3178785)) (node (lf 12013756563) (lf 1564849) (lf 1925347) (lf 3187075)) (node (lf 10773132750418740527108) (lf 15906480325) (lf 1007699) (lf 15772057652)) (node (lf 11879686309) (lf 52232641470487) (lf 9445872513900345000124) (lf 11879686309))) (node (node (lf 2751537159) (lf 2039977) (lf 1892579) (lf 3244331)) (node (lf 10268893331) (lf 5839118407) (lf 9298240007368015970476) (lf 1245219)) (node (lf 56628003266567) (lf 14027448463) (lf 2056403) (lf 131955757547606)) (node (lf 7449468967) (lf 136903762043033) (lf 1153061708850118846) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 9224227824150620029082) (lf 495453140528185382) (lf 3227975)) (node (lf 155037179789339) (lf 4765294601) (lf 140203907735727) (lf 12080930868)) (node (lf 468400752277356552) (lf 62128917192721) (lf 16577781975) (lf 16644923512)) (node (lf 62125695688745) (lf 16846119067) (lf 17249050849) (lf 62125695688745))))) (node (node (node (node (lf 286727) (lf 11215841098488869093392) (lf 8389369947) (lf 9482770506747171700960)) (node (lf 13892722831) (lf 1423205656064114740) (lf 9076870068535266394310) (lf 3195211)) (node (lf 14832328853) (lf 57179302821896) (lf 140203773255855) (lf 15033720928)) (node (lf 128104984289445) (lf 132506252353741) (lf 8523849851) (lf 139654083887216))) (node (node (lf 2483200005) (lf 3557187603) (lf 53332690001999) (lf 3326229)) (node (lf 936845489248256140) (lf 8523341883) (lf 8121032745) (lf 3309923)) (node (lf 319523) (lf 5436448837) (lf 141303419363537) (lf 123156577386536)) (node (lf 1532079) (lf 14430134419) (lf 68727732019261) (lf 1532079))) (node (node (lf 4764917767) (lf 3422871575) (lf 53332622835744) (lf 3178789)) (node (lf 3556941829) (lf 140750240579760) (lf 1639378441600868428) (lf 10939924496)) (node (lf 12148121765) (lf 5436465223) (lf 67076786634802) (lf 14362894422)) (node (lf 15906218149) (lf 47834259308566) (lf 69827243663455) (lf 15906218149))) (node (node (lf 84122371432583) (lf 4228358203) (lf 1099005867595432100) (lf 3178813)) (node (lf 14429642899) (lf 6912794631) (lf 69826572574799) (lf 14362542166)) (node (lf 127005338427527) (lf 1712209) (lf 9224480056518695862450) (lf 15772418144)) (node (lf 11879702671) (lf 136354476007576) (lf 17249067261) (lf 11879702671)))) (node (node (node (lf 1335429) (lf 16174686383) (lf 8389369933) (lf 3227907)) (node (lf 13892968591) (lf 139100906021045) (lf 9076870068535266164902) (lf 3342667)) (node (lf 120956615032972) (lf 745551) (lf 1974385) (lf 1925283)) (node (lf 385069) (lf 1080987069898670284) (lf 8523833403) (lf 385069))) (node (node (lf 13221568645) (lf 12148170899) (lf 69825364418639) (lf 3277079)) (node (lf 3422724115) (lf 17114325179) (lf 136905372803303) (lf 3309933)) (node (lf 1368227) (lf 7315497029) (lf 9445818464107210014928) (lf 136350717116456)) (node (lf 3288703013) (lf 5570600981) (lf 68727664902204) (lf 3288703013))) (node (node (lf 13355835527) (lf 3355754518) (lf 123709823844560) (lf 3326245)) (node (lf 10268876933) (lf 1859779) (lf 16175177933) (lf 117657408552976)) (node (lf 1368103) (lf 7449731143) (lf 2007251) (lf 16107724912)) (node (lf 8707709976289488437388) (lf 1108004270019068102) (lf 69827176546366) (lf 8707709976289488437388))) (node (node (lf 9731940485) (lf 8254906427) (lf 61029808365639) (lf 3162431)) (node (lf 119307280490633) (lf 118211393151111) (lf 13503521126143398363182) (lf 16107372656)) (node (lf 26940786663461) (lf 53331750412305) (lf 16980549813) (lf 139653010145376)) (node (lf 16040452263) (lf 6376087635) (lf 17249067249) (lf 16040452263)))) (node (node (node (lf 1597575) (lf 16174686381) (lf 16980353243) (lf 3318163)) (node (lf 1771031555610981269512) (lf 1548461) (lf 7584161895) (lf 3244381)) (node (lf 10335993998) (lf 1925325) (lf 508967238281003056) (lf 16644333688)) (node (lf 483375) (lf 1080987069898653840) (lf 16980599003) (lf 483375))) (node (node (lf 13221666949) (lf 33538661720085) (lf 1843297) (lf 3277083)) (node (lf 5570224147) (lf 17114325179) (lf 1117024664621465768) (lf 3309935)) (node (lf 29140078370853) (lf 14832771277) (lf 9445818464106941382832) (lf 117659824472116)) (node (lf 7315234853) (lf 5503483924) (lf 141304224653533) (lf 7315234853))) (node (node (lf 7305658333200028598407) (lf 2039989) (lf 1153045214430691536) (lf 3326247)) (node (lf 5838659603) (lf 13758931077) (lf 16980484301) (lf 136349106503696)) (node (lf 6912548903) (lf 4058707078566841466894) (lf 2023635) (lf 123159664394326)) (node (lf 7449485359) (lf 1108003719927611542) (lf 9445881521099734106302) (lf 7449485359))) (node (node (lf 11610988677) (lf 12819325083) (lf 495453140528414790) (lf 3326271)) (node (lf 1269787) (lf 1035941177349128326) (lf 132507192058063) (lf 11274616867)) (node (lf 468400752277372964) (lf 7584096337) (lf 16712130775) (lf 138553901154406)) (node (lf 8781505959783715618958) (lf 16846135515) (lf 17249050873) (lf 8781505959783715618958)))) (node (node (node (lf 1089541) (lf 16174686353) (lf 16980353229) (lf 3211529)) (node (lf 114910844559503) (lf 139100905971885) (lf 7047274537) (lf 3318163)) (node (lf 19327623184) (lf 1794243) (lf 132507192107217) (lf 17046986878)) (node (lf 1417379) (lf 679955) (lf 16846119099) (lf 1417379))) (node (node (lf 1543577607) (lf 12685058213) (lf 53332555735073) (lf 3211553)) (node (lf 14161240211) (lf 2105535) (lf 2056427) (lf 3219847)) (node (lf 11611218085) (lf 13758931085) (lf 1007667) (lf 131953475846196)) (node (lf 11879686285) (lf 47834326425623) (lf 9445872513899808129212) (lf 11879686285))) (node (node (lf 22541129293829) (lf 2039961) (lf 15906709669) (lf 3260715)) (node (lf 118207768879251) (lf 6912860231) (lf 1957999) (lf 1335448)) (node (lf 6912532487) (lf 16040714439) (lf 2056371) (lf 136353804124246)) (node (lf 4228243471) (lf 136904298930329) (lf 1148555360443678910) (lf 4228243471))) (node (node (lf 1171471) (lf 1548349) (lf 131407277777095) (lf 3260743)) (node (lf 1269907) (lf 5436399625) (lf 132507191861423) (lf 1597603)) (node (lf 97318121824421) (lf 101553901350691461298487312) (lf 2039929) (lf 16913358972)) (node (lf 62125695688721) (lf 1126020867820241050) (lf 141303956250849) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17423c7c2e30785 0xe6c1e247918b0e 0x16b429e83b28f27 0x1e5e15981aa8f2b) (w 0x14f42e842af855e 0x170c2a585be8f33 0x170e2bd83ce8b7f 0x1e6e23d8543049d)) (q (w 0x1196232854d08d5 0xaa4235c1510495 0x191c32e813b0336 0x1824307860b0c22) (w 0x7d4048479d8016 0x1e8627085ce8f3f 0x1e8e2ab855d0ba9 0x9323d2c5450789))) (q (q (w 0xe6c1da47a78446 0x1eae2bd83d28f53 0x1eb606e80e10039 0xf461e8855707a9) (w 0xf562fb86030ed9 0xab615682b10355 0x1ebe2ca85e70b79 0x1ec62f585f70f19)) (q (w 0x1cba3d9c6bf0d0d 0x1eba3dac25f04b6 0xf0a3dbc2950ade 0x17c422847b98736) (w 0x1ef624a851a8f77 0x1e2a3dfc2b50bb1 0x1ec63d887890bce 0x1bc23e0c4cd08c1)))) (q (q (q (w 0x1f0e3da86e104ba 0xf0c3e2c53d0b99 0x95412986e08f8f 0x1f2e2ca85ba8f93) (w 0x36a31ac6bf0c69 0x8440d547cd8c56 0x77c0ed824a8f9f 0x1f46111823c83b7)) (q (w 0x18c23e9c4cd0b7d 0x96c39046178c2e 0x1a7c346463184aa 0x1f560cd83110cc2) (w 0xd461a883550f8d 0x15bc1aac2950b79 0x66c30d86628f8f 0x1f5e15a811c8cc7))) (q (q (w 0x18b23ecc5990355 0x19c6338862d8d76 0x72319c61b0c65 0x16fa3a8c7170ea2) (w 0xeda3edc41f09a6 0x102c37947dd8736 0x1f862c685d08fbf 0x14c23f1c59707fd)) (q (w 0x15141db47e5899a 0x1986330819a8fcf 0x1f1a3f4c3f908a1 0x40c08b47eb883a) (w 0x1c0c3a387ac8fdb 0x69c11947ad81c6 0x4bc12e825702d2 0x1fc62c385b08fdf))))) (q (q (q (q (w 0x1fce19a833908c1 0x1f0a2cfc59f0acd 0x10a41e147f582da 0xc0a3fcc6f50fef) (w 0xa9412547fb85a2 0x1ffe111824a8ffb 0x472400c5950ba9 0x2016127880381aa)) (q (w 0x18c36248078446 0x202e35d860e9013 0x1372406c00b0cba 0x203e2308467038e) (w 0xa3e147829f0355 0xc44005880b0d11 0x202e0a7824e853f 0xc0a408c2230471))) (q (q (w 0xe6c3fb4813894a 0x205e16883b2902b 0x1bcc20586ed101e 0xe6c40a86f50bd2) (w 0x1fe240ac2db0ad6 0xbd418988150bc2 0xb6c16583bb0736 0x1fe6241848100aa)) (q (w 0x165c081841707fd 0xb2c1918815874a 0x1fe437382ed0dda 0xb4426b84609033) (w 0x207626b84629037 0xb6c40986e10302 0x206c2b484830902 0x15a424184811032)))) (q (q (q (w 0x6062f986ef06ee 0xa8e14882a30355 0x16b230cc61b0c31 0xff42d0461b8982) (w 0x2ec1e687ef0ace 0x17ac02a811b023a 0x15d40d381ed03d6 0x60437386ed0906)) (q (w 0x15409781690ff2 0x16b205dc56b04ba 0xddc22041818b0e 0xf362cb8566834f) (w 0x15d4241c3e30b05 0xeec05d8481086e 0x14fc12547ef8ad6 0x204e20587f08ff3))) (q (q (w 0x47240cc377088d 0x9740b481ed03d6 0x160c1e58055025e 0x12042ba87ef0dce) (w 0x1fd205dc56b0176 0xb2c17a47ef8afe 0x1fd62b5858285eb 0x14ba40dc3770891)) (q (w 0x1772297c5370382 0x207e2ba8485056a 0x60e0f2818302d1 0xc22410c59d0355) (w 0x93a411c4a506ee 0x183c00548258446 0x15ac230460f8c22 0x7ac0f282c68c23)))))) (q (q (q (q (q (w 0x20a60808118904f 0x167a415c27f0b61 0xcbc2d6459f874a 0x182c35584c8905b) (w 0x6aa417c3110d0a 0xa942e7483182c6 0x2036406819a9067 0xc0a41ac2230475)) (q (w 0x19740cd483786ee 0x20e62a1824a8cbb 0x20ee1da853d0b59 0x6aa344c6890621) (w 0x16c2145c29d0516 0x20fe1d9883d8a7a 0x8ca420c4db08c5 0x1bc08940bd817a))) (q (q (w 0x210e26c84628467 0x2a422c4090765 0x462304c60b0c12 0x12fc410460b81fe) (w 0x211e08183229043 0x60a424c5950bad 0xb6c4114183825e 0x8ec29f85b09097)) (q (w 0x213e06a824e909b 0x214639284290e65 0x2ea429c2b70bbd 0x1a405140bb84be) (w 0x215e076811c90ab 0x9ee13d82790acd 0x216626282830b5d 0x1ece18887b30d39)))) (q (q (q (w 0x1bc42a485b886a 0x214e2ce885290ab 0x1fd242ec0ff022d 0x5a23fac76f07be) (w 0x1fd42ee81eb04c2 0x1bd2130c055025e 0x121405d8261103e 0x211a130c5750902)) (q (w 0xb2c08e811906c2 0x119c19e84628903 0x2ec301876e890b 0xdec28e47f584c2) (w 0x9842f587f4903f 0x14dc19c853084c3 0x211e17683e28feb 0x123242fc4e10b99))) (q (q (w 0x21862ba84ab08ba 0x6aa431c3a5079d 0x142a432c28d052e 0x714089486786be) (w 0x13ac27687d4838b 0x21ae2a0847a90d3 0xeca436c15708f9 0x161c2e6486f85f2)) (q (w 0x21ce1c0845490e3 0x124243ac41508a1 0x21e626f887785b6 0x18c43dc37b0615) (w 0x21fe43583c690fb 0x16f2440c6050a61 0x40413e4883883a 0x2216260846884fb))))) (q (q (q (q (w 0x1faa443c4cd0b75 0x138443847eb8bfa 0x222e24884b69113 0x2a446c57d0921) (w 0x18c18546198c32 0x224617183c6911f 0x146a449c2e308f9 0x14d244ac37b09c2)) (q (w 0x138428b4897899e 0x13042c285c09133 0x1b1410286ee9137 0x227e2708892913b) (w 0x16ea450c8210bad 0x117424348a38ada 0x229e2c385ce914b 0x17742ec84fd1041))) (q (q (w 0x13d442987971153 0x156c23447978af2 0x6ac15b85d89157 0x154c2ee48ad9042) (w 0xd8c3cf45db8bb6 0x168625f85a08bbb 0x1422286c4bb0a19 0xb2c17b45098976)) (q (w 0xea616683a885ef 0x5a216cc2c905b1 0x4bc0b54169825e 0x142e25d850a82d7) (w 0x53226ec4b909b9 0x9e405e414d825a 0x9e625d8866817b 0x4ea0b0c12702c1)))) (q (q (q (w 0x49409e413b824a 0x1e7e2b6881c827b 0xd4240ec56d1085 0x125c44f4351885e) (w 0x219e24b88949087 0x2a3cec1250f39 0x183400546158c2a 0x2e309800a8c1b)) (q (w 0x66a309c6590335 0x197c0cd46598cb6 0x196e34283108337 0xc4232fc6870621) (w 0x1a3418846858d16 0xc4634783108d0f 0x116a345c6a508b5 0x1a8c22d468d8d52))) (q (q (w 0x116e353845a8d1f 0x164a351c6c30b25 0x1af433745938d82 0x18a635e86288cdf) (w 0x196a309c6bd0c25 0x1afc324465b8d7a 0x1a9635f86ac8c93 0x1962306c6bf0c19)) (q (w 0x1afc32f46598d7e 0x1a3e35f868e8cbf 0x192a312c6bb0c49 0x1aec329464b8d76) (w 0x19f635d867c8ca7 0x19fa345c6bb0d15 0x1ad4005467f8d6a 0x66e35a819a8017))))))) (q (q (q (q (q (q (w 0x18e2342c6b50d09 0x1a7c32146398d3e 0x1a0634f86808c87 0x1a1a30ac69f0c29) (w 0x19e433b46878d3e 0x193e33c864e8cef 0x195a31dc6790c75 0x19e431346578cf2)) (q (w 0x19b633c866c8c4f 0x72322c6790c89 0xc6400e46798e9a 0xb36166801c8633) (w 0x72164c2c90039 0xb3c00e42cb8596 0xc5618a801c859f 0x7218fc31f0039))) (q (q (w 0x1d4c00e469f8e46 0x1aa63aa801c8d4f 0x72356c74f0039 0x1d2c00e46b58e8e) (w 0x1af6372801c8d77 0x7235fc7490039 0x1b3400e46c18e6a 0x6e00d8322803b)) (q (w 0xc8a361c6ff0645 0x5c19140118022 0xc8e38786c2802f 0x2f233cc70f0cf1) (w 0x4cc16740bd8262 0x1a36095868c859f 0x1a3a22dc12b08b5 0x4ac345468f8256)))) (q (q (q (w 0x1a7e37c869e8d17 0x1aa2353c71b0d4d 0x1c4c35646a98e3e 0x1ad638186b48d5b) (w 0x1af235dc70b0d75 0x1c1c35f46bd8dbe 0x1b0637e86c08d7f 0x21f200ec6c70039)) (q (w 0x89440646c3894a 0x6c3a846c7844e 0x1b363be8011002e 0x183a372c2e30e75) (w 0xf141e483a305ca 0x1cfc270873a8dff 0x1cd6250881e8e47 0xa7e1cf839d053d))) (q (q (w 0x8ea3a3c3770615 0x7043ec47498fce 0x17620e0c5bf0b7a 0x8340d5474b8b2a) (w 0x10943f0474d842a 0xdb41ba83108e9f 0x2ce05980fa8ea7 0x5da07dc22d04f9)) (q (w 0x3023aac127024a 0x3fc11783a701ce 0x1d3436b422f819a 0x132a3ecc7170efa) (w 0x9323f3c6870d5e 0x100c1d9480d8456 0x100c2128442903f 0x22562bd874a90fb))))) (q (q (q (q (w 0x225244fc0830239 0x11ea44ac5e7056a 0x226c2e648af82ae 0x554127489b8a2a) (w 0x4400b86a89163 0x179c3a548b38f02 0x22de2608514916b 0x227a45cc2b5058d)) (q (w 0x1cc050489f81d2 0x22f61ba84489177 0x22fe2f382b50e95 0xa12460c4e10a29) (w 0x9ac30988c38cce 0x231e1a081ce918b 0x19ca464c5890ea5 0x232e13382ab0336))) (q (q (w 0x23162d988c50b59 0x151a466c2a5058d 0x162c2d848cf8452 0x234e2bd85de91a3) (w 0x23560ea81d70b9d 0x235e0ea81d70ba5 0x23523e5c5e70f95 0x1fe60ea81d30ff2)) (q (w 0x1a4246cc5ef1171 0x178c40046918cb6 0x23762a1847a91b7 0x5e246fc1d50495) (w 0x16ca470c127024a 0x11c23d48e38362 0x239e1a9847691cb 0xaaa472c04511c9)))) (q (q (q (w 0x13d429b48e984de 0x23b62c785d091d7 0x23be2f385fb0f0d 0x23bc3c285ef0f19) (w 0x23c627a85da91df 0x10ac223834b0b99 0x23d601c82c891e7 0x238a47bc02702f1)) (q (w 0x4b447a48e38366 0x35416d83d091eb 0x23ee21585d091f3 0xd9247ec58f0b9d) (w 0x21c1c284f705da 0xc9c195879491ff 0x22a410b82c69203 0x20ba481c5ef056a))) (q (q (w 0x1ae427749058372 0x24262c485b0920f 0x6c00880170d69 0xe741d9490b8eb6) (w 0x17bc15788a8921b 0x83c15788a0921f 0x176a450c5ef042e 0x87c1634911856a)) (q (w 0x22604480a89227 0x16ea053c06f014d 0x156c24449158b32 0x12bc2f484f50baa) (w 0x17542ad8486922f 0x12bc48b84f50176 0xae445449178bd2 0x10ac21286869233)))))) (q (q (q (q (q (w 0x10ac21286889237 0x207e1ce881e923b 0x22ce3c0801b1165 0x247e10b820f0355) (w 0x1ab2490c67b05d5 0x248e3bd801b002e 0xc8a492c1030219 0xb3c1658131079a)) (q (w 0x121c0f781688263 0x7cc2844927891a 0x24ae1d382cc9253 0x282496c0750225) (w 0xd34223492f8106 0x239a498c3690606 0x57c12748e785be 0x177c26f84789267))) (q (q (w 0x24d62d885850a76 0x171424382610911 0xd7c17b42618ae6 0x24223fc47f126f) (w 0x24e608c811703e2 0x228249dc3a90acd 0xf4a450c57909ea 0x119249ec3db01c6)) (q (w 0x13642dd493f8982 0x250e2f388489283 0x22121bec37d0a39 0xb7c23b494585a2) (w 0x13343e5494789c6 0x1ca24a4c56f052a 0x1554233494b8936 0x21ac3c7494d8a92)))) (q (q (q (w 0x13440a3846290d7 0x2546250872c929f 0x2ee24380bb0911 0x18424a9c45d08c5) (w 0x2824aac4ab08ba 0x255e0b4808503ca 0x2ea4acc1f90a2d 0x2ee2ba84ab08ba)) (q (w 0xd5a4adc4e70b99 0xd4627382dd06a2 0xed21abc5eb0bb1 0x92a1f7c3eb07de) (w 0x151a4aec1270252 0x13f42ed495f8446 0x258e0fa811c92c3 0x15b42de49658bb6))) (q (q (w 0x114a4b4c27f12cf 0x23c08e496b871a 0x15e427a85d4811f 0x25be1b3844e92db) (w 0x25c6266856d0b71 0x5324b9c17f0911 0xa6c2df4975838e 0x114a4bcc4cd12ef)) (q (w 0x13ec2ed497b8c0a 0x25fe14c85ba92fb 0x260626c856d0b2a 0x3d24c1c64b0275) (w 0xb60678113005a 0x220a4c2c38308a9 0x15d42c145f58bea 0x261e25585829107))))) (q (q (q (q (w 0x26261e7805307a5 0xf424c5c41b08a1 0x3a41eb498d85de 0xf642ff8582931f) (w 0x133423145ff8aee 0x15d42b589869323 0xea61fd83a89327 0x176211fc23f08c5)) (q (w 0x26221fdc5d51252 0x229a494c5530aba 0x14a4163499589c2 0x245626689148a53) (w 0x119a4c6c0e51319 0x17f41aa499788ba 0x221e2b6888686ab 0x176a4ccc59b07fd))) (q (q (w 0x106c227499b86b6 0x267e0e584dc933b 0x26221ffc41507fd 0x18b406d49a1874a) (w 0x26962ca88869347 0xe2c4d3c0750155 0x26ae15087d29353 0x26b629c835b0a61)) (q (w 0xeca27fc4ff0a61 0xe941e949af8816 0x119c4ba84609363 0x1f024d9c54f0ac2) (w 0x17e43e947c18ada 0x13342f185b88bf3 0x93a4dac56d0b2a 0xadc07d47a58f4a)))) (q (q (q (w 0xf4c179892a81f7 0x1f3a495c57d07a2 0xe6c1e347cf8412 0x26e62bc8486936f) (w 0x1224245857d05e9 0xcc41f583109377 0xa9c15487d4937b 0x270601c814c937f)) (q (w 0x156c23186110386 0x17cc26687d30b72 0x251e24b89469387 0x271614d85fb0b7d) (w 0x271e06280c70c31 0x1af241fc40b107d 0x1bb400880170036 0x104c1d287e29393))) (q (q (w 0x126c25087728fc7 0x9ce13981aa9397 0x248e3bd80111245 0x16bc01386191379) (w 0x26f611c85b10476 0x218a363c6c70475 0x198c48348638af6 0x173415482a70696)) (q (w 0xa0c2d849cd8ba2 0x27461d88834939f 0x156c163827d0f9d 0x22c409d45638ac6) (w 0x197430a864b01b2 0x6dc2d948b18cc2 0x7d41b1850893a7 0xa0c4e9823893ab)))))))) (q (q (q (q (q (q (q (w 0x93c02483c693a7 0xb8c23d404981b2 0x27661cd854693af 0x93a4edc4290f25) (w 0x3544eec129024e 0x4ac09389d693bf 0x2786102875493af 0xf124f1c5f10e09)) (q (w 0x7e416347c58f8a 0x21224f3c75513cb 0xc0a424c4f50af2 0x127438449e9865e) (w 0x27b619e82d893d7 0x27be2ef855d07ad 0x2766095812913b1 0x17324f8c05902f1))) (q (q (w 0x1ea24f9c5870852 0x15e42ec49f58816 0x27e612a86dc93ef 0x27ee24583591375) (w 0x151a4fec2f90881 0xd7c17a49ff873a 0x1bda501c4891403 0x27ae10d88a113d6)) (q (w 0x2362502c4f504c1 0x161c13f871d13d6 0x48c09489d90472 0x27e437d81250e1a) (w 0x1762091c4a10e22 0xb741e1842713c6 0x15e433982d30d0a 0x1c7415587090766)))) (q (q (q (w 0x161c2c489d70b52 0x48c4ec82390b0a 0x97c38a895d054a 0x6640ca81250252) (w 0x1b741cd89f90df6 0x1c3620088168247 0x133422e85b908c2 0x127438887090ada)) (q (w 0x8e2384c4930946 0x1bec092812912d2 0x1c6420e85fd13f2 0x4a42a385850246) (w 0x3d238ec39b0256 0x1c244f3481787c2 0x278408f84468e13 0x17ec38884a30ea6))) (q (q (w 0xaac214858d0e12 0x19ac336866f0c86 0x257415282890cce 0x6640ca81910dee) (w 0x151c2c281230e32 0x49411c827f0256 0xe6c4fc86fb0e0a 0x48e09487150e3a)) (q (w 0x48a337c4091179 0x8f2091c6dd04b6 0x27e437d81250252 0x1c7612f86dc8e13) (w 0x16342a341238246 0x25a62578a04917b 0x14c429c835b0a19 0x276612d86f693af))))) (q (q (q (q (w 0x107c4f0c03905b1 0x15b42df846308c2 0xa9413f89e493c7 0x221c2ad89e293cf) (w 0x1f6e14d87da93c7 0x25724f5c9e712b9 0x281610d82c7054a 0x25744f384a70ea9)) (q (w 0x8e413f8a050dee 0x1c7438a81250252 0x5da3aac9f90df6 0x96c37b84a313d6) (w 0x1c4409281270472 0x4a44fc86fb0eaa 0x1c4636e871d0e2a 0x2f408185a10acd))) (q (q (w 0x36c4ee427b84f6 0x1d560918009000e 0x64414486670c52 0x4a411c85a30332) (w 0x18a64fc86fb024a 0x1c7438a84a713b1 0x172c23c82ea93b3 0xc3448084410606)) (q (w 0x18bc352867f0992 0x49c4ae87550c56 0x16b40918191000e 0x4ac2a383af0816) (w 0x276438481290b0e 0x1c742e286070a1e 0x1c1438c87110dba 0x36c33882aa824f)))) (q (q (q (w 0x2400389dd12ba 0x49c0918199032a 0x1c0436e83db0c52 0x96c36e40078246) (w 0x1b744ef80f48013 0x30c4708059000e 0x4a400486f7047a 0x129c09289f90df6)) (q (w 0x1c7438a80090dee 0x262f38980800f 0x1f6a091c5e31091 0x87c46c41258bf6) (w 0x4a62bc8916824f 0x2452095c57306ad 0x15bc1aa41918ada 0x6662b589c2832b))) (q (q (w 0x158a1a8c42f06a1 0xc4c1ca43558266 0x15542474357872e 0x12cc0cc43958916) (w 0xe5e214878e8333 0xd521a8c36b06a1 0x10241884355897a 0x129c4a5448b8806)) (q (w 0x158e3468546891f 0xb8c06b82450c32 0xf0c1e2879105ca 0xe6c16a83c5800e) (w 0x2002314c39b0766 0x17b44b546718bca 0x1a960ab824e8cff 0x1b762f984cd13c5)))))) (q (q (q (q (q (w 0x278237bc33d0b7d 0xf9422846fb8676 0x99c134824a8e03 0x75441c84788e0b) (w 0x179c4fb470983ae 0x179c4bb47118b2a 0x1c662a083b48e2b 0x1c7632f869d0865)) (q (w 0x1d562bd83a507ad 0x1f6e06b822b049d 0x20e6207882d0765 0x322279c1dd09e5) (w 0x212600386090c46 0xb743dc83490611 0x24060d7813c91c3 0x2456101820106fd))) (q (q (w 0x7248bc5030bbd 0x1b4c00b80110036 0x17862f088008da7 0x21224a5c40b0881) (w 0xa7a4aec0d701b2 0x130c1da83b905aa 0xf5a4b5c0070b56 0x106c22949818af6)) (q (w 0x77428d49c3870e 0x14f44ad41d383a6 0x146c0d987e692b7 0x72413949d98a2a) (w 0x45c087811103e2 0x11406d41c98232 0xf42139c24d0496 0x1f52025c04b009a)))) (q (q (q (w 0x2776003842d085e 0x277e1c483830021 0x278e22383290885 0x1822434c00710d1) (w 0x1c0054609800e 0x1836003860c8017 0x186214fc007053d 0x1c3074619800e)) (q (w 0x185600386148c1f 0x198a330c0070cc1 0x1c32e4663800e 0x184e00386128cbb) (w 0x66a32cc0070cb1 0x1c37f419b800e 0x231600388c48dff 0x232a3eac0070fa9))) (q (q (w 0x1c4e648cb800e 0x26fe00389be939b 0x26f2363c0070d8d 0x1c4e349bd800e) (w 0x1e00388b0938f 0x22c606580cf0ea1 0x195630a865502c1 0x19324f3c6150cc1)) (q (w 0x17824f5c13b0c2a 0xddc28d45e18ae6 0x4400b86be93ef 0xc424fcc7670036) (w 0x105c4e44a058c32 0x150c23c4a07883e 0x282e0ab8a09849e 0xb1c37784c112b1))))) (q (q (q (q (w 0x15bc3e585e709be 0x25243778495052a 0x1bac45a85730de2 0x25262f385db0e22) (w 0x1bb44a48009055d 0xaa43ff49498dbe 0xcec37b495982b6 0x115e1ed84568def)) (q (w 0x72e0e681cb0225 0x3d20e6c12f1061 0xf42025c0e50096 0x27aa418c92b05ee) (w 0x283611c823b004e 0x1a43a680710141 0xbdc27a839280e3 0x7743ff4a0f86b2))) (q (q (w 0x101c4df87d5114e 0x28461418281081e 0x139c2e683490a29 0x574276847c9427) (w 0x1a244e3868b05ca 0xf0a0aec7d50622 0x1a3250ac42f05ba 0x285e17182e5138e)) (q (w 0x1a2250cc0ad1091 0x13ba50dc4270846 0xce422741d783ae 0xb4c50243418682) (w 0x21de0a78876943b 0x287e3bd821b0e55 0x228e25c84bf1145 0x288623089e108c5)))) (q (q (q (w 0x288e25384a1143d 0x25ca512c4a90911 0x61e25e84bb030e 0x25ce2448055090d) (w 0x1a22513c4bd0976 0xbcc4c74a298d16 0x28ae0ab824a931f 0x28b62c384290c51)) (q (w 0x287a515c2231455 0x270250fc495093a 0x12cc308846304ae 0x12f425c81a30ad6) (w 0x28c60ab817a945f 0xc74369872b00c6 0x87c0fc83170642 0x287e517877d143e))) (q (q (w 0x176a517c29b1145 0x54c4494a338976 0x161c2e6849913ba 0xf6c4e4489389c2) (w 0x16c413388931216 0xd9c22a84530802 0x226428d84c3098a 0x1e042708587132a)) (q (w 0xc8418e83171466 0x224e395877b0932 0x28d624c84e113ed 0x27e451a85db0f01) (w 0xb04451877f1126 0xc7418b84bb03f2 0x287c3bd82bd0642 0x1f52449c2c50e56))))))) (q (q (q (q (q (q (w 0x97c4e44a1f898a 0xc8418e8317146f 0x28ee0ab88249473 0x1ef251ec2810cc1) (w 0x118a51fc4e106f6 0x1e042eb8a418a92 0x61412e877d147e 0x12fc0fc82c50316)) (q (w 0xaf425e84b90976 0xc8418e82190da6 0x224c10d877b062e 0x28fe14088349127) (w 0x290e25d84bf11a5 0x27222ebc5790bad 0x291618b831d0642 0xb62523c2a7000d))) (q (q (w 0x29042444a49806e 0x5ec0be814f026a 0x11842a481869497 0x61e25e84b908ca) (w 0x7e451180631495 0x1cac10f86d30972 0x291412f877d0436 0xc8425e88930ee2)) (q (w 0x292e25d8317063a 0x293623189c108c1 0x152425e84b90346 0x288c3be4a4f8912) (w 0x2902511ca4504be 0xb6c1ca848702fe 0x61c168837b0606 0x1dc425e84b90976)))) (q (q (q (w 0xc7410c86d31126 0x1dec51183170642 0x289c0b4417f9496 0x5dc09a84630a92) (w 0x1cac25c81a9029e 0x288c0bf8a4f097a 0x1dc425e84bb03f2 0x151a0bfc2351126)) (q (w 0x198434686150746 0x8e414182810cc6 0x27720c3c17100c2 0x2b41e2824d054e) (w 0x1e4210cc5870746 0x86400389bd054e 0x8dc3f885af0662 0x151a10cc5870446))) (q (q (w 0x19741d183c58d16 0x86411d82810f3a 0x61c0be81370272 0x228c3bf83510b0e) (w 0x1cac249815102aa 0xaa452341878446 0x92c3ed81370272 0x1cac249818702ee)) (q (w 0x2dc1e241878446 0xaa4153879d0cba 0x92c09b813900ba 0x88c0bb817b049e) (w 0xe8e1ed84548433 0xc2441183670ece 0x1a2c0588546878b 0xa04330865d0c2a))))) (q (q (q (q (w 0x1843e882390506 0x5440aa83c502e2 0x228c3bf85870432 0x242c2be849105b6) (w 0xc5c25d81f9030e 0x1dc425e8321063a 0x2c6111872b0926 0x2c40c3c4a90ef5)) (q (w 0xb1416085d70f02 0x1dc415e84bb097e 0x2c60bf8a451126 0x8621e2c5c90a8d) (w 0x228c3c0877f0b0e 0x53c16282c10bae 0x12fc0fc872b0162 0x224c3b882bd0976))) (q (q (w 0x250a058c17f0926 0x12b405842198af2 0x2c6449877102fe 0x5fe029804f0239) (w 0x1cf2160c2551489 0xbd2058c2c10162 0x186434145d787b2 0x1b4e30687cc8d07)) (q (w 0x21fa3e6c2e310d5 0x1f32174c2e901b2 0x32c33c47cd82ae 0x162420385ac90d7) (w 0x55c46e824a90ff 0x228e2c385ae9127 0x1102421c1571085 0x288e1bb88dd8852)))) (q (q (q (w 0x474513c04f05ed 0xad45194a4187a2 0x8ea522c5ef1467 0x89411c4a4784fe) (w 0x10ac27585cc9497 0x2946203890c949f 0xdfa529c6130d55 0x17f4517437f8d22)) (q (w 0x28be11585468d23 0x100452ac29b0b81 0x19740aa860e94af 0x23f615388fc94b3) (w 0x176a519c5f11465 0xfac2d64a5b8be2 0x6c43ea4a5d8b12 0x146c0d9851494bf))) (q (q (w 0x1a1434c841094c3 0x1a6620484488d0b 0x12f425c856d08d1 0x9b613680fc94c7) (w 0x130c2d683290a29 0xd241a6830294cb 0x29a61cd883894cf 0x25da535c58f0f41)) (q (w 0x28aa4bbc5fd083a 0x18543ce845b054e 0xe6c06285470092 0x29b62c380270446) (w 0x29b4537c25b0e55 0x20d42d78239036e 0x1dfc11185870dda 0x29b6160873d0d22)))))) (q (q (q (q (q (w 0x1ea4314842d02b9 0x29a42a38a151422 0xa0c11185870736 0x576160873d0502) (w 0x16433087f902f9 0x31406380f50c2a 0x1fe637680c3046e 0x1a443bf815d14d9)) (q (w 0x284607186ec82bb 0x3d41c980691061 0x1144227804b0c0a 0x16c441a84010186) (w 0xf6c18e83170e1e 0x5544f84a6d8dda 0x30c11b87f901ea 0xa940bf47f98dda))) (q (q (w 0x24ac33c87711456 0x1bb438780cf0196 0xf4a4f8ca1107a2 0xbc2be84690a9e) (w 0x1c3c09a883105ee 0xf4425e84b9063a 0x1c3c3fc87d08e1f 0xf6c4f8804b01ea)) (q (w 0xb0439e8a110dda 0x29b4141828114de 0x161c0ae875b1422 0xb0439e86910efe) (w 0x1d9a0aec7670dda 0x5760ae87811466 0x1dea348c1af0471 0x12e425d84a11102)))) (q (q (q (w 0x1d9c51c877d0162 0x288a0aec15d0926 0x14ec23c470f8802 0x1fe6270885f0ecf) (w 0x199e30986670511 0x80c0bb82490f25 0x181c2d18667026e 0x10dc058827f058e)) (q (w 0x1cf451c815d0852 0xaa415382a50582 0x1bfa303c50f0f02 0x4dc003865d01ae) (w 0x10a441a8239004e 0xaa4153822302ba 0x47c03183088dff 0x2734277844705ba))) (q (q (w 0x1ae43e6815d0852 0xa0c33086630c86 0x17ec3bf858713e6 0x9fc30382c70ef6) (w 0xa9415382a90dfe 0x5743c084290162 0x288a303c2c10e7a 0x57425c84bf14ae)) (q (w 0xe542488549030e 0x53c3fb877105b6 0x1ffc3cc8a2b0efe 0x12f425d86070f22) (w 0x1cf40ae87810852 0x124225cc72b0582 0x96c25c46078a92 0xb0439e44b98dda))))) (q (q (q (q (w 0x1fde14d82c68dff 0x183a418c0b10bce 0x27dc0ae488181b2 0x27c6205815c939b) (w 0x27c422088c90b61 0x1f6c3d280d90c32 0x212c24848c982ba 0x55c0b887710af2)) (q (w 0x8e409c88c9029e 0x88c25c84bd0976 0x2732425c15d0dfe 0x171446581fd03c2) (w 0x17c0be48c98972 0x185408f8139040a 0x54432c86610c7e 0x93412580d901ae))) (q (q (w 0x212c14082831192 0x26f202fc6ff0446 0x14ec0f089bd9196 0x93c1e0847b08fa) (w 0x28ac0ab82e90fb6 0x177c4e985790ee2 0x12fc02f84270876 0x1bfc11185c50976)) (q (w 0x198a02fc15d0972 0xa0414188c908d6 0x212c202836d0622 0x88c221844713c6) (w 0x26f21b6c15d0dfe 0x11f429d81e110b2 0x1f6c12783c108f6 0x1dc4515815705d2)))) (q (q (q (w 0xdb421385df0af2 0xad4418877f00be 0x171425d84bf0ef6 0x57437f872b0446) (w 0x291425c405f8972 0x96c376405f80be 0x197202fc05f06db 0x78423c44059306)) (q (w 0x2c317446b83b2 0x208c0c344b984e6 0x15f4248848905b6 0x12ec0a781570ee2) (w 0x17c3ad815d097a 0x12ee20585b0830f 0xf5a25ec1b90a39 0x33c43544bf8aca))) (q (q (w 0x290c3ad462f8dda 0x17ec21046ff80be 0x1a40558113071e 0x18bc33c809100de) (w 0xc8418e83170352 0x1bb40ae84370162 0x44c53184208353 0xb6403e83d101e2)) (q (w 0x340bf8083029a 0x46408e80ff0352 0xc8418b81a3058e 0x17c3ad84370162) (w 0x2c637682c102ba 0x5c411e80c50971 0x1ffc0aa818700c2 0x61e111805f054a))))))))) (q (q (q (q (q (q (q (q (w 0x9fc14d88130efd 0x61c37f80b10f02 0xb0439e815d0e56 0x17c3ad80e306da) (w 0x129c395405f8dda 0x17e51c877d00be 0x17a058c0c70c1d 0xd2428d405f86da)) (q (w 0x11c50c415d86a6 0xe6c3c983c3030f 0x6a6015817c8347 0x21c2160c3ed0a8d) (w 0x10bc1e18317869e 0xc861878410863b 0x1faa1b6c4071211 0xad4388462f8b2a))) (q (q (w 0x17042c285cc8cf3 0x2ce05982708ddb 0x151a138c4e113b1 0x24040bd45938b26) (w 0xb4c18846ff82f2 0xeda395c3b30e23 0xa5c454473d85aa 0x29a4188475b9206)) (q (w 0x1dc6216842f0b0e 0x1dee2fe841d0e01 0x1ba437a862f0de5 0x209c248462f8dc6) (w 0x217c2e686eb09be 0x1f4c26c86ef0356 0x156c2c285990b7e 0xa540ca85fd0aa6)))) (q (q (q (w 0x1b7c1cd83c305b6 0x17c4380477d80be 0x151c12386fe8eff 0x1e06346864d07da) (w 0x1fae16a82dd1409 0x204e10184cb0a29 0x1fac30c86150f01 0xb8c17e839b05aa)) (q (w 0x1e06196804701ae 0x6a2418c26b0a8d 0xd3c45b41a9804a 0x252437a4347868e) (w 0x1e4a425c6e30de6 0xedc1cd83c30f02 0x146a3c0c39b076a 0x23da409c34f1026))) (q (q (w 0x9c0be486b8042 0x95437a48b78042 0x1bbc2f187c69193 0x1ba247bc6f50b2a) (w 0x1e423bec2550efa 0x9540bc86f30492 0x68c01080270efa 0x8d43c987810802)) (q (w 0x7ee0fd865c8efb 0x1bfc3f582490fc1 0x11c30a864d05a6 0x24063c9839b0786) (w 0xecc1e18029030d 0x1e040c3c39b0f26 0x1df63be82351207 0xd3c484c58d0621))))) (q (q (q (q (w 0x1f824a4c5d30ba2 0x4dc3ce87eb054e 0x11c11180d70fa2 0xedc19687930786) (w 0x22f23f0c39b076a 0xe6c16987eb142e 0xbf44804983818a 0x2b4014839b0786)) (q (w 0x1b02480c7810f26 0x44415680ff002a 0x25dc14d82c70396 0x68c00f88b703f2) (w 0x17f448083b30802 0xe6c3c087390186 0x1f8200fc05f0efa 0x260a3f0c7d10272))) (q (q (w 0xa9c47649018446 0x88c09b879c91db 0x151c2c28966937b 0x6c40bb81570d1a) (w 0x26f411c827f0512 0x24041d9840111da 0x271c30786690446 0x17f43f080c7018a)) (q (w 0x1e4c1cd83c3008e 0x205a480c01f0b46 0xa240d8817d00b2 0x88c47689bd0472) (w 0x31c062860f0cd2 0x240437487e10186 0xeec2bf85a3003e 0xe6c1e1804701aa)))) (q (q (q (w 0x1864346401f8f26 0x9142a3846f10d6 0x161c3c888710492 0x1df43c08743015a) (w 0x1e4c1cd83c3008e 0xaa432e446f803e 0x15a3bec7910506 0x3fc03786a70106)) (q (w 0x1b6420081110226 0x53c17e80630766 0x6c40be817700b2 0x8e413f877d0512) (w 0x183c33488ed137a 0x35c3f080c3018e 0x11c00f846f0446 0x1e4c06a83c305b6))) (q (q (w 0x1adc0eb401f8736 0x163c33186870406 0x174c2e88949069e 0x235c12481570812) (w 0x22dc0bc83b3103e 0x68c0108029004e 0xe6c1e187930f02 0x19b41444057803e)) (q (w 0x6c40bb446f8916 0x288a46bc2490512 0x5441a784ef0812 0x28ac3ff85d31292) (w 0x26f411c877d11ae 0x183c35c866911da 0x35c3f080c7138e 0xf0c02380570446)))))) (q (q (q (q (q (w 0x7e00f87930736 0x7f40bd81dd0a31 0x13d422e89b880af 0x5c048477d8952) (w 0x4741c0838d070e 0x196a1c6c05f08a6 0xcb4208869505ba 0xb741718a288fc3)) (q (w 0x16a4480c54711af 0x164a4a4c32d0fc2 0x164e16e88d70d0e 0x19724e6c45b0a8d) (w 0x1a224f1c20303fa 0x7ea4f8c40f080e 0xa0452541fb8402 0xc8618683208403))) (q (q (w 0xcb43f5845b0581 0xe6c11183b5076e 0x5c418542c185c6 0x9ac35149f38ffe) (w 0x5da519c3ed1423 0x5da51cc70513c6 0x4e43e84a4382a2 0x18541604a45818e)) (q (w 0x9bc4f942c1948a 0xfb420886a30652 0x5ea1f6c69b0762 0x1c0a887ff03aa) (w 0xbf416983110b22 0xe6c09b83ed0766 0x5f21f6c2dd0446 0xa241d981b105fa)))) (q (q (q (w 0xfb411c826b1466 0x1caa135c2230736 0x151c13589f10b12 0x19a41cd8223142e) (w 0x2914307861905ba 0x9ae06b80d90582 0x1efa040c1df0101 0x9bc2a341df8af2)) (q (w 0x1ba412a87388583 0x77e2f881de87db 0xf0c13581a30f01 0x16463c9801f0736) (w 0x114a395c53f0b59 0xfb412a87450be2 0xa41d984010c5e 0xf0c13587810b22))) (q (q (w 0xfb61cd801f0f26 0x1a4c2c589150cc5 0x1a2c188865f0a8e 0xca41f689f1080e) (w 0x22dc16e830b06ce 0x55c0a880290766 0x9c0108179048e 0xf0c13587810b22)) (q (w 0x9ae1cd8793003e 0x8ea1f6c9fd0765 0x1fac11385931062 0xedc2c8c39b11ae) (w 0x100c204848b138e 0xfb416ec2dd0736 0xe6c3c983c3008e 0x1a4c20583ec8d27))))) (q (q (q (q (w 0x9ac00f839b0786 0x1d0c4da873e8d27 0x1edc46448318e8a 0x20c412a884a922b) (w 0xec40d180210e8e 0x102c20086930f02 0x20c200fc01f04d6 0x240a0d1c8ef0f8e)) (q (w 0x1da200fc01f0d26 0x1642135c5e50bc6 0xb943f5459185ca 0x13344e245e385a6) (w 0xc44197851c8bcb 0x17f43b746938ea6 0x1dec37447818bce 0xf1c06b86088ef7))) (q (q (w 0xcb420887e10d2a 0x1f8606b80b88d2b 0x183c2c880d7078d 0xcb434a84291436) (w 0x29141da83b707de 0x16461cd82230092 0x28ac23e81e109e1 0x151c50b845b02ae)) (q (w 0xe6c111830f07e2 0x9bc35144f18d72 0x1ffc23e868d0a8e 0x28442a3426f8446) (w 0x55c0b8868d0472 0xd241a9830904de 0x1a841118433069a 0x1a562b6846684df)))) (q (q (q (w 0x1a543c68a5b0ed9 0xaac3828239026a 0x11f415284df09ca 0x11b40ab8a2b096e) (w 0x143c50b845908b6 0x9bc1f884f10a8e 0x2c3398615138e 0xe6c11182d1018a)) (q (w 0x28ac2e5847c8017 0x10bc388469582ae 0x2e4e3800b085a 0x9be4e3839b04dd) (w 0x55c2b1c5c90ac5 0xc0a351c24f049a 0xca413786a30782 0x2c1d983eb0822))) (q (q (w 0x16444e3869b0afe 0x88c0248a45003e 0xb4c1d9400b8736 0x2c2138a1b0916) (w 0x164406289c70c1e 0x88c0248a45003e 0x10743b2400b8736 0x17642a485790b7a)) (q (w 0x574264426f8b2a 0x10cc434847c8823 0x1f54345869d02a6 0xc220a9c6890cbe) (w 0x1646346847d02e2 0xf1c388c03f0611 0x28923f5c34d0692 0x20c62bc845d09ea))))))) (q (q (q (q (q (q (w 0x240e172805d060d 0xd241a986190b21 0x151c1e3815301ae 0x4dc14085a91292) (w 0xfbc11d840b081e 0x29141da83b70fa2 0x54e1cd82230092 0x183c1d88a6713e1)) (q (w 0x88c0248153018a 0x28e22c8ca450736 0x1a341b68157046e 0x18541f884f10a8e) (w 0x1dc452280c50c1e 0x88c0248153138e 0x290c33044f18736 0x47c11b828103f6))) (q (q (w 0xcbc22489d30b66 0x88c1888433064e 0x10442d941fb8d42 0x88c11c813702ea) (w 0x7540bb4175861a 0xa0c33081510ffe 0x151c2c58175046e 0xd4c184886d0d1a)) (q (w 0x13c40fd834d0692 0x1dc431e85910766 0x182430a860f0d62 0x7c0a980c5138e) (w 0x88c0248a450016 0x1c04374400b8736 0x171c27089cc82a7 0x7ee0db817c82eb)))) (q (q (q (w 0x17437f8045078d 0x1a1c326830d85ca 0x21b2193c0010fd6 0x176c39d86e509be) (w 0x16543df82b50af2 0x235c1e244118bfa 0x35c11583c7049a 0x1d1421783110c32)) (q (w 0x1ce419382d50822 0xed41db832d07de 0x140c33844f18736 0x1c4c3b9828f0af2) (w 0x15bc2ca85bd12e2 0x25c43b4428f80be 0x9ae2ca826b051e 0x1334147c4a908c1))) (q (q (w 0x9ac3bc878708ba 0xe1c229426b8ade 0x193606b880c8b23 0x18621e2c22b078a) (w 0xe6c22d83c505aa 0xac01281788dcb 0x1b92012c7db0c32 0xc44372c02502ae)) (q (w 0x10bc1cd83270d0e 0x10041f784f1122a 0xe6c1da83b7065a 0x1d0c12a86f289e3) (w 0x1cfa278c4f10e03 0x1fae3a2873b1062 0x1ba2406c0210615 0xc34306491584aa))))) (q (q (q (q (w 0x13640a6430d8c92 0x150c3fe85da9293 0x55c436847b09be 0x27ce4ae83c6939b) (w 0x248a40bc8170dd1 0x15e441886710a02 0x19c412a86ea8ce3 0x9ac46489150832)) (q (w 0x7ec28c426b8fd6 0x13cc32e826b13c6 0x1bfc114814f02a2 0x182434686470a8e) (w 0xbe417e86190c1e 0x10cc1f483f105ca 0xe6c186869d0d66 0xa8439d41fb85a2))) (q (q (w 0x9ae3a5826f0af2 0x9aa137c8c90e89 0xa40fd864d054a 0xf04448826f0f02) (w 0xa41cd89f30736 0x106412a89c883f7 0x205c20887b70826 0xf1c06a88e100b2)) (q (w 0x9bc0fd8345069a 0x7ee061839b0776 0xaba147c45d051d 0x17c0d542a180be) (w 0xab602f82ac8357 0xa2a151c05f0545 0x17c407428b80be 0xbf602f8864855f)))) (q (q (q (w 0x1e5a186c05f0901 0x17c456441180be 0x4602f80108903 0x1d320e0c05f0381) (w 0x17c00b451980be 0x6e02f801a802f 0x247a338c05f121d 0x17c450474d80be)) (q (w 0x1f3e02f87ce8f2f 0x722407c05f13bd 0x17c03841c980be 0x17e02f81cc80e3) (w 0xf1422d82d30d0d 0x10bc216839b0bc6 0x7362bf84f103f6 0x9bc3c082b504d5))) (q (q (w 0xaaa135c16d0016 0x8a4010867700ae 0x212419883290d42 0x1c742198251049e) (w 0x1f6c174834d0782 0x68c1358157139a 0x16541d9840107d6 0xe6c3c0826f03f6)) (q (w 0x2c2d184f10afe 0x203202bc16d003e 0x1a144ae81a38652 0x2c27883c70b46) (w 0x7c02b842f085a 0xe6c0b685a30766 0x1a140d1884883f7 0x15c217842d1206)))))) (q (q (q (q (q (w 0x168c278839b0766 0x68e0b6801f0016 0xc2c0b981710375 0xca43368663050e) (w 0x54415383330662 0x1f6c32686850d46 0x2c27881a3015e 0xecc02b842f085a)) (q (w 0x7ec1e0839b0b46 0x27ca02bc16d003e 0xe6c02b8029039a 0x7c2d1800b09e2) (w 0x21ac424405782da 0x68e0ab87db05d2 0x2c00f84f100ae 0x212202bc16d0b46))) (q (q (w 0x6ee0b6800b0052 0x6ec06c85e3078d 0x7c02b84230736 0x1d1433c873a8377) (w 0x7ee4748546839b 0xb4c46b82c10b25 0x35c057864d078e 0x10a42d1839b0376)) (q (w 0x6ee00f80570846 0x1edc47789ab0f0d 0x322135c5a313b2 0x732143c7db10d6) (w 0x7360ab84f304d6 0x196c35b8623050e 0x100421c84090d0e 0x2c1cd81bb0766)))) (q (q (q (w 0x15c2118429084e 0x920ddc16d003e 0xc9c24586b7039a 0x100421c84090d0e) (w 0xe6c0dd83b5076e 0x108c21484270016 0x15e0b6801f00ae 0x54405781fb0c99)) (q (w 0x19dc01480250c32 0xc4450d868b064e 0xb4c2118429084e 0x5b4005801f0736) (w 0x6ee0db813c804b 0xe6c01289af0e01 0x9602b816d0016 0x1c7c38988310e15))) (q (q (w 0xb941e341cd825e 0x9ae1cd81fb81b2 0x19dc15582670b61 0x1c741f885470d1a) (w 0x6040dc89be8583 0x544160842d0fe2 0x212405787db0c9a 0x25741e3834d04d6)) (q (w 0x5b4005801f0736 0x1c0401483b1004a 0xb4c02b816d0016 0x18bc12a87428583) (w 0xb961f5871d081e 0x27742e7820303ad 0x21241148243116e 0x54435b83c50a8e))))) (q (q (q (q (w 0xa1c343868b02aa 0x161c20789f10c4e 0xfac005839b0ee2 0xb94380816d003e) (w 0x15c0b6800b003e 0xe6c16083b3004a 0x1bbc41886ea804b 0x198a0ebc2550dea)) (q (w 0x151c346863b0166 0x80c28a85a50b56 0x2cc0eb87ea8167 0x53c0a882470492) (w 0x2c4ae88b710d6 0x10bc1a983b307d6 0xd341e383490582 0xe6c0b6801f004a))) (q (q (w 0x5b402b800b0e02 0x2ce2c588ce804b 0x940b6800b0345 0x54e2f88152804b) (w 0xeec12a86e90dea 0xed420089f50afe 0x1b020d1c0250736 0x40c07f81d78022)) (q (w 0x1f5c08c83890106 0xf1c03180d50d96 0xd141a688e1056a 0x1ce400f839b0e3a) (w 0x114c0b6800b0e8a 0x68c39c87450be2 0xed41f78401081e 0x7c005839b13ea)))) (q (q (q (w 0x2c380802502da 0x1b9202bc05702da 0xe6c3b88687064e 0x7c217842d0016) (w 0x1ea41db840f02da 0x13c402b80250736 0x7c01280570852 0x5ea005c16d0016)) (q (w 0x184c461401f807e 0x6c00b86ba804b 0x2c37040578022 0x17c42f787688347) (w 0x12611180488487 0x94c0d14287938e 0x236427e82fc8583 0xad42f7821b0bb6))) (q (q (w 0x47c0ff866085cb 0x1a4c174c6410502 0x271c3078615141a 0x206c111804913a6) (w 0x31c06282e50dde 0x1b7c37986e3135e 0x108c0d1800b0736 0x15242404327884e)) (q (w 0x62c0c2821108ce 0x9fc16383550412 0x12415a89d3141a 0x1b8c36f800b0446) (w 0xecc16886e90be2 0xe6c37981a30dea 0x1bd419386e3018a 0x5c0eb41858582)))))))) (q (q (q (q (q (q (q (w 0x1ea20ebc01b0317 0x14942304185830a 0x13f417e88d90a42 0x1d6c2ed85490aaa) (w 0x1be4193c5ef056a 0x16c184433185a2 0x19144e385e3023e 0x283202dc0c50d26)) (q (w 0x124307861505d2 0x10f402d88e30446 0xa421384231036 0xe6c1da80c50766) (w 0x56c23e405b8016 0x169c17c854708b6 0x137c0fc851b0a2e 0x9fc30a85db058e))) (q (q (w 0x28341408661056a 0x88c02489d30c2a 0x1cb402d87270be2 0x95439080c50662) (w 0x1cc41da83b30052 0x614005839b0e66 0x4fc268846480b7 0x96c02d42e9896a)) (q (w 0x7e43de405b830a 0xb1c37783750dd6 0xb9450d857909be 0x183c45a85db0536) (w 0x31c0628049056a 0x168c1cd86df1096 0x16c3d485e70346 0x16c2bf83bb0ef6)))) (q (q (q (w 0x6c34f41858dea 0xcbc28a42e58022 0x18643968a1b0ea6 0x31402483310c1e) (w 0xecc01482550e42 0xad42ed84df076a 0x108c2f3800b0736 0xbe602d818504b6)) (q (w 0x15b414d841d0f5d 0x96c00587270663 0x16e0c2805b05f2 0x16c17cc25b0e65) (w 0x258202dc00b030a 0xe6c14341858572 0xd56037803a850f 0x5821bac4ad132d))) (q (q (w 0x275408e43c588e6 0x15e415b83f18bb6 0x2592211c4810356 0xae448b44738572) (w 0x11cc21144f18af2 0x13ce01087468847 0xb04292c00b0c61 0x15c40a083748583)) (q (w 0x149416086e286eb 0x16c20586e88583 0x32c06786be8a4b 0x2c12d87268b27) (w 0x16c20585250b4b 0x82c10981aa8a4b 0x193413687e08417 0x8f41db802b0c1e))))) (q (q (q (q (w 0xe6c0248223050e 0x286c245826d8c76 0x16c1f584270812 0x4040d545a78582) (w 0xa8c089811100e6 0x189e13686888c47 0xcb435089c7076d 0x10ce1f5871d0866)) (q (w 0xc8434d826d0d2d 0xe6c02483eb0866 0x16c29285a704db 0x191c09d43218582) (w 0xc0c02184328a4b 0x2832219ca670616 0xeec0a9462f818a 0x54e21b84010afe))) (q (q (w 0x16ac19385150e59 0xd4c16883b10476 0x103c1f5871d0866 0x17c422983670df2) (w 0xe6c21b84010016 0xc8402d82c10446 0x18241418524864f 0xec416a89d10fa2)) (q (w 0xfac38e83490866 0x96c0a94433881e 0x54e193832100b6 0x9b2193c3c50a8d) (w 0xc8421b805b02a6 0x35c21941538582 0x12438e834d078e 0xfac1cd82530e8a)))) (q (q (q (w 0x102c207800b0e66 0xeda190c15300b6 0x94c39943c5865a 0x1d12219c1530016) (w 0xc842d3843304da 0xfb202dc05b02a6 0x61c1da41538736 0x13cc50c41878736)) (q (w 0x178c3ee426d8762 0x102c37988f704da 0x1b8c0c384010806 0xf0c3c980d901ae) (w 0xb720c3c05b0736 0xf0c0c381530816 0x16c1cd879301b2 0xecc4fe83c282a7))) (q (q (w 0x145c39641878736 0x15244a184df0a42 0xb1c3d784c103f2 0x1cc42f3829b0e2a) (w 0xad40c384010816 0x54c12d805b0016 0x61e0e185be82a7 0x1af2136c0ff0391)) (q (w 0xfca16ec0cd01a2 0x54c37443218b12 0xb1a0a9c1530b4a 0x11cc17e81010f9e) (w 0x17c406a82b50232 0x54c02d86df0f26 0x106c00b41a38346 0x14640df80910226)))))) (q (q (q (q (q (w 0x40408182c70356 0x4642ed836305fa 0x17c415a87d708e6 0x1e4c06a825b0df2) (w 0x68c061805b0016 0x6d44f5415382a6 0x1f4411d83b70056 0x88c024879301ae)) (q (w 0x16c005839b02a6 0x5c172405b8582 0x96c02d86f482a7 0x16e02d800b0e66) (w 0x5820d1c4e50a35 0x1f6c32681bf83b2 0xfb6203890085cb 0x93c2e482a9064d))) (q (q (w 0x3741364327849a 0x10ce0ee816084db 0xb541db8021060d 0x149616a8a1c89e7) (w 0x9022d2c65702c1 0x13a42e745a78516 0x9b600c826c8c77 0xfb61cd858707d9)) (q (w 0x8e2322c68d1179 0xe04229464d836e 0x178c11383ec8cef 0xfb630789f0844f) (w 0xedc1d980c5018e 0x1a1632286848cf3 0x29a433c8407044d 0x89e1cd8a150b0e)))) (q (q (q (w 0xc9c12686570ac5 0x88c1cd83c105c6 0x158e1948302864f 0x35c30c85250622) (w 0x2c19383c709e6 0x10b4160839b0092 0x1a12193c05b085e 0x10cc2e944f38446)) (q (w 0x6c434844338ffe 0xa9c040865d0132 0xc2c03284330552 0x48427983290666) (w 0x1884320861d0ca2 0xa1c30786090c1a 0x88c00583b7018e 0x16c11382e3142a))) (q (q (w 0x35c1cd80490f72 0x1912005c2c10f26 0x20616a85250c32 0x16c50a82e30016) (w 0x1ee41cd80490446 0x2e160879301ae 0x122c20484030c4d 0x16c1cd8a150016)) (q (w 0x1492005c3270582 0xc9c1d983b5018a 0xe6c024842d085e 0xed204cc2c100b6) (w 0x1ee400583b31306 0xe6c02482230132 0xb1a005c2c100b6 0x280c246405b8e9a))))) (q (q (q (q (w 0x89e0dc80248133 0x275408d42c183c2 0x3740708750864f 0xcce27c84888653) (w 0xe04219c4150d99 0x13ce22a84511386 0x3ee0d5882101f5 0x118a2d2c5a50915)) (q (w 0x6aa304c4cd096a 0x13640d5461d83d6 0x189e2058a2c8c43 0x1916231833d09b9) (w 0x27b233cc9ed08c5 0xde2338463006e 0x1396272815b08f1 0x1b02342c4c3143d))) (q (q (w 0x106c00d40dd81ba 0xad40954691882a 0x19560e986548257 0xea349c1030d99) (w 0xb64157403b80ee 0x1a6e20e84508d2f 0x10ca350c9190901 0x1a440c544338836)) (q (w 0x10640eb418b882a 0x137c1ca46a38826 0x1b96168893e8d6f 0x1c7608e89d50bbd) (w 0x146a3b8c0ff0ea1 0x101c3ea477b83f2 0x7644654781881e 0x1ede52984c88f53)))) (q (q (q (w 0x20a23dcc3771295 0x15e419342b7856e 0x1b342cd87e90f7e 0x114422a83371336) (w 0xed2193c2b50bb6 0x57c4f347bd8b52 0x1ade16d86b68fc3 0x13fa349c6930231)) (q (w 0xa4614882a30416 0xa440c8820b1359 0x199a105c4b5099a 0x13fe1338291836a) (w 0x288a3f4c2790175 0x24ea406c3510916 0x1c4a40bc0bd01fe 0x26f240dc12d0c12))) (q (q (w 0x1a541e148658272 0x100c2f183c28d2b 0x10a406b83b5076e 0x178e21487930736) (w 0xeec21b83e3130d 0x160424447938aea 0x272441384510a0a 0x165c2cc83430356)) (q (w 0x17d40e581130ab6 0x1e4c3748977083a 0x1b7c2b480c30536 0x160612f86eb0aea) (w 0x6ac28288270911 0x135c2cb85991392 0x15a44bb85f509b2 0x117425585750dbe))))))) (q (q (q (q (q (q (w 0x17d61118a470dd6 0x1ba23c9c35908a5 0x97c2c085e30bea 0x160417186948b03) (w 0x16062bf839b0f86 0xa822fac379111d 0x1b7c2ec88918012 0x1eba2cac5730b2a)) (q (w 0x165437a48a18536 0x18c41145818b02 0x160612f85808b2b 0x22b612f82570dc5) (w 0x280449345818b02 0x16062fb8580916b 0x120a45ec519058d 0x10644f044838776))) (q (q (w 0x13340cc895508c6 0xa644e048c388ba 0x1334443861108c6 0x1d2e150874a9193) (w 0x17dc12f84370905 0x120e2c084930ad2 0x6aa467c4d50541 0x230c37748d784fa)) (q (w 0x1ba43e186eb094a 0x95c24985690afe 0x1604241825f04ba 0x120c24f87c28907) (w 0xab2241c5810afe 0x97c37548c389aa 0x1bba474c57511c3 0x97c3e184991192)))) (q (q (q (w 0x15a42bf825704ba 0x17dc2aa85530926 0x976241858111d2 0x1d2a045c08b0355) (w 0x2882241c7170012 0x15b426684a9024a 0x271c406458188ba 0x1e0c06cc9db01b2)) (q (w 0x120c3c585e30b02 0x1bc412a87410eea 0x178a241c25d0016 0x1ec43c180d981b2) (w 0x1d042d184830bf6 0x97400586f104aa 0xb6414c86f68907 0x118423180391382))) (q (q (w 0x11742b684cd0952 0x79c42b84508bc7 0x166415681ab058e 0x10744bb85bd09b2) (w 0x17f42b687170536 0x1bc4241874b8ed6 0x1e0a241c25d0016 0xa6c44385bd0e1e)) (q (w 0x15e43c585530a92 0x97400587750906 0x97400586f10e96 0x1e0c06c876a8e1f) (w 0x1e2c38785fb0bfa 0x9543a084830af2 0x97400587750de2 0x120e168874681b3))))) (q (q (q (q (w 0x15b4230894908cd 0x48c46785308e1f 0x1e0a091c79709ea 0x96c3e184a50bc6) (w 0x1d2e11a825d0de2 0x17ec3c184a50f85 0x1dd406c825d0e96 0x144246474b84ba)) (q (w 0x203637b82d880a3 0x9543a048578296 0x974378874b1193 0xa8c27c87e48e97) (w 0x6460c8874c8fcb 0x862467c56d1321 0x86644882a30a06 0x1c82474c5030911))) (q (q (w 0x1b7a47bc73f0946 0xa5442b490184b6 0x13342f1846308c2 0x123c396856d08ba) (w 0x203423045e38926 0x117430484cd0286 0x1bba304c4930ada 0x1826304880d84b6)) (q (w 0x182442bc25b0dd5 0x182625384a10bc6 0x203410d89010fc9 0x12842f1860910ae) (w 0x1d2c06c8493094e 0x44408181528bc7 0x1f96406872c8c13 0x17ec253880d8942)))) (q (q (q (w 0x36606c874b0bc6 0x127c171839b0d29 0x269400484228bc7 0xb8c1cd83c701aa) (w 0x1f0c2f1878b0e2e 0x1bc4464825d01b2 0x1daa004c29b04ba 0x242fe87b1072e)) (q (w 0x36412e85a30736 0x97624d800a8013 0xa8a004c0d90012 0x23a206cc53109f2) (w 0x17e2bc81ab00be 0x6aa171c4170b79 0x1ec366439789aa 0xf1e08881130206))) (q (q (w 0x178e52681bd08c5 0x1b7234ac14f0d6d 0x12a44a946dd8966 0x18862cc86208e97) (w 0x16e62dc855b1499 0x16fa3d8c4991131 0x188615185bd0c42 0x34387c2d90e1d)) (q (w 0x13640c3881c90af 0x207602e8822830f 0x188244cc4a513ed 0x4dc11c48c9883a) (w 0x8ce06782328473 0x5ea05fc0bf0751 0x19c3a843a980ba 0x1efe2f887be91d3)))))) (q (q (q (q (q (w 0x28c240dc1331035 0xa2c07d4901893a 0x48e2f7812281f7 0x2322310c56d0c41) (w 0x3c03848c98ada 0xc9e2f8832680e3 0x1c22314c5870c51 0xad43ad470982b6)) (q (w 0x1600282e48eb7 0x9b2172c56d1035 0x17bc3ad426d8196 0x206e22f85be8eb7) (w 0x240e1b980611409 0x243e252849f0ee5 0x16f42df8599072d 0x40c40b43978546))) (q (q (w 0xc0c4818306902f 0x40c08c4903894a 0x245e03480f4922b 0x1174255850104c1) (w 0x2466253895084c3 0x1cea48fc33505b1 0x128439f49238936 0x37607080dc9277)) (q (w 0x702070c2190f5d 0x28a0e0c2c7041a 0x28e0818115101e 0x28a08ac0870239) (w 0x16341f940a380de 0x86621683a1041b 0x16e21f9c6950f89 0x128428a4187830e)))) (q (q (q (w 0xaa40a887fe8b1b 0x1a5630a81748b73 0x1d2a407c663120d 0x97c37a474b8ada) (w 0x250e0c882c6920f 0x25f24a4c2550df9 0xacc2ed494b856a 0x156c11f42b38a0e)) (q (w 0x13344b887d30332 0x29436441998966 0x8fe1538660814b 0x2932283c0670d81) (w 0x1f4c2ad8299052a 0x1e3a14cc4cd12e2 0x1b524a8c85f0a7a 0x7e4466495d86f2))) (q (q (w 0x1fe60ab87f892c3 0x13ba4b2c4e11415 0x12da4bec5cd03c2 0x4d4234846508ba) (w 0x14740be82d10982 0x223e1028063111e 0x4ea440c0d71101 0x12843c34983804e)) (q (w 0x264624d8778930f 0x19924cbc49b0dd5 0xfe421046658c26 0x43419b844b134b) (w 0x14524d5c0ab0226 0x13344bb49ad86ee 0x26f627b88a4935f 0x121a4e0c54f079d))))) (q (q (q (q (w 0x54452c49d18956 0xcbe19784c893b7 0x1224243805502d1 0x154c2ac827c93bb) (w 0x259e2cb896693bf 0x1cda4f0c57b0f7d 0x135c4bb49e38012 0x27ae1af853493cf)) (q (w 0x222e16d84df1115 0x1b3a4f6c0091215 0xf3a4f9c75d0e6a 0x15b4233894d0ac2) (w 0xd6400b82f6929b 0x17f41ed869a93eb 0x27062a489c093fb 0x280621584e70ba5))) (q (q (w 0x17641ad8527071d 0xbb44dc4a038bbe 0x13145064a058a02 0x21c435b83c2941b) (w 0x15d422e89d08d6f 0x1df402a883093a3 0x8e614182389423 0x285e2ac8565079d)) (q (w 0x287616582cd079d 0x254250fc37b111d 0x162434249518852 0x10b43c74a238b16) (w 0x25d430843a18742 0x25d6259856b08ce 0x2232512c4150645 0x2182446c133025e)))) (q (q (w 0x1fa60d2812f0fd2 0x26723a5c4cd0e95 0x106c512499d8712 0x14543728302944b) (w 0x262372c12d06ee 0x266099812f002a 0x11a22b1c32d0ac5 0xd04512844f123e)) (q (w 0x1ecc21843418646 0x28961d283228f67 0x4b42b684cd08d1 0x31c25c4a2d8266) (w 0x25cc223018a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1324114371378741267),(3,215419098104922177101034045444),(4,2072663),(5,8121024599),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,3837138962656239214599),(18,274751466596843564),(22,8117540273316076634245),(27,1099005867595169941),(29,7231902889799566033029),(36,47834259169287),(37,972895727280881799),(40,74357498236005667501695111),(43,1035947774888738918),(45,9445818437715709345954),(47,631419546256495266526410383522),(56,6862968002277859770501),(64,314467600612504109664140673030),(68,7674777876554807648392),(69,837764099563708551),(71,113812205592726),(76,1108013067185864867),(81,8301732974134400450693),(82,515036255277526834930159779856),(83,936845489248256133),(88,1787958190533656582),(89,68726054076475),(93,136905171460193),(94,12081062043),(95,14363025563),(108,5192923329041194570895913798467746),(110,810732055700734004),(112,9408979022453518598306),(125,1148517422460141730),(138,113812205387921),(145,9408979020804318355618),(146,16980517069),(147,140203907317905),(148,1148554810352263265),(149,17114808569),(152,42041825443638678169279933591151755396),(157,1315075283132653572),(158,1315079681447600132),(166,810742502202318980),(169,981897982156013608),(174,508963938873499696),(176,10847144907794660253702),(180,95668787273862),(181,126455515504774),(186,122106193763040056035655730),(191,13356220551),(192,69827377856604),(193,11879637126),(194,140754603090095),(195,5192923329947888935604138980835496),(197,8302030241950336450612),(200,9445872508948784226466),(202,1139548159779504309),(204,77380587629368028023193768),(205,220455974060076),(209,4169432591649823129647),(211,62128917299292),(212,468412297619251205),(213,102266259734690),(221,1315111018065862660),(223,10847144917140509089798),(224,633901773675207330398156898449),(226,990895283725705364),(228,990880988799352980),(229,130306893258900),(230,89618654298214),(233,508963937866604583),(235,981897982156111924),(237,3355828239),(239,140204511650017),(253,5839142919),(256,68723436593188),(261,9445872508950059229346),(262,4685896383670841393178),(268,572007736318550042),(275,490925898380771374),(279,14429888659),(281,990895282383364229),(284,562979093835259945),(287,1819524072674279468),(289,141304357847136),(302,8121016407),(304,140204444541135),(309,712711),(310,14765203603),(311,17046683700),(312,2576173062949496708950326680076364),(313,1252047979570151442),(316,1144046262788087982),(317,628949711360505988119847665819),(318,1126004373065261234),(323,224855966785557),(325,103915996954786),(327,1099010816069132484),(328,558479892791279653),(332,77380587606848380014919848),(335,373841655125557252),(336,140200551743650),(337,139100905914530),(342,12819202210),(343,76171329727821077353693380),(345,140754602811567),(347,17114292374),(352,4095668111361614233652),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(364,13691822212),(366,99516004081798),(369,9445872513900344991932),(370,139099563647088),(372,132504305901737),(378,117661570228358),(379,126457663250566),(380,139648245415976),(382,12685000866),(390,112163542253718),(392,224306412503116),(394,923326993851793540),(395,572025878461669447),(396,932334193106534532),(398,572025877991931983),(399,986377388634980484),(400,4612109407376003186714),(401,119860593524899),(403,9408956502255955804280),(404,1116976830361927800),(407,1639371844329447468),(408,17114833121),(409,74357830281905344559308966),(416,4949467560198885681957192376541316),(419,1067415241073745991),(424,69826572378191),(426,7231862348606625349765),(427,131956429430928),(438,8389353532),(442,127006747828393),(446,4169450606599229276177),(447,33853465129440271045066768),(454,633898146196772227102966923414),(458,1071984270166769830),(459,77380587606848379209236642),(464,69825901322327),(465,1153045214095081625),(468,468400752277372935),(482,51132794249236),(483,74961518311344329976873080),(486,76473634987712128990462130),(488,118761685827734),(490,141303955292256),(502,4612104896074894852100),(503,6376087572),(504,9445881515601101832342),(505,574473998380395573308752715798),(509,77380661420849021933371598),(511,1126023616599310490),(514,2140029502325107499012),(520,9445881516150924607650),(529,9445881515597209288854),(537,1117016417478754424),(555,9445746396616157954201),(557,27112816739),(562,129757942939812),(565,468430992672546863),(567,37480279495281454461960236),(569,140754602549398),(575,131407277514886),(576,9445881518895878471842),(577,887271255979073544),(578,1099005867595505828),(581,224306882388046),(583,126455112474729),(604,387343656371265542),(605,68727664812092),(606,4169432579004164341805),(607,1108003719122149526),(622,1135039063399170220),(626,508963939410526255),(632,140204511649967),(633,9445849990953130721400),(639,558480992504234021),(643,54407307243950137368674356),(644,1080995317645164718),(645,1144046262788145326),(646,1144045712428351662),(652,102266460979345),(658,405366852047486982),(660,9445818464655153545404),(663,9445818464106941382829),(689,57180846399558),(704,16980517095),(710,544997684701659216),(712,1153054010859290829),(713,1008890439170834528),(714,508960088904769553),(719,74357940935341591244529842),(720,1144052860663316666),(722,252569087896788934609271578630),(723,73751153519583464705507476),(732,69822545518633),(735,1153060608667254972),(737,1148536666665402566),(747,9187491977934352736390),(749,140754603065534),(750,131401304367238),(752,140204713124078),(753,73753182904654541010378920),(754,16980517084),(762,468427692124217361),(764,1139543211977179324),(767,9187577559523157352663),(771,9039976579837755703462),(772,66498521056200662296199208),(773,12751913107),(774,216055242866692),(775,218254266122244),(776,1121526065158439108),(777,213858904293420),(778,222652312633348),(779,3318039),(780,224851335888900),(781,130300517498972),(782,860289794953240738),(784,1153060607593136290),(785,9335043388883439091857),(786,3252501),(787,69827377766487),(788,572025878461775959),(790,3252503),(791,18135842874295424141926406),(792,10268082216),(793,3350807),(794,3219739),(796,3318043),(797,572024230469156911),(801,3318049),(802,623995533130310265680986210468),(804,3219749),(805,3252517),(806,490925348289396781),(807,3350821),(809,3252519),(810,2292169807571370176393482675994628),(811,3350823),(812,216057927548972),(813,213861052039244),(814,217707194990636),(815,216060075294796),(816,222105241501740),(817,224854020571180),(818,167679415926828),(819,558479892791279660),(822,3350845),(823,62128917159968),(824,1148553161084338338),(827,1153054010859290831),(828,9003056067341846872196),(830,3252551),(831,1148550411231920273),(832,3318087),(833,179771359150084),(834,37783101318059662709833774),(835,222657145061452),(836,217709342736460),(837,26643054691),(838,27381252195),(839,26374619235),(840,123709890871443),(841,9150512914246113869944),(842,2576145827663837384786050971385860),(843,76171329727821077353693316),(844,53331683287072),(845,140754468741336),(847,756685010740740136),(848,9445881518900374765730),(849,9335065932723052249140),(850,56628204609558),(851,1134987379439861884),(852,1143994578694602878),(854,1080944183911415920),(858,963850593599782998),(859,574473999819390250738065793106),(861,1035908187637710950),(862,83572682702980),(863,1008886589873487968),(864,810728206269186100),(865,62126970707985),(867,18135842856281024290144260),(870,1117012568181407864),(873,387322213545590788),(878,139104932995260),(882,70123711685183759459295302),(886,626471413061253009550160543838),(891,1153060606586691772),(893,14832672933),(895,88255421988844984502124548),(896,16912449588),(898,4094124070),(900,57181517258799),(902,14832672850),(903,76473118397801174584852612),(904,468418346409451527),(906,140204713017564),(908,6644531220),(910,77078245480486929828397206),(913,8855473082259450224692),(917,68726725247027),(922,544997684566949905),(926,5503090693),(931,508963939007627272),(932,37387422310420),(933,139104396042404),(934,132503634845858),(935,69825498669118),(936,1116972980930379896),(937,1837530776884428881),(938,1148538315932745878),(941,140204243296418),(947,554003234286264358),(952,1116977928732704888),(957,797199263834374224),(958,140203907670214),(959,9408956494009283035288),(960,4612104896077579534380),(967,56631157776466),(968,69827377741886),(969,1153045214430617799),(970,68726725247044),(971,1148550411634221218),(972,69825297276990),(973,468430990793293846),(974,314454301247743588044143378436),(975,1139538264241840292),(976,572024230469492798),(977,140754603065555),(978,51682885287958),(979,4161183766),(980,567488191758958631),(981,1148536666665402518),(982,84122774044758),(983,1148557009576755388),(984,4685981960860659482665),(985,3542202753600629358668),(986,10268639272),(987,4132561606655657492524),(988,68727060832350),(989,140202833838296),(990,563017578889846804),(991,140204511772897),(992,1139543212446990532),(993,983080),(994,572017632124526614),(995,1153060609606779061),(996,1482792),(997,1148557009576886460),(998,468430992404308009),(999,102266461036706),(1000,3557064724),(1001,1153060609002799292),(1002,3320765255823988736044),(1003,17113989262),(1004,1116994974048518160),(1005,5838782483),(1006,5839028244),(1007,138548666441821),(1008,31131979884579026288918532),(1009,1139534415481462938),(1010,16107044904),(1011,4575283472122610548780),(1012,9372067517708566290529),(1013,6641575533350331662388),(1014,14698070158),(1015,2039977),(1016,69827377725500),(1017,1099005867595538637),(1018,9445818464106941358256),(1019,140754468454576),(1020,4685981958661636603945),(1021,108308875313222),(1022,12818202662),(1023,4161183782),(1024,1153061709319946478),(1025,12751847447),(1026,104463134507046),(1027,104463134531622),(1028,83572547723273),(1029,11207589910),(1030,131949516365864),(1031,33854018585804027250196524),(1032,4026966052),(1033,7383104139014942495836986222895145),(1034,16980336855),(1035,75566940623001156773642395),(1036,62128917299232),(1037,9445872504552885289125),(1038,508960088904769543),(1039,6510305348),(1040,1148555905367113890),(1041,508960088904769544),(1042,3557081110),(1043,140750106255527),(1044,12752216214),(1045,103912238432348),(1046,563017029805252677),(1047,4132561614353581309996),(1048,140203907670182),(1049,105011884277870),(1050,4026966036),(1051,508963939007643716),(1052,68727664689229),(1053,68726725246996),(1054,68725651431484),(1055,68725986852924),(1056,9003056067342383816868),(1057,572019281995948073),(1058,53331817504836),(1059,8523404687681248616600),(1060,234198726703366148),(1061,83571340443700),(1062,563000534983155732),(1063,10133848102),(1064,9371909852130196578344),(1065,140204243271867),(1066,936832844864536709),(1067,76473118397801174584852615),(1068,563017031214342189),(1069,4649007398023202455628),(1070,10067533966),(1071,572024230469492830),(1072,136904701427878),(1073,1148538315999994054),(1074,38385534833790349327089670),(1075,572019281995628561),(1076,38387490413869084560539692),(1077,468396903785209861),(1078,495453140528185385),(1079,50583038468167),(1080,69827377872990),(1081,1153054010859258063),(1082,140752589643992),(1083,9076870067985173766183),(1084,9076838540034976899143),(1085,508963937061052424),(1086,69825498669088),(1087,8389492827),(1088,218258896773124),(1089,9445854496202495418584),(1090,1099002567047020653),(1091,1153060609606951100),(1092,572025879736934494),(1093,5030646720749089049756153724919879),(1094,1071983719337214115),(1095,5030641768986533322563523849822225),(1096,140204712648866),(1097,468430990793490473),(1098,17114833111),(1099,9445818464105330745520),(1100,508967237542346793),(1101,42041784819391696973237511897744130128),(1102,1080947483116707881),(1103,118210251858055),(1104,140204713083100),(1105,69827377856572),(1106,1108016365787996358),(1107,69827377872958),(1108,77380661402831871288901794),(1109,1130537662727880868),(1110,2039860),(1111,468430992672604201),(1112,1116976830227726456),(1113,1144034165945630846),(1114,609138741206458775317888958598),(1115,468400752277233669),(1116,140754602655920),(1117,792728651904958600),(1118,9445588753035067408529),(1119,17114833142),(1120,4685981960860727042128),(1121,1139543212782248098),(1122,4612172457768168833068),(1123,66800715545551981398753420),(1124,1153060607928680610),(1125,567488191758975020),(1126,140750106263615),(1127,1139543212446990500),(1128,68725651243067),(1129,1148555359906619582),(1130,69827176046639),(1131,75564874335436931207626914),(1132,140203907317936),(1133,1148557009711145198),(1134,572010485164728400),(1135,27491079413798),(1136,16711991398),(1137,68725651152941),(1138,468430992672219143),(1139,468430992672809039),(1140,74959046177398833338679416),(1141,77380661380308928101482672),(1142,8523595835),(1143,141295700902000),(1144,1153061708514517182),(1145,572024229395554336),(1146,108312969494662),(1147,8855247895680609230900),(1148,118761684787223),(1149,572024229395554366),(1150,8523726907),(1151,1085494518219399313),(1152,544992182982221832),(1153,279801652587444636142385905670),(1154,4132561614353581310013),(1155,17047691390),(1156,1837538475210555468),(1157,981902380337037398),(1158,6174761028),(1159,131956831232041),(1160,17181958382),(1161,1153054008510218385),(1162,14698397846),(1163,7969682573058819367045),(1164,131952670613609),(1165,1824027674583752780),(1166,1783495277937418316),(1167,14027366532),(1168,14462706768234515324934),(1169,1035926878462746676),(1170,120409140920460),(1171,74357498236005667501834374),(1172,138003206561927),(1173,8523368657781697724548),(1174,990904630581035153),(1175,792713258406576263),(1176,468427692862636064),(1177,56628204453895),(1178,5172623572859092951346104903368742),(1179,131407076188294),(1180,927826195701170310),(1181,1080962874736451636),(1182,1108009217821393049),(1183,127556503502957),(1184,9445872513900344737965),(1185,9445872508948918534306),(1186,1099002564899086405),(1187,62129319985231),(1188,10939998260),(1189,140754603090127),(1190,76473118352771226833289380),(1191,9003096603038974386349),(1192,572019281996030039),(1193,1099008067021627556),(1194,136905037242564),(1195,6198858189628169584774),(1196,69825901010991),(1197,572019281391935567),(1198,1080943082923106385),(1199,67076786634805),(1200,140750105337905),(1201,131404391637142),(1202,4685981958661636169750),(1203,1153060607593504956),(1204,1148554810352263394),(1205,37783101318053064498905094),(1206,1153061709118578919),(1207,123709823844433),(1208,1153060609606951132),(1209,9076870068535266394247),(1210,75264524619575474135564420),(1211,16980476129),(1212,140754468872412),(1213,132506252443856),(1214,906210496653181138927253831743),(1215,9445872513900345131181),(1216,1148536116573946006),(1217,1315075283132653589),(1218,1153045214162182289),(1219,1144046255204147305),(1220,1108004270019068039),(1221,140752589619405),(1222,972895730904801415),(1223,1108012516356276359),(1224,1144040757646008425),(1225,140754200355032),(1226,572025879736934462),(1227,126454038732905),(1228,1148538865957093530),(1229,1153061706366836926),(1230,123709555318929),(1231,1135039063399170237),(1232,1108005919353659527),(1233,1787976332609732614),(1234,1135030266232406171),(1235,936861434247258248),(1236,1085480221950484616),(1237,623987370962314238804687421576),(1238,508967238281003105),(1239,16980517089),(1240,1108005919353659542),(1241,8560239617486827618436),(1242,140204713058524),(1243,5839044630),(1244,9408911461862038323398),(1245,71939646596776409689276550),(1246,9076883579334148350150),(1247,4685878361574743728172),(1248,134704671678662),(1249,140753663434957),(1250,139104396083420),(1251,224853684822022),(1252,119860593524888),(1253,131956831363177),(1254,9445881440825787334697),(1255,563017029805056045),(1256,136905171460294),(1257,563000534513369133),(1258,131957436235919),(1259,633902075796053850299794063534),(1260,307043285955930541509908742220),(1261,2140020493476518051844),(1262,74357719601440902301991080),(1263,135802438254779),(1264,140204511600855),(1265,139102583685172),(1266,140750240579633),(1267,16980385997),(1268,490949539357368390),(1269,77380144848943670346965168),(1270,1139530566855147724),(1271,77078097870491797090189462),(1272,217711691669582),(1273,72543445031926172213755952),(1274,1035947775090065607),(1275,508967238012510256),(1276,1008926177124515936),(1277,71939646596776409890603142),(1278,139103322169497),(1279,67076786708530),(1280,572019281593229374),(1281,77078245480478132326203582),(1282,9408884439714182652111),(1283,139103053660312),(1284,495453140527923222),(1285,495453140527947798),(1286,2535581007850779731441294495596550),(1287,77077839485464328715501702),(1288,140203907670151),(1289,4686022496006420889679),(1290,69824827506767),(1291,118761685827763),(1292,234199826416320516),(1293,1783478785128718412),(1294,74356907868102526896226436),(1295,614092012815738930976992337937),(1296,1099008067021586636),(1297,4612240023311276949550),(1298,968389932187484323),(1299,126457663250575),(1300,459421593857802316),(1301,56629010014249),(1302,139104395755683),(1303,67076786634771),(1306,4685981958111477760041),(1307,136903829078220),(1309,56628405936150),(1310,14905532195049400811564),(1311,68723436593172),(1312,8486475169637231739030),(1314,3557105669),(1316,13691822229),(1318,73753182904654541010337960),(1319,572024229798355023),(1320,8389353540),(1322,1139548161054703836),(1326,68726725271643),(1327,27203708975711765798461486),(1328,508967238012370989),(1330,4612235519711716900941),(1331,57180980633668),(1332,68727664730189),(1333,572019281995743291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595794,get4 s2595794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec1b0836313dd 0xc8c17b875493df 0x27bc08e4a31802a 0x2c606280b093df) (w 0x31406382e70c1d 0x246c16983b90606 0x1984331848b0882 0x96c37c4a338cba)) (q (w 0x290e36f85f51473 0x291e0af82e708f9 0x314525c39f0769 0x291c521852514a7) (w 0xde422085cb084a 0x20d40da823c94af 0x1c6c14d81130186 0x28cc52b84010816))) (q (q (w 0x7403e849b06f2 0x1c7c04382a70552 0x640cf89ef023a 0xa941118015001e) (w 0x1f448a832280fb 0x11ac3ea407d854a 0x11ba191c541073a 0x6d419183b50816)) (q (w 0x88c41a823d04ce 0xa6c496801c8647 0x102c1d8871b1486 0x5400780190802) (w 0x295c38f446b8186 0x1d41a1801d0e2a 0x6414d841f0226 0x11be24d8015001e)))) (q (q (q (w 0x69400a80910239 0x197c1ce83208123 0x1c56221811f0c7e 0x57c1738711049d) (w 0x47c21e863f0c1a 0x87c07980aa82bf 0x11241b383770d5a 0xf4407b871502be)) (q (w 0x24404980750232 0xbdc235846f0e36 0xc4c152822308da 0xc8c06380c50186) (w 0x1eb403e83250936 0x6400786b50dbe 0xd8417b407d802a 0x541ed811d07a2))) (q (q (w 0x3de0fc817a8123 0x1f40afc25f0e2d 0x11b415280910e0e 0x1eb400a80190d6a) (w 0x28e203ec6df001e 0x1f636f807d1456 0x1b7c03e825d02bd 0x2461ac82f680fb)) (q (w 0x1f636f807d1291 0x11e41a6853b0b99 0x1f4275815710da 0x1d4412d869f093a) (w 0x6400786df04be 0xe2c44b415f802a 0x1ad400e8a31043e 0xc241e185ef00c6))))) (q (q (q (q (w 0xd2c1a985410d5a 0x11ec06a84df09c6 0x1aa416f824f08fa 0x55c24e822302be) (w 0x9543a8869f0d82 0x1f41a2825f04b6 0x54007801908da 0x17c41d1401d8dbe)) (q (w 0x4cc096848480fb 0x97623184dd02bf 0x12441768a250261 0x1c2c35a857d0263) (w 0x178438f84e10852 0x54007801909be 0xb7e2b48133025e 0x5400780190261))) (q (q (w 0xbd2098c133025e 0x543f4886104c2 0x67c12e4323825e 0x2a12ec133025a) (w 0xc8a1d1c7510942 0x143c00e870b0776 0x5400780190746 0xf0e15386128647)) (q (w 0x135c16d87fb08d1 0x15f4098888d08d7 0x226c27084df0e16 0x15b414d87af0e3e) (w 0x1104200840b0e36 0x1ad41bb8133025a 0x5400c800f0646 0x1994103446f8942)))) (q (q (q (w 0x161442f86ba840f 0x1ebc2de871f0fd2 0x3c00c850f0bee 0x1c6a23dc56b002a) (w 0x1c5c23d84858816 0x1212237c40108de 0xddc220846f0536 0x11ee12f86de88df)) (q (w 0x124c0af82d908cd 0x15ac099812d001e 0x17dc14d86f6890b 0x199600e86ba8bc3) (w 0x5d6250817513b1 0x4c6248846b0261 0x137c270870b0afa 0x11ec3a884a113b2))) (q (q (w 0x1ad43d7871f0856 0x1c6c14d80090ada 0x10041f584090816 0x4b400a800f0032) (w 0x11bc1bb8133025e 0x4bc096813088d7 0x10d2098c56d0266 0x1a7409886bb09c2)) (q (w 0xddc4ec865f09be 0x6400786b508de 0x2482098c71b002a 0xe7c010860d003a) (w 0xc0c1d983b90086 0x11ac005813105a6 0x1c7a098c4a106ee 0x1c7a21ac42b117e)))))) (q (q (q (q (q (w 0x4c237bc425112a 0x1ad438d86f7086a 0x6400784a10016 0x1992098c46f002a) (w 0x2c35a81310afa 0x128400a8019001e 0xa9c15486848263 0x2654212842b0302)) (q (w 0x15f42bd86bb0e3e 0x10d600a800f0032 0xe7c02e85250605 0x1244059869f05b6) (w 0x137c3428489095a 0x173c31d870b0d16 0x130c34489bf132a 0x640c08587098a))) (q (q (w 0x4cc0978015001e 0x130c3ca47118942 0x1c4442d471585a6 0x1c4625087150016) (w 0x1ebe1eb87ad07cd 0x153c2ef847f079e 0x130415a84690a96 0x1454372871f05a2)) (q (w 0xd4c1a6842b14ce 0xddc21b8133025a 0x128400586b508de 0x5400c800f0ea2) (w 0x177c23f83d68dcb 0x1b7c2a5854f0f5a 0xb4415a846908ca 0x297440f871f0982)))) (q (q (q (w 0x10d43728711084a 0x128400586b50262 0x5400780190ea2 0x11bc1bb8133025a) (w 0x216a098c47b08d6 0x2702235c18114ba 0x1304234854f0f5e 0x4b4205843508d6)) (q (w 0xc8c35a84370266 0xb6c18582d305a2 0x12840988309069a 0x5400c800f0ea2) (w 0x199221ac46f06ee 0x1bdc4ec84df111a 0xb6c1a684350e36 0x1284185830905a6))) (q (q (w 0x4c423783770ea2 0x6400783230d6a 0x178416c4323802a 0x26b221ac00f0646) (w 0x135c16f84c1090a 0x4b421a846f08d2 0xb7e19181330ad6 0x1c7c28485eb1221)) (q (w 0x130426e88c10626 0x1aec0d2819f0a1e 0x69600a800f0032 0x12ac0d2848308d1) (w 0x15ac24282df04ba 0x4b428781310646 0x1992098c3770266 0x69600c8015001e))))) (q (q (q (q (w 0x264c04c82ed0bad 0x6942ba84ab10c2 0x1c1c09780150c06 0x1e4c17a425d8262) (w 0x5412e83a285bf 0xd0212ec019001e 0xf444d8854f05da 0x4cc09687ad127a)) (q (w 0x3c35a857d07b6 0x7438580150032 0x97409887070dbe 0x4ce07183d08263) (w 0x101c2d8425d87b6 0xc8e2628a230faa 0x1c521a0c7ad07ad 0xb2c1a04435881e))) (q (q (w 0x12da1a0c3bb059a 0x130423084690312 0x1aec1bb84e10a2a 0x15f44fc87511396) (w 0xf5c1ed83dd0a92 0xb3c28780e307a2 0xc6416682cb0592 0x1af40988315063e)) (q (w 0x121c0f7850a8313 0x12643fc446b891a 0x12440a787fe88df 0xeec3d689c888f7) (w 0xf5c18a831f0632 0x15ec09882cd0596 0x28da0c4c1890d52 0x4c418f8319062a)))) (q (q (q (w 0x11a40e181c488ff 0x11fc1d141c38396 0xc6418a81891216 0x1e0a0c4c131063e) (w 0x102c3c641c5894a 0xe8e17689bc8397 0x28223fc9db049d 0x1a12241c0ab06ba)) (q (w 0x144493448589ca 0x15f417683ce80a3 0x175e4fd853689cb 0x3d22f0c28113b5) (w 0x199602c8171109e 0x62a372c295133d 0x75a37bc3870702 0x75a1c4c3890706))) (q (q (w 0x19bc48e470b882e 0x39c50e466f888e 0x1b72388c92b01d2 0x192c48e46dd8536) (w 0x97c37147158dfe 0x1e4e1ec89928e3f 0x289a3d6c6310dc5 0xd343d947af86c2)) (q (w 0x1fe617e82c68fd3 0x1d023fdc22913b5 0x1bf43ad481f8e3e 0xa9c1548024909f) (w 0x6742608a4c90c3 0x9fc489488d8a2a 0x1294101851c912f 0x122402a82de917f))))))) (q (q (q (q (q (q (w 0x15d4255845d13a2 0x122402a818285bf 0x2fc13d4055890e 0x60e253800a817f) (w 0x15ec427427b903e 0x9ee13d87370e8a 0x64610782a30321 0xa3a107c57d0745)) (q (w 0x268417b43a3899e 0x37442e484f90c6 0x27403480670d82 0xd6c2f38800813b) (w 0x1cfc057817481bb 0x1184312852b0192 0xb4c16a891d1236 0x15841d983b505a2))) (q (q (w 0xd9c07183d70732 0x10941ac83450802 0x168c2da85b70dc6 0xd9c22080dd0e8a) (w 0x1242057c7390802 0x145439184d90c3a 0x130437e873f0942 0x153c2b085bb1186)) (q (w 0xf5c08582770aba 0x1bf40718117023a 0xd741ac835b06ce 0x15f445241758dc6) (w 0x372295c4931246 0xab206ec9e30af6 0x45c08e810b1282 0xd7437e86e301c6)))) (q (q (q (w 0x16d64f185530a92 0xab405080710a0d 0x47413b80ff0212 0x278c37e80e3022e) (w 0x146c0fc86e306ba 0x17ec39f83570e46 0x14ac1b3857d0b6a 0x278c1ad843706b2)) (q (w 0x1c4057817480e3 0x278c21b80dd0e8a 0x1c420e873880e3 0x6aa038c3370e16) (w 0xba406580c10462 0x28637e82d90d82 0x284067882b1355 0x20c2be87211362))) (q (q (w 0x274253809b013e 0x161c1c8838f1246 0xfe408c811703e2 0xd9c46e873701c6) (w 0xfd439c84010e86 0x1b8c19b84210636 0x9fc4d5409f80e2 0x2842d880cf00de)) (q (w 0x92c06a853f0f56 0x14b40a7816304a2 0x20c450882a50e42 0x27450184a712da) (w 0x15ec1c8838f1246 0x1b8c1fc87430802 0x108418d83f707ea 0x27c3a28071066e))))) (q (q (q (q (w 0x1df450882f48143 0x2841c78923015f 0x108418d809f0e8a 0x1cfa04fc071066e) (w 0x27e04f84a10dee 0xe3c050c31b0841 0x37603883370183 0x98a084c4e50315)) (q (w 0xd6c1ac8487095a 0x4242b083a503ae 0xcdc2be80dd0896 0x2c39b40dd8afe) (w 0x37604f80dd0213 0x5d62a2839f08fd 0x2c39b857d1279 0x27c19b81d707ea))) (q (q (w 0x181c50f40dd81ba 0x18c0bd814f08ba 0x1cfc2bf8721040a 0x121c2be81088317) (w 0xd641ad845d095a 0xd641c186cb0316 0x30404f80dd06b6 0x1bdc06ec071066e)) (q (w 0x8c62f7896c8317 0x15f44d880e30dc5 0x32c067831e84ef 0x45c179809b021a) (w 0x1fc413f80e307ae 0xf9c1fc857d0dfa 0x10043a183f504ee 0x108418d83910afe)))) (q (q (q (w 0x32e0c58071066e 0xb443f582e912ad 0xb6c179809b0606 0x13c43aa81170356) (w 0x11b437e80e310a6 0x2741fc857d0a1e 0xd9c04f827707ce 0x13d418d83910afe)) (q (w 0x10841fb80cb0e8a 0x37403883370316 0x1d142bc875a8197 0x32c39b84410852) (w 0x37420083670dfa 0x45a065c18b0e72 0x37604880530106 0x197c06182d30771))) (q (q (w 0x26c21582fd1356 0x4641e8874503e2 0x37431f8755022e 0x100437e811f01c6) (w 0x1c404e80930196 0x75c1fc83e90dc6 0x110410f8337070a 0x24e20083670892)) (q (w 0x10dc04980a10721 0x1ce2049c071066e 0x170a049c0930dee 0x258428d409b8f46) (w 0x1fc4391899504fe 0x27d41ad809b0e8a 0xd9c226841503ae 0x1cfc04f83370802)))))) (q (q (q (q (q (w 0x1d0c065873b0126 0x24c19b80c100e2 0x112c060409d80e2 0x1c419b8093013a) (w 0x1c640f809f0212 0x24e1ad83590135 0x64204dc8e51265 0x15ec46d409d8bf6)) (q (w 0x154415688d6813f 0x27141cb84d50a96 0x27a060c2a30bf6 0x9c1db409f89f6) (w 0x2112065c13d05aa 0x12a410740dd85a6 0x6464be85d08317 0xc0c185804305d5))) (q (q (w 0x10ac1b4844083af 0x16b4160887083e3 0x161c3c887f104ce 0x11540388450841f) (w 0x14e42f7850c84ef 0x15ec33842a38a66 0xd762cd83fa8583 0x47a1c8c5ef11e1)) (q (w 0x142a1fac17b00c6 0xcfc16c41f383e6 0x15c44a740338066 0xfe60c486ac87ef) (w 0xf321fdc1310e25 0x3441fc43cd874a 0x2437340cd819a 0x11fe0048724889b)))) (q (q (q (w 0x71648c81c50e5d 0x1d7a084c1090e81 0xcfc4aa44f18012 0x101c190433f8686) (w 0x99c1134321873a 0x1bec3a543438b62 0x17a147c4cd051e 0x732283c55b0b3a)) (q (w 0x93a286c1310936 0x27a20dfc24d037e 0x14ae2b181810656 0x46a296c1e110e1) (w 0x4c40e645518202 0x4c609882e4839b 0x252a172ca2d07f5 0x17c415945638bde))) (q (q (w 0x4c6098820a8567 0x1c420ccc56b0331 0xfec211420b8afa 0xa662fd82988847) (w 0x61a2dac49d10d9 0x12644b241878ada 0x170e063873c8b6f 0x223a2e8c16d143d)) (q (w 0x126c3bb4607894a 0x19c600486f28c3b 0x5c00882cb0ef9 0x2772356c8b30036) (w 0x14ce299848903ca 0x1b062f6859b12d9 0x1ab237bc41512f5 0x1b042978381070e))))) (q (q (q (q (w 0x17b42e2849309ea 0x5ac0c6419f833e 0xe1c16c800d005e 0x1344174813f0a72) (w 0x6740cf848f0426 0x1042017c5ed0926 0x5ae2f685c50a1a 0x176a02bc49b00ad)) (q (w 0x17b42e2850d0542 0xa820cfc00b005e 0x2c01785c50a1a 0x41420a899885d3) (w 0x13ec02b84fd0356 0x22a42ab816b033e 0x1714286802f05d2 0x1642017c5ed0016))) (q (q (w 0xbc20d802f0bda 0x15e2508784805f 0x41612182a10bb1 0x1194230813f0a96) (w 0x136c283810482d7 0x1714286843702d6 0x272c249857908ba 0x2c017857f038a)) (q (w 0x18ba082c00b0942 0xa7449d82230092 0x9fc13a805f035a 0x1f74061810f0226) (w 0x171428684930736 0x1174253857f038a 0xcec005802f1396 0x12608282d10066)))) (q (q (q (w 0xbd400b804f0fd9 0x3442b885a6820b 0x92c1fc893b0442 0x45c0a780ff0ffe) (w 0x14041b082f10912 0xa8415c813f020a 0x26dc06a830d054a 0x1242bc845d05b6)) (q (w 0x171428681c51396 0xbc2bf83bb0926 0x441fc41058016 0x67e08180ff02d7) (w 0x15c4121c0cd0b4d 0x1ffc125893b0442 0x4fc0cf8119054a 0x143424982b700be))) (q (q (w 0x11742bf81c50b8a 0x504121405f9396 0x884111893b0ae2 0x17a121c57f038a) (w 0x1404121824f01aa 0x26e40a7816502c6 0x15e40248105091a 0xbc0e289cb08ba)) (q (w 0x124c2bf85c50a1a 0x3e410c402f8016 0x1a2c31c868713e2 0x92c2a382a708b6) (w 0x53c0b187db0486 0x161c23683fb0736 0x15c4e5857f038a 0x151a024c00b0012)))))))) (q (q (q (q (q (q (q (w 0x504322405f9452 0x24ec0ce857106ea 0x10b402f82230486 0xfec24980490d6e) (w 0x272c236845d038a 0xc742c38a690afe 0xe6c005800900ae 0xdd40a086788093)) (q (w 0x17a082c45d0ae2 0x10b4082893b0446 0x12400681650d6e 0x11b42c38a69063a) (w 0x7144e58057130e 0x124c1cd857f0012 0x2043ee40498016 0x88c32b8287000a))) (q (q (w 0x1cc202bc39b142a 0x9543704081894e 0x273c26441058e42 0x271c1f686b10302) (w 0x5062c380c7018a 0x26dc02f80b50a49 0x1f741da82fb080e 0x5960058a690736)) (q (w 0x1ae4188842d0321 0xc742c381648433 0xbe437a41658736 0x2c253802f0487) (w 0x5940a0863084eb 0xc7400584a7050f 0x1b8c2c38a690736 0x143c12981650282)))) (q (q (q (w 0x29a41cd831d08da 0xbc024826b0b0e 0xa1c370414184ea 0x161c18e8a690282) (w 0x143c1cd84a704ea 0xbc024826b08da 0x242410c41418016 0x2c12d808082cb)) (q (w 0x50433880090282 0x248c12c86ea8283 0x129c24781fb00ae 0xc742c38a6902ca) (w 0x2644004861d0736 0x143c005849b0282 0x2042017c02f0092 0x12614188a3036e))) (q (q (w 0x15e2c483eb0b61 0x5da0a0c3710d31 0x99c126416591be 0x22ac443421984d2) (w 0x9662b685fb099a 0x1eca135c4b30bfd 0x243ac427587de 0xa862fe869a850f)) (q (w 0x21c2174c34d062d 0x2082178c34b0692 0x97c37942f98a06 0x12740ab879a85f7) (w 0xc7608183fe862f 0x2c040825b0de5 0x14c08e40818f12 0xc4c006869680a7))))) (q (q (q (q (w 0xd2622e846b124e 0x1762040c2fb0101 0x13c0fb434b8b36 0x13e2548167072a) (w 0x7de03480670d4d 0x14921b0c5ef11d5 0xee41da839d073e 0x8361ce820c86eb)) (q (w 0xdfe203840f06fd 0xc444df863304e5 0xe562a2839d073e 0x6021f6c03508d1) (w 0x15ac13543ff8802 0x28618980a084d7 0x21fa208c261015d 0x10b635883110992))) (q (q (w 0xd0e2c383430301 0x245a13dc5c504f5 0xcac2d6445b819e 0x16a195c40d0882) (w 0x21ac50c405b8bf6 0x291c0ab83751412 0x14d414784df0e76 0x15b4266809d03e2)) (q (w 0x129c2f2840100e2 0x9ec3a286fd0bf6 0x1c638f87410e42 0x10c03088490771) (w 0xb4c295839f0616 0x129c41780dd06e2 0x6e443088fb0e9e 0x102c206c5b10b5a)))) (q (q (q (w 0x143c38f87410b0e 0x1ce413d87450e86 0x1c639c872100e2 0x9ee2a2839f04e5) (w 0xb540aa805d0e29 0x11ae1dc837505a6 0x183c0aa805d0dfd 0xb4c2fa44db8c96)) (q (w 0x1904344811f09fb 0x1d1c03080c88a0f 0x32606e82d3073e 0xdf416a81bb02f9) (w 0x47c2fa8063040a 0x192c064865b0c7a 0x109421585070c4a 0x8ac40584908193))) (q (q (w 0x226c50c884909be 0xa6c030805d05b6 0x1d0c3a383030ada 0x102c1d8857d08ba) (w 0x11bc220873b0802 0xa7a064c3770192 0x10ec030805d12b6 0xee43a383b70812)) (q (w 0x22fc0a688848377 0x13a427387d5035a 0x15b414d889b0466 0x102c201845d0e86) (w 0x23b4220873b0802 0x8ce1bb872108de 0xdf6215843b08d5 0x1b2c3a1856d0ba1)))))) (q (q (q (q (q (w 0xdf422082330816 0x3240dd82d105a6 0x1c8447b810904c6 0x1ce41bb871f0e82) (w 0x240a064c0710e7e 0x136c00082d505d6 0x171c13d805f0456 0x19f44ec84e10b96)) (q (w 0x19bc215840b0c5a 0x206443e81410892 0x23dc00583770192 0x1c8439c80710e7e) (w 0xfd2064c71f0e82 0xa140fe866b0c86 0x8620ddc705004a 0x5540a880251432))) (q (q (w 0x15c1f782d50376 0x102c2208449121a 0x216c220405786ee 0x18fc2c586588467) (w 0x11240dd811f0976 0xc240b983770816 0x5741a6820503fa 0x110400580570466)) (q (w 0x1c7c3a083770816 0x5ce26288be80af 0x1d0c21a837700ae 0x4240648745112a) (w 0x1ce4038873f11ee 0x15e38f87210e82 0x1eb2038c563015d 0x1a1202bc05702da)))) (q (q (q (w 0x24ec3a040c9884a 0xad44f741bb8e3e 0xbc39b423381c6 0x1c7c3a083db05d7) (w 0x181433b437d80ae 0x1c7c175874087eb 0xdf413b42eb80ae 0x1b8c02b860504ef)) (q (w 0x16743e7826288d7 0x124615a87bf058e 0x17c4371827700ad 0xd7213bc74500ae) (w 0x6cc103435d8636 0x15a103c5150a36 0x6ea26dc6e304ba 0xbc02b41bb88d6))) (q (q (w 0x1c7c3a084db0e6e 0xaa4203834289b7 0x1436114805e8a0f 0x14be1be80e301e9) (w 0x30c18480590dc6 0x1ecc43f83ef0a22 0x1cfc2738057086e 0x14ac1dd879108d6)) (q (w 0x155e26d82db04ee 0xd9c28883ff089d 0xbae2ab82ea87ff 0x13a42628781041d) (w 0x11ac39f827709ce 0xffc1ed86e2841f 0x21fc3ea81b10a3a 0x13a4084820f1146))))) (q (q (q (q (w 0x15c235873f09ce 0xb6c13b871f0a56 0xbac2e582a709b6 0x1c7c3a0893b04ee) (w 0x141c453420f88d6 0xfb2175c20f04ee 0x24f4297820b0a9e 0x13042be86fd06fa)) (q (w 0xc2402c82d11426 0x299c22e82db05e2 0x10dc01782eb0f66 0x2994084887100ae) (w 0x1cfc3a082770b0e 0x1c7c0dd820f08d6 0x25ba084c6e309b6 0xdf426d82ed0d46))) (q (q (w 0x4243a189e30dc6 0x12b4230420f80ae 0xe4c2e883390e42 0x11742b682d10d96) (w 0x113c16d820f0606 0x1a8c0dd846b0e7e 0x136c38f89e305da 0xdf402b81090e86)) (q (w 0x2f41e641bb8dc6 0x113c0dd83890fc6 0x1b8c1be856d08ba 0x278c2be82ed0d46) (w 0x136c02b81090e86 0xb6c2da87ac80af 0x15c39d872309b6 0x1c7c3a0846b04ee)))) (q (q (q (w 0x2f60a8816480af 0x15a084c25500ad 0xa5402b41658516 0x83e196882c8377) (w 0x9de22e84a907ed 0x20ba145c5790695 0x173c1a987d50c76 0xac417e42958f22)) (q (w 0x1e644ad89be85d7 0x8541568550865b 0x8ac3fd434b8a32 0xe26040876086fb) (w 0xab415884d113ad 0x14842f14393857a 0xfde41982c687db 0x137c27c82fd07da))) (q (q (w 0x203a1ffc0bb08ba 0x1c240f1446b90d2 0xaa40ed84ed02b6 0x76e14088d082b7) (w 0x1e9c12781d90fc1 0xbc3b141e38446 0x141e017890a89b7 0xee4107839d105d)) (q (w 0x20ec2d881b9076a 0x10042f245218b0e 0x18042f5850a8a5f 0x15602a85368aaf) (w 0xb64231814b1499 0xbd418982af09ba 0x1224243819d02ce 0x16820b3c45d13ba))))))) (q (q (q (q (q (q (w 0xbf414683fd0a06 0x43e0878113102e 0xcd42ab85390a15 0xe40ce82d90626) (w 0x15ac30885e3149a 0x9e40f98962851b 0x7ce1a488470796 0x42157c4dd1499)) (q (w 0x4434b42f585ae 0x13764d2810c866b 0x14e616c89750d2d 0x215a2abc33f0219) (w 0x9e428589270626 0x94c02b458988ba 0x164604388ba84a7 0xcd22d0c25f0dcd))) (q (q (w 0x12e219ac4150836 0x88c126824b008a 0x13042b589528b4f 0x178e07283f88b8f) (w 0x97c37486031325 0xf741ec86e88bdb 0x97c37443dd8bda 0xcfc19a810e8bdb)) (q (w 0x3406986970626 0x59c12b88b50026 0xf7c2b5845d0956 0xfec3f785a30aea) (w 0x271c4f88374821f 0x59e4af868d0d16 0x15d402a844b05bd 0x1564c984ab08ba)))) (q (q (q (w 0xbf406985570a71 0x22d427c8013001a 0x180c2d180bf00aa 0x97c22e856b0fde) (w 0x10442ba84ab0132 0x180c4c9810f04ae 0x113202ac3dd0bda 0xf5412f86e90f26)) (q (w 0x94202ac05505f6 0x177204cc24d06fa 0x82c08e800d08b6 0x178c49540bf81c6) (w 0xb7e14185e0821f 0x43e08780df1255 0x189c48385eb1325 0xeec00483e30de6))) (q (q (w 0xc4e12f8055086e 0x15d413085050b11 0x95c50382618956 0x15412f80bb0fde) (w 0x130414685c6866b 0xddc44185eb0a2a 0x15ac3f786e1094a 0x2ec26f84ab08ba)) (q (w 0xa3612f80550dde 0x10dc3f7857503e5 0x15405d84ab0ad6 0xc4c373828d066a) (w 0x8542ee41f384be 0xad408e8481058e 0xf2c179821585fa 0x26ca1bec6df0a06))))) (q (q (q (q (w 0x341eb86970676 0x11741be892700a2 0x15d414681f30bd6 0x15ac3f783130dce) (w 0x15412f80bb0956 0x9e2028c257066a 0x137c22e8349111a 0x4438741f38dde)) (q (w 0x9842de84d70b2e 0x7cc2fb829b030e 0x15ac12f87ef0aea 0x15405d84ab08ba) (w 0x249c1e58214830f 0x85628186df03e7 0x85400980d30225 0x264c2ba8697067e))) (q (q (w 0xbf4255845d0bd6 0x61c07080bb0a06 0x1fbc37084a504ae 0x1442b586ef06ee) (w 0x97c36f83130dce 0x340f9401380aa 0x17ac28189930026 0x1b7c2ba8257030e)) (q (w 0x12941bb83130dce 0x11743f786e10dde 0x15412f80bb0956 0xbf41fb401380a2) (w 0x13e437989070b0e 0xfb40cc896909be 0x1b7c2b5845d0176 0x12bc30082570fde)))) (q (q (q (w 0x14602a825f0026 0x2ee06280c705bd 0x241c2c3856b07fd 0x1fbc36f86f30252) (w 0x12bc12b860100aa 0xa3a02ac25f0026 0x4c02880550ad2 0x21415c811a8027)) (q (w 0x43403980fa80a3 0x5c0b5405580a2 0x106c348841501a7 0x34e00d80d28253) (w 0x20020b5c39909c9 0x131439541878a02 0x34a04cc24d0132 0x16ba0ccc417083e))) (q (q (w 0x1b820f9c2830c9a 0x13844d6421581c6 0x986149805684af 0x1f0a13cc6f90eb5) (w 0x10944ec428d8afe 0xae61bb81f10882 0x186a189c89508fd 0xcd62ea85350b0a)) (q (w 0x1cb413cc57b04f1 0xdf610f89a6867f 0xf5615a80e70c15 0x1b242d381ff1195) (w 0x4d44d588110fa2 0x73c02b80f301e2 0x14540fc84c104aa 0x1ec48c837713ee)))))) (q (q (q (q (q (w 0x2fc17e81ab035a 0x177c38e84df03ea 0x143c2bd83bb0df2 0x54c08e82b7067e) (w 0x8cc15a80e3122a 0x1cbc39983130dc2 0x744465407b851a 0x5243e881ab0b4e)) (q (w 0x1a7c17a8469026a 0x15c0bf81b90982 0x9541eb84bb0b5a 0x152c2ad855d0b0a) (w 0x245415b840b00f6 0xad411980e307aa 0xeec18987310df2 0x1ee37087330af6))) (q (q (w 0xa3439789190015 0x236203dc07b0e4a 0xbf413e80bf8e9a 0x1d6c0c285530ab2) (w 0xad437c807b0bde 0xa4c131407b8e66 0x266c094417f858e 0xad42f884550f76)) (q (w 0x24643bd817e830b 0x1c920bfc50f07b6 0x176c26f817f005e 0x143c0c285f1056a) (w 0x1cbc399807b0e4e 0x6f4120417f851a 0x6ac083854b0abe 0x27842bd88b90922)))) (q (q (q (w 0xbf42a8811b04ba 0xacc1b1835f0e4a 0xd9c2298129005e 0x1be415a85db02fe) (w 0x1c9c2f8828d0e5e 0x5fe287873300f6 0x1cbc01782790e49 0x1ccc03d8727051a)) (q (w 0x15a03dc17f0e5a 0x10ac220417f8f92 0x123a0d6c2f1030b 0x2c39241ff8316) (w 0x12ec482818084ab 0x10942c3840b0a56 0x130c2d942798856 0xa4e18d884e84fb))) (q (q (w 0x4744ce8083033d 0x22aa0cfc1150232 0x235428d42b38a96 0xdcc18542f589d2) (w 0x17c4049420f841e 0xa7402b409380fa 0x5160a28056853b 0x15a120c24100ad)) (q (w 0x34402b43138ae2 0xc6e2b7805681a3 0x15a116c22d00ad 0x52c02b4147828e) (w 0x98e11a82628297 0x15a0a6c2350299 0x8bc02b433f8f8e 0x6560ca8056845f))))) (q (q (q (q (w 0x15a16ec2dd00ad 0x1b9402b40fb81f6 0x336066805686bf 0x15a11ac235055d) (w 0x15402b427784ee 0x15e1ed829280ab 0xa4e251820502f9 0x222157c1bb0bf1)) (q (w 0x174436783830a32 0x3cc4f681ab0e4a 0x12842cb859904b6 0x15b426c875d0b7a) (w 0x15fc15083e50fa6 0x10742fe85bf0e06 0x10742fe85bf09ae 0xfbc14a40898536))) (q (q (w 0xa8606a8422852b 0x1eca1eec25b0dcd 0x173c3c883df86a6 0x42437343e38b0e) (w 0x1b1c44b86ce87cb 0x18402e80630762 0x181425383090606 0x257a1f6c3dd0e4a)) (q (w 0x16ac3468835075a 0x128c2738a130b6a 0xbc417483ed0eba 0xf9402487810cc6) (w 0x1c9415282a9054e 0x2241c4858707ba 0x10dc203840f07c6 0x14821f6c0890712)))) (q (q (q (w 0xd4c1f287ff0176 0xf7439285cf0f22 0xe242c383ed0b62 0x1b404b43f78112) (w 0x1fc0758063021a 0x1b3c0fc85510232 0xb1c3a68101043e 0x98c09087030c0a)) (q (w 0x18f44308725086e 0xa9415482a70c26 0xf742bf875d07ee 0x16c40c081b904fe) (w 0x2241c4858707da 0x6040dc886080db 0xe242c383ed0b62 0xfc127407f8112))) (q (q (w 0x25e11180bb0162 0x1f441cf805d10c9 0x161c2d88097076a 0xbc41748308812f) (w 0x8dc1da839501d7 0x1f4405d81788243 0x197403f80970242 0x16c40dc82a9054e)) (q (w 0xf7439284a30b0e 0xfb40c0806d0986 0xa5203fc0890712 0x161c3ff82810176) (w 0x1a5204bc7910372 0x139c45b80ad053e 0x9a4382815512d6 0x139c04b82270432))))))))) (q (q (q (q (q (q (q (q (w 0x173c3c8863b0a26 0x1b425184c300fe 0x161c1f685b10302 0xf7439280890712) (w 0x11a40a382a080db 0x17c4189883108ba 0x130403684db05a2 0x157c0de824080ff)) (q (w 0x22e405f84230a96 0x1fc1dc80c30f7e 0x53c0ab87590af2 0x86438288c501aa) (w 0x9940c981970502 0x1c9404483890e06 0x1b426d85f107ba 0x6e4012807f84fe))) (q (q (w 0x25e1ee872502a2 0x25c05d827b0769 0x198430b80890712 0x6e41ee872502a2) (w 0x1ffc1f2407f80fe 0x77c3ac407f80fe 0x1cac2c2824b02ae 0x2241c4807f0b5a)) (q (w 0x1b426d83dd0e4a 0x18ac13d854680ff 0xa0433186590d1a 0x91c3bf810903e6) (w 0x100403684db0afe 0x2241c4807f0b52 0xf74392815102ae 0x25c3d383e4812f)))) (q (q (q (w 0x1ffc084877e812f 0x15fc03f8401012e 0x16c203fc06d09b6 0x1a342c580b3075a) (w 0x8e40aa861913b6 0x28ac41a80c7018a 0x1fc1f282230ffe 0xf7439280890712)) (q (w 0x1a341d6854680ff 0x55c2c589c70b62 0x8e412789db02aa 0x88c41a80c7018a) (w 0x1c94044838907ca 0x1ef44af409787ba 0x1f44345813902ea 0x55c14180bb0cba))) (q (q (w 0x2241c481d907ca 0x25c13383dd0e4a 0x88c1f2409780fe 0x22f204bc097049e) (w 0x11cc15b85dd05fa 0x1c0c01e87d70bb6 0x27ca059c0d50be2 0xb1c1c682b70a32)) (q (w 0x16ac48a81d103aa 0xed4465827f0802 0x1c0c06280b7106a 0x1c941c4823901aa) (w 0xf940448097048a 0x136c2f8807f054a 0x1b4a044c3dd00da 0xf940598089148a))))) (q (q (q (q (w 0x136c03f82a5012e 0x1b61ee872500da 0x15340a7888b08c9 0x4d4260851b0612) (w 0xdec2e8817b05a2 0x18c43d82930e6a 0x1284287857f040a 0x21dc184407f82da)) (q (w 0x15fc131408982f6 0xa9c432409782da 0x99c46a8a5e8167 0x228c509851714ba) (w 0x161c5328871114e 0x1540288164816f 0x15620a867e80a3 0x2ee3d283f30791))) (q (q (w 0x4862bd859b0ba9 0xcec2af8a490481 0x17ec3e9888704b2 0x20209cc3130376) (w 0x1f6445d40818012 0x1eea0bac1a10dae 0xf5a03ec07d066e 0x66431141a181c6)) (q (w 0xbd406441bd810a 0x6040f884410193 0xddc25087f10502 0x35451d41d98b0e) (w 0x7ce2d0875e83bf 0x7760ee81e10ffd 0x7860cd86730555 0x128c0fe81dd0a35)))) (q (q (q (w 0x89e15a83908433 0x2b436980471399 0x17bc13f883510d6 0x1d6424e8157104a) (w 0x1c940f98109044e 0x18c480424584b6 0x49c46c86cf03f2 0x7cc1138759048a)) (q (w 0x1b9c3ae825b0e4a 0x68e0fe81a2824f 0x18620fcc4290f89 0x51412042458086) (w 0x171403d4247853a 0x246c296874e84b3 0x1aac357882f0c26 0x9a62d584c903e2))) (q (q (w 0x9a213dc1dd0b9d 0xa3439742938372 0xa764fe86e0852b 0x295212bc49504ad) (w 0xa7439382570982 0xa34397885f0b0a 0x204398856d0e4a 0xf6c22842579112)) (q (w 0xe3637082a18c0a 0x1cb4236848f04aa 0xe46146872f04ae 0xa4a1eec5e50e59) (w 0x102c0c0832b04ce 0xa4e2c387910976 0x1c9c14985e50e61 0x1ec12b872d0722)))))) (q (q (q (q (q (w 0xcae4f2851c84af 0x228a1c8c29d0e61 0x34408943238646 0xa8439243ed80de) (w 0x1ca4009872f005e 0x1cc2150c6e104ae 0xa84393829307ba 0xb2150c07b0a1e)) (q (w 0x38c08784510586 0x1ee4393810f87b6 0x71412a86e10df2 0x4c39782a10e5a) (w 0x17a161c2570e52 0x1704376858509ce 0x6c40d7881087e7 0x147427381dd0faa))) (q (q (w 0xa6c1f984c10a2a 0xddc06e84410806 0x1ec4fe88ed0e4e 0x1ca4009872f04aa) (w 0x6d43a441af8446 0xeac1d6832d0fa2 0xe741bb84410812 0x1ec4fe81af0e4e)) (q (w 0x1cb40e282550dc2 0x1ca4009872f0542 0xb0c398856d04ae 0x151440241af820a) (w 0x7b438287d501ba 0x12ec0dc81d10562 0x1ec20581810b0e 0x117424489dd029e)))) (q (q (q (w 0x62c061860884ab 0xc94169872d0772 0x23f415489bf0d0a 0x6e412a84df114e) (w 0x10ac0c084bb04fe 0x102c03d8587084a 0x9562be81af0e62 0x276426083251441)) (q (w 0x1cb40e283770b1a 0x1ec14c84250856 0x15b42d1872f035e 0x131c25089f684af) (w 0x196c3f386ab0366 0x118c01c82d9064a 0x163214cc4c108c2 0x137c12b42a186ee))) (q (q (w 0x95e12a801308ba 0x23d4105826d07cd 0x1be423084630072 0x95c22e89730ada) (w 0x4c2be843704aa 0x8842e5824a8587 0x54c39683cd0542 0xb0c26084d7099a)) (q (w 0x1224176814f00f6 0x9542b68257090e 0x1cbc2be845d035e 0x21fc1ef42558026) (w 0xa74398852b016e 0x130439383bb035e 0x1ec009872d038a 0xb0e1b5851484af))))) (q (q (q (q (w 0x121c16d825504ad 0xc7212bc57d08ba 0xff408d431d8abe 0x7ac0f6831d0ace) (w 0x133c0a983a502d2 0x25cc12a872704ae 0x1174244848705da 0x16405242578afa)) (q (w 0x714181830706f6 0x14cc0f281ed0e5a 0x12244b9801302d2 0xe448f848705b6) (w 0x118423182d10066 0x2962be845d04ae 0x5a40f581ed100d 0x12240a780a50626))) (q (q (w 0x2962be845d12e6 0x15f40f2c93d0dc1 0x7ae2a782550e4e 0x149c285819d0469) (w 0x113c228835b0fe6 0x1ec2e286e107b6 0x954393845d0b46 0x1c9c1c881eb014a)) (q (w 0xa7439341ed84aa 0xd2212bc255046b 0xa762be818b05da 0x118423180e711e9) (w 0xbcc0fa84c1023a 0x7141a4850b016e 0xa942be845d0e5a 0x4c39884df114e)))) (q (q (q (w 0x114a05bc5c5053a 0x13e430281650a52 0x1be445382a5016e 0x29426f82550e4e) (w 0x95c39881ed03d6 0x102c1f140a580f6 0x94262887f0302 0x161c31d84350776)) (q (w 0xd4c11483230452 0x161c31d81af114e 0x12a4396807b086a 0x27fc32f40b7814a) (w 0x1140b086510d1e 0x2da073c24b049a 0x18ec1a980e70446 0x6bc21a8587114e))) (q (q (w 0x294254872d08da 0x17f440d40b780f6 0x109406187270482 0x6ec2b681af07de) (w 0x24ac2fe83e681cf 0x117c0a586310b7e 0x6ec2b680130482 0x149401e80cc82cb)) (q (w 0x39c0b280c3076e 0x151411585cf06a6 0x6bc37c82210a7e 0x85403d80a50952) (w 0xdd2066c0b70e62 0xddc21581d30b4a 0x594061823501cf 0x1cb423681af0df2))))))) (q (q (q (q (q (q (w 0x2dc39882150952 0x334125824d008a 0x336052849300f6 0x6541e9810907cd) (w 0x4c066855f0aca 0x2dc39882150afa 0x1ffc2d380e6819b 0x1e9c3ff8045046a)) (q (w 0x6bc05b8731019a 0x12a4396846d0776 0x2de03d80a50926 0x792066c9fd04c5) (w 0x1974345895f0732 0x41406687310092 0x6bc009857d0b92 0x1ec05b82a70552))) (q (q (w 0xe7c51740cd88da 0xb4c33d81d681cf 0x1a140d989d90cb2 0x109421582a113ee) (w 0xa9c066872706ee 0x1ec05b85cb0552 0x29424984a90e5a 0x6bc009846d0e5e)) (q (w 0xb9c03240a58776 0x1d1c1818021012a 0xb4c0a0861f0772 0x6cc4ec86590812) (w 0x1cbc15089f70d0a 0xddc212842b051a 0x19639484e1092e 0x146c28a81b30cb1)))) (q (q (q (w 0x1ecc21883730d3a 0x3361ed844e816f 0x138424b83bb016d 0xd9c06686e0816f) (w 0x291c058817e819b 0x146c28a81b30cba 0x125c05b83ef019a 0x6bc032872709c2)) (q (w 0x2e2032c0a50e52 0x92418980fd0162 0x197430784610c6e 0x1042e784c10336) (w 0x150422c85150366 0xb4416a85430a76 0xdac0ae847d0612 0xc3c1a68a6711ce))) (q (q (w 0x143c0d784b700ca 0x29439484e1092e 0x29ac3944041851a 0x74c3b34065854e) (w 0x125c1bb80b785ea 0x2da05cc72909c2 0x1ca424b80cd09c2 0x19402080b90e4e)) (q (w 0x3043984041814a 0x1cb437c82a9114e 0x1ca427681d10082 0xdc41814065814a) (w 0x1041ee40b785a6 0x185451e88488173 0x20e4185839f0042 0xdd441782d306e2))))) (q (q (q (q (w 0x9e40c082e70372 0x1094215840b0976 0x1c9a060c5870936 0x2e439880c1071a) (w 0x1cb4146872f00ca 0x29439481af0082 0x19602388248083 0x1ea020c04100f5)) (q (w 0x6bc01787270852 0x10614a80410e4a 0xdd2052c14b0481 0x5ac0b340b9807a) (w 0x2c432e89590e52 0xd14020840106ea 0x1143d340cd8b0e 0x38c18640458ffe))) (q (q (w 0x33402282a504ba 0x1b841ed81050502 0x16c439281810372 0x1ec3978587005e) (w 0x10543988153051a 0x104200841d0836 0x3f615285a6819b 0x38c21083b9122a)) (q (w 0x10a4428832505a6 0x6e4140829304d2 0x17143f8818103b2 0x1cbc020840100f6) (w 0x33439385a3051a 0xcec26e407b8dc2 0x1ec0bf41058066 0xb6c10a83d680f7)))) (q (q (q (w 0xa6405b85550ac2 0x12dc270858d0572 0x15b404087250e52 0x1ec22084250e62) (w 0x1ccc1bb80410802 0x1cbc28781c504b2 0x1a0a0b2c0cd0e4e 0x75c1cf8043018e)) (q (w 0x37405b83b90e8e 0x11ea021c37705a6 0x10c15c84df0b96 0x11b422e82ed0afa) (w 0x110414681c502ca 0x1c9c200850f06ee 0x1ccc0408725019a 0x107c0a9834504b2))) (q (q (w 0x1ec3988041082e 0x5ae058837482cb 0x54c1a2891d008a 0x1ec3988417083e) (w 0x1c9c02084010882 0x65612c8733019a 0x65405b84750ffd 0x7fc20084410b96)) (q (w 0x1ccc06687270e5e 0x1cb40c5872904b2 0x105c20f815302ca 0x20439287310082) (w 0x217434f419580f6 0xf40cdc85501c6 0x24740b580870dc2 0x1b241b88367068a)))))) (q (q (q (q (q (w 0x66c370403d86f2 0x1b24043836505de 0x137c0ca836706f2 0x107c0a980810e4a) (w 0x1ec3988041082e 0x11da0cac0cd0e4e 0x173429d853d10de 0x2c448e403d807a)) (q (w 0x11dc06e83b505ce 0x16a06ec53b0a7a 0x38c08c810b0202 0x173c15286f90dc2) (w 0x65401e844101ba 0x1c9c200872f03fe 0x1cb40c58729019a 0x105c20f815302ca))) (q (q (w 0x20439287310082 0xa3412c873300f6 0xea201ec6e10c62 0xacc2dd4041894e) (w 0xab418d84d9028e 0x27416381bb05ca 0x24036407b8376 0xf2066c00903e6)) (q (w 0x27f406640dd84b6 0x42e2bf8263019b 0x130437783671181 0x10744bb813108a6) (w 0xcc437a810b0bfa 0x14144644131819a 0x1b7c22e84ad090e 0x4c4375857d05da)))) (q (q (q (w 0x33422685fd0216 0x1bac0c586ee8217 0x1134085849b0942 0x23e423e410b819a) (w 0x9ac44e817a8263 0x124c00986eb02ae 0x20242b485770b06 0x1f0c2fe83d9130a)) (q (w 0x54e085844d0de2 0x54c4fe825f09e1 0xb64172410b8216 0x104c4b34153801e) (w 0x17f414d89e701a6 0xb62085c9af0216 0x1ee09c807b0296 0x1b120b2c4d701a5))) (q (q (w 0x65618d86ef0ba2 0x1bc20cdc10b04a5 0x6be08588ad019a 0x6ec2df82af02c9) (w 0x42c20e833f0b2e 0xe0c0ca41658bfa 0x107406688ad08a6 0xf425385fd0216)) (q (w 0x17e40b281af0336 0x33608581bb083a 0x202085c2a904f5 0x152403f41658c4e) (w 0x6560b6857f0c0e 0x9120cdc4010669 0x6be18583030042 0x8fa0d9c40b1075))))) (q (q (q (q (w 0x1e220e2c2a90092 0x74e00981d18816 0x1f2a082c1050225 0x7662b684c10536) (w 0x22440ec83770655 0xa6c3ab85e70e06 0x76609384a3019a 0x25720d6c1ad0729)) (q (w 0x3943a841e586ee 0x216c22140df81be 0x128c00540e58282 0x7b624a800a83d7) (w 0x7d620d838708ad 0x14da0ffc49f0f99 0x13d4057879706b2 0x2be25485ef0efa))) (q (q (w 0x62c25487f513f1 0x28142ad8230842b 0x13d409082148443 0x85638387970bde) (w 0x2be10a8707015d 0x73a10ac0830ee1 0xf6c0494235842e 0x8fe26a897e8127)) (q (w 0x2302122c353101d 0x34405242498986 0x93615985c0814b 0x94e2d3804506e9) (w 0xb6212ac4b50f81 0x247c22a415f82be 0xfe436f83db0c0a 0x15ac0af42578592)))) (q (q (q (w 0xbc38b83f90966 0x57e16482570d6a 0x13340a9833b1389 0x95e16483f90e36) (w 0x9fc06180330209 0x102c082c83f0772 0x1afc16882570b46 0x1a9c172815f82be)) (q (w 0x8fc2a9834084af 0xc7c4f683f90bf6 0x95c18c83150d4e 0x15b42668469029a) (w 0x57c16783f904aa 0xc5418f89c90d4e 0x68211fc2570632 0x6412b42558af6))) (q (q (w 0x9662bd835c84af 0xdf20c3c579030d 0xf6c03e425b8716 0x9a62b6828e80fb) (w 0x15a027c4f9009d 0x15ec35040578af6 0x68e24c81a284f7 0xdfa147c6290101)) (q (w 0x84401e42958816 0x84e109803c8423 0xf2104c2090079 0x12d401e421b8436) (w 0xa76256803c8533 0xf2150c4b10079 0x1ac01e421d843a 0x58e0b1803c80d7)))))))) (q (q (q (q (q (q (w 0xf209fc13f0079 0x63401e41438286 0x5a60b68168807b 0x12da0a6c16d0299) (w 0x5b4131418d82da 0x1ee0a9807a82db 0x6520a9c50f0ba1 0x17ec03d41958a1e)) (q (w 0x8fc3538257062a 0x16e4060407b87f2 0x9544fc86a90526 0xb2c03d818904ba) (w 0xc6418f8315059a 0x8fe3a8816d0313 0xa6411f81090d79 0xfe425984a90d76))) (q (q (w 0x1af40c48108847f 0x121c0f781688313 0xb2c167857d091a 0x62435d41ef847e) (w 0x37435e418983de 0x15ec3ad41898312 0x624146875083df 0x9540a688ac84ab)) (q (w 0x15ac3088467038e 0x57c16781890ea2 0x24fc0c04189847e 0x740d281cd0952) (w 0x2c35a8189025a 0x57c1fc840b094e 0x147c22a401d80f6 0x62c30284651376)))) (q (q (q (w 0x4b409781a50952 0xbc35a818907b6 0x57c1fc801d0d7e 0x10a4147401d859e) (w 0x126c35d877d0d52 0x102c0c486b50016 0x7451c82cb00f6 0x624283407b87f2)) (q (w 0xc7c18c807b0d7e 0x7600e8a39062a 0x7600e825f0ea1 0x4fc01e407b8d7a) (w 0x344123403d8426 0xb8a096c55f0a96 0x46a097c5970536 0x4c470411b810a))) (q (q (w 0x15743d781a082bf 0x38c2bd871d023a 0x68627182c28313 0x6962ed82f90bb1) (w 0x8ea018c0310299 0xa0411282011306 0xbf20e3c6490cb2 0x1ff446941cd8a06)) (q (w 0x21b445784df0a86 0x1fa4436420182ae 0x101c24c84e108de 0x1ebc08e4213881e) (w 0x22c03d422587a2 0x46408e80ff0202 0x8fe0d086888117 0x37412f81830ed5))))) (q (q (q (q (w 0x82610481aa848f 0xa601580290fa1 0x6ec015c2690fa5 0x95e1ac89ea84ab) (w 0x36626680d90055 0xac3bc88cd1455 0xae084829b013a 0x36604e84a901b1)) (q (w 0x98e15081630665 0x4400b801b00f5 0x26d420c84130023 0xe40a64017813e) (w 0x96403e80d28037 0x140c10881aa8073 0x17642ed82c70b3a 0x6ac09f8840813f))) (q (q (w 0x152c2ce80d30a06 0xfec2ec828b0bb6 0xad4145414d88ba 0x966049807d01a6) (w 0x4201cc0930071 0xf202bc09300ae 0x1d545078523009a 0xf602a86f70242)) (q (w 0x42026c07d00ad 0x86c1b087f50702 0x15627a86c10542 0x21cc43a81f50021) (w 0x58c02785d680af 0x1fe422e82a109f2 0x91c3ab404f8436 0x3141d881ae80fb)))) (q (q (q (w 0x58e0d884bc8127 0x15744948937079d 0x6c62bd85d90bb6 0x27bc0fac9150021) (w 0x102c1688104848f 0x26e29d809a820b 0x251c0d085ab0e31 0x15743d789808343)) (q (w 0x3a42bd871d023a 0xa2e043801084d3 0xe0427d819b07e9 0x5403d419b8022) (w 0x8fa007c019001e 0x20d406280b1141a 0x12ea00ac22306da 0x6611180150136))) (q (q (w 0x1bca04dc2b50311 0x12120c4c09b112a 0x6cc38c83ef0342 0x77452341b38816) (w 0x169c0f186d31196 0xa040d980c5018e 0x1bbc3dc84350032 0x1ba4111840b13a6)) (q (w 0x1bac1dd85c502fe 0x664e5809b0312 0x3741f382b50361 0x6600c85ef0afe) (w 0x3342f880390de5 0x16741088208818f 0x520c4c5d9058e 0x62426f827f148e)))))) (q (q (q (q (w 0x1bac21a82b50bb6 0x31c0bf85f10dde 0xe44e5800f0af6 0x66a00ac0190be2) (w 0x1ffc06a814f007a 0x270c3fc82a50f4e 0x86c2f8857b0de6 0x5c00782c1033a)) (q (w 0x5fc00c8015009a 0x5e26f88d2802b 0x1d1c01180210fa1 0x37437340198052) (w 0xe600a89cb0016 0x2c01ec0dd132d 0x5401c850f024e 0xe6017806c802b))) (q (q (w 0x1a22026c0d50e39 0x31e4f8836d04fa 0x6263b281ed0ead 0x66e03a82b5048d) (w 0x1f4451f82830809 0xce41c741b1906a 0x1cc0558483039e 0x6ce03e86e88157)) (q (w 0x73e00c83770ca9 0x3820f1c29d0029 0x61c007856d0332 0x1bcc00a80e18bce) (w 0x3843c2418781ba 0x12e452581ce8413 0x73e25087ff008a 0x13042a580170a29)))) (q (w 0xa740a1846508ce 0xf9c082820b08ba 0xddc0e782a501ba 0x11b4007857f0942) (w 0x102c2d183bb002a 0x1ba20c3c1870fca 0xc3c18701ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378741267),(3,215419098104922177101034045444),(4,2072663),(5,8121024599),(7,163),(8,14631420108),(9,2040039),(10,140203168571432),(11,1148555358362910831),(12,508963939007504389),(13,887303695665373225),(14,84122438516868),(15,3837138962656239214599),(18,274751466596843564),(20,4630945797),(21,633902076238798187578885390377),(22,8117540273316076634245),(23,15100485719),(24,774709855079800873),(25,1613965),(27,1099005867595169941),(28,15101247609),(29,7231902889799566033029),(30,126451958226984),(32,544961945942671367),(33,2292169807571997599905011974381621),(34,4161183751),(36,69827377405997),(37,972895727280881799),(38,77078245480486929828397079),(39,9445818460255831736360),(40,9408569145403833983028),(41,109414158811271),(42,9445881516150925041704),(43,9445818456959042117785),(45,9335137973273452036258),(47,36876001039406278252265522),(50,39036219867143),(53,84122371432488),(54,123709420413014),(56,140203907670230),(61,9798992004),(62,123159664861280),(63,1107952036370259985),(64,1015895),(68,4990062091780815244786372289306632),(69,855778498073247876),(71,113812205592726),(72,126457864577158),(73,15089905077788319588373),(75,83571004317737),(76,37783101241483073398423556),(77,1148549861811609753),(78,139104395600034),(79,633902378211953653603483533352),(80,138553499295951),(81,8301732974134400450693),(82,1098981675117879348),(83,936845489248256133),(85,594278925639649451553334632584),(87,1148550411634606176),(88,218256615055366),(89,38385719301231086422605830),(91,57181114835014),(92,74223209529364),(93,8560329651540451844118),(94,468401852191678500),(95,1148550408748613794),(96,314474553374966072613423276078),(99,1783494179499393084),(100,172884214058004657791356654391719614857274),(101,1315096174658945061),(102,2072801),(104,10000310324),(105,131956026753228),(108,1153060609002889378),(110,1253416),(111,9150553418602596302968),(112,140204713050343),(114,38084742400591768169594912),(115,8188084243),(117,572025879132758024),(123,797194311400996872),(125,1148513574035144756),(126,105009132249109),(130,1135030264621146209),(132,1253428),(133,69827176079407),(135,72544072586070681162367129),(138,113812205387921),(141,104465349951633),(144,1153061708313092311),(145,9408979020804318355618),(146,16980517069),(147,140202094755926),(148,131956496638158),(149,17114808569),(150,138000320208948),(151,140754468896987),(152,65289926854594811069251607),(153,118761685827737),(156,139104395493428),(157,1315075283132653572),(158,1315079681447600132),(159,11611185192),(160,6510190624),(161,11074052136),(162,95118829854772),(163,11611185204),(165,11074052148),(166,5192928282312656560887890680725544),(169,9150684000998402629649),(173,572014334193319983),(174,508963938873499696),(175,2039910),(176,10847144907794660253702),(177,508963937866719277),(178,8523620439),(179,37783433327923394043617286),(180,95668719894569),(181,1787979634835890182),(182,136349642825769),(185,563012081197359145),(186,9150364261369926058000),(191,426024),(192,69827377856604),(193,8120885289),(194,572010485164671055),(195,77077876446512512623878184),(196,8486511197878790004832),(197,132506655056079),(198,1117024664621465641),(200,110621398517234025747955790),(202,544997682687844369),(204,139104328851662),(205,1148536112546979981),(207,8855450584056750850193),(208,37783101295548811465695252),(209,508963388110790697),(210,77380661402826373730762914),(211,62128917299292),(212,468412297619251205),(213,102266259734690),(214,314474552489432275736028872748),(215,15089905070640688439314),(216,4611924734499090497540),(217,15034138720),(221,16980090932),(222,76473413455611269498413199),(223,10847144909993683369990),(224,633901773675207330398156898449),(225,9003029042445480730772),(226,1819524076835168309),(227,14499703821029274386472),(228,990880988799352980),(229,1144052852273717341),(230,1148549312122691746),(232,1135043453593067613),(233,1135034107744231517),(235,98531291680774055686422596),(236,9408979005953461108777),(237,68725651234869),(238,7449518127),(239,83020040544297),(240,567488191557648428),(241,140203369898024),(242,131951059804241),(245,66528037494825),(246,66528037625943),(247,140203907539106),(248,69825498677327),(249,14362280022),(250,113263389425814),(251,9297848144166682435708),(252,572017632325853206),(253,5839142919),(255,56631157776425),(256,77078245340800566065414185),(259,279807698175818431620207411216),(260,1148549861877973104),(261,1040450275608117380),(262,572008835897319450),(263,4612235519711314026504),(265,314474553079777631188864909353),(266,9150283198226370691192),(268,4464621016579626623017),(269,16174686248),(270,132503030603816),(272,9408924972660920344783),(274,1035946675980976278),(275,17114734823),(278,12550823988),(279,14429610036),(280,140204511731943),(281,140202162643097),(282,8892393596405767504012),(284,562979093835259945),(288,9002857882567748780084),(289,17046683688),(290,33854018585813373099032620),(291,1148536116171227286),(292,38388006967746843095203917),(294,76473561164703737054724260),(297,414378449953079349),(298,1153060609002889268),(299,9445818463005751959728),(300,77380661375804778315702425),(301,132504909652104),(302,123709488152729),(304,1548340),(305,9076883578784056729640),(308,9408920467960707399815),(309,136905372737751),(310,14765203603),(311,17046683700),(312,2576173062949496708950326680076364),(313,1252047979570151442),(314,3542202751401069215764),(315,132506654711860),(316,38388006963243243065303110),(317,9445881516149850865826),(323,139103657705574),(325,119860458823823),(326,2039848),(328,558479892791279653),(329,572025879669776478),(330,4612190472718380548112),(332,16175145000),(334,15638257704),(335,373841655125557252),(336,132506789404712),(337,596758434119235748101247860910),(342,12819202210),(347,17114292374),(358,950348591616016516),(366,83572884029492),(367,37781182604447477131264004),(372,69827377619015),(373,12819341474),(376,69827377635407),(379,126457663250566),(381,16913473660),(382,12685000866),(392,224306412503116),(393,2007092),(395,544992184458616854),(400,68725785714714),(403,9408956502255955804280),(404,1116976830361927800),(406,38387564160312983222321196),(407,1639371844329447468),(417,4686035995257410584622),(419,1067415241073745991),(421,97317651882126),(424,69826572378191),(426,7231862348606625349765),(427,131956429430928),(431,1080994216388567092),(442,50582769532934),(452,16913186940),(457,77380624486820780615131298),(459,77380587606848379209236642),(464,69825901322327),(465,1099010815733375172),(481,1751970078263722028),(482,51132794249236),(483,74961518311344329976873080),(488,118761685827734),(490,17114521747),(497,38388006891177951707627582),(498,14362001460),(502,990895281846394932),(503,6376087572),(504,9445881515601101832342),(508,131951194325124),(518,2576175541550285603678543988293673),(529,1153061708446924950),(534,15053106175678301700140),(537,1117016417478754424),(538,8389533773),(557,972861642219069573),(562,129757942939812),(565,2576143351783574328584661903982636),(567,572019281996005417),(569,140754602549398),(581,224306882388046),(604,387343656371265542),(605,68727664812092),(607,1108003719122149526),(632,139104865665144),(633,9445849990953130721400),(638,468427692728197137),(639,558480992504234021),(644,1080995317645164718),(646,36876001039406278252265531),(652,102266460979345),(656,4686036006254473232404),(658,405366852047486982),(661,572025879132741702),(663,16980516957),(689,17114734799),(704,16980517095),(712,932341891499958408),(713,1008890439170834528),(714,508960088904769553),(719,74357940935341591244529842),(723,47283161178133),(730,544996034964144169),(731,572019281995571222),(732,69822545518633),(735,1153060608667254972),(737,5503361029),(749,140754603065534),(754,16980517084),(762,468427692124217361),(774,216055242866692),(775,218254266122244),(776,1121526065158439108),(777,213858904293420),(778,222652312633348),(780,224851335888900),(784,1153060607593136290),(785,9335043388883439091857),(790,3252503),(794,3219739),(796,3318043),(801,3318049),(805,3252517),(807,3350821),(809,3252519),(812,216057927548972),(814,217707194990636),(815,216060075294796),(816,222105241501740),(817,224854020571180),(818,65287639629436765950222345),(819,558479892791279660),(822,3350845),(827,1153054010859290831),(830,3252551),(832,3318087),(834,37783101318059662709833774),(837,26643054691),(838,27381252195),(841,9150512914246113869944),(850,56628204609558),(865,62126970707985),(870,1117012568181407864),(873,387322213545590788),(878,16980582641),(896,16912449588),(898,4094124070),(902,14832672850),(931,508963939007627272),(934,132503634845858),(935,69825498669118),(936,1116972980930379896),(937,1837530776884428881),(941,140204243296418),(960,4612104896077579534380),(967,56631157776466),(968,69827377741886),(970,68726725247044),(974,314454301247743588044143378436),(975,1139538264241840292),(976,572024230469492798),(980,567488191758958631),(983,15436669071),(984,4685981960860659482665),(985,3542202753600629358668),(986,10268639272),(987,4132561606655657492524),(988,68727060832350),(1000,3557064724),(1001,1153060609002799292),(1002,3320765255823988736044),(1003,17113989262),(1007,138548666441821),(1010,16107044904),(1011,4575283472122610548780),(1016,69827377725500),(1017,1099005867595538637),(1018,9445818464106941358256),(1019,140754468454576),(1023,4161183782),(1025,12751847447),(1028,83572547723273),(1030,131949516365864),(1031,33854018585804027250196524),(1032,4026966052),(1033,7383104139014942495836986222895145),(1034,16980336855),(1036,62128917299232),(1038,508960088904769543),(1041,508960088904769544),(1042,3557081110),(1043,140750106255527),(1044,12752216214),(1047,4132561614353581309996),(1050,4026966036),(1051,508963939007643716),(1052,68727664689229),(1054,68725651431484),(1055,68725986852924),(1057,572019281995948073),(1061,83571340443700),(1062,563000534983155732),(1068,563017031214342189),(1069,4649007398023202455628),(1075,572019281995628561),(1077,468396903785209861),(1078,495453140528185385),(1080,69827377872990),(1084,9076838540034976899143),(1086,69825498669088),(1087,8389492827),(1088,218258896773124),(1091,1153060609606951100),(1092,572025879736934494),(1097,468430990793490473),(1098,17114833111),(1100,508967237542346793),(1103,118210251858055),(1104,140204713083100),(1107,69827377872958),(1110,2039860),(1112,1116976830227726456),(1115,468400752277233669),(1116,140754602655920),(1120,4685981960860727042128),(1123,66800715545551981398753420),(1125,567488191758975020),(1127,1139543212446990500),(1137,68725651152941),(1139,468430992672809039),(1140,74959046177398833338679416),(1142,8523595835),(1143,141295700902000),(1145,572024229395554336),(1148,118761684787223),(1150,8523726907),(1151,1085494518219399313),(1155,17047691390),(1159,131956831232041),(1161,1153054008510218385),(1162,14698397846),(1165,1824027674583752780),(1166,1783495277937418316),(1170,120409140920460),(1173,8523368657781697724548),(1175,792713258406576263),(1176,468427692862636064),(1178,5172623572859092951346104903368742),(1180,927826195701170310),(1185,9445872508948918534306),(1186,1099002564899086405),(1190,76473118352771226833289380),(1192,572019281996030039),(1196,69825901010991),(1199,67076786634805),(1208,1153060609606951132),(1209,9076870068535266394247),(1212,140754468872412),(1216,1148536116573946006),(1220,1108004270019068039),(1221,140752589619405),(1222,972895730904801415),(1223,1108012516356276359),(1233,1787976332609732614),(1236,1085480221950484616),(1237,623987370962314238804687421576),(1240,1108005919353659542),(1247,4685878361574743728172),(1249,140753663434957),(1251,224853684822022),(1252,119860593524888),(1255,563017029805056045),(1257,563000534513369133),(1258,131957436235919),(1260,307043285955930541509908742220),(1261,2140020493476518051844),(1263,135802438254779),(1264,140204511600855),(1271,1148536116372553878),(1272,217711691669582),(1278,139103322169497),(1280,572019281593229374),(1282,9408884439714182652111),(1284,495453140527923222),(1285,495453140527947798),(1291,118761685827763),(1292,234199826416320516),(1293,1783478785128718412),(1301,56629010014249),(1306,4685981958111477760041),(1309,56628405936150),(1311,68723436593172),(1312,8486475169637231739030),(1314,3557105669),(1315,60480119693319),(1319,572024229798355023),(1320,8389353540),(1321,6174449683),(1326,68726725271643),(1328,508967238012370989),(1330,4612235519711716900941),(1331,57180980633668)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c0e7c4a10ddd 0x61e0c380dd0dce 0x17bc09082210021 0x1614118412189ea) (w 0x4841c4840b0b5a 0x14c43fa81230982 0x17bc27a82a1015e 0x5400781870436)) (q (w 0x281415a814c815f 0x15e42f8805508ba 0x78c00a80af0072 0x73404f401582fe) (w 0x3c2f882b50bb6 0xb9c40e40558af2 0x2444a81d8813f 0xb6c10040af802a))) (q (q (w 0x15ec1e983d10aba 0x26c0b6412187ce 0x1b4a091c0150afe 0x128c51d809f0032) (w 0x102c52981eb0033 0x7ac09183890eb2 0x482057c0af002a 0x49c51d80d50136)) (q (w 0x2bc3b9849d0016 0x1ba2057c0150afe 0x2bc3b481890136 0x2bc0918038815f) (w 0x188a070c0e1015f 0xc22090c1990b26 0x48e1b5805d05c2 0x21407a82fd1355)))) (q (q (q (w 0x1b640cd81f70a32 0x3c41a80c300fe 0x5361ea80e3002a 0x2264411845d10f1) (w 0x53c3e8816f02e2 0x53e3ff80450972 0x5320c3c1631195 0x8640a78187056e)) (q (w 0xad4071811d06ee 0x2bc2bc85c501c2 0x38600a84a30776 0x536140858b0975) (w 0x78436981fd003d 0x7e4ed87ff104a 0x8e42058a53029a 0x128c1dd85c501c2))) (q (q (w 0x38600a8a450446 0x294c30781db0cb9 0x1a40a48354829f 0x6ac2c9807b05ae) (w 0x1fc36880850106 0xadc08e83d5048e 0x3c07082b501c6 0x5b400a80af0af2)) (q (w 0x2ba070c0150afe 0x1020c3c0e10412 0x20940f086d303aa 0x5344e989db0ffe) (w 0x17145298223148a 0x61c20583bb002a 0x962020c0e10ed2 0x10602080af0be2))))) (q (q (q (q (w 0x10602080970029 0x2be00a81eb03b2 0x88c5228239003d 0xe242058a53029a) (w 0x1043ab85c5015e 0xe400a84a303d6 0x60c3ae401f8082 0x54020801f0073)) (q (w 0x282c1528016803f 0x42200bc15704a2 0x13400b4041803e 0x171442540178af6) (w 0x92026c041003e 0xad449a870502c6 0x1bac0ab83770346 0x10420584a30af6))) (q (q (w 0x9600a801f009a 0x2be528894510fd 0xd4c53389450a29 0x82c0a580af10b6) (w 0x17142bf843507ce 0x5425183bb001e 0x104220831308ba 0x134205801f004a)) (q (w 0xf9c4c4402586ee 0x15742af80a507f2 0xad400b822f0a96 0x128c2bd857f04c2) (w 0x5400f87650212 0x231c0694017804a 0x3444928113058a 0x3ea052c14500ee)))) (q (q (q (w 0x22e405380a5010a 0x28421083370a32 0x1441f681030202 0x82c03f80d10da2) (w 0x54007857f07ce 0x7c13085a30af6 0x13401280170082 0x9602e8178802f)) (q (w 0x3ea020c2b50349 0x176c0f4807b025a 0x278415a88b904d2 0x3c2f88261045e) (w 0x167a026c017003e 0x3a44c04051845a 0x157409683f905e6 0x17c4020822f13c2))) (q (q (w 0x7c00b804d0af6 0x4243774017801e 0xf9200bc017003e 0x540f58017003e) (w 0x5e00a80170072 0x740a480690155 0xf5417e85190356 0x4740418085056e)) (q (w 0x4a200ec0e3056a 0x3c0f7401f810e 0x49a020c0170073 0x143c00a80410306) (w 0xcbc2d94015802e 0x1b4a00bc40b107e 0xfe5298a45007e 0x209401f84a702f5)))))) (q (q (q (q (q (w 0x534529823913b6 0xfe2058a450446 0x184c32780cb0179 0x14fc2c586ab0d62) (w 0x102c2d88017107a 0x192c3348284802f 0x99c3d48177027a 0x22dc1dc4017802e)) (q (w 0x2b412740418352 0xfc00b404d8456 0x112200bc40b0082 0x190c1808063023e) (w 0x5f401fc2ab0cea 0x102c41f85b3036e 0x1e52020c18f0326 0x6d40dc817d007e))) (q (q (w 0x63c0c9840b0082 0x1eda00bc4a7002e 0xfe2d885af081e 0x1ffc0a68a5313b5) (w 0x88c11c40418816 0x16c40dc85ac8143 0x1040ea81e0814b 0x102c4718a45029a)) (q (w 0x2ae03989aa814f 0x14e3d7805305ed 0x2b60c089cf105d 0x112420588150de5) (w 0x2be06e86ef06ee 0x1bd41bb82710dd5 0x50c4a640bd802a 0x82c0eb82d1053a)))) (q (q (q (w 0x19f405e846d05da 0x102c20486f3123a 0xf9c40c844907d6 0x15fc1bb80dd0dea) (w 0xd1421b80150776 0x2bc00887e5001e 0x193c09d87d0815f 0x145453084cb0d62)) (q (w 0x24c41a982d50762 0x100c19283bb10b6 0x20641bb84490816 0x11743cf40cb815e) (w 0x1e40898035053a 0x1bcc05e829b0416 0x15fc20580dd07ce 0x1004212842b086e))) (q (q (w 0x32c40c83770892 0xd600780af064a 0x1f9203cc47101cd 0x11644734035806a) (w 0x15b41d184610ef2 0x4416884d30532 0x216c40a83451262 0x11241f5840b0f1a)) (q (w 0x2be0a080150776 0x39404383e90021 0x1ac10e89a90152 0xde41b484390db6) (w 0x541dd80af06ce 0x21c40a8010815f 0x1ac10e89a90152 0xda414a86db0f1a))))) (q (q (q (q (w 0x111c221836706f2 0x143c00a86f5015e 0x1e40b0406b806a 0x1c1447e8273008a) (w 0xa244df81970b1e 0x88c3e88835036a 0xc4422480930816 0x1fda03cc14110fa)) (q (w 0xa940e286f30bf6 0x86c03c843904a6 0x246c31686530cd6 0xeec21580dd123a) (w 0x1ae0358141006a 0x1e63e882911069 0xa5406e85e50de5 0x110c1bc83690802))) (q (q (w 0xd4287806b088e 0x26a414580a8806b 0x10ac2c380ac80d7 0x5412140a9884a) (w 0x1f440da8288815b 0x2be3368093106a 0x1e404a83b10e8d 0x139c154851b040e)) (q (w 0x23b4205843f1402 0x7742e940bd8876 0x34603c80cb8552 0x26fc04a82d30e8d) (w 0xaa4530851b040e 0xebc02f4095854e 0x271c0d78a4705a6 0x1a040eb40d38446)))) (q (q (q (w 0x2a40e280c105a6 0x42054c2a903e2 0x4443778103024a 0x122c0618345017a) (w 0x23b406580af00f2 0x10ec20586f30536 0x1bca05ec401087e 0x30613f829b0fe2)) (q (w 0x109412985cb0129 0x2560f883770882 0x2a416385fb0de5 0x7c421e8253054a) (w 0x3e410640a98dde 0x47c31f86350cbe 0x1104476837906e2 0x254377821b0152))) (q (q (w 0x2f452981f10182 0xd41dd80ad01ba 0xee4014860c806b 0x11413985a70c56) (w 0x34204aca530446 0x2a621d840b11da 0x4fc11a803308c9 0x17ec06c40bd89a2)) (q (w 0x30600780dd0de6 0x414105814308c9 0x60426080dd07ce 0xf406085a30816) (w 0x10dc2bf80ad101a 0xd600780350926 0x161c1bb80c90f71 0x70c018824c807b))))))) (q (q (q (q (q (q (w 0x1704089855b0066 0x5640bc40318ada 0xd3c3f3403380ba 0x5bc41188990a3a) (w 0x1e40b1870502e2 0xddc10c88350fa2 0x20dc1a3848a815b 0x30c1d880930062)) (q (w 0x10242018401015a 0x102c3c6829b06ee 0x24e01a80150f0e 0x28ac022829f00bd) (w 0x2a42c782a711e6 0x102c522822300f2 0x17e2dc84090806 0x2bc35888130915))) (q (q (w 0x10242058377106e 0x2be071811c8153 0x1b5431180850dde 0xa9c2fa80a90f0a) (w 0x30c2d383b1054a 0x102c20083bb00be 0x24e01a8093001e 0x143c3c688ef12f1)) (q (w 0x18640aa80248153 0x100c4df848b026e 0x2c432040258812 0x24c4185811f00ba) (w 0xec42fa802506d2 0x291402f80c50b4e 0x100420580930152 0x9601a80150776)))) (q (q (q (w 0xee41f782d30159 0x6f202fc3770882 0xa94071811d022a 0x17c06185a70dea) (w 0x65436d83bb0f1a 0x3c00a878706ee 0x2840f080408127 0xddc10c809303b6)) (q (w 0x24e00a8a450f0e 0x1e34477802b02d9 0xae007850f0afe 0x28405380170081) (w 0xeec049850f0056 0x10a00bca45002a 0x169c2e589d90032 0x10940f88a5300be))) (q (q (w 0xf200cc3770882 0x7c400c818103b6 0xdd40aa87048033 0xc42015c83500f2) (w 0x10942e585c901a6 0x2ba01ec1f10882 0x1060078623010a 0x38c02081150331)) (q (w 0x1b5427e803c8083 0x1bbc152804103ca 0x1e1401580c30b4e 0x642dc81f114a6) (w 0x192021c3bb002e 0xa4c13c814f05be 0x10c02fc7f10092 0x294c52283bb0032))))) (q (q (q (q (w 0x250a00cc0170b72 0x10e007829b0bf6 0x17d41bc82d30079 0x3fc0fb806a807b) (w 0x87c07181190206 0xe141c581f480d7 0x1bcc36c80e300d6 0x169c152803d0086)) (q (w 0x7c452983bb0056 0x291402f80170b72 0x143c00b85b914a6 0x5e01a80250032) (w 0x3c14d882900b5 0x13a40fe88988033 0x8ec27f823c804b 0xf63f980108057))) (q (q (w 0x156c467801b0c21 0x67425984cd12e2 0x3c2b485f3072e 0x1ba200dc401051a) (w 0xd9200dc01b0fbe 0x7a41ab811d0796 0xb1c0e0801103ce 0x18842df82b109ae)) (q (w 0x10e007829b025e 0x28ac4df82030f61 0x135c0088345051a 0x15a409780130dd6) (w 0x17dc14d85bf0982 0x100437784030812 0x1dda02dc6e90036 0x84c3b2405f8816)))) (q (q (q (w 0x1da414683bb0026 0x6c02d87df05f6 0x15a445086f48037 0x7bc0e5405b8802) (w 0xad41f8406b801e 0x72c127807981aa 0x17ac02f81570446 0xa3400981cb00d6)) (q (w 0xf5a02dc01b00b6 0xad44f7855d00a6 0x55c12780d50256 0x4c3b285770446) (w 0x6c02d876f051a 0x14e12b83d68037 0x263a00dc01b0de1 0xf64228405b8afa))) (q (q (w 0x6c37884010c06 0x1b5a02fc0dd0037 0x30c1d880410d86 0xa94111801b0056) (w 0x1e2c3c18a2b0552 0x10043c4856d1142 0x23c008406b80be 0x40426b84d90356)) (q (w 0xafc07881110062 0x2054071829b0802 0x1004021800f0036 0xb4105408f8ada) (w 0x38c0358775011e 0x6c02f829b0802 0x1e24297800f0f12 0x15a035c76b0816)))))) (q (q (q (q (q (w 0x290202bc3db0c0a 0x1dd451582a5131a 0x33c06f88b107b6 0x17e02f801b00d6) (w 0x1ac02f82f304b9 0x24202fc01b1162 0x100412e844f0096 0x6c035805f07b6)) (q (w 0x3c02b810e8097 0x1ac025840100bf 0x6e00d825f0036 0x12e14082830cb9) (w 0xab2035c00f0355 0x3c17e408f801e 0x24e00785188123 0x1d32053c00f0599))) (q (q (w 0x3c49540a9801e 0x30600781c8815f 0x82a064c00f0eb5 0x3c04e40cb801e) (w 0x3460078392813b 0xbaa069c00f0695 0x3c13d40df801e 0x2fe00780be81c3)) (q (w 0x13a045c00f0115 0x3c06c404f801e 0x396007812081b3 0x1e2a007c00f0039) (w 0x1ed4378401d8072 0x3ee1028a3481d3 0x168c02080c30055 0x28ac15285b90446)))) (q (q (q (w 0x1e2c37880fb0dae 0x47c222410f8f06 0x1964330863f1236 0x43c3c482490472) (w 0x28ac2dc80fb054e 0xddc24b801b0446 0x1dd43c1878b0ed6 0x2e4458410f81d2)) (q (w 0x26c37840b98186 0x1574029409b821e 0x133444386cd0aa6 0xa6c0928815013a) (w 0x13f448d40538bf6 0x43e1bc8441093e 0x87c4d481150d25 0xa9c330810f0dae))) (q (q (w 0x8e44ac8a2b054a 0x3cc11180530f12 0x1dd437880e30036 0xa94112411181d2) (w 0x49607181219456 0x1bc408880e90eea 0x763b5809b003a 0x1bc400e83db0249)) (q (w 0x2e200ec77501d2 0xbb4366409b830a 0xe6423483d709ae 0xee41da813505a2) (w 0x88c2be801b047a 0x169c2b6801d08ba 0x172c44c40b98776 0x1b5c10283770882))))) (q (q (q (q (w 0xddc00d809b0082 0x205405c82a50de2 0x1f52020c7830f16 0x10ac21281db086a) (w 0x88c11c85b90f72 0x1e0c00d80410f12 0x1bc4071876b0f16 0xfbc0ae885a8083)) (q (w 0x26e25285a70f72 0x4dc04d81db03c1 0x8140bd817d02a2 0xc9400786d700c6) (w 0xad43c489150d9a 0xeec07188950466 0x1e0c252876b0036 0x3a402085c50de2))) (q (q (w 0x1bc40718052801f 0x4d42d3823c8083 0x4142d684c108ca 0x14e25485870446) (w 0x110204dc0e30d25 0x198404d83251236 0x14c15282a9054e 0x741dd83790316)) (q (w 0x8e4378800f0ed6 0x6c3c480e90446 0x1cc458892480a7 0xe9406f808f00b6) (w 0x26a202dc6cd0136 0x23fc10f805b01e6 0x14e02986d680b7 0x74378804100b6)))) (q (q (q (w 0x16e00780390f16 0x14c071845b015d 0xe43c5805b0082 0x3e378800f003a) (w 0x97402f82ed0865 0x3e378800f003a 0x21c069401d851a 0xa9402182c70332)) (q (w 0xa6c07d8a2b0d8a 0x15a400986eb0bee 0x68c3ea403987b2 0x9241bb884d0502) (w 0x13142128587149e 0x1bac1bb88891182 0x10404f80b08083 0x1bcc4448249123a))) (q (q (w 0x243c1bb86eb0072 0x11f201cc6ef0026 0xe4374404182b2 0x6c00e86f507b2) (w 0x27bc2844039801e 0x35415a84730bb6 0x1bac1118157049e 0xe400e80130bd6)) (q (w 0x77c1124039801e 0x4c3758a2b054a 0x97c007801d0072 0x1d4c1244039801e) (w 0xe2021c4251236 0x1b12029c00f0966 0xa043308913021e 0x256406885b104fe)))))))) (q (q (q (q (q (q (q (w 0x1b7437985870472 0x180400986eb0dea 0x7400d80530446 0x1ba200dc00f0072) (w 0xe4007801b04d6 0x166c01e82a28037 0x67410b84d10ab6 0x4c07085630256)) (q (w 0x6c2b584b30bd2 0x3c12f800f0072 0x6e038878a801f 0x7630289c30d25) (w 0xe600784f10f11 0x21340fd80b1018d 0x7440d384270736 0x3c3af87830b46))) (q (q (w 0x14e51d8774807b 0x1e2a01ec03d0071 0x203a02dc429044e 0x7e41e4834f0472) (w 0x88c3c882a9054e 0x1dd402d850f0036 0x3c3af82230d4a 0x1a9403887748037)) (q (w 0x3a400d803c8137 0x1a4053401b8072 0x5943c5406780ce 0x1dd2053c00f0ebe) (w 0x127c43640af83fe 0xf042ed877509be 0x1d7c15a85ef00b6 0x3c038405b801e)))) (q (q (q (w 0x1d7c053805b015e 0x6c074803d001e 0xf60b186668037 0x286a02dc08f0115) (w 0x109c1d982d302d6 0x85205cc39b03f6 0x31e08e811908b6 0x168c02981d30171)) (q (w 0x3c3af80e90072 0x1b5c1f080c680a7 0x14c06a83c10b2a 0x1e0c21b800f0ebe) (w 0x29c15a86f101d2 0xe42d181d280a7 0x3a4007875f015e 0x1e0c02981a700a6))) (q (q (w 0x2fc4ef80c88073 0x9fc0538039056a 0x1a4474401b8036 0x14e08180c08073) (w 0x8141a8886702cd 0x67c057c6d7014f 0x3c41cd81fb0b0e 0x1e0c07480cd0f12)) (q (w 0x1dac378800f0ebe 0x23408b40b98036 0xafc2288129020e 0x1bc445880f10172) (w 0x2ba05cc01b0ed6 0x474080806b010a 0xe6c0fd85870232 0x3343c4800f0ebe))))) (q (q (q (q (w 0x3a43c1801b0ed6 0xec3868112815f 0xa5c3a8814900ee 0xe6c08c80af01fe) (w 0x29a01dc00f0ebe 0x1de1cd81fb0b0e 0xaf403b80ab0dad 0x3d401d82bb011e)) (q (w 0x1dac06687890de2 0x1d7c3c180e90036 0x9b201dc0b9001e 0xe407f8117003e) (w 0x1dac37880770dae 0x1d7c3c180e90036 0x4a41e3401f801e 0x23403b81748073))) (q (q (w 0x3402d82970072 0x1e2405c801f0076 0x3a400d876b019a 0x1e2c007875f0f06) (w 0xee0788326803f 0x176c04883630071 0xad43eb84730846 0x1dac00f803b0be2)) (q (w 0x24200fc6f10036 0x28c08680df0236 0x1b5c067806900de 0x3a43af832900ee) (w 0x3343c486f1001e 0xc9a01cc01b0ed6 0x1e0c01c878b01da 0x1bc400d876b003e)))) (q (q (q (w 0xe602986cc803f 0x6c3b586051385 0x1dac30286770072 0xaf441440398036) (w 0x12a429b403b8152 0xe84292405389ee 0x35c02dc39b0766 0xec02987750d4a)) (q (w 0x1004219844b068a 0x3a4302839b03f6 0x1d7c111801b0ed6 0x1bc40788039001e) (w 0x1e2c30284f301da 0x6c3b5801f0de2 0xad42b1801c8073 0x88c04d801e803b))) (q (q (w 0xee01c80e9001e 0x7c01d80d50039 0x6e01c801b0ed6 0x6a00ec25f0ddd) (w 0x2754401401f851a 0xad42ed82230d4a 0x1bd42f580130dd6 0x7cc00986eb12a2)) (q (w 0x6c00f800f0366 0x6a01cc01b04be 0x241a01cc039003a 0x180c4218a3b00f2) (w 0x3c0f9815f0026 0xe600f80390036 0x7201dc42f0f1d 0x16a00ec01b0072)))))) (q (q (q (q (q (w 0x2204040803b13e2 0x6c0af8a3b01ae 0x7cc1cd81fb0b86 0x322007c01f001e) (w 0x7400789070ae6 0x5c373400f8036 0x3c0e786e90016 0x7602188888037)) (q (w 0x1dda00fc017001d 0x3343794039850e 0x102021c01b0077 0x36c0df404185ce) (w 0x88c0d880030002 0x20d402586530c5a 0x6c01d85870216 0x6fc1df83068007))) (q (q (w 0x401480230a8e 0x1f4411181b10d16 0x42c41a804b0ca6 0x3c0e780030b0e) (w 0x1bd2001c01b0076 0x6c375800300aa 0x191c1e185a68007 0x1bd440880270276)) (q (w 0xcb2013c00f002a 0xe741d787d514ce 0x12c345895f086a 0xc0e780270502) (w 0x161c377810b10b2 0xec00780150dea 0x6c007802f0036 0x9d40d088348007)))) (q (q (q (w 0x23f4523865d0162 0x6c21b822302b6 0x161c42c888914ca 0x5437a84e1039e) (w 0xc02186ef001e 0xc0f686ee8037 0x26fa001c01b001e 0x1e74139839d0246)) (q (w 0x18b434580e70a8e 0x20d43e88a3f0096 0x16e4111858710b2 0xa00dca45086a) (w 0x1d8a001c00f012e 0x3c00a876f002e 0x1814152804e802f 0x10e1788190804f))) (q (q (w 0x229c3c882650489 0x13c05e82a500d6 0xd437480910c0a 0x98c150850f0216) (w 0x1bcc2c3857d08ba 0x1bd400186eb0b02 0xd600786e7002a 0xd42c080490de5)) (q (w 0x5437a86eb0006 0x10c1824035801e 0x151c0df83bf077a 0x1a2c00080290046) (w 0x1f4451f865d000e 0x194400286b30446 0x62c3810b038e 0xbc401480210609))))) (q (q (q (q (w 0x64432e888105d2 0x161c08588ed0176 0x1ba401388a6800b 0x14217842909de) (w 0x42c0e386b30002 0x1bcc150850f0b0e 0xd400186eb0012 0x1bac1dd80708003)) (q (w 0x2002c0350006 0x1bcc00286f50092 0x1ba2000c0350012 0xec000849b003e) (w 0x1b9a002c00f0dce 0x3c000849b003e 0x13ac3c0816a800f 0xb1c15288a7008a))) (q (q (w 0x28fc41a865d04fe 0x3c00a86f512b2 0x10b2004c0030c0a 0xb9c523852b09d6) (w 0x143c32e86630162 0x5437a89590006 0x169a010c00f0936 0x1ba40048021054e)) (q (w 0x86c00a86f5000e 0x3c00080050006 0x1bd402480048007 0x2c001800f002a) (w 0x25c00780010936 0x125400e4001801e 0xdbc2354003801e 0x11044388321023e)))) (q (q (q (w 0x18f4330891b0886 0x23e443640058c26 0x37400040079476 0x1e27080070013) (w 0x38c00481210eed 0xa9400c401d8002 0x407180199456 0x1d92010c009003a)) (q (w 0x27f40108023803e 0x1db200ec001003a 0x8600083db003e 0x8400f80190ec9) (w 0x4071801d07b6 0x48400440198012 0x1d9200ec00101c6 0x400f801d00ae))) (q (q (w 0xba4275886c804f 0x8dc01940298012 0xa43c0852102d6 0x28ac153865d007e) (w 0x9c1ed801f0eca 0x143c00085b90b0e 0x6600480190142 0xa9411283db002d)) (q (w 0x1de451d8a2b01aa 0xeec0008019002f 0x660078009002a 0x1e144fe801f0ed1) (w 0x8a003c001000e 0x4003877713fa 0x3f411240078032 0x38c00e87730036))))))) (q (q (q (q (q (q (w 0x241dd8001000e 0x20c07240078032 0x4743688115010a 0x7c3b4856d02a6) (w 0x242bf8a2b054a 0x407183db001e 0xf6c011401d8042 0x1040b540238002)) (q (w 0x7c3b4878109c2 0xa9c05080290cba 0xf6c0118a2b003a 0x6400085b9000e) (w 0xeec00080170012 0x1e0078009002a 0x32a00bc2ed0265 0x15c3c24019805a))) (q (q (w 0x16043b4401d8eda 0x7c003800113fa 0x7600f8001003a 0x5c011c12900bd) (w 0x1c010876d004f 0x742878001003e 0xa6c0cc80188043 0x5c010801d0a1e)) (q (w 0x66003800101c6 0x3bc2c98093125d 0x1b44018859900ea 0x15b403f84d70b82) (w 0x44fe800f0012 0x143c0cc80110536 0x23c06985908053 0xb608a808700ce)))) (q (q (q (w 0xe9c01681530da1 0xa417683d70a9e 0x3c004857f102a 0x7407180070afa) (w 0x7c010800113fa 0xe744df40198032 0x1854345812312be 0x31415381c50cba)) (q (w 0x169c1a98274803b 0x1b42010c791114e 0xa602c806304b6 0x198c01480eb0859) (w 0xeec1928021054e 0x1dbc2dc87690142 0xa60078009002a 0x15f44d880170021))) (q (q (w 0x2492016c00101c6 0x37c2c9893900e6 0x40c48a898f011e 0x38c2be8011074a) (w 0x7c3b480290316 0x4600c8001000e 0xb44c586050045 0x1c00883db002e)) (q (w 0xf6c01340118002 0x6c00e8020802f 0x16e42c38a45086a 0x4423683bb0ede) (w 0x1c00f80190142 0x5c00780150012 0x1c00080110a1e 0x1e0078009094e))))) (q (q (q (q (w 0xe451582a50fed 0x242fd809d01b2 0x1c3ae80070712 0x12008c00f0016) (w 0x209402380f9016e 0x19844ed814f0c72 0x53452285b914a6 0x28400a87630816)) (q (w 0x1c000807d0022 0x3c005800f0012 0x2c003800f00da 0x10240564005801e) (w 0x1143a780950972 0x403e80050012 0x1c00780150ec6 0x276c03288228023))) (q (q (w 0x204409b80b30cca 0xac01e80c3018a 0xddc1f08011054e 0x291403e80050446) (w 0x15fc00a87630b72 0x1c000800f0012 0x130c0d6895e8023 0x198c0c080030d1a)) (q (w 0x161c205814d0cc2 0x1d8c2dc80110142 0x1f400280150012 0x7ac00780070002) (w 0x1b4002800f0012 0x140f5800f000e 0x3c253800f0012 0xe08480018012)))) (q (q (q (w 0x5fa002c00100a1 0xec37440078002 0x3e00088ac8013 0xb9c05a89a30cb9) (w 0x224c128824b09da 0x460ab84a7114e 0x103200bc00104dd 0x1c042c381090fbe)) (q (w 0xbfc22040198002 0x282c12883170b96 0x134306862b01b6 0xcc0bc837500c2) (w 0x10040f884a702ae 0x95409a87d30dd6 0xc0dd81390bf6 0x143c00a80170032))) (q (q (w 0xf9200cc001000e 0x134369401b8002 0x16dc1ba801d90d6 0x7c4251809f02ae) (w 0x10ac21c89d8803f 0x1a12010c4e108de 0x7c421281ad0a1a 0x1ee40c08173003e)) (q (w 0x1c043ef8587086a 0x8e000802506ee 0xfb437580cb0035 0x100420184090042) (w 0x1b142518015002e 0x8600081bb0b46 0x9040cc82ed142d 0x400682dd07da)))))) (q (q (q (q (q (w 0x7c37580cb0296 0x1b1401181bb0042 0x1c25183e702a6 0x5c00c80030dde) (w 0x6c21b8313002a 0x424378400d8002 0x36000800d002f 0x5400181650de9)) (q (w 0x22b40008017001a 0x4130400d8002 0x66000822e802f 0xc4a00dc0010481) (w 0x40a3401f8002 0x8e000814a8043 0xd7a012c0011431 0x41a140278002))) (q (q (w 0xae00082768053 0x22000c00107d9 0x292004c00d0006 0x20e41f18011080e) (w 0x55c12585450452 0x202407b40118b0e 0x181400b8913058e 0x127437a8011054a)) (q (w 0xeec13586f1002a 0xc37481570012 0x1bc2008c007001a 0x44373802f001e) (w 0x4600680030dd2 0x44016c0030ddd 0x3400186e88023 0x25cc41381688063)))) (q (q (q (w 0x270c4e440338912 0xcc27c806b000a 0x1c302857d002e 0x1bc401786e70316) (w 0x4c22e802b0952 0x4400f80030dd6 0xed2002c02d0062 0x129c0034011878a)) (q (w 0xdc00d400b8016 0xae00f85550ab2 0xd342a080110f65 0x11bc2da847907de) (w 0x1bc2008c4a309c2 0x4c4504402d8006 0x1e442738274805f 0x291c00e4033914e))) (q (q (w 0x55c27085b70022 0x3400184a30dd6 0x4600380050776 0x297428885130111) (w 0x229c3c883e309be 0x762518587041e 0x17403080250131 0xcc1f1801d07d6)) (q (w 0x1ea00ec4350f22 0x5c00c84010002 0xa94154889f0052 0xeec00186c5003a) (w 0x4422e81530afa 0x3400f857f0946 0x60028009000e 0x22a006c00f0ee9))))) (q (q (q (w 0x12fa008c0210046 0xcf4013801b0056 0x442338463006e 0x11f406a845905b6) (w 0x143c00f8a0908f2 0x6340ab8005094a 0x1e8415284e10a1e 0x242c38001001a)) (q (w 0xba004c005000e 0x55c270800907b2 0x12940008031001a 0xb2002c007000a) (w 0x600080050026 0x4018806d0ebd 0x4005802c8003 0x5437a4001801e))) (q (w 0x3c00080030de2 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h27 h28 h33 h36 h42 h44 h53 h58 h59 h64 h78 h79 h92 h96 h100 h106 h111 h114 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2595794 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,Z2329,(R u96 Z3308 96)⟩,⟨(R (R Z326 u5 5) u15 15),Z1507,Z2630,Z3649⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1831 36),Z2849,Z3997⟩,⟨(R u92 Z1017 92),Z2045,(R u92 Z3098 92),Z4161⟩⟩,⟨⟨(R u1 Z37 1),Z1235,(R Z2376 u106 106),Z3385⟩,⟨(R Z400 u80 80),(R u78 Z1545 78),(R u36 Z2664 36),Z3757⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u101 Z1901 101),Z2889,Z4017⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3155,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1339,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3471⟩,⟨Z455,(R u96 (R u92 Z1643 92) 96),Z2753,Z3871⟩,⟨(R u114 Z924 114),(R u101 Z1939 101),(R u57 Z2926 57),Z4047⟩,⟨(R u85 Z1106 85),Z2188,Z3209,(R u85 Z1106 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u92 Z1440 92),(R u114 Z2588 114),Z3524⟩,⟨(R u79 Z543 79),(R u36 Z1772 36),Z2811,(R Z3922 u12 12)⟩,⟨Z959,(R u101 Z1997 101),(R u121 Z2942 121),Z4131⟩,⟨(R u21 Z1144 21),(R (R Z2270 u100 100) u106 106),Z3291,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u96 Z1213 96),(R u42 Z2340 42),Z3317⟩,⟨Z336,(R (R Z1524 u14 14) u32 32),Z2642,Z3665⟩,⟨(R u78 Z706 78),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2855,Z4003⟩,⟨(R u92 Z1030 92),Z2052,(R u57 Z3111 57),Z4165⟩⟩,⟨⟨(R u1 Z44 1),(R u57 (R u27 Z1248 27) 57),Z2388,Z3422⟩,⟨(R Z404 u80 80),(R u27 Z1571 27),(R u114 Z2674 114),Z3774⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1907 37),Z2895,Z4027⟩,⟨(R u85 Z1068 85),(R Z2112 u106 106),Z3168,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u27 Z1358 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3489⟩,⟨(R (R Z480 u12 12) u14 14),(R u101 (R u65 Z1692 65) 101),(R (R Z2776 u50 50) u53 53),Z3900⟩,⟨(R u114 Z928 114),(R u37 Z1960 37),(R u121 Z2930 121),Z4086⟩,⟨(R u85 Z1110 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3227,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R u21 Z1452 21),(R u114 Z2592 114),Z3601⟩,⟨(R u79 Z556 79),Z1785,Z2815,(R Z3931 u12 12)⟩,⟨(R Z983 u91 91),(R u36 Z2016 36),(R u121 Z2973 121),Z4137⟩,⟨(R u85 Z1159 85),Z2276,Z3295,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1219 96),(R Z2353 u14 14),Z3322⟩,⟨(R Z349 u69 69),(R u78 Z1536 78),Z2646,Z3689⟩,⟨(R (R u78 Z720 78) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2862,Z4009⟩,⟨(R u21 Z1045 21),(R Z2059 u100 100),(R u57 Z3124 57),(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1280 121),(R Z2404 u15 15),Z3428⟩,⟨(R u1 Z415 1),(R u96 (R u79 Z1587 79) 96),Z2680,Z3817⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1913 37),Z2907,Z4032⟩,⟨(R u21 Z1078 21),(R u42 Z2135 42),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u111 111),Z3500⟩,⟨(R u78 Z502 78),Z1712,(R u114 Z2792 114),Z3909⟩,⟨(R u27 Z941 27),(R u37 Z1971 37),(R u121 Z2934 121),Z4098⟩,⟨Z1129,(R Z2218 u111 111),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1129⟩⟩,⟨⟨Z285,(R Z1470 u157 157),Z2607,Z3609⟩,⟨(R u92 Z607 92),Z1810,(R Z2830 u53 53),(R Z3937 u12 12)⟩,⟨Z992,(R u36 Z2022 36),(R u121 (R u114 Z2981 114) 121),Z4149⟩,⟨(R u85 Z1169 85),(R u37 Z2290 37),(R u96 Z3300 96),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),Z2369,Z3327⟩,⟨(R Z377 u136 136),(R u96 Z1541 96),Z2654,Z3746⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u101 Z1894 101),(R Z2882 u184 184),Z4013⟩,⟨(R u21 Z1053 21),Z2064,(R u121 Z3138 121),(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2437,Z3447⟩,⟨(R Z429 u137 137),(R u79 Z1599 79),(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨Z897,(R u101 Z1934 101),Z2911,Z4041⟩,⟨(R u21 Z1085 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3205,(R u21 Z1085 21)⟩⟩,⟨⟨Z141,(R u92 Z1434 92),Z2488,Z3517⟩,⟨(R u27 Z532 27),(R (R Z1760 u100 100) u106 106),(R u114 Z2797 114),Z3916⟩,⟨Z946,(R u101 Z1985 101),(R u121 Z2938 121),Z4126⟩,⟨(R u21 Z1140 21),Z2255,(R Z3260 u111 111),(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u85 Z1490 85),(R (R Z2616 u59 59) u179 179),Z3613⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1819 36),Z2839,Z3982⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2029 36),(R u121 Z3036 121),Z4153⟩,⟨Z1182,(R u101 Z2311 101),Z3304,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1195,(R u42 Z2330 42),(R u96 Z3309 96)⟩,⟨(R u79 Z331 79),Z1518,Z2636,Z3651⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2850,Z3998⟩,⟨(R u92 Z1020 92),Z2046,Z3099,Z4162⟩⟩,⟨⟨(R u1 Z38 1),(R u57 (R u27 Z1239 27) 57),Z2383,Z3412⟩,⟨(R Z401 u80 80),(R u78 Z1546 78),Z2665,Z3767⟩,⟨Z830,(R u101 (R Z1904 u69 69) 101),Z2891,Z4021⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3158,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u27 Z1352 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3473⟩,⟨Z459,(R u96 (R u92 Z1645 92) 96),Z2767,Z3872⟩,⟨(R u114 Z925 114),(R u101 Z1941 101),(R u57 Z2927 57),Z4048⟩,⟨(R u85 Z1107 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3210,(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u92 (R Z1444 u91 91) 92),(R u114 Z2589 114),Z3525⟩,⟨(R u79 Z545 79),(R u36 Z1773 36),Z2812,(R Z3923 u12 12)⟩,⟨Z969,(R u101 Z2000 101),(R u121 Z2943 121),Z4132⟩,⟨(R Z1154 u151 151),(R (R Z2271 u100 100) u106 106),Z3292,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1215,(R u42 Z2341 42),Z3318⟩,⟨(R u79 Z343 79),(R u96 Z1527 96),Z2643,Z3666⟩,⟨(R u78 Z707 78),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2856,Z4004⟩,⟨(R u92 Z1033 92),Z2053,(R u57 Z3112 57),Z4166⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1251 27) 57),Z2390,Z3424⟩,⟨(R Z405 u80 80),(R (R Z1577 u15 15) u32 32),(R u114 Z2675 114),Z3810⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),Z2902,Z4029⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u42 Z2122 42),Z3178,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2472,Z3491⟩,⟨(R u78 Z486 78),(R u101 (R u65 Z1698 65) 101),(R (R Z2778 u50 50) u53 53),Z3901⟩,⟨(R u114 Z929 114),(R u37 Z1961 37),(R u121 Z2931 121),Z4090⟩,⟨(R u85 Z1111 85),Z2205,Z3231,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,(R u21 Z1456 21),(R u114 Z2593 114),Z3603⟩,⟨(R u92 Z594 92),(R Z1791 u33 33),Z2823,(R Z3933 u12 12)⟩,⟨(R Z988 u91 91),(R u36 Z2017 36),(R u121 (R u114 Z2974 114) 121),Z4138⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),(R u96 Z3297 96),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1221,Z2358,Z3323⟩,⟨Z353,(R u96 (R u78 Z1538 78) 96),Z2647,Z3690⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1889 101),Z2863,Z4010⟩,⟨(R u21 Z1046 21),(R Z2060 u100 100),(R Z3129 u53 53),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1282 u91 91),(R Z2406 u15 15),Z3430⟩,⟨(R u1 Z417 1),(R u96 Z1588 96),(R u114 Z2684 114),Z3820⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1914 37),Z2908,Z4033⟩,⟨(R u21 Z1080 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1431 92) 96),(R (R Z2485 u80 80) u111 111),Z3501⟩,⟨(R Z509 u106 106),(R u42 (R u36 Z1723 36) 42),Z2793,Z3913⟩,⟨Z943,(R u37 Z1972 37),(R u121 Z2935 121),Z4100⟩,⟨(R u21 Z1130 21),(R Z2219 u111 111),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1475 85),Z2610,Z3610⟩,⟨(R u92 Z611 92),Z1811,(R Z2832 u53 53),(R Z3938 u12 12)⟩,⟨Z995,(R u36 Z2023 36),(R u121 Z3026 121),Z4150⟩,⟨(R u85 Z1170 85),(R Z2299 u173 173),Z3301,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1226 96),(R u78 Z2370 78),Z3328⟩,⟨Z383,(R u96 (R u78 Z1542 78) 96),(R u36 Z2655 36),Z3749⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 Z1895 101),(R (R Z2884 u64 64) u184 184),Z4014⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u57 (R u42 Z2067 42) 57),(R u121 Z3143 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z87,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2439,Z3449⟩,⟨(R u65 Z443 65),(R u96 (R u92 Z1633 92) 96),(R u101 (R u85 Z2742 85) 101),Z3854⟩,⟨(R Z906 u50 50),(R u101 Z1936 101),(R u57 Z2923 57),Z4043⟩,⟨(R Z1102 u150 150),Z2170,Z3206,(R Z1102 u150 150)⟩⟩,⟨⟨(R u36 Z148 36),(R u96 (R u92 Z1437 92) 96),(R (R (R Z2511 u33 33) u50 50) u53 53),Z3519⟩,⟨(R (R Z534 u12 12) u15 15),Z1765,(R u114 Z2798 114),Z3917⟩,⟨(R u27 Z954 27),(R u101 Z1987 101),(R u121 Z2939 121),Z4128⟩,⟨(R u21 Z1141 21),Z2256,(R Z3261 u111 111),(R u21 Z1141 21)⟩⟩,⟨⟨(R u78 Z293 78),(R u85 Z1493 85),(R (R Z2618 u59 59) u179 179),Z3644⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1821 36),Z2840,Z3983⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z2030 36),(R u121 Z3037 121),Z4155⟩,⟨Z1188,(R u101 Z2320 101),(R u96 Z3305 96),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1201,Z2332,(R u96 Z3310 96)⟩,⟨(R u79 Z334 79),(R (R Z1521 u14 14) u32 32),Z2639,Z3661⟩,⟨(R u79 Z660 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2851,Z3999⟩,⟨(R u92 Z1026 92),Z2047,Z3105,Z4163⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1242 57),Z2385,Z3415⟩,⟨Z402,Z1553,(R u36 Z2666 36),Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),Z1905,Z2892,Z4024⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3166,(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u27 Z1353 27),(R (R Z2459 u64 64) u176 176),Z3475⟩,⟨(R u42 Z469 42),(R u96 (R u92 Z1650 92) 96),Z2768,(R Z3895 u12 12)⟩,⟨Z926,Z1958,(R u57 Z2928 57),Z4049⟩,⟨(R u85 Z1108 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1447,(R u114 Z2590 114),Z3545⟩,⟨Z547,(R u36 Z1774 36),Z2813,(R Z3927 u12 12)⟩,⟨Z972,(R Z2009 u111 111),(R u121 Z2944 121),Z4134⟩,⟨(R u85 Z1156 85),(R (R Z2273 u100 100) u106 106),Z3293,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 Z1216 96),Z2343,Z3319⟩,⟨(R u79 Z344 79),(R u96 (R u78 Z1529 78) 96),Z2644,Z3668⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1873 37),Z2858,Z4006⟩,⟨Z1038,Z2057,(R u57 Z3117 57),Z4167⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1268 121),Z2394,Z3425⟩,⟨(R u1 Z408 1),(R u96 (R u79 Z1582 79) 96),(R u114 Z2677 114),Z3811⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1910 37),Z2905,Z4030⟩,⟨Z1076,(R u42 Z2124 42),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2475,Z3495⟩,⟨(R u78 Z491 78),(R u101 (R u65 Z1703 65) 101),(R u114 Z2790 114),Z3905⟩,⟨Z930,(R u37 Z1969 37),(R u121 Z2932 121),Z4094⟩,⟨(R u85 Z1112 85),Z2211,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩⟩,⟨⟨Z247,(R u21 Z1461 21),Z2594,Z3604⟩,⟨(R u92 Z601 92),Z1808,Z2824,(R Z3935 u12 12)⟩,⟨Z989,Z2019,(R u121 (R u114 Z2977 114) 121),Z4139⟩,⟨(R u85 Z1167 85),(R u37 Z2284 37),Z3298,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1222 96),(R u78 Z2359 78),Z3325⟩,⟨Z370,(R u96 Z1539 96),Z2652,Z3742⟩,⟨(R u79 Z761 79),(R u101 Z1890 101),(R (R Z2880 u64 64) u184 184),Z4011⟩,⟨(R u21 Z1049 21),(R Z2062 u100 100),(R u121 Z3132 121),(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1288,(R Z2408 u15 15),Z3443⟩,⟨(R u1 Z420 1),(R u96 (R u79 Z1589 79) 96),(R u114 Z2686 114),Z3823⟩,⟨Z883,(R u101 Z1932 101),Z2909,Z4037⟩,⟨(R u21 Z1081 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3196,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1432 92) 96),(R (R Z2486 u80 80) u111 111),Z3505⟩,⟨Z512,(R u42 (R u36 Z1727 36) 42),Z2794,Z3914⟩,⟨(R u27 Z944 27),(R u37 Z1974 37),(R u121 Z2936 121),Z4102⟩,⟨(R u21 Z1131 21),(R Z2221 u111 111),(R Z3258 u111 111),(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),Z2613,Z3611⟩,⟨(R Z613 u80 80),(R Z1813 u100 100),Z2837,(R Z3939 u12 12)⟩,⟨Z1001,Z2025,(R u121 Z3027 121),Z4151⟩,⟨(R u85 Z1171 85),(R u101 Z2307 101),Z3302,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1227,(R u78 Z2371 78),Z3351⟩,⟨Z386,(R u78 Z1543 78),Z2656,Z3752⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u101 Z1896 101),(R (R Z2885 u64 64) u184 184),Z4015⟩,⟨(R u85 Z1060 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z3144 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z88,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2444,Z3469⟩,⟨(R u65 Z449 65),(R u96 (R u92 Z1637 92) 96),(R u101 (R u85 Z2745 85) 101),Z3866⟩,⟨(R Z908 u50 50),(R u101 Z1937 101),(R u57 Z2924 57),Z4045⟩,⟨(R u85 Z1103 85),Z2183,Z3207,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u92 Z1438 92) 96),(R u121 (R u114 Z2516 114) 121),Z3521⟩,⟨(R u79 Z539 79),(R u36 Z1770 36),Z2803,(R Z3920 u12 12)⟩,⟨Z955,(R u101 Z1988 101),(R u121 Z2940 121),Z4129⟩,⟨(R u21 Z1142 21),Z2259,(R Z3262 u111 111),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1496,(R (R Z2619 u59 59) u179 179),Z3645⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1822 36),Z2841,Z3984⟩,⟨(R (R Z1015 u28 28) u148 148),Z2031,(R u121 Z3039 121),Z4157⟩,⟨Z1189,(R u101 Z2322 101),(R u96 Z3306 96),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1203 u32 32),(R u42 Z2335 42),Z3311⟩,⟨(R u79 Z335 79),(R (R Z1523 u14 14) u32 32),Z2641,Z3663⟩,⟨(R u78 Z704 78),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2852,Z4000⟩,⟨Z1028,Z2051,(R u57 Z3106 57),Z4164⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1245 57),Z2387,Z3420⟩,⟨(R Z403 u80 80),(R u27 Z1566 27),(R u36 Z2667 36),Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1906 37),Z2893,Z4025⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3167,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1355 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3488⟩,⟨(R u42 Z479 42),(R u96 (R Z1656 u80 80) 96),(R (R Z2774 u50 50) u53 53),Z3899⟩,⟨(R u114 Z927 114),(R u37 Z1959 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4084⟩,⟨(R u85 Z1109 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3225,(R u85 Z1109 85)⟩⟩,⟨⟨Z172,(R u21 Z1449 21),(R u114 Z2591 114),Z3598⟩,⟨(R u79 Z551 79),(R u36 Z1775 36),Z2814,(R Z3930 u12 12)⟩,⟨Z981,Z2011,(R u121 Z2945 121),Z4136⟩,⟨(R u85 Z1158 85),(R (R Z2275 u100 100) u106 106),(R u96 Z3294 96),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1217 96),(R u42 Z2346 42),Z3321⟩,⟨(R u79 Z346 79),Z1533,Z2645,Z3670⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1879 37),Z2859,Z4008⟩,⟨(R u21 Z1044 21),(R Z2058 u100 100),(R u57 Z3118 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2399,Z3427⟩,⟨(R u1 Z414 1),(R u96 Z1583 96),Z2678,Z3816⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1911 37),Z2906,Z4031⟩,⟨(R u21 Z1077 21),(R u42 Z2126 42),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2483 u80 80) u111 111),Z3496⟩,⟨(R u78 Z496 78),(R u101 (R u65 Z1704 65) 101),(R u114 Z2791 114),Z3908⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2933 121),Z4096⟩,⟨Z1128,(R Z2217 u111 111),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1128⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1462 21),Z2606,Z3606⟩,⟨Z606,Z1809,(R Z2829 u53 53),(R Z3936 u12 12)⟩,⟨Z990,Z2020,(R u121 Z2979 121),Z4140⟩,⟨(R u85 Z1168 85),(R u37 Z2287 37),(R u96 Z3299 96),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1223 96),(R u78 Z2365 78),Z3326⟩,⟨(R Z374 u136 136),(R u96 (R u78 Z1540 78) 96),(R u36 Z2653 36),Z3745⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u101 Z1892 101),(R (R Z2881 u64 64) u184 184),Z4012⟩,⟨(R u21 Z1050 21),(R Z2063 u100 100),(R u121 Z3137 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1305,Z2435,Z3446⟩,⟨(R u1 Z421 1),(R u79 Z1595 79),(R Z2698 u100 100),Z3824⟩,⟨Z894,(R u101 Z1933 101),Z2910,Z4040⟩,⟨(R u21 Z1083 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3198,(R u21 Z1083 21)⟩⟩,⟨⟨Z139,(R u96 (R u92 Z1433 92) 96),(R Z2487 u80 80),Z3506⟩,⟨(R u27 Z528 27),(R u114 Z1757 114),(R u114 Z2796 114),Z3915⟩,⟨(R u27 Z945 27),(R Z1983 u167 167),(R u121 Z2937 121),Z4124⟩,⟨(R u21 Z1133 21),(R Z2222 u111 111),Z3259,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1487 85),(R (R Z2615 u59 59) u179 179),Z3612⟩,⟨Z618,(R Z1814 u100 100),Z2838,Z3981⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2028 36),(R u121 Z3028 121),Z4152⟩,⟨Z1180,(R u101 Z2310 101),(R u96 Z3303 96),Z1180⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1228 96),(R u78 Z2375 78),Z3352⟩,⟨Z389,Z1544,(R u36 Z2657 36),Z3756⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u101 Z1898 101),Z2888,Z4016⟩,⟨(R u85 Z1061 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z3150 121),(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1325 92),Z2450,Z3470⟩,⟨(R u65 Z450 65),(R u96 (R u92 Z1639 92) 96),(R u101 (R u85 Z2746 85) 101),Z3868⟩,⟨(R u114 Z922 114),(R u101 Z1938 101),(R u57 Z2925 57),Z4046⟩,⟨(R u85 Z1105 85),Z2185,Z3208,(R u85 Z1105 85)⟩⟩,⟨⟨Z153,(R u96 (R u92 Z1439 92) 96),(R u114 Z2580 114),Z3522⟩,⟨Z542,(R u36 Z1771 36),Z2806,(R Z3921 u12 12)⟩,⟨(R u27 Z956 27),(R u101 Z1996 101),(R u121 Z2941 121),Z4130⟩,⟨(R u21 Z1143 21),Z2268,(R Z3263 u111 111),(R u21 Z1143 21)⟩⟩,⟨⟨Z300,Z1500,Z2626,Z3647⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1825 36),Z2842,Z3992⟩,⟨Z1016,Z2035,Z3052,Z4159⟩,⟨Z1192,(R Z2325 u111 111),Z3307,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
