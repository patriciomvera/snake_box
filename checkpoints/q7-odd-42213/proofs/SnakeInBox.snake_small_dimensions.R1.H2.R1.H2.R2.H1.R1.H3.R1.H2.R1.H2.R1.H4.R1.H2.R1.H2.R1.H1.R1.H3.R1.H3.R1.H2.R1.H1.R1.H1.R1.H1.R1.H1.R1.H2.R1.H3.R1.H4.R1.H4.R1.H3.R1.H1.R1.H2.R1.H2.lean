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
private def s2595794 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 16040583343) (lf 14832853203) (lf 17249067249)) (node (lf 13758472325) (lf 4501284810151336230938) (lf 61029808136231) (lf 3195211)) (node (lf 1476558856) (lf 963883583311200390) (lf 132507192058063) (lf 13087703092)) (node (lf 127005338427527) (lf 6510223437) (lf 2007221) (lf 127005338427527))) (node (node (lf 4630683653) (lf 97318390276241) (lf 15101305051) (lf 3227907)) (node (lf 97316511015053) (lf 16980091067) (lf 66528037642343) (lf 3309923)) (node (lf 120958896783508) (lf 181425459019852) (lf 62129856716849) (lf 123159664394326)) (node (lf 15637815465) (lf 1080987069898670284) (lf 8523833435) (lf 15637815465))) (node (node (lf 4764917767) (lf 12148170899) (lf 12913288357932668993614) (lf 3326241)) (node (lf 12013707411) (lf 17114325179) (lf 16175145129) (lf 117657408552976)) (node (lf 319523) (lf 7315497029) (lf 8892402629997261095088) (lf 138553901154406)) (node (lf 3288703013) (lf 6174687300) (lf 68727664771132) (lf 3288703013))) (node (node (lf 2751537159) (lf 4161159206) (lf 140752589652184) (lf 3309867)) (node (lf 1237015) (lf 1613893) (lf 139104396091597) (lf 1925283)) (node (lf 99517413499013) (lf 5302181903) (lf 2056439) (lf 99517413499013)) (node (lf 3288719399) (lf 1108004270019068054) (lf 69827176546366) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 62125695688745) (lf 16846119067) (lf 17249050873)) (node (lf 113809185431687) (lf 12550824091) (lf 495453140528185382) (lf 3342667)) (node (lf 155035032051730) (lf 4765294601) (lf 132507191861423) (lf 15772057652)) (node (lf 22542605918217) (lf 7584096337) (lf 17114783975) (lf 22542605918217))) (node (node (lf 13221568645) (lf 11879653521) (lf 16980386013) (lf 3350935)) (node (lf 792713258540826760) (lf 1548461) (lf 66527500754985) (lf 3342701)) (node (lf 12819062935) (lf 1925325) (lf 508967238012370992) (lf 136353804124246)) (node (lf 483373) (lf 1080987069898653840) (lf 16980598971) (lf 483373))) (node (node (lf 13355786375) (lf 33538661720085) (lf 53332690051105) (lf 3309861)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 1958123) (lf 131951059927056)) (node (lf 1368227) (lf 15906513101) (lf 1007715) (lf 16913358972)) (node (lf 3020201997) (lf 1761367) (lf 9445872513900345131228) (lf 3020201997))) (node (node (lf 2751602697) (lf 1482921) (lf 194620404031522) (lf 3309873)) (node (lf 5838659591) (lf 112163408068740) (lf 15906480301) (lf 16912769148)) (node (lf 6641602578041397330052) (lf 14027448519) (lf 2056419) (lf 6641602578041397330052)) (node (lf 3154436111) (lf 136904298930391) (lf 9445881521099734106302) (lf 3154436111)))) (node (node (node (lf 1335443) (lf 11215841098488869093392) (lf 68725987057755) (lf 141303956250849)) (node (lf 13892968591) (lf 68723570860085) (lf 131407143297191) (lf 3342685)) (node (lf 1532059) (lf 57179973926980) (lf 140203773255855) (lf 139650057355316)) (node (lf 468400752277356552) (lf 101553901350691461298487312) (lf 16712130793) (lf 468400752277356552))) (node (node (lf 11074183301) (lf 8855234388183685070992) (lf 69825498701915) (lf 3277083)) (node (lf 936845489248256136) (lf 139100905971885) (lf 7584161833) (lf 3342703)) (node (lf 10335993998) (lf 1794243) (lf 132507191877809) (lf 15772418144)) (node (lf 1417379) (lf 679955) (lf 9372081034554964132026) (lf 1417379))) (node (node (lf 13355901063) (lf 32988905898004) (lf 53332622934048) (lf 3227943)) (node (lf 3556941843) (lf 2105535) (lf 68727060930637) (lf 11274616867)) (node (lf 29140078370853) (lf 15906611405) (lf 811059) (lf 139654083887216)) (node (lf 15906250925) (lf 47834259308566) (lf 9335178535360133824700) (lf 15906250925))) (node (node (lf 92918464454791) (lf 16644473000) (lf 1099008067021586596) (lf 3211583)) (node (lf 14429642899) (lf 6912925767) (lf 62129856897103) (lf 117659019165736)) (node (lf 2751782919) (lf 13893165199) (lf 1859763) (lf 2751782919)) (node (lf 4058562945784431820814) (lf 1794139) (lf 1148555360443678910) (lf 4058562945784431820814)))) (node (node (node (lf 1409359877) (lf 11879702673) (lf 68725987057741) (lf 9482770506747171700960)) (node (lf 44532435656713) (lf 1423205656064065580) (lf 9076843046387410583718) (lf 3318163)) (node (lf 14698373275) (lf 57179973910536) (lf 1974385) (lf 16107724912)) (node (lf 11342766217) (lf 132506252353741) (lf 2056315) (lf 11342766217))) (node (node (lf 1543577607) (lf 3557187603) (lf 69825364451415) (lf 3211553)) (node (lf 3422740499) (lf 8523341883) (lf 15638257833) (lf 10939924496)) (node (lf 104463940632718) (lf 5436448837) (lf 141303419314385) (lf 139653010145376)) (node (lf 1532079) (lf 14430134419) (lf 68727731888189) (lf 1532079))) (node (node (lf 1140924423) (lf 9002857884217955877012) (lf 141302345474257) (lf 3162411)) (node (lf 3556941829) (lf 1614019) (lf 1639378441399271468) (lf 1597603)) (node (lf 10773132750418740527108) (lf 6376005711) (lf 2056437) (lf 10773132750418740527108)) (node (lf 15906349229) (lf 119311441649815) (lf 69827243663423) (lf 15906349229))) (node (node (lf 9731940485) (lf 4094124059) (lf 1099008067021340836) (lf 3211591)) (node (lf 1543675913) (lf 127008023109831) (lf 69826438291535) (lf 131952670539816)) (node (lf 6912532487) (lf 6510223439) (lf 2040053) (lf 6912532487)) (node (lf 12819226791) (lf 6376087635) (lf 141304358969585) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 16846135515) (lf 17249067233)) (node (lf 918828891648401540) (lf 12819341499) (lf 495453140528414790) (lf 3244363)) (node (lf 2147663880) (lf 1035941177349128326) (lf 132507192058031) (lf 117659824472116)) (node (lf 783718705347707014) (lf 7583965261) (lf 17114800375) (lf 783718705347707014))) (node (node (lf 4630814725) (lf 132503030833321) (lf 16980353243) (lf 3252619)) (node (lf 114908697059469) (lf 12685058221) (lf 7584161895) (lf 3342691)) (node (lf 120958896783500) (lf 1695949) (lf 62129722499121) (lf 126458199326806)) (node (lf 15637749897) (lf 1008921229322190992) (lf 8523833403) (lf 15637749897))) (node (node (lf 4765048839) (lf 12550824083) (lf 12913288357382577635406) (lf 3178789)) (node (lf 10403111059) (lf 1564847) (lf 16712016041) (lf 123154966773776)) (node (lf 417827) (lf 7315628109) (lf 9445818464107209818288) (lf 139653412798566)) (node (lf 4094042157) (lf 6174687252) (lf 68726725247036) (lf 4094042157))) (node (node (lf 1140924421) (lf 4161159190) (lf 140752589652176) (lf 3326251)) (node (lf 188435) (lf 630853) (lf 139104396091565) (lf 16107462768)) (node (lf 12148121765) (lf 7449862223) (lf 2023651) (lf 12148121765)) (node (lf 4228259887) (lf 9076770979996205891734) (lf 69827176415294) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 1126020867820241050) (lf 141304224686305)) (node (lf 11745239183) (lf 16845856923) (lf 131407277777095) (lf 3178833)) (node (lf 155037179535378) (lf 7047012361) (lf 140203773452495) (lf 131953475846196)) (node (lf 468400752277372964) (lf 6510223377) (lf 17114783959) (lf 468400752277372964))) (node (node (lf 10000375941) (lf 16174686377) (lf 16980353229) (lf 3211535)) (node (lf 936828446616682632) (lf 16980091053) (lf 7047274537) (lf 3211631)) (node (lf 12819062927) (lf 1695939) (lf 508966138500743216) (lf 138552827412566)) (node (lf 483375) (lf 1728595) (lf 17114816731) (lf 483375))) (node (node (lf 11208351879) (lf 32988906012708) (lf 53332689952801) (lf 3326245)) (node (lf 1220629) (lf 17114325167) (lf 1925347) (lf 136349106503696)) (node (lf 1466531) (lf 14832738501) (lf 1007699) (lf 17047576702)) (node (lf 7315234853) (lf 52232641372183) (lf 9445872513900345131196) (lf 7315234853))) (node (node (lf 139273) (lf 2039989) (lf 1892579) (lf 3178813)) (node (lf 712727) (lf 1630279) (lf 9298240007368015970476) (lf 17046986878)) (node (lf 1368103) (lf 16040730831) (lf 2056403) (lf 1368103)) (node (lf 7449468967) (lf 15034163414) (lf 1153061709118619838) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 11216124826914795126800) (lf 8389369947) (lf 17249018097)) (node (lf 927837190414786694) (lf 68723570810925) (lf 9076870068535266394310) (lf 3211615)) (node (lf 1794203) (lf 43985163288584) (lf 8855513644349823500462) (lf 14362894422)) (node (lf 11342766245) (lf 132506252353743) (lf 17249018089) (lf 11342766245))) (node (node (lf 13221666949) (lf 1466419) (lf 53332690001999) (lf 3293467)) (node (lf 936845489248239752) (lf 16980091061) (lf 8121032745) (lf 3252619)) (node (lf 12751945878) (lf 1925339) (lf 141303419347177) (lf 131956428636256)) (node (lf 1532077) (lf 6107619411) (lf 2072701) (lf 1532077))) (node (node (lf 13356032135) (lf 12148170917) (lf 53332622835744) (lf 3260711)) (node (lf 3556941829) (lf 2105533) (lf 68727060930605) (lf 11275624488)) (node (lf 24741763391493) (lf 15906480269) (lf 679987) (lf 138555109113976)) (node (lf 12684992677) (lf 51682885550102) (lf 9445872510601273245884) (lf 12684992677))) (node (node (lf 92918464454789) (lf 1531963) (lf 1062977070576468132) (lf 3277119)) (node (lf 14429642887) (lf 5839052807) (lf 62129856897071) (lf 123156577386536)) (node (lf 6912548903) (lf 16040714383) (lf 1728691) (lf 6912548903)) (node (lf 11879702695) (lf 6376104027) (lf 141304359002361) (lf 11879702695)))) (node (node (node (lf 2483101701) (lf 16174686383) (lf 8389369933) (lf 3162371)) (node (lf 44533509529617) (lf 12685107381) (lf 9076870068535266164902) (lf 3342687)) (node (lf 14832328853) (lf 647245) (lf 62129856946281) (lf 16644595832)) (node (lf 15637749927) (lf 123709085556881) (lf 8523849851) (lf 15637749927))) (node (node (lf 2617319431) (lf 483379) (lf 69825364418639) (lf 3244321)) (node (lf 3025491222364862709779) (lf 8523341871) (lf 136905372803303) (lf 92368640737296)) (node (lf 6509830161) (lf 6241787981) (lf 132506789224625) (lf 15772467302)) (node (lf 1925295) (lf 981902380672499858) (lf 68726792364093) (lf 1925295))) (node (node (lf 1140924423) (lf 4228276263) (lf 141302345441489) (lf 3195179)) (node (lf 12147925139) (lf 1630403) (lf 16980517101) (lf 14362632278)) (node (lf 11611218085) (lf 7449747535) (lf 2007267) (lf 11611218085)) (node (lf 15906218125) (lf 118211661586583) (lf 69827243532351) (lf 15906218125))) (node (node (lf 11611021453) (lf 8254890043) (lf 1892455) (lf 3227975)) (node (lf 2214780937) (lf 118211393151111) (lf 69826438291503) (lf 136350717116456)) (node (lf 88859811084653856798556166) (lf 7583965263) (lf 16712114357) (lf 88859811084653856798556166)) (node (lf 11745419407) (lf 8255168603) (lf 141304358969569) (lf 11745419407))))) (node (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 14832853147) (lf 141304224751857)) (node (lf 1216014783430647814) (lf 12685107355) (lf 495453140528414758) (lf 3260747)) (node (lf 2147647496) (lf 5436399685) (lf 140203907735759) (lf 123157382692916)) (node (lf 1035923583015338118) (lf 5436448785) (lf 16712130791) (lf 1035923583015338118))) (node (node (lf 10000343173) (lf 11879686289) (lf 139103322218701) (lf 3293443)) (node (lf 114908697059465) (lf 1548469) (lf 62129454243881) (lf 3178861)) (node (lf 120958896734348) (lf 1679555) (lf 508967238281003088) (lf 15772336214)) (node (lf 8560081976655523119240) (lf 1080978823360118928) (lf 17114833147) (lf 8560081976655523119240))) (node (node (lf 10134560903) (lf 837768498751226002) (lf 1843297) (lf 3195173)) (node (lf 12013756563) (lf 17114325167) (lf 1117024664621465768) (lf 126453501706256)) (node (lf 811043) (lf 14027432133) (lf 9445818464106941382832) (lf 16108052592)) (node (lf 7315267629) (lf 5503483924) (lf 139105067180253) (lf 7315267629))) (node (node (lf 2751537157) (lf 3355754518) (lf 140752589619408) (lf 3178801)) (node (lf 5838659603) (lf 565253) (lf 16980484301) (lf 16643981347)) (node (lf 11611185285) (lf 7449731087) (lf 2023635) (lf 11611185285)) (node (lf 7449485359) (lf 1108004270018969750) (lf 69826371108926) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 62125695672361) (lf 1810525) (lf 17249050865)) (node (lf 13892722831) (lf 9224227824150620029082) (lf 128108608413863) (lf 3244381)) (node (lf 155037179789339) (lf 5436383241) (lf 140203773452463) (lf 136351522422836)) (node (lf 468396903785332744) (lf 7583965201) (lf 16577781975) (lf 468396903785332744))) (node (node (lf 11074117765) (lf 132503030800529) (lf 1135030266232520908) (lf 3195163)) (node (lf 7674638247921714299016) (lf 2072765) (lf 8121098345) (lf 3244399)) (node (lf 12819030159) (lf 1794255) (lf 132507192107217) (lf 139652339056726)) (node (lf 1342104577880981538) (lf 712787) (lf 17114816699) (lf 1342104577880981538))) (node (node (lf 13355835527) (lf 32988906012692) (lf 53332555735073) (lf 3162407)) (node (lf 3556941843) (lf 1564861) (lf 2056427) (lf 138548129792016)) (node (lf 1859747) (lf 15906480325) (lf 1007667) (lf 136355548954736)) (node (lf 7315365933) (lf 51682885648454) (lf 9445872513900345000124) (lf 7315365933))) (node (node (lf 2751602697) (lf 16711590057) (lf 15906709669) (lf 3244349)) (node (lf 5838659603) (lf 5839118407) (lf 1957999) (lf 98967321215016)) (node (lf 3154452519) (lf 14027448463) (lf 2056371) (lf 3154452519)) (node (lf 4228243471) (lf 16644776150) (lf 1153061709118554302) (lf 4228243471)))) (node (node (node (lf 873787397950718084) (lf 11879702697) (lf 6510321741) (lf 17249018081)) (node (lf 1187857) (lf 1423171021246464044) (lf 9076870068535266394278) (lf 3244383)) (node (lf 14698373275) (lf 57179302821896) (lf 9372026984762365821102) (lf 15033983072)) (node (lf 11879653543) (lf 123709085573265) (lf 16712016089) (lf 11879653543))) (node (node (lf 13221798021) (lf 434227) (lf 69825498701911) (lf 3326235)) (node (lf 1543675923) (lf 16980091053) (lf 16175145191) (lf 3187075)) (node (lf 12751945870) (lf 1053962173398220994) (lf 132507057856721) (lf 136354475212896)) (node (lf 1925293) (lf 5839151123) (lf 68727732019293) (lf 1925293))) (node (node (lf 7305658333200028598407) (lf 12685058213) (lf 53332488618016) (lf 3309863)) (node (lf 172037) (lf 2105521) (lf 1639378441600868428) (lf 12080021539)) (node (lf 29139809902597) (lf 1695823) (lf 67076786634802) (lf 139654620758136)) (node (lf 11611185293) (lf 119311441748167) (lf 2089087) (lf 11611185293))) (node (node (lf 79174032212100) (lf 4228358203) (lf 1099005867595432100) (lf 3309887)) (node (lf 117657878806662) (lf 6912794631) (lf 69826572574799) (lf 126455112319016)) (node (lf 3154436103) (lf 1071971074416623758) (lf 9224480056518695862450) (lf 3154436103)) (node (lf 11879702671) (lf 6241869907) (lf 141304359002337) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 132503030849681) (lf 12839492374438441861196) (lf 3187075)) (node (lf 2951695233922430500872) (lf 1548475) (lf 9076870067985174806694) (lf 3195235)) (node (lf 103364428988556) (lf 745549) (lf 62129856946257) (lf 16913031292)) (node (lf 11879653541) (lf 132505178579089) (lf 8389615707) (lf 11879653541))) (node (node (lf 4764803079) (lf 417811) (lf 12913153249393756520526) (lf 3277089)) (node (lf 10134659219) (lf 1432213954964701230) (lf 132506789404841) (lf 98965710602256)) (node (lf 158336117121040) (lf 7315529805) (lf 9445818464107210014928) (lf 131956831289446)) (node (lf 1053944579064430754) (lf 6241804309) (lf 68727664902236) (lf 1053944579064430754))) (node (node (lf 2751537159) (lf 3422871575) (lf 1153045214430691536) (lf 3244331)) (node (lf 12147925125) (lf 1728707) (lf 16175177933) (lf 15033720928)) (node (lf 12148088997) (lf 6375989319) (lf 2007251) (lf 12148088997)) (node (lf 8707709976289488437388) (lf 1108004270019068102) (lf 69826438225983) (lf 8707709976289488437388))) (node (node (lf 13758505101) (lf 4228341787) (lf 61029808365639) (lf 3342663)) (node (lf 2214764553) (lf 127007486173319) (lf 13503521126143398363182) (lf 138549740404776)) (node (lf 127005338443943) (lf 62128917192783) (lf 2072821) (lf 127005338443943)) (node (lf 16040452263) (lf 6376087579) (lf 17249067257) (lf 16040452263))))) (node (node (node (node (lf 1335429) (lf 1450033) (lf 14698569883) (lf 141304224751841)) (node (lf 9731956871) (lf 12819325107) (lf 468430992672604198) (lf 3293515)) (node (lf 1269787) (lf 7047012421) (lf 140203907735727) (lf 126455917625396)) (node (lf 1384489) (lf 62128917192781) (lf 16712130775) (lf 1384489))) (node (node (lf 11074084997) (lf 16174686381) (lf 15101305037) (lf 3326211)) (node (lf 114910844559503) (lf 16980091061) (lf 8121032807) (lf 3309933)) (node (lf 10403111055) (lf 1794253) (lf 508967238281003056) (lf 131955757547606)) (node (lf 385069) (lf 1080987069898670224) (lf 16980599003) (lf 385069))) (node (node (lf 11208302727) (lf 1482805) (lf 53332690051153) (lf 3227941)) (node (lf 14161240211) (lf 2089151) (lf 1941739) (lf 15771762704)) (node (lf 1351843) (lf 14832771277) (lf 9445818463007429755056) (lf 16644923512)) (node (lf 4094009381) (lf 6174572564) (lf 141304224653533) (lf 4094009381))) (node (node (lf 73733) (lf 4161060886) (lf 1859683) (lf 3211569)) (node (lf 188423) (lf 13758931077) (lf 16980484269) (lf 16644333688)) (node (lf 12148056197) (lf 4058707078566841466894) (lf 2023603) (lf 12148056197)) (node (lf 4228243495) (lf 1108003719927611542) (lf 1153061709118619886) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 62125695639569) (lf 6510321755) (lf 17249050849)) (node (lf 11745222791) (lf 1548349) (lf 127008828350631) (lf 3277149)) (node (lf 1269907) (lf 7046995977) (lf 131407143362735) (lf 138550545711156)) (node (lf 468400752277372936) (lf 62128917192721) (lf 2039929) (lf 468400752277372936))) (node (node (lf 13221601413) (lf 16174686353) (lf 53332690034775) (lf 3244315)) (node (lf 936845489248256140) (lf 12685058221) (lf 66528037642281) (lf 3285391)) (node (lf 104463940632718) (lf 1925327) (lf 132507192107185) (lf 126458870415456)) (node (lf 1433773) (lf 745555) (lf 16846119099) (lf 1433773))) (node (node (lf 11208417415) (lf 29140413874196) (lf 53332622934096) (lf 3211559)) (node (lf 172051) (lf 1564849) (lf 1941613) (lf 139647641436176)) (node (lf 1351717) (lf 13758931085) (lf 811091) (lf 138554572243056)) (node (lf 11879686309) (lf 51682885648406) (lf 9445872513899808129212) (lf 11879686309))) (node (node (lf 335881) (lf 2039977) (lf 1099008067021586628) (lf 3309885)) (node (lf 5838659591) (lf 6912860231) (lf 69826572574823) (lf 13087604776)) (node (lf 56628003282983) (lf 16040714439) (lf 1859795) (lf 56628003282983)) (node (lf 7449600047) (lf 16644833497) (lf 1153061708850118846) (lf 7449600047)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 8389402717) (lf 17248952545)) (node (lf 26940249612297) (lf 1423205656064114732) (lf 8781695141208057757862) (lf 3293535)) (node (lf 14698111123) (lf 57179973926920) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 128104984289447) (lf 132505178595473) (lf 9445854497302812360920) (lf 128104984289447))) (node (node (lf 1105927) (lf 3959857203) (lf 69825498701903) (lf 3178785)) (node (lf 1812111379) (lf 1564735) (lf 16712016103) (lf 3219847)) (node (lf 12751913102) (lf 1679437) (lf 141303419347153) (lf 138553498501216)) (node (lf 1433763) (lf 14698602707) (lf 68727732019261) (lf 1433763))) (node (node (lf 1122313) (lf 12148056213) (lf 123709890961617) (lf 3326247)) (node (lf 434197) (lf 140750240579760) (lf 1639371844329504812) (lf 12080930868)) (node (lf 10773096719422698307588) (lf 5436465223) (lf 2023669) (lf 139654889193596)) (node (lf 15906218149) (lf 119311441748119) (lf 69827243663455) (lf 15906218149))) (node (node (lf 92368171745412) (lf 4094124083) (lf 1099008066618687652) (lf 3350935)) (node (lf 2214780949) (lf 12027736550504854511622) (lf 69826572574767) (lf 15771959336)) (node (lf 6912598055) (lf 1712209) (lf 16980582645) (lf 6912598055)) (node (lf 16040468655) (lf 8255152219) (lf 17249067261) (lf 16040468655)))) (node (node (node (lf 2483200005) (lf 11879686313) (lf 139103322218715) (lf 3195139)) (node (lf 2951695242168969052168) (lf 139100906021045) (lf 1908841) (lf 3228003)) (node (lf 120956615032972) (lf 745551) (lf 62129856946225) (lf 17047249022)) (node (lf 11342749833) (lf 132506252353681) (lf 8389615675) (lf 11342749833))) (node (node (lf 2617434119) (lf 12550840499) (lf 12913288357932669026382) (lf 3293473)) (node (lf 10403094675) (lf 1564859) (lf 16712081641) (lf 13087408144)) (node (lf 303139) (lf 6241755205) (lf 9445818464107210014896) (lf 136354877866086)) (node (lf 1417261) (lf 6241689621) (lf 68727664902204) (lf 1417261))) (node (node (lf 73735) (lf 4228177943) (lf 123709823844560) (lf 3260715)) (node (lf 98966046916740) (lf 1859779) (lf 16175177901) (lf 15436374118)) (node (lf 11342749829) (lf 7449731143) (lf 2007219) (lf 11342749829)) (node (lf 1433647) (lf 972895731106496662) (lf 69827176546398) (lf 1433647))) (node (node (lf 11610988677) (lf 8254906427) (lf 56631493189671) (lf 3162443)) (node (lf 2147663892) (lf 127008023044231) (lf 140203907735783) (lf 139649252048936)) (node (lf 127004935774343) (lf 53331750412305) (lf 16980549813) (lf 127004935774343)) (node (lf 12819226767) (lf 4501428942933745877018) (lf 141304358904033) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x178a3acc2f10799 0xeb41e7475b8b36 0x74c0ea811c8ebb 0x16f42a583c08ebf) (w 0x1d8e16281bc8ec3 0x152c2f142c18582 0x174c2ac85ce8ecb 0x174e06b824c8b9f)) (q (w 0x162c1ee4767846a 0x121c2a882648ed3 0x1db617883d28ed7 0x11ce239855b08f1) (w 0x6b415d816d04c1 0x188c321865d02ae 0x430d86210c3a 0x1dbe101809288f3))) (q (q (w 0x17823b8c0eb01fd 0x15ac2f3477389de 0x1ac08147758aca 0x1de62a682628eef) (w 0x98a3bdc553079d 0x16942e4477d846a 0x1e061d683c28eff 0xf7e1ef856507c9)) (q (w 0x1dfa1f2c6af0ca5 0x1c44329c5770be6 0x1c3a3bfc70d0e1e 0x1e16385878389b6) (w 0x1e1e30486150e6d 0x1e2615f82c30379 0x1e2e2d285f70b99 0x1e362fe86090ead)))) (q (q (q (w 0xf323c7c6b70d01 0x180c2304791875a 0x1e5625085288f27 0x1d523cbc2c70bd5) (w 0x1e663c687530bee 0x177a3cdc4db08dd 0x1e7e1e6879d8a96 0x18b23d0c5a50b95)) (q (w 0x87c0de462d8d6e 0x7b40f482608f47 0x7b611a824e83d3 0x1e9620684cf0ba1) (w 0x1e9e2c185870e59 0x1ea62bd85770e1d 0x1e523d5c4db0b9d 0x1a6434347ad89de))) (q (q (w 0x1ebe0d683210cc2 0xd861b083650f3d 0x15fc3cfc2a70b99 0x103414785cc8f63) (w 0x6b431486628f67 0x1ed62d481bc8cc7 0x1c6e373871b0029 0x1ede21584e10b9d)) (q (w 0x178a3dcc3ad0789 0x169c20547bb8b42 0x1efe2a983c48f7b 0x1792330c6610359) (w 0x101423047c189de 0x1f1621487b08f87 0x9123e3c1130261 0x9bc13581830372))))) (q (q (q (q (w 0x133c23847c98292 0x1f362cd85c08f97 0x1f3e1a2834908dd 0x9323e8c5af0ae9) (w 0x1e3c35547d38aa6 0xf32355c4fd0642 0xb8418847d5886a 0x1f6611a82608faf)) (q (w 0x4da3edc5a50bcd 0x8d43eec26501c2 0x1f8635986208fbf 0x11bc23a81d709d5) (w 0xa7c15881bc8fc7 0x1f9617583108563 0xc8400087e10d05 0x1f9e011818c8fc3))) (q (q (w 0x9923f4c10f0271 0x8d412547eb82d6 0x1fbe1d687d48fdb 0x102a3f8c1130815) (w 0xedc2d381130846 0x1fd627284708fe7 0xa8615082b50379 0x189a3fbc15d08e1)) (q (w 0x32c1e346278c52 0x1f2e3e585bc8c53 0x1fe62ba85990b79 0x166c3fdc4cf0b79) (w 0x15d420485b08ffb 0x4dc06183db0f92 0x3d21edc053026a 0x2dc08447ff8186)))) (q (q (q (w 0x20062cd85bc816f 0x15d2401c389089d 0xfac2cb48058b4e 0x20262a68260900f) (w 0x114a405c14f049d 0x7e409b480d8712 0x16f2407c18303f6 0xadc3ec4811882e)) (q (w 0xc0616d83009027 0xb5a40ac5790b2d 0xe2422a4817851e 0x15140e8853c9033) (w 0x124416385ee9037 0x6540c1481d8b0a 0x16b40de419583e6 0x12c41c48316903f))) (q (q (w 0xbac411c06f1043 0x209e11a8264904b 0x63a414c4d30b7d 0x7e41ed482b8962) (w 0x9bc0c181b903f6 0x20b61c7845287b7 0x2417c53f0e15 0x1f2a310c6230c42)) (q (w 0x11ba311c14f0af2 0x188c12748318af2 0xf0a311c0d7046a 0x123c24686230a96) (w 0xf0a419c0d7082e 0xb5a41ac24f0aa6 0x115241bc1f903e6 0x102406448398276)))))) (q (q (q (q (q (w 0x59c2ba80150b62 0x6ec0dc825304ae 0x16c4204813884a7 0x5a400287c90aea) (w 0x6ec0fd81f904a6 0x5240c181af0372 0xf1a41dc5790b66 0x20f62bc847505c2)) (q (w 0x16f4267883b08e1 0xb843b0483b8b36 0x94c2388475099e 0x52441d87110306) (w 0x4ca129c4170b66 0xf64129483b8222 0xb6c2cb83eb07aa 0x20cc24784450b0a))) (q (q (w 0x14c246881d04de 0x1a408142538af2 0x1f461db87d0907f 0x16f2420c4cf0a81) (w 0x1a9426b48438682 0x2116190867f0c3a 0x1782423c17d0379 0x4440914849856e)) (q (w 0x213606b81ec9097 0x188a427c14f1069 0x1bc18b46238b36 0x1c2c41186ec90a3) (w 0xbac311861304de 0x105c129848f091a 0x16c40dc81828c47 0xee412083270aea)))) (q (q (q (w 0x11c401a801505d2 0x14c0a482db1062 0x105c3fd48538af2 0xca442947fb8b36) (w 0x11c401a815d05d2 0x175431187fb1062 0x123c246858505b6 0x20e2311c5790b66)) (q (w 0x17f442947fb8712 0xd40ae82e90652 0x15e416d883108e2 0xee412087f89073) (w 0x52416d8167002a 0x1fe6267857900a6 0x13aa429c38b08a9 0xd340c181af0c26))) (q (q (w 0x131c13687f908ea 0x16cc02981491072 0x35c41a426d8af2 0x20d611a824c8ff3) (w 0x1c4406b884f1079 0x1614311826d0bfa 0x94c20b848f091a 0x9b632e81ac84a7)) (q (w 0x16f2311c55104c1 0xc8232ec3c30a96 0xa6c0de46838d06 0x152c2e04839855e) (w 0x962427c3c1107b 0x1fc242ac7b10ada 0x13a423847f18b56 0x64c19a81bd10af))))) (q (q (q (q (w 0x179c0c185ab0b5a 0x52416d85ef03f2 0x1d5c3c6857900a6 0x124424685850e92) (w 0x15d242cc2f9091e 0xba42d380050f92 0x11c423a84e5066a 0x1d2c2bc805305b6)) (q (w 0x9ac42687108f93 0x1f6c1ea87c9029e 0x15e442c878d0b2e 0x123c248848d0b0a) (w 0x35c127449185f2 0x31606282448f1b 0x1aea3e4c07b03b9 0x203a42cc06f00d6))) (q (q (w 0x1614304859707b2 0x15dc24680530292 0x139c238480f84de 0x21762a685e290b7) (w 0x242fc4150781 0xf6a30dc61d0c36 0x14c0a485850af2 0x1d2424885d5091e)) (q (w 0x123e087813287b7 0x94e129880f07b5 0xbac1edc0eb07a1 0x94c3958491875a) (w 0x105c06b87808c3b 0x21861d683da901f 0x114240fc4cd103d 0x50c3c64863882e)))) (q (q (q (w 0x1a43604143827e 0x20cc135870290cb 0x1246129861d0922 0x124230ec0e70205) (w 0x44c19a48338c12 0x21a62d285e890cf 0x99a0cac1490329 0xab441b486b856e)) (q (w 0x15dc419880690db 0x11142c282530922 0x34c0824253891a 0xf442a982648923) (w 0x63a419c0eb100f 0x21be258806f041e 0x2ba438c2eb1041 0x15342e0487380f6))) (q (q (w 0xe2c2294875849a 0x1bc421a86fe90ef 0x4d43ff813690f3 0x21ee16485f08fff) (w 0x2a4058807d0741 0xa2c144857490fb 0x134c14985be8517 0xc843c7869290ff)) (q (w 0x21ea440c4430f1f 0x7ec049487b8b5a 0x221620b88189107 0x2052443c41708a9) (w 0x218439648158b0a 0x1ce4175881507d2 0x12362468253103a 0x4dc099837110cd))))))) (q (q (q (q (q (q (w 0x1bc415481585b6 0x20ae1a68470903b 0x1bc0c7486788ea 0x94c30a87389113) (w 0xe34295488b891a 0x12342fe888a911b 0x222e0378100891b 0x223e2a283490a7d)) (q (w 0x120a448c2f907d5 0x4d2449c3d10a9e 0x13bc2ef48958122 0x12dc2358498912f) (w 0x1ec09248998b0a 0x22761db83dc9137 0x227e15387491071 0xa7614e82a90379))) (q (q (w 0x1c2a450c2e108ed 0xdbc28a48a3897e 0x229e2a78486914b 0xf02454c1730911) (w 0x166c2ef48ab860a 0x22be175849c915b 0x1b4458c38d0631 0x5ac17584989167)) (q (w 0x22de21485cc916b 0x11da45cc1110519 0x13c0c148bb899e 0x136c2e548bd83f2) (w 0x230625a853e917f 0x22b23e2c60f0f89 0x11ac24e48c389de 0x231e24e84c4918b)))) (q (q (q (w 0x1272464c02908e9 0x189c00048cb8b1a 0x12d42c684988c4f 0x1b418c48cd88d6) (w 0x1d4410786ce919f 0x234e17883d091a3 0x149a46ac2f10911 0xb409248d789de)) (q (w 0x133c2cc85d0805b 0x236e046837491b3 0x17a246ac4ef11a9 0x12c05448dd903e) (w 0x15f42e54047808e 0x2386235849291bf 0x207a471c59b0bc1 0x23962f785eb0a0e))) (q (q (w 0x166413182b70bd5 0x1d8c47248e78a9a 0x1d8e2c484ff10f6 0x17aa43dc56908ed) (w 0x207c0de88e98592 0x17b42b085ee91d7 0x17be1b9876e8bdb 0x22f23b7c04b1105)) (q (w 0x52c12248838292 0x16c626685b0848b 0x144a28bc4c90a2d 0xb6c18145138992) (w 0xeee16e83ba8607 0x60a174c2d905d1 0x5240c241838292 0x14562648514830b))))) (q (q (q (q (w 0x5a2275c4c709d5 0xa240624169828e 0xa2626488a4818b 0x55a0bdc14102f5) (w 0x4fc0ac4157827e 0x1fd62be87f482b3 0xd8242dc57d10b5 0x128c46a43618876)) (q (w 0x11e609f8478914b 0x2312c6250001 0x19640d640018c3e 0x196632d81ac8c3f) (w 0xc820d6c65f0359 0x1a04190465b8cfe 0x19fe34283208cbf 0xc82340c6870641))) (q (q (w 0x1a7c23443218d12 0x1a1e35184688d0b 0x11a2344c69d08d1 0x1ad432644698d42) (w 0x187e35a861e8c9b 0x191232dc6b50cb5 0x1adc00046458d6e 0x196635b86588003)) (q (w 0x1a2232fc6b70cbd 0x1acc32346898d6e 0x194635986508c8f 0x1a1233dc6b30cf5) (w 0x1abc0d646858d66 0x19fe357867e835b 0x18fa319c6990c65 0x1a6434b463f8d32)))) (q (q (q (w 0x189634c86248d2f 0x192a340c6990d01 0x19dc31a464b8cee 0x195e33b86568c6b) (w 0x52320c6770c81 0xb7400a432b8656 0xb6616c801485bb 0x5216dc2db0029)) (q (w 0xc9400a42df85be 0xcc61988014864b 0x5233bc6ef0029 0x1c7c00a46998e3a) (w 0x1a7e38c80148d3b 0x52350c7130029 0x1c5400a46a38e2e 0x1ace38080148d5f))) (q (q (w 0xcd200ac6bf0029 0x1b6419a40138026 0x2600483348d6b 0x1ad2007c00f0669) (w 0x52c06243358dc2 0xb7e0a682de818b 0x11a2343c1450d0d 0x5143444469828a)) (q (w 0x5160a286848d13 0x1a6233bc6d30ced 0x1bac34e46858dd2 0x1a76371869e8d33) (w 0x1a8a34fc6db0d41 0x1b7435746a18dbe 0x1abe36b86b28d47 0x22ca00ac6b90029)))))) (q (q (q (q (q (w 0x22ec2e146b38962 0x3c009871a8d6b 0x188235bc7470012 0xf3c1e983b505e6) (w 0x1c2c27787068d73 0x1b66256888c8d7f 0x1b8610780690321 0x166424e84ed0bc1)) (q (w 0x8cc13146ef8ad2 0xec41d787e08e03 0x1c561c483188e27 0x1ed238bc7bf0499) (w 0x1c662e785cd03a2 0x149a38ec5a50bd5 0x8640de471f89da 0x38c31047b5844a))) (q (q (w 0x1eee21887ba8f7f 0x1f861be83870641 0x14aa446c56b07c5 0x22e23d2c4550f4a) (w 0x1ed42d488b3847e 0x97c0c748bd85ae 0x3c406448d58206 0x36c08782410772)) (q (w 0x1d1c3da86ca8193 0x3dc13148ed8dce 0x3dc380825891df 0x1a9c26c47018196) (w 0xd041e348f18d02 0x23d611e826291e7 0x10c422848f781c6 0x162c38e48f9881e)))) (q (q (q (w 0x23f601183c691f7 0xf0c47fc55304c5 0x240e2d485cc9203 0x23ea482c087026d) (w 0x121a47dc5f7058e 0x23642ef490782e6 0x2ca484c52511b3 0x5c4132490b80f2)) (q (w 0x240078698921b 0x17dc38e490f8e96 0x244e26785249223 0x241248ac2c705ad) (w 0x1ec054491781e6 0x246e1c384549233 0x40a3dfc0e70f7d 0xb1c38e491d80de))) (q (q (w 0x13bc292491f8bee 0x248e0b882f69243 0x187c492c66b0529 0xd440ee427b84f6) (w 0x24a632d8924924f 0x9d415e81ad0ce5 0x170c13d85bc9257 0x24b615b82d684f7)) (q (w 0x1702497c23b0aa9 0x189432449318b3e 0x162c2f8493382b2 0x3c4079871a926b) (w 0x78c0f285e0926f 0x24ee2fb87a09273 0x24e249ec78905ad 0x20260f181e11012))))) (q (q (q (q (w 0x199249fc6011229 0x1a2a4a0c2130c3e 0xae4130468b8cb6 0x154424349438476) (w 0x78c0f08266928b 0x50409f818c928f 0x5060e185c2827f 0x412243c041090d)) (q (w 0x120a4a4c06501aa 0xfc243494b86c6 0x1bac3a5893c890f 0x253627f8544927b) (w 0x253e34180cf0c41 0x21562bf82a710a9 0x1d424a8c5a30bc5 0x1d5a4a9c5f70c1a))) (q (q (w 0x254e4a9874f0c02 0x10dc229835b0bbd 0x255e01a82d892ab 0xc624acc06f0209) (w 0x17430e495b8716 0x257600f818c8c3b 0x227a0a0c1c50281 0x255a44fc2a70dd2)) (q (w 0xbac1ef4957828e 0x13f24b0c0e112bf 0x10dc2f146ad8d5a 0x1b3c117875092c7) (w 0x259e2d185e092cb 0x25a60468397015d 0xe5c28082f906e9 0xcf43b0496b811a)))) (q (q (q (w 0x89c16b496d8672 0x25be30082c711ca 0x7724b8c1cd1089 0xf9a4b9c07b09c6) (w 0x16742e048839106 0x24007869e92eb 0x17c24bbc7250026 0x5ac0c649798ad2)) (q (w 0x25f61d783c092f7 0x25fe21584230d6d 0xf7a4c0c5a90ba1 0xb0446e4983926e) (w 0x237630082270436 0x25ea4c2c2c70bd9 0x8bc16b497b829e 0x262603c80ae930f))) (q (q (w 0x172a4c5c347015d 0x15a424a498d8b52 0x12ec2fc84ff0bce 0x179c2b48492931f) (w 0x12ec4c784ff04a6 0xb2c472498f8bf2 0x10dc21886809323 0x10dc21886829327)) (q (w 0x1d2c009890e932b 0x1e862f987a0921f 0x6f24cbc3690741 0x4724ccc2270436) (w 0x201419a499b8226 0x267616f82db0296 0x126424981fd0305 0x26861008512933f)))))))) (q (q (q (q (q (q (q (w 0x4924d1c3b905b9 0x22c05749a580fa 0x2a210ec21d134f 0xdac28a49a9810e) (w 0x26b633e82f69357 0x114a4adc06b12b5 0x26be1bc831106ba 0x9924a5c2ef1295)) (q (w 0x9b431287bf02f2 0x13b424249b18cc2 0x17042cc85490be2 0x124c24684949367) (w 0x26d62c185d5091b 0x122c4dbc36f0605 0x21de09d88768917 0x4cc09881ff0125))) (q (q (w 0x26e61dd857483ff 0x23762c484ff11b9 0x21a24ddc4cf08e5 0x105c37e48698bee) (w 0x26fe17088ba937b 0x270627882ef0905 0x15fc15384db1275 0x8c60fb82309277)) (q (w 0x1d624e1c4a70de9 0x58c2384759914e 0x12b437c48a789be 0x124c1298494938b) (w 0x271e235847084a7 0x272625b846b1061 0x19da4e5c1670ced 0x81c29349cd81b6)))) (q (q (q (w 0x12dc2358252939f 0x35c1e142538b0a 0x394074862693a3 0x274e34183210d72) (w 0x13d4176836106cd 0xd9e323868286c3 0x17aa4eac5830e39 0x1ac45849d78bfa)) (q (w 0x273606e89cc93b3 0x276e1f983f90785 0x277627682b711c5 0x15d24efc60d0f55) (w 0x11824f0c57908d6 0xab42e649e38c2a 0x279e11a855493cb 0x17b24f4c4ed04a5))) (q (q (w 0x80c09b49eb8a0e 0x15f42e649ed8bda 0x27c61cf846293df 0x27ce2c484ff0bcd) (w 0x27d626d857d0b91 0x173a4fbc1d702d1 0x27ee26d89f9855a 0x27924fec61708c5)) (q (w 0x17b24f2c5f70afa 0xaac2e549ff8a0a 0x2806273857d0b4a 0x1742501c64702ad) (w 0xe542324a0589ca 0x22de30388b6940f 0x17aa4eac5f313a9 0x12ec2cb41298252))))) (q (q (q (q (w 0x12dc2cb4a098b0a 0xf7402883e09417 0x283e2138460941b 0x284607982fb07bd) (w 0x165a509c0f307cd 0x28562c383e90c22 0x282a50bc4db08e1 0xeea505c5850af2)) (q (w 0x9542384407880e 0x179c4d085ea84ab 0x20b250cc5831343 0xbec1f3482d8276) (w 0x15842b58a0c85f7 0x287627788e29437 0x48250fc53105ad 0x8ac2a34a21854a))) (q (q (w 0x263626d898c9447 0x11d20edc1db09d5 0x183c3cf4a2588d6 0x22fe2be88be8f3f) (w 0x17b2513c5ab0815 0x5640c84a2986d6 0x28b6213845e9457 0x102a517c1d909d5)) (q (w 0xedc5064a318842 0x27862c289e09467 0xe7451ac07d0165 0x28e615987aa946f) (w 0x125251dc30307b9 0x105c1e04a3d8306 0x29061db83e0947f 0x1eaa3cdc57d0f35)))) (q (q (q (w 0x10342e84a438c16 0xace1598258948b 0x22ca523c77b04c9 0xbfc4d14a498592) (w 0x268e2c683df07c2 0x1e8a525c1f70a29 0xeb41e847a3842a 0x293e2c48492949b)) (q (w 0x125424b858d0601 0xd0c1f9832094a3 0x13fc2c4849a94a7 0xae415d87ae94ab) (w 0x2966075875c94af 0x74c52dc03502d1 0x17242b484711062 0x297630284db0f56))) (q (q (w 0x173a4e0c4a31381 0x260252fc2ad0c1a 0x189a4c0c1bd0542 0x213a530c0d101b2) (w 0xedc3de4a63882e 0x12b439e47bd883e 0x1dec1314a65894e 0xa0c0de477b81d6)) (q (w 0xa0e2e685c903b2 0x16fc00f862714a5 0x299e12585c1049a 0x1702534c58b1139) (w 0x13a423b4a6b8526 0x15a415685ca94db 0x72c2e14a6f8ab6 0x80c1b9851294e3)))))) (q (q (q (q (q (w 0xa4c538824a94e7 0x99402183d094e3 0x10d43ae4a7581de 0x4fe037813e94ef) (w 0xf3a53cc2e108e5 0x1a4082479d8f3a 0x29f60b1885a94f7 0xba253fc3410621)) (q (w 0x15ac1f34a81869a 0x105c3c04a838be2 0x2a1e2c485ea950b 0x12cc368c2690da1) (w 0x1b42372c26b0dca 0xf9a09fc6e5027e 0xda452846d181c2 0xebc2aa46e5892e))) (q (q (w 0x2a2e1b783009513 0x13fc4da4a8d892a 0x2a460af8472951f 0x4fe09f81430da9) (w 0x246a0a1c60b13e9 0x16842aa46d5882a 0x2a3e25d8a8e9237 0x21d2549c4bf0b2d)) (q (w 0xdac28b4a95882e 0x172254bc53f0a8e 0xd41744a998856 0x11c4237842b1537) (w 0x22fc2b4857d0b9e 0x2a7e15688be953b 0x15d23dbc2ad0f6d 0x3142d8c1130b62)))) (q (q (q (w 0xd4c0ed4aa18516 0x1e862bb87a083b7 0x1eda500c5f71401 0x16244c747b78c1a) (w 0x275e2c189d6931f 0x1e7a4c6c57d1319 0x15e452e479f8afe 0x1bbe2b086ee94bb)) (q (w 0xe9a1b0c43b06c1 0x126a1d3c3a90646 0x29721d4c4970ac6 0x106c4b64497897e) (w 0xd861bd83608937 0xc8245ec2ad1179 0x28e24b6c40f082a 0x12cc4e14a398852))) (q (q (w 0x297634385549387 0x1ec2551c5f50fb5 0x2a72552c5a70846 0x173a54ec60509b6) (w 0x3ac4454aa7869a 0x2aae1a58a9a9553 0x98c0bb82751361 0x1182556c13f04ca)) (q (w 0x9dc1304aaf87da 0x188c2424ab184ea 0x402311c1e503c6 0x17dc5434ab381d6) (w 0x153c1e14a878b4a 0x197c349843e956b 0x162c1db83e6956f 0x3b411e82649573))))) (q (q (q (q (w 0x106c42183c09577 0x2afe0e08158957b 0x35406b80cf1265 0x63c0c681010382) (w 0xc62499c13f00de 0x274c03381010042 0x4fc07583d305da 0x24009801493a7)) (q (w 0x1f6a560c6c7001e 0x105c2274ac38be6 0xf1c1728712958b 0x4fc2dd84d10786) (w 0x2b262c583e6958f 0x2b2e1cc842708c5 0x2b360f081eb0a51 0x149429481c511e1))) (q (q (w 0x2256165889491e3 0x116022804907bd 0x1eba567c7790bc1 0x2b4609f84390876) (w 0x2211bc2370ba5 0x11422e9c39b072a 0x186a569c4530676 0x4fc000461b827e)) (q (w 0x1c4e09f87128003 0x1882313c13f0c4d 0x4fc3124621827e 0x198609f86608c4b) (w 0x9b2331c13f0cc5 0x4fc30f426d827e 0x196609f86588c3f 0x1ae20d6c13f0359)))) (q (q (q (w 0x4fc13d46b9827e 0x1ebe09f87ae84f7 0x253a4a0c13f1281 0x4fc495494f827e) (w 0x1efe09f87be9257 0x295a4d8c13f1361 0x4fc5334a57827e 0x4fe09f8a6094cf)) (q (w 0x2986312865502f5 0x192256ac3890e99 0x2b0a56bc1570c4a 0xe242944ac38b06) (w 0x160c2c2874295b3 0x2400786a295b7 0xc8256ec7310026 0x15442424adf8c4e))) (q (q (w 0x2b8e0b98ae184ca 0x14fa572c4cf139d 0xaec3ec4ae78982 0xd2c5534ae982ee) (w 0x211e0a48846954f 0x92c126801f15ad 0x7640e882d695d7 0x238c0f587d883b3)) (q (w 0x106c2098a570f5e 0x1492576c2930522 0x2bbe27a85df06b2 0xbc4179813f0d0d) (w 0x5fc17f849895e3 0x10bc3414af38b1a 0xb8c56f4af58866 0x15a42b8828c95ef))))))) (q (q (q (q (q (q (w 0x22be0b588ae851b 0x8d457cc0eb04c5 0x2bf60c1849c95f7 0x2bfe3a2822b0ded) (w 0x237e26384cd11bd 0x11bc54dca9b08e1 0x2c0e0b584949603 0x2c1625984ad15fd)) (q (w 0xe24363822f0e89 0xb843f24b078716 0x2c2625a84948fcb 0x2c2e24a80530925) (w 0x1a0a586c4cb0992 0xbfc5094b0f828a 0x2c46180849c9427 0x131c266857f0b95))) (q (q (w 0x8d40b982609627 0x2c5e2bb85ca962b 0x2bfe25084a915fd 0x2c5a58cc55d07cd) (w 0x207258bc4c7099a 0x9ac52d4b1b82e6 0x15e425f883108e2 0x2c7626584c7036a)) (q (w 0x64418c814f1141 0x63a450c4cb098e 0x1bdc0368b1f82e6 0xca4199832f1582) (w 0x1d1c57f822f040e 0x35c0804aff963a 0x237e15688de963b 0x2b62590c4c90bd9)))) (q (q (q (w 0x1eba591c4a509de 0x5cc4134b2589a6 0x2c6a594c0eb164f 0x2bfc3a286f7040e) (w 0x2c5e3048b1695ff 0x2cae277838d0f29 0x1d2c2f4855708e1 0x67413787471656)) (q (w 0x133410382d50342 0xb3c26584c70992 0xccc19782291582 0x2bfc11587450652) (w 0x227c2fb8b129583 0x20d257fc1bb0e92 0x133449a4b2b8522 0xab458b4b2d8992))) (q (q (w 0x2b0425b873a962f 0x12545868194965f 0x161426584c9165e 0x17a2586cac10e76) (w 0x24c3ff4b2f8b12 0xcbc0dd81830452 0x13c09b47ff859e 0x1ffe3ff804b8096)) (q (w 0x10d4598c0eb148d 0x124c0b5858d0e4a 0x2cce26584c90752 0x1bdc03582290d8d) (w 0x1d1c5828851062e 0x222437b4b35961a 0x29e60a78a789113 0x1bdc0378191062a))))) (q (q (q (q (w 0x1d141c686c70452 0x81c59a83770a7a 0x2c1417584c9098e 0x1ffa29ecb0d0e8e) (w 0x14f41d484930b1a 0xb3c560873b0996 0x12c0c1453d8992 0x12e16781bb032e)) (q (w 0x1ffe58683c907d9 0x12740b581971111 0x81c3ff89770b1a 0x1324560873b0996) (w 0xcbc199853d093e 0x12d439d41978652 0x9c2444cac10fff 0x53c17084770b02))) (q (q (w 0x1bdc0378191062a 0x1d141c686c70452 0xbac59a8889160b 0x132c2638207032e) (w 0x65e586853d093e 0x132c26382071609 0x2c3429e849f166a 0x14f4560873b096a)) (q (w 0x1bc450488985d6 0xe9411486f71143 0x155c23283770a76 0xca4103804b093a) (w 0x2b0439d84cb065e 0x14f4444849f0992 0x2c1c59a4197832e 0x13242c6849d05d6)))) (q (q (q (w 0x14ee560873b0996 0x103420c85c90e91 0x131c583844f13a6 0x10d407583cf0766) (w 0x2b0439d8b2f0e96 0x155c26684c9059e 0x10d41e982eb093a 0x12c29d872501d6)) (q (w 0x1d2c265819715ba 0xb3c560873b165e 0xcbc19984cd0992 0xb5429e849f0652) (w 0x65e01982e88097 0x131c26685770b91 0x6ec44f8b128667 0x296c237453b8e92))) (q (q (w 0x131c0da853d88e2 0x3b41e741b58996 0x22262c488688b93 0x1fda44fc2ff1479) (w 0x9823fbc4cb098e 0x23fc1ed49d390ba 0xc0251ec0eb11ff 0x16043fb4ac187d2)) (q (w 0x13342c585e68fef 0xac0904b058992 0xccc3a4402b8246 0x19f6313867c8667) (w 0xcca3acc2f10eb1 0x16f2199c40d082e 0x982583c59d0826 0x6424a2c173128a)))))) (q (q (q (q (q (w 0x13cc3d74b0d80de 0x9bc2bc81b49627 0x166c2df41b584d6 0x2cde1d583c2966b) (w 0x229259cc82507b9 0x9d43d748a582e6 0x35c14788749677 0x2c5415b82d70666)) (q (w 0x164c0258b170e92 0x12dc39d826b0e12 0xcce13786f7036a 0x278c20680d710e9) (w 0x2c5415b82d7051e 0xccc3988b170e92 0x1c2437b84b70e76 0x164c025826b04de))) (q (q (w 0xc0a0dac1b50b2a 0x13245734333809a 0x2c8258bc04b098e 0x2302590c601058e) (w 0x12c26387450992 0x34c06689b09183 0xae447b8000967b 0x84c01189410cce)) (q (w 0xc6417a81c10c46 0x1bc428818f031a 0x25458b86f702e6 0xddc19783290746) (w 0x14fc24f873b0a86 0x1d2c26384c90096 0x11da109c7451642 0x5cc2c0818d029e)))) (q (q (q (w 0x1cec2658b170dee 0x1ac1bb831905c2 0x14fc24f839f0d8e 0x12c26384c90a86) (w 0xe8e3df826c8653 0x188c10582b902aa 0x2c7c58a818d04ca 0x8d426086f702e6)) (q (w 0x2c843a583290e12 0x1ac39d853f093e 0x13242a1839f0d8e 0x2304109804b098e) (w 0x53c42642138e8a 0x1b1e26384730653 0x7b412681c704d9 0x8d403380f90f7e))) (q (q (w 0xc4c17086c69183 0x99415d82b91182 0x2bcc528816b0fb2 0x13243fb8709046a) (w 0xbac1bb84cb065e 0x1fbc392858d113e 0x132c0dd8b3305d6 0x131c264804b0a82)) (q (w 0x3fa0ddcb210e96 0x2cac460432f81c6 0xa4c556489f81f2 0x53c0f6824b019a) (w 0x227c132816b034a 0xb8418c805700ce 0x8d457484a70d8e 0x15041bb87f70e12))))) (q (q (q (q (w 0x1d2c26384c90096 0x1d1c0dd873b1642 0x29e40c646c7836a 0x12a40b9806f0632) (w 0x6ec39d86c70dee 0x15041bb81b50e8e 0x1cc426384c90096 0x1d1430687490c2e)) (q (w 0x1b1e38983c28377 0x55407380e308f1 0xae40c6826502a2 0x127c11a8b1502e6) (w 0x1bdc0378b210e96 0x1ffc38487450982 0x25023fbc7450376 0xb844ad889f9286))) (q (q (w 0x6340a781c108ee 0x16040b98b1f0c46 0x2c843a584cb098e 0x1bdc037849f0e8a) (w 0x6ec26087f70ffe 0x6ee3a286170e62 0x1d1621b84f90bbd 0x25f20ddc1bb0425)) (q (w 0x187c35242138826 0xe4634583908fef 0x1152345c0cf0201 0x1ffe1c08319067e) (w 0x237a460c7bf01fd 0x1a409e48df8c1e 0x1ebc13a88e29283 0x256e2098a569287)))) (q (q (q (w 0x13d4556c59b0b82 0x2dc1ff4b178376 0x1ebc31983af0786 0x2de13a85bb0cc2) (w 0x14ac26984d1162e 0x177c27a84f70eb6 0x6d43a384af0b36 0x71c5864b218376)) (q (w 0x2cce19d84130f5e 0x198459fc63f0279 0x1b640c881c71683 0x14742df827500de) (w 0x1d6c2ef84f71642 0x1cc446f87490b36 0x6ec0da8747095e 0xa4411b4b218dee))) (q (q (w 0x1c2406b89db0f5e 0x13dc27a88a10b02 0x14ac29484d309a2 0x6d43a381bb095e) (w 0x14744ad88e2846f 0x166c3e685bf09a6 0x237c3a4849b06b2 0x28aa4adc1bb0e62)) (q (w 0x190c01080fd01ae 0x1ebc30f897d13b6 0x17407e86c69457 0x28ac0f3818f00ca) (w 0x9d429384d30b76 0x1d1c0dd84af0bba 0xeb421e46c7836a 0x28ae23486930aaa))))))))) (q (q (q (q (q (q (q (q (w 0x2ccc340865f04ee 0x13dc28e85bd07e6 0x126c4ad86c711c6 0x1d2411b83590b36) (w 0x1d1c257873111be 0x15525a1c1bb036a 0x2d0c5904b45847a 0x1b1c4ad4b218dee)) (q (w 0xd6439888df0e92 0x225c3ca8a1d09a2 0x166c59084ef11ae 0x12bc39888df0e92) (w 0x1bdc0dd81b50e8e 0x104c20d8b3a8d8f 0x13d428f85bd0b7e 0x256e2cd875b0bbe))) (q (q (w 0x294c590c6410279 0x256c2cd87cd0b7e 0x2d0613a8b409677 0x16f41f98b210641) (w 0x2cec5a088e30a3e 0x8344ad820f0b36 0x1cc446f87490412 0xd744284b218376)) (q (w 0x134420d85bc9677 0x256c59d8b211687 0x1cc446f87490b36 0x8240da8747095e) (w 0x632590c1bb041a 0x1b1a5a3c17300de 0x16fa590c6f71642 0x148429188e31682)))) (q (q (q (w 0x83c104820d1642 0x237c3a4859b0d8e 0x1b1e37b81bb0e62 0x166c2ef8b170eb5) (w 0x134c05b88df0e92 0x177c27a84f70eb6 0x6ec46f87490b36 0x14ac13a8b32816f)) (q (w 0x6ec25785bd0b7e 0x2da58bc1b50e8e 0x13dc27a8b1709a2 0x1d242cd875b0bbe) (w 0x24ba05bc1bb11be 0x11a4349843d075a 0xfcc340865f0f5e 0x237c3a4859b0f9a))) (q (q (w 0x35c14a4b178e62 0x1ebc30f89db0cd6 0x11a430e86249643 0xfe44ed8555019e) (w 0x197c5154b419292 0x2c8413b8b410d02 0x13dc58b8a2b8b36 0x14ac29484d309de)) (q (w 0x6ec25788df0e92 0x1cc405b81b50e8e 0x2d060f3881c962f 0x147447184d31559) (w 0x6ec39888df0e92 0x9d45a08b209693 0x134c28e88e31692 0x6ec39888df0e92))))) (q (q (q (q (w 0x9dc57c843c9683 0x177432f8b330d26 0x16fc29383f309ee 0x166c58b8b410b7a) (w 0x6ec25788df0e92 0x1cc405b81b50e8e 0x2c5e27a852895f3 0x2d0c57c4b3386b2)) (q (w 0x1d242cd80b71666 0x1d1c257873111be 0x1bdc36381bb036a 0x2ab413a8b20816f) (w 0x13444718b3b155b 0x8244ad851f0a46 0x12bc46f8749041a 0x2be60dd81b50e8e))) (q (q (w 0x106c5568a1d1455 0x2be457785bd0b7e 0x237c3a4859b12b6 0x8240da8747095e) (w 0x256e39881bb041a 0x2da515c06f0631 0x2de37b86c712b6 0x2282363c8030375)) (q (w 0x174420686c70896 0x131c26682ad0afa 0x6d43a381bb095e 0x256e0f3818e9143) (w 0x1e92556c2ad0ba1 0x15f41c484cd055a 0x1d240dd84af1142 0x9c23d2c1b50e8e)))) (q (q (q (w 0x113c20685d10afe 0xab40da84c7099a 0x5c431048a1816e 0xae41328af984da) (w 0x3542a9854b0bc2 0xf1c1e080f7019e 0xd0c22a4b218892 0x10dc47883411642)) (q (w 0x147c29188a10862 0x2dc3d28209041a 0x1d1c0dd86f7095e 0x14aa3d2c749036a) (w 0x6d43a384af0712 0x168c3d748a18376 0xdf429085df0b42 0x15f42e8437d870e))) (q (q (w 0x2c86227840d055a 0x1d2426384cd06fa 0x6ec450820d0412 0x12744bd847686fb) (w 0x214451582eb05c2 0x13bc39d858d00de 0x132c26384c90a4a 0x6d43a381bb095e)) (q (w 0x259e15c896692f7 0x25ec1c385210f5e 0x10dc21a87250afa 0x824106837d0862) (w 0x1e943a481bb1142 0x238a1bec6f7016e 0x12c11b851d125a 0x11142ea85b30c32)))))) (q (q (q (q (q (w 0x1b1c3e6828f0a32 0x8de0da81bb082e 0x8dc104851f1285 0x1f343638431086e) (w 0x6ec26884d3082e 0x2dc1be859b1022 0x180c58240b78dee 0x5cc597873a846f)) (q (w 0x13343bd8a47056e 0x1cea1bec0eb0992 0x1c921c3c26702e6 0x180c2f6437d86fa) (w 0x1d2c26482b70d8f 0x16f23d2c731016e 0xe1a450c59d07e6 0x1c941c3c58901d6))) (q (q (w 0x1e943018b050bce 0x2dc3a584c9099a 0xdf23d2c7310dee 0x13242fb88690b16) (w 0xadc37b80b70e96 0x1d7407b878086fb 0x21a449a872490d3 0x1324266841710c6)) (q (w 0x1e9415b837d0e92 0x9c21bec0b70e96 0x6d405b874b15fe 0xdf61be877a90d3) (w 0x250e07280e90c4d 0x1c944bdc2c71659 0xdf605b874b06fa 0x14ac0f781cb0cc1)))) (q (q (q (w 0x154411d87e1090a 0x2aec13286250c4e 0x5cc032805d0316 0x1cec21780eb163e) (w 0x17c42c585890e4a 0x1d2c26484cd056e 0x1e9437b84af016e 0xdf40dd81b50e8e)) (q (w 0xb1c1c385f08fc3 0x17c21c3c4c9099a 0x2bfe392858b058e 0x132426687e1070e) (w 0x1f8637b80b70e96 0x2cce2cf82910b7d 0x10643d74b418f5e 0x9942a6823b0b82))) (q (q (w 0x162439d80eb02e6 0xe1c49582b70be2 0x13242668433085e 0xdf44348aff0e96) (w 0x1e943f08209041a 0x133437b80b70e96 0x1d9a05bc1bb0992 0x183c29d8709102e)) (q (w 0xdf63a4804b056e 0x934206828f0b9d 0x35c3b2885d0786 0x2c1429d874b0e12) (w 0x2964392837d0c1e 0xdf63a48731098e 0x295a1c3c1c30f5d 0x16fc20d841309a6))))) (q (q (q (q (w 0xc8229dc59b0f9a 0x16f433183af09a2 0x35c57682930786 0x2dc29d82690e12) (w 0xae415d859b0376 0x166c2ef84f50a77 0x2cb43a5837d0376 0x1bde52c8725056e)) (q (w 0x1d6c11bc2370e95 0x2964392837d0e62 0x714292437d8dee 0xe2459046f78a52) (w 0x6ec1be84c7099a 0x17dc2f447a58e92 0xb1c26484cd0b16 0xa3c41445e98e96))) (q (q (w 0x104420c82d714ae 0x177c27a8389089e 0x12c2ea859b0c32 0x1e942d984450a32) (w 0xadc0da81bb06fa 0x12c49a874a8097 0x1c9426484cd056e 0x25ec3a5404b94b2)) (q (w 0x2964392804b0eb6 0x1a3c20e404b8f4a 0xbcc310437d8cfe 0x1e9619f837c8d1f) (w 0x1f8639888df0e91 0x188240bc41508a9 0x40c06780d5007a 0x2bd4075877107b6)))) (q (q (q (w 0x2da3b8c04b075a 0x1efc131482984d2 0x10dc4ca8a5710bb 0x15f423b48698096) (w 0x53c17084cb098e 0x1c2406b81ed078e 0x1f8402584491052 0x21a42f444c78e92)) (q (w 0x276c08281c70036 0x35c3b381ed046a 0x1dc439288290e12 0x1d2402584c70daa) (w 0x201a263c1bb0fc2 0x132e075803d0076 0x1c222f4c27d0219 0x196432747499052))) (q (q (w 0x16f419d85248ee3 0x21fc52b47e189a2 0x10e4434c5dd0fc2 0x131c025859b0876) (w 0x1d2a46fcafb0376 0x2bec15b88df0d8e 0x1d2439287310992 0xd641ae83108d8f)) (q (w 0x16ec47e81568e93 0x14ec30f8aef0c86 0x6ec05b81870576 0x5ea29dc4c70b36) (w 0xfc27b87718ee2 0x1f642f08a1d04c6 0x35c14982910a76 0x2dc0c38767109a))))))) (q (q (q (q (q (q (w 0x8d40dd84c70b36 0x8dc05bc8290e12 0x21a211bc7310d8e 0x12c2cd8431086e) (w 0x299a29dc1bb098e 0x21fc4958835019a 0x9940bc81e70866 0x162c39280eb046a)) (q (w 0xadc2f885890e76 0x1d2c26484cd0096 0x131c41487090a76 0x29c2363c2370376) (w 0x19c432f86590832 0x79c363859f057a 0x3ac219842f04ca 0x17c42c58725046a))) (q (q (w 0x133415b853b0e96 0x131c11b804b0992 0x2bfa025c8290e12 0x12c05b874b15f6) (w 0x132426688290e12 0x6d43a381bb095a 0x2de3b781368097 0x1dca0dac3ad1579)) (q (w 0x10a44fc41bb8b46 0x152424242378c1e 0x13262778897098f 0xa5e30f866b052d) (w 0x14a2266c5570939 0xab416b453b83de 0x1b1e501826c8cd7 0x1702384c02905d1)))) (q (q (q (w 0xb941e34725882e 0x1cee0e6852a8e63 0x18823a3c57307cd 0x53c0f6474b81b2) (w 0x21a6021818e9053 0x237e1b183590a51 0x1c7247ec0230321 0xfdc2aa497b8bea)) (q (w 0x280e1af88ac87ef 0x1072533c43b079a 0x174434441d863e 0x21a64a1862707a2) (w 0x25b24bac41312e9 0x112421980ff1286 0x40257fc3ad0786 0x10c0c64b0580ba))) (q (q (w 0x2c86074805d07a2 0x28e2543c2c7150d 0xce422a4a398c16 0x2c82596c96d0782) (w 0x192c4348627157e 0x2c860e1852a90d3 0xfcc515833b0641 0x21a41e8835d077e)) (q (w 0xeb412380d5019e 0x2d2621c83209687 0x82c0c881c90139 0xfec2aa823b0cc2) (w 0x5b40428b49087e 0x24cc3158639027a 0x40c34380010c4a 0xbc4171830505e6))))) (q (q (q (q (w 0xd745a183c100de 0x33c434869b07a2 0x2161d6824701aa 0x2760c68abf031d) (w 0xc820e4c1c70321 0x10bc4b683c105c6 0xf441ae8869010a 0x2aa406a80cf01d6)) (q (w 0x21612383ad14b2 0x18ae1e883090201 0x2bfc224801d0209 0x21a61d683c50786) (w 0xf12499c111025d 0x3ac315c3ad0c56 0x2cb6596832095ff 0x25bc2138a290749))) (q (q (w 0x162404a846108ca 0x1bfc09e82c70c06 0x431386391692 0xbcc1f686f50206) (w 0xf242c782f10612 0xd7406780d50da6 0x3ac3ae83ad07a2 0x21457f86f3054a)) (q (w 0x96408789ca9687 0x189c01b8a750466 0x10341f98a210642 0x33c06a8b430782) (w 0x1d741d683d106ba 0x2bfc06582a501d6 0xb8c4e5c0850b02 0x1bf43078aae9443)))) (q (q (q (w 0x28841e0840d0836 0xf242c786f31396 0x2bd24e5c085075a 0x8c416b468f8d1e) (w 0x24ec50088bd0bda 0x12c16382a50bee 0xa540d382bc8463 0x431286710cde)) (q (w 0x15342cf877914ea 0x8c437e81b50b86 0x1a3c20a83c10682 0xf444e58879086a) (w 0x35406780eb0eba 0x91c04286d315fe 0x942042c3ad0792 0x183c33541a78b76))) (q (q (w 0x35417283c48cd7 0x25bc15488e48ce3 0x166c0da83208d1f 0x2aba43cc4390876) (w 0x9c249dc60f0852 0x1982042c0850b1e 0x180c557496f8476 0xb941768ade9397)) (q (w 0x23f600e88fc9443 0x25724f2c5a513c9 0x7c0c8495d8032 0x7140c84adf8032) (w 0x2884578891a9687 0x246e06883ad05c6 0x11e24a8c2b912a1 0x152578c23502a2)))))) (q (q (q (q (q (w 0x11ac5274055810e 0x15525a4c4b509fe 0x8241364b4b88d2 0x104c3414b4d841a) (w 0xc6c20e4b4f8836 0x2d460aa81ec883b 0x16243cb4b5381b2 0x15342de4b558c06)) (q (w 0x2d66301846296af 0x288254fca9f0e15 0x297a510c2e305e6 0x3b405d4b5b89b6) (w 0x29762ed8a5c96bb 0x162423584ff1611 0x175c2778b4a9613 0x2d2e25a846e8baf))) (q (q (w 0x23d25afc39908c5 0x139c0b448f581da 0x2d2e2358b4a96c3 0x1c1c3c2870b0afa) (w 0xb0602582c096c7 0x1e220dec04b0379 0x12c15047898096 0x20e602588388543)) (q (w 0xa723f1c04b0fc5 0x12c40a429d8096 0x1d8e0258762902b 0x23aa158c04b0561) (w 0x12c00448eb8096 0x22f602588bc8013 0x1ed238cc04b0e31 0x12c00747b58096)))) (q (q (q (w 0x4e0258012801f 0x23724ccc04b1331 0x12c14148dd8096 0x1e8e02587a28507) (w 0x174a4c0c04b1301 0x12c42345d38096 0x1c4454387068097 0x5660e58158908f)) (q (w 0x1bac3718b090dbd 0xbcc1e84a878292 0x73426b4b6581de 0x5660ac818a96cf) (w 0x1aba497c59f125d 0x61c0424b698012 0x2db630f892496d7 0x1c3a5b7ca57156d))) (q (q (w 0x4c3424847908e 0x4c00786a096e3 0x18043994b738012 0x27443884b758c06) (w 0x2dde11a8a7493a3 0x288418b4b79827e 0x2125bdc0cf01fa 0x141c14e4b7d84d2)) (q (w 0x180411585ed127e 0xd045924b7f858e 0x17042e181df0b3e 0x2dea5c0c28f053a) (w 0x2dfc38588190896 0x35c3878a3f0dae 0x28fe04283ad085e 0x4c5b4c00f16d1))))) (q (q (q (q (w 0x2e0e36b8b7e96f7 0x6840ce89bb0a4d 0x25d45c0419d840e 0x13b40ce4b81851e) (w 0x2e0416385ed05ae 0xb841ae8b830e16 0x1b5c30183c107b6 0x28fc06b870f0e0a)) (q (w 0xeb45be89d1010a 0x56c26f8470833b 0x6743c04a3f8982 0x16e02d8316833b) (w 0x11ca5c0c20711bd 0x2e16260815b09be 0x273a35ac28f0d69 0x17b416b84cf09da))) (q (q (w 0x2a7c15682c70b96 0x21406b82690afa 0x6743c085f70b4a 0x273e49d8704833b) (w 0x2140ce826913a1 0x4c33b419d875a 0xb2c4f549d18012 0x2a7e1d68b7893d7)) (q (w 0x28925bcc57108e9 0x3c5b84a258972 0x11fc0bd4b718012 0x2e1e06b870488ff) (w 0x2e262f68a73026d 0x23ac0de85890592 0x27b616589ec9717 0x2e2a5c6c0d70e15)))) (q (q (q (w 0x132c4a74b8b93da 0x28925c7c0d50206 0x2ada5c8c58102ba 0x6741f984170836) (w 0x21a25c9c86106ba 0xfcc2248415171e 0x2186430835d01d6 0x218438285f5155d)) (q (w 0x163c1e48b930e1e 0x21a65be819d081a 0x2d725bec08b0151 0x8c31088f50bd2) (w 0x8d454f824f078a 0x17a631a83ad16ee 0x10cc20a8af512da 0x18d6434819d07e6))) (q (q (w 0x1ec47ac1110379 0x2a7e15081250242 0xcfc34d813f0789 0x10fe1f98ab7087e) (w 0x107434885e90d19 0xeb45bb83f3087e 0x21a40ce8b930c6a 0x10fe0688aea883b)) (q (w 0xf1223fc47f0aa9 0x24ec39c45e9867e 0x6742c783c910c2 0x296420e8b930eae) (w 0x107604386bc833b 0xffa31ac1d30b9d 0x1e8c16b468d8b3a 0x2742348c29d0222)))))))) (q (q (q (q (q (q (q (w 0x13cc2944861801e 0x21a60f3817a89e7 0x2b4c4a183570641 0x3dc06a845311f2) (w 0x10d43ae89d1886a 0x2ade1d6819d0faa 0xf0c20780ed1441 0x1d743ea8ab7078a)) (q (w 0x1f560ce83ad086a 0x33c06a82f30c4d 0xeb443c8aff07b6 0x273c38742f3833a) (w 0x176c15d847e90f3 0x21e223fc26304ca 0x163c1e482f304d2 0x21652c87d5010a))) (q (q (w 0xbce385878515cd 0xb941e280190629 0x21e61728af68fab 0x189a4e7c65702f5) (w 0x96255bc0cf01aa 0x13dc2f04ae79072 0x2bd60e5824a95d7 0x182c57bc39308c5)) (q (w 0x2e3e0e381568c17 0x11fc131865714b9 0x8d41d683cb05e2 0x11fe19d83108797) (w 0x3b431388790642 0x2dac1e583d10faa 0x10e404283ad16ee 0x2964076c19d0876)))) (q (q (q (w 0xf0c06888788797 0x10e421d80ed0782 0x2140ce83ad16ee 0xf0448d83c281db) (w 0x8d407687910796 0x2140ce83ad16ee 0x3b65468498810b 0xf320cec2890929)) (q (w 0xf2e1d6875d13a2 0x7bc32bc1cd16d9 0x1f561d688d28f23 0xf0a48dca730269) (w 0x27a438349d1882e 0x29760ad885a93d3 0x1ada546c5030929 0x118456583930842))) (q (q (w 0xe6c35b4b6b88ca 0x207c5244b93872a 0x273c4b64a49837a 0x136c2608470939f) (w 0x2e5e27381bc972b 0x2e66238834d09d5 0xba25cdca8108e1 0x2adc1904b9d8fea)) (q (w 0x11c40198a80973f 0x1344592403388ea 0x108421380129503 0x1f5607587d4964b) (w 0x2e860be85150925 0x29da4ebc2c713ad 0xe540414a7781d6 0x2e8e5668a608107))))) (q (q (q (q (w 0x2e962c185fb0b2d 0xba25d3c2e90fc5 0x10a42304ba982be 0x2eb6137870c9757) (w 0x2da24c8c99111d5 0x2a3a5b4c421164a 0x12c5464baf88d6 0x15a42d48a8d837a)) (q (w 0x107c2128b7a9763 0x2ed602f81009767 0x26ea5dbc4ed0751 0x29cc2f849bb85c2) (w 0x21e41e24bb9826e 0x2ef610385289777 0x2efe20d84130f5d 0x9945e0c1e71255))) (q (q (w 0x135a5e2cafb1787 0xe2456247f78fee 0x2f2625c88e0978f 0x246a164c2c91075) (w 0xa3c3b3483b8b12 0x1f0c41d87969797 0xd1c51486b70b56 0xb1c2f6846108ca)) (q (w 0x1a4634881348f87 0x24aa2dcc5b90785 0x20ee13281e7038e 0x6f25dbc2eb176d) (w 0x1e941e14bcd8116 0xeb45dd47a5878a 0xa3c09240e581ca 0x1cd41e48aae979f)))) (q (q (q (w 0xa5a5e8c7350852 0x2f5613a8bd3838e 0xb5c53982150d21 0x16242f682ad16fe) (w 0x1d54348c2c71222 0xc5a488c6e7086a 0x43c0914a738716 0x2f5e144825296ff)) (q (w 0x9321bec38306f9 0x43c4dc47b38f66 0xadc57d40c5818a 0x26e62d285830bd6) (w 0x1e02578c15515e1 0xab445b47818f66 0x2f663c481328f67 0xb025edc36908c5))) (q (q (w 0xab43c54bdd9402 0x2a2e545899e97bf 0xb5a41fc13b107d 0x4ec53d4be18f6a) (w 0x21340c4810094f7 0x35c075823504ca 0x2c7407480e48313 0x296421d843900de)) (q (w 0x71c36340e581ae 0x213403382b90576 0x3ac3b38b1d15f6 0x9ac38240e581ca) (w 0x7dc10082d681d3 0x139c0de8837092a 0xab445b82370b52 0x12dc235826b0dae)))))) (q (q (q (q (q (w 0x8da45bc6090aee 0x16cc38388a50f0a 0x3a445b88a584d6 0x9ac37648b781ca) (w 0x29dc07288b717c7 0x8d43c040e584de 0x1584304857701ae 0x2294074478181ca)) (q (w 0x1e0453b80e50b0a 0x396137878117c6 0x21340b681511255 0x8d413282630ece) (w 0x26e437f40e981d6 0x394304826f0312 0x229613587108f03 0xb0438e48b78b4a))) (q (q (w 0x9ac38886d70e3b 0x18242bb85cb09ce 0x1e0407282ad116e 0x22de53d86ce8f03) (w 0x160c37f80e91149 0x396072826f0f02 0x2c72074c5770f65 0x74c0b4478180de)) (q (w 0xb5c45c89988f67 0x26e604781bc914b 0x1b9c38eca010e39 0xba41558aa69403) (w 0x11bc238803514b6 0x11ac2be84db096a 0x28062c48a0094b7 0x11d25f1c2e10e29)))) (q (q (q (w 0x2d862be846f16c2 0xba2027c04f0931 0x2f9e0b38be5954e 0xb5a5f4c2690df5) (w 0x26344cc4beb8542 0x285e2be8a1697db 0x2f74150850d1111 0x2f7628684949113)) (q (w 0x11c423782a717cd 0x15f423584db14b6 0x296e24f89c30df2 0x136c0af8be508dd) (w 0x2e562be846b172a 0x2f96090811310c1 0x12625f3c4a70109 0x10d45e8419d833a))) (q (q (w 0x24464888bd097df 0x8c2459c2bf1165 0x2fbc52c4bd18dce 0x24464888a5897df) (w 0x2fc64268b8f0ecd 0x2bea5f9c0d715fd 0x3ac3b3884d1076 0x20ee2d98847046a)) (q (w 0x2bfc52c8435170d 0x2fbe0728bee908f 0x2fd629f85030541 0x1c1c3c2822b172a) (w 0x127c2d986d70e16 0x12b42538a5b17e6 0x2e565f780850966 0x211e5ca860f108d))))) (q (q (q (q (w 0x296421a893b0e69 0x296a5cac0e50792 0x21425684b304d2 0x183413486f897df) (w 0x21425984ad17de 0x1cfa423c847172a 0x28063868a011652 0x244650089110df5)) (q (w 0x2fa4488818717a1 0x16cc3cc87551222 0x20ea072c84701ca 0x211c0728085094e) (w 0x12b44a98a5b04d2 0x211c07280850966 0x12c5ee40e58b66 0x173241dc589037a))) (q (q (w 0x140448748478846 0x138c0de491189fe 0x14f40e7847092a7 0x296e0b58bb69403) (w 0x218254ec4bf1539 0x12d44e34b958b4e 0xdfe1bf8452938f 0x2a625cbc5a9172d)) (q (w 0x129446b4a9989ca 0x2f76175899e97a3 0x173a5f4c0031515 0x2e5e15085cd172e) (w 0x1c0a38b9d16c1 0x2fbe1748b60973b 0x18d442d4bf78006 0x12c456c463589ce)))) (q (q (q (w 0x2fe6258852890b7 0x2c4a5fdc429172d 0x5441254b1389e2 0x31e063840697fb) (w 0x24404782031621 0x2463018796811f 0x235a203c57d1531 0x12a458f48d78942)) (q (w 0x2c462d98b629533 0x29225aec23d16b9 0x15f45cb4a499072 0x2e5e2be8bfa96c7) (w 0x1a423e1c6030f85 0x7ec04746918bee 0x188e0bb8622811f 0x1a3a118c6910461))) (q (q (w 0xed45ae468f858e 0x1a3e300868e8d23 0x1cf25aec46d0b9d 0x254a5fdc4b10956) (w 0xa842e685cf0b52 0x31608980c492a7 0x4ca5ffc1cd0a4d 0x5541274c018226)) (q (w 0x26060dc89809807 0x11ac25b850b1369 0x4940418462936b 0x271625989c48107) (w 0x14f2602c34505d1 0x74e23589c703a6 0x1c1a603c4a70e5d 0x240c0de4c09894e))))))) (q (q (q (q (q (q (w 0x1732158c57f0562 0x1c1a481c5690ab6 0x1c2a605c70b0942 0x8e41274c0d895a) (w 0x2226444878a8473 0x303e16b82190e31 0x4da608c20715b1 0x7042954c13811a)) (q (w 0x16841ff4c158396 0x4321ffc4390766 0x193c1e783fd0c5a 0x29840bd83b50d22) (w 0x79c02f806704ea 0x2bec1328ab3106a 0x29821fec0eb046a 0x296c3ce462d876a))) (q (q (w 0x18b2348c7ef148e 0x1dec52383cf0576 0x3ac348462d81d6 0x23d409a4691886a) (w 0xf4a52dc36b040a 0x3bc1328ab38086 0x30662568524982f 0x1e7435c835f0d59)) (q (w 0x7bc3b2435f87a6 0xd7e1af879d079e 0x3ac5238ab30c59 0x1ab62d381428c5b) (w 0x1e2235cc3eb1415 0x28aa3b2c2cf10e6 0x45c3574ab38962 0x12740cd8492822f)))) (q (q (q (w 0x16e1c6805a8337 0x306e21c83b3079d 0x1f621dac3b50b91 0x24322e4c2bb02da) (w 0x18942eb40ef81de 0x30762be89c6921b 0x74e26d84b503a5 0x1b2a60fc0eb107d)) (q (w 0xb1c4ff4c2180d6 0xb1616285ec9847 0x20ce0b982f11065 0x1272162c5110589) (w 0x3096287818105fa 0x1eac24b856904a9 0x95625f84db13ea 0x1bd2056c0ad0d75))) (q (q (w 0x125e5fd86f90946 0xba2613c0cb0201 0xc28a8b610646 0x2264249899f03fa) (w 0x2d8623584b70b0a 0x14f2614c2b90cc1 0x1eac2b482ab054e 0x1b22155c4db13ea)) (q (w 0x81c4964c2b8716 0x30b60b984c8925b 0x2b8a617c92d0bc1 0x11ac2624c3189de) (w 0x133c0a7847708e6 0x233c295819105c2 0x1be2467c20f00da 0x5ac4354c338c1a))))) (q (q (q (q (w 0x30d61c0832090d7 0x1d42511c60d1445 0x129c3a14c37895a 0x30ee13486d69873) (w 0x224a61ec1c111ad 0x3ac51e876d0bba 0x30fe202842c9127 0x120a620c3890a49)) (q (w 0x136c11b4c438952 0xf9c0708100988b 0x140628088e0988f 0x124a470c55d07b9) (w 0xfbc1ef4c49896e 0x1f4e3e983c29897 0x99257cc16d15f1 0x34c57c8c4d8f7e))) (q (q (w 0x60a627c235019a 0x314624a849300a6 0x314e2b085671171 0xc0a4f7c5a713dd) (w 0x162c0484c55941a 0x3166072870298af 0x150a62dc4e5046d 0x75429e4c5d86de)) (q (w 0x13b446341d588e2 0x3944bb48c785d6 0x2a8e2c58aa298bf 0x31861b4800f0605) (w 0x2232470c55711c1 0x13d42f2488d8ac2 0xbe45274c63886e 0x2edc1e64c658a16)))) (q (q (q (w 0x6407f4bb7915a 0x162c4bd4c678206 0x11d401481a492f7 0x11ac6244c6982be) (w 0x14c5844c498b0a 0xa4c5fe4c6b9692 0x2ec625e8bb097fb 0xf0c01c801d0e25)) (q (w 0x7607f8105078e 0x31b62b3857307b9 0x31be16d82dd07b9 0x1362467c38d119d) (w 0x11d2638c6630d52 0x16745404c73896e 0x263c3ab4c758b3e 0x11d44fb8830931f))) (q (q (w 0xcd24fbc4bf0af2 0x13bc3504c778842 0x5340a488ca98f3 0x5245eb88989197) (w 0x136c60e4bd7836e 0x28b61cd8a2c983b 0xc4263bc42718ed 0x51c1c485251376)) (q (w 0x52400680ec9377 0xcfc23f40ed829a 0x1e3e3c7843c88ff 0xcd263dc25f0ed9) (w 0x136c23b4335876e 0x31f60a681470afa 0x162c1b883731505 0x3443a54a83826e)))))) (q (q (q (q (q (w 0x5e417a84888e97 0x3441d883c298ff 0x320e103818e9903 0xf0a642c3690605) (w 0x51c433483d907a 0x11c42758867829a 0xbe419a899c990f 0x1a7c2c68335893a)) (q (w 0x1bac27784350dbe 0x1c00884ed1586 0x15dc0a68149001a 0x1c00883349913) (w 0xcd60a68149001a 0xf4a469c8d30d41 0x26d418042ed85da 0x5240068bd71132))) (q (q (w 0x322c3b686a09917 0x3400380110a32 0x6c4643476d8792 0x212643c14d028e) (w 0x1db4646c71b095a 0x3ac0068011000e 0xbac3eb84768edb 0xcd446587d789ca)) (q (w 0x13bc27686df0b1a 0xab43c586eb1212 0x103420b86e90afa 0xe240a68147089e) (w 0x44003876d0d3e 0x1b4a3b6c4ad001a 0x225c350490984de 0x17343758bd70b32)))) (q (q (q (w 0x4428c86090f16 0x2f5e2bc800d000e 0x2f5c647c4170dd1 0x1db6206876d0dce) (w 0x113c3b682ad191d 0xba423a476d8712 0x51c003849f10ce 0x2a9a5ebc579029a)) (q (w 0x19da553c609055a 0x323e26186a11066 0xcd2484c06f1211 0x16343ebc49d0fae) (w 0x23c427684ef0dbe 0x10dc484871b095a 0x15f434f878b0dd6 0x105c37482ad01ca))) (q (q (w 0x4420683f3082a 0x5240a3800d000e 0x1e2e3b68389029a 0x5340a481470fad) (w 0x13bc22147d78afa 0x13b434987d70d42 0x1db41c488f10cbe 0x3400880070d3e)) (q (w 0x3f41e344438dd2 0x1154042844305c6 0x110e25683890f16 0x1f5e21b891f0dd5) (w 0x324621888fb0dd5 0x1ba464887d70885 0x1c25680850d3e 0x110e3b6800d0022))))) (q (q (q (q (w 0x3f429288f311e1 0x1a84375843709de 0x3244221858d0b16 0x1e2c22a876d0dd2) (w 0x1c042869f0712 0x110e256800d0022 0x200415c82bb1501 0x1bac50e8431086e)) (q (w 0x442c6858b0d42 0xc423ebc00d000e 0xbac1d8806110f2 0x12e424e892f0cee) (w 0x5142768a81092a 0x28742f08aeb0dbe 0x134c268868314ae 0x1c00888010b36))) (q (q (w 0x12b40a68149001a 0xb8c268876091e7 0x21447988808ec3 0xf72479c4ad0ec2) (w 0x17c42458c9387de 0xb1c23b85590aba 0x26ec37582e1099e 0xd7421b87490a4a)) (q (w 0x11140a6814706c6 0x21434f876d0712 0x44003871b095a 0x3f44ed49bb801a) (w 0x110c3eb89bb11e6 0x12b404284550d3e 0x3400380110e36 0x24243c5876d0712)))) (q (q (q (w 0x322c6478c868887 0x3400380110af2 0x14640728c8d0792 0x1e2e00680070022) (w 0x1f5e40088a11101 0x133c23b83ef11c1 0x5340a384170fae 0xb843c5869f088a)) (q (w 0xd74175831905c6 0x1c6c2568443062e 0xe240068011000e 0x2fc461d47d78eda) (w 0x13b446584c5030e 0x11d434188f10c8e 0x1f5c374857d1922 0xb8c17282eb06ba))) (q (q (w 0x12b418c831705c2 0x5340a385190e36 0x1a7c221876d0712 0x3400880070f16) (w 0x1f5e07181008f17 0x1c3c58aa705d1 0x133c5eb8c409197 0x1db423b84e51912)) (q (w 0x5342bc81471196 0x17f44c2476d8f16 0x248419186eb0a26 0x6c428c84cf09d6) (w 0x1c00886a1036e 0x2f8c23b48cb801a 0x1db464384b71196 0x110c3c5857917ae)))))))))) (q (q (q (q (q (w 0xe240a681470a32 0x35c15986d68887 0xace0a3814b0196 0x35c159857f0dad) (w 0xf7464284648567 0x1db42b580e88edb 0x2e7434f85950b22 0x53413580e504de)) (q (w 0x1c22186dd0c2a 0x278a074c011001a 0x1db41d583c3081a 0x1abc06b83e90b0e) (w 0x110c36e861504d6 0x164600680070022 0x19dc2c888330db5 0x1a840748c870986))) (q (q (w 0x3400385190af2 0xbe456040e98022 0x12dc44c8a0b01da 0x3430a80e90b0a) (w 0x3a622186dd0292 0xba41a783450165 0x76c1a480b281db 0x3b6076847709d6)) (q (w 0x130e2c0849f190d 0x4dc053c0a708c5 0x40416782d501c2 0x20f403780ed081a) (w 0x9a4065867700ee 0x6c428c858104b2 0x16cc0a681470296 0x1c22186dd054a)))) (q (q (q (w 0x19da2c8c011001a 0x542c08269119e 0x1c07485190b22 0x29a2c8c00d0022) (w 0xb54609813718ee 0x40407680e1059e 0x1dc467806f002a 0x6c428c82690cee)) (q (w 0x16cc22186dd029a 0x51c0a582590196 0x3a42c8828f0b02 0x29e0068011000e) (w 0xf9c1a483691339 0x1bc08080e108c6 0x8dc33b85610ad6 0x44134860f0f8a))) (q (q (w 0x15fc214800d000e 0x1b7405386e90566 0x12b438d40a78886 0x34008800701d2) (w 0x212053c0a701db 0x29c36d80e50986 0x1c074871b0a32 0xc02053c00d0022)) (q (w 0x3a464642b397b6 0x130e0088007001a 0x12e4643855918ad 0x29c074851904e2) (w 0x4400384c30d3e 0x164622186dd001a 0x1e54114838d0029 0xb5c276820704e2))))) (q (w 0x20d414782c70bda 0x1a8422186dd0c06 0x3a438d80a70d5e 0x35c0068011000e) (w 0x130c34f88fb0b22 0x1c00680a70d5e 0xe98022 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(14,414374051772104724),(21,120958896783493),(22,990895283188695173),(25,1099005867595169941),(34,118761685328007),(35,792725353370058887),(37,1040433780048076967),(39,74357498236005667501695111),(42,7305658333200229924999),(45,508963937195270151),(65,5192853998051063999343010918858884),(66,8121024599),(71,9076838540038198648975),(72,140204511772897),(78,88255421988844984502124548),(83,12148039793),(86,515036255277526834930159779856),(91,927845988051370128),(98,75566940623001156773642395),(99,14363025563),(100,14429888659),(114,2072663),(116,17114095729),(118,10939670633),(119,47832111587335),(139,8080484637438855118900),(148,9445881521099733426327),(159,224853684822022),(160,68725651152941),(161,1139548160853287132),(162,26643054691),(171,1315075283132653572),(172,722989930008403560089340133380),(180,810742502202318980),(189,10847144907794660253702),(193,95668787273862),(194,126455515504774),(196,5838905385),(202,11879637126),(203,13691822229),(205,9076870067985174806697),(206,628947897750361596845895303334),(211,4612176961917619044372),(214,220455974060076),(218,68727664730189),(221,572019281995743291),(222,102266259734690),(228,3837197513300155637768),(233,76473561187227782035701928),(234,73753182904654541010305165),(236,140753394712749),(237,138554573168781),(244,3355828239),(246,3557064724),(255,927826195701170310),(265,8389353540),(270,1085481871150817420),(280,140204712566946),(283,16980476129),(284,29139474219027),(290,102266662445202),(297,136905171460193),(298,77380587629368028023193768),(310,217707194990636),(317,4612172457768168833068),(321,633901773896676362166604251298),(324,1144046262788087982),(325,9076897086833086128283),(326,1022421581635739802),(331,558479892791279660),(334,12685000866),(336,139100905914530),(341,77380587606848380014919848),(344,77380587498728999716487330),(345,9445746396616090771590),(352,140200551743650),(354,140754602811567),(356,17114292374),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(372,13691822212),(374,51682885623830),(377,633897237842002364171157372980),(381,9076766473647597731975),(384,117661570228358),(385,126457663250566),(400,224306412503116),(402,923326993851793540),(404,1351733),(405,932334193106534532),(407,2147647507),(408,986377388634980484),(409,126457663250575),(410,626472017819391810482799739043),(431,38387527302855832113430532),(432,69826572378191),(435,161084493905996),(446,37480869804610860333277262),(447,436900846203306001),(451,27203708975711765798461486),(456,33853465129440271045066768),(465,261234070107906052),(467,131956429430928),(468,1071984270166769830),(474,6308945939),(477,119861130453138),(485,572010485298946069),(493,5839142982),(495,118761685827734),(498,3285287),(507,441403896880578610),(510,459414994304696340),(511,572007736318550042),(515,140754468946125),(526,810726557068197904),(543,18135842874295424141926406),(545,10939670625),(564,27112816739),(569,129757942939812),(572,314454301247743588044143378436),(575,57180846399558),(579,468430992672219143),(581,131407277514886),(582,75264709141079201391853694),(583,12751913107),(584,29139205685253),(587,131956831748201),(589,8389271629),(609,10939670615),(611,554003234286264358),(612,4685981958661636603942),(613,5838544903),(614,9039976579837755703462),(629,1135039063399170220),(633,4169432591649823129647),(640,9076883579334148350150),(649,1080995317645164718),(650,1144046262788145326),(651,1144045712428351662),(669,4169432579004298559535),(670,73753182904654541010337960),(728,5152356035465265054677792481231003),(732,563017578889846804),(740,69822545518633),(743,1153060608667254972),(745,1013429776952729733),(747,122106193763040056035655730),(756,51132794249236),(758,140754603065534),(759,131401304367238),(773,1139543211977179343),(781,213856219611140),(782,2751725575),(783,213858904293420),(784,218254266122244),(785,57181517258799),(786,222652312633348),(787,224851335888900),(788,9999974468),(789,5838651412),(790,4685932413567103205380),(793,3318043),(794,9445872504003532390573),(799,3318049),(800,3350817),(802,3219749),(803,3252517),(805,3350821),(806,3186983),(808,3252519),(809,1148557009912430812),(811,490925898380771374),(812,216057927548972),(813,213861052039244),(814,68726725246996),(815,216060075294796),(816,222105241501740),(817,224854020571180),(821,139103321964720),(824,671749),(827,756685010740740136),(829,3252551),(830,179771359150084),(831,220458121805900),(832,222657145061452),(833,217709342736460),(834,1134987379439861884),(835,27381252195),(836,26374619235),(837,1476550664),(838,4612109407376003186714),(839,140204243296418),(840,1044962115666583639),(843,3318111),(844,1143994578694602878),(846,1080944183911415920),(847,963850593599782998),(848,1035908187637710950),(849,1008886589873487968),(853,33854018585810625662386222),(854,1139543211977179355),(855,810728206269186100),(857,62126970707985),(858,73752813807623138194727004),(859,1117012568181407864),(860,1153058409308487894),(863,8855473082259450224692),(867,2140029502325107499012),(872,1108003719927611415),(874,62128917159968),(876,544997684566949905),(880,508963935249268753),(882,71939646596776409890603142),(887,9261305965378909757502),(891,508967238012370989),(896,73751411787505791117041685),(900,13691822217),(905,373841655125557252),(906,508963939007627272),(907,37387422310420),(908,633901773675207329297907171490),(909,1116972980930379896),(910,1153061709319946402),(911,1076422440597127216),(914,68727664812092),(920,6174179333),(925,4169432579004164341805),(930,572024229798355023),(931,1108003719122149526),(932,57180980633668),(933,218256615055366),(940,468430992404308006),(941,69827377741886),(942,6308945942),(943,95118830026900),(944,68727060791373),(945,9445881516150924607650),(946,936853736726339726),(947,491573),(948,1148536666665402566),(949,468430990793293846),(951,113260906021007),(952,30829748429675369062522886),(953,572024230469492798),(954,140754603065555),(955,2147663889),(956,8254898198),(957,6308945982),(958,4161183766),(959,71334740735372763992096820),(960,3557105686),(961,1085497814404792372),(962,1067452076055724084),(963,141303955292256),(964,12819202210),(966,3557179428),(967,3542202753600629358668),(968,4095668111361614233652),(969,140202833838296),(970,4464621033075656753200),(971,140754603163894),(972,141295700902008),(973,1139543212446990532),(974,572017632124526614),(975,1139548159779504309),(976,1148557009912430780),(977,102266461036706),(978,4575224925327723184148),(979,136905774579798),(980,136905640345652),(981,1153060609002799292),(982,4686017992406457778224),(983,3320765255823988736044),(984,1153060609606779061),(985,851279296895164548),(986,102266460979345),(987,16980517069),(988,5839028244),(989,69825498669118),(990,1139534415481462938),(991,26642407428),(992,572019281996005438),(993,9408956502255955804280),(995,14698070158),(996,8707709976289488437393),(997,73753035303646265017843804),(998,69827377725500),(999,1099005867595538637),(1000,74357940935341591244529842),(1001,50581561843732),(1002,843863),(1003,1342332936),(1004,4161183782),(1005,1153061709319946478),(1006,104463134507046),(1007,104463134531622),(1008,4612235519711716900941),(1009,76171329727821077353693380),(1010,109414628261968),(1011,3837233538248413872133),(1012,104463672172686),(1013,11207589910),(1014,4026966052),(1015,69825498636358),(1016,140202498285778),(1017,16980336855),(1018,1139538264241840292),(1019,4132561606655657492524),(1020,6174449700),(1021,62128917282833),(1022,130300651741276),(1023,468427692728123400),(1024,69827377856604),(1025,62128917299292),(1026,76473634987712128990462130),(1027,47833453740054),(1028,8523227183),(1029,90713266470932),(1030,62128917299232),(1031,68725987008565),(1032,68727664902241),(1033,12818227238),(1034,112163542253718),(1035,53331683287072),(1036,62128917282848),(1037,9445818464106941382829),(1038,62125628530726),(1039,1148555905367113890),(1040,508960088904769544),(1041,62128917102633),(1042,109408991060009),(1043,3557081110),(1044,11073396756),(1045,9003056067342384013476),(1046,62128917299217),(1047,633897239908289908056563515444),(1048,1121526065158439108),(1049,6912925737),(1050,4026966036),(1051,140750106255527),(1052,103915996954786),(1053,631419546256495266526410383522),(1055,53329065590801),(1056,8892402627796626964589),(1057,563017029805252677),(1058,4132561614353581309996),(1059,9445872513900344991932),(1060,105011884277870),(1061,120958897053836),(1062,434212),(1063,68725651308604),(1064,57179973926953),(1065,53332488224785),(1066,9445872497403442266260),(1067,9003056067342383816868),(1068,11275468809),(1069,508967237542346793),(1070,218257219272708),(1071,53331817504836),(1072,981897982156013608),(1073,68725987065888),(1074,963849490866184201),(1075,134155989524643),(1076,10847144917140509089798),(1077,12819161110),(1078,140754468331687),(1079,62125158744081),(1080,896278454763593736),(1081,936845491127328910),(1082,563000534983155732),(1083,6510329873),(1084,405366852047486982),(1085,1130537662727880868),(1086,72543814246061062355009672),(1087,563017031214342189),(1088,4649007398023202455628),(1089,74356870952116175569748135),(1090,68727060832288),(1091,68725986951200),(1092,9408979022453518598306),(1093,2751643668),(1094,1130522268155822230),(1095,9445818464106941358256),(1096,1040454673789214919),(1097,572014334193623110),(1098,140201625510042),(1099,572024230469492830),(1101,990895283725566097),(1102,1108005919353659590),(1103,38387527064138660698177552),(1104,68726725271643),(1105,1121524412400402484),(1106,77380476912845098375856290),(1107,9003096603038974386349),(1108,495453140528185385),(1109,50583038468167),(1110,69827377872990),(1111,9076870067985173766183),(1112,508963937061052424),(1113,137451571470517),(1114,9076843046387409543207),(1115,9371594577066536017940),(1116,1126004373065261234),(1117,1099002567047020653),(1118,9445872480910767833233),(1119,1153060609606951100),(1120,218255205761028),(1121,572025879736934494),(1122,1108016365720617126),(1123,5030646720749089049756153724919879),(1124,9003056067339632058501),(1126,1085494518219325606),(1127,614092012815738930976992337937),(1128,9372026932528314458153),(1129,69518621680665624408899606),(1130,3837206520499141869576),(1131,4686017992406793510960),(1132,626471412470813050467133530206),(1133,1071971074416623761),(1134,1148550411634221218),(1135,508963938873499696),(1136,134704671678662),(1137,69827377872958),(1138,77380661402831871288901794),(1139,1153061708849176598),(1140,1153061709118619835),(1141,9445881518895878471842),(1142,1116994974048518160),(1143,34088216174613),(1144,307043285955930541509908742220),(1146,95669055668379),(1147,507923),(1148,69825498669088),(1149,17114833111),(1150,468412297619251205),(1151,47833453936662),(1152,50581695807508),(1153,1153060608063275196),(1154,104463672156295),(1155,468430992672604201),(1157,936845489248206981),(1158,2576145827663837384786050971385860),(1159,1144034165945630846),(1160,8892407130847169839230),(1161,1067415241476603984),(1162,140754602655920),(1163,118210251858055),(1164,792728651904958600),(1165,1080995317645033626),(1166,2751725590),(1167,17114833142),(1168,4685981960860727042128),(1169,98531217821735768159494183),(1170,1747430194417139756),(1171,66800715545551981398753420),(1172,27203708975711765798486060),(1173,567488191758975020),(1174,140750105337905),(1175,68726054076475),(1176,68725651243067),(1177,104466155225230),(1178,1148555359906619582),(1179,1117010915222388856),(1180,69827176046639),(1181,139104865755350),(1182,9445876983410548113534),(1183,140203907317936),(1184,1297089471992569865),(1185,224855966539780),(1186,468430990793490473),(1187,3288719382),(1188,2751725573),(1189,468430992672809039),(1190,77380661380308928101482672),(1191,3320765255821505380356),(1192,8523595835),(1193,77380587606848379209236642),(1194,572024229395554336),(1195,108312969494662),(1196,2751725588),(1197,3837206520499544596488),(1198,468396903785209861),(1199,118761685434439),(1200,118761684787223),(1201,572024229395554366),(1202,1144011620587798544),(1203,8523726907),(1204,1085481321462112396),(1205,1085494518219399313),(1206,224306882388046),(1207,222104771739692),(1208,4132561614353581310013),(1209,76473450268042321884119185),(1210,8389353532),(1211,981902380337037398),(1212,1148553160883462334),(1213,1148557008301646014),(1214,6174761028),(1215,1139547059999326328),(1216,76473561164703736450613410),(1217,9150557956290238251128),(1218,17181958382),(1219,1153054008510218385),(1220,936845489248256133),(1221,8154384215269987958924),(1222,1153060609002537147),(1223,76171514199764857609224289),(1224,9445881518900374765730),(1225,1824027674583752780),(1226,1783495277937418316),(1227,1080987069898653895),(1228,132503634845858),(1229,120409140920460),(1231,74357498236005667501834374),(1232,77380661420849021933371598),(1233,8523368657781697724548),(1234,990904630581035153),(1235,936845491261546636),(1236,792713258406576263),(1237,1144046262788169902),(1238,15053002578593220976646),(1239,468427692862636064),(1240,31131979902594524645572612),(1241,5172623572859092951346104903368742),(1242,140204444541135),(1243,131407076188294),(1244,837764099563708551),(1246,1134999471584419880),(1247,1099002564899086405),(1248,62129319985231),(1249,126455112474729),(1250,131952670613609),(1251,1099010816069132452),(1252,136905037242564),(1253,1148554259522617558),(1254,815243901531111464),(1255,252569087896788934609271578630),(1256,68725986967572),(1257,69825297104934),(1258,140204713124030),(1259,17114808569),(1260,62129386848273),(1261,6376087572),(1262,131404458352765),(1263,139104395952316),(1264,1126036811544150194),(1265,136904298954968),(1266,17114833116),(1267,67076786634805),(1268,9187289257670024634420),(1269,140754603090095),(1270,140754602549398),(1271,1153060607593504956),(1272,1153054010859290769),(1273,1153061709118578919),(1274,1153060609606951132),(1275,75264524619575474135564420),(1276,140754468831452),(1277,140754468872412),(1278,132506252443856),(1279,1153061708514320574),(1280,73753182904654541010378920),(1281,572025878461669447),(1282,9335178535359059959996),(1283,1153045214162182289),(1284,9445854496203099398360),(1285,140754200355032),(1286,1108004270019068039),(1287,140752589619405),(1288,118761685901447),(1289,1108012516356276359),(1290,9187577559523157352663),(1291,1139543212446990500),(1292,77380661420850671200813262),(1293,138003206561927),(1294,572025879736934462),(1295,9445818464655153545404),(1296,405371799984447506),(1297,9335137998565172445353),(1298,1099005315826131108),(1299,1148538865957093530),(1300,1153061706366836926),(1301,57179973910569),(1302,123709555318929),(1303,1135039063399170237),(1304,1126023616599310490),(1305,1108005919353659527),(1306,936861434247258248),(1307,1085480221950484616),(1308,139104395993269),(1309,74357424381469331744735366),(1310,5839044670),(1311,1099010815397568681),(1312,1108005919353659542),(1313,1139543211977179324),(1314,9335178535360133562461),(1315,51682885287958),(1316,1148517422460141730),(1317,1144046262788145329),(1318,5839044630),(1319,9408911461862038323398),(1320,71939646596776409689276550),(1321,1837528577726980174),(1322,9408924972660920205478),(1323,4685878361574743728172),(1324,770135),(1325,517521505343009488080813179022),(1326,1139538264241578153),(1327,139104396083420),(1328,30829305680793252013326340),(1329,68725986852924),(1330,131956831363177),(1331,572025877991931983),(1332,1148538315999994054),(1333,563017029805056045),(1334,9003029034199143522468),(1335,140754468831459),(1336,563000534513369133),(1337,468427692258238472),(1338,47834259144711),(1339,8523620439),(1340,129757941899301),(1341,53329065574417),(1342,1139538264241643693),(1343,490949539357368390),(1344,37783101318059662709833774),(1345,1148536116372553878),(1346,68725987008532),(1347,89618654298214),(1348,67076786708530),(1349,609138741206458775317888958598),(1350,4990069519723467428909853051265186),(1351,1148554810352263394),(1352,1062977068562980997),(1353,9445854497302812434648),(1354,563003283762225172),(1355,633902075796053850299794063534),(1356,544992182982221832),(1357,9003074085040837722309),(1358,139104932995260),(1359,9335043388883439091857),(1360,628949711360505988119847665819),(1361,1148557009174143191),(1362,140754468692149),(1364,5838807060),(1365,14832672933),(1366,1139548161054703836),(1367,1153057859149988054),(1368,4094124070),(1369,62127776235561),(1370,6644531220),(1371,27447697414),(1372,1148538315932745878),(1373,5838782483),(1374,68727664689229),(1375,1315079681783144452),(1376,9187491977934352736390),(1377,140204713124078),(1378,68725987065936),(1379,37783101318053064498905094),(1380,1148536116573946006),(1381,140753663434957),(1382,508963937866604583),(1383,69826370846742),(1384,38386900045993434027507756),(1385,53332622811168),(1386,1117024657037074513),(1387,1623493642813708484612),(1388,508967238012510256),(1389,136905774579814),(1390,1008926177124515936),(1391,468400752277233669),(1392,495453140527923222),(1393,495453140527947798),(1394,1067450426050068584),(1395,73751153519583464705507476),(1396,69825901010991),(1397,572024230469156911),(1398,4686035995808173105205),(1399,4686022496006420889679),(1400,38385534833790349327089670),(1401,8560329705974398263431),(1402,490925348289396781),(1403,1153054010859290831),(1404,2140020493476518051844),(1405,5838979125),(1406,609138438938087850119192182918),(1407,712724),(1408,1099008067021586636),(1409,9076870068535266394151),(1410,22541464928263),(1411,8389492827),(1412,140203907670182),(1413,9076870068535266394247),(1414,57177826205732),(1415,459421593857802316),(1416,9334935305787561263156),(1417,34156250045217882449068076),(1418,56629010014249),(1419,4685981958660092977200),(1420,1108020212937572502),(1421,62129319575593),(1422,3556950024),(1423,468430989316923400),(1424,4169450606598088532013),(1425,4685981958111477760041),(1426,123709890871443),(1427,56628405936150),(1428,56630687735849),(1429,68723436593172),(1430,15052980062794375872544),(1431,9445881521099197178046),(1432,6308945958),(1433,68726724976693),(1434,69827377856572),(1435,14160723988),(1436,74356907868128912960397353),(1437,468426593418207273),(1438,31131979916107522685370389),(1439,222657547345936),(1440,309517654139239919536151314476),(1441,4021858607171692167176),(1442,67076786634771),(1443,57181517193252),(1444,140203907670214),(1445,1099010816069132484),(1446,1783487578738401321),(1447,217711691669582),(1448,29139809763333),(1449,3557105669),(1450,140204511650017),(1451,68726725247027),(1452,140202833838288),(1453,16980517084),(1454,9445872504552885289125),(1455,1153054010859290829),(1456,628950013702623344568862933160),(1457,1153060607593136290),(1458,5839142919),(1459,1639371844329504829),(1460,8302030241950336450612),(1461,9445849990953130721400),(1462,274751466596843564),(1463,29017724957491957525372972),(1464,1135026966690889852),(1465,1035947774888738918),(1466,141304357847136),(1467,47834259169287),(1468,1099005865582026916),(1469,981897982156111924),(1470,792729751416569992),(1471,120958896726156),(1472,797199263431647311),(1473,1148550408211603508),(1474,132504305901737),(1475,123157382692885),(1476,9445881515601101832342),(1477,9445881515597209288854),(1478,131953475846165),(1479,1315084628981489668),(1480,127006747828393),(1481,9150598490336890331256),(1482,9335183018066892357672),(1483,1153060607928680610),(1484,623995533130310265680986210468),(1485,9003056067341846872196),(1487,405366852517273606),(1488,42207978933214922353554034464015065255),(1489,2292169807571370176393482675994628),(1490,9408961008055076266200),(1491,76171329727821077353693316),(1492,112163407863973),(1493,140754468741336),(1494,98967388880948),(1495,140204444623079),(1496,626473529050466815860102471842),(1497,9335065932723052249140),(1498,1476558855),(1499,574473999819390250738065793106),(1500,77078245480486929828397206),(1501,3320783271319459479558),(1502,797199263834374224),(1503,4612104896077579534380),(1504,567488191758958631),(1505,4648863266889791799318),(1506,38084373326078362148765718),(1507,68727060832350),(1508,1108016365720617129),(1509,1548341),(1510,837764099563724943),(1511,120956212314173),(1512,4685981960860659482665),(1513,558479892791279653),(1514,558480992504234021),(1516,94568872886422),(1518,74357498236005665488289863),(1519,140204713083100),(1520,9445588753035067408529),(1522,66498521056200662296199208),(1523,8121016407),(1524,609138741206458775317888958597),(1525,9445872480910432387234),(1526,9445872508948784226466),(1527,76473118397801174584852612),(1528,160532254752772),(1529,712757),(1530,5192923329041194570895913798467746),(1531,76473118397801174584852615),(1532,508967236401496105),(1533,131956831232041),(1534,562979093835259945),(1535,4169459613796068098093),(1536,14698397846),(1537,238718270792957957),(1538,14027366532),(1539,1035951067718557792),(1540,1035926878462746676),(1541,8855473082259047522356),(1542,1080962874736451636),(1543,633901773675207330398156898449),(1544,797199263834374241),(1545,113812205387921),(1546,508963937866588197),(1547,51682885386247),(1548,544997684701659216),(1549,69825095983126),(1550,139104396042404),(1551,53332152754193),(1552,136349106503689),(1553,140754603090127),(1554,9076838540037728886919),(1555,9999400968),(1556,1819524072674279468),(1557,1080943082923106385),(1558,4685981958661636603945),(1559,9445579712296412626993),(1560,4685981958661636169750),(1561,1157564203730337832),(1562,1837521980321570894),(1563,1144046255204147305),(1564,1144040757646008425),(1566,38387859393796452441759781),(1567,1135030266232406171),(1568,508967238281003105),(1569,4464607518428148318249),(1570,16980517089),(1571,9076766473646992687112),(1572,136905171460294),(1573,1117015867320221846),(1574,218256413868036),(1575,14646976032443782733845),(1576,74357719601440902301991080),(1577,135802438254779),(1578,74357424381469331744735431),(1579,140204511600855),(1580,139102583685172),(1581,16980385997),(1582,77380144848943670346965168),(1583,1139530566855147724),(1584,1035947775090065607),(1585,572019281593229374),(1586,9408884439714182652111),(1587,2147663877),(1588,73753035303652865040760965),(1589,140203907670151),(1590,118761685827763),(1591,74356907868102526896226436),(1592,4575283464424686731308),(1593,9187577554025196322980),(1594,4612240023311276949550),(1595,123709890871459),(1596,69518621680665627093508207),(1597,463922444504653863),(1598,139104395755683),(1599,60480119693319),(1600,6174449683),(1601,797194311400996872),(1602,126457864577158),(1606,9150242659781672050775),(1609,9150693069228003180742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595794,get4 s2595794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc2dd8aef15d9 0x4400380ed014e 0x3a4375859b001a 0x99401d81008b23) (w 0xec4011847901ce 0xa442c883c3078e 0x8d43b3884d01ae 0x1abc375859b10fe)) (q (w 0x4400380e9014e 0x10941744479801a 0x16462be85cf08ee 0x1584292833518f1) (w 0x118c2e683771356 0x164426784e50852 0x5340a38767051e 0x3a4375857d036e))) (q (q (w 0x1abc261869f01da 0x29c0068011000e 0x183c28c84430dba 0x110c36e84790dd2) (w 0x76c5e785be814f 0xfa41ee40e9899e 0x127435040ed8b0e 0x99c27684ef02d6)) (q (w 0xb7c1f380e1159e 0x6de05382dd05b6 0x170219ac58d0d41 0x134c63a87af0826) (w 0x11e62c58c6e8887 0x1eba261c41b0ec1 0x152413f81c51382 0x1e5444b852503ce)))) (q (q (q (w 0x9fe25684ef0992 0x294c0c387fb0421 0x196433184c50cce 0x149426781c508de) (w 0xb7c28c838915b2 0x128427780a705b2 0x155c21b871b0d42 0x161c2c682bb0572)) (q (w 0x164603582108993 0xd743338851062e 0xd0c0e28b6f0cb2 0xaec15c85250f2a) (w 0x1b761f984a109de 0x1db61c1837b0f1d 0x19da36ec3f30dba 0x1abc454878b84d2))) (q (q (w 0x276c4be80d7060a 0xf241c1837b0f1e 0x35431247c58942 0x270421e483d819e) (w 0x1a5c41e89db156a 0x14943ca81c50cc2 0x132463f86dd0f8a 0x128415d82b90792)) (q (w 0x1a8427785870e36 0xc2424144c98b1a 0x1a5e1e38ab50202 0x1a5c06b82690d5d) (w 0x1abc06b87a48d2f 0xd0c22747c584d2 0x1f141c4852504fe 0x15242a585a11382))))) (q (q (q (q (w 0x30b446188970cee 0x1a8425084ef0992 0x9fe2c3858d0e36 0x21dc3fd843714a5) (w 0x28ac3f387be8993 0x844618817300de 0x196433186670992 0x2b6429281c504da)) (q (w 0x1f12264c4ef0712 0x15242a585a11382 0x1a5c36e88c3112e 0xf9c0708c310cee) (w 0xb7416d84ef0992 0xae413f80a70792 0x2e8424c44c98576 0xb6c16f85190972))) (q (q (w 0x1a5e2ea80a70656 0x191400081710139 0x1604467813d0c72 0x35c06780d50d5e) (w 0x19dc03781010206 0x14641f380e10d2e 0x9fc05382dd05b6 0x111464940018b1e)) (q (w 0x191654085bc8c73 0x29c16e82db0c71 0x12dc38d800104fe 0x7f428a4001893e) (w 0x431cc4990926 0xcac16d82df0a32 0x613f85d5014e 0x1a8433b84a50991)))) (q (q (q (w 0x9ac35b46978002 0xc94198832b0d2e 0x132234bc269014e 0x132600086a10942) (w 0x19da36ec4a51859 0x384132817304de 0x9fc16e82db07ce 0x132435b80010d42)) (q (w 0x29c19283310656 0x634b86af046a 0x3843be826b0d5d 0xb7416d858707ce) (w 0x6da13fc001014e 0x178427786a10b1a 0x5cc3c544c98002 0x6dc2c682610d42))) (q (q (w 0x1326264854d0002 0x127c25086390d41 0xcac16d82df0a32 0x17542508335014e) (w 0x2eea13fc27f0e36 0x5e41ae88f701ae 0x152c2d087d90906 0x1f042f086af0a92)) (q (w 0x163435084ef0992 0x6da13fc27f0002 0x1f62000c27f0002 0x9120dbc49d02d6) (w 0x17f42c5826b11d2 0x29c16e82df0aea 0x9fe00086990b16 0x14641ee85950fc5)))))) (q (q (q (q (q (w 0xb7416d82d905be 0x169405383250b16 0x9fe000869904fe 0x1a6413f855913ad) (w 0xf741f7827f8002 0x162c05382dd05b6 0xcd622280010d32 0x9a416b8bcb0d5d)) (q (w 0x2f820d0c6030342 0x233c28680151072 0x68433b8271098a 0x2442d685590a32) (w 0x12b430182c70bda 0x9fc38d833515ba 0x29c198832b064a 0x5600086990b16))) (q (q (w 0x156400a88fb0fc5 0x146419a8add0122 0xcc419582d905be 0x1a642c580a7064a) (w 0x83c29540018002 0x3ac4bb4015871e 0xcc419583250002 0x12dc46941a1814e)) (q (w 0xb7c28c85790fc6 0x25dc07283ad05b2 0xcc4192832b0002 0x9ea0d0c1a1014e) (w 0x1494295814103ca 0x684646427f8b6e 0xcac192800112ee 0xf42000c0a70662)))) (q (q (q (w 0x12c43a641a18a96 0x237c27a88ac866b 0x132620b875687a3 0x16de1c0841908a9) (w 0x992280c2f90a01 0x184c549469795f2 0x2cc1b680a88f17 0x1f9e5e1877c8f8b)) (q (w 0x21de07880f30d31 0x40a44cc36f07bd 0x267a465c05f007e 0xbe41ee404f809e) (w 0x30c08e48d38b1a 0x1b942a240bd817a 0x1b961488af88187 0x2d2a474c4b31619))) (q (q (w 0x23ce2be8c1d1752 0x11721bec37b06f9 0x31ca308c3930c22 0x28ba484c57908d6) (w 0x704128499d854e 0x2b6c24649bb8386 0x30416d448d88d6 0x13042a340c18062)) (q (w 0x2dea517c39909ba 0x22d41e94a53868e 0x11ac2c280eb1662 0xe4c5b448b5896e) (w 0xe545bd4a938732 0x13d45df4aa78736 0x2e7641986ec95b7 0x108c5bd85111585))))) (q (q (q (q (w 0x1dfc3d084070542 0x16942ea86d70b1e 0x23aa203c70f0be6 0x139c4ea8ac30402) (w 0x1c3c2f985830dae 0x108c5bd4407880e 0x1dfe1b584648a23 0x1514447839716f5)) (q (w 0x1f41ce821c8f43 0x14263d0850916f6 0x268c07980f118dd 0x2b0e1568a9c8f43) (w 0x21c45b04ba18e1e 0x101c0378ba10e16 0x21c6387826f0dda 0x1bb438384ab1225))) (q (q (w 0x101c38886bf04de 0x2a74385838910e2 0x2c7a489c70f055a 0x166442482d7040e) (w 0x2a7435f89130b96 0x1c1c25584070e22 0x182403782ad10e2 0x9bc37687a90e1e)) (q (w 0xe4c1cc8b7a880f 0x212662c870e8f53 0x181c42483e91755 0x101e38784070e0a) (w 0x1afa424c3e91415 0x282c18148719416 0x2a9c1db8a0d01da 0x83c35e8a0708ca)))) (q (q (q (w 0x12c430a85870a52 0x2a761bb84649227 0x9bc37688711225 0x21c63858615153a) (w 0x11944f1836914a5 0x179c3ba85ab01da 0xfa443845e78c2a 0x122c07648718a32)) (q (w 0x122e1f4856b1436 0x2e94245877f1341 0xfa42c386150af2 0x122c25f8ba48917) (w 0x18542f385791416 0x228a245c3e90b0e 0x18542bc859710e2 0x1c0a2f3c3e90b0e))) (q (q (w 0x9bc38385e7173a 0xcce1b883328eff 0x101a438c35d0f1d 0x1c1a451c389158a) (w 0x1bb43868833116a 0xb5a45ac70d04de 0x143414e89139822 0x13b425888330e0e)) (q (w 0x17f436b82c70bda 0x1c34381826f0dda 0x2a7614e82d694a7 0x2dec01984210249) (w 0x2b160ed84e903ae 0xba4213834508c5 0x2b1423889c902ca 0x15e420385b30582))))))) (q (q (q (q (q (q (w 0x17f423584b7136a 0x59636b850d053a 0x109c09180c70515 0x76c0e881bd09d6) (w 0xa740b282d71402 0x12dc235848d0a1a 0x1b5c2bc88330e0e 0x160c2ea84070b66)) (q (w 0x9bc37687030bfa 0x146452987050e1a 0x294e11d8af882cb 0x1c2c5d788330e0d) (w 0x1c0c13786ed02ca 0x1b5c34741658e1a 0x17b2562c70d0b06 0x2fe258fc70d0bfa))) (q (q (w 0x2d86276870b071e 0x1af43da85ad0bd5 0x9bc3768b1f16c2 0x2b142fe85830dae) (w 0x1c340b2848b0e0a 0x1c92562c2c7040e 0x17ac16b8599051e 0x1c142fe8583058e)) (q (w 0x1c3420381650916 0x164c3484165958a 0x20cc38381650e22 0x282c386826f0dda) (w 0x9bc37688330e0e 0xaec5b6448b8e1a 0x200c38545938572 0x1c0c2c385790f16)))) (q (q (q (w 0x101a562c70d0916 0x133c29e4b1f882e 0xe242588525035e 0x267c276836f0a2a) (w 0x12dc23582530e16 0x161c3d080030f16 0x1bb424587030dae 0x15e4386816504de)) (q (w 0xaec3224b618e1a 0x1c2c35f85e10572 0x10dc5b085790f16 0x161c58f8ac50862) (w 0x1c442cd848b0e06 0x122e386840702ca 0x22c322c1130269 0x8bc4c3829d0a12))) (q (q (w 0x4ec35e45098dae 0x142435e4ac58a12 0x105c3098ac510a6 0x1c34203848b0b2a) (w 0x1d941ce8b7a8917 0x1ec4b4812b0226 0x142616786d70f12 0x38c0738879078d)) (q (w 0x142408e80cb0202 0x10c4166806f00f6 0x122c36b8789086e 0x1bb43868407082e) (w 0xb360b28711175a 0xb3435e813b10a5 0x1d6c3868407082e 0x594388848b056e))))) (q (q (q (q (w 0x1782166c70d080e 0x101c2cd8a1d13d2 0x16f426884d314ae 0x10c420384170b36) (w 0x14aa245c8a3086e 0x122c3884509841a 0xb34385870d02ca 0x122e2588508859b)) (q (w 0x312424a80530565 0xace2c284b708d6 0x124c24a80530329 0x142630a884880a7) (w 0x1c4416685e70e09 0x2a822f3c70d02ca 0xa2462840c7818e 0x4cc09a804f011e))) (q (q (w 0xdcc02781309093 0xb0c62885150512 0xa2c2d848499092 0x11ac06388488b63) (w 0x179c2d98579096e 0x1dfc2c2826f080e 0x59438882cd0e0a 0x3d440a48498e1a)) (q (w 0x1d7c002899f0f12 0x21e448489f7006e 0x32c06783c105c2 0x11ac1d684bb1552) (w 0x1854565858504de 0xa740ea81228ebf 0xacc23185030a5a 0x1bb4063875f081a)))) (q (q (q (w 0x12ec2bc846b04de 0x22d421c843b1092 0x1dfc2c285e70e06 0x1c4416687050c2a) (w 0x1c3420385b302ca 0x12cc04240c78dae 0x86c1508bec82cb 0x86e2c6850083ab)) (q (w 0xc0a166c13b0209 0x140653484bb9466 0xf7a296c0f10d5d 0x17c31045e798c2) (w 0x8a4054475f80ce 0xcac138807900e6 0xfbc1ef80f101e6 0x1c1436b813b0d7a))) (q (q (w 0x11542c7836d06d2 0x3164222840d06ee 0x1dfc21487048eff 0x136c47986ec8eff) (w 0x1442424cc090966 0x1152288c3470efe 0x1c14206877f86ee 0x13b428d882e90a7)) (q (w 0x1c4440088e3099e 0x127c15b82c705a2 0x6942a987ea8a37 0x37c06580310786) (w 0x38414e80bd023a 0x4cc05180a50116 0x1b5c114851b026a 0x214c09d86bd093e)))))) (q (q (q (q (q (w 0x10341a3842d080a 0x28e38285110e1e 0x28e05184b30dd9 0x2965a48c6b0601) (w 0x28c2568a930e15 0x2f6196842c8147 0x14441a3851b8742 0x214e4698b68905f)) (q (w 0xda424984b904e1 0x15bc1db8b7b06d6 0x1634417845710a6 0x1c0a417c58f068e) (w 0x28c4178853810a 0x154c1d88696905f 0x11ac26688ce8d2f 0x83c036818f02d6))) (q (q (w 0x1336385858f0dda 0x27ca451ca93105d 0x12d454848b58c02 0x1e8426782e10dda) (w 0x1c44400831110a2 0x1b5c1ee82eb116a 0x100c20083ef0b1a 0x103438780a3105e)) (q (w 0xd1c216858f06ee 0x1a3a200c8a30a22 0x113c21a87110b12 0xddc36b84010e06) (w 0x228c382882f081a 0x100e48d85f08803 0x321402880870261 0x164c0658900905f)))) (q (q (q (w 0x1e414781cd023a 0x1c4419887cd1002 0x29a407080f101e6 0x10141f7882f07be) (w 0x4ec35e839716f6 0x11142c783470dae 0x1444387840108aa 0x1c12417c40d06ee)) (q (w 0x1da2417c82f1526 0x24b429447698eea 0x1f3435f8a1d051e 0x31841b587690e22) (w 0xddc22c842116f6 0x1c2c0518347081a 0x1c3c2008707105e 0x20bc1a3851b0a22))) (q (q (w 0x115c28d44018a22 0x14441a3882f0802 0x28e06380a310a6 0x10061b583690ed1) (w 0x1c720eac60d03a9 0x23ec38844598b16 0x11662fb84588a23 0x217a28dc201172d)) (q (w 0x12d410d476985c6 0xc6401e82f68437 0xde422742f78622 0x1e44456482f886e) (w 0x1d6c3e682750b7a 0x1cc48547918b36 0x11ac25c8af290bf 0x35438983c09147))))) (q (q (q (q (w 0x151c3008516916b 0xb1c48248f38a82 0x240609d86bd01e6 0x14b2063c58f018d) (w 0x49c054452d81e6 0x1dde09d8776824f 0xe2450e8c6311e1 0x1eec383870b0d7e)) (q (w 0x246e04380ae9217 0x8643da829d1095 0x25a62d589a09097 0x17ac14182010fb5) (w 0x3cc17d42838b4a 0x16963af868285f7 0x29724d0c2010a29 0xba24f4c46b0972))) (q (q (w 0x7b2017c02f069e 0x124452ec0d30036 0x1ed415f89328923 0x63c0b588c4857f) (w 0x28ac18a852105d6 0x402290c06f0962 0x307437148c590b2 0x229a499c147014e)) (q (w 0x434e48a78b02 0x1b8e05386e28d3b 0x11da402c3b71009 0x29a62c0816705ce) (w 0x29b62c0816314d9 0x2a4606d80dd0d39 0x1bc2549c02f08ed 0xcd437d4af381ca)))) (q (q (q (w 0x1ecc0924335938a 0x214e429870c8f67 0x272258fc0e50e51 0x1a321a7c353069e) (w 0x195a1a9c3af0826 0x2d862e0868d84ea 0xf3c0f3854b0b7a 0x2da6075877b1662)) (q (w 0x136c5a58aab1839 0x15a42d6883a9557 0x123625b848c973b 0x2a1a5d0c55316c9) (w 0x962053c0a7094e 0xefc36b85810d6a 0x51c0a580cb01ae 0x9920a6c2e1029a))) (q (q (w 0xf1a35ac26310d2 0x11041a948b5916a 0xa5413a8279143a 0x12b4042838904f3) (w 0x9e21a9cb0709a6 0xd4c18b80fd1032 0x2c1c2ce84d30b82 0x1a6c2568085063e)) (q (w 0x9e641e866f156e 0x1ac0a08acd0421 0xc5c42885290912 0x9e4190837b09e2) (w 0x19a455b8761095a 0xcf453f4141907a 0x22b213cc47f1002 0x44409a435383de)))))))) (q (q (q (q (q (q (q (w 0x11fe63e86e28883 0xb12334c6011845 0x11ec24642c58c06 0x3060a380c0891b) (w 0x74a34dc5790f15 0x15e412a41d38afa 0x1d862b08bb084ab 0x2e2a3c5c58d0f41)) (q (w 0x183415547a18dc6 0x29fe25488a88557 0x8e2543c4ab168d 0xdb452d4239819a) (w 0x2d1e2528c3094b7 0x1c3a467c187119d 0x7642374b8b81ae 0x2416d8b4883b3))) (q (q (w 0x2e964878013001e 0x150424a81f318a1 0x17fc2d589f28a83 0x2e2e1348b8a93e7) (w 0x2e925d4c42113f9 0x27cc40d83930732 0x17fc2ea849f09fe 0x6140d241b18362)) (q (w 0xe6417480030052 0x137c5c2815b0a8e 0x6bc0d889c30446 0x1d8a014c5ff093e) (w 0x6c62ff85d5014e 0x17b2111c4a716e5 0x17fc2ea80a70582 0xb023b1c0850052)))) (q (q (q (w 0x21401485d5014e 0x4642108a269037 0x14141118507037a 0x23942b281b10ec6) (w 0x175405380291036 0x2d7a014c5ff010a 0xa421380290bfe 0x466256874e8053)) (q (w 0x6c65ba82c10bd5 0x11cc237815b0ab2 0x13a45ce81b08447 0x175405384450446) (w 0x299424f858908d6 0x214014858f066a 0x10fa0d8c085095a 0xabc606823516ee))) (q (q (w 0xa3c142883b037e 0x1ee4065811f024a 0x1754053849f075a 0x11ac259858f066a) (w 0xd2c042802914ca 0x47e0d882e1005e 0x16242f6886b0929 0x3c02687c68363)) (q (w 0x160457342238602 0x1a74606823301ba 0x5ac08787d904c2 0xdc417e84950262) (w 0xb2c0ad82230a16 0x38440a82b70582 0x162423582eb149a 0x29c19a8a65023e))))) (q (q (q (q (w 0x163c1e4849f0baa 0x1a72111c0850052 0x44c08782858012 0xdc65488ae685fb) (w 0x98460682330b02 0xbf409982b70fb2 0x127c164883b02b6 0x163c19a85d5014e)) (q (w 0xdc221fca6508d6 0x8d4606858102ba 0xdc62c783350466 0xdc413280e1087d) (w 0x5ac0bf817d0a16 0x47c1118499149e 0xcd4532846b0b12 0x163c2ea80a70052))) (q (q (w 0xffa014c085093e 0x18cc3408b4f0212 0x155415c8469028a 0x5f455d837104c2) (w 0x11ec37183ad02d6 0x29942c783350b36 0x29e04280e50232 0x2e62084cb0f0aa9)) (q (w 0x6bc2c08b9102ba 0x42411a8371181a 0x127c0538bb70872 0x11ec23583350dc6) (w 0x166c0da858f14ca 0x214072811914ce 0x5745cd40a7875a 0x47e23585811722)))) (q (q (q (w 0x47c60682350211 0xc0bf8bb70872 0x166c0da8a67014e 0x299408c8c3708f6) (w 0xeb42c780e5066a 0x1182053c085093e 0xc1c1e0840d0c2e 0x29c04283ad07b6)) (q (w 0x163c1e483ed0052 0x4265c58afe8053 0xa4c59a81cb0fd9 0x16741f985c0823f) (w 0x40c0738ab6836b 0xe0440b4223820a 0x189c55b832e86e3 0x88e111806700be))) (q (q (w 0xcbe13b827504c5 0x183426d887b117d 0x1ec09143db8afa 0xb0c3c4829d07ff) (w 0x5746028540887f 0x271c235858d02ce 0x13a62c084b51696 0x402282c4bf1429)) (q (w 0x2dca032c06501aa 0x1e3a2cec3950736 0x183c231463393b6 0x1c8c3f9859d0852) (w 0x394391459d81ca 0xfa43038baa8ec7 0x28ea40ac7630f8f 0x15ac2b083231436)))))) (q (q (q (q (q (w 0x206e3078baa902f 0x81c33582c316c5 0x2dcc305873d0db2 0x116c11b84cf0692) (w 0x167436284290dbe 0x1fcc40d88150e7e 0x183c21484630ec6 0x182e1ae8a028b3b)) (q (w 0xd6e1ad83591159 0xcbc0e684d11251 0x119236fc5c10b7a 0x315447048158802) (w 0x21ae13786fc9037 0x239618a800317b9 0x179a494c50d103d 0x29042f3c465141e))) (q (q (w 0x1c3c11a826501c2 0x1cac2c383e904d6 0x11ec22287871066 0x282a501c86b02e6) (w 0x280c3a084450f0e 0x62413584068f0f 0x21ac3c383e90e56 0x1e1e0898a30880f)) (q (w 0x1e72435c13b0d99 0xa43a9479d8902 0x10d41e54a03880e 0x4121e5ca030e6e) (w 0x1d4c04287b9061e 0xd5c207894e861f 0x114c3ae84510082 0x1cdc1d683cd15a6)))) (q (q (q (w 0x2932020c0d51406 0x2144a181030616 0x104219842f165a 0x1cdc1d6830f01aa) (w 0xa72020c7531406 0xb1c374898713d6 0x10409d86cd0232 0x1d4c0428a030e6e)) (q (w 0x10430081188083 0x1fba020c753010a 0x1d4c04287b9060e 0x1d5c1e58a030e6e) (w 0x14409b40418082 0x23c1008301060f 0x2e9a047c28906de 0x18e44cf83230006))) (q (q (w 0x23e047830b88d6 0x15e425b825308d6 0x175402085850792 0x1d0428c8a030e6e) (w 0x44c017811c861f 0xc8419b8b710fc6 0x93c14780cb027e 0xc044cf43cb8496)) (q (w 0x11c41a682e90006 0x2d941e5814f1212 0x15e44da84b708d6 0x161411a83ad0792) (w 0x1cdc21784330082 0xc3c3ab8a591406 0xc3e28c870f0e82 0xc3e18788330df9))))) (q (q (q (q (w 0xf2e3878b290df9 0x280c39b8435131d 0xf2c3a08a590082 0x104135830f0e9e) (w 0x16ac08984028083 0xf2e2d585ea861f 0x812020c1090081 0x12d40c083a9009a)) (q (w 0xea6300894c8213 0xf0c1d783b110f1 0x2adc4d643cd878e 0x10d420887908807) (w 0x1d763da89888823 0x206a282c5790a09 0xd2423947b98aba 0x250e1a8842c9037))) (q (q (w 0x29205ec3230179 0x135c583494d936a 0x20024c7c6a90642 0x21424d6c59b16c2) (w 0x2cfc3244a038966 0x28c6583878e942b 0x77251dc3bf0f21 0x137c5c2815b005e)) (q (w 0x113c19e85bc949b 0x28c4254a4f8832 0x2ae36b80a90156 0x131252cc2e31455) (w 0x299e237847702be 0x9c23aec5d30eb9 0xe0452c4abb818e 0x1e44218884514b3)))) (q (q (q (w 0x16f40e684b3105e 0x23ba569c59b0b82 0xd042a983c70b26 0x166c20b85b7157a) (w 0x18404e4ae7839a 0x2bfe323862102e2 0x2c3e21b822312d9 0x292245c4d30915)) (q (w 0xaec4d64b298cd2 0x20bc4224b2d882e 0x166c2e08801039a 0x1704400851915ce) (w 0x2ac2573c7050b36 0x163423584b91606 0x1c2c35f84f71502 0x200447184ed15ce))) (q (q (w 0x20bc55d859b0b82 0x11ba573c7050f76 0x163423584930fca 0x1da23f2c4ed0d7e) (w 0x23c4581c5e10a96 0x1c3c3dd857d0fca 0x242a59fc70b0712 0x2cfc25c86bf1606)) (q (w 0x1c344178abb181a 0x133c5738705018e 0x183411582f29607 0x2aec2a585e109da) (w 0x2b9c58185190e1e 0x196c35284d485e7 0x2c0c28c82f30ed2 0x2b9c38287bb105e))))))) (q (q (q (q (q (q (w 0x2d4243887885e7 0x5e411e887889ab 0x119c26a826704c6 0x15f4588846f094e) (w 0xf043c282e10982 0x31c3868abb0786 0x1c4a26ac5190e1e 0xc4418a83810032)) (q (w 0x120446687068033 0x1aaa581c16b05d6 0x1c3442484a7066e 0x62424c519018e) (w 0x21e41e688491606 0x98c2f081eb007e 0x154c2a583b104c2 0x1c143dd882f09aa))) (q (q (w 0x201200ccae70e1e 0x5ac5bd82610466 0x124c24a84e505f2 0x11ac25c857d167e) (w 0x306427686bf0b1a 0x643858c0d0712 0x2aec573870f05e6 0x1c14063870d105e)) (q (w 0x1c5404b82108033 0x31c432c82e30cce 0x177456c8c19038a 0xbce1c48455089e) (w 0x288c1bb8ac508a9 0x183438287850982 0x135655d870f0e16 0x1c3455d818705e6)))) (q (q (q (w 0xaec15c82b7018e 0x1352179c705165a 0xadc59682f3095a 0x31c38687050032) (w 0x27a44c08a8c8033 0x1e142be858d08d6 0x127c60684ad1812 0x1c3c063870d0dae)) (q (w 0x105c52f870e85e7 0x135600c840d0e0a 0x6426a84170f05 0x71463844d58e0a) (w 0x1e544b38c190576 0x1c1c3c1c6bf1216 0x105c17984150972 0x1c3455d8019081a))) (q (q (w 0x13543858389018e 0x11ec3c147858e0a 0x1c2c1c480c70e1a 0x1f940e28ad88f07) (w 0x1c2c1c484cf18e2 0xaec15c870f0afa 0x139417c8b7a8f2b 0x306427687e50926)) (q (w 0x1c2c1c487f30f2a 0x11ac2c6870f0afa 0x31c38687830e0e 0x289406081208f2b) (w 0xa841708805022a 0x5f4025831116f6 0x124c24a82eb05f2 0x2cfc47884e509da))))) (q (q (q (q (w 0x11ac4f4879518c6 0x1e0c383858d1146 0x103c20a86d70afa 0x103420b82f30e1e) (w 0x1c2c1c48abb0032 0x663c2870509aa 0x2a0452b8b211669 0xae415d8361149e)) (q (w 0x30341c4875b0822 0x1c342cd84350e16 0x31ec3ac40c1818e 0x1c1c25e8690822b) (w 0x1d6c06081151576 0x1c0c21a8c590e1e 0x3022060c7050032 0x1c0c060849f0d22))) (q (q (w 0x31c38687050032 0x10cc07582ec8033 0x84429440c18e0a 0xaf45b481a9089a) (w 0x319c25084810276 0x195433a862710d2 0x196c34083210cca 0x10c2a583b3149e)) (q (w 0xed41e983cf03ce 0x2aec0c38a470ef6 0x1c1407580c10032 0x1c341e48c590e1e) (w 0x105c3874115818e 0xa8638283c918b2 0x9fc1f284a10d69 0x31d415e85c30ce6)))) (q (q (q (w 0x1de453a826503ce 0x1b7c2a6854b0b3e 0x30400c8abb030e 0xf2462c870f01d6) (w 0x45421780c70e1a 0x1c141c482a10e0a 0x1c445c18aba8183 0xa863858019022b)) (q (w 0x123c35740c18182 0x1c0c00c851085db 0x14b417642f38182 0xb1c114885f05db) (w 0x4ec48083770d7a 0x1c3c20b8863089e 0x1c4455d870505e6 0xece06087030032))) (q (q (w 0x1c1417988850e1d 0x170c606827e876b 0xbcc38784170b7a 0x112c28c80c70e1a) (w 0x9fe38283b3076a 0xbb606082ed0e05 0xa740ee88f50245 0x1e405180ab0116)) (q (w 0xbb4039815f10be 0x2404163827f099e 0x1fec35e8229076a 0x643888abb0dae) (w 0x1c0c179870f082e 0x6615087050182 0x2ae0638c0d0e19 0x3162060c0290e05)))))) (q (q (q (q (q (w 0xc6213fc0191546 0x185c57b42a180ce 0xbce4fe801885db 0x28ea1d9c6ad0031) (w 0x1efc3498101087a 0xb8c17286830cbe 0x1ac00c84450052 0x1c3c30580c70e1a)) (q (w 0x1ac18c83170766 0xe7c3d486bd07e2 0x45400c82f306ee 0x31c060870c85e7) (w 0x28fc54640c18032 0xece23585590b5e 0x2dec1d983b70f0d 0x185c1158a2f0436))) (q (q (w 0x1bb4060858d0032 0x31c3868c090966 0xbce36b82f3093e 0xf341d9c0e71769) (w 0xbcc2148018876b 0x150c4ee82d687cb 0x200413884cf0456 0x1c3c2cd85c1051e)) (q (w 0x45400c861707ca 0x31c17980a3081a 0xbce3c98018822b 0xb5c2d687a304e1) (w 0xa521f2c2c70122 0x2bfc2e0866d065e 0x28ac08080cf077e 0x1c2c03780650916)))) (q (q (q (w 0x56c4754411822a 0x3042c586d708e6 0x4a455c442f8e22 0xbac2d583b7144e) (w 0xb841a2831116f6 0x143429284cf085e 0x12e40d88c6509da 0x104437680a308d6)) (q (w 0x1c2c388858b11ce 0x454063870d181a 0x6430183770182 0xbcc38841298e22) (w 0xa3c1f240a38146 0x276408083bf0b82 0x116c47386d700d6 0x3042c580190146))) (q (q (w 0x1c2c0948c0b0e22 0xbce063870d022a 0x1af4553839512d1 0x4a4051845b05e6) (w 0x3042c58019022a 0xcb44b440a38e22 0x22d418481408253 0x454385805f079a)) (q (w 0xa52179c0c70e1a 0xbd4184c83d0cde 0x1dac0bc8140885f 0x31c38681150e16) (w 0xd541798101085e 0xcbc269842716f6 0x118c20685c10b7a 0x239c38380a30986))))) (q (q (q (q (w 0x31c386870b1816 0x64060858b0252 0x220a0a0c1150e22 0x12742f687750972) (w 0x162c28582f90362 0x28c5ac41b188d6 0x502051c0190e22 0x109c2108b7b0362)) (q (w 0x1c4400c80c10c06 0x146c13f40a38146 0x28c387897b0bea 0x30438880190dae) (w 0x50616387108147 0x4dc553804d0125 0x2dec21389ed08c6 0x15ac2d583e706de))) (q (q (w 0x640a085eb0bda 0x38438880c10b16 0x6438886030146 0x8dc572866a8127) (w 0x1c2c00c8acf056e 0x31c3868c0d0126 0x16340cd40a3822a 0x1af427686bf099a)) (q (w 0x118c1bb8aa70a4a 0x8dc48184cf0fe6 0x303421482ad0c1e 0x24c00c870f18b2) (w 0x45438580c70e1a 0x21e428f8b068283 0x12e43768521103a 0x15bc249849d02d6)))) (q (q (q (w 0x38407380e307ce 0x1c2c2c684f509da 0x66e0498141022a 0x40428e83bf1001) (w 0x166c03785210822 0x454385858d09da 0x2f2437641b18126 0x13b40a0819b0362)) (q (w 0x454055419b8b1a 0x620cdc19b0157 0x1c340cd87030052 0xd54518419b818e) (w 0x57c2388639099e 0x2bfc31d41b18972 0x40413fc13d019e 0x1bb403788cf0206))) (q (q (w 0x38400b856f0362 0xf7c470878b07ba 0x1f842ea84450dae 0x22b42c680290b36) (w 0x6442981150e16 0x24c063870d0336 0x2bf20d8c1410156 0x1af4046808b0a2a)) (q (w 0x15741eb88cf026e 0x1c2c04980ab0baa 0x11ac2c680c7022a 0xe3413f42f3830e) (w 0x38420881030202 0xc00b82f307ce 0x163415b859b088a 0x1c2c429806f0362))))))))) (q (q (q (q (q (q (q (q (w 0x2ac4718019022a 0x24c06381410336 0xbcc467841c84ff 0x14b41f381370aba) (w 0x1c2c2c682b704fe 0x66c4718853022a 0x5040558093018e 0x104c4d641b18362)) (q (w 0x18e41aa878f04ff 0x11ac0d886ed0972 0x111401488530b1a 0xaec2cd87e10baa) (w 0x2ac456801911c6 0x50404981150e16 0x66e063870d0336 0x24c0d8c2bb04fd))) (q (q (w 0x40404b80fe84ff 0x1984333883d0422 0x134c12f81790cb2 0x2bbc46f8a7f0912) (w 0xa413f878f0c16 0x1f8415c82bb115a 0x1c1c35f8c0b11c6 0x1c2c00c84450336)) (q (w 0x166c063870d022a 0x9b20a0c0930282 0x23dc3af80f9065e 0x6d4269851d062e) (w 0x11143c78b0713b6 0x1c2c27a84f70032 0x9e41e4875b022a 0x3040a082eb0126)))) (q (q (q (w 0x134c5df87908183 0x1c2c04984f509ee 0x4f41114179822a 0x19040e186d90337) (w 0x2cd458383210f5e 0x13d427b844502f2 0x9e400c81150e16 0xbac04980c70e1a)) (q (w 0x3042ee82b90282 0x31c3868c0d0126 0x6c447140c1822a 0x16420bcc0c10126) (w 0x134c32c866700de 0xd6c57788df062e 0x22b401481790f1e 0x238c3f082b90576))) (q (q (w 0x64222859b0182 0x1c2c063870d0126 0x2ac0a082eb022a 0x57c08b87bc8183) (w 0x1af42be8a25154e 0x280c03582e10dda 0x118c1bb83170622 0xbe45d982ff05d6)) (q (w 0x1c340558c590282 0x1c3c00c860f018e 0x1c4c1e240198182 0x304051870e8157) (w 0x120c2a485e104be 0x1c1c35f8c0b0912 0x24c0a082eb0032 0x66063870d022a))))) (q (q (q (q (w 0x81c11788651531 0x28e41c80188127 0x210a060c2a70031 0x1b6c14e40c7867e) (w 0x11ac25a88a6822b 0xa8c11282d6822f 0x5e62c483ca8283 0x168c11d82b90501)) (q (w 0x3be5d080ee8363 0x6d614e884b16f9 0xd8c3d78aeb1089 0xa7213fc75b0bc2) (w 0x1e2422042a38586 0x294a153c7b5044a 0x10439542f3847a 0xdbe1358018867f))) (q (q (w 0x22921ebc0d71529 0x2a5a208c55f0ab2 0xb3c3c482c309be 0x10be2978a00883b) (w 0x632219c7bf1329 0x39c57881ed01f2 0x1f6459382b901c6 0x188c0f8445b82e6)) (q (w 0xaec0f484fb02ee 0x122e24887be82ef 0x24c20f8c80903e1 0x79c5e944cd8522) (w 0x13561328263065e 0x1cb227dcbbf0785 0x133c53c45118052 0x147615689868a37)))) (q (q (q (w 0x12d426d81d50a8d 0x72c12845218c1a 0x3142296c293166a 0x37c0d7800b1516) (w 0x11ac2c2803102d2 0x17f428a400b896e 0xdcc439452f8c26 0x150e0d789ab0a2a)) (q (w 0x282a2afc1af02d1 0x91440245918c12 0x1d8455589f48b5f 0x2aac12a45f593d2) (w 0x14e02985448cab 0xba423881670a79 0xc0419187e309d6 0x125424981af0302))) (q (q (w 0x1452180c46b18a2 0xc8c1a2852f0a8e 0x14f401a81af05d2 0xd162bc88311402) (w 0x22022a2c5790ca9 0xb9c004465586ba 0x101e203873685cf 0x247232dc2f907cd)) (q (w 0x22332c3e101c2 0x102336c4270842 0x18aa33ac0e5101e 0x624396462b81ae) (w 0x9bc37f826b0032 0x39454280408d23 0x1abe61f811c8d5b 0x1af617489f7174d)))))) (q (q (q (q (q (w 0x239435e46bf8006 0x242423882e1069a 0x1614037884d029e 0x15e42d98187048e) (w 0x47236bc4b708d6 0x137c1db81bd0516 0xbc1a685031222 0x242423880330ea2)) (q (w 0x1b5c147814f0962 0x1bac2c28767109a 0x12dc23585790d22 0x142d746d7891a) (w 0x13945f7890f0b5f 0x6bc0dc850f0a7a 0xc8c5fb46df88d6 0x11ac1448515133e))) (q (q (w 0xa2430285448513 0x161425b848d0dbe 0x1b5c3ab85770d22 0x1bfa246c247030e) (w 0x12361b7848d04de 0x2822134c2690031 0x21fc5a046918c26 0x201414389d48daf)) (q (w 0x90c4f046df8aee 0x115c15942438b52 0x12dc235858500a6 0x24b429540539416) (w 0x98c179826688af 0x1bae28a8c5085e7 0x92c372c2930dc9 0x26d428782888497)))) (q (q (q (w 0x1b92144c4b70b0a 0x2802376c0d101b2 0x20ac48441d183a2 0x17ce2f982828e07) (w 0x1c1604582cb0269 0x1c1408e807b1491 0x19b459282da8e0f 0xa1600782848cdb)) (q (w 0x1c2e2138b250842 0x2e9a142c0130509 0x1c36235830117d2 0x13e17c804f1131) (w 0x1c0e25b846b0e05 0x2d5a285c50b0fb5 0x1c3e13182f309a6 0x18744a48ab71181))) (q (q (w 0x16be2d78bee8e23 0x181c36d85770505 0x1344d081388507 0x18e456080511616) (w 0x317c2d38143018a 0xa0c25b846b0aee 0xdbc12380e507d6 0x2f2c2e641398b0a)) (q (w 0x1d661b785770507 0x16a40de850f0565 0x18d436d81390eb2 0xfac25b846b0c0e) (w 0xa3c38b413981ca 0x13944e485cf05c2 0x181c1b780d70272 0x2a6c4e4413987d6))))) (q (q (q (q (w 0xdba159c4b708d6 0xa1c09943298652 0xeec07a89e1048a 0x242417480050006) (w 0xacc2e280c50652 0xfac09c841f084a 0xdbc12385770b0a 0x1fa434e40c588d6)) (q (w 0x10ac14240f587b2 0x17d42a241398846 0x91649985770c0a 0x18e41018c6901e9) (w 0x6f45288a4b1342 0x27a4451883b0096 0x12dc23585770b0a 0x12e06282451266))) (q (q (w 0x1baa07ac5af0509 0x14f41a581af0ca6 0x12c07a84e51392 0x15dc1b782470b0a) (w 0x91425b846b018a 0x145436f82848097 0x161429e8c5109ca 0x11ac2bb836f048e)) (q (w 0x3d60dc81b3096e 0xedc14581390815 0x16a423585770b0a 0xa1e06282450096) (w 0x57c16c83b90485 0xa1427287031392 0x12c07a88a3050e 0x91449980c50aee)))) (q (q (q (w 0x124c13782888097 0x11ac2c283e91122 0xdbc1238245096e 0x12e2c880c50096) (w 0x31611a824b04c9 0x1af4297855f0e05 0x15e4025836f048e 0x9bc07ac4b708d6)) (q (w 0x90e505825311a6 0xb74451804f01e9 0x1ba42c282430772 0x94c25b846b0096) (w 0x208c3a7404f9416 0x1bf44cf869105d6 0x11ac2bc804b0b0a 0x13c1378003096e))) (q (q (w 0x26845508132809f 0xc2c44883d507b2 0x74416b40f588d6 0xb1c475829d03a3) (w 0x9bc07a85fd0a1a 0x1ba41b782470b0a 0x12dc23585790096 0x94c02784450a32)) (q (w 0x137c1a289c6809f 0xa7421782d70f12 0x2a3c309850304de 0xdbc123804f0e9e) (w 0x11ac2bc804b0dd2 0x1f2a027c253096e 0x3d6246859b1016 0xb1c14e81d1103d))))))) (q (q (q (q (q (q (w 0x91c2fe850d13ae 0x12dc235857906de 0x91c1a2847083a3 0x12dc235857906de) (w 0x94c24687fd0487 0x9bc0e84245882e 0x105c07a86e304a6 0xdbc027823501ae)) (q (w 0x3d625b846b0af2 0x3d4547826f0489 0x2b72027c46b009e 0xc4cf82f91336) (w 0x2424381802f0d7a 0x1d9c0a7828f0066 0x12c1238585109a 0x12dc235857906de))) (q (q (w 0x295207ac50904de 0x13c07a41d182d6 0x2c00187b2809f 0x109c381834f1516) (w 0xdbc123870d0602 0x11ac2bc804f0096 0x2e2c2826f096e 0x90c54584dd0d7d)) (q (w 0x9bc005894d00a6 0x18542bc846b096e 0x12c1b782470b0a 0x17f435c400b809e) (w 0x1a6a029c04f0016 0x1614027800b07d6 0x1614029826f011e 0x12dc23585790096)))) (q (q (q (w 0x13c005872104a6 0x12e15d8aea8017 0x5b41368c4f1551 0x13e11a80eb04ca) (w 0x2e0058bf306dd 0x14e1498af50b7d 0x13e11a8bfd009d 0x149c295833b1625)) (q (w 0x3d62c3889c811f 0x29ca121c39310c1 0x3102122c6bb10b2 0x1be424b824b89de) (w 0xa9400c42538dea 0xa263ea86f0850f 0x160c145c6d30d1d 0x80410181348567))) (q (q (w 0xdac4308517080a 0x7542a3853f068e 0x1bf425f825509b6 0xacc309800b0da6) (w 0x1aec42c82cc8403 0x21d4147841d130e 0x105c135801901ae 0xacc309800b0da6)) (q (w 0x80625f82010de6 0x2c37a85050511 0xf2414442018402 0x231212ac00b0dea) (w 0xf7c43080e1140e 0x18541f480d701ea 0x3212135c26b0032 0x283c1358c611466))))) (q (q (q (q (w 0x1bc42c383e908ca 0x95630a800b04aa 0x9ae00585830251 0x10dc2188a571439) (w 0x248426984d11186 0x1bcc15689128513 0x1be4251860904aa 0x1bf400586f50402)) (q (w 0x1bd427785e1056e 0xace10086f90016 0x1bf2166c40d13f1 0x19245f8430191f6) (w 0x16b43da43298c4a 0xcee2fe891513ae 0x204426889931185 0x1bfc2cd8ae90cc2))) (q (q (w 0x2c37a86d30676 0xa44149828f0d76 0x1bcc10086f907ae 0xa94459433b84aa) (w 0x4ec19d836e868b 0x1be219dc2550de6 0x9543798201110a 0xc06180833b8676)) (q (w 0x133c2e585990565 0x2c2bb8253055a 0x95437983010dfe 0xcec37e86090402) (w 0x113c21888f08403 0x2bca129c389105e 0x80619d86fd0402 0xa2a12ac8fb15e5)))) (q (q (q (w 0xace37c828b8b16 0x123a180c22f1469 0x6219dc2c701e2 0xd3e14782a50ece) (w 0xeee0928a9104e1 0x276c0598b811101 0x29a21eac0cb004a 0x59c12c83510ae2)) (q (w 0xd1c1ea82710b02 0x2041e4834f0776 0xcec33b8417089e 0x1bf428c89c5066e) (w 0x1bfc159838904aa 0x1aea040c2010df6 0x1bf420b80810ff6 0x20637f82b304aa))) (q (q (w 0x3cc09b804d1895 0x11141008081058e 0x15ac649404d8dfe 0x2bc1b589970be2) (w 0x1aec0468079054e 0x111410086d30eee 0xcec33b80e10b16 0x14641638a8301e6)) (q (w 0x1d9a040c2b310c2 0x642a984d30fce 0x32c54889d10cba 0x19dc2f78079023a) (w 0x3840798135069e 0x44c2f8840d0676 0x16ac16387f11802 0x1bf40268081076e)))))) (q (q (q (q (q (w 0xacc28c858b04aa 0x251c29d404d8dfe 0x1bec4e280848103 0x13602686f10402) (w 0x22e412ac999127d 0x27ac2b08567053a 0x1b4c02686010d1e 0x1f62026c6ff058e)) (q (w 0x34c08042b39256 0xa9413843d580ce 0x27145de82a585ae 0xb1c2f684ed0a32) (w 0x1bfc02686f30c06 0x9621f5c2010df6 0x46c2ac856d039e 0x162c48a83e5037a))) (q (q (w 0xa74220813518ae 0xa416283730de2 0xfac1bb84630e16 0x1bec36982c70bda) (w 0x13437986030402 0x1bc208dc5190dfe 0x80437d80290516 0x1be437f804d0de6)) (q (w 0x1fcc430404d8236 0x146461982cd09c2 0xa2e5588b6c8237 0x41407f80670f7d) (w 0x86c4e142c5932a 0x2c44c48076859b 0x2a40248c8487cb 0xfae199807b10e6)))) (q (q (q (w 0xf961998c8507c9 0x31843c48113025d 0x12402880b1073a 0x91411783eb07ca) (w 0x12617586d30666 0x81c09b805107c9 0xadc1228ad90666 0xbac24185490bc2)) (q (w 0x1bd402486f909de 0x2143784049809a 0x2fc018867680a3 0x1f423b81250246) (w 0xab42be886109ca 0x103420b86fd0fe6 0xb1205fc389089e 0x1c4c55b83c30892))) (q (q (w 0x2fc21884370642 0xb8c172805f08d6 0xe24188831705c2 0x13404286f1048a) (w 0x200205fc2010df6 0x105c13c872512e2 0x4be21b84310b36 0x1bf42be8aab0555)) (q (w 0x1be402684b5025e 0x46e08d89bc858b 0x22b440084ed1081 0x113c1bb85210dfa) (w 0x8bc16284b50236 0xbe417f80bf0df2 0x91436980850de2 0x1bec175804d0092))))) (q (q (q (q (w 0x35c00e40498402 0xe4c21489fc817f 0x91619685008237 0x27fa120c2410031) (w 0x156443d42c58bf2 0x27f4565824287cb 0x24e429442438c2e 0x129c449440b89ee)) (q (w 0x72c46b442585e2 0x21cc095843e8883 0x62095c789044a 0x58400c4225855e) (w 0xa6e14d801882c3 0x37a12cc2590031 0x160400c40df848e 0x37606e8018855f))) (q (q (w 0x6206dc0db0031 0x15ec00c425784ae 0x12362bf8018887f 0x6211fc23f0031) (w 0x57400c429f853e 0x58e0b1801882bb 0x9c20b3c1670031 0x91c0b44271848e)) (q (w 0x123e3d8801882d3 0x62064c0c90031 0x1c0400c4497917a 0x138642a8018896f) (w 0x62280c9cd0031 0x28e400c45098f3e 0x148655280188a2f 0x2e1a118c2310031)))) (q (q (q (w 0x292400c452f848e 0x14f61238b8c8a77 0x74a29fca7d0031 0xac400c41d3848e) (w 0x151612389f68563 0x622a3c99d0031 0x29b400c455f94d2 0x15fe54880188af7)) (q (w 0x62274c4e90031 0x91c21741418282 0x45e08b8018848f 0x62217c7070031) (w 0x154c3c64019868a 0x83c0c84345878a 0x39c5824191895e 0x16160608a428b03))) (q (q (w 0x30622c8c58f1275 0x2bb42dd835b09ea 0x9fe4ed827e8b5f 0x8ac16b8a4d0f11) (w 0x1dc22e2c6db0c2e 0x1f645758a1d01ce 0x1ad22f8c59b0efa 0x16404b80990f5a)) (q (w 0x16607f8101027a 0x1efc01185af078d 0x9b431b865100b2 0x1c9c2f882bb0c3e) (w 0x35c0c384450b8a 0xa4c148828f046a 0x21342c8833f0ece 0x25e07087a080b3)))))))) (q (q (q (q (q (q (w 0xb5c115821f0fce 0x1642888603058e 0x8d43b3828f0526 0x1e3a02cc591067e) (w 0x17843ad809986c6 0x16413445af8b36 0x1c44370813c80b3 0xc8431e85bf038e)) (q (w 0x295c5a7867f1502 0xaec20d84130b36 0x182c42845c58572 0x171625785c506b6) (w 0x17143938617155d 0x164378858f088a 0x16bc2c8833f081a 0xcfc22284130836))) (q (q (w 0x35442e45c58b22 0x10f41e385530d2a 0xc7618e80c7157a 0xbcc0738ab7131d) (w 0xc742d789db01aa 0x73402c86f1088a 0xd8c2e285c11002 0xcfc2cd85e10eb6)) (q (w 0x9c42c945f18b22 0x73402c858f0be2 0x166c2e285c11002 0x164a2f8c591067e) (w 0x17142e08801039a 0x17d62c8833f0b36 0x1bb43a5803904c9 0x1845784039846a)))) (q (q (q (w 0xe41e181ed0762 0xc5a01cc59b0b82 0x632030c35b0c16 0x4021adc1ed0dda) (w 0x55412486078f7e 0x9b42fa803906b6 0x17040e682bb0572 0x16437884af0b36)) (q (w 0xcfc2e288010be2 0x1bb413f40398b22 0x7342cd87d90522 0x1c4c48642498eb6) (w 0x2b1c27a8adf016a 0xcbc13b8ab102e2 0x147c27a82490cae 0xe42f0875b15d6))) (q (q (w 0x20042f884af09a2 0xcfc2cd85c50b82 0xe602c86f10b22 0x11ac23b8163012d) (w 0xb8430182af1612 0x2d626780390a22 0x15642b681cf04b1 0x24448a82550f42)) (q (w 0x162405a83c70196 0x3840b581730e46 0xa441978ab104f6 0x1b6c13981a90356) (w 0x1643788591067e 0xa3c01c85110c06 0x5b40e68b6d0123 0x1efa05ac0590de2))))) (q (q (q (q (w 0x2d437681ed02aa 0x5b41368591067e 0x2440e680590de2 0x2d43be8b6c816b) (w 0x24402c86f102da 0x39c18440b5839a 0x98413385530786 0x2440e680b50fb2)) (q (w 0x5cc5aa87228123 0x16f45ab859904c2 0x1bc42c8833f0122 0x24601c851100b2) (w 0xe4288858f1395 0x1c2a048c091081a 0xb244e5837304aa 0x163c16381370bda))) (q (q (w 0xe428886030db6 0x170205ac28701c2 0x1a1c2cf892f077a 0x2ff40b8862715f2) (w 0x2c5441a80d901a2 0x2920e7c2350fb2 0x134c190872706aa 0x1c8c03282f30c4e)) (q (w 0x5c40b984130836 0x99c2e085bf047a 0x73c05a877904c6 0x1bc42c8833f0122) (w 0x24601c851100b2 0x40407f863b1281 0x1941d883bd0c42 0x198c13e80ba814b)))) (q (q (q (w 0x15543438627156e 0x1942df84d3014a 0x16d438f8b2e814b 0x1c9c25780a50b32) (w 0x79c12d872311ba 0xadc36d817102e6 0x12bc0ac40a5840e 0x26642d688b8816b)) (q (w 0x190c02e861a82b3 0x1c9c25780b5031e 0x153411e85bf02b2 0x19405282650466) (w 0x111414382d7040e 0x1bc42c8833f0db6 0xe4288860300b2 0x1982052c091056e))) (q (q (w 0x13fc393883d09a6 0x5cc0f38723165e 0x167c13283c302e2 0x170c2a685990a96) (w 0x164419f80a50b82 0x144430180590de2 0x29604882b70072 0x170434383bd0aa9)) (q (w 0x5c40b9859f027e 0x3445fe826515f2 0x29411a883501b2 0x1643788591067e) (w 0x1a5c2dc89e6814b 0x9b40f6814502aa 0x2d60b982930dda 0x9d45b681c711d1)))))) (q (q (q (w 0x16437882d7040e 0x180c04882b7051e 0x79c05a80390a22 0x1643788591067e) (w 0x2d604880a504ea 0x1740e3861b1249 0x1c9c257818f0316 0x8d411e806502b2)) (q (w 0x81c05a82650466 0x294147827505ae 0x180c02c86f10db6 0x24415b80390a22) (w 0x63c0a0886480bb 0x1bc428c84af012e 0x81c02e825f00b2 0x180c04882b705ae))) (q (w 0x1c8a02ec0390a22 0x1c9c032c8dd0126 0x1bc436d82d700ba 0xe4288860300b2) (w 0xe61438091056e 0xe402ec58f04e1 0x3980b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,80273342496881),(4,119860593524869),(5,2040039),(7,119860593524871),(9,119860593524883),(10,4169450606599229218833),(12,16778747956),(14,414374051772104724),(20,15100485719),(21,120958896783493),(22,990895283188695173),(23,1613965),(25,1099005867595169941),(28,123709420413014),(32,16912449623),(34,118761685328007),(35,792725353370058887),(36,896308691803578408),(37,69827176570927),(38,11275321384),(39,562997786069868585),(40,963862687355043880),(41,563017027187785773),(42,7305658333200229924999),(45,508963937195270151),(46,11275280437),(48,572025879132758024),(50,631422265712179411356624797737),(64,4169432579004298551318),(65,5192853998051063999343010918858884),(66,8121024599),(71,2292179711696996158189207577559084),(76,4095609582160590848076),(78,88255421988844984502124548),(81,103915527094324),(83,139654083846231),(85,2878034386455107780612),(86,515036255277526834930159779856),(91,927845988051370128),(94,138553499295951),(95,414374051772276768),(96,16980090932),(97,5192893617573409778599405383106694),(98,37780887402496352330072068),(99,68727664648261),(100,14429610036),(109,10000425012),(110,10000310324),(111,81923415244853),(114,2072663),(116,76171182140351086490263674),(118,1121520016703504582),(119,5838807047),(122,1121516718235771078),(132,72846562322396472862433415),(138,117660429172822),(139,132506654711860),(140,1135039055815188585),(141,139104395993295),(143,69827377405997),(147,6493952054910864425096),(148,9445881518900308132059),(149,990906280049918097),(151,38388006963243243065303110),(156,139104328851662),(159,224853684822022),(161,1139548160853287132),(162,26643054691),(166,89618586837013),(171,1315075283132653572),(174,11342749748),(176,95118829854772),(177,11611185204),(178,8120885289),(179,11074052148),(180,774711505958502453),(187,572014334193319983),(188,1153061707843330238),(189,10847144907794660253702),(193,95668787273862),(194,126455515504774),(196,5838905385),(200,4464620995138008784904),(202,11879637126),(203,13691822229),(205,224869456019472),(206,628947897750361596845895303334),(208,67625804152854),(211,4612176961917619044372),(214,220455974060076),(216,69823015378970),(218,8117418661831949516936),(219,74357719596934552015585333),(221,572019281995743291),(222,102266259734690),(228,3837197513300155637768),(232,9408924972660920205351),(233,9335137995813507366965),(234,139104395600034),(236,77380255511403608961171629),(237,138554573168781),(244,3355828239),(246,3557064724),(248,4685968424769251753998),(255,927826195701170310),(256,16711483432),(265,8389353540),(269,132506655056079),(270,1085481871150817420),(273,3350560),(274,12684992564),(280,140204712411188),(283,16980476129),(284,3557064723),(287,12550823988),(288,12013690932),(289,8892344074405072404520),(290,9408947489558740271319),(291,604187585770485982161957879861),(293,4685981960860727042145),(297,314474250848354257127277822028),(298,1148550408748613794),(299,11074183220),(300,9002857882567748780084),(308,1384500),(309,1153061709051461851),(310,217707194990636),(312,16644374581),(316,572025879132741702),(317,4612172457768168833068),(321,9445872513900344999989),(322,131956026753228),(323,1548340),(324,38388006967746843095343184),(325,274748167659290662),(326,1022421581635739802),(331,558479892791279660),(333,12685107252),(334,12685000866),(335,139100906020916),(336,57179973910533),(337,12819341474),(338,1153057856800817320),(339,97317651882126),(341,9335151512112833724584),(343,2007092),(344,77380587498725151291490356),(345,4648854255292222111782),(351,797226204553945230),(352,140200551743650),(354,1148554810352066750),(358,8892299031258617290857),(364,887298196832829572),(365,896305396087570564),(366,950348591616016516),(367,124804368744580),(371,119860593467525),(372,13691822212),(374,132506252443855),(379,98531291680774055686422596),(381,1108003719927685255),(382,1080977173958058118),(384,1085481873164083336),(385,126457663250566),(387,109414158811271),(389,5152356035465265117740284912386216),(391,9408947495057036632254),(398,2535603286843769402284036758020158),(400,224306412503116),(402,923326993851793540),(404,238712771691200516),(405,932334193106534532),(407,4094124054),(408,986377388634980484),(409,15436669071),(410,136355549347945),(413,17114521747),(415,16913186940),(418,37386952409108),(423,189),(425,572025878461538351),(431,38387527302855832113430532),(432,69826572378191),(435,161084493905996),(439,2039860),(440,6510190624),(446,4575301489820661661777),(447,436900846203306001),(451,27203708975711765798461486),(456,33853465129440271045066768),(465,261234070107906052),(467,131956429430928),(468,9408924972660920287408),(473,163847),(474,6174654484),(477,74962256244157672806514822),(485,1153061708849963198),(486,50582769532934),(488,4686036006805034360880),(490,3556950021),(491,68725986787381),(493,1139543210030760100),(495,118761685827734),(498,138004548583588),(501,1035937327514755217),(507,441403896880578610),(510,459414994304696340),(511,990895283725615249),(512,9445881502405955821775),(513,3763523143490420776966),(515,138555176222816),(517,4686022496006152257583),(520,9445836480151899570338),(526,77380624486820780615131298),(530,69827109380183),(535,77075957705872136641585204),(537,4685909896117983830020),(543,16712114228),(544,38387859393793699971702821),(545,309519165997490712624052518958),(555,77378188940074120473346111),(556,140204712845474),(557,572014334193344553),(564,27112816739),(569,129757942939812),(572,77076990962235442539315332),(575,16980148387),(579,468430992672219143),(581,218256615145495),(582,16980549684),(583,1153060609606778932),(584,3557031941),(587,9445872480909492625460),(589,8389271629),(603,73751411710888521687638037),(605,74357424394980680718205127),(609,8389533773),(611,554003234286264358),(612,1144052852273717341),(613,5838544903),(614,68725651234869),(618,558479892254334998),(624,9445872497402301284404),(628,8892402629997194043444),(629,1135039063399170220),(633,4169432591649823129647),(637,37781957480297909935505428),(640,756686660007526440),(642,136905372737751),(644,1139548159779504180),(645,9445881522749001490639),(648,1144038014772559993),(649,1080995317645164718),(650,1144046262788145326),(651,139104395993140),(653,127550664253477),(654,1153060609002553489),(656,140754468692020),(662,572025875709927444),(663,123151745196053),(669,1148513574035144756),(670,131948911960085),(671,1139538264241578036),(672,4990069521537040652818874308886696),(673,9372026984758473236625),(674,75264524619575473329963061),(675,1080994216388567092),(687,1062973770631782452),(701,1017926228882333748),(703,131951395651636),(704,2751627271),(706,1139543211977179188),(712,139103322161273),(713,571991791386394668),(718,139103657795686),(722,405366852517249033),(727,38388006891177951707627582),(728,628949711360505988119847649435),(731,68725986926624),(740,69822545518633),(743,1153060608667254972),(745,1013429776952729733),(747,122106193763040056035655730),(755,77379738971039950998003862),(756,51132794249236),(758,140754603065534),(759,131401304367238),(761,77078356174465470442471586),(771,218254400356356),(776,9187564039927376838863),(781,213856219611140),(782,2751725575),(783,213858904293420),(784,218254266122244),(785,57181517258799),(786,222652312633348),(788,9999974468),(789,5838905366),(790,4685932413567103205380),(793,3542202751401069215764),(796,628947897750361596845895565510),(799,3318049),(800,3350817),(802,14698397838),(803,3252517),(805,3350821),(806,3186983),(810,4649007398023202439239),(812,216057927548972),(813,9076838533990616522902),(814,68726725246996),(815,216060075294796),(816,222105241501740),(817,224854020571180),(818,9076770979996204605472),(820,17114734799),(821,139103321964720),(822,8302030241950000758918),(824,671749),(826,6510272565),(827,756685010740740136),(829,3252551),(830,179771359150084),(832,222657145061452),(833,217709342736460),(834,1134987379439861884),(835,27381252195),(836,26374619235),(837,1476550664),(838,490926998093725742),(839,140204243296418),(844,1143994578694602878),(846,131951194325124),(847,963850593599782998),(848,1035908187637710950),(849,1008886589873487968),(853,33854018585810625662386222),(854,6510272532),(855,76170591772474340338204812),(857,62126970707985),(858,10847144909993683369990),(859,1117012568181407864),(867,2140029502325107499012),(872,1108003719927611415),(874,62128917159968),(875,2535603291982183741980529763196974),(876,544997684566949905),(878,572019281996005417),(881,1966243),(882,37781182604447477131264004),(887,9261305965378909757502),(891,508967238012370989),(898,140199477854353),(900,13691822217),(901,131956496638158),(903,37783101241483073398423556),(905,373841655125557252),(906,508963939007627272),(907,37387422310420),(908,633901773675207329297907171490),(909,1116972980930379896),(910,1153061709319946402),(914,68727664812092),(920,6174179333),(925,4169432579004164341805),(930,572024229798355023),(931,1108003719122149526),(932,57180980633668),(933,218256615055366),(941,69827377741886),(942,68010120971497629306437765),(943,26642366473),(945,139103657705574),(946,936853736726339726),(947,491573),(948,6510231629),(950,4169396558455429054545),(951,113260906021007),(952,30829748429675369062522886),(953,572024230469492798),(955,6509740049),(958,4161183766),(959,114905475416096),(960,3557105686),(963,137454054760658),(964,12819202210),(965,1040450275608117380),(966,3557179428),(967,3542202753600629358668),(971,140754603163894),(972,141295700902008),(973,1139543212446990532),(974,38387195225429858958237718),(976,1153061708446924950),(977,102266461036706),(978,4575224925327723184148),(979,136905774579798),(981,1153060609002799292),(983,3320765255823988736044),(986,102266460979345),(987,16980517069),(988,9076901592632139636942),(989,69825498669118),(991,26642407428),(992,572019281996005438),(993,9408956502255955804280),(994,932341889620869256),(995,139104932864215),(996,8707709976289488437393),(998,69827377725500),(999,1099005867595538637),(1000,74357940935341591244529842),(1001,50581561843732),(1002,843863),(1003,1342332936),(1004,4161183782),(1006,104463134507046),(1007,104463134531622),(1008,4612235519711716900941),(1013,11207589910),(1014,4026966052),(1015,69825498636358),(1017,16980336855),(1018,1139538264241840292),(1019,4132561606655657492524),(1020,6174449700),(1021,62128917282833),(1023,468427692728123400),(1024,69827377856604),(1025,62128917299292),(1026,76473634987712128990503090),(1027,47833453740054),(1028,8523227183),(1030,62128917299232),(1033,12818227238),(1034,9445881507353825304783),(1035,1130529964804464845),(1036,62128917282848),(1037,1044950026273980580),(1038,62125628530726),(1040,508960088904769544),(1041,62128917102633),(1042,109408991060009),(1043,3557081110),(1044,11073396756),(1046,62128917299217),(1047,69825498677327),(1048,1121526065158439108),(1049,6912925737),(1050,4026966036),(1051,140750106255527),(1054,27179261958),(1055,53329065590801),(1058,4132561614353581309996),(1059,9445872513900344991932),(1062,434212),(1063,68725651308604),(1067,9003056067342383816868),(1068,11275468809),(1069,508967237542346793),(1072,981897982156013608),(1073,68725987065888),(1075,134155989524643),(1077,1134986279256858657),(1078,140754468331687),(1079,62125158744081),(1080,3542202753600629342279),(1081,936845491127328910),(1082,563000534983155732),(1083,1144032512986611838),(1084,405366852047486982),(1086,72543814246061062355009672),(1088,4649007398023202455628),(1090,68727060832288),(1091,68725986951200),(1092,9408979022453518598306),(1093,2751643668),(1094,1130522268155822230),(1095,9445818464106941358256),(1098,140201625510042),(1099,572024230469492830),(1101,990895283725566097),(1103,38387527064138660698177552),(1104,68726725271643),(1105,127008022798471),(1108,495453140528185385),(1109,50583038468167),(1110,69827377872990),(1111,9076870067985173766183),(1112,508963937061052424),(1114,414374051772399622),(1115,9371594577066536017940),(1117,1099002567047020653),(1119,1153060609606951100),(1121,572025879736934494),(1122,92368640589844),(1123,5030646720749089049756153724919879),(1124,9003056067339632058501),(1125,2617507847),(1126,1085494518219325606),(1127,74962403908141019048517649),(1128,9372026932528314458153),(1130,3837206520499141869576),(1131,4686017992406793510960),(1132,626471412470813050467133530206),(1133,1071971074416623761),(1135,508963938873499696),(1137,69827377872958),(1140,66523675041828),(1142,1116994974048518160),(1143,34088216174613),(1144,307043285955930541509908742220),(1145,596758434119235748101247860910),(1147,507923),(1148,69825498669088),(1149,17114833111),(1150,468412297619251205),(1151,47833453936662),(1154,104463672156295),(1155,468430992672604201),(1162,140754602655920),(1163,118210251858055),(1164,792728651904958600),(1165,936845489248239751),(1166,2751725590),(1167,17114833142),(1168,4685981960860727042128),(1169,98531217821735768159494183),(1171,66800715545551981398753420),(1172,9408970012505484394658),(1173,567488191758975020),(1178,1148555359906619582),(1179,1117010915222388856),(1180,69827176046639),(1182,9445876983410548113534),(1185,1135037413259452634),(1186,468430990793490473),(1188,2751725573),(1189,468430992672809039),(1191,3320765255821505380356),(1192,8523595835),(1193,77380587606848379209236642),(1194,572024229395554336),(1195,108312969494662),(1196,2751725588),(1197,3837206520499544596488),(1198,468396903785209861),(1199,118761685434439),(1200,118761684787223),(1201,572024229395554366),(1202,1144011620587798544),(1203,8523726907),(1205,1085494518219399313),(1206,224306882388046),(1207,222104771739692),(1209,76473450268042321884119185),(1210,8389353532),(1211,981902380337037398),(1212,1148553160883462334),(1214,6174761028),(1215,1139547059999326328),(1217,9150557956290238251128),(1218,17181958382),(1219,1153054008510218385),(1220,936845489248256133),(1221,8154384215269987958924),(1222,1153060609002537147),(1223,15053106175678301700140),(1224,9445881518900374765730),(1225,1824027674583752780),(1226,1783495277937418316),(1227,1080987069898653895),(1229,120409140920460),(1233,8523368657781697724548),(1234,990904630581035153),(1235,936845491261546636),(1236,792713258406576263),(1238,4686035995257410584622),(1239,468427692862636064),(1240,31131979902594524645572612),(1241,5172623572859092951346104903368742),(1243,131407076188294),(1244,837764099563708551),(1245,29140346839060),(1247,1099002564899086405),(1248,62129319985231),(1249,126455112474729),(1251,1099010816069132452),(1255,252569087896788934609271578630),(1256,68725986967572),(1257,69825297104934),(1259,17114808569),(1261,6376087572),(1263,139104395952316),(1265,136904298954968),(1266,17114833116),(1267,67076786634805),(1268,139103724478633),(1269,140754603090095),(1270,140754602549398),(1271,1153060607593504956),(1272,1153054010859290769),(1273,1148550411634614491),(1274,1153060609606951132),(1277,140754468872412),(1278,132506252443856),(1282,9335178535359059959996),(1286,1108004270019068039),(1287,140752589619405),(1288,118761685901447),(1289,1108012516356276359),(1290,161084896190480),(1291,1139543212446990500),(1292,77380661420850671200813262),(1293,138003206561927),(1294,572025879736934462),(1295,9445818464655153545404),(1296,405371799984447506),(1300,1153061706366836926),(1301,57179973910569),(1302,123709555318929),(1307,1085480221950484616),(1310,5839044670),(1312,1108005919353659542),(1313,1139543211977179324),(1314,9335178535360133562461),(1319,563017030140936269),(1320,71939646596776409689276550),(1323,4685878361574743728172),(1324,57181114834985),(1325,63174011882691587900489890),(1326,3556843525),(1327,139104396083420),(1328,30829305680793252013326340),(1329,68725986852924),(1330,131956831363177),(1331,614092012816045240081272307845),(1333,563017029805056045),(1335,140754468831459),(1336,563000534513369133),(1337,468427692258238472),(1339,8523620439),(1341,53329065574417),(1343,544996034964144169),(1344,37783101318059662709833774),(1345,1148536116372553878),(1347,6912548900),(1348,67076786708530),(1353,1099008066618425485),(1356,544992182982221832),(1358,1153025970024071330),(1359,9335043388883439091857),(1364,5838807060),(1365,1139544862318452957),(1366,1139548161054703836),(1368,4094124070),(1369,62127776235561),(1370,6644531220),(1371,27447697414),(1374,68727664689229),(1375,1315079681783144452),(1377,16980582641),(1379,37783101318053064498905094),(1380,1148536116573946006),(1381,140753663434957),(1382,508963937866604583),(1384,38386900045993434027507756),(1385,314474553374966069314552496169),(1386,1117024657037074513),(1387,1623493642813708484612),(1388,508967238012510256),(1389,314474553079813658334267293740),(1392,495453140527923222),(1393,495453140527947798),(1396,69825901010991),(1397,572024230469156911),(1399,4686022496006420889679),(1400,38385534833790349327089670),(1404,2140020493476518051844),(1405,5838979125),(1408,1099008067021586636),(1411,8389492827),(1413,9076870068535266394247),(1414,57177826205732),(1415,572010485366104096),(1418,56629010014249),(1419,4685981958660092977200),(1420,1108020212937572502),(1421,62129319575593),(1422,3556950024),(1423,139104865665144),(1425,4685981958111477760041),(1427,56628405936150),(1428,140203907670230),(1429,68723436593172),(1432,6308945958),(1433,68726724976693),(1434,69827377856572),(1435,14160723988),(1436,74356907868128912960397353),(1437,468426593418207273),(1438,31131979916107522685370389),(1441,4021858607171692167176),(1442,67076786634771),(1443,572019281995571222),(1444,140203907670214),(1445,1099010816069132484),(1446,1783487578738401321),(1447,217711691669582),(1448,29139809763333),(1449,3557105669),(1452,140202833838288),(1453,16980517084),(1454,9445872504552885289125),(1457,1153060607593136290),(1459,1639371844329504829),(1461,9445849990953130721400),(1462,274751466596843564),(1463,29017724957491957525372972),(1464,1135026966690889852),(1465,1035947774888738918),(1466,141304357847136),(1467,47834259169287),(1468,1099005865582026916),(1471,120958896726156),(1476,9445881515601101832342),(1479,1315084628981489668),(1481,9150598490336890331256),(1482,9335183018066892357672),(1483,1153060607928680610),(1487,405366852517273606),(1489,2292169807571370176393482675994628),(1491,76171329727821077353693316),(1492,132506252435664),(1500,77078245480486929828397206),(1503,4612104896077579534380),(1504,567488191758958631),(1506,38084373326078362148765718),(1507,68727060832350),(1509,1548341),(1510,837764099563724943),(1511,120956212314173),(1512,4685981960860659482665),(1513,558479892791279653),(1514,558480992504234021),(1516,94568872886422),(1519,140204713083100),(1522,66498521056200662296199208),(1523,8121016407),(1525,9445872480910432387234),(1528,160532254752772),(1530,5192923329041194570895913798467746),(1533,131956831232041),(1534,562979093835259945),(1535,4169459613796068098093),(1537,238718270792957957),(1538,14027366532),(1539,1035951067718557792),(1543,633901773675207330398156898449),(1545,113812205387921),(1546,508963937866588197),(1547,51682885386247),(1548,544997684701659216),(1549,69825095983126),(1550,139104396042404),(1551,53332152754193),(1552,136349106503689),(1554,9076838540037728886919),(1555,9999400968),(1556,1819524072674279468),(1557,1080943082923106385),(1559,9445579712296412626993),(1562,1837521980321570894),(1563,1144046255204147305),(1564,1144040757646008425),(1566,38387859393796452441759781),(1569,4464607518428148318249),(1570,16980517089),(1571,9076766473646992687112),(1573,1117015867320221846),(1574,218256413868036),(1576,74357719601440902301991080),(1577,135802438254779),(1579,140204511600855),(1581,16980385997),(1582,77380144848943670346965168),(1583,1139530566855147724),(1584,1035947775090065607),(1585,572019281593229374),(1586,9408884439714182652111),(1590,118761685827763),(1595,123709890871459),(1599,60480119693319),(1600,6174449683),(1601,797194311400996872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c0b588c708e5 0x53c2678529062e 0xe34467818f05c2 0x1b445881910db2) (w 0x12b428c858f041e 0x2bbc36b4059830e 0x942036c59b160e 0x61c02e409182a2)) (q (w 0x24e3b3836e80bb 0xb1c16b8bcb06dd 0xe8a04bc72d0bfa 0x29611a82650b92) (w 0x1b6c39687a70e39 0x2d441b740b58c12 0x292068c26f0de2 0x71c06880b51562))) (q (q (w 0xdbc04980d7109a 0x1c8c13786f102e6 0xae457840938016 0x141c4478976816b) (w 0xae439683cb058a 0x78c16b826d022a 0x9bc3788bfd056e 0x8d4049872b0c26)) (q (w 0x1efc58a820706de 0x1bc4005872302aa 0x1c9c25f836f04de 0x1c8c13786f1150e) (w 0x12ac0b9818f0016 0x1bc4037800b0e46 0x34c4d840d184de 0x172405a82b9049e)))) (q (q (q (w 0x38c0b982350fb2 0x3443d3814181ce 0x1bc4005872317fa 0x8d4049872b04de) (w 0x1c8c0b9826506de 0x9bc37882350016 0x81c46a40d186de 0x9940a080f7012e)) (q (w 0x1cac5fe81730fb2 0x12941b782350126 0x1bc005872301a2 0x207204bc26f0de2) (w 0xa440aa8c4d169a 0x5cc04b8835049e 0x1cac11a800b0e46 0xdbc13786f10126))) (q (q (w 0x34c601409381a2 0x1f6415c80a4812f 0xe1a052c15502a2 0x149c45082751272) (w 0x22b44718b3515de 0x14ea068c59b0fc2 0x9620a0c0a31136 0x28a0aac23f0536)) (q (w 0x9620acc42f0e0a 0xf6c1a5856d032e 0x30430687ab117e 0x3940204191855e) (w 0xec41bd85a48083 0xf1418a83110826 0x23b448c41cf878e 0x2d0a0d9c1b30d96))))) (q (q (q (q (w 0xd0c26b41e382a2 0x105c01c87208493 0x9f6049872884ef 0x7ae0f581ef0fb1) (w 0x7be0d686730579 0x9260d482491665 0x1804163811505ad 0x1c9c11585070e4e)) (q (w 0x4563938601130a 0x18042c782c70549 0x1bc436d806484ff 0x9f4393811504fe) (w 0x45610484f280cb 0x2cc43f7879d0c59 0x9fe069843501d6 0x1ee214dc56312f1))) (q (q (w 0x58412c42a58aae 0x58c12c42bd844a 0xb262ea804c858b 0x187c4c983530f75) (w 0x20bc35286a7108a 0x1782179c5bb09ae 0x734179430983d6 0xd0e10086fa85e7)) (q (w 0x14221a9c5830be5 0x92a141c60f0506 0x133c556424b8942 0x166414186f30496) (w 0x15f410086fb112e 0x2e52125c8c30dfa 0x46e0a187b70236 0x155455b80b91189)))) (q (q (q (w 0x11f4389832110f2 0xc5c17282e305ea 0x218442c83f10632 0x27f41bb8399073e) (w 0x166c45684f905da 0x11ec4e1811b0dfa 0x80437d824b0df2 0x46e5ad86f88173)) (q (w 0x2004527827505e5 0x166c3ad8725082e 0x50c5ad86fc8287 0x92c37c80b90de6) (w 0x139443040b9809a 0x1bd400582708497 0xddc22b42758172 0x173c23185e3099e))) (q (q (w 0xbce141860f0b32 0x200429581c3177d 0xe34320819a86b7 0x1a34583835b0642) (w 0x22b426182bb09ea 0x111417986fd0eb6 0xa0a0cdc28f12a2 0x1d6c2f186fd0b32)) (q (w 0x166c14186fc86b7 0x30417943738b32 0xe1e2218b3485e7 0x13d417986fd0986) (w 0xd6c15d83730bbe 0x254413a82af0336 0x1be419a82c90dfe 0x66e05c86f50016)))))) (q (q (q (q (q (w 0x9d603c80dd0249 0x3cc179c0790775 0x1bf415683df0f16 0x12422786bb082e) (w 0x1bcc1f78389105a 0x1be419a80510336 0x1bd400586fb0da6 0x15f415540518172)) (q (w 0x2e437a8051096a 0x50e0a1804c8337 0x124c24a83d9016d 0x1d6c45682b709da) (w 0x185c2308463073e 0x86c2c6846b009a 0x50c37980290de2 0x12d40cd86fd0a32))) (q (q (w 0x1bd400586fb00a2 0x154c3ee40518172 0x7ec55887af0ed2 0x1c940e681df0586) (w 0x13420b88010b36 0x11ac24a8c5102d6 0x86c0658be4816f 0xcdc17186f9078e)) (q (w 0x259c15d8a571502 0x73405b84ed11c6 0x10dc4008725051e 0x105c026859b0862) (w 0x2de2c680510dfa 0x23c426783371601 0x1be419a83891832 0x1341558431086e)))) (q (q (q (w 0x15f42d986fb00a2 0x50e1c48c188173 0x2c23584ed0171 0xfbc3c540b9816e) (w 0x1b4c2378471006a 0x111405b846b0afa 0x1774130419b8016 0x1be440281430466)) (q (w 0x133c27284db10c2 0xbe40b5804d0336 0x15f405c8493092a 0x16342358051016e) (w 0xa0a05bc00b0df6 0x2e627288610b4e 0x9e40688b070131 0xf2402880b90dfa))) (q (q (w 0x1be419a84cf0de6 0x1b204cc04d0016 0x1b613c80d109ee 0x26205cc37b0a49) (w 0x124c17c82eb016e 0x1e1a04cc58d08d6 0x102409a419b8ada 0x7e40fd819b0aea)) (q (w 0x137443083b70306 0x2c2c05b86f30132 0x11ac24a849305f2 0x15c05640998b1a) (w 0xcd41888315071a 0x15040f981fb0df2 0x1254585800b0306 0xd4602849305d6))))) (q (q (q (q (w 0x11bc23882e1005e 0x2662c6846b0132 0x2b606b81a70ff1 0x1b4056851b039d) (w 0xcd426182c90dfe 0x1b606b800b0df2 0x60c0fc81fb0fbd 0x12540b58099055e)) (q (w 0x2662c6846b1616 0xebc036835d0879 0x1a4c3c389e70486 0xaec1368659028a) (w 0xf240288967023e 0x156405b86f308f6 0x238c2cd82af0aba 0x15f437e809909da))) (q (q (w 0x130c43840ad809a 0x35c4ed86f900da 0x91c54e406d80a2 0xadc03685030c2e) (w 0xf24369804d11c6 0x13b405b86f308d6 0x290a036c0ad0132 0x53c1a2419b83a6)) (q (w 0x35c237847105c2 0x133c3b68524834f 0xcd406b89db034e 0x1b437e819b0df2) (w 0x2c23583c900a2 0x26427680b70de6 0x143c125406d815a 0xa0c15885cf0b4e)))) (q (q (q (w 0x1b4c29f80c10c1e 0x26405b86f308d6 0xc2a0cdc06d015a 0x69e2c6821b05f2) (w 0x11bc23880f112ad 0xbfc10184cf026e 0xcd4185851501a2 0xadc2c6846b0df2)) (q (w 0x2c37e84ed11c6 0x118a0d3c5d5034e 0x140c30b80a3143e 0x1b4c47182b7034e) (w 0x26427680b70de6 0x66c37e806d015a 0x59c270406d809a 0x21644628b1d0196))) (q (q (w 0xa0c23185a70ba6 0xbca04cc57d0c1e 0x1bcc3bb86bb069e 0x2c03684b50132) (w 0x4940748a928133 0x59c157834f01ba 0x2de4df83c6815b 0x1dc2056c0ad0df9)) (q (w 0x47c15d82b90766 0x2b43be882701ae 0x19dc04c86fd0b36 0x11ac23d80f101e6) (w 0x384026806d096a 0x200420b85ae8133 0xf245b684d3160e 0x8ec2cd8aeb0986))))))) (q (q (q (q (q (q (w 0x238c1b1823b070e 0x130c2cd8aeb00a2 0x1b425a86f9009a 0x1a24544865e81e3) (w 0x98c01f817b0c9e 0x8d4078417b84c2 0x238c575836302f6 0x11ec02884c30b36)) (q (w 0x13403684b50df2 0x9643078b5c81e3 0x276c21880cb0de6 0x66e060857d00a2) (w 0x173c4d1860f07dd 0x2c12c846d02ce 0x15fa0d3c0c10afa 0x32c1e28879006e))) (q (q (w 0x17841b1819b034e 0x8cc2a68553047a 0x1b425a80510da6 0x3c437e8099009a) (w 0x2b344e783cc8337 0x21820e7c389086e 0x173c37784e505f2 0x73c379860f0506)) (q (w 0x1b4c40281a70196 0x1634235847b00a2 0x15f404c84b50df2 0x5ac07886fd0182) (w 0x66c1308263007e 0x66e036849f009a 0x15cc28483ef07c1 0x1634005819b0ada)))) (q (q (q (w 0x66e07886fd0132 0x69e3ec80d7039d 0xd8c430833702f5 0x1bbc2f08aeb05f2) (w 0x1bcc14183730b4e 0x1f6401f816b034e 0x15f40cd82350efa 0x11ec02880f10dfa)) (q (w 0x1b424f84b50df2 0x16c10840f1809a 0xf9c54082eb07a2 0x16e26983ab075e) (w 0x16c41dc80ad05b9 0xdc02d85550466 0x4cc2ea846b0da6 0x176c13882af0132))) (q (q (w 0x1964333858d056e 0x344269826d028a 0x1442ee849f0016 0x1b425a86f90dfa) (w 0x13407882b90576 0x84c52b405b88f6 0xec45a240ad8e92 0x16c05682e50c42)) (q (w 0x344269826d028a 0x1be423d86fd0986 0x1774036849f096a 0xae415d80510bb6) (w 0x1c6202dc04d01e2 0x183c06082d703ea 0x4dc13882af00b6 0xadc04c800b0da6))))) (q (q (q (q (w 0x19e417b405b81e2 0x714478865905c6 0x10dc0a18ad91502 0x16c37983890862) (w 0x3c42ee82bb0572 0x127c25a86f9009a 0x2c23d86fb00da 0x1c5202dc3c900a2)) (q (w 0xb8c1b883c701fa 0x50c54088f1082a 0x10c421b82010df6 0x1bd427784a30712) (w 0x14940e2865880db 0x10f41c186930a52 0x13bc25183c90f1e 0x81c33586fc8133))) (q (q (w 0x11bc26788d7160e 0x120c23380d7055e 0x146426284a3060a 0xfcc4be82e113b6) (w 0x1441fd85e1056e 0x16c37a84ef0df6 0x198463f883c815b 0x2b42948525038a)) (q (w 0x13bc251809913b6 0x1bd4028806d0de6 0x1d2c05d406d80b6 0x18c412f82af021a) (w 0x6b4136862108de 0x71401d85e1099e 0x15242a784670a4a 0xc5c17082e50aa2)))) (q (q (q (w 0x252c1bd88df0912 0x1b418f835d0e92 0x128c28c8051098a 0x1b602d86f509de) (w 0x161c1f484bb01e9 0x1b6100806c8133 0x2ee15c81bb0de9 0x3c62058acd098d)) (q (w 0x1bd427784a30712 0x3c627780f081eb 0xd641c180ad0f1d 0x1bd425183c901e2) (w 0x2ec03680f50de6 0x1b6100805100b6 0x2b617183810621 0x318205dc06d0235))) (q (q (w 0x15ac1ee845d102e 0xd74171878e81e3 0x21641f883170632 0xddc1cc839f10c2) (w 0xf2402882ed13fa 0x1be410086fb094e 0x111402d86f500da 0xdc407e831881eb)) (q (w 0xf3442282e30702 0x4bc40082f5039a 0x10c421b84170e4a 0x1bca086c59b094e) (w 0x2ec37e810d01ea 0x14403682010df6 0x131a02dc05b0dea 0x132036c93903c2)))))) (q (q (q (q (q (w 0x10d4026405b80b6 0x1bc402880290de6 0x262028c34300b6 0x96202dc00b065a) (w 0xdc1e6409982ce 0xd9a05dc0cb0a02 0x8c0ab83af05c6 0x35c3fc83c3078e)) (q (w 0x99c0ba8b6c81eb 0x263a086c0e7065e 0x2ac4530831d143a 0x2adc33782950356) (w 0xed406a810d107a 0x3d42c988f70bc6 0x20042cd85c1039a 0x46e0268051081a))) (q (q (w 0xfe3ec803f0ef9 0x80437d80290235 0x108437e886106aa 0x1442228429084e) (w 0xbc1a586ae8237 0x154c47785b6825f 0x1eec43c83c1116a 0xed42c980cf021a)) (q (w 0x20bc40087cd039a 0x20040e6882f01ea 0x1bcc028840d0f9a 0x3d2026c04d0236) (w 0x13bc60c8ad9038a 0xe24028840d0dea 0x146419a82c90dfe 0x51608d86f30df6)))) (q (q (q (w 0xec401e80d90cf9 0x2b41e3871505ee 0xf61c482e30ed2 0x94c27685dd036d) (w 0x11ac17c858d007a 0x80419a814508f6 0x103428c8389089e 0x104378811b0de6)) (q (w 0x21841aa82c90dfe 0x1bf402884230856 0x1d2c1e6403d809a 0xd544ca803f028b) (w 0x1bf4211842b10c2 0x144206844f009a 0xb2437f811b0de6 0x2b424087d882eb))) (q (q (w 0x103422785dd02ea 0x46c37986fb059a 0x86c37a82c90dfe 0x10ac430803d0df2) (w 0x1bc437e80510846 0x2fa0bac04d0082 0x2fe1c083550896 0x1aec046804906e9)) (q (w 0x13b40ba83770716 0x1bc401e86f9059a 0x108c21588610082 0x1bec02686fd00a2) (w 0x120a0bac11b0de6 0x177c2a4854b1156 0x35c1e640bf817e 0x10ac430835505ea))))) (q (q (q (q (w 0x5120bdc40d0846 0xc5c24489950076 0x2fc227817b015a 0x103437d82cd02ea) (w 0x1bd41aa811b0de6 0x218401e86f90436 0x1bf402884230856 0x1bfc02680410de2)) (q (w 0x270a01ec2010592 0x964636804905f2 0x324508867702ce 0x15f402086f107de) (w 0x20bc01e80bb0182 0x1bfc08d86f30df6 0x10ac430840d0592 0x13437e80510846))) (q (q (w 0xce400e403d8402 0x18a412c4049878e 0x1460658258809b 0xdf2056c5a90031) (w 0xf942e540bb8712 0x1e2424684e702c6 0x75416b80c108fe 0x164413e40bf8182)) (q (w 0x2584244411b81ca 0x9bc419803c828b 0x3b20bacb1f0126 0x278c1b4840d166e) (w 0x3b606b83e908ca 0xb0c102417b8c1e 0xab45b18837042a 0x10a4231836d06d6)))) (q (q (q (w 0x5ec138860f0dce 0x3b4391417582ea 0x3b6072860f0016 0x2faa0bdc0e10f01) (w 0x12643c4850f032a 0x228c25c89e90926 0x11ac2c682f904e2 0x3b458f86e70e7e)) (q (w 0x296a076c60f02ea 0xb0c43682710f46 0x2e5c23184e70372 0x163c3078429046e) (w 0xba423f40ed81da 0xc8c0768175800e 0x1adc0058b7281db 0xa1420f89ee832b))) (q (q (w 0x3b430782ad18b6 0x9a401e40ed988a 0x2fc0b382e88337 0x139414240bf8322) (w 0x4040658098834f 0x6b607682688357 0xa142318369188d 0x145c27285610ad6)) (q (w 0x10a411b848f0a42 0xf4076806f0c1e 0x16140d341ad835a 0x123c2d380c10b9e) (w 0x69e30780ed0852 0x13840eb81670105 0x10a406085cf0196 0x69c191860f01da)))))))) (q (q (q (q (q (q (q (w 0xc22041c11b035a 0xc9c1d240ed8576 0x105c32e411b865a 0x38c073861a834f) (w 0x2c7401d86b4835b 0x190c32681ad104e 0x47c614403b97e2 0x105c3a941b78576)) (q (w 0x716072872c8377 0xea0e7c12f0249 0x57401e403b846a 0x74e253894482bb) (w 0x2120f0c3891855 0x9bc01e41f3895e 0x18542fe873883f3 0x80606e825883f7))) (q (q (w 0x1254175816b100d 0x742101c0eb0926 0xadc51e826705d6 0x13fc07582030536) (w 0xd1c00441d18b12 0x4743e280b3080a 0x1e416982d5024a 0x84611381dc8407)) (q (w 0x8de30082c105ad 0x90e25184ad0e7d 0x1b2a123c0dd0131 0x482125c6c10052) (w 0x40206dc10f01b6 0x1a0c1e6875f090e 0x276c4e083b105c6 0x12b455a83c3078e)))) (q (q (q (w 0x94e01f83cc8243 0x88a134c4c10f35 0xcdc19083910136 0x1a8454c82e90426) (w 0xc541ab82eb119a 0x141438d84b31456 0xf4000869d00de 0x111416c814905c2)) (q (w 0x26e43382e88003 0xd2c5e7426f85b2 0xba406b80df0e2e 0xb8413782af005e) (w 0x20c000868481bf 0x634e80df0982 0x1a7425f85790135 0x434f80290dce))) (q (q (w 0xa3c026400185b2 0x298a06fc84f0137 0xf1a04dc4170136 0x52c20b809b01ae) (w 0x5d41a58a5e8137 0xb6434e86e909b6 0x32c01781ce84df 0x73e53183c7051e)) (q (w 0xb8413785b3082e 0x11fc000c0010d46 0x20a423b426f8d0a 0x416f869d09b6) (w 0x9a6134854484f3 0x1d9a13ec30d08a5 0x38411a81ed09aa 0x155c13c428381ae))))) (q (q (q (q (w 0xb7416d828307c6 0xc94342833118be 0xfbc06b826f0656 0x1a8a13cc58f088a) (w 0x9e634282790106 0x1a7413c82690d6d 0x1a14198800105be 0x9a6137832b064a)) (q (w 0x9aa137c01104dd 0x162c094426b8bf6 0x9e62c4850a8253 0x19b2122c58b0489) (w 0xe74180428398ee 0xa6e2bb8352852b 0x2aaa155c00b1431 0xad44b942b18afa))) (q (q (w 0x42628181088583 0x452164c58b1321 0x7940364115894a 0x3c62b080f080db) (w 0xf2074c5b301d1 0x88401e41e5843e 0x85610a803c843f 0xf2110c2290079)) (q (w 0x130401e42298456 0xb3625c803c8457 0xf216cc4bd0079 0x85c01e422d845a) (w 0x1ce039803c842f 0xf2038c0710079 0x5f401e41a38346 0x5fe0bf803c82fb)))) (q (q (q (w 0xf20adc15b0079 0x66401e415f82be 0x64e0c9803c8333 0xf20cfc19f0079) (w 0x61c0c1403d834a 0x5a60c381688307 0x1da0d2c1870989 0x61c1384077830e)) (q (w 0x2fe0ba80be830f 0x2fa0bac519119d 0x1a1413783250c1a 0x14205fc69d04d2) (w 0x2a1c1438101029e 0x31b4070845b00de 0x11e434c82a507be 0x146350832b05b6))) (q (q (w 0x1034134c8010d31 0x14d426f84630592 0x185c0a78477099e 0x61c15783ef150e) (w 0x8ac028800105be 0x127c05f84b50d42 0x2cd2028c69d097e 0xaca0f1c29303c6)) (q (w 0x11d4157876708b6 0x2a640a781c10c46 0x416f8173150e 0x60a137c05100de) (w 0x163424c849303fa 0x7f602882db05be 0x7f60fe826f0d41 0x9be157815d08e9)))))) (q (q (q (q (q (w 0x200414782370d31 0x9c60a787f8846f 0x133c26f82370b85 0x105c114827108e6) (w 0xb7c000826f0d3a 0x104211bc051017e 0x11cc30b84df0f12 0x7b4147814f08ea)) (q (w 0x1a8c11a80d7049a 0xb7c0fe826f046e 0x7f6028869d0002 0xf9c07083d50075) (w 0x12cc350826f0b1a 0xb6c00082df094e 0x1a3a11bc05105ba 0x8dc0fe42718b16))) (q (q (w 0x7f40fc871a83fb 0x8dc0b4836e846f 0x15e4418847503ae 0x416f81fd0e36) (w 0x75c0b4405180a2 0x75e2bc883108ea 0x9a20fec22b04dd 0x12fc0eb42379692)) (q (w 0x434e818703af 0x27c403a426985be 0x8a4351803d0c2e 0x35c32e840d082e) (w 0x51c23984cf0292 0x9a4115800100a2 0x7e203ac0bf0d3a 0x1a8a0a4c71b03ae)))) (q (q (q (w 0x1d434f80290cea 0xb7c000869d0292 0x2c41986a080eb 0xb7c000869d03fa) (w 0x11d20a4c0750e36 0x1a7402884bf028e 0x1c6c21f82df0002 0x5260a4869f00ea)) (q (w 0xf320ebc075050d 0xecc2068c7706aa 0x96429a80cb13fa 0x52c157847508ee) (w 0x434e8051028e 0x52e0eb807505be 0x69a0ebc8bb1001 0x26c23b84cf029a))) (q (q (w 0x41578051028e 0x1a8c05f807505be 0x133c0d340518296 0x1a8416d82368137) (w 0x11bc2548147099e 0x1a7415781fd08ea 0x127c03a82df0002 0xa43518417010a)) (q (w 0x2fc028869f0292 0xbc41ea8a608003 0x6c12740518086 0x135203ac0d30202) (w 0x37415e40bf835a 0x211a0a3c56d0ab2 0x4d20a6c5a7055a 0x10dc4b641fd8116))))) (q (q (q (q (w 0x2e211bc45508a6 0x85c4d340b989e2 0x17b449485ea84d3 0xa96012807684df) (w 0x13bc36e88711151 0xace20d8413094a 0x1cda15ec333026d 0x26e40a442db983a)) (q (w 0x4cc09b810f0222 0x85610a81bc85bb 0x86011802103d9 0x1eaa16fc0711351) (w 0xda462e42b18562 0xbb61728ad685d3 0x12d426d8bf50561 0xedc36842b183aa))) (q (q (w 0xf342a7848685e3 0xd40b442f38786 0x14340f281bc82d3 0x17ac2f682d70b5a) (w 0x6f40ad885685eb 0x15642d682850a1a 0x1b8c2f581790bda 0x24000417988d6)) (q (w 0xe4c004c013001e 0xb6411483a9111e 0x30a007c4ff13e6 0xb64281817d0212) (w 0x4e1148a9d08d6 0x56c03d821f03b9 0x4260e1873a8187 0x6c1d780bb0631)))) (q (q (q (w 0x840f683c7078a 0x2fc321401b81b2 0x26dc1ee40bb97e2 0x17ac2f6856b1436) (w 0xb840e740bf8b16 0xfd41fb40d9882e 0x3844af8a72839f 0x1d0217bc77700d6)) (q (w 0x16ec55a43018b3a 0xa1205cc9c10172 0x246c058807d0112 0xe6c1ca82848113) (w 0xccc56440898112 0x162c5dc81370ad6 0x23a184c0f3060b 0x2e456383cd160e))) (q (q (w 0x234004408f8766 0x1c006814a8617 0xb1c15e414b8022 0x213426a80e107be) (w 0xfbc0cd82350ece 0x4845e342bd8b1e 0xde44a5844e8623 0x29c406b80f5156a)) (q (w 0x2efa18ec235082e 0xa4c1e6808f0c46 0x2cac047c3b30172 0xc74399852f0ece) (w 0x841e340b98336 0x66c18ec0d70076 0xaf405c872f082e 0xb1c05f40b994ca))))))) (q (q (q (q (q (q (w 0x18042c783ef017f 0x8d405d40b98172 0x6c05dc84d0ece 0x16b40f282148037) (w 0x22c20f2c5eb05ae 0xb1c0f2406380c6 0x66c3018767051e 0x2e605c814b0b16)) (q (w 0x1c520a5c4ed1269 0xc420f2c02114ba 0x35c05d821584ee 0x1c84393872303ca) (w 0x9de05c8a65010a 0x21406b86ad180d 0x2e413b851900ca 0xaf6014803884ef))) (q (q (w 0x2e60cd80b904ee 0x3fa13bc0e11771 0x139c06143118916 0xb842b8804c8187) (w 0x136157847308e2 0x44003800d0001 0x363718458800f 0x1b1a008c4170639)) (q (w 0x20d40f68b2b0526 0x7741a483a0863b 0xc7e03d80b30f8a 0xc9601d80170f15) (w 0x2e8a193c3990011 0x2e20f2c1e50712 0x4e4444432b859a 0x17dc13c80070afa)))) (q (q (q (w 0x163c1f7832484f3 0xc9605c847b000e 0x2e42c4891f067d 0xff4390432d864a) (w 0xc9419680110a5e 0x6a192c0b908f6 0x5e200dc74f0232 0x11ac08ccc65058e)) (q (w 0xaf42c48603001e 0x66c19580b9064a 0x1c40798054801f 0x2f0202ac2ff02fe) (w 0x152c22485c114d6 0x132c5bb8c170206 0x33441381e714c2 0x85c10240b981a6))) (q (q (w 0x14340be82cb0116 0x5fe084892a82f3 0x1e0440e80e30dc9 0xb2e02e800e842f) (w 0x1e0410b87bf1699 0xc960b28726842f 0x99c57182b70295 0x52e2c5827702e6)) (q (w 0x9de39b83ef1671 0x163c163814b0ad6 0x1d0400784af0b16 0x9e613c832b801a) (w 0x9dc3c58573048d 0xabc2c5800707de 0x163c1958279069e 0x310a13bc00f0596))))) (q (q (q (q (w 0x153c44084f106ba 0x69c4e889db09a2 0x134459d888084f3 0x12bc1e481a713b6) (w 0x1952195c417089e 0x5fc261882312ea 0x3dc06a870f0102 0x12bc2ea844f0656)) (q (w 0x9dc44283c9082e 0x69a040c389001e 0x2c1a05bc417016e 0x9620bfc213137e) (w 0x2832016c0dd005a 0x91c195c69d07de 0x3242ac856b0ada 0x163c14382c70296))) (q (q (w 0xb2c39784af0b16 0xa120a5c081001e 0x266c09282d5124e 0x5860b0807f01ba) (w 0x26240b0808b0a75 0x10b41a387b5122a 0x9d40898111017a 0x16406e86c302b2)) (q (w 0x1c2c783ef0f16 0xa1c2d9858b001e 0x9dc040814b0596 0x2f62bf811c8103) (w 0x52e15782250589 0x58650788150011 0x2a62112c2c704dd 0x14ea123c74100de)))) (q (q (q (w 0x17b40fb8001028e 0x315c16389150612 0x1c30182870192 0x1f42137c0810596) (w 0x3cc5644277847e 0x15ac0a3869d05fe 0xb1611280c918ae 0x204137858b0c06)) (q (w 0x262040c0070596 0x139c3e440998afe 0xa2a137c0c102c6 0x2a1c4d986230382) (w 0x1bc25981731532 0x11dc4cd89428517 0x3740b3807904ea 0xa2c39e846b0f16))) (q (q (w 0xbdc364828701b2 0xb1c47d874f082e 0x1ccc25983ef055e 0xb2c00780070b1e) (w 0x2562145c0810b16 0x245217bc61d107a 0x1bc54c8207050e 0xc24162873c8613)) (q (w 0x204145844516ea 0xb2c00780070b16 0x2b8c07b82788103 0x9ec291851f089e) (w 0x221458d8209041a 0x1c8c118833f082e 0x1c8416580070baa 0x3c25781f30102)))))) (q (q (q (q (q (w 0x53c0b8818c84f3 0x22044ed817f0806 0x208c2618bc706ba 0x53c05b427b80de) (w 0x2de0c7818b01fa 0x11ac118827b067d 0x1c8413c847b055e 0x12bc16580070baa)) (q (w 0xaf4040800f03e6 0x3c04083250102 0x3f64af88228103 0x6b407c86430139) (w 0x44c0ac40f992ba 0x204003827082b3 0x62c0b280648317 0x3e0408519001e))) (q (q (w 0x62e2e081cd0b79 0x1a720d6c60704d9 0xc0a0e6c07100e6 0x792118c333060e) (w 0xfe47b87d9007e 0x1d5a0f2c7bf104d 0x1fcc14242798fe6 0x103c440875706aa)) (q (w 0x206440686d5110e 0x3c1e487510712 0x1d7c0ab823884f7 0x26543258a5d0212) (w 0x1b5411b8105106a 0x8de406838901ae 0x2e3c11c428b84f6 0x29744ca86470ebe)))) (q (q (q (w 0xde418680aa8473 0x17c11c80ab88a6 0xb16082883514ba 0x9ec145853d06e2) (w 0x192c0ab81ec84f7 0x149437b84d90d52 0x26bc1b182e5077e 0x103c19b83c91102)) (q (w 0x20341c48455082e 0xb120abc23704f6 0x3c0ab87510a7a 0x20d20abc27b066e) (w 0x2c20f6c1ed17a6 0x221c13c40b18616 0x8de1aa83790012 0x103c1e2888104f9))) (q (q (w 0x28dc11b801d0e26 0x3c1e486cf045a 0x19c02b837101ae 0x20d200ec05f00d6) (w 0x35c08283710472 0x19c02f801d0156 0x7606b8371020a 0x147202bca370161)) (q (w 0x740ab40ab8c1a 0x15c1cb8008803b 0x2ea058c22d146e 0x135407d831905ca) (w 0x1d9c11a844d082e 0xbb41e340bb909a 0x71c05d81579902 0x743b3884d0766))))) (q (q (q (q (w 0x13bc01f401d81ae 0x1e2205dc9670572 0x2ac058819f0582 0x2ae00382210fe6) (w 0x56c108802f08e5 0x13240ab40b189be 0x30e461b83b3183a 0x1e340e3814f01ae)) (q (w 0xa5a116c767046a 0x105c2a5895101da 0x12441e383c50892 0x1e340e380d70042) (w 0xea11bc767046a 0x3c1168237094e 0x23640a1401d803a 0x8b632083208287))) (q (q (w 0x216a11bc05d0039 0x93a11cc4f70412 0x2213cc24d17aa 0x1c14d427b8f9e) (w 0xa2e087814884fb 0x15a450b81691061 0x6bc25f84db13ea 0x1c2bb860512a6)) (q (w 0xa5e02d832682d3 0x117420080f10555 0x30a078c5fb04d6 0xc418f40c3856a) (w 0xb7c08781cd0002 0xad40d78a9f0246 0x87e003807b043e 0x9ae1ca839b0011)))) (q (q (q (w 0x3c61f4800b01e1 0x3c422e8611052d 0xf2078c3e90bf6 0x52214bc15f1192) (w 0x7343e2808900f2 0x2cc03e80088113 0x2260e68b930112 0xa6e206816903f1)) (q (w 0x5cc11a80a5049d 0x5cc052878c849f 0x105c3a080a5846a 0xad6052872e8557) (w 0xa6c0fc800b0556 0x93e127873c8537 0x1b143328449112d 0x16642678c0f002a))) (q (q (w 0x17342e782c30ad6 0x2c20682ad16c6 0x18242bb8597093e 0x2c12780070b0e) (w 0xf641ba401581ae 0x7d40fb83a7026e 0x139416b8c0f0012 0x5345b185cf0586)) (q (w 0x10340a6c007055a 0xa6c00a86090aee 0x8345e8401583f2 0xad20facb1514ae) (w 0x5600a81f90016 0x1d02127c4170e9d 0x2a040fa42ab882e 0x2c5415d82b90832))))))))) (q (q (q (q (q (q (q (q (w 0x7d406b827883eb 0xaec36e8431086e 0x2c1558235162a 0x2420fac24f03f2) (w 0xacc39740918526 0x1ccc0fc83c90016 0xa6c00a81f5080e 0x10345ef8750802b)) (q (w 0x1ed449e41f58aee 0x21bc00382ad0d9e 0xa6c0b987428537 0x9f45b181af0372) (w 0x7d4003800b081a 0x16cc3cc840d02d2 0x9c4264416983f2 0xb1c5c441b9800e))) (q (q (w 0x8d4264826501c2 0x6e42fe82ab02e6 0x5a40fc800b0992 0x8c41f34169802a) (w 0x275c1638a830ad6 0x8d40b9826501c2 0x7e4005872f0b0e 0x5600a81690e72)) (q (w 0x114a0b4c2c305ad 0x6e63a68389161e 0x7d627782790bc9 0x1cfc0fa82bb0f81) (w 0x1fd20fac23501ae 0x143c43e86b7033e 0x8840be808b040a 0x11ac16680c30f12)))) (q (q (q (w 0x64c01940c3800e 0x11ac0618a9f033a 0x1b2c0fa858d059a 0x10340dc84490276) (w 0x15f42ea874d0b66 0x1c00a87350fe6 0x10344ef8015030e 0x27943aa40c3855a)) (q (w 0x30e00a840d0186 0x284a0bec2a907fd 0x30c0dd41938b1a 0xaa00ac0150e6a) (w 0x16ec3b340c39796 0x1d340cfc4ef0a4a 0x1faa0dcc0830ea6 0xbe45a784990f7e))) (q (q (w 0x6ee2c6823506aa 0xa441498adb0a49 0x11cc26785bf0096 0x6ec061811305ce) (w 0x6e439f846b059a 0x166c206801702be 0x1d5404187530e9a 0x4c419983e68097)) (q (w 0xedc3c381130ac2 0xbe458c8ba68187 0x4c6235858d0646 0x43c5ec817d03fd) (w 0x4c431c82ff0292 0x163423582cd0263 0x12c49b819f0e7e 0x1d340418753081a))))) (q (q (q (q (w 0xa2a025c0070eaa 0x3843df8133002e 0x4f439f80ff00aa 0x1e3c09586411186) (w 0xdec3658b4f0642 0xf240258377071a 0x35c3a68445081a 0x1d4c3aa841b0826)) (q (w 0x2942025c0070106 0x44c04485ef0ede 0xb4416a802b026e 0x117c23183d905a6) (w 0x206a001c003000a 0x1608d83a505ce 0x1cc08981b50245 0x57c0028b9300f2))) (q (q (w 0x6ec31c8003000e 0x11ac2c6849f0ea6 0x1d3420680830486 0x4c2001c0170096) (w 0x16342358003126e 0x1d34041840d0486 0x1c00a804b093e 0x1617282a08007)) (q (w 0xe94173834914cd 0xb1c2ac85691452 0x12e301812918ae 0xb1c02589370609) (w 0x12e30181291726 0x12c23582cd0231 0xc5ac858b0c06 0xe0c38015081a)))) (q (q (q (w 0x15a449b876f052d 0x30c20e81350ab2 0xedc11481130f0e 0x8ac30b8acb0d6e) (w 0x2c43c4404b800e 0x185c02580130546 0x27c41c980070456 0x5430b840d13fa)) (q (w 0x1c00182710006 0xfa42304003830e 0x54001840d0c2a 0x7a456681f08007) (w 0x1cc3e240158576 0x4dc49b804b80f2 0x49a044c221011a 0x4940918937004a))) (q (q (w 0x1adc118807d07be 0x1e24012c2210112 0x115409d86cb043e 0xe2415680030fe6) (w 0xfbc00387350e9a 0x265c1f789828187 0x1e240d9887300e6 0x1b2c110808d0112)) (q (w 0xc1c484550276 0x10ac4bf87350e9a 0x2f32061c0070186 0xac039887d0222) (w 0x1e24110878b0112 0x1b2c10f8119800e 0xab41f784550276 0x1cd43a683890186)))))) (q (q (q (q (q (w 0x884025411b8006 0x1e2c4bf813b0d96 0xe241f7811b08aa 0x30c39a874d0006) (w 0x2b54144404b800e 0x1cfc3a682430e9a 0x6740cc831e8187 0x1754166846b02b6)) (q (w 0x88416b81690f12 0xa3c40c813b0d96 0x1864061858d07ae 0x12c3a980030baa) (w 0x30e00387350e9a 0x46e00188190e99 0xfbc01283470165 0x2240e686b700fa))) (q (q (w 0xb1c19d830f0442 0xa3c08d813b0d96 0x1cd4025875307ae 0x9606187550b16) (w 0xe8418f83470231 0x80c018822107de 0xa7403c82f50166 0x5e40e680890002)) (q (w 0xb1c19d822100aa 0x9408d813b0d96 0x1cd406187550b16 0xba46254025800e) (w 0x4ec07f84e301c2 0x1adc06b86cb0f12 0x1cd43f980ab05ae 0x1edc30682ad0452)))) (q (q (q (w 0x264a025c007004a 0xa4c33084510b6e 0x6ca02ac8350522 0x260c1ef8073025a) (w 0xfac00386cb0f12 0x15409d86cb0157 0x8a416b878907de 0x20d439f8ae9051e)) (q (w 0x1cd401282710eaa 0x1c02587530006 0x46661081048187 0xc39f8ae900a9) (w 0x15600382710eaa 0x2cc01885390079 0x1cc045811d030a 0x191408980f300f2))) (q (q (w 0x8c400483df1306 0x2dfa01ec2290112 0x9a4479800106a2 0xe740d1807100e6) (w 0xf4191829500fa 0x2ac3c4403d8452 0x15409d86cb007a 0xa3c11480c307de)) (q (w 0x1d4c39a8025106a 0x2ca01ec0070096 0x1e2c03c80730efe 0x46411483ef000e) (w 0xf401280030e6a 0xb5c29b84728097 0x2cc0cb8031025a 0x1e4039811d0152))))) (q (q (q (q (w 0x243c581131482 0x25ac16c858d0452 0x1cc3c54031800e 0x1b2c1f78031052a) (w 0x20d4147804b0276 0x1c012803d0e6a 0xa44149826c804b 0x35c01240318f7e)) (q (w 0x162c3cb4025830e 0x44410881bc807b 0xa9403b811d004e 0x1f426e891b043a) (w 0x1c1178295073a 0x10e0218316804f 0x15842b582e907b9 0x7543d588bf12fe))) (q (q (w 0x12e00382ad09b6 0x1d407f8a1517e1 0xca202ac23501ae 0x154038c0e30e62) (w 0x40202ac0d70766 0x111402a806b00e2 0xc01280d70766 0x38c578884c804b)) (q (w 0x21d414887810766 0x61c012405581ae 0x1c600381bc804b 0x28a039c0070f11) (w 0x1c14e4075800e 0x226003849680fb 0x1a3a051c0070f69 0x1c29d40a9800e)))) (q (q (q (w 0x2ce00387648157 0xafa061c0070f15 0x1c0ea40ff800e 0x46e003841c8233) (w 0xb2208ec007054d 0x1c12a4123800e 0x4a60038140824f 0x4a095c00705b9)) (q (w 0x1c17a4013800e 0x4c60038a9c825b 0xac209ac00717b1 0x1c3ae4141800e) (w 0x56e00382248293 0x2a02003c00702b1 0x7e401241598522 0x8d413c8b1482bf))) (q (q (w 0x1f14384883082f3 0x1cc273807b14de 0x10ac046811d05ae 0xab40a685950272) (w 0xfa400586c50c12 0x1d1447841858aee 0xf0c171854b075e 0x16cc0c284ef078e)) (q (w 0x29ec005838917f6 0x1543a0418581ae 0x4540bc41878016 0x65e1c480d7030e) (w 0x21d43a2843102b1 0x65c2cd88c31242 0x35c0c28187022a 0x566005838917f6))))))) (q (q (q (q (q (q (w 0x1b60b7806d031d 0x5be00580a50e79 0x35c0bc415982b2 0x2c39785b3022a) (w 0x152c44b417987d2 0xf2431941858786 0x5e41c1837b030a 0x564397873301ae)) (q (w 0x1cda0bcc00b07d2 0xfa40ac817900aa 0x4e41aa82f282b3 0x15e41f48609029a) (w 0x35c0058bfb0f02 0x45401883d6829b 0x5343ab800b0e86 0x1d441c480050f02))) (q (q (w 0x2fec0ac87430e72 0xfa4005800302be 0x16540ec4115804a 0xf416387a10ad2) (w 0x144a01ec5790bfa 0xb1c4f685ed1506 0x5cc13280e1029b 0x5ec01e4159846a)) (q (w 0xf606b83c705c2 0x1cbc2ea81fb02b1 0xf40af41598016 0xf60128003022a) (w 0x10dc08ac5810799 0x5e61c48743089e 0x5cc13280e101f9 0x35c0058179046a)))) (q (q (q (w 0x1d420bcc8fb01fb 0x5be0bc816f11f6 0x3f405fc5fd017d 0x25c01840fd8016) (w 0x8d441a8ae9164e 0x2fe00580be8063 0x35c05f80310ea1 0x5bc07e873d0e9e)) (q (w 0x94001815f0016 0x29439c4031807a 0x3f600580bf8e5e 0x57c07e87c70049) (w 0x1d0a0b7c0250062 0x3842f3405580aa 0x15411a817304ca 0x101c02d800b0c2a))) (q (q (w 0xf400180fd02de 0x156012815f0062 0x57c01881590049 0x17ec0b0403180aa) (w 0x154018800b048a 0x12fc018c025007a 0x261c362403d804a 0x256443a813b051e)) (q (w 0x35c08d8ac30e82 0x22da02ac6130016 0x46c3e9828f130e 0x184c02a800b014a) (w 0x57c001803d01ae 0x2fa001c0250062 0x94001800b0a0a 0x23ca001c15f0062))))) (q (q (q (q (w 0x137c2b485ab04f6 0x19a44eb81af044e 0x12fc2fc800b0246 0x9401880030af2) (w 0x960fe80708007 0xc6104816d1039 0x4b42f6850d00f9 0x2f1201ec5890c06)) (q (w 0x1ca202ac0eb046a 0x1ca407580030c56 0x1aac456405b8006 0x2fe039812a80fb) (w 0xb1c0938c530151 0x3f604380fe8153 0x16a091c1f900b5 0x1ce2001c0030126))) (q (q (w 0x624001405b8cea 0x10c13240038246 0x9b43df875f0c42 0x2ec1c4803f0576) (w 0x34c1c48109046a 0x9fc1fe4043819a 0x9b43b881e48127 0x8d40f580148247)) (q (w 0xfc021801104f2 0x24c39384ad0712 0x46001801d046a 0x1d9c008805b0e59) (w 0x30a008c003003a 0x1c8401d8015802e 0xfbc008872f014e 0x18ba008c0030b1e)))) (q (q (q (w 0x10c43be810b0f7e 0x168c4a882b90502 0x93406687ed003e 0x1ffc4ca403f846a) (w 0x8545e940438f7e 0x1c9c05d80d70f1a 0x5dc2128767003a 0x16e00184a7046a)) (q (w 0x42402a801d0e59 0x16c3a883890ece 0x30f202ac003094e 0x7c06689b10396) (w 0xc11a87ed049a 0x129c0bb81ec803f 0xc2778967046a 0x3442dd812080b7))) (q (q (w 0x259c00f805b1186 0x8d4253817709de 0x5dc136874b0006 0x259c2538c7f046a) (w 0x2ffa02dc00309de 0x7c02d80bb8386 0x1ce4277817712ce 0x129c11a80550e66)) (q (w 0x177a008c0030022 0x1c5200fc4f5086e 0x203202ac0670046 0x1bc259891d0086) (w 0xc02e80108087 0x17602e80028023 0x346104895b15d5 0xff407580b915f5)))))) (q (q (q (q (q (w 0x1d8c3a040b9846a 0xc04080108213 0x44041801a8023 0x48a00dc05d0006) (w 0x42e41a83b30526 0x35c08280670075 0x4f41bd822c80cf 0x8403180050426)) (q (w 0x111403384c30076 0xc008801b095a 0x18e06b89588077 0x2d2033cb2b0359) (w 0x209c13180c502e2 0x25c03380cd01ee 0x85c3b34097846a 0x6c06b8b2b16a6))) (q (q (w 0x1104128403b8076 0x2ec06b80031376 0x13bc00184ad00b6 0x20c3ab405b8076) (w 0x20d202dc01100b6 0xc59584ad011e 0xee01d805b01ae 0xee01d80810005)) (q (w 0x202dc6031309 0xeac087808f8326 0x3842aa82b70266 0x5c1ea86870fb2) (w 0x3b409186630ee2 0x1d4439e82350766 0x166c5958003001e 0xc0078751023e)))) (q (q (q (w 0x6e01d801b01ae 0x24404bc5c9012d 0xc007875112b2 0x35c041874f00de) (w 0x6e01d80110036 0x31c09e83850625 0xae4568863f0123 0x14c01e8751036e)) (q (w 0xf4c0d0805f1196 0xadc0f3805114c2 0x8d40758afb104e 0x3943a7873d088a) (w 0x441fe80cd01a6 0xf601d801b0e4e 0x4fc26686a90491 0x13e55480ef009e))) (q (q (w 0x6c39381890079 0x126c4c7401b8076 0x8418a831905de 0x18fc09e806b00ce) (w 0x9b433086630622 0x129c222823502ee 0x20c3a7852d1656 0x35c001800f0ea2)) (q (w 0x4600d803b0022 0xc397801d0e45 0x7460e872a8037 0x6c00882db0006) (w 0x1d0201dc84d029e 0x2c4039403d988a 0x1d9c147805385ae 0xf416c86170452))))) (q (q (q (q (w 0x1d0a01dc03b0022 0x194396403d801e 0x1ce411b872c80cb 0x1d5a033c003001e) (w 0xadc009406b801e 0x424009cafb0c2e 0x39404987370792 0x1d5a058c03b0022)) (q (w 0x42416c80b103a2 0x4401d83c901ca 0xf541af403b80ba 0x105c1d981568163) (w 0x2d608f80d7109a 0x35c59580150215 0x3b405a872107de 0x6c001859b0b1e))) (q (q (w 0x25c03140158076 0x12cc01d806f03c6 0x204a00ac003002a 0x2cac1d982d70ee2) (w 0x185c11480d7069e 0x542cd80ed023e 0x5602e80110076 0x2dbc31f805f0121)) (q (w 0x189446580510876 0x306c41380b1036e 0x2bec07680d3019a 0x24c1fe811f01d6) (w 0xec00885190b36 0x1464027401b802a 0x5401d801b009f 0x7403240158022)))) (q (q (q (w 0x14a00dc0030a32 0x6c39c8617069e 0xc00782d90452 0x5401e801100ba) (w 0x4c39c40518006 0x1cba009c7430172 0x2ca400840538172 0xf2400a803b00a6)) (q (w 0xb1c098405380a2 0x14c2ff89eb0452 0x5401d80110026 0x13c008401380a2) (w 0x4e02880130076 0x3d200ac01d0005 0x1034039882f037e 0xab411489fb05ae))) (q (q (w 0x4400a872b0c1a 0xadc06b8252802b 0x2416b840d06aa 0x1fcc3db82ad13f6) (w 0x1cdc390860d0452 0xb5a00ac011002a 0xa3c00ec22b0236 0x185c2ea847b0ece)) (q (w 0x5400980110452 0xee0418066802b 0x56001801500d6 0x2cf201fc291007d) (w 0xf5418e404f846a 0x129c0bb811f009e 0x2002028c003046a 0xc641c0844d0fee)))))))) (q (q (q (q (q (q (w 0x1443df80fb0042 0x5dc136804f0622 0xfc08f8235094e 0x11f40e7403f8006) (w 0x1fdc4508801115a 0xc6417783850d02 0x3ec09e8021062a 0x14431f83110f7e)) (q (w 0x5dc595866104da 0xc08f8235094e 0x4c28c803f01ae 0x7200ac011002a) (w 0xa3c00d87390c2e 0x3c114847b106a 0x4400a80d70006 0x2f9c00140118026))) (q (q (w 0x2c32008c0130022 0x7ba00ac1511376 0xc58a8a990c46 0x1ac595801500de) (w 0xc05284a70076 0x20cc06b80110026 0x1ce2001c0130022 0x46035800f0106)) (q (w 0x712009c00f0ea1 0xe3c04f4015801e 0x6e034813b041e 0x66a00ec00304ed) (w 0x10cc36e40218006 0x163432d403b968e 0xc14f898c807f 0x146001836e809f)))) (q (q (q (w 0x14e47f88af04cd 0x99c131816d12dd 0x17e19e884480bb 0x2a6403681c1113d) (w 0x1bc2598173150e 0x2a1c02a803a80c7 0x24dc05f403b895e 0x13bc30c8c2e80ab)) (q (w 0x16cc2ea859b1646 0x2b4a032c003050e 0x291402640678006 0x15a40608003055e) (w 0x982026c4db142e 0x1a62a684c70bb2 0x1b7421b844711e1 0x4bc2bd406b89de))) (q (q (w 0x1d40558129085a 0x13203ac003000e 0x136001822b02ba 0x114422a843100bd) (w 0x5a4038405f92aa 0x464306804f02c6 0xdfa027c0c10322 0x29ec3df894f132a)) (q (w 0x26ba048c61d107e 0x88c4ac896d077e 0x163452040938966 0x284403180090556) (w 0x41f7802701e6 0x24c09d886b04ea 0x111419f82870192 0xc20b840d0a32))))) (q (q (q (q (w 0x24e010840d16b6 0x10dc0248ab71869 0x23e422884550c3a 0x44c00e8024812f) (w 0x86c08b800900e6 0x18c3a0846b0b1a 0x25c09d886b004e 0x1464157833f050e)) (q (w 0x9600180210126 0x2af41e3855311dd 0x1eec4b188450682 0x62c400859300be) (w 0x1464012859b0e4a 0xc02780030126 0x10345ad84c8804b 0x263c1fd818a809f))) (q (q (w 0xd640248ab70642 0x218c22a861d0b6e 0x14cc5bc82588093 0x137c0d3893d0196) (w 0x14644b282af099e 0x263a02fc003001e 0x2afc17782e30c96 0x241c06f80230382)) (q (w 0x15c42338a871532 0x17c5a58477007a 0xabc06c806f0966 0x8428c804f088a) (w 0xc00782870eae 0x21dc48280008047 0x1cb202fc0030192 0x59c039805f02ca)))) (q (q (q (w 0x4ec367802302c6 0x14643ab80210092 0x8e001800f009e 0x53c0a08a870079) (w 0x8c02681910c1a 0x22011c003004a 0xfbc609888d140a 0xbfc07f826f00e6)) (q (w 0x21c15787f301e6 0x30406d82750002 0xc05640258006 0x21ac4a480908093) (w 0x105c20a840f0d9a 0x1ec023849c809b 0x3fc16b80730a86 0x404380f305fe))) (q (q (w 0x11ac2c6804d04ea 0x12bc064806b0556 0x103c20a824f067e 0xa1c007840d082e) (w 0x12dc08a40478006 0xb5c15b807302c6 0x1d3c40c8287055e 0x2f2026c003008e)) (q (w 0x47408880870142 0xa1c18d804d0146 0x11c3a787fb0d9a 0xadc631404f8006) (w 0x1d3c14382d7009a 0x30543d7404d8006 0x200c11c88e90862 0x642cc801f0712)))))) (q (q (w 0x13410380a304e6 0x1fec25786cd009e 0x111430c80470e9e 0xc00780230042) (w 0x22d447e8620803f 0x12bc268851f0d06 0x238c4b1810d00ce 0x62c2c988f70f76)) (w 0x7c2cd87cd1002 0x8c2228619008e 0x7e0018021001e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,53),(2,6979977221),(3,1148538311436017716),(4,14631420108),(5,2040039),(6,140204713050327),(7,2089081),(8,69277555040352),(9,131949852041328),(10,139102583242873),(12,16778747956),(13,508960086958415886),(14,9076897086833690337467),(15,1135043454063026273),(16,40),(17,136355616071777),(18,76473708716140529228374161),(19,1085480222755790889),(20,15100485719),(21,120958896783493),(22,9003002003254322176052),(23,1613965),(24,7583686697),(25,1099005867595169941),(28,123709420413014),(29,38387859393793703260291113),(30,126452293902438),(31,1040449725517127830),(32,1015895),(33,38387859393790400966950916),(34,118761685328007),(36,2072763),(37,77380587624862777450619000),(40,249),(41,74357719596934544566501398),(42,1117010916631675000),(43,8892312542607792283784),(44,1107952036370259985),(45,17114710241),(46,1819488337271267350),(48,572025879132758024),(49,4686017991856701644816),(50,5030631860629003182096908649504809),(52,572024779621326886),(54,4685941425711475925000),(56,12483674284),(57,1564844),(58,77078319177382432267731089),(59,75325540171817),(62,2576175538527269997298527565873198),(64,17114726521),(65,2072801),(66,8121024599),(68,1153060605579632692),(71,1040449725516628100),(72,314466089750368473963399618564),(76,73753330280422355716055092),(77,130300517294100),(78,88255421988844984502124548),(81,12483698833),(83,139654083846231),(84,17114734780),(85,140199410892852),(89,114362028269710),(91,4949467529971533797927431900020769),(93,508967238012215341),(96,16980090932),(97,127008090284164),(100,14429610036),(104,38387896287282397079478280),(110,10000310324),(114,2072663),(116,8855504629448483774586),(120,1148554809278431447),(124,3837156977054748696597),(126,97316846575751),(139,132506654711860),(149,855778497267794040),(154,11543986326),(156,139104328851662),(161,42041784819391696973273542344433213534),(162,65289926854594811069251607),(163,138000320208948),(164,8302016720152378327173),(165,97868145918004),(166,9445881515601102037142),(170,1098981124422664244),(173,1153061708850061484),(174,11073388584),(177,11611185204),(179,11074052148),(186,9150684000998402629649),(190,120957890150545),(191,1099002564899217499),(193,95668719894569),(197,68727664771117),(200,139104395493428),(202,981897982155620454),(210,1117024664621465641),(213,73751411773977949133520904),(216,69823015378970),(228,3837197513300155637768),(233,544992184458788905),(235,73752813807609391816351836),(237,138554573168781),(240,131951059804241),(249,66528037494825),(252,2039848),(256,9002857882567748657204),(264,8892393596405767504012),(269,132506655056079),(273,3350560),(287,12550823988),(288,12013690932),(291,9298194909241750716457),(293,1117016417008484368),(299,11074183220),(300,9002857882567748780084),(309,123709689569425),(311,1139507474359001140),(314,990895281846394932),(321,1013431426019287174),(322,131956026753228),(323,1548340),(326,1022421581635739802),(335,139100906020916),(343,2007092),(350,15101247609),(376,1108005919286411287),(379,27179425824),(381,1108003719927685255),(382,1080977173958058118),(384,126458937704550),(400,224306412503116),(405,614092617278900995952919855236),(415,16913186940),(423,189),(432,69826572378191),(439,2039860),(451,314474553079665030200849547310),(486,50582769532934),(498,138004548583588),(515,138555176222816),(564,27112816739),(603,73751411710888521687638037),(609,8389533773),(612,1144052852273717341),(628,8892402629997194043444),(629,1135039063399170220),(637,37781957480297909935505428),(642,136905372737751),(648,1144038014772559993),(675,1080994216388567092),(687,1062973770631782452),(703,131951395651636),(704,2751627271),(713,571991791386394668),(727,38388006891177951707627582),(728,628949711360505988119847649435),(731,68725986926624),(747,122106193763040056035655730),(756,51132794249236),(784,218254266122244),(785,57181517258799),(786,222652312633348),(793,3542202751401069215764),(799,3318049),(803,3252517),(816,222105241501740),(818,9076770979996204605472),(824,671749),(829,3252551),(832,222657145061452),(833,217709342736460),(837,1476550664),(857,62126970707985),(859,1117012568181407864),(878,572019281996005417),(887,9261305965378909757502),(901,131956496638158),(903,37783101241483073398423556),(905,373841655125557252),(931,1108003719122149526),(941,69827377741886),(953,572024230469492798),(963,137454054760658),(967,3542202753600629358668),(978,4575224925327723184148),(992,572019281996005438),(993,9408956502255955804280),(1002,843863),(1003,1342332936),(1017,16980336855),(1021,62128917282833),(1025,62128917299292),(1028,8523227183),(1034,9445881507353825304783),(1038,62125628530726),(1040,508960088904769544),(1041,62128917102633),(1042,109408991060009),(1046,62128917299217),(1047,69825498677327),(1049,6912925737),(1051,140750106255527),(1054,27179261958),(1083,1144032512986611838),(1084,405366852047486982),(1086,72543814246061062355009672),(1088,4649007398023202455628),(1090,68727060832288),(1093,2751643668),(1098,140201625510042),(1128,9372026932528314458153),(1133,1071971074416623761),(1137,69827377872958),(1140,66523675041828),(1142,1116994974048518160),(1147,507923),(1148,69825498669088),(1151,47833453936662),(1162,140754602655920),(1163,118210251858055),(1169,98531217821735768159494183),(1179,1117010915222388856),(1182,9445876983410548113534),(1185,1135037413259452634),(1203,8523726907),(1215,1139547059999326328),(1221,8154384215269987958924),(1225,1824027674583752780),(1226,1783495277937418316),(1227,1080987069898653895),(1229,120409140920460),(1234,990904630581035153),(1238,4686035995257410584622),(1251,1099010816069132452),(1257,69825297104934),(1261,6376087572),(1263,139104395952316),(1288,118761685901447),(1289,1108012516356276359),(1296,405371799984447506),(1302,123709555318929),(1323,4685878361574743728172),(1324,57181114834985),(1339,8523620439),(1341,53329065574417),(1343,544996034964144169),(1344,37783101318059662709833774),(1347,6912548900),(1356,544992182982221832),(1364,5838807060),(1368,4094124070),(1369,62127776235561),(1371,27447697414),(1374,68727664689229),(1381,140753663434957),(1392,495453140527923222),(1397,572024230469156911),(1404,2140020493476518051844),(1413,9076870068535266394247),(1419,4685981958660092977200),(1423,139104865665144),(1425,4685981958111477760041),(1434,69827377856572),(1443,572019281995571222),(1445,1099010816069132484),(1447,217711691669582),(1459,1639371844329504829),(1461,9445849990953130721400),(1462,274751466596843564),(1464,1135026966690889852),(1487,405366852517273606),(1492,132506252435664),(1503,4612104896077579534380),(1546,508963937866588197),(1549,69825095983126),(1551,53332152754193),(1554,9076838540037728886919),(1555,9999400968),(1579,140204511600855),(1590,118761685827763),(1601,797194311400996872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595794 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ec25b809b03b9 0xb5c49e82b702c6 0xa1c00786cf055e 0x5b45b640478006) (w 0x166405b85c10316 0x9cc0888019051a 0x11c10380a3059e 0x12bc44286cf050e)) (q (w 0x1d443ab84c90ff6 0xabc30c8021003e 0xc0078023088a 0x1409d80908033) (w 0x105420781e10d92 0x94031873c803f 0x1c9c259801f012a 0x7e222840d01ca))) (q (q (w 0x38c0a184f510f1 0x10c2c081010892 0xe245598005077e 0x12bc207840d00de) (w 0xab400f8003055e 0x23e41118320803f 0x30c63680988087 0x1c409c8c2505f2)) (q (w 0x9bc23580250b1a 0x1b2403180a30e7a 0xfbc52c80430276 0x1c9c259882f0092) (w 0x3040728445055e 0x12bc52c40478006 0x8c010801f008e 0x248c04e404d8032)))) (q (q (q (w 0x144ca86470cf6 0x200c410882f0076 0x394026806f0712 0x8400f8047095e) (w 0x1600180230032 0x20b429483651101 0x1b3c468838f0036 0x1f5c43c401b8ea2)) (q (w 0x2acc01b82ef077e 0xf403783891042 0x6c13a80250002 0x1114206840f082a) (w 0x32425780c101ca 0xc0078751002a 0x3840d588768037 0x22c175813718da))) (q (q (w 0x1cc038806f1042 0x1b3c051826f07de 0x304024801b0ff6 0x840028751002a) (w 0x3c22282af0032 0x1d4a002c0030046 0x56206841713be 0x662de8b670b81)) (q (w 0x6e41785b70085 0x1a0400cc6a70031 0x9d403b401f8b36 0xfc402b842d008a) (w 0x113c1bb8381003e 0x7e001882f088a 0x2d2c4e380350185 0x2962011c003055e))))) (q (q (q (q (w 0x133c011873f0956 0xf32011c59b0b7a 0x264c00c4035956e 0x8bc013801f0046) (w 0xfbc00d813b0d96 0x11142cd8a770e52 0x1d3414380150042 0x1d5200ac0030ea6)) (q (w 0x1d3414380150152 0x12a00ac0050006 0x5458f860d07de 0x56002874d088a) (w 0x15c42b782010655 0xc06482af0ac6 0x24dc07e82d68033 0x58c0b380730002))) (q (q (w 0x6e00180c9050e 0x1f0410682ef14ad 0x9439f8b231046 0x41409d84490d96) (w 0x1bc206840f082a 0x1464222800d0eaa 0x11dc2e38274801b 0xabc09b8019126e)) (q (w 0x2694004401f8006 0x95c0008a1112fe 0x224045801f02ce 0xb84137807300e2) (w 0x29ec1e386cb11da 0x1fcc0648049001a 0xc28c84450182 0x10ac4cb8c6c801b)))) (q (q (q (w 0x7c0178125015e 0x1cc03880890116 0x4ec36588ed04de 0x9642b385730cca) (w 0x30422283ef055e 0x15200fc0030092 0x7c011c16302ce 0x1d4c1f7800d0196)) (q (w 0x14640208729088a 0x1400a80210006 0x6c23581d6801b 0x175403286190e7e) (w 0x16cc28c8445055e 0xf1c1708a7b0d96 0x250a00dc003082e 0x30c06e8275000e))) (q (q (w 0x6423b8475034a 0x8c00183ef055e 0x1b2c170801b0eaa 0x14642228a7b078e) (w 0x105c01082870b66 0x209463640078006 0x11141f782af04b2 0x1c06580230006)) (q (w 0x1e00182870042 0x76c275898b0249 0x43c44a887c8033 0x11dc0b3800100ee) (w 0x143410281810032 0x1d40d782190116 0x1b2c16382e108d6 0x1d541e0873f0196)))))) (q (q (q (q (q (w 0xeb44198aa9183e 0xa1c003872914ee 0x16cc28c8445055e 0x3400184170042) (w 0xc1b78005002a 0x1e00180c8800b 0x902006c00304b1 0xc14c40158006)) (q (w 0x6e00182ae8033 0xa7a00fc003047d 0xc0b140238006 0xee0018166804f) (w 0x2aa01ec0030181 0xc5b640438006 0x11e0018592808b 0x157a024c0030a8d))) (q (q (w 0xc274404b8006 0x13e00189ac809b 0x15fa02ac003022d 0xc06e40578006) (w 0x196001819080bf 0x552033c00304e9 0xc0ae406b8006 0x1de001814680eb)) (q (w 0xb203dc0030295 0xc07c402d8006 0xb5c0378c828007 0xadc044c617069e) (w 0x13428180708117 0x20dc0c1409180aa 0xf0a049c4951616 0x2a1c03a40958bd2)))) (q (q (q (w 0x13ea032c065029e 0x99c2a9823b0006 0x2efc027407584c2 0x1b410580750572) (w 0x1bc03080631532 0x84031c1730952 0x1ce439980650e6e 0x22032c005001e)) (q (w 0x16a400e85d10696 0x16345a580910046 0x1cdc39084db0436 0x11ac002801b0082) (w 0x2ac40e380448047 0x60c59a818d03be 0x2c2c24a84cf02d6 0x163425a846b009a))) (q (q (w 0x103401680c28083 0x1c415d804f003e 0x104276850311c6 0xfbc02a801b069e) (w 0x84259806f0b1e 0x1400787390046 0x1439980650e5e 0x2142598020803f)) (q (w 0x7e002801f0e42 0x7c011c0510e69 0x2af4319401f800a 0x1845cf8100805b) (w 0x154c4ed87a48083 0x274c13084f90006 0xb5c15b85e104ce 0x20c1238207069e))))) (q (q (q (q (w 0x11ec0b984a900d2 0x116002801f0c2e 0x2dc4026c5311751 0xd3c56582d70126) (w 0x12d410d858d00e6 0x20c3a0846b00aa 0x140088617008a 0xb2022c021003e)) (q (w 0x98427c80030aa6 0x166c471875b04ce 0x12a404581730952 0xf2400f800502e6) (w 0x18ca016c0450042 0x1ac401a8ab70836 0xd60b8816d09fa 0x63440481c100e9))) (q (q (w 0x238c3ad8035031e 0x10201ac06f00c2 0x106c209817104be 0x1bc259804f0112) (w 0x12cc01a82bb056e 0xf2400f8005005a 0x1d2016c021008a 0x188c0b981d305de)) (q (w 0x1bc54c81c10966 0x5cc0458041950e 0x13400440658966 0xd3c565809305ae) (w 0x86c2c680730c2e 0x1d0c2358055096a 0x3c022802d00ca 0x1ada004c021003e)))) (q (q (q (w 0x158c2b7878705f6 0x1fc23b83e50002 0x1cc26f8211005e 0x63c0a7820705ae) (w 0x5cc037801b150e 0x1c1a785050956 0x32016c6171596 0xb4010402f8076)) (q (w 0x652016c01f0012 0x140c038801d1596 0x185c00d834f0126 0x86c25a805508d6) (w 0xb4282873f0b1a 0x2600f80090042 0x14430b83ed16d5 0x2600f8009057a))) (q (q (w 0x158c2b380330019 0x1e3c03e401d8036 0xaec027841b0826 0x18c2598061006a) (w 0x1d343a7802100de 0x7c00280510106 0x1c2a016c3c90012 0x3c42fd83e9102a)) (q (w 0xb400987510e9a 0x1cf2009c009003e 0xa43a6800b0faa 0x7c00480130e4e) (w 0x153c04a878e8013 0x29fc24289db06ba 0xc25784ef0dba 0xba009c173168e))))))) (q (q (q (q (q (q (w 0x28440618c6d00ae 0x6c012813905f2 0x1b0c009872f007a 0x6c2c783ef02ea) (w 0x2425883c90a32 0x8c00287370042 0x7e439a401f800a 0x5fc01d80c2804b)) (q (w 0x11ac1e4801b0b5e 0x81c0e44029800a 0xd3c02782d7177e 0xa415c8387056e) (w 0x1bc26180d100c2 0x1864009872f07de 0x175428c858f095e 0x166c00285b30792))) (q (q (w 0x7e0108009003e 0x7e00f80050045 0x7c39085d5014d 0x9400280090a32) (w 0x2d1c3974023800a 0x8c0f987350016 0x1400f872101d6 0x4c180401f8012)) (q (w 0xf240048005095e 0x1d4a011c01f0042 0x8c012c083080e 0x2c5a011c01f000a) (w 0x4f417b402986f6 0x824330402d8c7e 0x974081402f841a 0x18ec2d0813d0aaa)))) (q (q (q (w 0xe0c31087130d06 0x5b43308c1502a6 0xa4474881d02e2 0x12bc016806f005e) (w 0xa0c0be81348053 0x12740838a13007e 0x3840d8816b0756 0x64130855509da)) (q (w 0x8ec2d1896700ba 0x163447b80290352 0x66366802d0cde 0x62017c0e30d15) (w 0x11a401482b90106 0x164235847b005a 0x8c037802f0b1a 0x7c01080050012))) (q (q (w 0x6600f8005004a 0x4a011c14515c1 0x13d43194013895e 0xa012c8e30eb6) (w 0xb438785d704ba 0x16bc06a841307f2 0x12bc471875b004a 0x11a401440038986)) (q (w 0xbc00182b9005a 0x6c0ba801300de 0x12bc2c783c9000a 0xe01080190012) (w 0xac074804b05f9 0xbe414180570002 0xd3c003846b05fe 0x245c0004013893a))))) (q (q (q (q (w 0xa6028873e804b 0xae013803b0255 0x124006801d0e8d 0x11d42388033069a) (w 0x38423382eb0056 0x6c57084850912 0x5cc00484b10a32 0xadc2778519034a)) (q (w 0x166c00180290ee6 0x7600480210032 0x13bc00e83e90045 0xc00f802902e6) (w 0x7601080090962 0x146447184ed0025 0x6400f80090b36 0x5ac00e858d08d6))) (q (q (w 0x15541de85bc8027 0x20f457c846909a6 0x5c444580d5019e 0x4c15c825f04b6) (w 0x11ec00480190b36 0x16f2009c021003a 0x18843308b4f09a6 0x8ec33880238c4a)) (q (w 0x98427a80e70aa6 0x23dc4718aeb04ce 0x4c00c80090b36 0x16c400a80008053) (w 0x24dc1d581331426 0x2c00ac0170ce2 0x39c01140178b1a 0xec000402b81c6)))) (q (q (q (w 0x32c1a78007001a 0x8f401180371116 0x6c01582650466 0x13d400b80238012) (w 0x166c2d985d50036 0x8423580090032 0xadc0098003003a 0x5e01482bb0572)) (q (w 0x16cc2ea801b0029 0x74005858d08d6 0x6401482b70006 0xdec1ae83168007) (w 0x1bc25880030046 0xaec15c80130042 0x166c00b85df0052 0x1ca2001c0090032))) (q (q (w 0x2e001801f0072 0x1e1c142826b11b5 0x14c1258565145a 0x5ac27686ef0d66) (w 0x99c47182eb1442 0x23dc3ad843911fe 0xcfc07583ed0a32 0x214419873f08d6)) (q (w 0x84258800b0106 0x4e001801f0012 0x16fc25880bb008d 0xf3c60d85dd1502) (w 0xd842cd80eb0062 0xcfc00982b9075a 0xc00f800b0106 0xe02880090042)))))) (q (q (q (q (w 0x5d2005c00f0a21 0x1cd2009c4b10036 0x9200ac7390102 0x5e013803b00e6) (w 0x401f870b00cd 0x15cc1318a1301c2 0x662c680070466 0x21c178826b0165)) (q (w 0x15c61382ff122e 0x1d0c2c68019001a 0xd3c008806f0082 0x146400a8007002e) (w 0x4c367801b000a 0x3c00180090042 0x1c2c0468148801b 0x1e4033806b1336))) (q (q (w 0xadc48b800100ae 0x1c1a78017001a 0x146400a80130d9e 0x6c0048021000a) (w 0x1ea000c00f0006 0x15b449b804300be 0xd3c0a6891503ee 0x1d54301805b18ae)) (q (w 0x146400180150002 0x23a006c0050012 0x315c0ad856b00ee 0x162c003800d0c06) (w 0xc00a80010eaa 0x600280090a32 0x2c3aa83ed0f85 0x146400280150002)))) (w 0x2880030012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u76 := (R u12 Z565 12)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2595794 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1170 85),(R u101 Z2307 101),(R u96 Z3299 96)⟩,⟨(R u78 Z291 78),(R Z1470 u157 157),Z2613,Z3663⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R Z1813 u100 100),Z2838,Z4037⟩,⟨Z981,(R u36 Z2022 36),(R u121 (R u114 Z2981 114) 121),Z981⟩⟩,⟨⟨(R u1 Z44 1),Z1220,(R u78 Z2359 78),Z3321⟩,⟨Z382,(R u78 Z1536 78),Z2652,Z3773⟩,⟨(R (R u78 Z720 78) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2869,Z4124⟩,⟨(R u92 Z1033 92),(R Z2058 u100 100),(R u57 Z3117 57),(R u92 Z1033 92)⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1271 121),(R Z2407 u15 15),Z3475⟩,⟨(R u65 Z440 65),(R u96 Z1583 96),(R u114 Z2686 114),Z3908⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1911 37),Z2908,Z4152⟩,⟨(R u21 Z1077 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u111 111),Z3524⟩,⟨Z512,Z1712,Z2793,Z4008⟩,⟨Z926,(R u37 Z1971 37),(R u121 Z2935 121),Z926⟩,⟨(R u21 Z1130 21),(R Z2219 u111 111),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1189,(R u101 Z2322 101),(R u96 Z3303 96)⟩,⟨Z333,(R u85 Z1490 85),(R (R Z2619 u59 59) u179 179),Z3670⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1822 36),Z2842,Z4045⟩,⟨Z992,(R u36 Z2028 36),(R u121 Z3036 121),Z992⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1225 96),(R u78 Z2371 78),Z3328⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1540 78) 96),Z2656,Z3817⟩,⟨(R u79 Z762 79),(R u101 Z1892 101),(R (R Z2884 u64 64) u184 184),Z4130⟩,⟨(R u21 Z1046 21),(R Z2063 u100 100),(R u121 Z3138 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1305,Z2439,Z3495⟩,⟨Z455,(R u79 Z1595 79),(R u101 (R u85 Z2742 85) 101),Z3914⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u57 Z2923 57),Z4159⟩,⟨(R u21 Z1082 21),Z2170,Z3205,(R u21 Z1082 21)⟩⟩,⟨⟨(R u12 Z158 12),(R u96 (R u92 Z1431 92) 96),(R (R (R Z2511 u33 33) u50 50) u53 53),Z3550⟩,⟨(R u12 Z521 12),(R (R Z1760 u100 100) u106 106),(R u114 Z2798 114),Z4014⟩,⟨Z930,(R u101 Z1985 101),(R u121 Z2939 121),Z930⟩,⟨(R u21 Z1141 21),Z2255,Z3259,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1203 u32 32),Z2332,Z3307⟩,⟨(R u79 Z346 79),Z1507,Z2639,Z3749⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2852,Z4049⟩,⟨(R (R Z1015 u28 28) u148 148),Z2035,(R u92 Z3087 92),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1231,Z2385,Z3446⟩,⟨(R Z404 u80 80),Z1544,(R u36 Z2666 36),Z3825⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u101 Z1898 101),Z2895,Z4136⟩,⟨(R u85 Z1061 85),(R u57 (R u42 Z2074 42) 57),Z3155,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u42 Z469 42),(R u96 (R u92 Z1639 92) 96),Z2767,Z3981⟩,⟨Z894,(R u101 Z1939 101),(R u57 Z2927 57),Z4164⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3209,(R u85 Z1106 85)⟩⟩,⟨⟨Z173,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u114 Z2589 114),Z3608⟩,⟨(R u79 Z551 79),(R u36 Z1773 36),Z2812,Z4024⟩,⟨(R u27 Z944 27),(R u101 Z1997 101),(R u121 Z2943 121),(R u27 Z944 27)⟩,⟨(R Z1154 u151 151),Z2276,(R Z3263 u111 111),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1216 96),Z2343,Z3311⟩,⟨Z371,(R (R Z1526 u14 14) u32 32),Z2644,Z3756⟩,⟨(R u79 Z660 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2859,Z4096⟩,⟨(R u92 Z1023 92),Z2051,Z3105,(R u92 Z1023 92)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),Z2394,Z3470⟩,⟨(R u1 Z420 1),(R u27 Z1566 27),(R u114 Z2677 114),Z3899⟩,⟨(R (R u79 Z776 79) u111 111),(R u37 Z1906 37),Z2902,Z4140⟩,⟨(R u85 Z1066 85),(R u121 Z2106 121),Z3168,(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z146 12),Z1339,Z2475,Z3517⟩,⟨(R u42 Z479 42),(R u101 (R u65 Z1692 65) 101),(R (R Z2778 u50 50) u53 53),Z3992⟩,⟨(R Z908 u50 50),(R u37 Z1960 37),(R u121 Z2931 121),(R Z908 u50 50)⟩,⟨(R u85 Z1111 85),Z2205,Z3226,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1455 21),(R u114 Z2593 114),Z3644⟩,⟨(R u12 Z567 12),Z1808,Z2823,Z4030⟩,⟨(R u27 Z956 27),(R u36 Z2016 36),(R u121 (R u114 Z2974 114) 121),(R u27 Z956 27)⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3295,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),(R u101 Z2310 101),(R u96 Z3300 96)⟩,⟨(R Z296 u69 69),(R u85 Z1475 85),(R (R Z2615 u59 59) u179 179),Z3665⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1814 u100 100),Z2839,Z4040⟩,⟨(R Z983 u91 91),(R u36 Z2023 36),(R u121 Z3026 121),(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u78 Z2365 78),Z3322⟩,⟨Z383,(R u96 Z1537 96),(R u36 Z2653 36),Z3774⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1889 101),Z2875,Z4126⟩,⟨(R u92 Z1035 92),(R Z2059 u100 100),(R u57 Z3118 57),(R u92 Z1035 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1280 121),(R Z2408 u15 15),Z3488⟩,⟨(R u65 Z443 65),(R u96 (R u79 Z1587 79) 96),(R u114 Z2688 114),Z3909⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),Z2909,Z4153⟩,⟨(R u21 Z1078 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R Z2485 u80 80) u111 111),Z3525⟩,⟨(R u27 (R u12 Z515 12) 27),(R u42 (R u36 Z1723 36) 42),Z2794,Z4010⟩,⟨(R u114 Z927 114),(R u37 Z1972 37),(R u121 Z2936 121),(R u114 Z927 114)⟩,⟨(R u21 Z1131 21),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R Z2325 u111 111),Z3304⟩,⟨(R u79 Z334 79),(R u85 Z1493 85),Z2626,Z3689⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1828 36),Z2849,Z4046⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2029 36),(R u121 Z3037 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),(R u96 Z1226 96),(R u78 Z2375 78),Z3384⟩,⟨(R Z401 u80 80),(R u96 Z1541 96),(R u36 Z2657 36),Z3820⟩,⟨(R u79 Z764 79),(R u101 Z1894 101),(R (R Z2885 u64 64) u184 184),Z4131⟩,⟨(R u21 Z1050 21),Z2064,(R u121 Z3143 121),(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,Z3496⟩,⟨Z459,(R u79 Z1599 79),(R u101 (R u85 Z2745 85) 101),Z3915⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1936 101),(R u57 Z2924 57),Z4161⟩,⟨(R u21 Z1083 21),Z2188,Z3206,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u96 (R u92 Z1433 92) 96),(R u121 (R u114 Z2516 114) 121),Z3598⟩,⟨(R u27 (R u12 Z522 12) 27),Z1765,Z2803,Z4016⟩,⟨Z936,(R u101 Z1987 101),(R u121 Z2940 121),Z936⟩,⟨(R u21 Z1142 21),(R (R (R Z2271 u76 76) u100 100) u106 106),(R Z3260 u111 111),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1206 u32 32),(R u42 Z2335 42),(R u96 Z3308 96)⟩,⟨(R Z349 u69 69),Z1518,Z2641,Z3752⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2855,Z4084⟩,⟨(R u92 Z1017 92),Z2045,(R u92 Z3096 92),(R u92 Z1017 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2387,Z3447⟩,⟨(R Z405 u80 80),(R u78 Z1545 78),(R u36 Z2667 36),Z3854⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u101 Z1901 101),Z2896,Z4137⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),Z3158,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u92 Z1316 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u12 Z473 12),(R u96 (R u92 Z1645 92) 96),Z2768,Z3982⟩,⟨Z895,(R u101 Z1941 101),(R u57 Z2928 57),Z4165⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3210,(R u85 Z1107 85)⟩⟩,⟨⟨Z179,Z1447,(R u114 Z2590 114),Z3610⟩,⟨(R u79 Z556 79),(R u36 Z1774 36),Z2813,Z4025⟩,⟨(R u27 Z945 27),(R u101 Z2000 101),(R u121 Z2944 121),(R u27 Z945 27)⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),Z3291,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1217 96),(R u42 Z2346 42),Z3317⟩,⟨Z373,(R u96 Z1527 96),Z2645,Z3757⟩,⟨(R u78 Z704 78),(R u37 Z1873 37),Z2860,Z4098⟩,⟨(R u92 Z1024 92),Z2052,(R u57 Z3106 57),(R u92 Z1024 92)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 (R u27 Z1248 27) 57),Z2399,Z3471⟩,⟨(R Z429 u137 137),(R u27 Z1571 27),Z2678,Z3900⟩,⟨(R u12 Z795 12),(R u37 Z1907 37),Z2904,Z4149⟩,⟨(R u85 Z1068 85),(R Z2112 u106 106),Z3178,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u27 Z1352 27),Z2478,Z3519⟩,⟨(R u78 Z491 78),(R u101 (R u65 Z1698 65) 101),(R u114 Z2790 114),Z3998⟩,⟨(R u114 Z922 114),(R u37 Z1961 37),(R u121 Z2932 121),(R u114 Z922 114)⟩,⟨(R u85 Z1112 85),Z2211,Z3227,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1456 21),Z2594,Z3645⟩,⟨(R u12 Z570 12),Z1809,Z2824,Z4031⟩,⟨Z959,(R u36 Z2017 36),(R u121 Z2976 121),Z959⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),Z3296,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1180,(R u101 Z2311 101),Z3301⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1481 85),(R (R Z2616 u59 59) u179 179),Z3666⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u36 Z1819 36),Z2840,Z4041⟩,⟨(R Z988 u91 91),(R u36 Z2024 36),(R u121 Z3027 121),(R Z988 u91 91)⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1222 96),Z2369,Z3325⟩,⟨Z386,(R u96 (R u78 Z1538 78) 96),Z2654,Z3810⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1890 101),(R (R Z2880 u64 64) u184 184),Z4128⟩,⟨Z1038,(R Z2060 u100 100),(R u121 Z3132 121),Z1038⟩⟩,⟨⟨(R u65 Z116 65),(R Z1282 u91 91),Z2435,Z3489⟩,⟨(R u65 Z449 65),(R u96 Z1588 96),(R Z2698 u100 100),Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),Z2910,Z4155⟩,⟨(R u21 Z1080 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3192,(R u21 Z1080 21)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2486 u80 80) u111 111),Z3545⟩,⟨(R u12 Z516 12),(R u42 (R u36 Z1727 36) 42),(R u114 Z2796 114),Z4011⟩,⟨(R u114 Z928 114),(R u37 Z1974 37),(R u121 Z2937 121),(R u114 Z928 114)⟩,⟨(R u21 Z1133 21),(R Z2221 u111 111),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1195,Z2329,(R u96 Z3305 96)⟩,⟨(R u79 Z335 79),Z1496,Z2630,Z3745⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1831 36),Z2850,Z4047⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z2030 36),(R u121 Z3039 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),Z1227,(R Z2376 u106 106),Z3443⟩,⟨Z402,(R u96 (R u78 Z1542 78) 96),(R u36 Z2664 36),Z3821⟩,⟨(R u79 Z767 79),(R u101 Z1895 101),Z2888,Z4132⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u57 (R u42 Z2067 42) 57),(R u121 Z3144 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2450,Z3498⟩,⟨(R u12 Z462 12),(R u96 (R u92 Z1633 92) 96),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),(R u57 Z2925 57),Z4162⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3207,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u92 Z1435 92),(R u114 Z2580 114),Z3601⟩,⟨(R u27 Z528 27),(R u36 Z1770 36),Z2806,Z4017⟩,⟨(R u27 Z941 27),(R u101 Z1988 101),(R u121 Z2941 121),(R u27 Z941 27)⟩,⟨(R u21 Z1143 21),(R (R (R Z2273 u76 76) u100 100) u106 106),(R Z3261 u111 111),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1213 96),(R u42 Z2340 42),(R u96 Z3309 96)⟩,⟨Z353,(R (R Z1521 u14 14) u32 32),Z2642,Z3753⟩,⟨(R u78 Z654 78),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2856,Z4086⟩,⟨(R u92 Z1020 92),Z2046,(R u92 Z3098 92),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u27 Z1239 27) 57),Z2388,Z3449⟩,⟨(R u1 Z408 1),(R u78 Z1546 78),(R u114 Z2674 114),Z3866⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 (R Z1904 u69 69) 101),Z2897,Z4138⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),Z3166,(R u85 Z1064 85)⟩⟩,⟨⟨Z139,(R u92 Z1325 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u42 (R u12 Z474 12) 42),(R u96 (R u92 Z1650 92) 96),(R (R Z2774 u50 50) u53 53),Z3983⟩,⟨Z897,Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4166⟩,⟨(R u85 Z1108 85),Z2198,Z3211,(R u85 Z1108 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u21 Z1449 21),(R u114 Z2591 114),Z3611⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1775 36),Z2814,Z4027⟩,⟨(R u27 Z953 27),(R Z2009 u111 111),(R u121 Z2945 121),(R u27 Z953 27)⟩,⟨(R u85 Z1158 85),(R u37 Z2281 37),Z3293,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1218,(R Z2353 u14 14),Z3318⟩,⟨(R Z376 u136 136),(R u96 (R u78 Z1529 78) 96),Z2646,Z3767⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1875 37),Z2862,Z4100⟩,⟨(R u92 Z1026 92),Z2053,(R u57 Z3111 57),(R u92 Z1026 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 (R u27 Z1251 27) 57),(R Z2404 u15 15),Z3472⟩,⟨(R u65 Z434 65),(R (R Z1577 u15 15) u32 32),Z2680,Z3901⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1908 37),Z2906,Z4150⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u42 Z2124 42),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u27 Z1355 27),(R Z2482 u111 111),Z3521⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1703 65) 101),(R u114 Z2791 114),Z4000⟩,⟨(R u114 Z924 114),(R u37 Z1969 37),(R u121 Z2933 121),(R u114 Z924 114)⟩,⟨Z1128,(R Z2217 u111 111),Z3231,Z1128⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1461 21),Z2606,Z3651⟩,⟨(R u12 Z576 12),Z1810,(R Z2829 u53 53),Z4032⟩,⟨Z969,Z2019,(R u121 (R u114 Z2977 114) 121),Z969⟩,⟨(R u85 Z1168 85),(R u37 Z2291 37),(R u96 Z3297 96),(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1182,(R u101 Z2320 101),Z3302⟩,⟨(R u79 Z331 79),(R u85 Z1484 85),(R (R Z2618 u59 59) u179 179),Z3668⟩,⟨Z618,(R u36 Z1821 36),Z2841,Z4043⟩,⟨Z989,Z2025,(R u121 Z3028 121),Z989⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1223 96),(R u78 Z2370 78),Z3327⟩,⟨Z389,(R u96 Z1539 96),(R u36 Z2655 36),Z3816⟩,⟨(R u79 Z761 79),(R u101 Z1891 101),(R (R Z2881 u64 64) u184 184),Z4129⟩,⟨(R u21 Z1044 21),(R Z2062 u100 100),(R u121 Z3137 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2437,Z3491⟩,⟨(R u65 Z450 65),(R u96 (R u79 Z1589 79) 96),(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),Z2911,Z4157⟩,⟨(R u21 Z1081 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3198,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2488,Z3546⟩,⟨(R u27 (R u12 Z520 12) 27),(R u114 Z1757 114),(R u114 Z2797 114),Z4012⟩,⟨(R u114 Z929 114),(R Z1983 u167 167),(R u121 Z2938 121),(R u114 Z929 114)⟩,⟨(R u21 Z1140 21),(R Z2222 u111 111),(R Z3258 u111 111),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1201,(R u42 Z2330 42),(R u96 Z3306 96)⟩,⟨(R u79 Z343 79),Z1500,Z2636,Z3746⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1834 36),Z2851,Z4048⟩,⟨(R (R Z1014 u28 28) u148 148),Z2031,Z3052,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1228 96),Z2383,Z3445⟩,⟨(R Z403 u80 80),(R u78 Z1543 78),Z2665,Z3823⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1896 101),Z2889,Z4134⟩,⟨(R u85 Z1060 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z3150 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u42 (R u12 Z463 12) 42),(R u96 (R u92 Z1637 92) 96),Z2753,Z3917⟩,⟨Z883,(R u101 Z1938 101),(R u57 Z2926 57),Z4163⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3208,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 (R u92 Z1438 92) 96),(R u114 Z2588 114),Z3603⟩,⟨(R u27 Z532 27),(R u36 Z1771 36),Z2811,Z4021⟩,⟨Z943,(R u101 Z1996 101),(R u121 Z2942 121),Z943⟩,⟨(R u21 Z1144 21),(R (R (R Z2275 u76 76) u100 100) u106 106),(R Z3262 u111 111),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨Z35,Z1214,(R u42 Z2341 42),(R u96 Z3310 96)⟩,⟨Z370,(R (R Z1524 u14 14) u32 32),Z2643,Z3755⟩,⟨(R u79 Z657 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2858,Z4090⟩,⟨Z1022,Z2047,Z3099,Z1022⟩⟩,⟨⟨Z88,(R u57 Z1242 57),Z2390,Z3469⟩,⟨(R u1 Z411 1),Z1553,(R u114 Z2675 114),Z3868⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z1905,Z2899,Z4139⟩,⟨(R u85 Z1065 85),(R u121 Z2102 121),Z3167,(R u85 Z1065 85)⟩⟩,⟨⟨Z141,(R u92 Z1328 92),Z2472,Z3506⟩,⟨(R u42 (R u12 Z475 12) 42),(R u96 (R Z1656 u80 80) 96),(R (R Z2776 u50 50) u53 53),Z3984⟩,⟨(R Z906 u50 50),(R u37 Z1959 37),(R u121 Z2930 121),Z4167⟩,⟨(R u85 Z1109 85),Z2200,Z3225,(R u85 Z1109 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1452 21),(R u114 Z2592 114),Z3613⟩,⟨(R u12 Z566 12),(R Z1791 u33 33),Z2815,Z4029⟩,⟨(R u27 Z954 27),Z2011,(R u121 Z2973 121),(R u27 Z954 27)⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),(R u96 Z3294 96),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1219 96),Z2358,Z3319⟩,⟨(R Z378 u136 136),Z1533,Z2647,Z3769⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1879 37),Z2863,Z4102⟩,⟨(R u92 Z1029 92),Z2057,(R u57 Z3112 57),(R u92 Z1029 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1268 121),(R Z2406 u15 15),Z3473⟩,⟨(R u65 Z437 65),(R u96 (R u79 Z1582 79) 96),(R u114 Z2684 114),Z3905⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1910 37),Z2907,Z4151⟩,⟨Z1076,(R u42 Z2135 42),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u27 Z1358 27),(R (R Z2483 u80 80) u111 111),Z3522⟩,⟨(R (R Z509 u76 76) u106 106),(R u101 (R u65 Z1704 65) 101),(R u114 Z2792 114),Z4004⟩,⟨(R u114 Z925 114),(R u37 Z1970 37),(R u121 Z2934 121),(R u114 Z925 114)⟩,⟨Z1129,(R Z2218 u111 111),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1129⟩⟩,⟨⟨(R u78 Z290 78),(R u21 Z1462 21),Z2610,Z3661⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1811,Z2837,Z4033⟩,⟨Z972,Z2020,(R u121 Z2979 121),Z972⟩,⟨(R u85 Z1169 85),(R Z2299 u173 173),Z3298,(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
