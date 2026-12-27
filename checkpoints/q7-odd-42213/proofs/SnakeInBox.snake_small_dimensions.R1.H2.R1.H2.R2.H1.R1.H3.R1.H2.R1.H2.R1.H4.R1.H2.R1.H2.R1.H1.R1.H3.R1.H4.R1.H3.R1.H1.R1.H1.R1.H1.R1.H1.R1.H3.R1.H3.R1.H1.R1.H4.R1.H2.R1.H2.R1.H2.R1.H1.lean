import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449485359) (lf 1761367) (lf 141304157634784)) (node (lf 1187857) (lf 1107989974287311026) (lf 6376054863) (lf 3178861)) (node (lf 122056529363086) (lf 4161241120) (lf 136355080077480) (lf 16912769148)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 1007667) (lf 15772418144))) (node (node (lf 9463472261) (lf 7583703087) (lf 136354476007638) (lf 3227927)) (node (lf 1482899) (lf 4094124083) (lf 53332622934048) (lf 98965710602256)) (node (lf 15100813457) (lf 565253) (lf 68727060930605) (lf 13087703092)) (node (lf 26391030824968) (lf 7449731143) (lf 16712130775) (lf 16108052592))) (node (node (lf 13355786375) (lf 797232803100295312) (lf 53332555816989) (lf 3326247)) (node (lf 14564139169) (lf 4094074909) (lf 8302034753247350751392) (lf 10469531676)) (node (lf 55528357437477) (lf 118211393151111) (lf 8855504637150434525356) (lf 15772074038)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 8389615707) (lf 10994736881380318609442))) (node (node (lf 1155085) (lf 32988906012708) (lf 123709890977949) (lf 3244363)) (node (lf 414364153214640154) (lf 1564735) (lf 1062977070778040516) (lf 12215148598)) (node (lf 125906229436549) (lf 1679555) (lf 62129856946225) (lf 16107724912)) (node (lf 3020201997) (lf 1080987069898670284) (lf 1153060609606779068) (lf 3020201997)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 47834259308566) (lf 3187075)) (node (lf 2951695242168969035784) (lf 101717107974313) (lf 123710025162959) (lf 3342701)) (node (lf 122058542629006) (lf 1597507) (lf 909419) (lf 13087604776)) (node (lf 100617059360903) (lf 14832738501) (lf 67076786634802) (lf 15301656676))) (node (node (lf 13221601413) (lf 3288670225) (lf 8255152219) (lf 3277083)) (node (lf 12147990661) (lf 12685107379) (lf 123710025212113) (lf 123154966773776)) (node (lf 15100813457) (lf 6778560517) (lf 110016824881924623630434348) (lf 12080431156)) (node (lf 128104984289447) (lf 4058707078566841466894) (lf 141303956300009) (lf 16913358972))) (node (node (lf 891803995215036551) (lf 3691421747) (lf 6510321741) (lf 3260715)) (node (lf 1270064576834273307) (lf 8389107741) (lf 9445746396616225063072) (lf 125354795368476)) (node (lf 29140078338053) (lf 4765294601) (lf 62129856897103) (lf 14362001475)) (node (lf 1925293) (lf 7584096337) (lf 16980599003) (lf 1925293))) (node (node (lf 112710479093893) (lf 103916265447589) (lf 139103322218653) (lf 3211601)) (node (lf 10537361549) (lf 516151) (lf 1062977070777794724) (lf 14362001443)) (node (lf 1368103) (lf 1794255) (lf 62129655382064) (lf 16913031292)) (node (lf 12685025453) (lf 745555) (lf 8255168575) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 11745419407) (lf 1108007568621101266) (lf 3252619)) (node (lf 7674638256168252850316) (lf 136901614297257) (lf 14967038159) (lf 3342703)) (node (lf 6509830173) (lf 811075) (lf 1958123) (lf 11275124776)) (node (lf 1384489) (lf 14832738445) (lf 2023603) (lf 136354743648356))) (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 14967087323) (lf 3178789)) (node (lf 1252030384766599174) (lf 9224227824150620029082) (lf 123710025179297) (lf 131951059927056)) (node (lf 417827) (lf 6912860231) (lf 132507057823917) (lf 136351522422836)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 141303956185273) (lf 6789194545579406164104))) (node (node (lf 2751602697) (lf 3691405331) (lf 53332555702301) (lf 3309875)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 1876069) (lf 131951865233436)) (node (lf 88255274378863047984037892) (lf 4698177544) (lf 7449927759) (lf 15301640259)) (node (lf 1925307) (lf 101553901350691461298487312) (lf 68727732019293) (lf 1925307))) (node (node (lf 96216999387271) (lf 30239992635415) (lf 1135030266232406172) (lf 3342685)) (node (lf 121506572230797) (lf 12819325111) (lf 60480052543526) (lf 15302156388)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 132506789224625) (lf 14362173526)) (node (lf 11611185293) (lf 14698602707) (lf 8188051518) (lf 11611185293)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 136904298930391) (lf 3350935)) (node (lf 3422740499) (lf 16711622837) (lf 53332690051105) (lf 85771570872336)) (node (lf 10805813393) (lf 1859779) (lf 68727060930661) (lf 136350717116456)) (node (lf 26940786647049) (lf 5436465223) (lf 1859795) (lf 16107044966))) (node (node (lf 2617434119) (lf 97318390276241) (lf 9224371956933029675162) (lf 3211559)) (node (lf 1777825) (lf 8389107771) (lf 141302345474257) (lf 10940022812)) (node (lf 1466531) (lf 6912794631) (lf 139104127590605) (lf 123157516910646)) (node (lf 8560118009301034123400) (lf 8781650092566125265038) (lf 1121531562716496056) (lf 8560118009301034123400))) (node (node (lf 11342520455) (lf 12550856883) (lf 8389369885) (lf 3227975)) (node (lf 51131384569883) (lf 139100905971869) (lf 59380406698020) (lf 11275624488)) (node (lf 125906229469349) (lf 745549) (lf 132507191861423) (lf 1925187)) (node (lf 4094042157) (lf 132506252353741) (lf 68727664771132) (lf 4094042157))) (node (node (lf 11745222791) (lf 30239925518358) (lf 53332690001999) (lf 3162467)) (node (lf 8117414157133615939724) (lf 4228358177) (lf 132506789388457) (lf 1925283)) (node (lf 56628540203047) (lf 7315529805) (lf 9445818464107209818288) (lf 138552827412566)) (node (lf 15906218125) (lf 6174687300) (lf 141304224751841) (lf 15906218125))))) (node (node (node (node (lf 155653) (lf 4228243495) (lf 52232641372183) (lf 141304157569248)) (node (lf 26940249612297) (lf 1107986675685277862) (lf 12913153249393756520526) (lf 3195245)) (node (lf 122058542678170) (lf 34088887386144) (lf 136355549880488) (lf 98967321215016)) (node (lf 100617059377319) (lf 14832771277) (lf 811091) (lf 131956428636256))) (node (node (lf 1122437) (lf 3288703017) (lf 1794139) (lf 3277079)) (node (lf 1286277) (lf 4228341811) (lf 53332622835744) (lf 100065222246416)) (node (lf 10805813393) (lf 6778560517) (lf 68726792429645) (lf 117659824472116)) (node (lf 97318121824421) (lf 5302181903) (lf 16712130743) (lf 16643981419))) (node (node (lf 11208351879) (lf 1080961229026328744) (lf 8389369947) (lf 3162411)) (node (lf 14564139145) (lf 8389107765) (lf 9445746397716005191840) (lf 13087506460)) (node (lf 29139809902597) (lf 117661570228418) (lf 9298240007368015970476) (lf 131953610063926)) (node (lf 1433773) (lf 6510223437) (lf 8389615675) (lf 1433773))) (node (node (lf 86321394720901) (lf 4026966066) (lf 139103053766813) (lf 3260747)) (node (lf 3394471143134332141580) (lf 4228341815) (lf 1062977070778040484) (lf 1597475)) (node (lf 6641602578041397330052) (lf 1794253) (lf 62129789829200) (lf 16643981379)) (node (lf 7315234853) (lf 1008921229322190992) (lf 1139548160517701820) (lf 7315234853)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 51682885550102) (lf 3195139)) (node (lf 6493974569610265067656) (lf 12416639157) (lf 15101321431) (lf 3211631)) (node (lf 1318945) (lf 565315) (lf 876643) (lf 117659019165736)) (node (lf 819750800968704162) (lf 15906480325) (lf 2056439) (lf 15301697636))) (node (node (lf 1351813) (lf 7583703081) (lf 6376087635) (lf 3293467)) (node (lf 98966516678788) (lf 12685107355) (lf 123710025212065) (lf 125353990062096)) (node (lf 1335331) (lf 112163408068740) (lf 110016824868412175078228012) (lf 12080472116)) (node (lf 128104447402121) (lf 14027448519) (lf 141303956299993) (lf 136355548954736))) (node (node (lf 1122313) (lf 3959857203) (lf 8389402717) (lf 3309867)) (node (lf 1270064576834265106) (lf 33538661785629) (lf 1859683) (lf 10469818396)) (node (lf 55528894341157) (lf 5436383241) (lf 62129856897071) (lf 14362894422)) (node (lf 1532079) (lf 6510223377) (lf 16980598971) (lf 1532079))) (node (node (lf 112711552966797) (lf 12685058213) (lf 139103053652125) (lf 3178845)) (node (lf 12684861595) (lf 516143) (lf 61029808365607) (lf 14362632278)) (node (lf 30239724216359) (lf 1925327) (lf 141303419347121) (lf 123159664394326)) (node (lf 11879686285) (lf 679955) (lf 7449862207) (lf 11879686285)))) (node (node (node (lf 1597575) (lf 12819226767) (lf 1108004270019068102) (lf 3293443)) (node (lf 7674638256168252850312) (lf 16711622839) (lf 1008928926708973774) (lf 3252619)) (node (lf 6509830161) (lf 1614019) (lf 1925347) (lf 11275165736)) (node (lf 26940786663461) (lf 15906480269) (lf 2056419) (lf 138553766936676))) (node (node (lf 1543577607) (lf 97318524493969) (lf 14832853147) (lf 3227941)) (node (lf 1252047976952643590) (lf 1548349) (lf 141302345490593) (lf 136349106503696)) (node (lf 811043) (lf 5302181895) (lf 139104396091597) (lf 138550545711156)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 1153058410315186392) (lf 8560118009301034123428))) (node (node (lf 9740061023700435124228) (lf 92484965266054652776169490) (lf 68725987057693) (lf 3277117)) (node (lf 120409073885339) (lf 139100906021045) (lf 59930162520101) (lf 136349911810076)) (node (lf 88255274414894044026257412) (lf 5369282568) (lf 7449927727) (lf 15302418532)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 68726792364093) (lf 1053944579064430754))) (node (node (lf 11745239183) (lf 34638307581975) (lf 1826911) (lf 3211615)) (node (lf 121508719730843) (lf 12819292335) (lf 56631426072614) (lf 835619)) (node (lf 56628540153895) (lf 1679437) (lf 9445818464107210014928) (lf 15772336214)) (node (lf 15906218149) (lf 14430134419) (lf 7382745150) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 3288719401) (lf 15101272279) (lf 3211529)) (node (lf 369322658980085779) (lf 16711622825) (lf 53332689952801) (lf 9663963152)) (node (lf 15100813469) (lf 1613893) (lf 62129722662989) (lf 138549740404776)) (node (lf 26391030841380) (lf 6376005711) (lf 1859763) (lf 16643981414))) (node (node (lf 4764917767) (lf 132503030833321) (lf 1810525) (lf 3227943)) (node (lf 1515657) (lf 33539064504349) (lf 123709890896033) (lf 92369446043676)) (node (lf 1859747) (lf 56630687948871) (lf 139104127590573) (lf 125356540198966)) (node (lf 8560118009301034107016) (lf 1712209) (lf 1153058409375531192) (lf 8560118009301034107016))) (node (node (lf 9731907717) (lf 12282388627) (lf 68725718491165) (lf 3342663)) (node (lf 51131384602653) (lf 139100905906333) (lf 55531914428452) (lf 12080021539)) (node (lf 125905424130181) (lf 745551) (lf 131407344681134) (lf 1597547)) (node (lf 3288702989) (lf 123709085556881) (lf 68726725247036) (lf 3288702989))) (node (node (lf 13892706439) (lf 34088551759894) (lf 6510338135) (lf 3228003)) (node (lf 14966841499) (lf 4228259873) (lf 136904835899561) (lf 16107044899)) (node (lf 56628540137479) (lf 6241755205) (lf 9445818463007429755056) (lf 125359358771296)) (node (lf 1433647) (lf 753746) (lf 141304224686305) (lf 1433647))))) (node (node (node (node (lf 155655) (lf 7449468967) (lf 51682885648454) (lf 141303889133792)) (node (lf 44533509529617) (lf 1107989974287311014) (lf 123710025195735) (lf 3244397)) (node (lf 999903581619568782) (lf 4161142816) (lf 1925227) (lf 100066832859176)) (node (lf 96218610196615) (lf 15906513101) (lf 811059) (lf 136354475212896))) (node (node (lf 1155205) (lf 3288702993) (lf 6376104027) (lf 3293463)) (node (lf 1482909) (lf 4228341787) (lf 53332488618016) (lf 13087408144)) (node (lf 15100813469) (lf 6778626117) (lf 68726792429613) (lf 123157382692916)) (node (lf 101716705222823) (lf 7449862223) (lf 16577650871) (lf 16644923512))) (node (node (lf 13355835527) (lf 1080961229026328720) (lf 6241869853) (lf 3195179)) (node (lf 118759605141640) (lf 4094009373) (lf 9445746397716005126304) (lf 117658213859356)) (node (lf 55528894308389) (lf 113263053914246) (lf 1957999) (lf 136351656640566)) (node (lf 1417379) (lf 7583965261) (lf 1007707) (lf 1417379))) (node (node (lf 95118293082253) (lf 3557179428) (lf 139103322218701) (lf 3293515)) (node (lf 414364153214640140) (lf 516155) (lf 1044961022799544484) (lf 1335363)) (node (lf 8412490009117514285188) (lf 1925325) (lf 62129789829168) (lf 16644595832)) (node (lf 7315365933) (lf 1728595) (lf 1153060608667254972) (lf 7315365933)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 9076798002144061571270) (lf 3219847)) (node (lf 7674566190327676371080) (lf 136901614297269) (lf 15101321423) (lf 3285391)) (node (lf 2214830097) (lf 581699) (lf 1007723) (lf 123156577386536)) (node (lf 783718705347707014) (lf 13758931085) (lf 2023651) (lf 15772450916))) (node (node (lf 1613957) (lf 62125695639569) (lf 8255168603) (lf 3326235)) (node (lf 47832446984211) (lf 12819325083) (lf 123710025179345) (lf 9664512016)) (node (lf 303139) (lf 1630279) (lf 139104396091621) (lf 15772057652)) (node (lf 101716705222793) (lf 14966989007) (lf 136905775456441) (lf 138554572243056))) (node (node (lf 2751537159) (lf 3557187603) (lf 6510321693) (lf 3326251)) (node (lf 10537361555) (lf 68723570810925) (lf 6913040483) (lf 10469859356)) (node (lf 55528894275589) (lf 5369282628) (lf 7584211023) (lf 15033172035)) (node (lf 1925295) (lf 7583965201) (lf 1135045110511911098) (lf 1925295))) (node (node (lf 918828892453707908) (lf 846777897163571364) (lf 1135030266232520908) (lf 3277149)) (node (lf 14832345243) (lf 4228341815) (lf 61029808136231) (lf 15033172003)) (node (lf 25841275035655) (lf 1794243) (lf 141303419314385) (lf 125358687682646)) (node (lf 15906250925) (lf 6107619411) (lf 8188182622) (lf 15906250925)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 1108007568621101254) (lf 3318163)) (node (lf 7674638256168252833928) (lf 12416622761) (lf 1843297) (lf 3187075)) (node (lf 1297089471455658000) (lf 1630403) (lf 2056427) (lf 15771959336)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 2056403) (lf 876646))) (node (node (lf 2617319431) (lf 132503030849705) (lf 14967070875) (lf 3309861)) (node (lf 1252047979033059334) (lf 4094124085) (lf 123709890961617) (lf 138548129792016)) (node (lf 1351843) (lf 6912925767) (lf 139104396091565) (lf 13087719478)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 1153058410315186360) (lf 8560081976655523119240))) (node (node (lf 9731907719) (lf 12282405043) (lf 8389369933) (lf 3350935)) (node (lf 981886983818403986) (lf 139100906021021) (lf 59930162274341) (lf 138548935098396)) (node (lf 99517413531813) (lf 5369266184) (lf 7449731119) (lf 835651)) (node (lf 1417261) (lf 123709085573265) (lf 68727664902236) (lf 1417261))) (node (node (lf 13892722831) (lf 34088551858214) (lf 53332690034775) (lf 3318163)) (node (lf 14832345229) (lf 105015844192430) (lf 60480052314150) (lf 1335398)) (node (lf 56627600613383) (lf 5436448837) (lf 9445818464107210014896) (lf 131955757547606)) (node (lf 12684992653) (lf 981902380672499858) (lf 67077592039486) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 62125695688745) (lf 16711885015) (lf 3326217)) (node (lf 1728659) (lf 1116994424628740264) (lf 53332555735073) (lf 10939924496)) (node (lf 1319057) (lf 630853) (lf 62129722662957) (lf 100067638165556)) (node (lf 22542538801160) (lf 7449747535) (lf 1728691) (lf 16912449638))) (node (node (lf 4765048839) (lf 132503030833297) (lf 6510321755) (lf 3260711)) (node (lf 1777801) (lf 68723570860085) (lf 141302345441489) (lf 98966515908636)) (node (lf 1351717) (lf 56630687883271) (lf 130307497500845) (lf 12214648886)) (node (lf 385069) (lf 6510223439) (lf 2056315) (lf 385069))) (node (node (lf 11342520453) (lf 6863008549520194945170) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 51131384569869) (lf 851282596235411612) (lf 59380406452260) (lf 12080930868)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 1974385) (lf 1925315)) (node (lf 7315267629) (lf 132505178579089) (lf 1153060609606910172) (lf 7315267629))) (node (node (lf 13892968591) (lf 855785096552530086) (lf 6510338127) (lf 3309923)) (node (lf 14966841487) (lf 4094042145) (lf 136905372803241) (lf 16107462768)) (node (lf 88858040197222780681601030) (lf 7315497029) (lf 1007715) (lf 15033221216)) (node (lf 3288719399) (lf 671812) (lf 141303956250849) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228243471) (lf 51682885648406) (lf 3162371)) (node (lf 2951695242168969052168) (lf 1107989974220161190) (lf 15101321435) (lf 3309933)) (node (lf 122058542678158) (lf 4026925088) (lf 893035) (lf 11274838056)) (node (lf 100616656707719) (lf 14027432077) (lf 679987) (lf 138553498501216))) (node (node (lf 11074117765) (lf 7583703085) (lf 6241869907) (lf 3326231)) (node (lf 1482885) (lf 12819341499) (lf 123710025212121) (lf 117657408552976)) (node (lf 123705863938193) (lf 5167947781) (lf 110016382146554406048989228) (lf 125356405981236)) (node (lf 97318121824393) (lf 7449731087) (lf 2039929) (lf 16912449643))) (node (node (lf 13356032135) (lf 1466419) (lf 68725718605853) (lf 3244331)) (node (lf 1269787) (lf 8389107757) (lf 9445746397715736690848) (lf 123155772080156)) (node (lf 55528088969221) (lf 5436399685) (lf 7584211047) (lf 138550679928886)) (node (lf 1532077) (lf 62128917192781) (lf 1007675) (lf 1532077))) (node (node (lf 112710479126669) (lf 4026966052) (lf 123709890863261) (lf 3342667)) (node (lf 103914654638235) (lf 4228309039) (lf 1062975421309026468) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1695939) (lf 62129789599792) (lf 16912449603)) (node (lf 11879686309) (lf 712787) (lf 8255299679) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 999917878962176198) (lf 3227907)) (node (lf 7674638247921714299016) (lf 12416639145) (lf 14967070935) (lf 3309935)) (node (lf 53328528777233) (lf 680003) (lf 1941739) (lf 125355600674856)) (node (lf 819750800901554310) (lf 15906611405) (lf 2023635) (lf 131956697071716))) (node (node (lf 13221798021) (lf 7583703057) (lf 4501428942933745877018) (lf 3326241)) (node (lf 47832446984199) (lf 16845889723) (lf 141302345490649) (lf 15771762704)) (node (lf 319523) (lf 5839118407) (lf 132507057823949) (lf 131953475846196)) (node (lf 128105521225897) (lf 14027448463) (lf 141303956185305) (lf 138555109113976))) (node (node (lf 2751537157) (lf 3959873587) (lf 68725987057741) (lf 3178801)) (node (lf 12550643867) (lf 68723570810909) (lf 106993846205060452603936802) (lf 15771861020)) (node (lf 88253503491431971867082756) (lf 43985163288584) (lf 7584210991) (lf 15033983072)) (node (lf 1532067) (lf 62128917192721) (lf 2072701) (lf 1532067))) (node (node (lf 9731956871) (lf 1499191) (lf 1135030266232520860) (lf 3293533)) (node (lf 103914386186381) (lf 4228309039) (lf 60480052543558) (lf 15033720928)) (node (lf 56628003282983) (lf 1925339) (lf 141303419314353) (lf 14362132566)) (node (lf 12684992677) (lf 5839151123) (lf 8188182590) (lf 12684992677)))) (node (node (node (lf 1597587) (lf 16040452239) (lf 1108007568553951430) (lf 3326211)) (node (lf 1204243) (lf 136901614280873) (lf 53332690051153) (lf 3219847)) (node (lf 1319069) (lf 1728707) (lf 1941613) (lf 131952670539816)) (node (lf 26940786663433) (lf 1695823) (lf 2056371) (lf 1925222))) (node (node (lf 4764803079) (lf 132503030849681) (lf 16846119067) (lf 3326245)) (node (lf 1515681) (lf 4094124061) (lf 141302345474265) (lf 10469269532)) (node (lf 1368227) (lf 5839052807) (lf 132507057627309) (lf 117659958689846)) (node (lf 8560118005452542083208) (lf 14966972559) (lf 1153058410315055288) (lf 8560118005452542083208))) (node (node (lf 92918464454791) (lf 12550840499) (lf 6241755165) (lf 3211591)) (node (lf 1286173) (lf 139100905971885) (lf 59380406698052) (lf 11274616867)) (node (lf 125905692598437) (lf 647245) (lf 110620845065368920025317422) (lf 1597542)) (node (lf 3288703013) (lf 132505178595473) (lf 68727664902204) (lf 3288703013))) (node (node (lf 113811198713999) (lf 34088551858198) (lf 6510338139) (lf 3342687)) (node (lf 121508719730829) (lf 4228358193) (lf 136905372803301) (lf 1335403)) (node (lf 30239724199943) (lf 6241787981) (lf 8892402629997261095088) (lf 136353804124246)) (node (lf 15906349229) (lf 6241804357) (lf 141304224751857) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 3288719377) (lf 16711950553) (lf 3211543)) (node (lf 1286291) (lf 4228358203) (lf 53332622934096) (lf 92368640737296)) (node (lf 1843361) (lf 827461) (lf 68727060930637) (lf 12080144436)) (node (lf 26391030841352) (lf 6375989319) (lf 1126035161941164210) (lf 16107044971))) (node (node (lf 11208302727) (lf 132503030800529) (lf 68725987057755) (lf 3309863)) (node (lf 1777849) (lf 4094074925) (lf 9445746397716005191888) (lf 100066027552796)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 139104127393965) (lf 12214689846)) (node (lf 483373) (lf 7583965263) (lf 1024123) (lf 483373))) (node (node (lf 11342585993) (lf 1482805) (lf 139103322218715) (lf 3195211)) (node (lf 270233571774644236) (lf 1135011022429847708) (lf 130307766132901) (lf 12214255651)) (node (lf 125905692565637) (lf 1695949) (lf 62129856946257) (lf 16107044931)) (node (lf 4094009381) (lf 132506252353681) (lf 1153060609606910140) (lf 4094009381))) (node (node (lf 927837190414786694) (lf 9076653869361651925158) (lf 6376087639) (lf 3342691)) (node (lf 104464343318670) (lf 4161241136) (lf 131957033566376) (lf 16644333688)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 1007699) (lf 15033262176)) (node (lf 4228259887) (lf 753732) (lf 141304157634800) (lf 4228259887))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa123d8c3350809 0xa0213ec27d0b22 0x16fc2f8428584aa 0x1ed61f384068f67) (w 0x1ede2ea857f07f1 0x102a3dcc57f0be1 0x5ac13a47bb866a 0x191c0a881c105de)) (q (w 0x183c30486110c62 0x17ba3dec0070c0e 0x160413b47bf8a8e 0xdc23e1c5f10f83) (w 0x9da3e2c48d090e 0xf9c1fd47c78492 0x103c2c784148f93 0x1056346863c881f))) (q (q (w 0x1cbc399852d0e4d 0x1f2e2c585dc8c7b 0x13ba3e6c11f0189 0xf9c20247cf899a) (w 0x1f4e34b865e8fa3 0x1f5614a82990e31 0x13823ebc58309b5 0x122c20847d98a5a)) (q (w 0x10142bf85ec8fb7 0x1c0c14d87308fbb 0x1e340e947d58faa 0x1f7e09a815502b2) (w 0x2c23f0c2e90be1 0x45c07f47e38c3e 0x1b4c14d86ba8fcb 0x1fa630f80b28fcf)))) (q (q (q (w 0x9923f5c1170201 0x14b42f247ed8492 0x185630a86248fdf 0xd7432586750cc9) (w 0x61c14146258382 0x1fce2d185b68fe3 0xe8e1d183a70fb9 0xe9e0e086190c99)) (q (w 0x122326c18704f9 0x161426d47dd830e 0x188634986208feb 0x1fde381828f0e39) (w 0x1fdc14a828b0e09 0x1aec14786be8fef 0x189e30c86268ff3 0x623fdc1e703a5))) (q (q (w 0x1cfa3b2c6ff0eca 0x1d123fec713051e 0x17923ffc28f0536 0x200e23588018a66) (w 0x16d2402c3e707f9 0x12cc2f04807852e 0x4d409b81b68967 0x202e28b85e49013)) (q (w 0x17c2406c48b081d 0x1674141480f8b8a 0x119425f48118b1e 0x205612382829027) (w 0x70240bc58707f9 0x151c2f9464b8c96 0xece1d9855a9033 0x1b8440dc5a50505))))) (q (q (q (q (w 0x99a40ec1370272 0x14642ed481f828a 0x208e12482629043 0xc12412c4530bb1) (w 0x16fc2ec48278456 0xa4c14c871c9053 0x20b617482749057 0x150a417c14504c1)) (q (w 0x10d424948318716 0x20ce2c38262886b 0x20d61ae87d30d15 0x16043f048378aae) (w 0x183a41cc47b105a 0x1c323883b8d26 0x13940f98542907b 0xb5c0e9483f89c2))) (q (q (w 0x210e28b85689083 0x1982420c2d31081 0x20ee1ae80071076 0x1c305860d0fc5) (w 0x2116227849e8c1b 0x1012423c24904c1 0x118c21c484988f6 0x14e4271484b81a2)) (q (w 0x213e2c28274909b 0x74a428c24904e9 0x136a16ac2d505b6 0xab417a4853828a) (w 0x185a42ac1070202 0x15ac41846178c32 0x138c0dd84e503da 0x135a2b5c29702b2)))) (q (q (q (w 0x20c61fc86198b06 0xfea42bc1ef03a5 0x5140cd48598b0e 0x217612c81d290b7) (w 0x214242fc5bf0ba9 0x11341fd486185d2 0x219609e826490c7 0x1d0a433c2c304c5)) (q (w 0x1292434c73b0a32 0xf241a9486b8792 0x21be29085d690db 0x15842eb48718586) (w 0x21d6247841090e7 0xffa1e7c3cf0945 0xc7c1fc4877863e 0x1844307800690f3))) (q (q (w 0x184642c82648c1f 0x1f4242cc0cf0205 0xc7c393487b88f6 0x21fe1d3869090fb) (w 0x1752440c31f0e75 0x954136488386fa 0x221e17085ee910b 0x702444c0cf01f1)) (q (w 0x574442483d907a 0x22361e584a49117 0x702447c58104c5 0x19841ae46478c8e) (w 0xfe42bf85d88cc3 0x224e18f834c9123 0x21aa44ac81704c9 0x33c1584897889a)))))) (q (q (q (q (q (w 0x226629d84e28563 0x20b444dc5810be1 0x18243038006913b 0x182643186d48c0f) (w 0x128244fc44d0941 0x11cc25048a18896 0x229618d83f89147 0x21fa453c44d0d7d)) (q (w 0x17c4104855705ca 0xb0c2eb487f8bda 0x98c2c085d89153 0x22b612382809157) (w 0xf82457c23d0121 0x48c045809300ce 0x225e08888969163 0x16e2459c44d0f91))) (q (q (w 0x13443648b5883a 0x22de02d808c90db 0x3fa45cc0cd0fd5 0x8ac18348bb819a) (w 0x22fe1d88106917b 0x1752460c11d0189 0x1f8439b48c38a32 0x114c08884a0918b)) (q (w 0x23261148306918f 0x1f4e1ae87d30ce5 0x1fa45bc063116d 0x7ac0e948cb8422) (w 0xc0e1178302919b 0x176a467c2990b71 0x112c41448d18a2e 0x235614985b491a7)))) (q (q (q (w 0x11ec46bc5bf0fc1 0x236e20f88ce91b3 0x15a246ec3ab0981 0x116443c48df879a) (w 0x238e149828091c3 0xb3c472c4590bb1 0x9942c284d891cf 0x23ae22c87c891d3)) (q (w 0x17d6277857d0be9 0x16442ef84df04d9 0x23b62dd85b70b16 0x24a477c43b0989) (w 0x151c2f648f180e6 0x23d622c83fa91e7 0x23de18f87d707f9 0x12c620b84b10825))) (q (q (w 0x13c247cc31b09cd 0x16fc47248fb899a 0x23fe023828291fb 0x24062a885530c49) (w 0x632481c58309e5 0x16744088281041e 0x241e0b984f4920b 0xfc06249098a8e)) (q (w 0x24362a388fa9217 0xfe2487c57d09dd 0x16fc2f64911868e 0x1c8439687c49227) (w 0xf9c43e83fc8f8b 0x245e24584c6922b 0x24661e98489098d 0x175a48dc4670991))))) (q (q (q (q (w 0x8c062491d8a32 0x1441e68354923f 0x248e29685de9243 0x312492c5df0f51) (w 0xf9c3b749278836 0x24ae19a84089253 0x1b4a3fdc20d0ff5 0x9b2496c0a511ea)) (q (w 0xc6c1aa492f8b36 0xe4e1c9806c9263 0xd5230bc617000d 0xcd427a493380a2) (w 0x24de0398106926b 0x954142820f0505 0x162c2e581d31273 0xf342a385669277))) (q (q (w 0x24fe170827c927b 0x151c2b2494182d2 0x8ac11486b09287 0x9f41088106928b) (w 0xf7c04a494785e6 0x252e26684f29293 0x151c49a494d866a 0xfc021808a929f)) (q (w 0x254e137881c92a3 0x138a4aac4730985 0x16fc2f7495783da 0x1d1c16486be92b3) (w 0x1e7416486ca92b7 0x257e2c984e692bb 0xc7c3c949618bba 0x232e02188ca92c7)))) (q (q (q (w 0x9720c5c1370315 0x14542e6425d8272 0x156e288855a8b9b 0xd121a1c3150685) (w 0xc5c1fa4345862a 0xcae189832a87eb 0x6320c7c137031d 0x143c2a0418d826e)) (q (w 0x150e28785428a83 0x58a0b2c13502c9 0x4d40b34163826a 0xece28883b282cf) (w 0x14aa3fdc1350ff5 0x141c294452b8a0e 0x149e28385268a53 0x6020bec12f02f9))) (q (q (w 0x4bc0bf4181825e 0x94e098825282ff 0x53a19fc30d067d 0x14242ab414f825a) (w 0x133e28584ce8aaf 0x54a0a8c12d02a1 0x168c4714153825a 0x22de09188b691c7)) (q (w 0xe8a2c7c58f1209 0x142448043a38902 0x1ef609687bc9203 0x1a309c613000d) (w 0x190c0e040078c16 0x190e32281c08c17 0x94a0e0c6490381 0x19741ae42538ca2))))))) (q (q (q (q (q (q (w 0x192632f835c8c8b 0xd72328c66306b9 0x199c1ae465d8cca 0x197e33d84ce86bb) (w 0x133a331c67f099d 0x19e426746658cfa 0x182e34a860a899f 0x133a322c6950c89)) (q (w 0x1a5c34144cf8d2a 0x1e34b80068ccf 0x1922321c6970c85 0x1a4c31946498d2e) (w 0x18ee349863a8c67 0x197a32cc6930cb1 0x1a340e0465f8d26 0x194634686508383))) (q (q (w 0x19ba315c6750c55 0x19d4309466f8cea 0x197633a865c8c27 0x18b231bc6550c6d) (w 0x1954320462d8caa 0x187632a861c8c83 0x62317c6550c5d 0xd9c00c46558eba)) (q (w 0xc5e18b801886cf 0x62189c3130031 0x1d6c00c46758dc6 0xc2618480188cf3) (w 0x6218ac3150031 0xd8400c43198632 0xdb61b6801886c3 0x6233dc7090031)))) (q (q (q (w 0x1da400c467d8ea6 0x1a0e3b080188cff 0x62346c74b0031 0x1d5c00c46938e6a) (w 0x1a5e3a780188d2b 0x62371c7210031 0x1b0c00c46a58d4a 0x5e00b83708033)) (q (w 0xdc2361c6e706e1 0x4c1b8400d801a 0xdc637c86c28027 0x19d232ac6f90ca9) (w 0x1bdc33c412b8256 0xc2637283088ceb 0x198a18cc13b0631 0x4cc33246638266))) (q (q (w 0x133e09984ce8ccb 0x19ea32fc1330cbd 0x1bc433e46798db2 0x19f6380867e8cf7) (w 0x1a3233fc6fd0d05 0x1b8434946838dd6 0x1a4e37a86948d1b 0x1b8a34ac6ef0d2d)) (q (w 0x1a7435246978dba 0x6635c80188d3b 0x9922b5c4fb0ad5 0x51447446a58b0a) (w 0x1b8e3fa82608d87 0xb0c36a46e7828a 0x92c41e46f98582 0x98c0a18709849a))))) (q (q (q (q (w 0x5c3b2472184ce 0x1cd63d2800d0026 0x15ca3a5c2c1060d 0x17823a7c52f07b2) (w 0x9123a9c54103ee 0x79c0b34757841a 0x8bc28c88de8eb7 0x1d8619a87288ebb)) (q (w 0x1da639785470e51 0x1af23fac22f0609 0xc5a46fc2c30592 0x1772474c811030e) (w 0xf4c25f47538ea6 0x24742c0882e920b 0x16944a8828292cb 0x259e2e387e092a3))) (q (q (w 0x25a610682130115 0x20ea4b5c02b04d9 0xd5241dc3eb07d2 0x7cc2a0496d8792) (w 0x177c2f0826d071e 0x98a2a0c58b0b22 0x5d441e496f902e 0x7cc0b2483d82de)) (q (w 0x17842cb826d0056 0x5cc27849718bca 0x203a4b9c4cd0a8e 0xf1c1ae497588ee) (w 0x165c2f143c18782 0x25e628d856292ef 0x23ea4bdc5950825 0x14242b2497d82e6)))) (q (q (q (w 0x4b40cd497f8a0e 0xfc44254981825e 0x14aa425c5c9091e 0x9da4c1c65d0d0e) (w 0x10f41fc498584a2 0x262623b84a0930f 0x704329498b887a 0x11044c441c185a2)) (q (w 0x110623985f085a3 0x1cd2329c17309e5 0x13ba4c4c491091e 0x15a24c6c4cd0a8e) (w 0x2524c7c1a109aa 0x160413a499180c6 0x171c22486249327 0x17cc2f8849f0a9a))) (q (q (w 0x10ec1fd499592ea 0x158a4ccc5e3132f 0x194045499b8a2e 0xf1c252499d80de) (w 0x14342eb87a6933f 0x16fc48e49a18a0e 0x269628685d49347 0x17ba4d3c5c30bb1)) (q (w 0xfe24d4c1ff0402 0x17ca4d5c30f0616 0x17ba4d6c1ff0402 0x14a24d7c50d0a12) (w 0x26c628386450d02 0x264c4d449b383ba 0x13ca4c9c1ff03fa 0x141c4d249b58b0a)))))) (q (q (q (q (q (w 0x26de0ec85da934b 0x26e629183251061 0x13ca4d3c2b9134d 0x133426c49bb8076) (w 0xffc192883a89b3 0x13ba4d5c9ab07f6 0x26ea4dec39f074a 0x133426b49bb8072)) (q (w 0xdec1bf84dc937f 0x26ce1bf89b289bb 0x270628685090bd9 0x270e17285c70be1) (w 0x17b24e2c37f09ad 0x271e23e84a3073a 0x16224e4c2e50601 0x19ea269c5d109a6))) (q (q (w 0x174600680170026 0x17c24dbc1dd136d 0x11cc20749cb85c2 0xdd41bc8830939b) (w 0x274619689cc939f 0x135a4e9c47d0be1 0x17ba4eac5070a16 0x3c404849d78b8e)) (q (w 0x1d41eb809081e3 0x276e0b4828693b3 0xdd61ba83790f6d 0x1ede32e86870a4d) (w 0x1a442ab49dd83ca 0x27862e085d893bf 0x192a4e4c2b91391 0x1a0a4f1c21b0446)))) (q (q (q (w 0x1dcc00b800d0026 0x279e2d2841093cb 0xfe24f4c9c30c49 0x118c39a49eb87d2) (w 0x172c2f149ed88d6 0x27c626684da93df 0xfe24f9c5c90e69 0xcb420749f587ca)) (q (w 0x27e62e585de93ef 0x67a4fdc31b06a1 0x114c25049fd82da 0x2806009868c93ff) (w 0x280e22982c90bb1 0x281623e84770cb9 0x281e23e84770cc1 0x194a4c3c3e9130d))) (q (q (w 0xf2c2514653899a 0x4e409a826c9413 0x283622587469417 0x19fa507c5191061) (w 0x28463d080170026 0x1f0a509c2c7060d 0x20742c747c385d2 0x79c045458f84de)) (q (w 0x8dc0398090942b 0xd341cf84a2942f 0x5e413a4a19877a 0xe642774a1b85ce) (w 0x78c0a74a1d873a 0x168420e85b6829f 0x11c41b1846e943f 0x182c340852688df))))) (q (q (q (q (w 0x24c010806c88e3 0x44444f40218122 0x404109807e9443 0x151c489407f8206) (w 0x288e2fc85b68427 0x941c880f500d9 0x3d6046809303d6 0x12ca1c8c5190ac9)) (q (w 0x17ec2b944ab8956 0x28962fd85dc8967 0x288a513c3f50b3d 0x1772514c41f0b46) (w 0x33433c4a2b8a5a 0x28be18f8350945b 0x104c24480410689 0x106c3ed4a318822))) (q (q (w 0x28ce28b84d68fb7 0x16da51ac3c90945 0x20442094a378bee 0x10441d883449473) (w 0x28f61f98a3b8826 0x1544604a3f8b42 0x152419884ee9483 0x291605086789487)) (q (w 0x1892523c53b0bc5 0x17c41d0854f0b8e 0x1ec2524c4050be6 0x28c33c49039206) (w 0xbcc4714a4b813e 0x293e19a887a949b 0x1ec2528c4f70b69 0x17dc5284a5387ce)))) (q (q (q (w 0x145c1dd857894ab 0x29662a685ec94af 0xea252dc1e31361 0xe8e2a6832f0746) (w 0xea629687cb14a9 0xd4a52ec6330cc1 0xc7c26d4a5f866a 0x632531c4cd14c3)) (q (w 0x10c0834a658416 0x18641fe4a6784fa 0xb1c4db83068c33 0x109421583fa936f) (w 0x2596161896494d3 0x130a535c11110d5 0x21cc2f74a6d823e 0x29be124858890e7))) (q (q (w 0x29c622c82c91051 0x444539c2e90601 0x29de09084c094eb 0xf7c2624a798836) (w 0x1f40834a7b8bf6 0x29fe11b808a94fb 0xff246ec48911b9 0x98a540c30b061e)) (q (w 0x2a161248a838582 0x131c543c3af020d 0x2a2e0f981629513 0xbfa53ec48d14f9) (w 0xf542634a8d85d2 0x2a461618300951f 0x17ba549c2290609 0xba43df4a9585d2)))))))) (q (q (q (q (q (q (q (w 0x2a661a0840e952f 0x168420c85fd0b65 0x2a762d084129537 0x139254fc52d09c5) (w 0x130a550c84d0656 0xba413b4aa3824a 0x2a5a553c249154b 0x9a42714aa98b7e)) (q (w 0x2aae21d87c884d3 0x35241cc1731071 0x235a21bc5cb086e 0x16542084aad88e6) (w 0xc1a558c58b155f 0x14b44fc4ab3821a 0x2ad62448a9893f3 0x1302437c2c710dd))) (q (q (w 0x159a55bc4670236 0x104255cc22f079a 0xa6c50f4abb87e2 0x2afe1158566957b) (w 0x252560c29b0b71 0x1fba561c3dd00ce 0x15642ba4ac585b2 0x2b260888300958f)) (q (w 0x16e243ac3f110e9 0xb841434acb8526 0x2b3e12a8282959b 0x1382568c25b0505) (w 0x1664545c4e51516 0x2b5617082fe95a7 0xa1a56bc5fb0fdd 0x17dc2da4ad98b4a)))) (q (q (q (w 0x2b76023834495b7 0x1b9a56fc2290341 0x10451c46e78586 0xbfa570c5a5007e) (w 0x98a571c2e10432 0x1302572c281048e 0x10ec2f14ae788e6 0x2bae08580c495d3)) (q (w 0x2b2a576c1f102c5 0x2bbe2d284f7083a 0x2bc60ac825704d9 0x2bce1bf842506b9) (w 0x2bd617682ef0c49 0x7bc57bc02f02c5 0x164c57cc4e309c2 0x17dc29687ef0bba))) (q (q (w 0x13cc102817c95f7 0xb544f74afd89de 0x112c44849ef83a6 0x210452381d295ff) (w 0x352523c2f305e2 0xa9c0e942ad855a 0x7de2f085dd03ee 0x28463d0800d1421)) (q (w 0x402384c70904c5 0xb3c4124b01855a 0xd1c24f48258b7e 0xf9c2258891080a) (w 0x93400f860c9607 0x183613182670492 0x11c2582c41b081d 0x175c1bf84d303c6))))) (q (q (q (q (w 0xf420444718bb2 0x13ca269c0af04f2 0x11ec3da4b07866a 0x2c2e22584a49613) (w 0x2c1a586c1e90361 0x20a2587c133025e 0x2c3c3744b118876 0x21da374c6f30b4a)) (q (w 0x29c0954b0f88b2 0xa0c0c3812b8142 0x2c4e14482550dd2 0x9f258ac2c90601) (w 0x24a58bc18305e6 0xffa58cc3df0252 0x2c64376844d0692 0x8ac11486fb0d36))) (q (q (w 0x10c35b86f309e6 0x864099812b014a 0x4bc0ce804b1302 0xa0c58986d7025a) (w 0x4ae374828b04aa 0x4be098812f1059 0x1b7a099c5f9143d 0xd32095c12b025e)) (q (w 0xa6450f412f86fa 0x1ade1e485668d37 0x22d236bc38b0655 0x1ba614c86df8b42) (w 0x1bb62df847b0bd9 0x175a379c44b0f91 0x107c2dd46fb8a4e 0x168c14885b89303)))) (q (q (q (w 0x267e224899e9627 0x1b6c096813104c9 0x168c46a412b8256 0x4c61498a28825b) (w 0x2b2a36dc4690bc1 0x8cc47848d58b46 0x2b2e1d684c89453 0x2c6e1bf83770ad1)) (q (w 0x234a158c2590561 0x7a41204b1d8586 0x2c86017832a963f 0x27dc2794b2388d6) (w 0x4a41ef84c6964b 0x19961888664964f 0x198a32fc3110cbd 0xc4426746638622))) (q (q (w 0xea62fb83a88623 0x2bca267c5a50fe1 0x11544dc4af38a0e 0x28e62d28a389373) (w 0x260a51fc00f147d 0x12041d149838a0e 0x273e1bb89ce8747 0xdd257dc4f715f5)) (q (w 0x11ec3d8437588aa 0xe8e1df83a29653 0xd72595c1450fd9 0x214a596c43d0892) (w 0x11a45624b2f899a 0xd441d83fc958b 0xd341a883790036 0x133426b84db1296)))))) (q (q (q (q (q (w 0x5341324b318256 0x2cd61f388789667 0x2cde2d182910b69 0x2b6a59cc17304f1) (w 0xe2c2f24b3b89fa 0x1fce14687f2967b 0x138427183891641 0x2cda59fc52d0752)) (q (w 0xa8413a4b4189fa 0x213c27842a1853e 0x13ba427c20103fe 0x2d162668b43866a) (w 0x17922e8c78d0ba1 0x13d25a3c53505ae 0xcdc2a384090072 0xd7432e86170cca))) (q (q (w 0x2d2609585830746 0x5f25a5c58307f5 0x61c0db4b4d806a 0x240554b4f80b2) (w 0x45c06a4b51801e 0x9e25a9c1070212 0xfe213cc0ad04a2 0x54a441c4551106)) (q (w 0xf2c3584b5583ae 0x78c2944b578792 0x2d662c184db09ae 0x127a565cacb0985) (w 0x11a42f14b5b8896 0xf6423384c496bb 0x7f4102856696bf 0x29662bf8a5896c3)))) (q (q (q (w 0x158c2b381dd1305 0x2d9616385d896c7 0x9dc13a80390165 0x2da6023840e96cf) (w 0x4025b5c041081d 0x1f042f74b6d8242 0x11fc24086248f83 0xf540064b6f8256)) (q (w 0xddc2504b7187b6 0x17dc2d94b738946 0x4ac43f4b758b42 0x2406095890090ff) (w 0x1c824cac12b1329 0x4ac41e47218256 0x181e0958606907b 0x20ea003c12b000d))) (q (q (w 0x4ac30b483b8256 0x183e095860e8c2f 0x192a309c12b0c25 0x4ac1d3464b8256) (w 0x191e0958646874f 0x190a305c12b0c15 0x4ac4d546438256 0x27a609589e89357)) (q (w 0x278a312c12b0c49 0x4ac0e049e38256 0x29260958a488383 0x183257ac12b15e9) (w 0x4ac384460d8256 0x4ae09584708e13 0x2c4a238c2c31051 0x27c3b24b7789f6))))) (q (q (q (q (w 0x1640c381b896f3 0x2df627d878896f7 0x2dfe2a685510f31 0x1d925c0c5f71681) (w 0x13ca5c1c09f0146 0x8943124b858672 0x1db40a2870a970f 0x2e2e02f81b09713)) (q (w 0x15da5c6c3cb0d69 0x5a44864b8f8ab6 0x2e4e02f80c49723 0x18ec0be4b958246) (w 0x2e543594b978c8e 0x10645114b998da6 0x11d421e84a09737 0x2e7e02c80c4973b))) (q (q (w 0x5c00680130d29 0x185c1ae4ba18f02 0xc1c17189e29747 0x4ac1304ba58602) (w 0x15f42c282c305ca 0xfcc4f3412b8b06 0x2cf61c48b3c974f 0x24e25d4c5970bb9)) (q (w 0xd142074bab8516 0x2ebe0af84e8975b 0x15342f6839b0ac5 0x2ece18f83fc9763) (w 0x2ed6240832f0809 0xb723f1c0070fc5 0x9825dbc1c30396 0xa244424bb98296)))) (q (q (q (w 0xfec1de883a9777 0x2ef618e8321094a 0x2efe23c84750cc1 0x21725e0c2010aad) (w 0x168c13e82810306 0x1164455485d8522 0xe3c1c284c09157 0x2f0e18e8ba2871f)) (q (w 0x177a5e2c5bf0f7d 0x138a5e3c50f0a2a 0x143c1b284e11642 0x13a43c64bc98a26) (w 0x29447586ce9797 0x2f3e5e387a8979b 0xe425e8c17310a1 0x4f447c4bd38a8e))) (q (q (w 0x144c28781a106aa 0x43e08784a491f3 0x18924fbc9f709e9 0x5cc0cf45218a42) (w 0x2f5e19a834c97ab 0x2f6628785150bb9 0x13825edc4e30f19 0x72457bc4e315ee)) (q (w 0x19525eec5130a1e 0x2d4a5efc0a1014e 0x2d4a5f0c00f008a 0x3525f1c00f0086) (w 0x1ea25f2c0a50142 0x2fa621d8be78bc6 0x1dca5f5c04510a9 0xc7c5e54bed8836))))))) (q (q (q (q (q (q (w 0xc525e5c50f0636 0x1ea25f7c0a3013e 0x122c5824bf185b2 0xacc1618bce97e7) (w 0x2fd63f18408979f 0x1b3a5fbc3e71765 0x8641824bf9814a 0x2ff6174830497f7)) (q (w 0x7343c687df09c5 0x1f7e289850f03a2 0x1b3a5ffc24704d9 0xb0c16087a916ba) (w 0x20442084c018e5a 0x18e40ef86429807 0x18145e28924980b 0x44c357823f0f42))) (q (q (w 0x169c28785150f02 0x286c31249258f2e 0x17141bc81e5143a 0x159c4eb85810afa) (w 0x14142a387bf1286 0xba43cb82190eb2 0x1ea4161872c980f 0x4343678b5d014a)) (q (w 0x1e8411f86af1813 0xc141598925180e 0x143c28a82e9151a 0x14546044c078432) (w 0x2d0a604c2b30a1e 0x151c605c7bf0afa 0x1abc11f87a1181b 0x30241824c0f8f2e)))) (q (q (q (w 0x1ecc5f44c098432 0x1e04492847b0942 0x143c28a82b31812 0x303c17f85a50ee6) (w 0x1d042d287730432 0xa3c13e4be9980e 0x2fa4608c2e11813 0x26625f4cc070e82)) (q (w 0x1b3c16487a907ce 0xacc2878515014a 0x19ac52186449333 0x12542fd845d0f42) (w 0x304e3d487590a0a 0x18944d8854b0d6d 0x1e5c10c87590a0a 0xcc450e834c982b))) (q (q (w 0x304c3c08c15182f 0x17941bf8797099a 0xff41ff83e90876 0x1e5c266850f09ae) (w 0xad415f82c10566 0xc7c609c2c30f52 0x1d0260acbc90f1a 0xbfc1708c0905d2)) (q (w 0x9fa60ac219182a 0x2a343a0828904aa 0x1cb45f4821915c6 0x100c13d427f982a) (w 0x30661448ace95c7 0x1cb43b9899904fd 0xa54493427f982a 0x2fe408581110f02))))) (q (q (q (q (w 0x86417483050e5a 0x249c60c8740924f 0x9fc60a872d17d2 0x43402f86ae84ff) (w 0xba418280a50d9e 0x9fc0d68acf0e82 0x8645f48c150e5a 0x1640508654835b)) (q (w 0x249e16182fe84ff 0x107c3d2499985c2 0x151c35b4acf835a 0x1074527877297d3) (w 0x306e3c08c198f2e 0xe9a60ecbc90f19 0x1e9260fc2b5057e 0x2b3e56781ad1836))) (q (q (w 0x1ea25eccbd90f51 0x17f42fc87a117a6 0x308e02f88c09843 0xb7a612c2c31519) (w 0x1b3a16fc26d014a 0xf9c3d480a511ea 0x17e45948780984f 0xf9c60a872d184e)) (q (w 0x16ec2dc85a10ee6 0x1e943cb8acf0536 0x5cc42d41ad835a 0xc7c270878c959f) (w 0x19a41e8834d0636 0x1014441847f0c92 0x141419a83e7176a 0x16fc3ac85130a1e)))) (q (q (q (w 0x2fb63c08bed0f2e 0x6841a8813d1795 0x13a44a5878c982b 0x309e287813d032a) (w 0xa2c39682c304cd 0x8640cd81730e82 0x252c5ed4c298f2e 0x314614813d032a)) (q (w 0x144c2878c150096 0x20325edc7970432 0x2f6e0948bdb065a 0x1cb4161814304c1) (w 0x9f414589bb0fc6 0x1d042c3858307de 0x102c46b840505c2 0x30563cb87590f66))) (q (q (w 0xb0c1648bf90e59 0x130421d88291853 0x90c1ef8c1508e6 0x7241208715023a) (w 0x2f6c3b98335039a 0x17ec3d48bed0f2e 0x144428783df0ae6 0x204121855d0f02)) (q (w 0x1c540e681c90482 0x26d44164bed835a 0x122c5d34c1582e6 0x2cbe18f8b2e9857) (w 0x1cb45ee8c2d8f1a 0x30be38a879704aa 0xa2c3968b2f1839 0x1c542d28c2f0506)))))) (q (q (q (q (q (w 0x1fa260ec797035a 0x13c3f4c251000e 0x2f5413d882d009a 0x30743a0817305d2) (w 0x1e5c38a87590802 0x68260ec219035a 0xa2c027872d0286 0x9f43a087590fc6)) (q (w 0x1ee44dd874105c2 0x102c60a858307de 0x1dcc23d83350f62 0x1e5c10c8bed183a) (w 0x1e320d6c1ad0e2a 0xcd448143ef929a 0x10ec2258bd88817 0x2f660b9840a9207))) (q (q (w 0x19525f6c11117f1 0x18cc3234bf9813e 0x170422185d4983b 0x2f1c61487a8985f) (w 0x30a610c82ff0566 0x26d60b989b504e9 0x2cd2618ca530ee5 0x30c4239812111de)) (q (w 0x15c42b782410802 0x72412184f70f1a 0x23be3cb81ad039a 0xb8423d87b91091) (w 0xcd441c874104fa 0x1c5447787810f2e 0x1e0441c87410526 0x23be38a879711de)))) (q (q (q (w 0x90c2b78293143d 0x1dcc0d681cd0392 0x1a6c3964c3191de 0x8646188741159e) (w 0x1e342b787150f2e 0x7340e4824309ee 0x23be4778773035a 0x1ea45cd86b70f01)) (q (w 0x1e340d7821917a6 0x13f43d0854709f6 0x16843cb81ad11de 0xba413e87409737) (w 0x2d143c64c3185c2 0x13f43d0854709f6 0x23be3cb81ad11de 0x23be4778b9b0ee5))) (q (q (w 0x1e925cdc2e917f5 0x9b2603c8ef180e 0x4f45ff45918b22 0x2f440cd82b30e5a) (w 0xba410c8a8d105a 0x1e5c603871502e6 0x90c2b78c2897ff 0x7241748bff035e)) (q (w 0xa0a5ffc1ad039a 0xb0c39682550516 0x145428089230f52 0x15bc5ff87410b4a) (w 0x6b40e681c90486 0x23bc10c82ff0566 0x1cb45e782629867 0xb84143824704aa))))) (q (q (q (q (w 0x724121856f1866 0x1d042d281ad039a 0x30044924c3397fe 0x1e94287851504aa) (w 0xbfc14182b311de 0x30cc0d78c31060a 0x1d042d281ad0432 0x36c3e448ef97fe)) (q (w 0xbfc05286cf124b 0x23bc3b98219060a 0x2ffe145827d05c2 0x1314277843b1695) (w 0xcd420284730bd6 0x6b42b8856f0f2e 0x15c6477877307ce 0x1ea42ef80f30bb9))) (q (q (w 0x44458181030d9e 0x15c43c0849308f6 0xbfc18382e10216 0xdac28a856f179e) (w 0x1dcc10c850f06de 0x6b45ff872d11de 0x6bc49f8c0e8ae3 0x15c412282430102)) (q (w 0x1dcc0d681cd0392 0x301c3a0408191de 0x2b8c44e41ad8102 0x6be0b982e9182a) (w 0x2043a081ad0e2a 0x20647787730f2e 0x69e01f81a70319 0x138a0d6c0470825)))) (q (q (q (w 0x144c28781a90346 0x68c27442458102 0x15bc26445718352 0x4f409480f509d2) (w 0x1c54120819b07be 0x24021832b0ae2 0x86428783650392 0x73404081a702d2)) (q (w 0x23bc122818c91df 0x23be04081cd0f1a 0x2040d381a50f99 0x12cc3d441a7839a) (w 0x9042808bdb07be 0x25343b981a70e2a 0x14440e488ef09a2 0x5a43cb850f039a))) (q (q (w 0x1e320d3c5a70102 0x151c47d84b3848a 0x7240d387a10486 0x1e5c0408169039a) (w 0x106c19a8772834f 0x12cc0d3894b11df 0x12ce3cb808102d2 0x10142b785eb1851)) (q (w 0xcac27a83e7184e 0x2420d88ef0ee6 0x90c0c6819f0336 0x7240d384b30e2a) (w 0x5a410c8365039a 0x69e3c087970102 0x2409e832b09cd 0x6a438a818d0336))))))))) (q (q (q (q (q (q (q (q (w 0x144c2878365039a 0x2f2404081690432 0x12cc609878c8967 0x186c089805295c7) (w 0xf0c003830706aa 0x53441d83eb15c6 0xc7c19c84db07fa 0x8643ac85050322)) (q (w 0x252c47d83a1099a 0x1e5c259878d034e 0x216c38a808102d2 0x1e3404081690432) (w 0x68c5e5461b8966 0x2f9a42dc0810352 0x145443b843b0896 0x69c259878d0a1e))) (q (q (w 0x1b3c57f8bf095c7 0xacc183811110b6 0x1cb40d3821915c6 0x17ac250485b8c36) (w 0x82414f83a7165a 0x5045f68307060a 0x1cb442d87150336 0x8643ac85050c36)) (q (w 0x69c4a588fb0742 0x5a43cb84b30f1a 0x113443b41a78102 0x106436787810967) (w 0x27432a83f50152 0x168c58982550b3e 0xdbc0e68515031e 0x1f7c0d387a50a26)))) (q (q (q (w 0x1e92054c0810352 0x6940d481a71302 0x1e9410c8c210102 0x2040d487df034e) (w 0x2fb45fd461b8f2e 0x1d04174861b0f02 0x2a604080a9030e 0x242c2d5841d144d)) (q (w 0x3c12e8b9b0216 0x73428a826f031e 0x1e94289836f03a2 0x2a404081a5034e) (w 0x91612283ee8153 0x2040d4841d1625 0x69c3d280a90e82 0x2a412287728153))) (q (q (w 0x2a604081690f2e 0x240c1f38bcb07f1 0x107c20e87810ee6 0x69c3d280a90b76) (w 0x2040d181a50352 0x1e5c27b8c2c8153 0x90c38a81a70f4a 0x68e05481cd0392)) (q (w 0x17f43c08c191481 0x90c149818d0482 0x734054818b0392 0x16d40d387a50102) (w 0x62c2d181a30526 0x1e9404081cd0152 0x1a6c1fa41a3834e 0x144c28a82550b3e))))) (q (q (q (q (w 0x68c396818b0b46 0x63400781a70f4a 0xdbc04081cd0152 0x6942b788b4834b) (w 0xa3412a859f07ea 0xdbc28a81a30e5a 0x3c0e482430a26 0x2a40c585a3031a)) (q (w 0x69c3d28081039a 0x2a65e887968103 0xa6c14c87150e5a 0x68e149874105d2) (w 0x175a0d2c14509b1 0x2ca43cb41a78b7e 0x90e3b981a987ce 0x68c2dd841f1835))) (q (q (w 0x90e36f8242848b 0xfbe12285f90f02 0x1cb41158acf0f19 0xa643a0871517ba) (w 0x1e841f782930536 0xfbe12287970bee 0x21821fac47b1469 0x1c54396856f82e6)) (q (w 0xa4c14d82990e82 0x1d02121c7970486 0x1e842d187971552 0x91412187810bfa) (w 0x268a2d5c3ef0f52 0x233c396861b8586 0x17f43d0841f0b56 0xfbc3d482430f02)))) (q (q (q (w 0x2b045ee4245848a 0x16ac46782450f1a 0x90e1218781083e 0x300a122c13d04cd) (w 0x11ec24f43ef95ba 0x2d1236fc3c90b57 0x287c3b947a58a8e 0x13ec3c687970f4a)) (q (w 0x1f7e12184fd0f42 0x23ec0b48c311789 0x44c5c986ae90b7 0xcb44c648b58216) (w 0x1e342518473081e 0xfd43b983c909f6 0x17e43c085af116a 0x1e5c27e87a10fbe))) (q (q (w 0x1ea21fac2430e2a 0x1e842a383f510b6 0x13ec27e87970f1a 0x25321fac2430e2a) (w 0xcd444947df82e6 0x13dc3c687970ee6 0x14442bc83bb0486 0x287c040850f0f42)) (q (w 0x17f40d4878090b7 0x2f820d4c7a110b6 0x16741a288ff05ea 0x7342398411081e) (w 0x22d61b7836b03a2 0x290451f891f0ca9 0x16bc08581130d5e 0x216c2fe87810486)))))) (q (q (q (q (q (w 0x240e0d487730f42 0x22d42fb88a10f51 0x17f43c081a90ee6 0x1e8442d85a90b5e) (w 0x1e5a0d4c9030486 0x6a41fa822b17d2 0x147428d86248487 0x216e21d8b348b53)) (q (w 0x195245ac2b305fd 0x1abc520818d15a2 0x1d0408f891f127a 0x6440e683351212) (w 0x23cc0d449038f2e 0x288c3d485bf0f2e 0x24261218781083e 0x2aa43a083ef1609))) (q (q (w 0x6a41b5890908e6 0x107c51187a90f2e 0x1dca1f7c2430f02 0x6a411583ef1206) (w 0x90c3c0841f07ea 0x1dcc0b989348487 0x90c2d185a10e82 0xfd40d487970a8e)) (q (w 0x90e02283448353 0x6a21f7c40f020e 0x8ac17f41a38346 0xfd621f849e8353) (w 0x135a481c44b10ed 0x27aa0a7c4db029e 0x24d618f89098886 0xcd41f6847f0809)))) (q (q (q (w 0x2b3e3058680944f 0xc1a41ec83d09e5 0xca426d4ae393c6 0xb944eb4147828e) (w 0x145416c8b5c9607 0xb043674b458a1e 0x157e2af89589737 0x2f2632381710c1d)) (q (w 0x17525e5c22b0ad1 0x18925e7c5c1084a 0x2d745cd4bdb889e 0x10ec15985e49737) (w 0x2f9e0ec862497bb 0x2fc6163822705fd 0x158a1e0c3c10945 0x12925fdc56703ba))) (q (q (w 0x8843124bff8892 0x144c28784e69803 0x17541bb8562980f 0xb943254c0f8a3e) (w 0x151c27a4c1385d6 0x12a446581069833 0x17ec512857907be 0x1dcc19a8c190f42)) (q (w 0x9f42d281690f2e 0x1454170811f050a 0x204287836b0a22 0x243c3df44a98516) (w 0x12a460687969833 0x308608683009837 0x2f1c1ef82b30d5e 0x2f1e3d085fb0af2))))) (q (q (q (q (w 0x20428785111836 0x12a62548b450d9e 0x47c053890b0ca9 0x16942cf828307e6) (w 0x145425487730836 0x12a612a828b0a26 0x144e182892505fd 0x2f7c06a806f01fd)) (q (w 0x47c1b781d10142 0x1b3c289822f0d5e 0x74417a87a9168a 0x12a43a082e9039a) (w 0x143c2888bc70f52 0xba45a286cf0102 0x144e3d484a90e82 0x122c2078beb1759))) (q (q (w 0x106c0e6836b023e 0x1ea425485130ee6 0x9f45f18bde8953 0x144e145836f03a2) (w 0x10c08080a501a9 0x7440e6818d001e 0x2f34254492586de 0x247c13f8924968b)) (q (w 0xa0c08f848b0f9a 0x2d143b9841b0b4a 0x220a13fc28b04aa 0x2f94081488387ce) (w 0x7340e882f506de 0x235c239811f039b 0x9fe254827f0e82 0x31448f8b6b0ca9)))) (q (q (q (w 0x1f2416e8ae88953 0x74428a81c9013e 0x207c3c649258a1e 0xb43678c070582) (w 0x2ba632a80a30056 0xa3c38a872d124a 0xd4c19a8796968b 0xeec1ef86af00a2)) (q (w 0x143c28885fb0af2 0x2cbc3cb4bc78102 0xd941958c070f1a 0x3ac5ae4bcd8e2a) (w 0x240b18bcc97cb 0x1cb43d481c9168a 0x2d16147878104fe 0xbfc5cdc2b31735))) (q (q (w 0x5a449f87be979b 0x24fe5a184f50afa 0x23be3cb854711de 0x23bc48f89250ca9) (w 0x13b4598492584fe 0x2ed418f8b43129a 0x1e341f38797099a 0x2f1c2ba871509f2)) (q (w 0x143c28285110bf6 0x2cc63d480810eb2 0x1c54114893d0f2d 0x31402a80590d5e) (w 0x1ea45a2892511de 0x23be3c08b310f42 0x208a492c5c70f7d 0x2cc628785151736))))))) (q (q (q (q (q (q (w 0x1e0413f872d0f52 0x1e0408f88ef0e82 0x2d1620d8c2a91df 0x2c125cdcae90e29) (w 0x744170848b17c2 0x2e6c5e68bc786de 0xa3c38a822b168a 0x9fc396850f0a2a)) (q (w 0x195404e87da968b 0x276062891f15c2 0x169420d811f168a 0x14447c8500968b) (w 0x23e60d187150452 0x2762d2841b0139 0x49425d82dd0bc9 0x1abc47c828f013a))) (q (q (w 0x15d42bc83bb07be 0x7245a287a10bf6 0x20428781d10a22 0x2cc4396409d84fe) (w 0x1dcc04e874104fe 0x2763c087a911de 0x17b42a6844306b9 0xbac1728b6f074e)) (q (w 0x16fc3ac850505fe 0x17bc1728b6e8393 0x72411085610bda 0xdfc3ac850510de) (w 0x7262df85d71052 0xbfc0d0813f1825 0x1c82288c22900a2 0x2b8a2bac267027e)))) (q (q (q (w 0x18bc28881151392 0x110c5da835d0cba 0x1d6428283e711ea 0x16fc2eb882906fe) (w 0x9fc396809d0586 0x2c1a288c7150f02 0x4ac604879702d2 0x4ae28282e105d6)) (q (w 0x454042808314bd 0xc0417f82010aae 0x18bc347812b0bde 0x110c5da835d0cba) (w 0x1d6428283e711ea 0x16fc2eb882906fe 0x9fc39682c30392 0x20e2888781013a))) (q (q (w 0x1abc38a822905fd 0x17fc1ef828f178e 0x130c26084a90caa 0x494051848b174e) (w 0x1dcc20d88ab0d9e 0x20a421d85cf0106 0x1e0413f872d0586 0x1d02041c09d0346)) (q (w 0x27416180831046 0x20e3c0827f0e5a 0x13d2042c3a106b9 0x4ae13e809d82d2) (w 0x7263dc87b10f2d 0x124c289827f85c2 0x10041b7836b092a 0x1aba254c08308f6))))) (q (q (q (q (w 0xe845b98305170e 0x814424810b023a 0x1ee42f98975039a 0x12a43a082e9113a) (w 0x124c3ac85051386 0x10041b7836b092a 0xc1a0e6c08308f6 0x20c28784a117ba)) (q (w 0x29241e389948953 0x25d417f854f057e 0x1d6428287b90be6 0x2642288c08308f6) (w 0x3341f0865500b6 0x44c36786af00de 0xdac1b284a90222 0x41c04184950102))) (q (q (w 0x15345ed44a98206 0x1bb4414843f10e2 0x12a43d485bf0586 0x181428882e105d6) (w 0x1d64282855d0456 0xdbc1b584950926 0x270c0e6872d0802 0x1c54041847b0346)) (q (w 0x3340378ae88347 0x44408986cf0d5e 0x10fe38a872d0106 0xafc254c98b0c49) (w 0x144604187590a0a 0x17141f687b110fd 0x144418382230c4a 0x10fc2518b73077a)))) (q (q (q (w 0xb8417581070206 0x125424987590a0a 0x270c200836f06d6 0x1c540d1808308f6) (w 0x7220d1c1cd0e5a 0x68e0d1808308f6 0x1b3c35782290e95 0x7260858117023a)) (q (w 0x73439687150346 0xdae2be84f08347 0x1e5a1f6c54711e6 0x9fc60481690816) (w 0x98213fc08308f6 0x190c00382bf0292 0x814276817f0c72 0x2bc3dc85f31092))) (q (q (w 0x1f0c43082e9015a 0x270c3ac85050492 0x1d020a4c08308f6 0x68c0c8814904fe) (w 0xd4a0a4c1cd0e5a 0x44425241a380a2 0x9fe2258878839b 0x10fe101820909e1)) (q (w 0xb840418bed0601 0x1dcc2d2828b050a 0x91c4ed45118292 0x2b92289c2610336) (w 0x5d45c246ed851e 0x1e5c13187210b0a 0x1cb43ac8505027e 0x1d2e17587150a22)))))) (q (q (q (q (q (w 0x88c4e38b730951 0x984289858105f6 0x14144e182eb0e96 0x5243b985a50eb2) (w 0x1444396808305c2 0x1dcc2d286ed0e2a 0xb84288872d0292 0x301c1e189308953)) (q (w 0x17cc4ba855113d2 0x1e5c04187590a0a 0x4f40a281990f1a 0x86c111889b04c2) (w 0x144439684a905fe 0x91c26745138e2a 0x27c05182630caa 0x20c18081110d9e))) (q (q (w 0x144c14781490ee6 0x12a6288872d0952 0x982288c1731139 0x92417f88510326) (w 0x294411872c8a27 0x20c18081110d9e 0x12a43a086ed85d2 0x2fb444f86ce8953)) (q (w 0x1d2e3968083014a 0x51418f86a510a5 0x17cc4ba89008d4b 0x127c17c83c30f2e) (w 0x14542f1843b0942 0x20c15987590a1e 0xb0c3d482b5057e 0x2192254c74b0952)))) (q (q (q (w 0x133c0d8850f848e 0x164040828f030e 0x191c5b08528899f 0x135c30783bd0d0a) (w 0x11242c183eb1076 0xc7c43b8b3307fa 0x1fb409e8c070f1a 0x1d04174824910a2)) (q (w 0x1954018832b099e 0x14141b280a3013e 0xafc0a487730eb2 0xb0436782c3056a) (w 0xc841ff43658106 0x1a160f285688a2b 0x1d2e43c831f0fad 0xc42268bbd07fd))) (q (q (w 0x2945ef8bed0d9e 0x20c3ac85050e5a 0x33405186548f03 0x11cc17081c90206) (w 0x167420b41c98952 0x2f8c5f0865595b2 0x1694239836f03a2 0x72425481490ee6)) (q (w 0x28c5fc41c985c2 0xdbe0898a9283a3 0x1bc08080e90115 0x11cc04081d100aa) (w 0xdbc35781170952 0x20c38a87810392 0x105c1f283fa8103 0x2a0c2c388628393))))) (q (q (q (q (w 0x1d0417480a88953 0x1e0425486cf0102 0x742040c0830e2a 0x2040a48773099e) (w 0x1d041b286ec8153 0x204052872d0152 0xffc0188bbc8103 0x20c3ac850517be)) (q (w 0x204367844d0222 0x12a439640a98106 0x20c04086cf0152 0x20e22286488103) (w 0x2a61d2839b0acd 0x52618382c51825 0xfe20e8c2c911c9 0x16221b2c325138a))) (q (q (w 0xe8448944cf8852 0x1944336845c8a0b 0xd6e1ad845c8d5f 0x304c2408bc113ad) (w 0x1bb622189e08d9f 0x175a38ac9cf0949 0xa8c12945258a4a 0x6840fe81808547)) (q (w 0xb844ac472d833a 0x1d6601e819c8e83 0x94a3b9c66b08b9 0x17b23c0c153037e) (w 0x2b123c6c5e30b7a 0x170c37d47978bf6 0x191431286810df7 0x170c2eb47a18886)))) (q (q (q (w 0x67c0de81808b87 0x54e3968b5502a6 0x1dca275c4eb0b11 0x1e7a3b9c6450f42) (w 0xae437d47a98ac6 0x171c27685ee8df7 0x18e431a81528f87 0x6723ebc0070c26)) (q (w 0x214e0b98bd516aa 0x23be0ce8b55033d 0x23e6283850d1151 0x99a0a4c1490609) (w 0x1892498c1450582 0xc3448989c10742 0x16fc441835c9323 0x99a441c47f0902))) (q (q (w 0x2124cac2bf0296 0x304c2f885f30852 0x8244c840858c26 0x14924c8c9130f66) (w 0x18ec0a94525858e 0x271632286610c62 0x9c62c4827111dd 0x198c318864102a5)) (q (w 0x10a44e243118622 0x1f5c04c83110b12 0x18d421482708623 0x185c309835d0cc6) (w 0xd2419a8311015a 0xdec54083e7065e 0x10143da83210076 0xae43b9427187ce)))))))) (q (q (q (q (q (q (q (w 0x170a188c4430c4a 0x1bec32144298572 0x1cb431c85c38cce 0x88c11583110676) (w 0x7c0d0819d03fa 0x2e8a333c37b003a 0xff237dc321065e 0x2fdc1f383fb04e2)) (q (w 0x1dce115897e84e3 0x212138c9c104e1 0x250440c40858c2e 0x20449d47d787da) (w 0x16f44e582809277 0xa2c3a349418b16 0x1434285858892ff 0x101401d87e2938b))) (q (q (w 0xafc13349cb9502 0xbdc44d49db827e 0x7c13282670342 0x276c1bd8085003a) (w 0x17141ae408587fa 0x29262f985f10742 0x297e10d82f7074e 0x17cc2e283a10d5d)) (q (w 0x6040cf4ac58be2 0x191c31d8349066a 0x2a0c52f8ac505d6 0x1bec176880e8303) (w 0x1fb40a2813f0f7a 0x101401d8249015a 0xfec1fe837b0f6a 0x604131480f87ce)))) (q (q (q (w 0x270c4ed8085049a 0x101401d8a81101e 0xdec4e085cf0f6a 0x297e1f383fb07fa) (w 0xfec52f80030109 0xf9c202803b1502 0x297e13889c10f6a 0x203e3f68143101d)) (q (w 0x272e3da83e71395 0x1ef2571c54f0be5 0x139a3dec249027e 0x5143de4ae98a76) (w 0xec4e181808f7b 0xff41bd87b5080a 0x98c4e083e707f6 0x110c15e89908303))) (q (q (w 0x272c12682630302 0x10145408143027e 0xf9c1fd83fd06f6 0x99412680848303) (w 0x2a044e08181010b 0xfec3da84050076 0x244c3d3418187ce 0x203c0c049918a12)) (q (w 0x2a041388a5f1322 0x264603780488303 0x297e2e3829f0be1 0x67c60982050be5) (w 0x19743128349135a 0x297c224843d1382 0x272c1268263065e 0x10145408143027e))))) (q (q (q (q (w 0x2141f383fb07fa 0xec4e08a8107f6 0x203c3da83e7080a 0x6044e08a8104e2) (w 0x19ac1978644810b 0x19920c0c37b08ba 0x9c619783350cba 0x14aa197c6650b11)) (q (w 0x110c330480f86fe 0xd5c1ad49cb88aa 0xd6e0a187ec86af 0x258252fc24b13c5) (w 0x17ec122c2b3048a 0x1fba583c52d15ae 0xd4a122c52d048a 0xcdc37d4b318066))) (q (q (w 0x19bc1ab46fb863a 0x26c4160868708f2 0x276c13384dd0a52 0xf9c1fd86c314d2) (w 0xdc3ac4b45828a 0xe4019819c8eb3 0xbfa3acc7590812 0x11741608a8314be)) (q (w 0x19743288c130cda 0x1e7c58387a68cdb 0xdec336877f0f16 0xff44ed843b0636) (w 0x11ec54083e707f6 0x2d14042848108fe 0x19b252fc0851502 0xdec4c18569092e)))) (q (q (q (w 0xfec1fe8a6913b6 0x19b611580a90ee6 0x2bb258dcb1b0d5d 0x109458d4027804e) (w 0xf9c3364aed8152 0x19b652f80851502 0x99a52fc04d06a5 0x185a165c13f0596)) (q (w 0x9941948af3049a 0x5141fd83fd0d86 0x9341cf8bf495e7 0xff41328af30652) (w 0x1d640a28a8107ce 0xf9c3368af3828a 0x2b4303466d810a 0x11740c0866b0812))) (q (q (w 0x2b404d466b86f6 0xd6c15d80d90f7a 0x92413184d3138a 0x3663f683e707f6) (w 0x29a406c847b0cd5 0x27141ad83fb07fa 0x2a041f3824909a6 0x149a06cc66d010a)) (q (w 0x86c340835d0152 0x276c39086070c2e 0x98c12682670286 0x1344f189fc89a7) (w 0x182a335c65d0c4a 0x149c0cf86810436 0x102455f80330072 0x19ac1cf839b074a)))))) (q (q (q (q (q (w 0x160412585d709a6 0xb0c4ed82631342 0x240427a44d38b9e 0x1984312865f02de) (w 0x29a422a84d28cd7 0x134e1f38a8107f6 0x115410d822b0f41 0x1e8660982fe8cdb)) (q (w 0x1154212865d0cda 0x36426980848cdb 0x2141f38af301b3 0x134c59580d889a7) (w 0x24ac1a4815281b3 0x54e30b80990812 0x187c05887c30811 0x197431f872d0c92))) (q (q (w 0x94c151819d1502 0x54c001801f003a 0x19741ae86350c7e 0xff41bd8a691502) (w 0x1cb2129c3e707f6 0x188c00f801d082a 0x13bc04c80b10fc6 0x94c1cf83a50812)) (q (w 0xf9c1fe85851502 0xa8e31a878084a7 0x19741cf839b14bd 0x1400087590546) (w 0xff4534837b04a6 0x21454083e707f6 0x24ec2ee400581b2 0x2b5c29685fb05ae)))) (q (q (q (w 0x1e7a129c28b0dee 0x1dfc12982a38ee6 0xf9c1fd843b089a 0x1e9c39f80a50d9a) (w 0x1406c872b0f16 0x172c09a8856800b 0x17942ee8961176e 0x94e04087270c7a)) (q (w 0xacc35582291565 0xa2c08f897114f6 0xd2639d878f0ef6 0x28ac4b081351275) (w 0x105618d852d168e 0x284408385c9148d 0x1bf41ed806f07aa 0x37418344d38102))) (q (q (w 0x1ac408680510112 0x13141dd84d3128a 0x1054053811f0cfe 0x2802044c43b0516) (w 0x13140b083d907a6 0x28ac08f89610b92 0x10ec04487430a5a 0x1052044c0810636)) (q (w 0x22439c87830516 0xc6c21d82530692 0x17ec397408981ae 0x10dc52340dd8e4a) (w 0x204037810716da 0x526086814882c3 0x19fc0b089450d62 0x1d0c3c7811f014e))))) (q (q (q (q (w 0x94e06b85fb0dfa 0x2220a4c2290291 0x1abc1ae8617012e 0x275a044ca8106f6) (w 0x88c4f184ed1826 0x1cb40d0819d0812 0xc00f801d0162 0x290434a43498c7e)) (q (w 0x1084354828b014e 0x22406e82530e72 0x36423984010b4e 0x25c35781490876) (w 0x192430f83490c2e 0x12041ae83e70cba 0x2261bd8a81010a 0x94e2f38547065d))) (q (q (w 0xd2c4c181e30341 0x8ac1298abf0aca 0x2332197c9c50cba 0x41c04982f105e6) (w 0x4402a806f011a 0x47c1ef80a70cfa 0x1d1c3c386b50f5a 0x25c19780890e66)) (q (w 0x187c0a483490c2e 0x1974324835d0d5e 0x3642398a810902 0x2145348005138a) (w 0xf9c1fd83fd06f6 0x2cc420440898102 0x10220a4c39f0736 0xcdc02688ef0072)))) (q (q (q (w 0x40a4865d0c6a 0x29a41bd80890293 0xf9c4e283fb07fa 0x1406c80851502) (w 0x1d0a002c08508f6 0xc12044c7390bf6 0xd26546832f81b6 0x261220ac5e90b11)) (q (w 0x1b3c4f14437815a 0x740d082230456 0xd743478617003e 0x26bc24081490cba) (w 0x134e17481af086e 0x10561288415086d 0x10542f4c3210c2d 0x67220ac3e70cca))) (q (q (w 0x9e430b801f003a 0xdec53484d2833b 0x2a041f383fb07fa 0x188e55f87ac89a7) (w 0xd3231ac53b02c5 0x134c00246658736 0x74a002c08501b2 0x2042b541d38102)) (q (w 0xb5604082d489a7 0x1fea2b5c081107d 0x20442046cf8102 0x36040800c8e5b) (w 0x5a009c0810025 0x2040fb40178102 0x1d6604089ee83ef 0x21723b9c08116e1))))))) (q (q (q (q (q (q (w 0x5cc20a40818102 0x3434b419d833a 0x19740a4819c882b 0x2a0406c83e71106) (w 0x1154042848108fe 0x2c42e1861e833b 0x197e32f85888b87 0x14408a47818c8e)) (q (w 0x88c11585c2822b 0x199c0d084090436 0x1bcc001801f003a 0x11541fe814911d6) (w 0x21406c8a6907f6 0x19aa2e1c3e71502 0x682333c2b9058e 0x88c0f18307022a))) (q (q (w 0x9c4333866d0bae 0x190431781530b12 0x12042df88830c6e 0x2a0406c81490b86) (w 0x1bcc0428a6907fa 0xf9c1fd845511d6 0x1cac05286cc810b 0x23ac06c8085022b)) (q (w 0x526173864a810b 0xf9c1fd819d07f9 0x3644758115010a 0xff418f8191000a) (w 0x5c346400587ce 0x258c1fe4085801a 0xbfa08ac3e701b3 0x5c33e4153865e)))) (q (q (q (w 0x5c0098692833b 0xe7c3324271801a 0x10560098414865f 0x14c427145c3802e) (w 0x13a2317c4f902ae 0x14c627c81570a62 0x1996195805d0375 0x199e00680170cf1)) (q (w 0x1ec335cb01020d 0x135626a81508cdb 0x6723dec58104c1 0x192a0cec00d0026) (w 0x1aea3e1c2b5057e 0x1ef42ec47fb8592 0x13e429684e88f7b 0x2bc19b8408907f))) (q (q (w 0x210653586be866f 0x24aa42bc53b0bbd 0x47c363485d815e 0x47434c48cd822e) (w 0x45c35d48ef822e 0x258e039808a9277 0x25c604f80a30d29 0x261611a823b03a5)) (q (w 0x74a4d7c1591775 0x1224e2c2f305e2 0xf3a4f7c18500f2 0x7bc2f243cf8226) (w 0xf9c37d83fc93fb 0xafc5dc4a01888a 0x291e160860c9423 0x212333c0130ccd))))) (q (q (q (q (w 0x152c2b340858026 0xb9c110830494bf 0x10dc101817e94f7 0xb84083427984f2) (w 0x61402c81b095e7 0x2cc6102817e9637 0x2d161f3892b0e21 0x1c5c34f82531571)) (q (w 0xc7c3878ad702c2 0x2c44a380990e5a 0x47c23986d90e0a 0x2b42f440b18062) (w 0x1c6c30f8b450162 0xc432e864906ba 0x19e421d845708b2 0x29c3e483fd0d76))) (q (q (w 0x1c1c1f380a50142 0x11ec386848108fe 0x89c57640b1800a 0xc9c2ab83f91402) (w 0x1c32186911106 0x5fc31c86410c92 0x13b4102824f007a 0x10243e0827704f6)) (q (w 0x11ec383816187ce 0xba421b848108fe 0xc841fe45e9800a 0x1a461908bc28c83) (w 0x28061f3888387fa 0x14240847f0e0e 0xba421b85e9015e 0x2c600280b10fee)))) (q (q (q (w 0x1924003832707f9 0x13b4102817f0c72 0x17cc44e85c50742 0x1417487e1015a) (w 0x1ed41f384050076 0x101419a8710864f 0x2c600283e70162 0xff42f4c30b0d21)) (q (w 0x11ec002816095db 0x10dc540848108fe 0x154c188416185d2 0xddc1a64311978a) (w 0x2d162a785ee86ef 0xc425a3c9c51811 0x1b2c2f781d5063e 0x6432682e1138a))) (q (q (w 0x16fc47586bf0d72 0xff41bd8a81052a 0x26ba188c7c907ce 0x1e2437a879d0e5a) (w 0x6c40f489c496ab 0x26bc02c864d030e 0x1c043c9867d02b2 0x5544e24b6d852a)) (q (w 0x19ec396864d1776 0x29c05082950de2 0x151c1708c0a96e3 0x1cb409b86fd1812) (w 0x2dc40ac89af107e 0x2840538b6d16aa 0x6c25aac295162e 0x5f25b6c72d041a)))))) (q (q (q (q (q (w 0x15f427a87bf05d6 0x1cf419a8afd0a8e 0x564018883f0e86 0x2d5444087470d1a) (w 0x29c0508005063e 0x5f61f383fd0636 0xdec32e863f0622 0x28405387c907fa)) (q (w 0x11fc23d83e7014a 0x2bf654080b10902 0x2bc17484371401 0x2a0457e816182c2) (w 0x18e2500c47f0902 0x2d540be86bf0106 0x2840528bb50622 0x1f241bd831b014e))) (q (q (w 0xc341f383fd063e 0x1afa041c3e7080a 0x20c45986f316aa 0x2941fe831b063e) (w 0x20e05883e71402 0x20a058c4cd06c9 0x2804202830d064e 0x14c43b4408387ce)) (q (w 0x193417089c50bde 0x1af4051809f0d2e 0x5f636e85bf08b2 0x3745a489bb0e51) (w 0xcc1a983bb098a 0x20c392871f0d22 0x102418f831d0642 0x145c2b8431187ce)))) (q (q (q (w 0x86411c8565168e 0x2ae41dd86a1012a 0x20fc397825316c6 0x1a5c02e80250056) (w 0x102418880970132 0x1abc06b8b510ec2 0x1f2421d817d0e66 0x21f418e831f0cba)) (q (w 0x1c7c1f387f7023e 0x1c7436e80050e06 0x1c94240847f08e6 0x201418d808308f6) (w 0x943b08404804b 0x582012c08307ce 0x94193847f0902 0x982012c0830e3e))) (q (q (w 0x2f0417f408383c6 0xf4c26241618bde 0x78c0a8417d8bf6 0x94e16182670bae) (w 0xc464e2885903a5 0x9400285bf04a5 0xf42129c31f0642 0x4342f583530aca)) (q (w 0x102406f82ff0066 0x32c0f181d703c2 0x92c0a886910df6 0xb045418267049a) (w 0x11ec012800507ce 0x194431486490cd2 0x11fc1bd835d0c6e 0xc7c190830b0902))))) (q (q (q (q (w 0x18dc23d82530d5e 0x120423f837b06ba 0x4aa06fc8050616 0x26a417f412b85c2) (w 0x94e06f87c883c3 0x99c0f1801f09a9 0x15921b2c2c30bae 0x18cc1b243d18a9e)) (q (w 0xe841fe85bf1396 0xf9c54084051226 0x9400283e707f6 0x9343c0436584a6) (w 0x171430687e3057e 0xf9c562818105d6 0x270c01d837b0616 0x60619a831f0642))) (q (q (w 0x60401d830b148d 0x94c3da83e7080a 0x5441324181804a 0x1f8c31b82bf049a) (w 0x140c08b2d0c1a 0x1ed401d830b004a 0x10145da831f0642 0x20141b2825307ce)) (q (w 0x965cf868c800b 0x542002c0050f91 0x606132826303be 0x94e4288b310be5) (w 0x1454080df064d 0x1e52002c3e707f6 0x1428585091686 0x37e53886d2800b)))) (q (w 0x128a193c7b10f35 0xdec35743658226 0x554586859089ab 0x16461358b6c8ae3) (w 0x61c14185711389 0x2843b280590c9a 0x1437f8255014e 0xae3))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,991319),(3,1769950938648330244),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,515044718053547161499015979150),(18,534845714274362590836489748534),(19,98967322140813),(63,8191282198221545406598),(64,9187334333253415149730),(65,490925348289396781),(66,981897982156128310),(68,9482765964655509372982),(78,91816603738182),(84,62128782958640),(88,56631627497549),(108,138553766936658),(110,9482765963555997745204),(111,136349911851128),(120,547232368000732618430704918670),(122,8154397717272777048200),(135,436899746758762513),(138,138553766936663),(149,6789226038336976109631),(150,140754200363191),(151,59928753053766),(152,139104932864183),(153,1139547610023649464),(163,55531914207237),(164,14905446627756328017964),(167,88255311515560969450618884),(168,10773348923201055662084),(169,51131451834397),(176,110621214004751793209720892),(177,810742502202318980),(178,1026915284316102788),(179,1026919682631049348),(190,76473450434700800018735264),(191,10847144907794660253702),(192,10773348928149529100292),(197,100067236446375),(198,95668787273862),(199,100067236438150),(206,1135026966690889852),(209,43985163067409),(210,486445391383273513),(211,8389492796),(212,62126568210473),(214,9076770979996205637767),(215,56630687752233),(224,307041168527758110209454997532),(228,1108007568553853020),(230,53332488618013),(232,8389607453),(233,102266259734690),(240,67074370535471),(251,77380587633858430155210914),(265,68727060881502),(289,13826056335),(290,77380587593330983257538613),(297,727939574176470913959059587078),(302,837769598330101906),(308,71335183677961894706487477),(312,119860593524838),(316,88859811269309687924940806),(318,104465954168998),(319,68726255525970),(322,1107989974287311029),(336,33539064520742),(337,16107003945),(342,981889732597473426),(344,9224227824150620070045),(357,29140078370845),(360,53332421115933),(362,1139514621251829917),(367,76169189653278907144962212),(385,508940846780121105),(388,80273342496835),(392,67102135280663800927486109),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(403,1116958684594495570),(405,13691822212),(407,6375989316),(411,47834259185671),(415,12027736550504854511622),(417,14362984647),(418,13826056326),(420,418868853897297949),(427,12839492374438441771036),(429,30240126869509),(430,15053020595190753755202),(432,923326993851793540),(434,53332622835729),(435,932334193106534532),(437,67627347927078),(438,986377388634980484),(439,53330475032593),(440,119860593524899),(442,8389271629),(443,51132458647620),(455,8744770122914773704864),(456,563012083211083824),(457,1067447680156934276),(465,7584014415),(467,1842030525603495980),(468,9335174030110769250488),(473,16040648878),(480,1010193228122421062065237540896),(487,62128917299217),(488,62129655119919),(502,62129319952422),(503,8191327264457878913184),(506,563003286044237904),(517,56631157776422),(519,122060287959238),(522,8043708269822869651508),(532,8389492795),(538,1008928926440472731),(539,47832917008403),(543,56631426015279),(544,14966276158),(567,138553499295900),(568,8389361717),(596,6509994013),(597,9335178524913900683425),(600,9076811512392852226209),(601,6778789917),(615,441403896880578610),(617,636377351706831180215142916232),(618,2515281263158786803703399991230492),(620,59380540940324),(622,55531578957860),(629,4501505510174120886311),(642,68725785616455),(647,12013838389),(648,463922442826866729),(649,279256165937225769),(650,753669),(656,20771479616327491572077834781940203566),(658,68727664844845),(659,13429734148748914294828),(660,13429788193594314162220),(661,13429788191944442740780),(664,1085493417432424617),(672,633901773785977887723682726069),(673,1135039063399170220),(683,13503521126143398363182),(685,16040706222),(687,563012083143811134),(693,76171182117838041390874820),(695,56628540252201),(696,9150413823508835803223),(698,32038969460250520578236422),(711,7933050312383834423430),(712,5131922579947413826378472088682632),(724,2292182188181463838263381710028846),(725,53332488675408),(737,981897982156111924),(742,138555311210682),(744,1026940575633997924),(756,3911115110478472429574),(762,495452590168391742),(771,1751936540138848260),(772,1134992876326625362),(773,1751958533056086060),(775,1787965337157812228),(776,6174449700),(777,1823994134176776196),(778,3318039),(779,1842008532686258180),(780,7248584772),(781,68727060865077),(782,3350793),(784,3252503),(785,9298239945237286486057),(786,262470492037476332793191841836),(787,3350807),(789,3318043),(790,3350811),(791,1085493419445690537),(793,3252517),(794,76473302878739515617616004),(795,3350821),(797,3252519),(798,8744567407048492089396),(800,671749),(801,1769972931565568044),(802,14352044320389790793794),(803,1783483730447679532),(804,14499618272979467206722),(805,1819512527466643500),(806,855785096552456327),(808,14794766178158820032578),(809,463926291654434857),(810,74357129229051205573337254),(812,3252551),(814,14942340130748496445506),(815,14647264289761727758386),(816,14610298737421724516418),(817,224307217989731),(818,70125224696540859104305316),(819,981897982156013608),(821,8191336241417208086670),(822,67103426701361150826791047),(823,3318109),(826,80273342496875),(828,756685010740740136),(829,1026900988382969956),(830,1134987379439861884),(831,1080944183911415920),(833,963850593599782998),(834,508950742452011053),(838,819735405523927094),(840,32039854985039649364393990),(841,80273342496870),(842,1008886589873487968),(843,810728206269186100),(845,140754200223925),(846,657604719426961424),(850,6778429481),(855,2515281263158786803703400460992540),(859,62129789739056),(865,59380406329385),(871,105015844151461),(875,15906414724),(877,9445872513899069669533),(879,62128917282903),(881,454900949786730532),(883,563005483322351657),(884,136904768676021),(886,8389353532),(889,8389402711),(892,138548934582325),(900,262463237818372264577114095620),(906,454916894853013536),(912,262463237818372264577114382342),(918,1139514621721690274),(922,1117012568181407864),(928,12818817134),(933,6778748964),(935,77380144857964065217847501),(937,77380587633869427754893516),(939,1080968925809049744),(940,76473265944715673285705885),(941,1026919682966593668),(942,68727060865041),(944,98961885552692),(946,1116972980930379896),(948,131953475838004),(953,1013429776952729733),(966,9335115471767988977758),(971,9335137994716411764893),(976,1819512527600877612),(978,62129320009815),(980,1080924390957080656),(984,56631157776466),(985,8389378110),(986,6308945942),(987,2271899778577775274351287710793772),(988,6308913214),(989,56631157776406),(990,563000534983155748),(991,67077793439806),(992,60477300727830),(993,1819512527668027438),(994,1013432525396541492),(995,34088551882774),(996,753751),(997,1153060609405583580),(998,123709555146888),(999,60480052568134),(1000,6308945990),(1001,12950091770787864870978),(1002,101712879058984),(1003,828762944334258270),(1004,9335137996365948010692),(1005,135255031472338),(1006,7305734904839054360711),(1007,463926292795285545),(1008,8188051511),(1010,104464141992078),(1011,833251701023899676),(1012,25994340339658275512434692),(1013,122056328036494),(1014,3691421732),(1015,9445872508951536042172),(1016,9076626847213796270215),(1017,1153058408301519029),(1018,62126567981073),(1019,101708449873960),(1020,833251696594714652),(1021,756690507694317608),(1022,101712006660136),(1023,101716167950390),(1024,9445872508950931939516),(1025,9445872508949925167261),(1026,712772),(1027,9445854497302006636713),(1028,1044936279962443912),(1029,1153060607593250925),(1030,123709555400902),(1031,13429788191944442880044),(1032,116010826260646),(1033,77380587521269540660576461),(1034,1107986675685179443),(1035,557107),(1036,62129319952446),(1037,968375087236792486),(1038,118209849352246),(1039,55529364168745),(1040,563012082607030332),(1041,4026982453),(1042,68725986730013),(1043,62126568054816),(1044,8389361724),(1045,136901613240372),(1046,3691397158),(1047,454896551270432809),(1048,59380406648900),(1049,5570527285),(1050,13540387581146570522690),(1051,2271904730338006202848682145497134),(1052,463924093772029993),(1053,32039596730626465721270276),(1054,17614360274996717775038350706438455300),(1056,6715317466501063868470),(1057,130299711848496),(1058,563003286044147789),(1059,32989040255012),(1060,53332153090118),(1061,139102919516317),(1062,9335097462319832735908),(1063,463901001477644326),(1064,34088551882790),(1065,722988116472113698553806782468),(1066,999899184512630926),(1067,9445872513899338105005),(1069,14831886423),(1070,463918595878346759),(1071,8389492828),(1072,3691421734),(1073,6510231581),(1074,11073396786),(1075,8389042226),(1076,8855464076159572877366),(1077,62128917282848),(1078,508960088904769543),(1079,68727664943149),(1080,563017031214342189),(1081,4612235519708495314993),(1082,135254628827351),(1083,827484),(1084,6778749010),(1085,6510272582),(1086,125356405727284),(1087,36876370046356342671261740),(1088,125356539945014),(1089,32039855003058995676200966),(1090,846777897297813668),(1091,12818792558),(1092,8117414171977224265868),(1093,8449455563656272453805),(1094,53332488224785),(1095,8254881845),(1096,68725651308604),(1097,6778650694),(1098,4563836964),(1099,7584096285),(1100,9335097462319832473764),(1101,6308741171),(1102,51681207705638),(1103,53332622442525),(1104,68725987065888),(1105,122602056810528),(1106,13221199954),(1107,819740900598718518),(1108,68727664902197),(1109,68723503702045),(1110,1107989974287310899),(1111,72845455256526777146785932),(1112,594278926303732229409510375560),(1113,6510272541),(1114,12684083248),(1115,936835043887792261),(1116,122056327979150),(1117,855771900667912334),(1118,62126433837088),(1119,932354537024651406),(1120,118759605018760),(1121,563017031214735452),(1122,963870384003465302),(1123,68725987065885),(1124,32988100558865),(1125,113260906021007),(1126,10805313564),(1127,1121531562716496053),(1128,130300517253180),(1129,8389402684),(1130,136904768684215),(1131,8389378103),(1132,68725987008567),(1133,1121531562716569781),(1134,68010194893611054185111712),(1135,98966516506685),(1136,68726255403037),(1137,136901949841586),(1138,68727664508957),(1139,68727664451613),(1140,63777626210742465494925444),(1141,8389320733),(1142,633901773859715317825550090421),(1143,10804756496),(1144,7674638264415596716168),(1145,67077793439838),(1146,8389279773),(1147,827428),(1148,8389484597),(1149,60480052568102),(1150,8389099549),(1151,9076694401758298259591),(1152,33551491928950896100589612),(1153,8389435489),(1154,77380144799411771899838671),(1155,495452588557656105),(1156,8389353540),(1157,972878685790273671),(1158,62129320009766),(1159,67627347927110),(1160,50583038468167),(1161,8389509214),(1162,125356405874740),(1163,9445746394417134698656),(1164,77380144799408473029337248),(1165,77379554463061318959366301),(1166,563017031214735420),(1167,118759605141637),(1168,62126970707985),(1169,9445872513900143747260),(1170,62129319690299),(1171,68723637919792),(1172,14362132563),(1173,56630687973398),(1174,1116992221779787858),(1175,1022420481855627428),(1176,55528894308381),(1177,43985028849681),(1178,8389435483),(1179,999903582626250897),(1180,1107986675685302447),(1181,92369781587996),(1182,62129319575569),(1183,55617339719571157677695046),(1184,1130504673822130270),(1185,62129655570480),(1186,131951059410985),(1187,999900284628361376),(1188,72846082459336082153635976),(1189,56631627399206),(1190,56631627538470),(1191,62129319895078),(1192,4361173682034490242070852326752391),(1193,118209849516195),(1194,9445746396616224669791),(1195,8560320698772593418404),(1196,8389509182),(1197,1135007172124975158),(1198,138548934918205),(1199,1130533264211607716),(1200,77380587570812985120686244),(1201,6494042131851214160008),(1202,563012082606710825),(1203,6308716599),(1204,7047444454062500708488),(1205,846777897163571333),(1206,62128917086216),(1207,4563894325),(1208,123155839500384),(1209,508963389520142377),(1210,6510305342),(1211,1139540462862303411),(1212,508967237811044429),(1213,1130538760897487046),(1214,495452590638030889),(1215,1135008823070654518),(1216,1153058409375604920),(1217,307042076661112988414421516332),(1218,1085469776657326242),(1219,6510305348),(1220,1117015317564457080),(1221,6510305312),(1222,62129320009798),(1223,34155881006742070077235208),(1224,891803995416363143),(1225,3691388975),(1226,6778429485),(1227,1810514),(1228,105011749494832),(1229,130299712094288),(1230,53199119357155448965890183),(1231,62128917159968),(1232,16912310332),(1233,68727060865084),(1234,8389484636),(1235,8389361723),(1236,8187682863),(1237,3911164657771558780932),(1238,6308634671),(1239,1031427681043259561),(1240,307042983687519092713074475052),(1241,307042983687532610109160570929),(1242,463909248687333417),(1243,68725651120160),(1244,8389435469),(1245,56631425687559),(1246,56631426277455),(1247,59380540940356),(1248,876638),(1249,770107),(1250,105015642783906),(1251,67076719501344),(1252,8389091360),(1253,14610384314611744227394),(1254,118761685827679),(1255,6778658893),(1256,118761684983879),(1257,67076719501374),(1258,7181475908),(1259,7382483003),(1260,8892262985418631422092),(1261,3557138473),(1262,2271899778577775274351287710793789),(1263,15053047628335000698926),(1264,68725651497020),(1265,1819512527466668073),(1266,981902380337037398),(1267,999917878962176183),(1268,262471701406026817888745537580),(1269,6174761028),(1270,9335169515514481582200),(1271,891808944829300871),(1272,56631627382820),(1273,9335183041156771053688),(1274,14160724036),(1275,8191327264451435749414),(1276,9445872508951535780027),(1277,13221019656),(1278,9445872506202152607909),(1279,563003286043754525),(1281,68727664812061),(1282,14942340134597927993410),(1283,14610298741271156064322),(1284,53332622442513),(1285,103366442524835),(1286,1135007168165814326),(1287,563012082607030340),(1288,55528894382125),(1289,68722698330144),(1290,52292129844532700460974216),(1291,8892267488468502978700),(1292,53331616104480),(1293,56628540227631),(1294,56631426162767),(1295,140754200223928),(1296,6510329885),(1297,9335174032859279851704),(1298,9335178533710866424028),(1299,6912958551),(1300,7674633757517434462344),(1301,9445872513900143747292),(1302,6198813159129051332648),(1303,6778568712),(1304,9076811512942943682697),(1305,130298906689604),(1306,62128917299232),(1307,9335174032860353593528),(1308,7969961822626411634854),(1309,1108004270019068038),(1310,1108004270018551942),(1311,136903694934163),(1312,118759605018759),(1313,62129319985231),(1314,815243900524462120),(1316,123314344733815953424924734),(1317,92369513922600),(1318,136901480038575),(1319,6913007703),(1320,9445854497302611009720),(1321,6912983127),(1322,9335174032860353700024),(1323,9445818464103182475345),(1324,62128715882575),(1325,307042983687519092713074475045),(1326,10810269458237556883522),(1327,508963388110798895),(1328,6778798116),(1329,6913040420),(1330,97318054715526),(1331,8191210153823593300103),(1332,778331),(1333,62128917282845),(1334,1153045214564942040),(1335,549493036112338997),(1336,1024029),(1337,4026982432),(1338,53330340929565),(1339,8302034753247350751377),(1340,8302034753247283642513),(1341,62126098341920),(1342,1013423728363954336),(1343,72844237712862870622011528),(1344,67),(1345,3557179421),(1346,3691421725),(1347,999914030134444192),(1348,77379554490087314904563872),(1349,70126147164355531113824388),(1350,4026982448),(1351,77379554490087314904318097),(1352,68723637919776),(1353,34087612186641),(1354,8188182583),(1355,67077793439799),(1356,999917878962151559),(1357,1121528813937500375),(1358,1121515068901179590),(1359,9335137996365948010660),(1360,9335097462319832400004),(1361,9445746397716005191837),(1362,3691397142),(1363,3691421718),(1364,68727060881463),(1365,1810519),(1366,14966300727),(1367,1130538761300148439),(1368,138003609223383),(1369,32988570296337),(1370,1013428677844263047),(1371,8302034751047790600349),(1372,7584202769),(1373,1108007568822436055),(1374,140754200223913),(1375,62129789599785),(1376,1121531562716496041),(1377,72845344589573134576918664),(1379,77380144848956864486310063),(1380,53330475188253),(1381,9445746396616225054880),(1382,1107986125593821247),(1383,1643872141999194156),(1384,1107986675685179539),(1385,70126147096801536703266948),(1386,12818284592),(1387,9335137994716412084412),(1388,968378385771675814),(1389,9335174032860353724600),(1390,13826056359),(1391,22542404427784),(1392,7969961814929762754695),(1393,62128715710511),(1394,9076653869361650958389),(1395,8302025743848535490655),(1396,9335083949869669654692),(1397,118759604944929),(1398,3911115112678099664902),(1399,1121528813736091831),(1400,8449455565305607004329),(1401,122056529264703),(1402,262470492037476332793527459884),(1403,71335183677961894102401192),(1404,71335183677961894706446504),(1405,76473745654667421699965096),(1407,68725986852924),(1408,67103426629303556788863118),(1409,901179),(1410,123709958054086),(1411,76473450452716847795568693),(1412,6510272534),(1413,68725986951200),(1415,8389435421),(1416,14832083004),(1417,1121523865061089449),(1418,68723637747741),(1419,101167352111273),(1420,8892344050210917433480),(1421,6789194548878142374023),(1422,8389402677),(1423,851277648030400656),(1424,13691822245),(1425,1139532214981402781),(1426,8191327264450965946406),(1427,9445818456959444779153),(1428,56631359103058),(1429,55529028624425),(1430,15053020599040051101762),(1431,56631627259945),(1433,55528894382085),(1434,6778749015),(1435,1153058409375260841),(1436,463901001544704022),(1437,9335174032860353331369),(1438,1153060606586691772),(1439,76473745654669071571763384),(1440,1153058409979240617),(1441,60480052543575),(1442,67077793103919),(1445,811100),(1446,10846928735012546469897),(1447,8560118013149324804231),(1448,12080873607),(1449,8191336257911895769230),(1451,131951059804241),(1452,110016824881920224040419396),(1453,68725987065936),(1454,9335178530961348853917),(1455,77380144799411770892746909),(1456,62127776063527),(1457,2515298598550835422096582739853378),(1458,68727664771117),(1459,10256777048639016419346),(1460,999917878961823879),(1461,999917878961578119),(1463,262472003526792244406432153644),(1465,53332622811168),(1466,9335174030110970544343),(1467,1121522215793647785),(1468,1116979028244332664),(1469,8560118013149794607239),(1470,1121524411662123108),(1471,16107036751),(1472,1139547611097129129),(1473,136349979033720),(1476,8412679160296561352741),(1477,6789194545579406164113),(1478,1134986279256858705),(1479,72846488539933675269521582),(1480,91816805064805),(1481,972878685924491409),(1482,972878685924466833),(1483,262460819745340580137078677510),(1484,74961370638302099580092432),(1486,53332421566496),(1487,972878685924491399),(1488,1008926177124515936),(1490,14905446626106859135008),(1491,999917878961954963),(1492,1153060608667254963),(1493,135252212621487),(1494,999917878962143366),(1495,8707908163811694452869),(1496,67077793480783),(1497,827474),(1499,103915929854108),(1503,119687567288493311217205314),(1506,68727060881470),(1508,17613609726801645310645872814238875652),(1509,62129655382057),(1511,68726725271643),(1512,463904850171043881),(1513,563012082741321776),(1514,463901001410486280),(1515,56630687957060),(1516,463922444504588329),(1522,9335178530961348599963),(1523,2150158270771006118243477641109550),(1524,62129319977008),(1525,8191250685120124027015),(1527,109412279885958),(1528,68727060545581),(1529,15101255878),(1531,827479),(1533,62129789599789),(1534,3691380768),(1535,53331683287072),(1536,2292174755704676234238832587186220),(1537,74357129233564150646890662),(1538,10884056418588134064165),(1540,104465886945446),(1542,62129319895102),(1543,563017031214809165),(1544,100616656699455),(1545,222108462866476),(1546,56629546901545),(1547,56631426146372),(1548,508967237945180222),(1550,1319612968828518444),(1551,1842030525804879918),(1552,34088887230481),(1553,118759605215377),(1554,68723168157744),(1559,8389492827)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c45d081310339 0xdb41b083671166 0x61c05380a10032 0x168c12a8283026e) (w 0x1b6a2b8c0a50ae2 0xbcc0fb460d8bf2 0x1c9420f85b88cd3 0x1d8448a887b09f6)) (q (w 0x15c400287310b46 0x1b6e22583fa8ae3 0x1cc237dc1571131 0x142b882910512) (w 0x1e0623087348ae3 0x5f23f1c1131119 0x19b43b2417d891a 0x21e241fc0a1014e))) (q (q (w 0xf9c4964859889a 0x15c4ce488d800a 0x26762fd8a2a925b 0x138a487c547121d) (w 0xc0a500c52d09f2 0x14ec0e94303821a 0x2b1645986d2948f 0x27bc2c888bf0685)) (q (w 0x1646396818500f2 0x6c445fc20d020d 0x12bc0e9818500f2 0x12be2f185e10a76) (w 0x1194253883f0e69 0x9b42cb84af08be 0x1643e6859115e2 0x1bfc08f80a70eca)))) (q (q (q (w 0x129e0ac80a50142 0x1e12257c89903a5 0x1b4c20084a71166 0x22343d78005014a) (w 0x129e0028bf70f22 0x1cb4578892f095d 0x12be0db81bb0416 0x642c8c0590f99)) (q (w 0x107c53880a1014e 0x22362fe85ba907f 0x164433e49ef89fa 0x1e72578c0a1014e) (w 0x20fc5784afd8f4a 0x20fe253841f014a 0x1b1a578c4730f61 0x2941f3827f11c2))) (q (q (w 0x16433e427f907e 0x216436a48e180ba 0x20fc13f8787014a 0x29c4364427f87ce) (w 0x139436b84e2907f 0x20fc27d88db0b1a 0xf9c47a86c690b3 0xf9c05388590db6)) (q (w 0x1b6e253827f014a 0x29436d8159107d 0x163426946db84fe 0x13ec20f88db0b76) (w 0x20fc4318786907f 0x28447080a50daa 0xf9c13f86db0f26 0x107c511427f894e))))) (q (q (q (q (w 0x1df43d287828db7 0x216621d8878907f 0x2c361f3888107f9 0x2c6c1198ab90d55) (w 0x1e3c3968b7d0a8e 0x27bc36d85410b76 0x2cc637885f9083e 0x2cc43bd8b290f11)) (q (w 0x2fdc05080a70cf6 0x22cc3be4b3187ce 0x1e6422686de968f 0x1b2a5a4c6cb0efa) (w 0x1b7c3c74b47968e 0x1b2236fcb3b089a 0x1b6c3bd86df014a 0x1b7e424877a8db7))) (q (q (w 0x17e420f89ef0a81 0x1e2419a826b0dbe 0xf9c5988bf70db6 0x12ba135c27f094e) (w 0xcaa257c1591012 0xc645504541909a 0x284257805d00b2 0x129c13584fb02b2)) (q (w 0x17dc2dd426b84fe 0xb436b427f89fa 0x1634253c4e509c6 0x1b6e11c892c8daf) (w 0x152e2a5817909e1 0x5a28fc51f0a41 0x1cba290c46108ce 0x107c4f787291552)))) (q (q (q (w 0x202446c87249013 0x1cc439985710e3a 0x1c9a2b8c00504d6 0x9fc27d872f131a) (w 0x1d84394841f0b76 0x9ac39885710bf2 0x44c350427f800a 0x20263b0887a8ae3)) (q (w 0x9ac13f887b8e4a 0x9ac0c887d484d7 0xcac2b5426b800a 0xcec240840484ff) (w 0x1e0c20f85b68677 0x27ba2b5cb410b46 0x1ce43a1892d883e 0x1b5c403456b8ad6))) (q (q (w 0x1e02403c4fb02b2 0x148420a478188ce 0x11942e1441588c2 0x120446b452188be) (w 0x145fb87909543 0x78617581e09663 0x28c04f8b9f0cfd 0x125447388cd0da2)) (q (w 0x9ac161891d083e 0xa6c2fe88e78b7e 0x31404f88e096ab 0x1eb25b6c125083e) (w 0x2cc45aa85fd15fa 0x1f3402c867a95fb 0x1b2420f80a3013e 0x1e4c14d8b5594e2)))))) (q (q (q (q (q (w 0x271257ecb3115fa 0x1d943268b4f02ae 0x1b4c37f809f0146 0x2bf42ff84f911d6) (w 0x6d2598c0050f5e 0x2cc20dac15712ae 0x8ec1884957851e 0x9244334b31846a)) (q (w 0x9ac5b8c74510cf 0x143d78957000a 0x13ec20f8b1292af 0x2064e280809627) (w 0x49404f80a30049 0xa6c43388eb0d7e 0x25ba012c26b083e 0x2c4c0124b85803e))) (q (q (w 0x1b52012c95715fa 0x23545b68747150a 0x13ec135829b083e 0x9657e8957004a) (w 0x18024abc31f15fd 0xb0c4ab4afd804a 0x2c745fb877a92af 0xc5257fc02504d6)) (q (w 0xd9435a48ff91fe 0x2bfc08a4365971a 0x25c45988b7a822b 0x10143778473022e) (w 0xf9c47583350d8e 0x180c3be84fb0522 0x2c740128afd022a 0x219c135411584d6)))) (q (q (q (w 0x45608a80250e72 0x6dc57ec20b031d 0x2c7408a4aff8376 0x293c3ce411584d6) (w 0x4540128b138f0e 0x11542218624804b 0x2cc65678526822b 0x1e445b6ca630f35)) (q (w 0x6e40d884f9027a 0x19340c382f1130a 0x28c37f809f0eca 0x1645bc4b87851e) (w 0x1e6a5bcc0a3170e 0x1d9432682e10f7e 0x1eac14780a3013e 0x16fc47586d316f2))) (q (q (w 0x1ebc5b880050f5e 0x1322475c00504d6 0x2d044754b7187b2 0xa6c4964b41804a) (w 0x2cda5bcc8eb125b 0x239c5aa4b8789f6 0x23ac5c38b790522 0x2aa45be4b55804a)) (q (w 0x13ec473878f0e76 0x9414d841f0b76 0x239e5bc8b5511d6 0x107c2dd84fb01b1) (w 0x941f388e70536 0x2c7441f48e791d6 0x1dea41fcb4104d6 0x2e1c135883f163a))))) (q (q (q (q (w 0x96473802511d6 0x16d241fc8670e71 0x2c7441f48eb89f6 0x9601288e704d6) (w 0x9441fc8e71625 0x239e27e8798804b 0x2c4e09a81370365 0x2e64504c1131411)) (q (w 0x2d0623d80051166 0x15f40b48c110f7d 0x151c19a8b4309ea 0x2d563d5879b1687) (w 0xc9a5bcc0050bf6 0x1e1423d8b9987ce 0x2de60028b791737 0x1a4423f85c511e5))) (q (q (w 0x24ac05780ad07fa 0x1b4a5d1c3e70676 0x2e8c3cd4bb59506 0x942fd87ab0ec6) (w 0x2d043c24bb9800a 0x2de43a28bb90842 0x2d062008005004a 0x1fd25bcc5930df5)) (q (w 0x13541fd47f58226 0x173c1f38bb987fa 0x2eee23f8481004a 0x1c31c82e904a5) (w 0x35c5dd832684a7 0x2ed4002876307ce 0x9ac5a087ff0492 0x18ec13c4bb5800a)))) (q (q (q (w 0xc74348892b177e 0x6441f38337100a 0x11d423c80050ec6 0x2bc056888284f3) (w 0x11e423a82790c77 0x9e600283e70ec6 0xc8430386310301 0x2bc056880508eb)) (q (w 0x2ed45fb82790f6a 0x1ffc12481910ec6 0x9e613580051682 0x11e611c823303a5) (w 0xbe41d38b9d0781 0x30740a843c1857e 0x1a46495879a8c0f 0x1a420a4c2e30291))) (q (q (w 0x27ca348c00507ce 0x2d540be899d07b2 0x265c0028791098a 0x1d1408f847307ce) (w 0x11d41fe47ff800a 0x1ffc12480af015a 0x9ac0c883e70d22 0x945fb82790ec6)) (q (w 0x2e6213cc0050f0a 0x2e6423d8279000a 0x16f43f04279800a 0x1a46465828688eb) (w 0x17dc3c18b430ef9 0x1ffe13c80250bf2 0x2a9a441c43b07f1 0x12043a683e70c76))))))) (q (q (q (q (q (q (w 0x1ffc39c826b08fe 0x18ee13c80250bf2 0x17e41f387b10ef9 0x18ee01282790c76) (w 0x27ce3da87ff88f6 0x1e625a0c9010be9 0x79c5a74b5594a6 0x16406285af16f6)) (q (w 0x45c051809f0d26 0xa4437a80810d96 0x1ffc1f387b104f2 0x1cf2040c63b1166) (w 0x18ec1f380811652 0x94e19082528103 0x6441f38b29100a 0x2bc54087ff0c76))) (q (q (w 0x9ac04089f3015a 0x16ec20f877c8103 0x4c43be463b8536 0x107c26347ff8e7a) (w 0x2e76117893c93e7 0x2cdc39e4bb58d52 0x2bb259bca5311ce 0x2a9c5ddc0af015a)) (q (w 0x9ac1f3848108fe 0x294c473863a977b 0x9e414d856b177a 0x11ec59b456b8102) (w 0x239e2b582790102 0xa6c475858d1401 0x1fb409e87990f12 0x9ac4738bf7149e)))) (q (q (q (w 0x15ac01282790102 0x16ec27d8b0c8ad7 0xa6c5a18739083e 0x20413c80250ffe) (w 0x2ecc3c440258ad6 0x20413c873d170e 0x961f380251652 0x1ec45fb8b7d0c75)) (q (w 0x20413c83e7177a 0x2b41294081804a 0x2ca45848805015e 0x6441f3808108f6) (w 0x960128a8104d6 0x5fa040c4fb0b65 0x11241fd417f980a 0x15ae1e5893284a7))) (q (q (w 0x1d0a31dc4f70f11 0x1c92473c73b09ee 0x1c9a424c3e71092 0xb2c39048eb966a) (w 0x2c365d9878a9403 0x74a59bc1ef02c5 0x2bc203407980f2 0x2d0e2a78624880f)) (q (w 0x18d6270863509c9 0x2a22122c43b0489 0x14d40e94a89891a 0x23c611b88f096fb) (w 0x1b2a158c2b103a5 0x248a306c77d0c1a 0x14b42c5858d15f2 0x138a57cc4f70bee))))) (q (q (q (q (w 0x178a0f3caf703ce 0x294a57bc5c908c6 0xb944804b8788e6 0x18ea5dec5f10bda) (w 0xf9c21d88791652 0x238a5dfc5f7025a 0x165c3d886f5138a 0xf9c29a8bbf0bc2)) (q (w 0x1e225dfc5f708f6 0x10ec3d883e710f2 0x11ec1f38bbf0bca 0x207c3c44bbf8bee) (w 0x11ec5df87b10566 0x21ee24a887b07ce 0x1b0c28b88590bc9 0x1e22361c5f707ce))) (q (q (w 0x1b0e361873b1072 0xacc40f88230e75 0x1b0e43d89150d86 0x21665fb81310ef5) (w 0x1e2243dc8cd0991 0x2fdc39d82e917a2 0x1c9242cc6c310b2 0x1f7c3944bbf8262)) (q (w 0x21643938bbf0e3a 0x2cf459046c38d86 0x248c2c984e109c6 0x1f7e27b852d0bee) (w 0x44c356807314fd 0xb5407b847b0942 0xf9c37a88630d96 0x132c27940f78876)))) (q (q (q (w 0x21660b988a509c2 0x30c0608b2901ed 0x13dc2da85b307ce 0x4b207bc7df0bee) (w 0x2162096c5f709ee 0x107c3be8739066a 0x10ec1f380f7025a 0x13dc2d9852d15f6)) (q (w 0x41a07bc5f715f2 0x9bc415412d938a 0x3de07b86c290b3 0x1f42b983ad0201) (w 0x118c16a86670ab2 0x218c35d80f308d6 0x16cc060841f0e1a 0x2bec57c87df14aa))) (q (q (w 0x2fdc387852d09ee 0xf9c2fb80f70db2 0x1fba07bcb9b00fb 0x2fdc3c883e7132e) (w 0xc6c58345738bf6 0x1e4423483e707fa 0x1f439880f717ee 0x258418d896e8d87)) (q (w 0x28ac2e582dd03de 0x2fdc3c8852d1556 0x1cc42b982b30bf6 0x1f603e80f70d86) (w 0x3de2d182930b6d 0x25020f7c2930189 0x184c3e145738b2e 0x1f7e2e58a468d87)))))) (q (q (q (q (q (w 0x178c29d89c50561 0x14e423585dc8563 0xcf619e8404914b 0xcf619e84070ffd) (w 0x2a0423d82eb0781 0x151c39e43c1856a 0x25860b588609283 0x2f424cbc7b10f11)) (q (w 0x92c3124a4785c2 0x2aae1c2875294ff 0xb542f087df0bc9 0x1340ba819e8fbf) (w 0x2c1e54286ca82eb 0x2aac2ee4b218ffe 0x177428b8bca9557 0x2d5623d8b54967b))) (q (q (w 0x2b45cdc3210c25 0x2c2440284070f86 0x165c526873d1046 0x1bd43ef81fb167a) (w 0xf24594843b0f2a 0x265c5408b550f92 0x20161f38bb308f6 0x22cc4028b290d95)) (q (w 0xaa4471480587ce 0x178429d82dd138a 0xb843df42a98bba 0xaa42cb85bd11c6) (w 0x1f245dc843b01ae 0x2e8c240847f0e72 0x1dfc3bd877d0f62 0x20143c1874d0dde)))) (q (q (q (w 0xaa61f38bb30b9e 0xb540e9853f0bc9 0x4d42a0863485bb 0xcac31a45418016) (w 0x14ec4fe88988c6b 0x120423f8bb8900b 0x1e2c3a8899713fb 0x265e1f38bb30b9e)) (q (w 0x1d5430682b30ae9 0x1f7c0fd84750f2a 0xcf43d886f50ffe 0x107c09284c308e6) (w 0xf9c06b8469132e 0x11cc536433d892a 0x1f2421d8b210f62 0xaa424a833d083e))) (q (q (w 0x2ca43cc42a987ce 0x1c1219ec3e70f06 0x2ca43868ba30262 0x1c1c38983e70e22) (w 0xcf2154c2a90e2e 0x1ada19ec2a90bf2 0x19743d044758456 0x153432e87c313b6)) (q (w 0x10f423a85090a9e 0x8ac54087c90892 0x74c12c88e28aeb 0x260c2b2460d938a) (w 0x4744a3860d03aa 0x115c55f83cd0d52 0x1ce43e48bb90526 0x2e8c239848108fe))))) (q (q (q (q (w 0x1dfc3be85470f62 0x2ecc2ba874d0dde 0x8ac2fc85cf07ce 0x1f0a19ec2a9067a) (w 0x2ca438845758442 0xaa42fc833d0e1a 0x11943e242a987ce 0x107c2fc84c913e6)) (q (w 0x241c38e433d823e 0x1da439487610262 0xaa438188090e4a 0xf9c4fe42a980fa) (w 0xbe425047a18b9e 0x10f45a185f29013 0x11ec3e483c10892 0xf0615a82bf0746))) (q (q (w 0xc9c1e082c10f41 0x1cc43b187a307ce 0xc9e03e82a90f56 0x304a1e0c04d033d) (w 0xc7432e81a913b6 0x1e6c3d8847f07fa 0x1e8c1f383a3064e 0x1eac38c87310ec6)) (q (w 0x1d9203ec07d0552 0xa3c326432780aa 0x1f261478b4e8f43 0x20ea483c28f16f5) (w 0x1694601430f861e 0x19b6007866c9077 0x147a185c30b09a9 0x141c2d444d58a0e)))) (q (q (q (w 0x16a627b8b3e8a3f 0x275a427c179109d 0xc3452442ed85da 0x21fe4e0887e861b) (w 0x22aa36dc1190db5 0xda433642cf859e 0xc364e0830c8cdb 0x1292158c2d50561)) (q (w 0x22ae3648111089a 0x16a652a858d0b51 0x25524cbca210d7d 0x8a40cf49558216) (w 0x2ecc1f386de93fb 0xf9c0528b47066a 0x2d22524c5a90dbf 0x222a584c3e71652))) (q (q (w 0x238c52689c50e5a 0x1b7c0528b090dde 0x97c4158a4904aa 0x11ec05289968dbf) (w 0x4c436fc6df0e72 0x28433683669117 0x130c22f8465010a 0x1ec4239811f014e)) (q (w 0x1b8420f80a50e7a 0xf9c36f85f91116 0x222e14c8a488dbf 0x265e3c188390f31) (w 0x20e641c80a51691 0x1df44a7c173129d 0x1b7c44589971072 0x29044fe86aa9073)))))))) (q (q (q (q (q (q (q (w 0x29c02580a10cf6 0x2fdc31d81730f9a 0x17e414c841f0b76 0x16a2355c6df1072) (w 0x16ea355c6ab0532 0x17e414c841f09fe 0x19fa445c6ab1072 0x25140538a410142)) (q (w 0x23b41598a8d0456 0x1aac4458299083e 0x1aae36f88390bf2 0x20e63558a4f0e21) (w 0x29c34f80551489 0xacc17f822f0f9a 0x1c3c2d488ed0e2e 0x17e414c841f17ee))) (q (q (w 0x1b7c17488390e1a 0x2df2154c2a90d56 0xb542f085e50b96 0x1b7e58680248d57) (w 0x1d0a41cc78b0049 0x13ec36f488b8b52 0x2ca43ca46df87ce 0x9439f81310efe)) (q (w 0x29bc39548ed87ce 0xf9c012850d0a16 0x2602476c2a911da 0x2f42dc49818536) (w 0xa5c25781590dae 0xa5c5fb8838852f 0xa5e15488ed0dbe 0xaa62c58597050d)))) (q (q (q (w 0xa5c3d1827900f9 0x1f40528ac480fb 0x12be14b8785052e 0xc4236fc1e50ac9) (w 0x2e6241cc9c5126e 0x271453348ed852e 0x1d945b6879102ba 0x9b44b5813d0142)) (q (w 0x11cc08f89470e5a 0x954257828b11da 0xa5c03e86ff0e8a 0x9e613c8718926f) (w 0xff41fd84450bd1 0x217419d8409015a 0x1e5c369879b066a 0x1e8c1f38bf70f22))) (q (q (w 0x1eac257893700fa 0xf9c5dd407d852e 0x9ec0b88aec8813 0x23b423f8409086e) (w 0x24dc17487a307ce 0x9e414b807d0746 0x40a03ec2970f46 0x250423a417181a2)) (q (w 0xf9c3d8873c84f3 0x102645f8854852f 0x131421bc3bb157d 0xdac3df44af88e6) (w 0x23b612c8478917f 0x24de1138221074d 0x1f2447c2f9111d 0x166c140407d800a))))) (q (q (q (q (w 0xad413149418b1a 0x99c0a68708932f 0x4dc141414d932a 0xb8445647098272) (w 0xc042ba8304915b 0xbac5a245759826 0x27f603a8106932b 0x1d408383ad0125)) (q (w 0x292610681d2948b 0x7da533c2271825 0x5320fbc5930276 0xb14325414d8f86) (w 0x299c1834ac5856e 0x93404d4a678602 0x299c0de87c29613 0x15c4c841bd8aea))) (q (q (w 0x15d6125826280af 0xafc13381d7060d 0x2c3615f882294cf 0x98c50085811329) (w 0x2ca6037808c9643 0x20ba4efc3a713bd 0x63413e482f8492 0x3fc21a8106967b)) (q (w 0x15e221ac073148a 0x1cf2522c53503d2 0x2be42d94b3f8b46 0x261456381d295f3) (w 0x14b42c985cb0df6 0x164c13446fb89f2 0x28ac1d487ef15f6 0x24aa134c4f70a5a)))) (q (q (q (w 0x8fc0dc43a98b0e 0x1ec413987b8958f 0x82139c40b0f76 0x2e92205c1c3046e) (w 0x114425247bb958a 0x86c18244518786 0x1eee3dd82e715f7 0x2bea56fc05115bd)) (q (w 0xaac07f4afb85d6 0x2d0e11b81d28557 0xb8417482870e71 0x23cc2bf87b0968f) (w 0x282e50586dc8f63 0xc1c18082270291 0x13c191896c8293 0x102e039840a8647))) (q (q (w 0xc1a5a4c3bd0945 0x155a5a7c2c50446 0x1ee42abc5ed0412 0x140c2744b558afe) (w 0x68418d8517027a 0x8b402889330ad2 0x10d611b8434845b 0x19740a48a7b1589)) (q (w 0x24ce30285e48293 0x4d409b8b8b0d39 0x29ee00a800b0022 0x1ea628385090f51) (w 0x13d25b6c99b09c1 0xe042704b7b865a 0x13ba5bec3e1070a 0x17bc2f9857d0806)))))) (q (q (q (q (q (w 0x100e2a382e90f82 0x250a3e0c24b132d 0x20e11382bf0106 0x265e17282b70601) (w 0x1ec25c5c2eb05fd 0x182c3274b9988f6 0xb9431242318462 0x8ac4c7896c8c9f)) (q (w 0x44c34c498f8792 0xba43824ba38222 0x9ce23d8272974b 0x1ea63cf83c90f51) (w 0x1caa5ddc44b0bb1 0x1434283828b1152 0x1cac3a08284977f 0x2efc2d2850911f2))) (q (q (w 0xed45a947418f4e 0x11cc20b8add06d2 0x96412d859d04fa 0x221c4e085a50502) (w 0x41a443c5090a1a 0x47c2ce8a890d22 0x106c3ed85fb164e 0x28c33a46918b4a)) (q (w 0x44c4644a898086 0x167405f84109193 0x41c0668a8915b2 0x12a436681170206) (w 0x11cc17086910efe 0x1cac4e085ef0546 0x1d04443828b0ffa 0x1cfc2d285090a1a)))) (q (q (q (w 0xb8423985f28d23 0x13c23a0c27d1076 0x28c2285c50b0a12 0x20cc1fd47fd87e6) (w 0x221e34887709067 0x1eb2518c16b1791 0x1302544c7870bfa 0x149a543c48d150e)) (q (w 0x5e447d4b2786fa 0x29b622f8a6c977f 0x2f0643e86190e4d 0x1c8a10ac21505e9) (w 0x137c0b34bc380fa 0x26fa0dcc1b90362 0xdac2f744df863e 0x2f2603e86ea978f))) (q (q (w 0x27925e6c5a50825 0x4c1a24bdb80fa 0x12245474bdd8756 0x29b62428a6c951f) (w 0x17744bdc58b12f5 0x11f42a685f297bf 0xb1c15c8b6e97c3 0x16f4220841096df)) (q (w 0x1032220c58b0b2a 0x1eca206c315062e 0x1f439b4be388e6 0x8b61e6822c97db) (w 0x14ae1d386890a55 0x1fca1e3c3c712f1 0x3da3f9c41f0bfa 0x27ba4bcc41f0bfa))))) (q (q (q (q (w 0xe045c749ef8832 0x160c5d94b8f86be 0x2a2e27b8a8a97eb 0x2c4a5e4c1331791) (w 0x71416f4b1389fa 0x7160e781350272 0x73e10c822f14f5 0x5434682931039)) (q (w 0x309216fc0110016 0x1b6414d8b130432 0x2aa433f886102e6 0x233c34b82df0dea) (w 0x1684008800b002a 0x15bc33c481d883a 0x54554867f09fa 0x233e37a80110016))) (q (q (w 0x233c36e82990389 0x207616f85cf103a 0x6437788970df9 0xa640528133146e) (w 0x1684008800b002a 0x2f4434948cf883a 0x5427d86791627 0x2fde17480110016)) (q (w 0x151c27f81cf0d6d 0x1bbc5fb86f50dfa 0x16840998a370b72 0x444678697083a) (w 0x73e16f80150016 0x233c34b82e91625 0x2c14d867905be 0x1c040e780150022)))) (q (q (q (w 0x9cc37741cf903a 0x2f4436c892d04e7 0xa4c38442df85d2 0x2c00a868d0b46) (w 0x1f40e247098022 0x7160e786eb0532 0x73c37582df0e11 0x2c00881c50d2e)) (q (w 0xb0c42342df802a 0x1bfc16f86f4903b 0xa6c5e4827285bf 0x2aa438081cf0dd6) (w 0xb7c37e86ff0e12 0x73c5e88678839f 0x71434b870905d2 0x1bfc00a800b0022))) (q (q (w 0xa2c4a941c58dea 0x9ce1478952839f 0x20a216fc2e90d19 0xdec1bb46ff91be) (w 0x1c263e9848286ef 0x1bba3e9c0050389 0xcb460a484794ea 0x106c24588cf881e)) (q (w 0x4437a868d1627 0x64423800b002a 0x54008800b0d1a 0x274444e48478566) (w 0x2f260b982e9182a 0x1bd44238a0b017e 0x44005868d0d06 0x211e36e80a5002a))))))) (q (q (q (q (q (q (w 0xc0410c810d14f5 0x282c15982e9151a 0x1a3442386d9052a 0x4436e80a50032) (w 0x73c3e9800b002a 0x2c3e986830dba 0x139a0e7c011002a 0x140c09d81350a5a)) (q (w 0x1c2209ac13b0a82 0x1154221813b8aa2 0x20a44ac87b3163a 0xcac09a87010586) (w 0x97c2d386f70dca 0x4dc2d2828705c2 0x1bd459786f10272 0x2c34182730cf2))) (q (q (w 0x2522a0c0150022 0x19fc03383dd0176 0x864114822b0d3a 0xc0417f86b90216) (w 0x2c00a82c3059e 0x25ea423c2e10022 0x25bc15985e3017e 0x4d429c831b0712)) (q (w 0xd7c1a288470e02 0x19e459786f10a82 0x1694143895304e6 0x1bd42d381370272) (w 0x4400580150d06 0x25d45a0413584be 0x1bbc1748a05061a 0x1bdc37288030bf6)))) (q (q (q (w 0xe7c312413786e6 0x20642be85c509de 0x1b9417487bf0a8e 0xe9c09b86fd0dee) (w 0xafc38086b90f86 0xacc16182c1056a 0x286c1b986f71046 0x44005868d0492)) (q (w 0x1f4c0e78135002a 0x1a3209bc1c50dea 0x1f4c0e781351046 0x440058015038a) (w 0x9ce42583708273 0x9cc24488dd081d 0xdc620d8469024a 0x1ae21c4c3eb16cd))) (q (q (w 0xb0c38082c104e6 0x1a0c09b81cf0272 0x4400580150fa6 0xc4d5818084e7) (w 0x2f44428817b16ce 0x191c31987c30c2a 0x1bdc1d386e5165a 0x92450d8273072e)) (q (w 0xdc437786f50d1a 0xb0c38082c10d72 0x4e415a82bf026a 0x1f4c3418137039e) (w 0x440058015038a 0x73c09a868d05d2 0x2c00a81c50fa6 0xfac1fd400b8022))))) (q (q (q (q (w 0x1fc1da81008023 0x3540804015881e 0x3561d5834480ff 0x120a09ac3830985) (w 0x2a3209bc3a70cee 0x4e62df82e910e6 0x160c21d880b09ad 0x73e18a8bf2838b)) (q (w 0x15fc1fd42738016 0x1a4c40c87bf0932 0xd9c1b682731742 0xb7a1b8c00b06c2) (w 0x151c34942df8b4a 0x105c2458ba10d6e 0xd841b3831506da 0xb7c17d800b062e))) (q (q (w 0x89c36f437186e2 0x106c51a8ba08a83 0xdb41b3836106e2 0x206434946778016) (w 0x19dc20746b988e6 0x1b7e35c800b062a 0x189420d899f1741 0xc141cf8227081e)) (q (w 0x15f42168a1b09de 0x151c3df89d70b02 0xdc418a83090cea 0x2c1b6836706c2) (w 0x105a1b8c6df0d72 0x1a4a36fc317062a 0x1b7c2d2868d06e2 0x19da1b8c00b0d72)))) (q (q (q (w 0xb7c209841708e6 0x2c18b831506e2 0x279412f826a85bf 0xdb41b0836705be) (w 0xabc140426b8016 0xdb416f8bdb0b9a 0x167c146836706c2 0x2c18b85a304aa)) (q (w 0x253c34642af8632 0x1a4c1358679055e 0xd9c1b082df13ca 0x19f2135c00b06da) (w 0xb7c4f2807d1552 0x2c1b6836706c2 0x279433a8024855f 0xdb41b0836705be))) (q (q (w 0x150c27340258016 0x107c07b437182c6 0x9f41708bc48a87 0xdc40e1818d0526) (w 0x9433c89650ba2 0xc642ae82af0d1a 0x19f413586970626 0xd9c16f89e500fa)) (q (w 0x1a4c005836d06c2 0xb7c00289e4804b 0x2c1b6836106ce 0x19b2012c0250eca) (w 0x6c2135c48d023e 0x244a157c289030e 0x192a1b8c0a90a9a 0x1a0a2e6cc1315c6)))))) (q (q (q (q (q (w 0x1a0a2e8c0a1014e 0x1a0a33bc05b00aa 0x2a0a35cc05900ba 0x8ac49346e5902e) (w 0x1bd60378a148de3 0x16ea37bc2c91565 0x91237ec5fd09ee 0x9161fe83fb0636)) (q (w 0x12fa3e9c4851575 0x2be2401c3d30bfa 0x99a405c4f70bee 0x2eb2423c1d903ae) (w 0x1be417f48738916 0x112c1ba84a4924f 0xeb41c185c286eb 0xf643e244318862))) (q (q (w 0x1bfa3e2c4c30992 0x170c399894f88c2 0x10ec1ec83d30a42 0x254e20f811f0f8a) (w 0x23aa4d5c8d71055 0x11cc39189ab0dfa 0xcf44f989170e66 0x107c3e2843b12a6)) (q (w 0x230c393433d823e 0x230e43c87268f8b 0x217a3e2c5bf0f89 0x1f1439748eb8a32) (w 0xf542e14953867a 0x13ec4c049ab87b6 0x3dc554871c9303 0x13dc397841f0e52)))) (q (q (q (w 0x1ccc50f8bc29417 0x29ee5e18732942b 0x3542074ab39416 0x107c2448a9913e6) (w 0x17742de8a9695c7 0x1ccc29085c30a72 0x12fc1d5840e95f3 0x42c5fe4b418912)) (q (w 0x2be4397822b15c6 0x282c3998ab314da 0x260438184f70e5e 0x107c39480f70e3a) (w 0xcf45e2872e9303 0x3dc38e82e90e52 0x16cc2d08a7b083e 0x1cca4c0c41f1302))) (q (q (w 0x17f439785f91552 0x1d8449f4a0b9302 0x16743ed493f8a8e 0x2ace170828114f7) (w 0x247c0628ae105bd 0x28fc55983050216 0x1c0c115893f0e46 0x20ac2d188d509f6)) (q (w 0x1cbc20f8a0b0e3a 0x24fe39489810bfa 0x1cbc4c0c5fd0679 0x25f44c087689417) (w 0x1c9c2d387d51056 0x1c724c0c729127e 0x107c47d817311aa 0x1362571c93f0e4e))))) (q (q (q (q (w 0x1c0c02e81b7027a 0x146447d816915c6 0x16ec2fe872f0ed2 0x24fc393841f1302) (w 0x16845e149818e52 0x260439985f90b66 0x2dc2644981883e 0x1f6a05bc5dd070a)) (q (w 0x26042d68ae38b2a 0x2d0453685c3016e 0x107c2fc8a151786 0x194c39440b78e66) (w 0x16b6244840f065a 0x2f0a329c3ab17e5 0x1f5405b85210b5a 0x17e40988a150e3a))) (q (q (w 0x1c9c20f85a70e66 0xb244d140b7927e 0x1af449f80b70e4e 0x1c0a05bca0b0146) (w 0x164350887d1242 0x31404f869700aa 0x20ac49f841f024a 0x237c48e40b7816e)) (q (w 0x24fc39385bf016e 0xb1c08a40b7955a 0x282a2d6c54d0572 0x122c5e140b7816e) (w 0x2aba05bc0b70e66 0x24fc5e18aab0b42 0x247605b841f097e 0x8bc48e86f70e65)))) (q (q (q (w 0x4a409286a10d7a 0x1cbc05b841f0986 0x24fc4a987328def 0x16ca37bc6f70876) (w 0x2f0c2d08abd09fe 0xcf449f841f0dee 0xcb44c68728867b 0x25cc41545b3881e)) (q (w 0x1c8a37bc5a70faa 0x17f439785b3122a 0x24fc39380b7067a 0x10045e140b7883e) (w 0x107451d433d8e66 0xa4432682810b3a 0x168417082e90e3a 0x10322d9c33d0e46))) (q (q (w 0x45c051809f173e 0x168436e841d0536 0x17cc239833d0e46 0x113435e85470b66) (w 0xa6c5ca440d90d6 0x44c35e86a1083a 0xf7450b45b38222 0x17dc55e464d80ce)) (q (w 0x1ccc2d9840d0e5e 0x1036394833d0e46 0x11d22d9c6f70b71 0x1af223ac72f0ed2) (w 0x202c46146f79442 0x103435e844d0e66 0x11cc2d0841107ca 0xcf4391841d0dee))))))))) (q (q (q (q (q (q (q (q (w 0x1bde206870308ea 0x1f5619e841d0e45 0x1c0c3ea880b08e9 0x16ca405c733081a) (w 0x1ca419e87230b42 0x103427f872f0e4e 0xcf4391841d1016 0x24565ac8bb28b67)) (q (w 0x2ecc1ff8449061d 0x25f42a8804f009a 0x11ac2998bde923b 0x212c20784910b86) (w 0x248419683509243 0x1cac415887d123a 0x1c9c20687030dee 0x28dc2fb87291016))) (q (q (w 0x1c8c2d085b30faa 0x170a19ec733067a 0x29b448c852116e2 0xf4c1ec85c286a3) (w 0x16ce05b8724881b 0x122c261433d867a 0x2d7c20a84c28def 0x2c4426244159232)) (q (w 0x250c0eb84d88fab 0x2d6c19e480b8a3a 0xf242b1491d8792 0x24fe1ee85c29243) (w 0x105a4a9c44b0e65 0x1439149818b4a 0x158a50ac41b1417 0x28ee28b872f0ed2)))) (q (q (q (w 0x177c51d83d70ae1 0x40420b80f30b2a 0xeac08584310776 0x1da44cd4a3b875e) (w 0x3cc51d858b0bbe 0xf5c080872f0c0a 0x44c08886a10d7a 0x12541d785a70776)) (q (w 0x129408584311786 0x1c921d7c43b0776 0x2f0c1d583af17e6 0x10ec1dd81cc875f) (w 0xe0c2e184630d7a 0xebe1d785210e4a 0xf84236c36908d9 0x266e18e83fe8a43))) (q (q (w 0x11f42a98b650c4a 0x40c17089590b7e 0x170c2118433134e 0x10c4395871f07ae) (w 0x1294085849f0706 0xeec1d787330e52 0x11b41f144338876 0xebc1c184950866)) (q (w 0x2fcc5a880d487c7 0x12ec21884b5082a 0xf8e1f187250972 0xebc399843b129d) (w 0x1a843b48ab8882b 0xf8c39784151356 0xebc1f183830a42 0x16cc39843af9416))))) (q (q (q (q (w 0x107455d43e3875e 0x46408244158b42 0x10ec1dd85aa820b 0xe0c236443387c6) (w 0x11b420a85c288db 0xcf42e783e3092a 0xebc39883830862 0x30621c1c4330e46)) (q (w 0x155456743af8a8e 0x147a1f1c9b10a52 0x78c1f18be10a9e 0xd421f1c4d709b6) (w 0x1cc45e18a15023e 0x170a218c733067a 0xc12219c48f0922 0x260438e446d8226))) (q (q (w 0x12d62bf83e5152a 0xe5225cc0750b85 0x964143406980d2 0x8dc11e81d305e2) (w 0x296a11bc5a50dba 0x2c653084df0162 0x17b42e382eb074d 0x1a241a683a10be6)) (q (w 0x26c4294847d077a 0x173c2ae872b0e3e 0x12ec22483fe8977 0x261c53084d703c6) (w 0x14862ab85f08977 0xef42f683a10699 0x2fd425d452988fa 0x2ca225dc72710fa)))) (q (q (q (w 0x374218455780aa 0x15742e784bb0e4a 0xd5401b833e81bb 0x46441c4431869a) (w 0x11f41de849e8b57 0x7d60fa806c8b67 0xe0e26383830985 0x152c1e382ed0c49)) (q (w 0xf1e2a384cd1016 0x1c722a5c5a515a1 0x104594480b91ae 0x121424485c29073) (w 0x26ae0ec8304929f 0x2f145f083c716c5 0x1c7c39787690792 0xf1e4ba87290e56))) (q (q (w 0xcaa51dc2e906dd 0x1862014c029071a 0x1c6a1c6c31f0a32 0x7a452446198536) (w 0xa6c56342a7854e 0x2741434a4980be 0x1044207859d065a 0xdd61ba8624813b)) (q (w 0x1b7a33fc0250cfd 0x1f438546df88e6 0x2ab60ae8ae89557 0x12de2ef84b70bc5) (w 0x1cc250aca150e61 0x1f43bb4aaf9416 0x20c618f88309577 0x15841d28425106d)))))) (q (q (q (q (q (w 0xbfc2f885ef0402 0x22a41bf85cf1342 0x158616188290b7e 0x176c0ff83790c49) (w 0x26dc4d383070602 0xd7c1b184928bb7 0x265c228862486c7 0x265e2c0882c8927)) (q (w 0x175c0b0837f1069 0x176421285bf1052 0x25643d983a50b7e 0x1dce3e9877282c3) (w 0xb1c17f81dd0bad 0x217c1bc812e906b 0x824489412f86ee 0x47c20f81ee86ef))) (q (q (w 0xba416482fe9343 0x10562478414936f 0x2852524c4fd1491 0x11ac16e4a15816e) (w 0x1bee00586fa85bb 0x277a295c5070a55 0xe2c5c749df8a12 0x176e4d285da957b)) (q (w 0x1cda116c1910459 0x199429849a5951a 0x3433f466582ae 0xc5c5e6868c958f) (w 0x10942ec4acf862a 0x1f43b645c18b82 0x2ba61e18bfe95a3 0x2fca551c4611545)))) (q (q (q (w 0x13dc54d4af9865a 0x2a4e0868a929537 0x2d062458135122d 0x47c062804110e5) (w 0x1302439cbf30836 0x1dba5adc3d50912 0x46c37b4b5f80fa 0x1bde20c85f908d2)) (q (w 0x9c25c7c48b16bd 0x46c42584c10ca6 0x9c2329cb5f08d2 0x2d7c3298489090a) (w 0x1fac5588be484e3 0xe3c5f980d5008a 0x2e3c08d8b5f156e 0x106c5af427184e2))) (q (q (w 0xe7c282427184e2 0xe741cd8912890b 0x96431781d28a0b 0x143d746538b36) (w 0x5c608b8170971f 0x2e563bc883f0e35 0x2e7435a81291725 0x10644f787ad0f3a)) (q (w 0x27be30c871b172a 0xdcc174830d0809 0x185c243848d033a 0x1d9c2398407015a) (w 0x11cc3da83e70c82 0x185e49e879c880f 0x216c3c946418452 0x1eb454486fd0986))))) (q (q (q (q (w 0x27bc24a811f0c82 0x19f2203c41f080e 0x29c52086418142 0x107c14c84070d6a) (w 0x1ed65e8879c880f 0x294c19d847f15d9 0x1e9c056879d07ce 0x1ccc55383e7066e)) (q (w 0xeac0ce4337880e 0x2fcc20a8b41122e 0x1d1a0cec11f083e 0x6743bc83370a86) (w 0x15430b86b4833b 0x19f404f89268677 0xba43da89ee880f 0x247c485867c8c2f))) (q (q (w 0xa0413e825b023e 0xcec06247b585c2 0x8ac48f84070526 0xa4c3da811f0526) (w 0x107c30b87470b46 0x27bc24a819d1512 0x19f401f87cc833b 0x95414180a1014e)) (q (w 0xcf414c841f0b46 0x2fcc3bc433b833a 0x28433e8041066e 0x1d1c08f80c5123e) (w 0x67419e82990676 0x12042f4419d883e 0x118421c433788fe 0x96c47140d181a2)))) (q (q (q (w 0x101e0ce8b8e8677 0x20b221cc0a70c81 0x29430444819462 0x1e745ec871a8c13) (w 0x190645986d48c2f 0x1ed62038787014a 0x101c3c3847b0c2d 0x2e3c3da833c8c2f)) (q (w 0x19401f808a8f6b 0x27140c68043047a 0x166c4a08283149a 0x2af242dc2930b46) (w 0xe2c1b181e7128e 0x28c42d8a8b0656 0xd943c341e78526 0x48c0f34363880e))) (q (q (w 0xd8c12f84010e02 0x185c3a387b501b2 0x1e1c23d83e7171e 0x101c3c38641080e) (w 0x1e74597879281b3 0x1ed406c84f703cf 0x1e7206cc71b171e 0x101c3c383639732)) (q (w 0x16e206cc0d90f5a 0x20fc06c428d851a 0x16c02a867c81b3 0x101e08e8b8c86cb) (w 0x95405380a111fd 0x42c20384a48c2f 0x101e05286d5089a 0x2e420385910f0d))))))) (q (q (q (q (q (q (w 0x29c050867d052a 0xfa41f585e8880f 0x18241ff85b30c83 0x31420d8787089a) (w 0x238433e8031080e 0x29405380a10daa 0x3643bc87a7052a 0xffc32083fa880f)) (q (w 0x1e9c320c5b30c13 0xe841a947018062 0x3142458b6a8f6b 0x1de438087870836) (w 0x11343c3470181b2 0x314052841b0daa 0x1e7241fc0d90ef2 0x95440d485b8662))) (q (q (w 0x1964429833e9037 0x216c59686610c6e 0x15ac1a9831f0642 0x1e9c21e8449171a) (w 0x198635a80d90ece 0x1d1c3308bf30f0d 0xd94020803f1036 0x97c380883f0096)) (q (w 0xc400784070e36 0x1e72330c0d90ef2 0x1c06028822917aa 0xba444e81730f39) (w 0xe1c052806c8ecf 0x2154049808b0386 0x1d9c239806f0812 0x1c0435a83650516)))) (q (q (q (w 0x3c203871b0012 0x124a1b2c66112fe 0x44423e8afb169e 0x2e3408744079442) (w 0xd9421c410f8d6a 0x1b54226810e86cb 0x47c08b811d0f0e 0xdfc187410f86ca)) (q (w 0xd9618f83ff1766 0x189c5b3443989be 0xfa41f5835d15ea 0x252c39344938b0e) (w 0x1f4c54c85c28cc3 0x1d9e2df886e8e03 0x13444983a106c9 0x263c1918bcb157e))) (q (q (w 0xd92191c72b0792 0x2f0a3d3c04f009a 0x2f0241fc73317e6 0xd3451783bf0f4e) (w 0x1cac18f883f065a 0xc8e191872509a2 0x2ec447583d10229 0x1cac2df87670852)) (q (w 0x8ac19185190e3e 0x148c22a85d48647 0x1d9e11e8b428a47 0x2023d3c11b1235) (w 0x173c2ae87c50c06 0x2dc392833d0896 0x1cbc27e8ac08103 0xcf2040c5a10102))))) (q (q (q (q (w 0x1f1605b87250896 0x20fe23988d70679 0x83c0c681171215 0x28e4209859d0502) (w 0x1af404085a10526 0x11cc05b8725118e 0x104e19e883f0e3a 0x1c9241fc3230e5d)) (q (w 0x11cc3e280b70942 0x20e436e8bee90a7 0x1a8435e83dd00ce 0x105408981110b86) (w 0xc8c39788530216 0x20438180b70e4a 0x202a191c4130762 0x1c9448e872f15de))) (q (q (w 0x1c9c19e8473016e 0x15c425243238646 0x104451f831700b6 0x1c943e285a10dba) (w 0xf241918b6b016e 0x129219ec0b70e4a 0x2dc39283c90f8a 0x102445843b18e5e)) (q (w 0xa4c5f78341008a 0x44406286a10d7a 0x103c1d8810b0226 0xc8c05b87250dba) (w 0x21e219ec72f067a 0x13dc393841107ca 0xc8c3e285a1067a 0xec63e288c2867b)))) (q (q (q (w 0x10441f287c507f1 0x2b4a209c3230b42 0x104c18d84e50056 0x10441f285990762) (w 0xcf419180810b42 0x1d8405b88488057 0xae01580818e46 0xae015841d0101)) (q (w 0x1a241ae8527185d 0x2de03288ae8103 0xc8e01580050e61 0x37639380dd107d) (w 0x20fa191c3230e45 0xb4219ec7270976 0x2721d8c4070222 0xcb43b483af05c2))) (q (q (w 0x157420d848b17e6 0x1c0a203c5a50e52 0x13d40b48c0908ea 0x10462ae87690e52) (w 0x167414084750fed 0x104e2d2826f1302 0x16f439988a501b9 0x23cc10987f70d7a)) (q (w 0x11cc21987d71442 0x1574302872504de 0xac3948aaf080e 0x1adc1298c0081bb) (w 0x27144ba8be103aa 0x1b7420984b505c2 0x101c392871f0e56 0x15743b48b03155e)))))) (q (q (q (q (q (w 0x104206ec0dd0056 0x37419683af05c2 0x1ca455784070e4a 0x180452b40dd8056) (w 0x21f425d84df069a 0x101e01587250e4e 0x13e42988abd0cc9 0xbc44e28985080e)) (q (w 0xecc19687290dba 0x19821d9c28f162e 0xa0460481690ca6 0x1ca436e832d0766) (w 0x2c5c0158aaf0b4a 0x113446143b3851e 0x28c4e286bd0c5e 0x16641f988e90502))) (q (q (w 0xecc4c0859d07ca 0x2abc2d286dd051e 0x21e21d9c02b0e4a 0xcf6393833d12a6) (w 0xacc2d588c90d41 0x18f415885e30386 0x1b7421d844b0e66 0xf9419e83fb09a2)) (q (w 0x22a19ec0dd0b2a 0x27641a28055008a 0x45c2d58065047a 0x1a841e581a2880f) (w 0xcf420b832d080e 0xecc38183b10d7a 0x1c7c39586dd0e4a 0x2abc2d280dd0e5e)))) (q (q (q (w 0x28c34b41a38056 0x1bfc20d8ab70e02 0x17ec26087330876 0x47c1c18ba7081a) (w 0x1cbc0d1841b0fa6 0xac55785a501ba 0x28c51e86968347 0x8fc5328236867b)) (q (w 0x30c02f8b3c846f 0x8dc048809501fa 0x19c50b8557067a 0x45c50486a107ba) (w 0x10cc3928a210d7a 0x16940d184730916 0x374397802b155e 0x3762ed84a48187))) (q (q (w 0x13d207ec4530592 0x21e20d1c1fd0402 0x1c7c4cd87b70926 0x1cac17489d312ea) (w 0x112c2ec85d503ca 0x1574061871d0b7e 0x1ca211bc3230802 0x1c742c3882d02e6)) (q (w 0xa82191c3fb0186 0x88c39481c102e6 0xba457d83050602 0x1c7c061871d0762) (w 0x1444394433d8e56 0xba4191833d0932 0x8dc38180c30e3a 0x1c0c39284750e4a))))) (q (q (q (q (w 0xc8e2c38388846f 0x7600e801f0341 0x94a19ec8d90e65 0xe430443838afe) (w 0xfec2c3827504ee 0x1c7439285b30e56 0x30c38e82e90186 0x178c07381068713)) (q (w 0x17bc23985bd0212 0x151410a82170be6 0x72c061871d05d2 0x4261eb893e81cf) (w 0x93c150849309d5 0x281432585c705da 0x11b4112830108fa 0x42435081131412))) (q (q (w 0x8d407385771096 0x100438f872b03f6 0x30c38e82e90892 0x1ccc22686bd0e52) (w 0xe2421d87250896 0x2de42f140e7846e 0x1b7407382d50eb2 0x112c399843b046e)) (q (w 0x1c941c4844d0d7a 0xe2422587330976 0x14b425d40e78e4a 0x12ea0e5c44b0e66) (w 0x1ccc0e580e709f2 0x1c9411b83890896 0x30c1e3871c81cf 0xe2422480e705d2)))) (q (q (q (w 0x39e39280c30e3a 0x39c3918bc30679 0x39e39280c30e3a 0x25404980670971) (w 0x42408b823f00be 0x3f608880fc8213 0x39a0e5c1f90725 0x237c47241f9823e)) (q (w 0xd420fdc6bd0b7e 0x39c5e185fb0836 0x4240768014842b 0x253c23085c31532) (w 0x1ccc0fd80e708ce 0x11040684109842a 0x122c260840d07e2 0x30c38e82e901ce))) (q (q (w 0x85439981fb0212 0x7e401587311416 0x7e650a80e68213 0x2fcc1968c150e51) (w 0x1c8c07380c30e3a 0x1c0c0158731000a 0x2032084c1f90212 0x1cc450580e703f2)) (q (w 0x15f454a402b8056 0xcb4394876909de 0x30c38e81090056 0x30e1da82428057) (w 0x39e3b58a210d89 0xe1c1f083ad0cd9 0x1bc02a80930116 0x117c23289e48213)))))))) (q (q (q (q (q (q (q (w 0x5cc4cb85ee83f3 0x17ec40941fb85d2 0x1f243ad8906842b 0x8de48788f2842f) (w 0x2282121c0d90ef1 0x121c06842a188f6 0xcf61cd84a481a3 0xd4608183b701fd)) (q (w 0x9f21c3c0050d89 0x143b74389807e 0x69c0f182668727 0x1f43b542cd859a) (w 0xec6002876c875b 0xece2fc841914d9 0x1e1a1dbc5811151 0x28140de43c7833a))) (q (q (w 0x101e23485e487c3 0x98a206c2c7074d 0x1dcc26043b7876e 0xf6c33344118916) (w 0x10ce03e86c48827 0x1b9a236c9650ef1 0x1bcc06c4475863e 0xa6401544b580fa)) (q (w 0x12e605186828533 0x4d620f813513e5 0x2f6a1a7c33f069d 0x34009801705be) (w 0xb0c28942df88ca 0x144608e85568977 0xd8225dc2e90975 0x19c2888531813e)))) (q (q (q (w 0x1c6a2abc0a307ba 0xb2436245718ff6 0x2340f5806c8aef 0x4c563406d8126) (w 0x171438441eb802e 0x176e1d287088b87 0x153426a4601952a 0x118c23581ea8c5f)) (q (w 0x194e23e86088c7b 0x1cf439d8869137d 0x14740a584d88cc3 0x13662438aa28297) (w 0x4d44f983d30ccd 0x2aa43e8871708e6 0x1f41e3841f09b2 0x4943888335092a))) (q (q (w 0x4d42a18704826b 0x242c40a8262826b 0xa4c04f891f0cfe 0xb0c55487050b46) (w 0x107c09a85fd0e2e 0x125403e83c70e22 0x2940154135824a 0x2eba09ac13509b3)) (q (w 0x11cc3d8466583da 0x2dcc480466d8e2e 0x1a864b5802a8d2f 0x2b2418281a31589) (w 0x1af6002870a8347 0x4bc5dd89dd10bd 0x11f423b85bf0896 0x19243458520825f))))) (q (q (q (q (w 0x68a345c3bd092e 0x68e228865d0bd6 0x1aec36ec57111f9 0x11945b846e78b9e) (w 0x200a379c9190cce 0xf6410a46ff8912 0x1a6e34d802a842b 0x20ec20780470b1d)) (q (w 0x294373458f93ce 0x1c6c22584710056 0x1b9e2488666814b 0x7fc5338a7f04c5) (w 0x3fa0ffc301060e 0x159a380c0eb054e 0x250a381c54f1352 0x554015471d83c6))) (q (q (w 0x97612f825c82ab 0xaa136c26d0055 0x97c0554285850a 0x286050802a8157) (w 0xaa053c0a70055 0xa240154295852a 0xa2e145802a8513 0xaa12ac2550055)) (q (w 0xb4c015425784ae 0x5660ac802a85a7 0xa720aec15d0055 0x97c0b1429d84be) (w 0x59e12f816682c7 0xaa16cc2d90055 0x221401542d785ae 0x134e269802a8e3f)))) (q (q (q (w 0xaa391c8db0055 0x24e401547258e5a 0x1ca6497802a8e4f 0x2d42395c7970055) (w 0x2eac015472d84be 0x1cc612f8bb68e5f 0xaa399c9af0055 0x97c0dc4759900e)) (q (w 0x1d6e3f9802a8373 0x2cda374c6e90055 0xabc015476184be 0x9e12f8026855f) (w 0xaa3b4caad0055 0x43c01547739036 0x185e30b802a821f 0xaa146c28d0055))) (q (q (w 0x97c31a402b8ba2 0x85e12f82168ba3 0x97e19488171665 0x16fc2f785db0f65) (w 0x176e5c282668653 0x18d62ae85a70459 0x2f9a3cbca050425 0x15945e7829f1352)) (q (w 0x244c4ac81a71762 0x1a0a14fc5bf181e 0x6ac0c647c59216 0x6ae06282831216) (w 0x4543128325141d 0x1032192c519185e 0xf04309440d8572 0xa2c14246139462)))))) (q (q (q (q (q (w 0x1f460058ace8f93 0x25643d984470275 0x116c414413b9052 0x36209dc2c90276) (w 0x29ec56c40d980fa 0xe1c36944478b4a 0x31404f867688b7 0x14c605185308fe7)) (q (w 0xfec1ff837d0925 0x17f4236877486fb 0x8ac5f444938bf2 0x1b1420387789007) (w 0x101e15982c10586 0x6960d28517105e 0xb0441189a10e6d 0x24051802b0d8a))) (q (q (w 0x25e43ba48078046 0x69439b813108da 0x1db43b7870b0926 0x4c430d8778834b) (w 0x1dd2236c92d0eea 0x1b12249c92d0c36 0x145c2ee8469150a 0x17e4511858b09be)) (q (w 0x11b439b84930ef2 0x1db420f81a50536 0xaa0d2c7770ede 0x11b614c841f0b22) (w 0x25f42fe85470ee9 0x9ac0fc44938ede 0x145c26f45918bba 0x1db42c585910c37)))) (q (q (q (w 0x1de42bb88fc8b23 0xac24985b70b22 0x11b438584d90d8a 0xa643b6841f0ede) (w 0xa0c5c8877488db 0x1cdc2d182550eb6 0x1dbc0d2829908da 0x2f1a0d2c76d0eee)) (q (w 0x1bf43ba854705d2 0x150c39b8173083e 0x10ec4aa446d8ede 0x11b443082988927) (w 0x1dbc2a1873702e6 0x47c3e2446d8e16 0xb84140827d04b6 0x1cdc14985a3178a))) (q (q (w 0x1dd42df8547152a 0x11b42fc85fd0ef2 0x694403841f0ede 0x1ae4269446d8eee) (w 0x2aa43bc44d38142 0x1dd42dd87370bf2 0x24b414d84fb16ee 0x1dbc20f81a508da)) (q (w 0x292435341a58eee 0x218454881690226 0x1ddc17481a50ed6 0x11b62e7877709a6) (w 0x261405c80430555 0x9b457f81b7054e 0x2840ac86b90376 0x16e422584710dd6))))) (q (q (q (q (w 0xa6c236858d0b36 0x13f40d2876b04de 0x240c3b642ab8eee 0x173c30182ab08db) (w 0x1daa155c1a50ed6 0x11b2269c1a5163a 0x1ddc15584d30eb2 0x177a155c1a50ed6)) (q (w 0x17dc41182b30c36 0x1db43b78b3b0b16 0x11b63bb829b0b52 0x11b426c84b30d89) (w 0x6943b585a90eda 0x1b12236c7770536 0x1dd4535854389b2 0x16360d2876b08da))) (q (q (w 0x1dac2c6844d0a85 0x2c34312458d834a 0x21840bc8be113ae 0x1d243b882e90a8e) (w 0x6943b5843d0892 0x163423687750ede 0xcb402b84b88b23 0x5a435383af013e)) (q (w 0x1dbc17488610fea 0x16442c68a6b0d8a 0x6943b5846d0eea 0x1a9a02bc2ab0ef2) (w 0x234c3b542ab9846 0x2e743b7446d834a 0x134c3bc8b810eea 0xaac02b87370eee)))) (q (q (q (w 0x1ef2155c7770536 0x8fc3bc81bb027a 0x225c3ba8b3b09fa 0x6c225cc44d0582) (w 0x1a0c0c3828311da 0x28c02f86eb013e 0x13ec36d816689a7 0xa0c12c8479120e)) (q (w 0x28c04f8683030e 0x12e436286eb09a6 0x15c39b85a300be 0x1ddc0d2876b0536) (w 0x14fc15381b882cf 0x16bc3a985dd0bc2 0x61c5c0829b042e 0x1d5c48341b98f42))) (q (q (w 0x166c0dc84fb036a 0x61c3d082830b2e 0x1bac05e809f0d06 0x1de45c085a30536) (w 0x6943b5843b0896 0x1cdc0b387770556 0xf2c08984a500ae 0x6943b581670d4e)) (q (w 0x2c2c3bc41b58146 0x1b1444b87751676 0x1a9c08983cb036a 0xa6c0d2876b02ce) (w 0x1ddc02b87370b46 0x9543f8802a82cf 0x15c39b85a302ce 0x29820b3c7770536))))))) (q (q (q (q (w 0x2cbc3b641b5827a 0x59c385876f14aa 0x6e63bb85a30526 0x1dbc0dc88030ee9) (w 0x59c38581a50ed6 0x6e42b787368373 0x59e0b3870b0ede 0x1dac0b38b1d0ef1)) (q (w 0x2d3c3274167834a 0x6e60888ac915f6 0x6943b584b30ed9 0x1ddc0b382990b52) (w 0xaae0b384d8842f 0x1de415582170d89 0x22c35342178eea 0x11b2259c2190452))) (q (q (w 0x85e15582170aee 0x1dac26c88970d89 0x59e10b8167034a 0x826102820910a1) (w 0x2904210826b0685 0x1440b486a71322 0x4f40d0819b0096 0x136401581670b4e)) (q (w 0x14e425e806c842f 0x9ac0fc84b70bc2 0x19dc0378a410842 0xaae0b385a7023a) (w 0x1a9c0288bd50edd 0x9b439b85970556 0xac15982170e3e 0x15dc3bc80a70142)))) (q (q (q (w 0x2c64210421789b2 0x1a9c33b806f1482 0x86411582290eea 0x169c01580a1042e) (w 0x203c304421782ce 0xe9c2b485490d12 0x286c1e68ab9045e 0xb143bc82ab0d4e)) (q (w 0xc43b78775056e 0x165c27c86c50aee 0x13640158737048e 0x1ca413680a7094e) (w 0x1c2c0ac80a10e66 0x13443b882b3042e 0x6ec27c8774842f 0x2692155c219045e))) (q (w 0x11b617f82e10f42 0x24c08484ad10a9 0x10c27c811d1482 0x6c415781bb0d4e) (w 0x11b410c82ab1636 0x56410b84d90056 0x84c0a10d72 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991319),(3,1769950938648330244),(5,163),(6,119860593524869),(8,753683),(9,119860593524871),(10,67103352950413652873314438),(11,119860593524883),(12,702641815212294172),(14,37936372719621),(16,515044718053547161499015979150),(18,80273342496881),(19,92370050850869),(20,1613965),(21,117656737464372),(43,963863237043601463),(52,71334740861516989099909253),(54,515044717463179285298995593348),(60,837764099563708551),(62,2072663),(63,67103426606785558652010638),(64,8275532637153536987395295413813292),(65,508963386298875949),(66,981897982156128310),(68,9482765964655509372982),(78,609133602681357525397862727783),(80,1204276),(82,138549740183592),(83,1089588),(84,62128782958640),(85,85771705942069),(88,2515296120555173596532874150527042),(91,72845455256526777952116878),(97,1630351),(104,1126023616599310493),(106,14027382918),(108,1015895),(110,309514329667076999896671682592),(111,136349911851128),(115,1008923974744916054),(120,547232368000732618430704918670),(122,8154397717272777048200),(123,140754200232119),(126,4612122917074501124125),(130,8191210138978240045198),(132,8449572657245643784244),(135,16912449588),(138,309517049787010571166598676524),(149,6789226038336976109631),(150,8191178622027722653838),(151,309518863655454435263524683842),(152,139104932864183),(153,1139547610023649464),(154,9187491950993028603944),(155,2150173131189928875084352686768172),(156,68727060529207),(157,309517050156026528429735657501),(163,55531914207237),(164,2292174755704676234238832385720349),(165,508963389520125997),(166,122105418945721022875549702),(167,88255311515560969450618884),(168,10773348923201055662084),(169,51131451834397),(170,95119098552372),(172,125905424130100),(174,125905692565556),(176,37783064411067312673112124),(177,774711505958502453),(178,1026915284316102788),(179,14362280022),(184,122060489080989),(186,56628070391815),(190,9335137992517053178016),(191,2150187976193350061137708989063174),(192,10773348928149529100292),(197,100067236446375),(198,95668787273862),(199,100067236438150),(206,138555177050236),(209,151102985273169206172106699683120002891805),(210,123709420404822),(211,8389492796),(212,62126568210473),(213,609136927227221850191018967200),(214,9076770979996205637767),(215,56630687752233),(218,11073790050),(220,2150175605558407404426253778100253),(222,1819516378978623520),(224,307041168527758110209454997532),(226,77380587354569825738973252),(228,1108007568553853020),(229,130302598029444),(230,53332488618013),(231,8302003196159423725700),(232,8389607453),(233,102266259734690),(240,8187772975),(243,1135032458744864809),(245,131956026753228),(247,1121515066753286280),(250,918838238302544004),(251,9445872501254350430382),(252,9335065932723589333078),(253,60480052191273),(255,262470492037476332793326116896),(260,61026586763311),(265,68727060881502),(266,9335137992517187469517),(267,8449572657240073543732),(278,9150666050372171538449),(280,277330607474187983474303238160),(283,62129319952454),(289,16913186940),(290,9445872508951534911541),(297,6510231629),(298,12282388532),(299,12550823988),(302,837769598262722613),(303,6778429445),(308,77380587629366377950445736),(309,123708950937735),(310,846777896962129972),(312,139103321694310),(313,1013428123457339524),(316,819717261098401833),(318,104465954168998),(319,76171182117838041390874756),(322,1107989974287310900),(324,101717107875892),(325,12416639028),(326,9187586561773535682612),(330,12416524340),(331,100061867073590),(332,16711622708),(334,1116994424628641845),(335,4612194985665668923458),(336,68725987008544),(337,16107003945),(339,105016045478050),(340,138001461469350),(342,981889732597473426),(344,626473226191728011716364353693),(357,29140078370845),(358,8389042221),(359,8389042205),(360,53332421115933),(361,139100906020916),(362,1139514621251829917),(363,139100905906228),(364,139100905775156),(366,77380587431177754084917405),(367,9335065932723857768561),(374,7382458423),(385,508940846780096529),(388,80273342496835),(389,307041169819187842248950194204),(390,1837520330114523198),(391,3911083585281550499844),(392,67102135280663800927486109),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(401,1252047980979535927),(402,2535581006945598112343154783273004),(403,9150242665829321703544),(404,309517049897745089800708833342),(405,13691822212),(407,6375989316),(411,3911137633424411607046),(413,136901949841555),(414,436901396831920160),(415,12027736550504854511622),(417,14362984647),(418,13826056326),(420,418868853897297949),(423,807167736395668423811933470726),(424,113812205469850),(427,12839492374438441771036),(429,30240126869509),(430,15053020595190753755202),(432,923326993851793540),(433,1134975283402383447),(434,4021867645159755268100),(435,932334193106534532),(437,67627347927078),(438,986377388634980484),(439,53330475032593),(440,68727060684848),(442,20771337609744868921481371175398768672),(443,68725785485359),(446,269902968493020949617033273388),(449,8255184973),(451,117658214146076),(452,855785096552194183),(454,8389533797),(455,8744770122914773704864),(456,563012083211083824),(457,14362288230),(465,7584014415),(467,1842030525603495980),(468,56630687719446),(470,139103255052384),(471,62129319755838),(472,125358687854692),(473,1139547610023682263),(475,68726724984885),(480,26391030841351),(483,138555176222816),(487,62128917299217),(488,62129655119919),(496,279806488991811963850456473632),(497,1382797305294131241638663877734593204490584122),(502,62129319952422),(503,8191327264457878913184),(506,563003286044237904),(513,62129319895095),(515,77379960331966627763953717),(516,999899184713957518),(517,72845455396146612939227281),(518,1842040974185308206),(519,122060287959238),(520,609134509523300706301399670917),(521,68010121075104611535298600),(522,16711901399),(532,8389492795),(536,12027736550504988786756),(537,139102583488540),(538,596754806677513955430055944328),(539,114906549305385),(540,3911173669918615846916),(543,56631426015279),(544,138003206561854),(547,1013428126410530982),(552,53331481591837),(557,136353804419100),(567,138553499295900),(568,8389361717),(570,68726255165481),(572,837766848812695697),(576,2150098843603716486599099780579332),(578,8389255239),(585,9445746394409080692769),(595,127558718603428),(596,6509994013),(597,9335178524913900683425),(599,633893310308756054141800538153),(600,9076811512392852226209),(601,529886699086433238477720395817),(602,794711),(603,9335178530961349091516),(605,68723168157737),(615,441403896880578610),(618,309519165997544756919495245870),(620,1286196),(622,55531578957860),(623,7248601189),(629,4501505510174120886311),(642,8389271631),(645,7181492262),(647,12013838389),(648,114358941220999),(649,279256165937225769),(650,753669),(655,279807395833728110513388732462),(656,13503566162689428013134),(657,68727664844877),(658,68727664844845),(659,13429734148748914294828),(660,67076719501380),(661,37480722248663321169739820),(664,112710814769286),(672,62129789444141),(673,117653515960348),(677,968375087236694163),(683,1085480221011058833),(685,16040706222),(687,563012083143811134),(688,563006032944021557),(693,53330877685777),(695,56628540252201),(696,1134999475543580712),(697,138001058816094),(698,4027015221),(711,8191327264456402460840),(725,8191178622027722629265),(726,309519166071403799054708613166),(729,6510313551),(736,68725852823612),(737,304565289740626086699383488578),(742,14905478176595635552300),(744,626467786025566779027311591477),(749,4026966021),(756,3911115110478472429574),(762,495452590168391742),(768,2474716443951557249836198843138103),(771,262473513614020486333089488900),(772,58280290926598),(773,1751958533056086060),(774,1121496924207546530),(775,1787965337157812228),(776,6174449700),(777,67294317385454969782232824327218282500),(778,3318039),(779,9076694401758298128436),(780,1135044007711178792),(782,3350793),(784,3252503),(785,9298239945237286486057),(786,262470492037476332793191841836),(787,3350807),(789,3318043),(790,3350811),(791,309519166071417308204323258414),(793,3252517),(794,1031390842704961553),(795,3350821),(797,1121528814003601508),(798,1139542661952815261),(800,58280626585606),(801,1769972931565568044),(802,14352044320389790793794),(803,1783483730447679532),(804,14499618272979467206722),(805,1819512527466643500),(806,8892253977669620965521),(808,14794766178158820032578),(809,477434893191315462),(810,74357129229051205573337254),(812,3252551),(814,14942340130748496445506),(815,14647264289761727758386),(816,8855464076159572541494),(817,224307217989731),(818,8560320682279919001733),(819,981897982156013608),(820,77380587633858430155284642),(821,8191336241417208086670),(822,8855441550463378055208),(823,3318109),(826,80273342496875),(827,963850594338021462),(828,756685010740740136),(829,1026900988382969956),(830,1134987379439861884),(831,131951194325124),(833,963850593599782998),(834,508950742452011053),(837,20272998828069695564858565632446791746),(838,819735405523927094),(840,14429282358),(841,80273342496870),(842,1008886589873487968),(843,2251602510973347724295643234402336),(845,140754200223796),(846,657604719426961424),(848,846777896961876020),(850,6778429481),(853,77380587593326032367927453),(855,2515281263158786803703400460992540),(859,62129789739056),(862,117659019452456),(865,262463237855265752722788368388),(871,105015844151461),(875,135805257162916),(877,779215654804922503),(878,9297915703657308160029),(879,74356870735914802328141919),(881,454900949786730532),(882,4563836957),(883,8228229759804418359336),(884,136904768675892),(886,8389353532),(888,563012079989465129),(889,42540427911502140862199011841653604392),(890,52292129844532700326723719),(891,1139547610023649437),(892,138548934582325),(893,77380587638373577205080233),(894,9187564042126735638712),(895,75264524615085071064031439),(896,6973666486067435643022),(897,67077793251375),(900,262472306053458114634320543810),(906,454916894853013536),(910,508963385963290661),(911,846777897297674292),(912,262463237818372264577114382342),(913,1121531562716569652),(914,1139514621251829812),(915,1107986675685253172),(916,1022420481855488052),(917,9335137994716411568180),(918,10470088757),(919,135252212572212),(920,103915594154037),(921,1031427681043161140),(922,1117012568181407864),(928,7969961814929762992238),(933,6778748964),(935,77380144857964065217847501),(941,1121528813467394100),(942,68727060865041),(944,851272699623800885),(946,1116972980930379896),(947,1085469776657268881),(948,9335083949869669654580),(953,968375087236694068),(960,9150598491985956544632),(966,9335115471767988977758),(971,1002769214922462578680219140162),(978,62129320009815),(979,9445746394416664912029),(980,16107004001),(984,62129319952471),(985,8389378110),(986,61028264697864),(987,2271899778577775274351287710793772),(988,6308913214),(989,14905446623357140467741),(991,67077793439806),(992,483381),(993,1819512527668027438),(995,34088551882774),(996,135252682399796),(997,1153060609405583580),(998,123709555146888),(999,60480052568134),(1000,7969961794035753451574),(1001,1108009218089877719),(1002,77379554490082913703403580),(1003,828762944334258270),(1004,9335137996365948010692),(1005,135255031472338),(1006,7305734904839054360711),(1007,77380587539282836839481501),(1008,8188051511),(1009,6510313489),(1010,104464141992078),(1011,833251701023899676),(1012,25994340339658275512434692),(1013,122056328036494),(1014,3691421732),(1015,9445872508951536042172),(1017,65289890294403826025898070),(1018,62128917037073),(1019,101708449873960),(1020,833251696594714652),(1021,756690507694317608),(1022,9076811512942943166601),(1023,1139547601768284214),(1024,9445872508950931939516),(1025,62129319977001),(1026,77380587552798587014054061),(1028,436900847075975229),(1031,13429788191944442880044),(1032,116010826260646),(1036,62129319952446),(1038,68723168157732),(1039,55529364168745),(1040,563012082607030332),(1041,4026982453),(1042,68725986730013),(1043,62126568054816),(1044,8389361724),(1045,136901613240372),(1046,3691397158),(1047,454896551404675113),(1048,7248584796),(1049,6174507061),(1050,68727664525357),(1051,2271904730338006202848682145497134),(1054,17614360274996717775038350706438455300),(1056,6715317466501063868470),(1057,130299711848496),(1058,563003286044147789),(1059,3557171245),(1061,139102919516317),(1062,9335097462319832735908),(1063,56628540219439),(1064,34088551882790),(1066,999899184512630926),(1067,9445872513899338105005),(1068,136901614297140),(1070,463918595878346759),(1071,8389492828),(1072,3691421734),(1073,6510231581),(1074,11073396786),(1075,8389058613),(1076,8855464076159572877366),(1077,62128917282848),(1078,508960088904769543),(1080,563017031214342189),(1081,123709488218296),(1082,135254628827351),(1083,827484),(1085,77379554481080115716161564),(1087,4501510013224797978668),(1088,125356539945014),(1089,14831730756),(1091,7181353014),(1092,8117414171977224265868),(1093,76473745600599484609200182),(1094,9187564043776003080376),(1095,67624193400865),(1096,68725651308604),(1097,6778650694),(1098,4563836964),(1099,7584096285),(1100,9335097462319832473764),(1101,6308741171),(1102,51681207705638),(1103,53332622442525),(1105,122602056810528),(1106,9445872513899338244253),(1107,819740900598718518),(1108,68727664902197),(1109,1026906483659120720),(1110,1107986675684335667),(1114,12684083248),(1115,936835043887792261),(1116,122056327979150),(1117,855771900667912334),(1118,62126433837088),(1119,508967237945114662),(1120,118759605018760),(1122,963870384003465302),(1123,68725987065885),(1124,53330340814865),(1125,113260906021007),(1126,10805313564),(1127,8191327264450965594153),(1128,130300517253180),(1129,8389402684),(1130,136904768684215),(1131,8389378103),(1132,68725987008567),(1134,68010194893611054185111712),(1138,68727664508957),(1139,9187527987483609169974),(1141,68727060865116),(1143,10804756496),(1144,8892267488468502978696),(1145,67077793439838),(1146,8389279773),(1147,827428),(1148,8389484597),(1149,60480052568102),(1150,8389099549),(1151,609126650177158998776142250116),(1152,33551491928950896100589612),(1153,8389435489),(1154,77380144799411771899838671),(1156,8389353540),(1157,972878685790273671),(1158,62129320009766),(1160,50583038468167),(1161,8389509214),(1162,13429788193593777291332),(1163,9445746394417134698656),(1167,118759605141637),(1168,62129789829217),(1169,9445872513900143747260),(1170,62129319690299),(1172,14362132563),(1173,56630687973398),(1176,55528894308381),(1177,76473708756679523212951740),(1178,8389435483),(1179,1842034377115516977),(1181,92369781587996),(1184,124807321944247),(1185,62129655570480),(1186,131951059410985),(1188,72846082459336082153635976),(1190,56631627538470),(1192,4361173682034490242070852326752391),(1195,68726255525941),(1196,8389509182),(1197,1135007172124975158),(1198,138548934918205),(1199,1130533264211607716),(1200,30240126918697),(1201,6494042131851214160008),(1202,563012082606710825),(1203,6308716599),(1204,7047444454062500708488),(1206,62128917086216),(1207,4563894325),(1208,123155839500384),(1209,508963389520142377),(1210,6510305342),(1211,1139540462862303411),(1212,136905372737719),(1213,138003206561990),(1216,999917328870719671),(1217,307042076661112988414421516332),(1219,6510305348),(1220,1117015317564457080),(1221,6510305312),(1222,62129320009798),(1224,891803995416363143),(1225,3691388975),(1226,8188207151),(1227,8254840870),(1228,105011749494832),(1229,753741),(1230,9335178533710396661980),(1231,62128917159968),(1232,136904298651784),(1233,68727060865084),(1234,963870381587267632),(1235,8389361723),(1236,8187682863),(1237,34088954470432),(1238,6308634671),(1240,307042983687519092713074475052),(1241,307042983687532610109160570929),(1242,463909248687333417),(1243,68723168116765),(1244,8389435469),(1245,56631425687559),(1246,56631426277455),(1247,59380540940356),(1248,876638),(1249,770107),(1250,105015642783906),(1251,67076719501344),(1252,8389091360),(1253,14610384314611744227394),(1254,118761685827679),(1255,6778658893),(1256,118761684983879),(1257,67076719501374),(1258,7181475908),(1259,7382483003),(1261,3557138473),(1263,33854018585804027250196524),(1264,68725651497020),(1265,1819512527466668073),(1266,981902380337037398),(1267,999917878962176183),(1268,262471701406026817888745537580),(1269,6174761028),(1270,9335169515514481582200),(1272,56631627382820),(1274,14160724036),(1275,8191327264451435749414),(1276,9445872508951535780027),(1277,13221019656),(1278,999912929481719953),(1279,563003286043754525),(1280,262463237818372264576912957446),(1281,68727664812061),(1282,14942340134597927993410),(1283,14610298741271156064322),(1284,6510329873),(1286,1135007168165814326),(1288,55528894382125),(1289,68722698330144),(1292,53331616104480),(1293,56628540227631),(1294,56631426162767),(1295,140754200223928),(1296,6510329885),(1297,9335174032859279851704),(1298,9335178533710866424028),(1299,6912958551),(1300,7674633757517434462344),(1301,9445872513900143747292),(1302,6198813159129051332648),(1303,6778568712),(1305,130298906689604),(1306,62128917299232),(1307,9335174032860353593528),(1309,53330005270545),(1310,1108004270018551942),(1311,136903694934163),(1312,118759605018759),(1313,62129319985231),(1314,77380587593335930254500013),(1315,860244157368016937),(1317,92369513922600),(1318,136901480038575),(1319,6913007703),(1320,9445854497302611009720),(1324,62128715882575),(1325,307042983687519092713074475045),(1326,10810269458237556883522),(1327,508963388110798895),(1328,6778798116),(1329,6913040420),(1331,3557138464),(1332,778331),(1334,9445872500154771898583),(1335,549493036112338997),(1336,1024029),(1337,4026982432),(1338,53330340929565),(1339,8302034753247350751377),(1340,8302034753247283642513),(1342,1013423728363954336),(1344,67),(1345,3557179421),(1346,3691421725),(1347,8302025743848468627616),(1350,4026982448),(1351,77379554463065167384281233),(1353,34087612162065),(1354,8188182583),(1355,67077793439799),(1356,999917878962151559),(1357,1121528813736173783),(1358,1121515068901179590),(1359,9335137996365948010660),(1360,68725315854391),(1362,3691397142),(1364,68727060881463),(1365,139102583586856),(1368,138003609223383),(1369,9076811512391107272767),(1370,1013428677844263047),(1372,7584202769),(1373,139104865665144),(1374,8892375591354717569198),(1375,62129789599785),(1377,72845344589573134576918664),(1378,1819512527667970077),(1380,53330475188253),(1381,9445746396616225054880),(1382,1107986125593821247),(1383,65289927088805083517845558),(1384,139103523487844),(1386,12818284592),(1387,9335137994716412084412),(1388,968378385771675814),(1389,9335174032860353724600),(1390,13826056359),(1391,2751758353),(1392,7969961814929762754695),(1393,138005219909847),(1394,9076653869361650958389),(1395,8302025743848535490655),(1396,6510190624),(1397,118759604944929),(1398,3911115112678099664902),(1399,1121528813736091831),(1400,122602459422802),(1401,122056529264703),(1403,1139540462795194525),(1404,15101255751),(1405,3154452512),(1406,100067437764742),(1408,67103426629303556788863118),(1409,901179),(1410,123709958054086),(1411,85768752521269),(1412,369324308247527443),(1414,3691421741),(1415,8389435421),(1416,14832083004),(1417,1013428120571011113),(1418,68723637747741),(1422,8389402677),(1423,851277648030400656),(1424,279806487847956192647444668422),(1425,1139532214981402781),(1426,8191327264450965946406),(1427,13429734148748914237484),(1428,7674566190327542120583),(1429,55529028624425),(1430,15053020599040051101762),(1431,56631627259945),(1432,277331515939669825596911108140),(1434,6778749015),(1436,463901001544704022),(1439,136905774383158),(1440,9445746394417134674080),(1442,67077793103919),(1443,9076806988449306116159),(1444,53332622827552),(1445,811100),(1446,10846928735012546469897),(1449,8191336257911895769230),(1450,13503521121195059208270),(1451,131951059804241),(1452,110016824881920224040419396),(1453,68010194893611054184792209),(1454,9335178530961348853917),(1455,16980295782),(1456,62127776063527),(1457,2515298598550835422096582739853378),(1458,68727664771117),(1459,10256777048639016419346),(1460,999917878961823879),(1461,999917878961578119),(1462,70126147164355526617055312),(1463,309517049860838085356178350126),(1465,53332622811168),(1466,9335174030110970544343),(1469,109408789782566),(1470,72544109497576526230200526),(1471,16107036751),(1473,136349979033720),(1475,14966120535),(1476,8412679160296561352741),(1477,4026925103),(1483,262460819745340580137078677510),(1484,62129319977047),(1485,1823995786665541638),(1488,1008926177124515936),(1489,85771571437601),(1490,100066832932904),(1491,999917878961954963),(1492,1153060608667254963),(1497,827474),(1498,1008885488952336480),(1500,307041169819174327052021547036),(1501,68727664812092),(1502,36876037950913222093062188),(1503,495452590638030895),(1506,68727060881470),(1507,60480052248614),(1508,972895723924676649),(1509,62129655382057),(1512,463904850171043881),(1513,563012082741321776),(1515,56630687957060),(1517,1139530566855147724),(1518,119860794851527),(1519,77380587570808037050081478),(1520,62128917176382),(1521,14966300734),(1525,8191250685120124027015),(1526,139102583701558),(1528,68727060545581),(1529,15101255878),(1533,62129789599789),(1542,62129319895102),(1545,222108462866476),(1546,56629546901545),(1547,56631426146372),(1551,1842030525804879918),(1552,34088887230481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a155c21714e5 0x83c1058107095a 0x1bc1a180490316 0x1b14088876b04d6) (w 0x424520805509b2 0xaac137802b0216 0x1a9c11489a48317 0x42438582170316)) (q (w 0x4342a1418b84de 0x9f2155c229060e 0x15401542af938a 0x42438582ab0d4e) (w 0xf54036446d842e 0x2bcc0d4406d86be 0x12b61ef84ad0eea 0xb8409e894109cd))) (q (q (w 0xa40e582ff0336 0x12b4049808d0432 0x1b41a1804902d2 0x1842594049818a) (w 0x444226830701ca 0xac03780490ed6 0xaac35380a708da 0x424385818b0e6e)) (q (w 0x47426c86c5042e 0x42438582ab0d4e 0x9440594049842e 0x26d4416827b0076) (w 0x191c4ef862102e6 0x87452f403b85d2 0x1b646884e880c3 0x23634f83bb14ed)))) (q (q (q (w 0x182c502837712e9 0x16cc34086870f6e 0x1b9a072c5d30a4e 0x235c3824109891e) (w 0x72e2d1828c8317 0x2b645cb808304a9 0xb845d282e9007a 0x8dc0b482030b02)) (q (w 0xfb44e188f30be6 0x36438585470e26 0x80e01e8b968107 0x89c2b281e505fd) (w 0x20e109808283cb 0x62a10bc5f704d1 0x294386841f11aa 0x1c5c27b82170e36))) (q (q (w 0x2a1c56e418b8106 0x2e9408f8bf3088e 0x1c2c20d87b305c2 0x17c210bc719000a) (w 0x1c345dd844b1012 0x1a5a10bc5bf042e 0xafc17c878d1316 0xe740ff42378566)) (q (w 0x181a134c7070e26 0x17b42c0826103ae 0x128c5b9830704d2 0x9a64e187131316) (w 0xb542d5864d0211 0x1c2c38d86d905b6 0x2fc0d6410981b2 0x28b43f2428d831a))))) (q (q (q (q (w 0xaa414680730312 0x178c05185950ae6 0x9a4089869f0212 0x169426c82370bb6) (w 0x1c5c17082eb174a 0x24ec35d89c30e36 0x1c1c06c870b1442 0xacc13182d8846f)) (q (w 0x17c444d85bd0bc6 0x1c6c51086bb046e 0x28943e58ae2846f 0x14b411b870d0bf6) (w 0x85c06c871b0e16 0x20c38b84d10316 0x189408a89e08107 0x85e2fd84c48317))) (q (q (w 0x279a041c0830e21 0x195c21842378836 0x2d8c224899a84d3 0x1c1c146c92109aa) (w 0xaae1e487110a8e 0xf2423b847d0519 0xa3638885470e0e 0x159c2b181dd0c85)) (q (w 0x1c2424183c50ce6 0x151c20087070e26 0xf3453c869e86ef 0xe7604184730776) (w 0x77429582f70315 0x17bc1ce85670ac6 0x1c4c1bb8359085a 0xa3438685470e0e)))) (q (q (q (w 0x62e38884d10106 0xefc18d84cb16d9 0x140c0c5832f137a 0x1c442a3855d0106) (w 0x168420c87d28317 0xb8404e8ba485ef 0x11cc1cf8547075e 0x2762d084190e22)) (q (w 0x108c2608b5b0825 0x100423984830242 0x77432186730e1a 0x2ae42b385630d3e) (w 0x23438684190e26 0x62c20c809d1572 0x11cc268828d0e1a 0x23638885470106))) (q (q (w 0x27617289250e21 0x4862a382210d6d 0x62e3818b6106d5 0x62a0eec1210e21) (w 0x1c441ce818b8a8e 0x27404681dd0e1a 0x178c0fe88b4811b 0x1c6c2de836b0a5a)) (q (w 0x1c5c17589590bde 0x2763888553011a 0x75c35d826105b1 0xacc31282ff1592) (w 0x16f42bf85e304a6 0x1c1c38985ef0b02 0x31c22680e283af 0x4742d581030d76)))))) (q (q (q (q (q (w 0x7540ed82250d3e 0x1c4c17d8ae90c4a 0x31e17087070db2 0x44434f81090d75) (w 0x31c183810b0226 0x5a45bd40c78566 0x178c2ca82a91302 0x75c1708ba5018e)) (q (w 0x31e2e787111606 0x162c14080c1020d 0xf0c1a640c18b2e 0x75448080e3863a) (w 0xcb406180c1138a 0x3062ca89810882 0x1c4c08581a31275 0x89418241098e0e))) (q (q (w 0x26ac18041a38226 0x2b0c5ee88f083af 0x12c08382f5041a 0x126c08883530d76) (w 0x4240d1869f03ae 0xcb406180e30c4a 0x11cc3838713082e 0x17ac23e84770e22)) (q (w 0x11dc38386d90182 0x1c442ca858b0bd6 0x13ac41640c188e6 0x185a084c24f0646) (w 0x1f0408487050fee 0x38c50386210182 0x17242e58417065a 0x1b64389858b0b2a)))) (q (q (q (w 0x1c4420084730e0e 0xb62060c5eb0bce 0x2b2424c86bb1066 0x3042f182b30602) (w 0x11dc23980c70bd6 0x14b404e808308fa 0x912060c08d0e2e 0x2ac2063ca830b0e)) (q (w 0x304386899d0836 0x23438b808308e6 0x42619c86088183 0x4be23e844b025e) (w 0x68e42f8b2707fd 0x2a5427a8b4d06a5 0x454480839f0736 0x18e40d18455084a))) (q (q (w 0xb1c20686430d12 0x2b6208ac5bf0572 0x2e9427a825502d2 0xb3441a82e10bd6) (w 0xe9458141a38b7e 0x68a0edc7b71662 0x11540ed8709073e 0x4540d385c11052)) (q (w 0x274060871b025e 0x13443838713011a 0x20e38884010106 0x2364d481fd06d5) (w 0x1af204ec44b1335 0x4d438640c18106 0x2aac0608719014a 0x2392060c0830e16))))) (q (q (q (q (w 0x16fc06086bb0ae2 0x20c3858aab01b2 0x30653880d88107 0x2fcc1f980c30cd5) (w 0x1c2c2d084150fb6 0x1c2a08ac6bb0182 0x4be35d8a9b0182 0x122c388866d0e15)) (q (w 0x47c08a412f825e 0x1fec4144115825e 0x1c5a097c0830876 0x2a3c19685fb075e) (w 0xc04086869f17e6 0x68e002870b0836 0x2c140eec0c3020d 0x122438881a305c2))) (q (q (w 0x47c33380050e16 0x1c6c041846508be 0x1aec08a8719025e 0x131c1d58b048347) (w 0x117c3338489023e 0x1c2c20d808308ca 0x2c1438541fd800a 0xa2c2c7420d800a)) (q (w 0xcb438883af174a 0x7f42fd8717041a 0x12240d182c10836 0x1c6c232845f0cce) (w 0x1c64002870b025e 0x45604186bb022a 0x122420d8a991495 0x20c23384610cce)))) (q (q (q (w 0x4d438c412f822a 0x4bc3854135800a 0x182208ac115026a 0x154c4ac412f8062) (w 0x7f6609864b0347 0x8362d283f3082d 0x5441f4831d14b9 0x5dc4284225803e)) (q (w 0xe43e3417785de 0x10ec238424590a2 0x11bc26c808304c3 0xa3608a80830b9e) (w 0x2740fe879701c9 0x16fc414885f16ca 0xb04419409d934e 0x48458182aa81cb))) (q (q (w 0x127c23b87110a8e 0x118c2358667072e 0x10ec268828d0e36 0x45438683c90106) (w 0x3640e4870a8243 0x10ec24f8473051a 0x72608a870d0106 0xc6c273813d0c21)) (q (w 0x14b40e4832d069a 0xa3438d81210e2e 0x29ba090c0830876 0xd4c2798b4d0646) (w 0x16642658417065a 0x36438587110242 0x281431f8473051a 0x127c3898a070c42))))))) (q (q (q (q (q (q (w 0x1c3438380830876 0x91438285a5022a 0x199c1cb87130c12 0x1c2c38d846308d6) (w 0x20c21d828d01b2 0x260442887048243 0x38c1f2832d09da 0x17ac2f3812104a6)) (q (w 0x1c3421d849f08e6 0x20c3888553022a 0x38e14680d90e16 0x48645b88b90cf1) (w 0x11cc30480750062 0x1a7c1dd83970e26 0xd0409041c98796 0x1a7c24880750772))) (q (q (w 0x151407183bb0796 0x11ac33380d90e16 0xa3438d808308c6 0x13ba071c1150e1a) (w 0x17b42be857f1222 0x1c4c08441218392 0x118c2358667072e 0xd430441098876)) (q (w 0x484084835309ea 0x1c3421d871301c6 0x199c3888397022a 0x1c6c041846308d6) (w 0x10745ba40e3851a 0xffc2d982248213 0x184441981df10c6 0x1c1c38980e30d76)))) (q (q (q (w 0x1c34041843b09a2 0x26a418240e3822a 0x1c4c0888c13158a 0xc7432e857f058a) (w 0x1c4c43183e907fe 0x1c34041843b0b66 0x382090c707022a 0x32e0df80cb0222)) (q (w 0x4840658c131591 0xc74328865d0c52 0x218c1ff83eb07d2 0x10ec2d987070e26) (w 0x20e08a870d0106 0x32e18289931589 0x38c26c80830d75 0x38646c80d88107))) (q (q (w 0x10ec23488eb0e35 0x9a2071c0830e1e 0x29645d941158c92 0x20c387831f065e) (w 0x27ac21285ec8243 0x159c110851f0b8a 0x1c420dfcb030ac6 0x1c3c38381bf0a8e)) (q (w 0x122c53c41bf8106 0x1c3434f80e30393 0x6fc1dd83c9079a 0x20c387831f0242) (w 0x15f451985e281c7 0x1a0448a41218b7a 0x112409085290c8a 0xacc4c385cf0876))))) (q (q (q (q (w 0x1a2c21841fd87fe 0x137c26b86570afa 0x89622489b10c92 0x10ec11281210a51) (w 0x8964c385cf07fe 0x456294868b0229 0x135c418857d0892 0x892134c98709be)) (q (w 0x15f408a422583c6 0x136c4f8874b09ba 0x25bc16c8269044a 0x1c1c389898703fa) (w 0x20c387831f0802 0x1a6a08ac0a501c6 0x29b437942258bee 0x17ec092841b051b))) (q (q (w 0xcfc51742a98e36 0x195c0a780010036 0xfa41ae86490c6e 0x28ba0a7c58314c2) (w 0xd32155c3550732 0x25ba177c4850a0a 0x20c387831f0586 0x38c38b82a909b2)) (q (w 0x1c2a071c1150e1a 0x1c3208ac0e3026a 0x38c5558115014a 0x36403e86dc814b) (w 0xa32071c0a50d76 0x29c438d841b023e 0x38c38580a50d76 0x78c07e89b0822b)))) (q (q (q (w 0xef41e1874b130e 0x1c1c18f8831094a 0x44422680830e1e 0x157407ec0a50d76) (w 0x45407e870c826b 0x4d438640fd8aba 0x17ec36e871a822b 0x45407e80a50d76)) (q (w 0x29444b86ba81fb 0x208208ac0fd0e2e 0x20c387871b0ae2 0x116407e8717014a) (w 0x29605286bb0e36 0x29e409ac43b10ed 0x6fc1dd83cd0d3e 0xc7c38b83970912))) (q (q (w 0x1c34041870f01fa 0xa36071870b022a 0x6fa154c45f05bd 0x1c5c1e68ab90a9a) (w 0x3f4041870f063e 0x1c2c57c834c837f 0xc7c08a870d01c6 0x722041c0830e1e)) (q (w 0x6fc34f80830776 0x1c34052828d0552 0x1c5c071870b022a 0x1194400408381fa) (w 0x8403b81d2814b 0x184c325402186be 0x7141fe40779502 0x2b44071c31f07fe)))))) (q (q (q (q (q (w 0x1efc2a6814e81fb 0x115c0908bb30bde 0x136443b84330876 0x1f43b88775063e) (w 0x6445408ad105d2 0x7d207ec0fd0bf6 0x22c51483db014e 0x864353805f00e6)) (q (w 0xba418082ff021a 0xb6415986c5023e 0x1f407e800b0e4a 0x15e03e805681fb) (w 0xd601a803d145d 0xcbc33785cd0ee9 0x101c357845d0bf6 0xfa426b851706fe))) (q (q (w 0xad45d983ff0b06 0x2a0418f8a8304c6 0x92450885cf092a 0x1dc402b83b101fa) (w 0x1f40d2403d80fa 0x3f6352808280af 0x54c17382e300ed 0x26cc0cc82aa822b)) (q (w 0x135c0a081150456 0xfac1f4814714c2 0x1b145d983ff0b06 0x1dc418f80fd09b2) (w 0xec42e78a8100fa 0xf602b803d0106 0x15e03386f502c5 0x3f60c482f315b1)))) (q (q (q (w 0x20a08ac547117d 0x113436a41218e66 0x1439b41418896 0x1ddc3d8879a829f) (w 0x66603e86a682a7 0x9a20d2c5a702cd 0x82c14341bf863e 0x15e427c8767163e)) (q (w 0x5f44f283d90e9e 0x17c42f682e10a8a 0x2ea42de85c90b96 0x14b43758a2b0f96) (w 0x156439241c58bf6 0xc1c10c8579018e 0x11a40fc86c507a6 0xacc2fd852d0dd6))) (q (q (w 0x11cc0e288c48393 0x5f44f283d9042e 0x5f651585bd0b92 0x5f20e2c5fb0392) (w 0x20cc392417d8bf6 0xf4c08686a70816 0x11a423281f90d8a 0x1bac0e2817d0876)) (q (w 0x1cda0bec11f0566 0xba40e2c0490516 0x20c36286a71526 0x24401487688393) (w 0x102c03a876703a6 0x1bac08f80c70392 0x1b142c9846513f2 0x7e437d83d308d2))))) (q (q (q (q (w 0x5f42fd892315ae 0x13343a480b08053 0xbac2f7857f0b8a 0x2c0c47d8035172e) (w 0x15e428085450322 0x298428b81e30af6 0x15743b8803d09be 0xf4c1cb85fb0b9e)) (q (w 0xa43b68b5f099a 0x161c5d94035834a 0x246014876d1506 0x26fc0fc85170f95) (w 0x8645af80350e4e 0x1c94159831f060e 0xf439b828b01c6 0x1bac014876d0bf6))) (q (q (w 0x7e429987ca806b 0x1d9c010840b0e4e 0xd408686a707be 0x38c169872505ae) (w 0x1bac26c828b0d8a 0x1db401e8737023e 0xa0a010c5fb0052 0xb545c4828f0306)) (q (w 0x17943e58ba90dc6 0x11a43b686eb080e 0x145c26f8b5e806b 0x8404886c5006a) (w 0xc7c01e87370bf6 0x27f2010c0290eda 0x6ec0414035823a 0x2c60ac80828123)))) (q (q (q (w 0x20a063c96903a5 0x107451f405980b2 0x476417867a81c7 0xe9a0acc1b70105) (w 0xc0418382e50446 0x277a0becafb183e 0x6ee54a81b7874a 0x1aca0e4c5811136)) (q (w 0x620fac6a7000a 0x7d20fcc6950222 0xa0c2d1845b021a 0x21cc12a8055007e) (w 0xd92105c28b04d6 0xc7c26b8147182e 0x221c024876d099a 0x51e04180050726))) (q (q (w 0x85e55d8a710f5d 0x7d403787dd028e 0x82c4d0845b021a 0xc413588730686) (w 0xaa0a3c28b04de 0x28420d8765000a 0xa2c06289a1014e 0xac002873483eb)) (q (w 0xd9c3e8836d0eb6 0x28405e83610cfe 0x7d4005826f014e 0x51e26c810b028e) (w 0x7d61d68a71021d 0x8f4105c1f112a1 0x45439287830e3e 0xb844e2813b021e)))))))) (q (q (q (q (q (q (q (w 0x1dcc07e828502d2 0x1df40fa84010b4a 0x43435480a103f2 0x9543bf84d90d8e) (w 0x2c540828b0216 0x82a086c0a7028e 0x2714178871f0d9e 0x169407e82850e4a)) (q (w 0x1eca09dc2550866 0x169414282e10ca6 0x136414580310d9a 0x1b12105c4d9070e) (w 0x82c369841d096a 0x290409d810f0282 0x13640508ba303f2 0x51c005828b0216))) (q (q (w 0x4360868111014e 0x217a09dc0050d05 0x1f5421d82f90abe 0x51e08583bb098a) (w 0x24ca052c5fb0149 0x22c0e9876703da 0x106c07580cf12d2 0x29043f5810701d2)) (q (w 0x28c346805500de 0x1b8404f8123053a 0x41c074896883db 0x2fac02280550fd6) (w 0x107420780a3062a 0x1362105c09f0246 0x7b6370820b03da 0xb54298805512d1)))) (q (q (q (w 0x19c09180fb01f2 0x1cec4af85e281f7 0x136438080570d4a 0x1bc04580090dc2) (w 0x48c5948381070a 0x11e4041805500ce 0x1bc04580ff019e 0x3ec033812300aa)) (q (w 0x1b844258491010a 0x124404286e10a62 0x3a406340579096 0x1fac08386db019e) (w 0x1b845f6805703da 0x15e03780550246 0x15c04f80a30d19 0x11ac231808480af))) (q (q (w 0x33c3b3406f80ae 0x178c1748440810b 0x1a0c352867b0a5a 0x136404f80bd00fa) (w 0x17c041805b00aa 0x2160428094818f 0x1c40e9853515ed 0x1c606987670116)) (q (w 0x1c400983dd1651 0x15600580f900aa 0x19ec3f7856d0ba1 0xc6404184d90d4a) (w 0x1f42038c09f0146 0x27c05180c7017a 0xdb45ed8071010a 0x3e405180550a62))))) (q (q (q (q (w 0x1f6202ac00b013e 0x2c189407189f2 0x22e2d28acc810b 0x1a7402a843b0c21) (w 0x12a456f801911de 0x20c09e8761004e 0x19fc038852d09ce 0xd9c33e80850632)) (q (w 0x7f44b740278016 0x19ec18f80250cea 0x9e33e8309004e 0x19ec28b84df0d25) (w 0x11a44bd8a2b17be 0x106c5678a850032 0x19fc01386950bf6 0x19f41b68bdb062a))) (q (q (w 0x9e005836706c2 0x36202ac4911531 0x4cc21940718542 0x34e1458616818f) (w 0x2efa074c5071661 0x142441b40f98aa6 0x7b628387b681f7 0x2320fecaa101b1)) (q (w 0x153c317408d8402 0x82e09187f28403 0x782134c2c3076d 0x169420841e18b7e) (w 0xa1614d808284d7 0x20a143c4fd0105 0x8ec04142398472 0x5560aa80828477)))) (q (q (q (w 0x20a146c4fb0105 0xa44041429b89f2 0x8fe11f80828523 0x20a11ac2350105) (w 0x17c04142338466 0x17602e808280bf 0x20a147c28f0105 0x60c04142898512)) (q (w 0x6160c280828307 0x20a0abc1570105 0x61c041415b82b6 0xa5614a8082830f) (w 0x20a0d9c1b30105 0x6440c640838362 0x5960c88164831b 0x9020b1c19102c5))) (q (q (w 0x64428141b18322 0xa860c884fe8483 0x8b20c8c1910539 0x27541f1422d8aba) (w 0xdb40e78bda853b 0x19f4005836106ce 0x1b7c5108018839f 0xdb45ed85a509b2)) (q (w 0x9c005836106ce 0x94c14e40198cfa 0x1ee44e185f30afa 0x94e174831f0fc2) (w 0x178c57482d903f1 0x27c40f181351362 0xcbc36f858b0d26 0x1a340df851704a6)))))) (q (q (q (q (q (w 0x73c5d089870032 0x941848675063e 0xdb45ed807d004e 0x19f4005836106ce) (w 0x93c01d40198cf6 0x20b444e839f026b 0x213c60a81fb05d2 0x19d40b9819b0446)) (q (w 0x139c09e807d004a 0x14b427086930536 0x19f418c80850cfe 0x169439740258032) (w 0x9542cf85cb03a6 0x1da4012868d0b4a 0x9c04283190032 0xd9c1b68bdb062e))) (q (q (w 0x6633e800b06c2 0x2fcc5d0844b0139 0xd8418a83090cea 0x134400c836706da) (w 0x2c427240258d26 0x13940f98162804f 0xa142dc409d89c2 0x2740dfc5a1083a)) (q (w 0x10fc2f741cf8dd2 0x253434141e38aa6 0x14139868283e7 0x7e4481869483f3) (w 0x9409d41f98032 0x4ee00581f90cf6 0x6401289570cf5 0xa1c20f888c804b)))) (q (q (q (w 0x38434141f9850a 0x2c740e586e90d1a 0x7e434a82870397 0x6433f813b0eca) (w 0x1074527868284a7 0x19fc0fc869504a6 0x94e09d87650d26 0x107c3418a4f0d29)) (q (w 0x4ec3b28693083a 0x274161811c84e7 0x6414982990d1a 0x4ec3b28319010a) (w 0x72c34a408584a6 0x19fc04285bb0bfa 0x9cc09d87650032 0xc5418b8a9c810b))) (q (q (w 0x9cc09d87650016 0x13dc33d81f3023b 0x94c0b9867f010a 0x72e09d87650d26) (w 0x2cd43ad844b0d29 0x4740e586830d1a 0x21427b867b0032 0x47633f813b0eca)) (q (w 0x21427b84750cf5 0x94c08e80190cfe 0x8c200cc13b0eca 0x8140e440859352) (w 0x47613b827b049e 0x12941cd85c101b9 0x47209dc4a101bb 0x16fc1748a950a4a))))) (q (q (q (q (w 0x49e0938948823b 0x7262d2828f0505 0x2cb2082c0730209 0x72e25284a308fa) (w 0x125c0f9c7030c49 0x8c62df844f08fa 0x74a129c5510f9d 0x542139c23b046a)) (q (w 0x182c05986310006 0x1f0c15a82bf0c2a 0x9dc0bd826304ca 0x62001c24904ea) (w 0x3600b8013001a 0x9f200bc4190dfd 0x69c3bc4265830e 0x3141c48018853b))) (q (q (w 0xaae04f80188553 0xaaa16cc05f0189 0xaae48f80c515c2 0x6fa16fcb690319) (w 0x5a44fb41bf851a 0x151c3eb874108e6 0x7760ee840e85c7 0xb9e40c89d1075d)) (q (w 0x63217ac28d11a9 0x96c2a58281041e 0x13640fa86c6841f 0x31402c897083eb) (w 0x23d436388cd060f 0xc2614280d907ce 0xc4e0488afd02b1 0xc56143823b0121)))) (q (q (q (w 0x138c013838b04fd 0x1164475877b051a 0x166c12e84d90d8e 0xc543c1800f038e) (w 0x9b2013c28500b2 0xa3404881e910ce 0x25343bd41e9850a 0x63c02c802703d2)) (q (w 0x10041d6877d02d2 0x9e39c81c301b2 0x63e143823b0365 0xba40c78c0d0f05) (w 0xa143be8739004e 0x2634146877a804f 0x63c3c186030b6a 0xc520c7c5a30efa))) (q (q (w 0xb845e28783017a 0x63c0c386950676 0x1df419a8285004e 0xc2406c8401075a) (w 0x63e43380d8804f 0x7d20f4c1830c19 0x7a439c8401031e 0x1dea12ec6ef004e)) (q (w 0xa1c1468783071a 0x28400c805902b2 0x63c12e80d9050a 0x9fc157873884ff) (w 0xa14377802704ba 0x976531877a804f 0x9f44e2827f82ae 0x4f43be86ef0e72))))))) (q (q (q (q (q (q (w 0x33c03c8018855f 0x1e60818107019a 0x972067c81d01b1 0x4f43be80cf0162) (w 0x9fc0f440cf804e 0x4f40678739055e 0xa143be86ef004e 0x4f40ad825c804f)) (q (w 0x2f5a067c0270efa 0x1994354831b079a 0x1e0c14680910472 0x562081c77d062a) (w 0xa1c18a815b83d2 0x40c0ad41e9850a 0x1e0c3d2877b051a 0xa143be86ef03d2))) (q (q (w 0x40e067802700ba 0xa343c187a50ef5 0x33c0818313050e 0x1df4013800900ba) (w 0x13c0cf4027850a 0x40e20081f4819f 0x20f20adc3a91671 0x1614126824b0286)) (q (w 0x1d344ed826304ce 0x9c3be83350efe 0xeba013c1030586 0x1e1a081c5470256) (w 0x9e2008027075a 0x4ae174813902c1 0x9e01380050f09 0x15d200fc01f0fd9)))) (q (q (q (w 0x28400c4143857a 0x7d602c805d03d3 0x68a126c28715b5 0x1a943bd41a385d6) (w 0x514226861084bb 0x27c460b8a5a84ff 0x242157c4cd09be 0x61401f81d302aa)) (q (w 0x119422f800c830b 0xc262448904857b 0x156c52281b10af1 0xc5601781628363) (w 0x13a218cc6f91065 0x6ca191c29b0162 0x14dc2bc4185830a 0x22b418041b387b2))) (q (q (w 0x229c420432f84c6 0x14ec0ab84e28677 0x16402e8018867f 0x5560aa871e8687) (w 0xd6614481870ee5 0x55614482d702a9 0xd72144c0270ed5 0x305c21c42d7926e)) (q (w 0xc266831f04be 0xd7e1248a1b04bf 0x4ea1b0c1d90d09 0x1a8a09dc2c30896) (w 0x133a037c6bf00de 0xa3c0624365884e 0x1221b6c05f06d7 0x1d40064377852a))))) (q (q (q (q (w 0x50c0748268870b 0x224418d806c8287 0x9a611a809080db 0xe1e0ac80470625) (w 0x5221c4c3430189 0x2a042268a21067a 0xce44364149933e 0xe2e108818c867b)) (q (w 0xefc026833306a5 0xaa648f82a88733 0xc121c5c0430715 0x3a21cdc6f1021a) (w 0x3a62ec85d708aa 0x284a1cec04d0bd1 0x213c56243a58446 0x231c22980dc8753))) (q (q (w 0x2b0a06ec1110592 0x267c1f043ad8246 0x1eb21dcca35076f 0x4ec3d483b91096) (w 0x28d43d483b68277 0x5ec4c08742876f 0xd1c01884f3068a 0xffc3048b4b08e6)) (q (w 0x113444f84a50b66 0xfc41b487990da2 0x2a0409d83b70f52 0x61c40884168277) (w 0xeda1a0c5a50682 0x23460f43479502 0x299c6098301060a 0x2ba41ae865d011b)))) (q (q (q (w 0x1e643cf83971316 0x1b421a3ca81068e 0xd1c00643b78952 0x1ea41f0413b8276) (w 0x2a0409d8373146a 0x1e643cf808c868f 0x262c23e835d140a 0xee61b9879f1502)) (q (w 0x8e416a888903a5 0x48c04a87ad0466 0x10ec225805f00ce 0x128c25083bb16ae) (w 0x2c09d83470772 0x2a041f08a34812b 0x4ec1b987a9076e 0x16040424095812a))) (q (q (w 0xc7c182821f0302 0x304c15a87c30642 0x23453381ff0862 0x1964574898b06ba) (w 0x10045038a050c66 0x11f45748a810aba 0x142454a8690810b 0x216042808d8a1a)) (q (w 0x21dc53381510c21 0x281c30480010c66 0x21424b847d15d2 0x21604a808d1502) (w 0x27a460989ad0609 0x128c1de8a670cba 0x2704046cae91316 0x24a042ca81010a)))))) (q (q (q (q (q (w 0x25608c83ad070a 0x221a09dc05f047e 0x5462868509152a 0x2b0c04a83d70019) (w 0x210c2f24181847e 0x1a8a0ffc2b305fa 0x99202bc74700ae 0xd1e005828f0cd2)) (q (w 0x2c051809f0049 0xa3c2b98347070b 0x12542d3860500ae 0x44c58e843b0932) (w 0x1eb43eb879c868f 0x44c02b828f068e 0xd1e24c843b163a 0xd7c104817f1045))) (q (q (w 0x218417480390be6 0x270c1248aa50fda 0x96c05180188073 0xa3c2d282650502) (w 0x8260c3838482ff 0x152c1a188650105 0xbc444d82730412 0x15c147817f05c2)) (q (w 0x12644e08039068e 0x2c7408984010876 0xc401242098016 0x2c04f80a30c12) (w 0x10040a882090b66 0x7c0034025810a 0x9145b3861f07fe 0x7e00882491502)))) (q (q (q (w 0x17bc104c9010d95 0x77c15a857f063a 0xfec1ff861105f2 0x2a0424c84771066) (w 0x223c2f941df8222 0x2714572425b8bda 0xd1e00581d5057e 0x2a0421e84490411)) (q (w 0x82612d89c30222 0x20cc1fd82f90f71 0x16940ef83470412 0x9408887f90d7e) (w 0x126400f41df810a 0x44436682e90072 0x77c01280850802 0x13c18783fc804b))) (q (q (w 0xd341aa83730662 0x22da01cc31b0656 0x58c039849116fa 0x2c40287df0b56) (w 0x57c195809c810b 0x18f423584910b56 0x4f456f86b1010a 0xd4358415f8016)) (q (w 0x27140f5856b0922 0x139444c884d0636 0x12543a1884b02be 0x2c8c042415f8016) (w 0x1cf428b84e309c2 0x8b44018bcb0d5a 0x94120815f0792 0x21624a85a70c0a))))) (q (q (q (q (w 0x7dc4e280f310ad 0x30c083810105e6 0x212c0f584911302 0x22942cc8743022e) (w 0x4120afc00b0b26 0xb54079849105e6 0x212c2ee85df03d6 0x2f2c356873d0a2e)) (q (w 0x22941e4822d1006 0x2c24a85a70c0a 0x94042859302be 0x21624a85a70c0a) (w 0x138c270802f0071 0x11dc21e842e805f 0xc3c2e389d7054a 0xc74190852b1306))) (q (q (w 0x290c278819706aa 0x2fec28b802f0996 0x151c03086b71242 0xf242688a81067a) (w 0x213409e8894805f 0xe604e831b0656 0x1eb42a383c90c45 0x2c7401280850f3a)) (q (w 0x200c352878880c3 0x1e64597878e810b 0x1860128061010a 0x1902017c5cf005d) (w 0xbe19e802f0282 0xfa415d831d03e5 0x20cc1ff85b30afe 0x1b2c22682cb10c6)))) (q (q (q (w 0x90454083c9005e 0x78c312402f8b4e 0x15fc1f482bb063a 0x16cc41983ff1696) (w 0x1e6422682cb10c6 0x184540802f0da2 0xbe0128401110e 0x2cbc364844d0c81)) (q (w 0x9fc3c44085867a 0x2143c7409d8d96 0x184017809d165e 0xbe2008887004a) (w 0x186123808b1135 0x29a41cf82070c49 0x21c15a82bf06a6 0x1441e58a0915d2))) (q (q (w 0x44c11488c906de 0x2dc248812c810b 0x2c08c83d700ea 0x40420480f0810f) (w 0x1bc24883d700ea 0x23bc3a386a300ae 0x10044438b1d010a 0xbc0128a8101ae)) (q (w 0x634023898080df 0xa04141847305e6 0x16942ca85970ae6 0x12640be8b2c808f) (w 0x276c480408b88fa 0x270c12d8449087a 0xd7204ec08b011a 0x11dc1e1849b02fa))))))))) (q (q (q (q (q (q (q (q (w 0x844061865481e3 0x3ce2d282f3020e 0x4161a6839d06a5 0xce420b85e913e9) (w 0x11dc0788105065a 0x4662d9801108e6 0x278c096c1750c11 0xbec096415f8cba)) (q (w 0x127c1e1815f12ea 0x16cc08c808d1386 0x155c0064119813a 0x1d2a043c0871096) (w 0x2d404d412d828a 0x8142c083c10bd2 0x14845aa84310c4a 0x195c06489db04b6))) (q (q (w 0x18b4313868f13c6 0x10f4596865d0c92 0x23424e89c30892 0x2c2204dc8870116) (w 0x18ac30780b50192 0xc841fb804d0c2a 0xd341a9864b0c8e 0x276c12d83a10aaa)) (q (w 0x270c24e809b110e 0x221c21e808b011a 0xc405183168137 0x8341f283f90bd2) (w 0x3c4082832d082e 0x2c2d2847308ee 0x68409f89e8816b 0x18241e0804d02da)))) (q (q (q (w 0x3264e1865d13c6 0xbec1a5813f0341 0x17144ba898710fe 0x23424f83c30192) (w 0x26c00885b3016a 0x221c0128a810232 0x35c017855d0802 0x21a017c06f0b4a)) (q (w 0x464365406f8016 0x2a0425486bf0b4a 0x940178401110e 0xc3424e8352805f) (w 0x6540c98c1f060a 0x218404587ed0a26 0x2a043d4896105d2 0x12743da40878892))) (q (q (w 0x17cc0ca808d01f6 0x218404587ed013a 0x15744b0815105d2 0x945408401010e) (w 0x21e224843d005e 0x21c20082e9003d 0x914361402f805e 0x5444b082e90a26)) (q (w 0x18942a68562810f 0x74c2f181d50a2e 0x165c12c818305aa 0xb94170828104fa) (w 0x6f2046c00b05d6 0x112421e8be10cba 0xbfc2a78c1e8137 0x2f8459682d70be6))))) (q (q (q (q (w 0x27624c8449087a 0x2064356841d06d9 0x26c08581130932 0x2a04200826f110e) (w 0x112421e843b011a 0x100413788870b4a 0x2e0a046ca810792 0xb744c487350682)) (q (w 0x212c0bf82f305e2 0x12540468605016b 0x7ba046c28f0016 0x107407181170686) (w 0x2d2046c08d0f56 0x38c1c440b58016 0x32608b841d050a 0x38c1a181170189))) (q (q (w 0x272082c28501e3 0x26c04ec49912ce 0x4fe06487448233 0x4fa08cca810232) (w 0x2343d4811905d2 0x23406487aa811b 0x26e174809a811b 0x17ca064c2870211)) (q (w 0x426174847d0aaa 0x307c31283bd0395 0x46641182bf0f82 0x4fe359821f0609) (w 0x2cc04b83430302 0x10040bb884b022e 0xba4124827705d2 0x4640848b2d0c4e)))) (q (q (q (w 0x23406487630f46 0x602084c43d0892 0x44c359805f1096 0x32408481138216) (w 0x2340648745011a 0x466170817e8213 0x4fe08c806f027d 0x5163d18c1f0601)) (q (w 0x57e23e85510be5 0x57c596813f0289 0x1e8c08481190f36 0x44c04680c90ec6) (w 0x1aca046c08d0192 0x4261dd83cb0276 0x466046844d0da5 0x4ee1e788ef0189))) (q (q (w 0x4ec5028c1305cd 0x1b24071814b0686 0x112420e81bf050a 0x1b4436586cd0d82) (w 0x23408c80c9089a 0x23422587ae811b 0x186420e80f08193 0x96414040f18282)) (q (w 0x46600589c503a6 0x234064844b01e1 0x3262b78a0c811b 0x232078c56f0e89) (w 0x4ee3d5879b1006 0x1bc359808b1411 0x113436987630f46 0x112c3d7813b011a)))))) (q (q (q (q (q (w 0x22e046879b01e2 0x3c620e82930555 0x1cf404d82e90139 0x1134365811701e2) (w 0x22c3cc87550f2a 0x2a7c18a84e08137 0x18ec2968a2b0b26 0x1aac0e186a50f12)) (q (w 0x26c2fb844d0d96 0x112c046843b0f3a 0x3c204dc00b0116 0x15bc3a1409d822e) (w 0x1b4209dc803013a 0x234226813b1006 0x15a09dc09b0116 0x13dc2b788810ad6))) (q (q (w 0x10ec2fb8b7501ee 0x2bbc0644057883a 0x15e02b81e700ae 0x107407b856f114d) (w 0x4ec02b81410bee 0x234225808b0136 0x22e138877c80af 0xbdc00683d90f4d)) (q (w 0x23620c80170bfa 0xb9a04dca8707dd 0x233407840c985d2 0x35e06b856f0e72) (w 0x15c20e81050116 0x41621b84be81ef 0x83a07bc6f701ed 0x1df2007c5a1001e)))) (q (q (q (w 0x45c18340d781ae 0x15c20e80d7050a 0xf541ed800c81af 0x208c44086608277) (w 0x241c085b1039e 0x23741a28bdd10e6 0x105426184c10b32 0x168424587db17e6)) (q (w 0x49407884190586 0x3dc1e3843b011a 0x462004c0d700ae 0x250413e833f0306) (w 0x156c3b381b2811b 0x1cc40d885cb03a6 0x14cc1ec80a5144a 0xecc2fc8017001a))) (q (q (w 0x15bc35f40a58016 0x2dd427b825c81af 0x1ce414982e281ef 0x3dc3c1813f8ade) (w 0x3de3be83c7083a 0x6fc3bd831f12dd 0x1b1c22c82c101ee 0xf6422c887a81ef)) (q (w 0xbdc052800d078e 0x107421d80170bfa 0x122c082401781ee 0x35c54287430a8e) (w 0x29620e85f90262 0xb8400788cd0551 0x1b4406b8bc50526 0x10ec05283c708b2))))) (q (q (q (q (w 0x3e00b80f7083a 0xb0441187ff078d 0x3e00786cb08b2 0x13341098a430e11) (w 0x1b2c36686d10d92 0xf1c22c844308aa 0x7e414281bf0266 0x2454080f7001e)) (q (w 0x342004c0570802 0x3e1f887d30b16 0x17fc2f180f305a9 0x5e00589e70b2a) (w 0x3ac5ae88670f5d 0x1d140618ab10202 0x341ec838f002e 0x130c26088dd001e))) (q (q (w 0x49420d848b17e6 0x243c2843b002f 0xc2400640a580ae 0x122c2fd821514da) (w 0x4a416c40d18836 0x21cc45e828e81e7 0x1d1420d811f11ba 0x103c3d582c11046)) (q (w 0x1cb406a40f78836 0x103c07b810b0982 0x1b4c21d80d10916 0x243c2841b014a) (w 0x11643d7405780ae 0x2405286d300ae 0x15e11989628013 0x7b2052c44b0f59)))) (q (q (q (w 0xffc2ea83e9063a 0xe2c56c40d187f6 0x35606189810b3a 0x1c9207bc00b05a9) (w 0x2c1b341058016 0x4ce00589c48253 0xb720a2c00b0621 0x2c158414b8016)) (q (w 0x58e00585aa82bf 0x23fa0b6c00b054d 0x2c3b341758016 0x34e00580d282ef) (w 0x9ca03cc00b00f1 0x2c0c2417d8016 0x2c0406a81068017 0x2e9c2d287d3023e))) (q (q (w 0x30e58280c30836 0x13a402e8abd0655 0x4cc11d81570122 0xa3c14d808d05e6) (w 0x24072408d8a5a 0x26443b240d58da6 0x25a404980630756 0x40442a8409019a)) (q (w 0x45c2488075006a 0x3dc444814a806b 0x27b439a806700ae 0x1acc425805f006a) (w 0x21843fa87af02d2 0x45c3a282e9163a 0xa3c05a403581aa 0x11c43d7405781aa))))))) (q (q (q (q (q (q (w 0x2401a805700bf 0x200c30287850f56 0xd63c287ab0f36 0x15e062809f0685) (w 0x44c42581090949 0x2402f80d50012 0x15bc037874480c7 0x243f186b301aa)) (q (w 0x1e6c004806300be 0x2e0a01ac785006a 0x106c00b878100aa 0x2ad200bc03501aa) (w 0x122c0ee40358836 0xc745f0862480bf 0xfec1ff82b507d2 0xba44b089db1066))) (q (q (w 0x143454b888680c7 0x1be581820280cf 0x1292049c2e103b9 0xd0c142841d15d6) (w 0x5c00483c901c6 0x2d443b878e816b 0x2d600b81bf0012 0x1e0c06482e30e71)) (q (w 0xa1420e80b50efa 0x11c41e340b5802e 0x288c06ac495018b 0x2d420e85a1050a) (w 0x18a05ac0170012 0x18e2b78a810f2a 0x27639e809d0d95 0x272084c12301e1)))) (q (q (q (w 0xf2403181cd1006 0x18c09f877c80c7 0x2d045ee4063883a 0x2c1a04ecbf3122e) (w 0x44e25d879d04e2 0x17e404ec11f0139 0x772091c2f7083a 0x44c245811f148e)) (q (w 0x44e00b80b5083a 0x122c08f80f10185 0x18c09180d48187 0x18e0048017016a) (w 0x1e6206ac12f0031 0x23bc078412f8ade 0x1d0c07287e30da2 0x1d0a078c783025e))) (q (q (w 0x18c07881130186 0x18e05a80170012 0x1d1c35a81090da9 0xa1414385b8816b) (w 0x1e22061c41d0b42 0x3c61748bd1025a 0x13dc07886a511cd 0x1e72078c0c30aba)) (q (w 0x4261748bd10976 0x2dd408484710e8d 0x3c6061841d01e2 0x11c407287e30169) (w 0x3c41498a3704de 0x27205ac41d0b42 0x39620a841d0bfa 0x2dd427b8b2f0ef5))))) (q (q (q (q (w 0x30c062877d083a 0x5c03180b501ca 0x14f41ca40098012 0xbcc53e401780d6) (w 0x1ae55d87ae80c7 0x189205ac22b0735 0x153c05a82e5108a 0x16fc438891307ea)) (q (w 0x16c19340b58792 0x1ddc46980d880b7 0xbcc21a40c58012 0x314161806a81e3) (w 0x1cc45d406b8012 0x426606879a818b 0x5e034801700f1 0x1d14004818f0eed))) (q (q (w 0x1e6004821680d3 0x61c13e82e10211 0x243bb828f1706 0x1eac03c86d300d2) (w 0x55c53187908213 0x4cc11d8083027a 0x1b4c5c1818704fa 0x4243cd828f0182)) (q (w 0x426004877700d2 0x1640608b830da5 0x42600487770212 0xf9c1fc8a270bd1) (w 0x4b6123865e8227 0x1e6c0a98547095d 0x1b4c092807d0bfe 0x1ddc08487ab0182)))) (q (q (q (w 0x98403587850012 0x4be004877701b2 0x2e0a03cc0790da5 0x27c1b48b5300f6) (w 0x18c2468145038e 0x1ac3c28079024a 0xb0c1148ad500d2 0x424004877701b2)) (q (w 0x14bc4fd801680c7 0x4940b8873507b2 0x4bc0048777066a 0x5e03c806b0f0a) (w 0x1dda03dc99901b1 0x5a09ec009170e 0x1ec3c8805100c6 0x1ddc11480d908ea))) (q (q (w 0x1e6c084813d0012 0x1ddc06c82c31622 0x8f409340178012 0x27c0b1805b00ca) (w 0x1a403c83e715e2 0x1acc3cd80090eee 0x4bc0358785002e 0x1b445cc86ca802f)) (q (w 0x16e41286c480a3 0x2402d89ff00a1 0x16e02d877880c7 0x11ec03183630f59) (w 0x59a02dc00900b6 0x44402d800900fa 0x240b3802700a2 0x260c10e83d080a3)))))) (q (q (q (q (q (w 0x24060816680b7 0xf1c3f380c680c7 0x4c406b4065892a 0x12541e380650d96) (w 0x1960318051002e 0x1a63658aa90da1 0x1b243ae80f30d31 0x1afc148841f05ea)) (q (w 0x144032801700d2 0x250a028c0630da2 0xb941d1847f09aa 0x8ac3d88bc505d6) (w 0x1b4436086cb00d3 0x18c362806500a2 0x3640d240518012 0x19600b800900c7))) (q (q (w 0x24144806b963a 0x494142805680f3 0x14403c80c1883e 0x4b414140c7802e) (w 0x67c23881691396 0x2cfc0f782930096 0x4940c783a30e7a 0x1443ca8929083e)) (q (w 0x31c4b2822b00f2 0x1942df8a81002e 0x194034800902ce 0x240b38a81018e) (w 0x29044a2807a8097 0x27c05180190552 0x107c0c787430526 0x243ba80c1024a)))) (q (q (q (w 0x1e400b80510096 0x1461ee800c8097 0x32032c1e10e41 0x132456583d9090e) (w 0x36422c88cd0986 0x12c2fe843b02ce 0x1ac1448017083e 0x11c406c40178012)) (q (w 0x2600b800902ce 0x5e08f8a4d0355 0x17b2025c2930b46 0x2d2034c54d08fa) (w 0x2a0416188290932 0x1892034c5bf00d2 0x170c40c405b80b6 0xbac4ca83bf078a))) (q (q (w 0x1c74133406b8316 0x80c2784079908e 0x150403c407b89de 0x265403d40798a8e) (w 0x1ee2a385810b0a 0x197205acbed0e8d 0x11441688a051692 0x22c36540c18222)) (q (w 0xacc4bb408b8f3a 0x5bc1758bc6818f 0x8c442f40d78aa6 0x25643d989750402) (w 0x19616180648213 0x1de2093c2cd0285 0x272010c2890042 0x1694559409d94da))))) (q (q (q (q (w 0x22c1608c20825b 0x3cc356812d0ac2 0x4b620d8a81051e 0x1cf44338a850115) (w 0x4b63be876f025a 0x2652097c28f00ad 0x1400441318afe 0x11542218328827b)) (q (w 0x2c742df8a810bb2 0x4f43b882e90586 0x12141298126827f 0x2eec3b88a810e12) (w 0x50e16181e10b7e 0x1c240a184850205 0x115414787711502 0xb0c5dd85d90886))) (q (q (w 0x1dbc09f87370b7e 0xb345de413f827a 0x176422a8443027e 0x16fc161876f1502) (w 0xc342fa413f827a 0x112460f8901140a 0x7c41187c1029a 0x1dc454089750006)) (q (w 0x1dbc1248a1b161a 0xe09e82e9048a 0x15fc2e289bd1771 0x1dd43df88190afa) (w 0x1dc454080030042 0x2a14174876f027e 0x108402b4003827a 0x12542548433022e)))) (q (q (q (w 0x2d414782430b4e 0x7e004813f0006 0xe7c5348079026d 0x2a0403581030fae) (w 0x1dd42a38b030ee2 0xc05a828f0042 0x4f43b7813f003e 0x7e00480250007)) (q (w 0xc122840104bd 0x4b412482e91436 0xc2008151003e 0x15e044809c804b) (w 0x122c0ee82e105ce 0x1d1c39c841b023e 0x100400f812d004a 0xb8404d40258006))) (q (q (w 0x10ec46683290916 0x1bb41bf82cf0836 0xb0c45487391052 0xc2008a8110ce) (w 0x9447c801f0b7e 0x16943fe8342804b 0x20a035c003004a 0x25c40c381c90a1e)) (q (w 0x45c097841b051e 0x1e0a03cc003004a 0x1e411d8239176a 0x4bc20d8133017a) (w 0x4b4012811702fe 0x1e60018401003e 0xa3c1b5810b065d 0x22600180250b4a)))))))) (q (q (q (q (q (q (w 0x2245708a3d0685 0x169414786c70582 0x1e400f8003004a 0x233416080888137) (w 0x9404d806b06d6 0x2343c1406b803e 0x1f04131877b00f6 0x25bc1a38787063e)) (q (w 0x106c36382c1059e 0x7c096807900d6 0x9bc44385a5051e 0xe0018401004a) (w 0xc35f856f0d95 0xd5c1b2830a803f 0xfac008866307fa 0x19c41ad80871656))) (q (q (w 0x219c5428513183e 0x9244b0856f05d2 0x100454087390efe 0x96004802f0006) (w 0x4a017c02f0011 0x11ac035c609072e 0xacc57b85e30876 0x35c3c187210a5a)) (q (w 0x1a943bd844105ce 0x276c01880650f0e 0x2e2a03cc0031502 0x2d1a03dc0030436) (w 0x18403c8263018e 0x279c0d684730efa 0x11ac352877b0a72 0x276c01880650f0e)))) (q (q (q (w 0x100413788871502 0x21d402a800d0006 0x3f40af40618b4a 0x11ac03085950b3a) (w 0x194006877b0f0e 0x25c401880550d4a 0x100413788871502 0xc4ed85a510ea)) (q (w 0xd4c50e877c80ab 0x111431280618666 0x1343728833063a 0x2a0c03d85851402) (w 0x276c02a86c70582 0xc540802f0f82 0x1004012826f110e 0x1894026806080ab))) (q (q (w 0x276c18e8a01088a 0x1ec41985850496 0x2a041608a830dca 0x118c035404d8006) (w 0x186018843b08d6 0x276c540807b0e41 0x6240af406b8006 0x1e6140827d0b2e)) (q (w 0x1e4179804702bd 0x1dec032878700c2 0x25c44ed86a50062 0xbc02686c7017e) (w 0x9bc2d2888700aa 0x10040018a81004a 0x341ec85fe804b 0x169c46e84c30982))))) (q (q (q (q (w 0x122c5f9841b0012 0xe3c0758b5d001b 0x2ac4009810108ce 0x2fcc245800f008a) (w 0x27c0518019006a 0x3e012841b024a 0x7c54282cf0e8d 0x10ec18c4013801e)) (q (w 0x4c2d287d3001a 0x9408f800f0836 0x42c2883c801b 0x276c541873d012e) (w 0x2a1400c806b0f82 0x247c00f80410582 0x2a042d381910f9a 0xcb408f800f0836))) (q (q (w 0xc0a8802517e6 0x232a009c0090802 0xab40838ad9076a 0xaf200acba7002a) (w 0x9ac09d80f500ea 0x1cb40558023002a 0x2e9c11b87d30b3a 0x106c00680130b4a)) (q (w 0x122c08f8bf3001e 0x27c094400d804a 0x1f3448f887316d6 0x2d7a007c41b0916) (w 0x90c00680030ade 0x34004814f001a 0x24006814f10ce 0x5601087748027)))) (q (q (q (w 0x19dc078401f801a 0xacc07b88c90d4e 0x45c00682890006 0xc54080848047) (w 0x252012c00d0512 0x172c01c81770ada 0x1fbc2f180bb0b26 0xbe296800315ee)) (q (w 0x3dc01181330189 0xd42011c11705b6 0xf5c05b813301da 0xbc2358bdb00ea) (w 0x82c051802315ee 0x45c01281990842 0x2400687710b4e 0x1a941d840238a5a))) (q (q (w 0xc0098023004b 0x343bc84330012 0x1dd44018b5e8047 0x1de401182890006) (w 0x3414484a9001a 0xeec573878c8047 0x151c4a18abf0a2e 0x11a409280030456)) (q (w 0x2431a8002805f 0x145c2c984b68063 0x9044a1802f0072 0xc11585a70726) (w 0xbe0518009001a 0x3bc45b85110031 0x121c07f813b019a 0x3dc099816300e6)))))) (q (q (w 0xc40cc802f05b6 0x1254010801f0026 0x343bc8433024a 0x2400680250046) (w 0x111402d40258006 0x1b94419839906f6 0x92c49889db1642 0x7c0128a830582)) (q (w 0xc5408023092a 0x49a00fc00d0ee2 0xb0c0f08829089e 0x1db2011c01f09a2) (w 0x340018023103e 0x34144801f0586 0x47 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,434216),(2,991319),(3,1769950938648330244),(4,983093),(5,574460400068223070638363279400),(6,1761333),(7,1013428126007689373),(8,753683),(9,1490997),(10,963838497495187542),(11,616568497099221843618423038130),(12,9798992004),(14,37936372719621),(15,8322203701),(16,1085485166262747222),(17,123152819208245),(19,15033172055),(20,9335137994716412035158),(21,117656737464372),(29,18611443550924110667646004311422763049),(30,1139536065151549495),(36,1031441974760751156),(37,9187528011130089169074),(40,1085487370991157393),(43,626465669925717555815520141366),(44,9195020328),(46,9195003944),(47,1013428677844123808),(49,16711860348),(51,62129588461654),(52,453123837479753733323520024609),(54,8560320664684242632764),(55,272378847796684326289291935783),(56,6510272544),(59,2150079035656135283372299070357508),(62,2072663),(63,67103426606785558652010638),(64,8275532637153536987395295413813292),(65,6789194543930004275240),(69,68176566812700),(72,8560118009300698333224),(73,999917878961766463),(78,1153060607929024727),(80,1204276),(82,1135039055009685597),(83,1089588),(84,62128782958640),(88,125905154768936),(96,1824016129711423517),(97,136905372655656),(100,972895724596158519),(101,122105418770077888763133981),(103,26391030841349),(104,309521886191364397971056115756),(105,135253286379572),(106,657598120477818958),(108,1015895),(110,68725986836509),(111,136349911851128),(112,6510272567),(113,16711868563),(114,136905372737751),(115,1008923974744916054),(116,309521886191364380377527730220),(121,1013428675763380264),(124,56631627276335),(125,277332120254960645426268094510),(130,139100905914420),(132,309519165886895811077291327532),(134,12281348129),(135,16912449588),(137,32040334663445857005879302),(138,62129319690278),(140,1107986675685245100),(142,4612190477667524861974),(144,1031427681042202664),(145,139104932864215),(147,4612190476566335496238),(149,4612163456067411869751),(152,7583981615),(153,12819292332),(154,18611443550924110667632491313517396009),(156,68727060529207),(160,138548934877277),(163,77379554490037280816373793),(164,34156065550755546179829789),(167,117659958976566),(168,876630),(170,1139511322648936488),(172,8560118003803140194344),(173,463918594066292758),(174,125905692565556),(176,37783064411067312673112124),(178,1026915284114505769),(179,14362280022),(182,12819341489),(186,74356280539203979342659716),(190,132503634845736),(195,100616522227752),(206,138555177050236),(209,8389451823),(210,16711860310),(211,8389492796),(212,62126568210473),(215,56630687752233),(218,11073790050),(219,33854018585813373099032620),(220,2150175605558407404426253778100253),(221,302091223272145661583155380268),(223,136904567349288),(224,307041168527758110209454997532),(226,1031441968183820340),(232,8389607453),(235,4161118240),(237,18611402986109135232007232859446558764),(240,8389099567),(242,62129789452333),(244,8993669172),(246,277331515718263861816842534956),(250,9194340392),(252,136905372737576),(253,60480052191273),(254,5839118391),(255,77380587498691610012000289),(256,37783101327077308130410554),(257,262464748901864310168371920935),(274,1139547611097391156),(282,132503030849576),(287,132503030603816),(289,16913186940),(294,9335174032860353331240),(298,12282388532),(299,12550823988),(306,855785096552177704),(308,72846340749790158718566440),(310,846777896962129972),(316,819717261098401833),(318,104465954168998),(322,16711622696),(324,15034138720),(325,12416639028),(326,136904835899432),(327,12416639016),(330,12415565864),(331,100061867073590),(332,16711622708),(333,132506789388328),(334,1135024761089998908),(335,4612194985665668923458),(336,131957033566249),(337,16107003945),(343,307042983466207710021530714178),(360,53332421115933),(361,139100906020916),(367,8191327264455731241001),(371,972895724596158526),(374,7382458423),(375,8389255236),(385,508940846780096529),(393,70124486759212918510764072),(401,8892393618947298459688),(402,2535581006945598112343154783273004),(404,309517049897745089800708833342),(411,3911137633424411607046),(413,819740901672493110),(420,418868853897297949),(423,807167736395668423811933470726),(428,968374534258720808),(430,15053020595190753755202),(432,62127776178221),(440,68727060684848),(442,20771337609744868921481371175398768672),(443,1031441968183803944),(446,269902968493020949617033273388),(449,8255184973),(451,70125040170552226535768104),(452,972878685320396840),(454,8389533797),(456,563012083211083824),(461,6752071343057685315625),(466,68722496970784),(467,1842030525603495980),(468,122105418954725473485463581),(471,62129319755838),(513,62129319895095),(518,1842040974185308206),(519,122060287959238),(532,8389492795),(552,53331481591837),(557,136353804419100),(570,68726255165481),(576,2150098843603716486599099780579332),(585,9445746394409080692769),(595,127558718603428),(597,9335178524913900683425),(600,9076811512392852226209),(618,309519165997544756919495245870),(620,1286196),(645,7181492262),(650,753669),(657,68727664844877),(658,68727664844845),(726,309519166071403799054708613166),(729,6510313551),(768,2474716443951557249836198843138103),(773,1751958533056086060),(782,3350793),(786,262470492037476332793191841836),(814,14942340130748496445506),(817,224307217989731),(845,140754200223796),(848,846777896961876020),(859,62129789739056),(875,135805257162916),(884,136904768675892),(886,8389353532),(894,9187564042126735638712),(906,454916894853013536),(911,846777897297674292),(913,1121531562716569652),(916,1022420481855488052),(917,9335137994716411568180),(919,135252212572212),(953,968375087236694068),(978,62129320009815),(980,16107004001),(985,8389378110),(988,6308913214),(989,14905446623357140467741),(991,67077793439806),(996,135252682399796),(1009,6510313489),(1012,25994340339658275512434692),(1018,62128917037073),(1025,62129319977001),(1031,13429788191944442880044),(1043,62126568054816),(1044,8389361724),(1045,136901613240372),(1046,3691397158),(1050,68727664525357),(1068,136901614297140),(1070,463918595878346759),(1071,8389492828),(1076,8855464076159572877366),(1077,62128917282848),(1083,827484),(1088,125356539945014),(1089,14831730756),(1091,7181353014),(1093,76473745600599484609200182),(1097,6778650694),(1102,51681207705638),(1105,122602056810528),(1107,819740900598718518),(1109,1026906483659120720),(1118,62126433837088),(1120,118759605018760),(1127,8191327264450965594153),(1131,8389378103),(1132,68725987008567),(1138,68727664508957),(1147,827428),(1149,60480052568102),(1150,8389099549),(1152,33551491928950896100589612),(1156,8389353540),(1157,972878685790273671),(1158,62129320009766),(1173,56630687973398),(1178,8389435483),(1185,62129655570480),(1196,8389509182),(1197,1135007172124975158),(1198,138548934918205),(1206,62128917086216),(1209,508963389520142377),(1210,6510305342),(1212,136905372737719),(1213,138003206561990),(1221,6510305312),(1222,62129320009798),(1225,3691388975),(1227,8254840870),(1233,68727060865084),(1235,8389361723),(1238,6308634671),(1243,68723168116765),(1244,8389435469),(1245,56631425687559),(1246,56631426277455),(1249,770107),(1251,67076719501344),(1252,8389091360),(1254,118761685827679),(1255,6778658893),(1257,67076719501374),(1281,68727664812061),(1282,14942340134597927993410),(1286,1135007168165814326),(1292,53331616104480),(1295,140754200223928),(1296,6510329885),(1309,53330005270545),(1312,118759605018759),(1319,6913007703),(1320,9445854497302611009720),(1324,62128715882575),(1336,1024029),(1338,53330340929565),(1344,67),(1350,4026982448),(1355,67077793439799),(1359,9335137996365948010660),(1364,68727060881463),(1373,139104865665144),(1378,1819512527667970077),(1380,53330475188253),(1396,6510190624),(1397,118759604944929),(1398,3911115112678099664902),(1405,3154452512),(1410,123709958054086),(1415,8389435421),(1417,1013428120571011113),(1418,68723637747741),(1426,8191327264450965946406),(1430,15053020599040051101762),(1434,6778749015),(1442,67077793103919),(1452,110016824881920224040419396),(1455,16980295782),(1457,2515298598550835422096582739853378),(1458,68727664771117),(1463,309517049860838085356178350126),(1471,16107036751),(1484,62129319977047),(1485,1823995786665541638),(1489,85771571437601),(1497,827474),(1506,68727060881470),(1508,972895723924676649),(1509,62129655382057),(1513,563012082741321776),(1520,62128917176382),(1521,14966300734),(1526,139102583701558),(1528,68727060545581),(1529,15101255878),(1545,222108462866476),(1546,56629546901545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xc16180691179 0xa2400f87710026 0x49a009c023001a 0x20a422a81e108ea) (w 0x8e00f80030586 0x8c115837109a9 0x11540f0832905ca 0xb0c14e88290886)) (q (w 0xc5408013092a 0x7c2e7800d0ee2 0x233a001c009000a 0x2b140dc400988e6) (w 0x4e2a381fa801b 0x1b2a00fc0030449 0x1a011c6d11006 0xec30f8223019e))) (q (q (w 0xce412780990166 0x30542a9882d04f6 0x2a040fd855102e6 0xc1bb400785d2) (w 0x27240dd88d6804b 0x7b2017c5bf15f6 0xc0e2403186f2 0xe600186e8806b)) (q (w 0x7a201dc0030529 0xb4c01682350016 0x2a7c1918729020a 0xc14d80b10a5a) (w 0x166445184168017 0xe1c11f8ba3094e 0x1b5c22580590122 0xc26c829b0162)))) (q (q (q (w 0x6402e8312805b 0x2c4050802d0083 0x2c08780030536 0x2e00180250076) (w 0xc12016c1110291 0x44453a80c10752 0x11617487990da2 0x151c3df838316c5)) (q (w 0x1b2a023c3c917c2 0x25d40228047005a 0xf245b1402d85d2 0x151c08882d108a2) (w 0x1cf435f87430b66 0x13440a8802d114e 0xc00584d91502 0x283409c80a4805b))) (q (q (w 0x1362023c5cf1052 0x2a5c022404d8006 0x16fc414895b12ba 0x112c3d485cf1502) (w 0x2e005802d009a 0x2617480090f65 0x1eea016c151000d 0x1b2a022c1110182)) (q (w 0x2bec0064055809a 0x444060845105a2 0x17602686be80b7 0x1574016406180b6) (w 0x1e5402286ca805b 0x2a0400184d9005a 0x37426c86be805b 0x1960018a81021e))))) (q (q (q (q (w 0x1afc45385b300b5 0x2a04016873f009a 0x269c100402d8016 0x16e225885f12b2) (w 0xae408480a501a1 0x16fc02389d3106a 0x43c15184d105d2 0xdf2023c0031502)) (q (w 0x2f2c1b081ff0876 0x2f8418280698792 0x114368822b0352 0x11c24a8605009a) (w 0x2c17482a31502 0x15340304047805a 0x1cfc3a1822b0d6e 0xb40058a81008e))) (q (q (w 0x29c05080d48017 0x9a4082402d8006 0x2a7c020872900b2 0xc05880a10536) (w 0x1004070814e808f 0x3843a240618016 0xc2005c00b00c2 0x271c25084a508ee)) (q (w 0x1ba406c83768063 0x8a030c003051a 0x7c3cf804d008a 0x59c030810f1502) (w 0xc00585a701b2 0x114415888a808b 0x116001800b021e 0x13dc37480e10091)))) (q (q (q (w 0x1ae001800b0532 0x1240358a4f0e79 0x2c27b82990dd2 0x180c34d40498006) (w 0x1243a180e102ce 0x169c24a80450b9e 0x182022c0030016 0x2c02282e9104e)) (q (w 0x112c43580448093 0x13401140498092 0x1142ae800b037e 0x169c06c81670222) (w 0x287a011c0490016 0xa642ae84950c06 0x3840b340498006 0x11400585a70092))) (q (q (w 0x6fa011c0230b9e 0x8c022800b04f2 0x1245cc81668093 0x2c2d380230e7a) (w 0x107c37e400b808a 0xc14a80468047 0x11e001826c808b 0x29a024c0030141)) (q (w 0xc12a40618006 0x1ce001825680d7 0x1c7a03ac00302b9 0xc39140798006) (w 0x216001810480f7 0x1a82043c0030381 0xc34d40898006 0x256001872a811b)))))) (q (q (q (q (q (w 0x43a04bc0030ee5 0xc06940998006 0xae001802a8137 0x216204fc0030515) (w 0xc14c40a18006 0x29600180b08147 0x1cba053c0030219 0xc0fa40ab8006)) (q (w 0x2ce00181208163 0xd6205ac00302a9 0xc3e440b78006 0x2ee17483488007) (w 0x9444de89bb15d9 0x9d444e85850b0e 0x864041816904f6 0x2f617484450176))) (q (q (w 0x2b140088b9b07fd 0x5ec0418219151a 0x2c9205fc16902f2 0x9d444e858508e6) (w 0xec17480bd017e 0x13436880b1014a 0x1143c1879f0836 0x2640058a81004a)) (q (w 0x1dfc003404581b2 0x17ec20d809c800f 0x3640108007013b 0x8602280990016) (w 0x843c18b130ee9 0x8606c800b008a 0x294363845900d9 0x129c2cc84b0808b)))) (q (q (q (w 0xe1c20d890b0dae 0x124020805902b2 0x116a036c0a50076 0x1140fc806d14e2) (w 0x5f403980470566 0x12402080590122 0x294005803b009a 0x1a020c0210536)) (q (w 0x1e020800b004e 0x154441688350269 0x16fc17481fb0aa6 0x1160b9850b000a) (w 0xff2023c0a30df9 0x2bc0568405066e 0x107c49587a3066a 0x2b4089406d87ce))) (q (q (w 0x7f422c815b10ba 0x11c02687a308b6 0x1140b383e700da 0x8402080071626) (w 0x8e0518022800f 0x10340d386ed03b5 0x115401640418102 0x154c5bf88350082)) (q (w 0x16fc17487b312b2 0x11e3cf8a8109a2 0x1b614686d700f5 0x1e00380470041) (w 0x86003800b0ef9 0x364014809d0131 0xb1c0db40298132 0x5843d989590572))))) (q (q (q (q (w 0x1ce026895c808f 0xba42e7879502c2 0x1c01080291502 0x17c2003c0070f32) (w 0x23f2010c5c5084a 0x1154068402992b6 0x1ecc41a85510082 0x17a020c5bf12b2)) (q (w 0x2640d1804105c2 0x2a042688095024a 0x1ce43a1841b0e7e 0x15a02fc0070016) (w 0x1c00587390836 0x15c014809880af 0x1cf4003805f0d7e 0x8c3a24029800e))) (q (q (w 0x1ce43a18029029e 0x452003c00b000e 0x1df405880bd017e 0x29401d804d0d8e) (w 0xba4003877f1502 0x161c24040238016 0xadc28a83fb0022 0x13436380bb058a)) (q (w 0x2a04011822b0352 0x2c17480070efe 0x158c40783f88047 0x182c1e2831d0d02) (w 0x171419881790c4a 0x1efc1d781150afe 0x151c17682e903ca 0x1c0a88a8109a2)))) (q (q (q (w 0x2ec01640298802 0x8bc07986ac805b 0x296202bc03b0836 0x2ec01683fb0152) (w 0x544014808b00ae 0x8c20080070016 0x2aa40e880548053 0xa4016c5bf000e)) (q (w 0xfec09880768053 0xb1406d85150022 0xc140a8808b056e 0xba411580130352) (w 0xa400384010016 0x5ac4cb8b4480ab 0x741a7405785d2 0x94403b8001009e))) (q (q (w 0x2f2c100842b0b12 0x10340a3865b0cc6 0x6a45f883050572 0xdc4284854f08e6) (w 0x169c4ac85ff0f66 0x10042ae8a8109a2 0x8ac17485cf0046 0x1542df8029152e)) (q (w 0x28c0074001800e 0x26dc3cd86cb0236 0x1542df8a970002 0x8c01480070456) (w 0x90c0318aba8003 0x40028024801f 0x74201879a803b 0x1b40008007004a))))))) (q (q (q (q (q (q (w 0x2d7a00ec023014a 0x400e82430026 0xb9a000c02d000e 0x122c20d873d0126) (w 0x439c8007023e 0x1bc08a40078016 0x1afa005c547075e 0x3c2df804d03a2)) (q (w 0x60008007029e 0x1e03080490031 0x61c132816d0105 0xa3c052800700b2) (w 0x462007c0010166 0x2ac042807900ea 0x26400085a5013e 0x8e1708002803b))) (q (q (w 0x16fc225803110bd 0xa602686c6804b 0x134407482c9004a 0x2bec4e483a50b7e) (w 0x2a040078001014e 0x8ac011839a804b 0x3c00085a5004a 0x27c0ba8b04801f)) (q (w 0x42d2806b00c2 0xc02482e117c6 0x7400780010b4a 0x7602680de801f) (w 0x8e04783d700a1 0x3c000826f0069 0x364002801c804b 0x1c4144402d804a)))) (q (q (q (w 0x3c0538a510bfa 0x401680a10b46 0x5c03d4031804a 0x1c43c18017883e) (w 0x168c053806b0062 0x94000802d0142 0x168c03580168063 0x21aa00bc0010142)) (q (w 0x112c0188001014e 0x5c144802501b2 0x2b22000c02d001e 0xba408880c10196) (w 0x21c07d82ec801f 0x400786c8802f 0x264c1578016804b 0xc040eb8ae91432))) (q (q (w 0x3c1748975060a 0x12643dc4017863e 0x9400b88771766 0xdf200bc2e9009a) (w 0x112c5b285d513a6 0x2a040a880170b7e 0x2d641fc401785d2 0x273c32e86871102)) (q (w 0xb4451084a508fa 0x13445386bf0222 0x5c39d80650b9e 0x5e0008a8102a2) (w 0x1ee2012c04d0d91 0x845d9857f0c02 0xca2010c2e908ae 0x84014402d9372))))) (q (q (q (q (w 0x43bf877b10ee 0xa649a802c8043 0x5c010c0210e71 0x6c47b40179502) (w 0x2cb401b861d00a6 0xc7c43b889312da 0x1341e4800f0d92 0xba43fa8be102a2)) (q (w 0x1a404c402d8002 0x8ac0d4805b060a 0x2a042ae8605005a 0x25d400b8be102a2) (w 0x13419d402d85d2 0x2a040108017005a 0x862248714802f 0x1f8a016c1d9010d))) (q (q (w 0x26b40164031889a 0xc044e18a210f66 0x1ac14082e1060a 0x1a016c0a70b4a) (w 0x27c0164007816e 0x20a415c8374805b 0x1fa01ac44b074a 0x10c0e380b907e2)) (q (w 0x640b2840f082e 0x214030809b00f2 0x27c05580970092 0x26401bc0010b4a) (w 0xb4239847d006a 0x1c57d898b009a 0x9bc44380a71502 0x123c011402d802e)))) (q (q (q (w 0x59401f804303e2 0x12404480790032 0x1b1c58a8099006e 0xacc3c186a9009a) (w 0xc0410c822b0452 0x25c1708007060a 0x1694035809f0006 0x5c0168001014e)) (q (w 0x13400786c4802f 0x5c3b587710e92 0x9f40c3802a801f 0x37404c80b50266) (w 0x1d2404f804d0d8a 0x11f4502800c8047 0x8402686c501ce 0x1db43a4802315f6))) (q (q (w 0x1dac053898b0ee2 0x5c00787370002 0x32007c0c3001b 0x692007c00f034a) (w 0x340078603011a 0xf2402688aa801f 0xa142d0824d0f1e 0x230435840178002)) (q (w 0x1b4420e80310162 0x10745754021850a 0x1adc110800a8047 0x146c28e8a051826) (w 0x32418f84d70946 0x2a0420e80b10046 0x841e48547099a 0x19c14285a1049a)))))) (q (q (q (q (q (w 0xa142d0824d0042 0x3400781a5002e 0x2304356400b809a 0x1b2c20e80310162) (w 0x340d282850016 0x1c39c400b809a 0x1e0c3be841d0192 0x2c14285a1049a)) (q (w 0x1e006800f034a 0x62005c0a30019 0x28ec34c8a4100c2 0x1762007c5bf1406) (w 0x1eca00bc09912b6 0xc170809b139a 0x3c04c85bf002e 0x504071841d0b42))) (q (q (w 0xa8404685f70132 0x2c02680010072 0x262005c00d000e 0x1dec3c1801f161e) (w 0x2c02686c7001a 0xa8401c400b8002 0x1c005855d001f 0x169c0b38001001a)) (q (w 0x2e06c8007801a 0x992006c00711b2 0x29c2504017851e 0x34225847b052e) (w 0x1a005c0070016 0x274003c00b004e 0x43c7876d0017 0x1e4c03e80010f26)))) (q (q (q (w 0x154c020400d8002 0xba43c5875112b2 0x9200fc001001a 0xba400f81610592) (w 0x4006878b0ea2 0x29c58a8024803f 0x42d2800305c2 0x1db400f873b001a)) (q (w 0x7e002800d8002 0x25e40fc81af0e75 0x1e440008789000e 0x43c7800d003e) (w 0x47c0248388801b 0x1c00fc41b0076 0x2f2404e87988043 0x26401080070836))) (q (q (w 0x8e0038495002a 0x184255890b0031 0xdc04b897b010a 0x27c05580490136) (w 0x2c3a185a5009a 0x8c01080070836 0x1c24a8099002a 0x1c24a80288017)) (q (w 0xba43b8800d002b 0x963b880148047 0x5e17080170055 0x8c0a7800d004a) (w 0x8e0058a810042 0x20b400d80330fd1 0x6e0b5819f0336 0x24023811d0436))))) (q (q (q (q (w 0x5440058a8105d2 0x54400a4009801a 0xbbc484835c802b 0xb941d388811372) (w 0x16fc292801505d6 0xb7a012c00102a2 0xa0c17087b308e6 0x169404f80030156)) (q (w 0x94003841b00d6 0x2a04003841b0012 0x2600680230016 0xbc08e82fd0035) (w 0xba4022812b008e 0x2c2df85251502 0x6e006802302a2 0x5a447d89351201))) (q (q (w 0x54170827d0ede 0x29c04f89c91372 0x1494004801b029e 0x2c2df800d1502) (w 0x48c04e87aa8013 0x3a005c0070132 0x2c010801d01ca 0x240b38001000e)) (q (w 0x362005c0050013 0x2e0058009003a 0x2fb2007c0010079 0x130a00ac001007a) (w 0x11cc20f811f1106 0x241f3831f11ae 0x3400580070bfa 0x2cd422c805c8037)))) (q (q (q (w 0x1c00a819d0036 0x2c0048401001a 0x2c4bc8006802b 0x23943684015802a) (w 0x148c07c804d16de 0x1e7c3af800d11ae 0x5406c85bf0f32 0x12c03d40098012)) (q (w 0x168c0358007083e 0x540048743001b 0x2e00980098016 0x1c24a801f0116) (w 0x17404c8007001e 0x145400880768027 0x2ec0a882c5056e 0x8ac17480570352))) (q (q (w 0x1c007801f0012 0x1cf2007c0130132 0x1cdc5f9832d131a 0x24003800f0e76) (w 0x124c180400f8002 0x4600387b31052 0x173c0048aa900e6 0x17fc003841b05d2)) (q (w 0x4e004855d0b9e 0x217c00ac54f0b59 0x1dc428c8959053a 0x2a0417480130eda) (w 0x4004800f0b9e 0xa7c00a81a68027 0x1574443886910be 0x40078a810012)))))))) (q (q (q (q (w 0x12ac485400f8026 0x26c00c8b0512f6 0x12404b808500c2 0x1c20d85a50156) (w 0x160c0da4013813e 0xc7c15983fd00f2 0xc0445e80168033 0x27c05380090032)) (q (w 0x400780130eda 0x153419286c88027 0xb2415c82c70a9e 0x134170801112b2) (w 0x1c20d85a50006 0xa7a001c0010012 0x146414e885f002a 0x221c54080090eda))) (q (q (w 0x4c04c800f04de 0x17fc04c80030002 0x3c13788870026 0xe54080090aba) (w 0x439d800b0f11 0xe4150801e8017 0x169c0b380090aba 0xe00080070006)) (q (w 0x2439d8aa90f11 0x364001400f8002 0x1600280028023 0x4e00187a50011) (w 0x1e4200ac9430e79 0x440048005071a 0x107c07940018002 0x1b2c4ae83030d5a)))) (q (q (w 0x2400382e90026 0x1600885cf0076 0xbac17282270405 0x26345e28bd3121a) (w 0x3c002873f0e7a 0x240088001009a 0x153c2a68324800b 0x8ac00a4007858e)) (q (w 0x2400180d90a32 0x1a007c0050016 0x25cc4d183910f2a 0x36428c8429001e) (w 0x24002822b0016 0x40068a810006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  intro h12 h28 h32 h36 h42 h44 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h106 h115 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1133 21),Z2170,(R (R Z3313 u96 96) u127 127)⟩,⟨Z353,(R Z1390 u75 75),(R u63 Z2399 63),Z3810⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2697 u100 100) u115 115),Z4014⟩,⟨Z962,(R u101 Z1932 101),(R u57 Z2925 57),Z4136⟩⟩,⟨⟨(R u65 Z62 65),(R u32 Z1191 32),(R (R Z2270 u100 100) u106 106),Z3425⟩,⟨(R u76 (R u74 Z488 74) 76),(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩,⟨(R u79 Z812 79),(R u42 (R u36 Z1727 36) 42),Z2768,Z4037⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u121 Z3028 121),Z4155⟩⟩,⟨⟨(R u65 Z118 65),(R Z1229 u96 96),Z2333,Z3506⟩,⟨(R u76 Z610 76),(R u32 Z1512 32),Z2483,Z3947⟩,⟨Z896,Z1809,Z2802,Z4060⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,(R u57 Z3111 57),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z247,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2359,Z3665⟩,⟨(R (R Z694 u10 10) u142 142),Z1553,(R Z2588 u122 122),Z3986⟩,⟨Z929,(R u101 Z1890 101),Z2863,Z4096⟩,⟨(R u21 Z1082 21),(R Z2058 u100 100),(R Z3207 u122 122),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨(R Z379 u136 136),Z1422,Z2413,Z3817⟩,⟨(R u79 (R Z776 u75 75) 79),Z1659,(R u37 (R u21 Z2716 21) 37),Z4021⟩,⟨Z979,(R u101 Z1936 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1199 32),(R u37 Z2284 37),Z3446⟩,⟨(R u74 Z502 74),(R u85 Z1478 85),Z2463,Z3909⟩,⟨(R u76 Z821 76),(R u42 Z1732 42),Z2777,(R Z4043 u115 115)⟩,⟨Z1022,(R Z1983 u167 167),Z3083,Z4159⟩⟩,⟨⟨(R Z139 u75 75),(R u57 Z1239 57),(R u42 Z2340 42),Z3522⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1516 32),Z2487,Z3953⟩,⟨Z900,(R u36 Z1822 36),Z2812,Z4083⟩,⟨(R u85 Z1064 85),(R u36 Z2028 36),(R u121 Z3137 121),(R u85 Z1064 85)⟩⟩,⟨⟨Z291,Z1325,Z2371,Z3690⟩,⟨(R u74 Z702 74),(R u63 (R u32 Z1560 32) 63),(R Z2593 u122 122),Z3997⟩,⟨Z936,(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4100⟩,⟨(R u85 Z1104 85),(R u57 (R u42 Z2070 42) 57),(R u63 Z3227 63),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1167 85),(R Z2219 u75 75),Z3322⟩,⟨Z403,Z1429,(R u79 Z2426 79),Z3825⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),(R Z4027 u115 115)⟩,⟨Z989,(R u101 Z1940 101),(R u121 Z2938 121),Z4145⟩⟩,⟨⟨Z88,Z1205,(R u101 Z2304 101),Z3488⟩,⟨(R (R Z533 u12 12) u15 15),Z1496,Z2468,Z3914⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),Z2792,Z4047⟩,⟨Z1036,(R u101 Z1995 101),Z3096,Z1036⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1251 57),Z2344,Z3560⟩,⟨(R u79 Z648 79),Z1525,Z2541,Z3957⟩,⟨Z906,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4087⟩,⟨(R u85 Z1073 85),Z2035,Z3166,(R u85 Z1073 85)⟩⟩,⟨⟨Z332,Z1355,(R Z2381 u106 106),Z3749⟩,⟨Z706,(R u79 Z1591 79),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4002⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z2904,Z4127⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2255,Z3328⟩,⟨(R u1 Z420 1),(R u76 Z1436 76),Z2439,Z3896⟩,⟨(R u79 Z805 79),(R u101 (R u65 Z1704 65) 101),Z2764,Z4031⟩,⟨Z1001,(R u37 Z1959 37),(R u121 Z2942 121),(R Z4150 u115 115)⟩⟩,⟨⟨(R u1 Z102 1),Z1220,Z2325,Z3500⟩,⟨(R u76 (R u74 Z604 74) 76),(R u32 Z1504 32),Z2475,Z3942⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),Z2796,Z4056⟩,⟨Z1040,Z2009,(R Z3102 u122 122),Z1040⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1274 121),(R u42 Z2348 42),Z3645⟩,⟨Z681,Z1545,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3982⟩,⟨Z924,(R u37 Z1875 37),Z2842,Z4092⟩,⟨(R u21 Z1078 21),Z2051,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1078 21)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,Z3765⟩,⟨Z721,(R u32 Z1609 32),Z2686,Z4008⟩,⟨Z954,(R u37 Z1908 37),Z2909,Z4131⟩,⟨(R u85 Z1112 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3302,(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1140 21),Z2188,(R (R Z3314 u96 96) u127 127)⟩,⟨Z370,(R Z1391 u75 75),(R Z2404 u15 15),Z3811⟩,⟨(R u79 (R Z773 u75 75) 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2698 u100 100) u115 115),Z4017⟩,⟨Z967,(R u101 Z1933 101),(R u57 Z2926 57),Z4137⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u32 Z1193 32),Z2276,Z3427⟩,⟨(R u76 (R u74 Z496 74) 76),(R u21 Z1458 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u76 Z814 76),(R u36 Z1728 36),Z2770,Z4040⟩,⟨Z1016,(R u37 Z1971 37),(R u121 Z3029 121),Z4156⟩⟩,⟨⟨(R u65 Z126 65),(R Z1230 u96 96),(R u42 Z2335 42),Z3517⟩,⟨(R u76 Z611 76),(R u32 Z1513 32),Z2484,Z3948⟩,⟨Z897,(R (R Z1812 u100 100) u115 115),Z2803,Z4061⟩,⟨(R u85 Z1060 85),(R u36 Z2022 36),(R u57 Z3112 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z284,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2365,Z3666⟩,⟨(R Z695 u142 142),(R u32 Z1554 32),(R Z2589 u122 122),Z3990⟩,⟨Z930,(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4097⟩,⟨(R u21 Z1083 21),(R Z2059 u100 100),(R Z3209 u122 122),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨Z400,(R u76 Z1423 76),(R u79 Z2415 79),Z3820⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z4024⟩,⟨(R Z984 u115 115),(R u101 Z1937 101),(R u121 Z2935 121),Z4142⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R u32 Z1200 32),(R u37 Z2287 37),Z3447⟩,⟨(R (R u74 Z510 74) u106 106),(R u85 Z1481 85),Z2465,Z3910⟩,⟨Z830,(R (R Z1760 u100 100) u106 106),Z2778,Z4044⟩,⟨Z1025,(R u101 Z1985 101),Z3084,Z4162⟩⟩,⟨⟨Z141,(R u57 Z1242 57),(R u42 Z2341 42),Z3524⟩,⟨(R (R Z644 u5 5) u15 15),Z1517,Z2488,(R Z3954 u115 115)⟩,⟨Z901,(R u36 Z1831 36),Z2813,Z4084⟩,⟨(R u85 Z1066 85),(R u36 Z2029 36),(R u121 Z3138 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z293,(R u74 Z1331 74),Z2375,Z3742⟩,⟨(R u74 Z703 74),(R u63 (R u32 Z1562 32) 63),Z2607,Z3998⟩,⟨Z941,(R u101 Z1896 101),Z2900,Z4124⟩,⟨(R u85 Z1105 85),(R u57 (R u42 Z2074 42) 57),(R u63 Z3231 63),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1169 85),(R Z2220 u75 75),Z3325⟩,⟨Z404,(R u76 Z1430 76),(R Z2429 u127 127),Z3854⟩,⟨(R u32 Z797 32),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z4028⟩,⟨Z990,(R u101 Z1941 101),(R u121 Z2939 121),Z4146⟩⟩,⟨⟨(R u1 Z90 1),Z1214,(R u101 Z2311 101),Z3491⟩,⟨(R (R Z534 u12 12) u15 15),Z1500,Z2471,Z3915⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1772 36),Z2793,Z4048⟩,⟨Z1037,(R u101 Z1996 101),(R Z3099 u122 122),Z1037⟩⟩,⟨⟨(R Z162 u12 12),Z1256,Z2345,Z3602⟩,⟨Z654,Z1533,Z2548,Z3958⟩,⟨Z908,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4088⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,Z3178,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1358,Z2382,Z3752⟩,⟨Z707,(R u79 Z1596 79),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4003 u115 115)⟩,⟨Z945,Z1905,Z2906,Z4128⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1187 32),(R u76 Z2256 76),Z3352⟩,⟨(R (R Z429 u10 10) u137 137),(R u76 Z1440 76),Z2444,Z3898⟩,⟨(R u79 Z807 79),Z1712,Z2765,Z4032⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u121 Z2943 121),(R Z4151 u115 115)⟩⟩,⟨⟨(R u1 Z103 1),Z1221,Z2329,Z3501⟩,⟨(R u76 (R u74 Z605 74) 76),Z1506,Z2476,Z3943⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,Z2797,Z4057⟩,⟨Z1041,Z2011,(R Z3104 u122 122),Z1041⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1277 121),Z2349,Z3651⟩,⟨Z687,Z1546,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3983⟩,⟨Z925,(R u37 Z1879 37),(R (R Z2858 u115 115) u127 127),Z4093⟩,⟨(R u21 Z1079 21),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1079 21)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3769⟩,⟨(R u79 Z766 79),(R u32 Z1614 32),Z2688,Z4009⟩,⟨Z956,(R u37 Z1910 37),Z2911,Z4133⟩,⟨Z1129,(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58) u170 170),Z3304,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1142 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3315 u96 96) u127 127)⟩,⟨Z373,(R Z1392 u75 75),Z2409,Z3813⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2700,Z4018⟩,⟨Z968,(R u101 Z1934 101),(R u57 Z2927 57),Z4138⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u32 Z1196 32),(R u37 Z2278 37),Z3428⟩,⟨(R u76 (R u74 Z497 74) 76),(R u21 Z1461 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u76 Z816 76),(R u42 Z1729 42),Z2771,Z4041⟩,⟨Z1020,(R u37 Z1972 37),(R u121 Z3041 121),Z4157⟩⟩,⟨⟨(R u65 Z127 65),(R Z1232 u96 96),(R u42 Z2336 42),Z3519⟩,⟨(R u76 (R Z616 u75 75) 76),(R u32 Z1514 32),Z2485,Z3951⟩,⟨Z898,(R (R Z1814 u100 100) u115 115),Z2806,Z4062⟩,⟨(R u85 Z1061 85),(R u36 Z2023 36),(R u63 (R u57 Z3117 57) 63),(R u85 Z1061 85)⟩⟩,⟨⟨Z287,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2369,Z3668⟩,⟨(R (R Z697 u10 10) u142 142),(R u63 (R u32 Z1557 32) 63),(R Z2591 u122 122),Z3991⟩,⟨Z932,(R u101 Z1892 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4098⟩,⟨(R u21 Z1085 21),Z2064,(R Z3210 u122 122),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1157 85),Z2217,Z3320⟩,⟨Z401,Z1424,(R u79 Z2417 79),Z3823⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨(R Z985 u115 115),(R u101 Z1938 101),(R u121 Z2936 121),Z4143⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1201,(R u37 Z2290 37),Z3449⟩,⟨Z528,(R u85 Z1487 85),Z2466,(R Z3911 u115 115)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2790,Z4045⟩,⟨Z1032,(R u101 Z1986 101),Z3087,Z4163⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),(R u42 Z2342 42),Z3525⟩,⟨(R u79 Z645 79),Z1518,(R u57 Z2490 57),Z3955⟩,⟨Z903,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 Z2814 63),Z4085⟩,⟨(R u85 Z1068 85),(R u36 Z2030 36),(R Z3155 u127 127),(R u85 Z1068 85)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1336 u122 122),(R Z2376 u106 106),Z3746⟩,⟨(R u74 Z704 74),(R u63 Z1566 63),Z2613,Z3999⟩,⟨Z942,(R u101 Z1898 101),Z2902,Z4125⟩,⟨(R u85 Z1106 85),(R u57 Z2076 57),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1170 85),(R Z2221 u75 75),Z3326⟩,⟨Z405,(R u76 Z1434 76),Z2435,Z3866⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z4029⟩,⟨Z992,Z1957,(R u121 Z2940 121),(R Z4148 u115 115)⟩⟩,⟨⟨(R u1 Z91 1),Z1215,(R u101 Z2317 101),Z3495⟩,⟨(R (R Z537 u12 12) u15 15),(R u32 Z1501 32),Z2472,Z3916⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),Z2794,Z4052⟩,⟨Z1038,(R u101 Z1997 101),(R Z3100 u122 122),Z1038⟩⟩,⟨⟨(R u76 Z172 76),(R u121 Z1265 121),(R u42 Z2346 42),Z3613⟩,⟨(R Z669 u69 69),Z1536,Z2560,Z3959⟩,⟨Z920,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2826 63),(R Z4089 u115 115)⟩,⟨Z1076,Z2046,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1076⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3756⟩,⟨(R u74 Z715 74),(R (R Z1601 u96 96) u127 127),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4004 u115 115)⟩,⟨Z946,(R u37 Z1906 37),Z2907,Z4129⟩,⟨(R u85 Z1110 85),(R Z2112 u106 106),(R (R u63 (R Z3237 u59 59) 63) u191 191),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1189,(R u76 Z2259 76),Z3359⟩,⟨(R u74 (R u65 Z441 65) 74),(R Z1442 u96 96),Z2450,Z3899⟩,⟨(R u79 (R u76 Z808 76) 79),(R u42 (R u36 Z1723 36) 42),Z2766,Z4034⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z2944 121),(R Z4152 u115 115)⟩⟩,⟨⟨(R u1 Z104 1),Z1224,(R u42 Z2330 42),Z3503⟩,⟨(R u76 (R u74 Z606 74) 76),Z1507,Z2478,Z3944⟩,⟨Z883,Z1785,Z2798,(R Z4058 u115 115)⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),Z3105,(R u21 Z1044 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1282,Z2353,Z3661⟩,⟨Z691,(R Z1547 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3984⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),Z2859,Z4094⟩,⟨(R u21 Z1080 21),Z2053,(R Z3205 u122 122),(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1388 u75 75),(R u63 Z2390 63),Z3773⟩,⟨(R u79 Z770 79),(R u32 Z1620 32),Z2691,Z4010⟩,⟨Z957,(R u37 Z1911 37),(R u57 Z2923 57),(R Z4134 u115 115)⟩,⟨(R u21 Z1130 21),(R (R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58) u170 170),Z3307,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1143 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨(R Z378 u136 136),(R Z1393 u75 75),(R u79 Z2412 79),Z3816⟩,⟨(R u79 (R Z775 u75 75) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z4020⟩,⟨Z970,(R u101 Z1935 101),(R u57 Z2928 57),Z4139⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1197 32),(R u37 Z2281 37),Z3430⟩,⟨(R u76 (R u74 Z499 74) 76),(R u85 Z1475 85),Z2462,Z3908⟩,⟨Z818,(R u42 Z1730 42),Z2776,Z4042⟩,⟨Z1021,(R u37 Z1974 37),Z3052,Z4158⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2339,Z3521⟩,⟨Z618,(R u32 Z1515 32),Z2486,Z3952⟩,⟨Z899,(R u36 Z1819 36),(R u63 Z2811 63),Z4063⟩,⟨(R u85 Z1062 85),Z2025,(R u63 (R u57 Z3118 57) 63),(R u85 Z1062 85)⟩⟩,⟨⟨Z288,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2370,Z3670⟩,⟨Z700,(R u32 Z1558 32),(R Z2592 u122 122),Z3992⟩,⟨Z934,(R u101 Z1894 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4099⟩,⟨(R u85 Z1103 85),(R u57 (R u42 Z2067 42) 57),(R u63 Z3225 63),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),(R Z2218 u75 75),Z3321⟩,⟨Z402,(R u76 Z1428 76),(R u79 Z2421 79),Z3824⟩,⟨Z792,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨(R Z988 u115 115),(R u101 Z1939 101),(R u121 Z2937 121),Z4144⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1202 32),(R Z2299 u173 173),Z3475⟩,⟨Z532,(R u85 Z1488 85),Z2467,Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),Z2791,Z4046⟩,⟨Z1033,(R u101 Z1988 101),Z3095,Z4165⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1248 57),Z2343,Z3545⟩,⟨(R u79 Z647 79),Z1519,Z2511,Z3956⟩,⟨Z904,(R (R (R u36 Z1841 36) u52 52) u164 164),(R u63 Z2815 63),Z4086⟩,⟨(R u85 Z1069 85),Z2031,Z3158,(R u85 Z1069 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1341,(R Z2378 u106 106),Z3747⟩,⟨Z705,(R u63 Z1571 63),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4000⟩,⟨Z943,(R u101 Z1901 101),Z2903,(R Z4126 u115 115)⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1171 85),(R Z2222 u75 75),Z3327⟩,⟨Z406,Z1435,Z2437,Z3868⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 (R u65 Z1703 65) 101),Z2753,Z4030⟩,⟨Z995,Z1958,(R u121 Z2941 121),(R Z4149 u115 115)⟩⟩,⟨⟨(R u1 Z92 1),Z1218,(R u101 Z2322 101),Z3496⟩,⟨(R u76 (R u74 Z603 74) 76),(R u32 Z1503 32),Z2473,Z3941⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),Z2795,Z4055⟩,⟨Z1039,(R u101 Z1999 101),(R Z3101 u122 122),Z1039⟩⟩,⟨⟨Z173,(R u121 Z1268 121),(R u42 Z2347 42),Z3644⟩,⟨Z671,Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3981⟩,⟨Z922,(R u37 Z1873 37),Z2829,(R Z4090 u115 115)⟩,⟨(R u21 Z1077 21),Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1077 21)⟩⟩,⟨⟨Z336,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3757⟩,⟨Z717,(R u32 Z1608 32),Z2684,Z4007⟩,⟨Z953,(R u37 Z1907 37),Z2908,Z4130⟩,⟨(R u85 Z1111 85),(R u42 Z2122 42),Z3301,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1190 32),(R u76 Z2268 76),Z3424⟩,⟨(R u76 (R u74 Z486 74) 76),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u79 (R u76 Z810 76) 79),(R u42 (R u36 Z1726 36) 42),Z2767,Z4036⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R (R u121 Z2945 121) u122 122),Z4154⟩⟩,⟨⟨(R u65 Z117 65),Z1227,Z2332,Z3505⟩,⟨(R u76 (R u74 Z607 74) 76),(R u32 Z1511 32),Z2482,Z3945⟩,⟨Z894,Z1791,Z2799,Z4059⟩,⟨(R u21 Z1046 21),(R u36 Z2017 36),(R u63 (R u57 Z3106 57) 63),(R u21 Z1046 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1288,Z2358,Z3663⟩,⟨(R (R Z692 u10 10) u142 142),(R Z1550 u96 96),Z2580,Z3985⟩,⟨Z928,(R u101 Z1889 101),Z2862,Z4095⟩,⟨(R u21 Z1081 21),Z2057,(R Z3206 u122 122),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1389,(R u63 Z2394 63),Z3774⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2696 u100 100) u115 115),Z4012⟩,⟨Z959,(R u37 Z1913 37),(R u57 Z2924 57),Z4135⟩,⟨(R u21 Z1131 21),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u127 127),(R u21 Z1131 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
