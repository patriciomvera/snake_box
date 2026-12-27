import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2749052 : Store4 := (node (node (node (node (node (lf 17314365446) (lf 12819226767) (lf 9224371956933029675162) (lf 69827243663455)) (node (lf 927837190414786694) (lf 4094124083) (lf 123709890896033) (lf 3162443)) (node (lf 999903581619568790) (lf 127007486173319) (lf 68727060930605) (lf 16912449571)) (node (lf 26940786663433) (lf 62128917192783) (lf 9445818463007429755056) (lf 16108052592))) (node (node (lf 882795696314450053) (lf 132503030849681) (lf 16980353229) (lf 141304358904033)) (node (lf 945853788618670227) (lf 8389107757) (lf 59930162520133) (lf 3162467)) (node (lf 417827) (lf 1679555) (lf 130307497500845) (lf 1597620)) (node (lf 128105521160329) (lf 132505178579089) (lf 2023603) (lf 128105521160329))) (node (node (lf 13356032135) (lf 12550856883) (lf 140202833862875) (lf 3277079)) (node (lf 2214780937) (lf 17114325167) (lf 61029808136231) (lf 10939924496)) (node (lf 99517413499013) (lf 7315496973) (lf 140203907735783) (lf 138550679928886)) (node (lf 1925295) (lf 6174687300) (lf 16577650871) (lf 1925295))) (node (node (lf 95117487743109) (lf 3691298838) (lf 1843297) (lf 3326251)) (node (lf 14832607373) (lf 827461) (lf 128108608659625) (lf 1474723)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 62129856946225) (lf 139652339056726)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 68727731888189) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 1450033) (lf 8389369947) (lf 8523726942)) (node (lf 44533509529617) (lf 549472143847866394) (lf 141302345375905) (lf 3293515)) (node (lf 1318945) (lf 1035945575395639430) (lf 13429788193594314358860) (lf 12080971816)) (node (lf 26391030841352) (lf 62128917192781) (lf 811091) (lf 139654083887216))) (node (node (lf 4764803079) (lf 132503030800529) (lf 69825498701915) (lf 141304291786976)) (node (lf 5838921751) (lf 16980091067) (lf 55531914428452) (lf 3244397)) (node (lf 1466531) (lf 1794255) (lf 1957999) (lf 15436513382)) (node (lf 8560118009301034123400) (lf 1080978823360118928) (lf 1859795) (lf 8560118009301034123400))) (node (node (lf 73735) (lf 134702859493557) (lf 15101321431) (lf 3326235)) (node (lf 18925436955) (lf 491568) (lf 60480052314150) (lf 13087408144)) (node (lf 6641602578041397330052) (lf 14027432077) (lf 140203907735727) (lf 15302418532)) (node (lf 3288703013) (lf 51682885648406) (lf 8389615675) (lf 3288703013))) (node (node (lf 11610988677) (lf 135802102669463) (lf 53332555735073) (lf 3326257)) (node (lf 990895282853200012) (lf 112163408068740) (lf 128108541542568) (lf 1597603)) (node (lf 100616656707719) (lf 16040730831) (lf 62129789829168) (lf 131956428636256)) (node (lf 3288719399) (lf 1835225) (lf 68727664771132) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 7583703085) (lf 8389369933) (lf 9445881521099734106334)) (node (lf 6493974569610265067656) (lf 12819325107) (lf 9445746397716005126304) (lf 3342673)) (node (lf 6509830161) (lf 4698177544) (lf 139104396091621) (lf 123156577386536)) (node (lf 101716705222823) (lf 7583965201) (lf 2023669) (lf 101716705222823))) (node (node (lf 4765048839) (lf 1080961229026295952) (lf 69825364451415) (lf 3195139)) (node (lf 14429642899) (lf 16980091053) (lf 9003074085041039229124) (lf 3244399)) (node (lf 1315075283132653602) (lf 1053962173398220994) (lf 69826572574799) (lf 17047126142)) (node (lf 483375) (lf 6107619411) (lf 16980549861) (lf 483375))) (node (node (lf 92918464454791) (lf 1098979476296319140) (lf 140202699612375) (lf 3326245)) (node (lf 12550627475) (lf 4026925088) (lf 131407143297191) (lf 126453501706256)) (node (lf 25841275035655) (lf 15906611405) (lf 131407143362735) (lf 16913031292)) (node (lf 7315234853) (lf 135804250415303) (lf 17114833147) (lf 7315234853))) (node (node (lf 9731956871) (lf 9076653869361651925142) (lf 53332488618016) (lf 3178813)) (node (lf 12819112087) (lf 6912860231) (lf 1958123) (lf 15301640227)) (node (lf 127005875364007) (lf 13893165199) (lf 132507192107217) (lf 15772450916)) (node (lf 495422350444249102) (lf 8255168603) (lf 139105067180221) (lf 495422350444249102)))) (node (node (node (lf 13221568645) (lf 7583703057) (lf 16980353243) (lf 9445881518900173848766)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 6913040483) (lf 3277151)) (node (lf 15100813457) (lf 745549) (lf 139104396091565) (lf 131952670539816)) (node (lf 128104984289445) (lf 123709085573265) (lf 2007219) (lf 128104984289445))) (node (node (lf 11208351879) (lf 1378133375436873762) (lf 12913288357932669026382) (lf 3293443)) (node (lf 14429905047) (lf 17114325179) (lf 9003074083391570215076) (lf 3342703)) (node (lf 125905692598437) (lf 7315529805) (lf 13503584177088541540430) (lf 125356540198966)) (node (lf 1532077) (lf 981902380672499858) (lf 17114783959) (lf 1532077))) (node (node (lf 92368641532036) (lf 30239992635415) (lf 14967038159) (lf 3162411)) (node (lf 12684894363) (lf 1859779) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 56627600613383) (lf 5436465223) (lf 9372026984762365821102) (lf 126458199326806)) (node (lf 15906250925) (lf 122609976533143) (lf 17114816699) (lf 15906250925))) (node (node (lf 13892722831) (lf 101717107974313) (lf 123709890961617) (lf 3227975)) (node (lf 12819030159) (lf 56630687883271) (lf 68727060930661) (lf 1925155)) (node (lf 8486285992611741450374) (lf 1712209) (lf 9445818464107210014896) (lf 15772467302)) (node (lf 16040468655) (lf 14967070931) (lf 9445872513899808129212) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 1810525) (lf 69827176546398)) (node (lf 1187857) (lf 4094124059) (lf 141302345441489) (lf 3195211)) (node (lf 999903581619568782) (lf 127008023044231) (lf 62129722466349) (lf 16912769148)) (node (lf 26940786647049) (lf 53331750412305) (lf 1007715) (lf 16913358972))) (node (node (lf 1105927) (lf 97318390276241) (lf 1135030266232520908) (lf 141304224686305)) (node (lf 1237015) (lf 1423205656064114732) (lf 59930162274341) (lf 3309923)) (node (lf 811043) (lf 1794253) (lf 8855504637150434525356) (lf 14362771542)) (node (lf 8560118009301034123428) (lf 132506252353681) (lf 2056419) (lf 8560118009301034123428))) (node (node (lf 7305658333200028598407) (lf 12282388627) (lf 15101321435) (lf 3162395)) (node (lf 270345) (lf 1144019321196298414) (lf 60480052543558) (lf 92368640737296)) (node (lf 125906229502117) (lf 14027432133) (lf 132507192058063) (lf 139650191573046)) (node (lf 1925307) (lf 1761367) (lf 2056315) (lf 1925307))) (node (node (lf 112709673787525) (lf 105015777091751) (lf 53332690051153) (lf 3178801)) (node (lf 103364831690892) (lf 6778626117) (lf 132506789404841) (lf 12214255651)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 62129856716849) (lf 125359358771296)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 68726792364093) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 3288719401) (lf 6510321741) (lf 141304358985967)) (node (lf 2951695242168969035784) (lf 12819341499) (lf 9445746397716005191888) (lf 3342667)) (node (lf 270353) (lf 5436399685) (lf 13429734148748914294828) (lf 100066832859176)) (node (lf 26391030824968) (lf 53331750395921) (lf 811059) (lf 139654889193596))) (node (node (lf 4764852231) (lf 797232803100295312) (lf 53332690001999) (lf 141304157569248)) (node (lf 47832446984199) (lf 12685058221) (lf 59380406452260) (lf 3309933)) (node (lf 1859747) (lf 1925327) (lf 69826572574823) (lf 1925300)) (node (lf 8560118009301034107016) (lf 1728595) (lf 1859763) (lf 8560118009301034107016))) (node (node (lf 139273) (lf 846777897163571364) (lf 140202833862863) (lf 3178789)) (node (lf 1269907) (lf 491552) (lf 131407277777095) (lf 117657408552976)) (node (lf 8412490009117514285188) (lf 14832738501) (lf 132507191861423) (lf 15436636262)) (node (lf 4094042157) (lf 47834259308566) (lf 8523833435) (lf 4094042157))) (node (node (lf 13758472325) (lf 105015642742935) (lf 53332622934096) (lf 3195187)) (node (lf 120958896783500) (lf 125357547602052) (lf 131957033582760) (lf 14362001443)) (node (lf 127005875314855) (lf 14027448463) (lf 62129789599792) (lf 138553498501216)) (node (lf 7449485359) (lf 1794139) (lf 563017030879117372) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 3288670225) (lf 12839492374438441861196) (lf 9445881521099734106302)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 9445746397715736690848) (lf 3277149)) (node (lf 1319057) (lf 5369282568) (lf 132507057823949) (lf 125355600674856)) (node (lf 128104984289447) (lf 62128917192721) (lf 2056437) (lf 128104984289447))) (node (node (lf 10134560903) (lf 1080961228892078224) (lf 69825364418639) (lf 3227907)) (node (lf 118209782145171) (lf 1135011022429913260) (lf 9003074085041039229092) (lf 3260783)) (node (lf 1315106069726666786) (lf 1679437) (lf 69826572574767) (lf 13087719478)) (node (lf 1342104577880981538) (lf 14698602707) (lf 16980549813) (lf 1342104577880981538))) (node (node (lf 92918464454789) (lf 1098981675319574692) (lf 14967070935) (lf 3211559)) (node (lf 14698111123) (lf 1614019) (lf 9076870068535266394310) (lf 15771762704)) (node (lf 56628003282983) (lf 15906480269) (lf 140203773255855) (lf 17047249022)) (node (lf 7315365933) (lf 119311441649815) (lf 16980599003) (lf 7315365933))) (node (node (lf 96216999387271) (lf 9076626847213796245654) (lf 123710025179345) (lf 3244349)) (node (lf 10403111055) (lf 6912925767) (lf 1925347) (lf 15302156388)) (node (lf 127005338427527) (lf 16040845519) (lf 141303419347177) (lf 131956697071716)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 9445872513900345131228) (lf 11879702695)))) (node (node (node (lf 11074117765) (lf 91882494582086001678942224) (lf 139103322218701) (lf 9408965512754617893054)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 1594330349893869602) (lf 3293535)) (node (lf 1335331) (lf 745551) (lf 132507057627309) (lf 138549740404776)) (node (lf 128105521160357) (lf 132505178595473) (lf 2056439) (lf 128105521160357))) (node (node (lf 13355835527) (lf 12282405043) (lf 12913288357932668993614) (lf 3326211)) (node (lf 118209782145159) (lf 12819292335) (lf 9003074085041038983332) (lf 3252619)) (node (lf 99517145063557) (lf 6241755205) (lf 13503521126143398363182) (lf 126456051843126)) (node (lf 1925293) (lf 761939) (lf 17114783927) (lf 1925293))) (node (node (lf 1155085) (lf 3691397158) (lf 17114587351) (lf 3195179)) (node (lf 12684845197) (lf 1613893) (lf 9076870068535266164902) (lf 11274616867)) (node (lf 56628540203047) (lf 6376005711) (lf 9372022478413690945710) (lf 15772336214)) (node (lf 12684992677) (lf 9076798002144061571270) (lf 16846119099) (lf 12684992677))) (node (node (lf 11745222791) (lf 12416630964) (lf 141302345474265) (lf 3260743)) (node (lf 14966841495) (lf 12027736550504854511622) (lf 62129722662989) (lf 1925283)) (node (lf 8486322024707295297670) (lf 6510223439) (lf 8892402629997261095088) (lf 131956831289446)) (node (lf 12819226791) (lf 16846151899) (lf 9335178535360133824700) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 6510321755) (lf 8523825262)) (node (lf 44532435656713) (lf 8254890043) (lf 123709622460577) (lf 3244363)) (node (lf 999903581619536014) (lf 963883583311200390) (lf 68726792429645) (lf 17046683683)) (node (lf 26391030841380) (lf 6510223437) (lf 1007699) (lf 17047576702))) (node (node (lf 1543577607) (lf 132503030833321) (lf 1826911) (lf 141304291885296)) (node (lf 3691175943) (lf 12685107381) (lf 59380406698052) (lf 3342691)) (node (lf 1351843) (lf 1925325) (lf 9298240007368015970476) (lf 15033860192)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 2056403) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 12550824083) (lf 123710025162959) (lf 3244315)) (node (lf 2147663880) (lf 4094042145) (lf 60480052543526) (lf 12080775184)) (node (lf 125905692565637) (lf 14832771277) (lf 132507192058031) (lf 14362894422)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 8523849851) (lf 1053944579064430754))) (node (node (lf 11611021453) (lf 105015777091735) (lf 53332690051105) (lf 3211569)) (node (lf 120957017735308) (lf 125907840311429) (lf 132506789388457) (lf 12215148598)) (node (lf 100617059377319) (lf 14027448519) (lf 62129722499121) (lf 126458870415456)) (node (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 68727664902236) (lf 8707709976289488437388)))) (node (node (node (lf 1335431) (lf 7583703087) (lf 8389402717) (lf 141304358887615)) (node (lf 114908697043081) (lf 12685107355) (lf 8302034753247350751392) (lf 3178833)) (node (lf 6509830161) (lf 4765294601) (lf 13429788193594314162220) (lf 13087604776)) (node (lf 97318121824421) (lf 7584096337) (lf 679987) (lf 97318121824421))) (node (node (lf 2617434119) (lf 1080961229026328744) (lf 69825498701911) (lf 3162371)) (node (lf 1252047979033059334) (lf 139100905971885) (lf 130307497681061) (lf 3342701)) (node (lf 1351717) (lf 1794243) (lf 62129856897103) (lf 16107602032)) (node (lf 385069) (lf 712787) (lf 1728691) (lf 385069))) (node (node (lf 2751602697) (lf 9002857885867424759972) (lf 15101321423) (lf 3227941)) (node (lf 1532059) (lf 4026925088) (lf 131407277777063) (lf 123154966773776)) (node (lf 1368103) (lf 15906480325) (lf 140203773452495) (lf 1925315)) (node (lf 7315267629) (lf 51682885550102) (lf 8523833403) (lf 7315267629))) (node (node (lf 13758734477) (lf 7010591510958326464662) (lf 53332622934048) (lf 3227955)) (node (lf 120958896832652) (lf 1630279) (lf 131957033566376) (lf 14362632278)) (node (lf 127004935774343) (lf 14966972615) (lf 62129655382064) (lf 139653010145376)) (node (lf 3154436111) (lf 6376104027) (lf 68726725247036) (lf 3154436111)))) (node (node (node (lf 873787397950718084) (lf 7583703081) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 9445746396616225063072) (lf 3342685)) (node (lf 1843361) (lf 5369266184) (lf 132507057823917) (lf 126455112319016)) (node (lf 101716168335497) (lf 101553901350691461298487312) (lf 2007267) (lf 101716168335497))) (node (node (lf 11208302727) (lf 1466419) (lf 105785658228184424664186958) (lf 3252619)) (node (lf 12282159239) (lf 12819325111) (lf 8707908163813707907236) (lf 3285391)) (node (lf 99517413531813) (lf 5436448837) (lf 69826438291535) (lf 117659958689846)) (node (lf 1433773) (lf 14430134419) (lf 16443547829) (lf 1433773))) (node (node (lf 92368171745412) (lf 1098981675520925860) (lf 17114587355) (lf 3309863)) (node (lf 14698373275) (lf 1630403) (lf 9076870068535266394278) (lf 131951059927056)) (node (lf 30239321546759) (lf 8707854109071898083468) (lf 9372026984762366017710) (lf 123159664394326)) (node (lf 11879686309) (lf 122609976631495) (lf 16980598971) (lf 11879686309))) (node (node (lf 113809185431687) (lf 9076653869361651826838) (lf 141302345490649) (lf 3350935)) (node (lf 12819062935) (lf 5839052807) (lf 2056427) (lf 15435874339)) (node (lf 127005875298439) (lf 16040714383) (lf 141303419314353) (lf 138553766936676)) (node (lf 12819243183) (lf 14967087323) (lf 9445872513900345131196) (lf 12819243183)))) (node (node (node (lf 13221601413) (lf 97318524493969) (lf 15101305037) (lf 141304359002353)) (node (lf 14161207443) (lf 1548349) (lf 15504023779) (lf 3318163)) (node (lf 303139) (lf 181425459019852) (lf 139104127590605) (lf 139649252048936)) (node (lf 101716705222793) (lf 132506252353741) (lf 2023651) (lf 101716705222793))) (node (node (lf 11208417415) (lf 12550840499) (lf 12913288357382577635406) (lf 3350935)) (node (lf 270359) (lf 140200551833775) (lf 1892455) (lf 3187075)) (node (lf 125906229469349) (lf 7315497029) (lf 13503584177088541343790) (lf 15772074038)) (node (lf 1433763) (lf 680005) (lf 16577781975) (lf 1433763))) (node (node (lf 147339658756109) (lf 3691397142) (lf 17114587343) (lf 3244331)) (node (lf 14832328845) (lf 630853) (lf 9076870067985174806694) (lf 11275624488)) (node (lf 56628540137479) (lf 7449747535) (lf 1974385) (lf 131955757547606)) (node (lf 11611185293) (lf 8191327264458147414166) (lf 9372081034554964132026) (lf 11611185293))) (node (node (lf 13892706439) (lf 12416630952) (lf 123709890961569) (lf 3293511)) (node (lf 855771900466610318) (lf 127008023109831) (lf 62129722662957) (lf 16107044899)) (node (lf 1384489) (lf 7583965263) (lf 9445818464107209818288) (lf 138553901154406)) (node (lf 11745419407) (lf 14698569883) (lf 9445872510601273245884) (lf 11745419407))))) (node (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 68725987057755) (lf 8523825246)) (node (lf 44533509398537) (lf 3959840795) (lf 141302345441441) (lf 3260747)) (node (lf 999903581216882830) (lf 1035941177349128326) (lf 68726792429613) (lf 17046986878)) (node (lf 22542538801160) (lf 7583965261) (lf 1007667) (lf 138554572243056))) (node (node (lf 2617319431) (lf 132503030833297) (lf 53332690034775) (lf 141304291885280)) (node (lf 5838659591) (lf 139100906021045) (lf 59380406698020) (lf 3178861)) (node (lf 1368227) (lf 1695939) (lf 9298226494919463764140) (lf 15302295652)) (node (lf 8560118005452542083208) (lf 1008921229322190992) (lf 2056371) (lf 8560118005452542083208))) (node (node (lf 2751537159) (lf 103916265447589) (lf 140202833862871) (lf 3277083)) (node (lf 18925174811) (lf 4026925088) (lf 56631426072614) (lf 100065222246416)) (node (lf 125906229436549) (lf 15906513101) (lf 140203907735759) (lf 15033983072)) (node (lf 1417261) (lf 51682885648454) (lf 8389615707) (lf 1417261))) (node (node (lf 13758505101) (lf 101717107859607) (lf 53332689952801) (lf 3309873)) (node (lf 120958896832666) (lf 125358017388738) (lf 131957033582820) (lf 1597475)) (node (lf 127005338443943) (lf 14966989007) (lf 62129789829200) (lf 15772418144)) (node (lf 1433647) (lf 1777878) (lf 68727664902204) (lf 1433647)))) (node (node (node (lf 1597575) (lf 3288703017) (lf 68725987057741) (lf 140203773386943)) (node (lf 114910844559501) (lf 16845873339) (lf 9445746397716005191840) (lf 3211601)) (node (lf 794657) (lf 5369282628) (lf 13429788191944442740780) (lf 117659019165736)) (node (lf 101716168335525) (lf 6510223377) (lf 67076786634802) (lf 101716168335525))) (node (node (lf 4764917767) (lf 1080961229026328720) (lf 69825498701903) (lf 3187075)) (node (lf 12282159251) (lf 16980091061) (lf 130307766132901) (lf 3211631)) (node (lf 55528357437477) (lf 1925339) (lf 62129856897071) (lf 16912908412)) (node (lf 483373) (lf 745555) (lf 9224480056518695862450) (lf 483373))) (node (node (lf 335881) (lf 1098981675520925874) (lf 17114603743) (lf 3309861)) (node (lf 1794203) (lf 393248) (lf 128108608413863) (lf 125353990062096)) (node (lf 30239724216359) (lf 13758931085) (lf 140203773452463) (lf 16107724912)) (node (lf 4094009381) (lf 122610110881991) (lf 8255135803) (lf 4094009381))) (node (node (lf 918828891648401540) (lf 9076653869361651925158) (lf 53332622835744) (lf 3309875)) (node (lf 14966595739) (lf 5839118407) (lf 1941739) (lf 15033720928)) (node (lf 100617059360903) (lf 16040714439) (lf 141303419363565) (lf 126459138850916)) (node (lf 7449468967) (lf 8255152219) (lf 141304224768189) (lf 7449468967)))) (node (node (node (lf 11074084997) (lf 62125695639569) (lf 15101305051) (lf 9445881521099197104318)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 1859683) (lf 3211615)) (node (lf 15100813457) (lf 647245) (lf 139104396091597) (lf 15771959336)) (node (lf 97318121808009) (lf 132506252353743) (lf 2007251) (lf 97318121808009))) (node (node (lf 13355786375) (lf 3959873587) (lf 12913153249393756520526) (lf 3260675)) (node (lf 14429642887) (lf 140200551866551) (lf 9003056068993060733092) (lf 3309935)) (node (lf 95119098552453) (lf 6241787981) (lf 69826438291503) (lf 123157516910646)) (node (lf 1417379) (lf 14698569875) (lf 17114783975) (lf 1417379))) (node (node (lf 92368641532038) (lf 1499191) (lf 140202699579599) (lf 3326247)) (node (lf 14698111123) (lf 1728707) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 56628540153895) (lf 1695823) (lf 8855513644349823500462) (lf 125358687682646)) (node (lf 12685025453) (lf 118211661586583) (lf 17114816731) (lf 12685025453))) (node (node (lf 11745239183) (lf 9076653868811560468630) (lf 141302345490641) (lf 3211591)) (node (lf 12819062927) (lf 6912794631) (lf 1941613) (lf 15436374118)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 9445818464107210014928) (lf 139653278580836)) (node (lf 11879702671) (lf 14832853203) (lf 9445872513900345000124) (lf 11879702671)))) (node (node (node (lf 13221798021) (lf 132503030849705) (lf 16980386013) (lf 141304359002337)) (node (lf 14161240211) (lf 8389107771) (lf 1876069) (lf 3342687)) (node (lf 319523) (lf 1695949) (lf 139104127590573) (lf 12215287862)) (node (lf 128105521225897) (lf 123709085556881) (lf 2023635) (lf 128105521225897))) (node (node (lf 13355901063) (lf 12148170899) (lf 123710025195735) (lf 3178765)) (node (lf 188425) (lf 17114325175) (lf 61029808365607) (lf 3219847)) (node (lf 125905424130181) (lf 7315628109) (lf 13503584176538181550126) (lf 131953610063926)) (node (lf 1532079) (lf 761925) (lf 16577781943) (lf 1532079))) (node (node (lf 9731940485) (lf 30239925518358) (lf 9371954918371161194702) (lf 3309867)) (node (lf 14832607387) (lf 6778626117) (lf 132506789404901) (lf 1474595)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 62129856946257) (lf 138552827412566)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 2072701) (lf 15906218149))) (node (node (lf 13892968591) (lf 12416614568) (lf 141302345474257) (lf 3342663)) (node (lf 999887088542466190) (lf 118211393151111) (lf 68727060930637) (lf 16107462768)) (node (lf 26940786663461) (lf 5436465169) (lf 9445818464106941382832) (lf 139653412798566)) (node (lf 16040452263) (lf 16846119067) (lf 2089087) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d23c6c2f3078d 0x952136c26d0b42 0xaac125c24b0b32 0x8ec13842558282) (w 0x1e3e09d824a84eb 0xf223c8c5c50c0d 0x7740714793875a 0x16141e0479583b6)) (q (w 0x181a3ccc5e50f2f 0xfc1bb479b8b0a 0x7d40fc844d020a 0x17f42c985f88f3b) (w 0x16e422b83da8bf3 0x131c2c5825e8bfb 0x12d42ca84ba8f3f 0x16842d584d4896b))) (q (q (w 0x1e8629586048977 0x1e8e2cf85a50c21 0x181c3d2c58704b9 0x113422183308f4f) (w 0xf262c683c88f53 0x17a23d5c5b907bd 0x32c07147ad8b8a 0xf742cf83e28f5f)) (q (w 0x1cbc288872687bb 0x126426143e38e5a 0x1ece35f86828f63 0x9b23dac5d10bed) (w 0x162425447b7857e 0x16ec15f82708f73 0x1ef62e286028f77 0x17d23dfc5c50c09)))) (q (q (q (w 0x1dc40e247c18ba2 0x1f0e0928135027a 0x1ed23e2c16d0085 0x168412747c78c3e) (w 0x7b60f6825a8f93 0x17e23e5c3530bf5 0x1a7434447cd8a22 0x1f3e0d9831d0cbe)) (q (w 0x93a3e8c16904e5 0x18f433047d3847e 0x16ec13846618366 0xabc2d985f68fab) (w 0x1f660ea81c48faf 0x17e23edc5970bed 0x1f7e21087dd8a2e 0x1f860b585bf09b5))) (q (q (w 0x9b23f1c2af049d 0xadc0e247e582ca 0x1fa624c84a88fcf 0x15da3f5c5cb0c0d) (w 0x16b413947ed8a22 0x174c20047ef8b3e 0x1fce2dd82728fe3 0x182232fc65f0365)) (q (w 0x107c3eb47f58a56 0x156e1b7855a8fef 0x34e1db80d30801 0x1b943fcc5c104e5) (w 0x1f8a3fdc1270252 0xb423f1c23b0b66 0x176c2d747fd8432 0xc743d986ae8fff))))) (q (q (q (q (w 0x181a401c53b1003 0x201e12d88058b0e 0x17443084809885a 0x203635d86329017) (w 0x1492407c0010cba 0x204625884b703be 0x204e15382ad0389 0xc74000880d0d09)) (q (w 0x20562d3861a901b 0x100240bc583094d 0xb3240cc0cf0832 0x147425942cd853a) (w 0xaa415881c49037 0x3fc14982c28553 0x18f431d481d820a 0x18f611f80a08c77))) (q (q (w 0x207e1e085890949 0x176c410c2410b5d 0xb6c25848238766 0x209e2e285e4904b) (w 0x1cfa414c5d30b5d 0x11c2415c73909f2 0x146c198482d871a 0xb542bf857906ca)) (q (w 0x15fc0ec8576905f 0x20ce2bb85271063 0x179a41ac5d90389 0x8540c448378a02) (w 0x20ee2b085e69073 0xf0241ec0a30189 0xde4238483f85c2 0x210e27b85e49083)))) (q (q (q (w 0x18ce31a86330001 0x1ffa31ac0cd0201 0x13c18847ff8766 0x211e1708726908b) (w 0x1ce2424c4f70af5 0xcf42f2484b85c2 0x213e10482ce909b 0x712428c23b0499)) (q (w 0xe34189485382ce 0x203c0d94855809e 0x215e0a18850901f 0xc3a42cc38f08e1) (w 0x19740d9485b871a 0x21762c5825a8cbb 0xc7242fc5830949 0xa940e246858d0a))) (q (q (w 0x16142f448618556 0xb8418748638782 0x219e067840090cb 0x152434c5d708aa) (w 0x76c127486b802e 0x21be03281e490db 0x1b0a438c05f01d9 0x12ca439c04f0096)) (q (w 0x102c1e048758a3e 0x18bc316800090ef 0x18be27a88348c5b 0x20d62eb84550c35) (w 0xcc243cc0a50189 0x1744309487b819e 0x21fe2b1846e90fb 0x186a440c4f90bc9)))))) (q (q (q (q (q (w 0x19404b4883857e 0x190e35e8642910b 0x186a443c227012d 0x8d412848898572) (w 0xa6414b85ae9117 0xc743d98696852f 0xaca3d9c43d0533 0xadc30d488d851a)) (q (w 0x49c0df85d902ee 0x22262ec8888856f 0xb42447c1fd0101 0xdc443d48918426) (w 0xb543d481050202 0x12dc1a684b28f53 0x15fc1a3857890f7 0x225602781889127))) (q (q (w 0x225e1e585890985 0x40a44cc5ab0971 0x1dc04c489b80fe 0x227e03280ec913b) (w 0xf6a450c54f0389 0x10fc1ed48a3888a 0xed41f048a58766 0x1852453c5c10166)) (q (w 0xb6c25c48a9889e 0x22b624c84c49157 0x22be01f804104e5 0x1562458c12d0495) (w 0x14dc3e748b386de 0x162426348b58a6a 0x22e624e84d4916f 0x1fbc13881fb02f1)))) (q (q (q (w 0x14ac26248bb8b5a 0x22fe2c184c2917b 0x23061cb84450925 0x1372461c4f90bcd) (w 0x13e425548c585da 0xf842678272918f 0x232e1c883149193 0x169c12748cd809a)) (q (w 0xf0420188cf8bee 0x234e17984c691a3 0x1eb245bc8b70795 0x107c2fb48d58806) (w 0x2366066829a91af 0x5da46dc0170495 0x23760fd826b007a 0xf2a46fc5110be9))) (q (q (w 0x7d43ec48e185e6 0x238e01b84d88fb3 0x13aa472c2ed0625 0x16ac12848e789ba) (w 0x16f426e48e98b2a 0x18ee31d800091d7 0xf72476c5b709a9 0x16f426c48ef888e)) (q (w 0x12e2478c49d09be 0x13418a48f383b2 0x23de1c8856c91eb 0x41247cc17504e5) (w 0xaf43f348fb80ee 0x16d40a382508fcf 0x23fe0ff826e91fb 0x16ec2e882bd0c26))))) (q (q (q (q (w 0x9d40fd82729203 0x16fc13a49038476 0x21b64368250920b 0x15a2483c4470f55) (w 0xa7445849098a56 0x242e294861a9163 0x243610a82130da9 0x412487c28f0b5d)) (q (w 0x244615d826d03fa 0x3b2489c3a30135 0x126426349158036 0x24662e185fa922f) (w 0x240611d89011025 0x246e01a80390121 0x18ba48ec49d09a5 0x247e30c86150a92))) (q (q (w 0x175c26e874b0661 0x248630884f50b46 0x1852491c5a30971 0x249631781c50572) (w 0x185e30b859b0c31 0x52a30cc2e10ee9 0x223a0eec01b03ba 0x49c46e488f8072)) (q (w 0x77609281dc91bb 0x155a2eec4f50bb9 0x13c42aa455789e2 0xc1e16a83068aab) (w 0xb9a182c2d50609 0xb5c1dc42e785a6 0xba616982e88773 0x5da175c2d305d5)))) (q (q (q (w 0x49c0bd4177824e 0x5e6093817882f7 0x1562184c2d50611 0x13bc291455989e2) (w 0x149627785248a47 0x52a293c4ef0a4d 0x4940a4414b824a 0x156e278855a8293)) (q (w 0x22ca3ecc1250fb1 0x47c0af48b389e2 0x58e08f816282bf 0x8e20b0c11f02c1) (w 0x47409842398242 0x4ce08e81328263 0x21d240dc5b11035 0x6ec41748758b62))) (q (q (w 0x1ea608a87a8905f 0x1e7245dc59f1175 0x16cc468479d83ee 0x18e631c800091a3) (w 0x2318c6310001 0x19640d940018c6e 0x6ce32d81b28c6f 0x8e232cc66d0471)) (q (w 0x19bc11c465b8cd6 0x19ae340831c8473 0xc72336c6830639 0x1a2418e466f8d0e) (w 0xc76345831c8d03 0x126a341c6a50935 0x1a8424d46878d46 0x18de35e86368937))))))) (q (q (q (q (q (q (w 0x126a335c6bd0cd5 0x1afc318449b8d7a 0x6ce35f81b28c63 0x19b232dc6bf0cb5) (w 0x1aec326466d8d7e 0x19e635d86788c9b 0x1aca32cc6bb0cb1 0x1ad433d46898d6a)) (q (w 0x635a80008cf7 0x19f2337c6b50cdd 0x1a7434d467d8d3a 0x18e634e86388d17) (w 0x1942340c69d0d01 0x19d432446518cea 0x195e33a86568c93 0x52334c6750cd1))) (q (q (w 0xc9c00a46758e9a 0xb5e16b8014864f 0x52169c2d30029 0xb5400a469b8dce) (w 0xb6616c801485ab 0x52190c3210029 0x1c3400a432d865a 0x1a863a480148d3b)) (q (w 0x52351c7510029 0x1d3c00a46a58ea6 0x1ad63a280148d67 0x5235dc7330029) (w 0x1d1c00a46bd8e96 0x1b9e39080148d7f 0xcc200ac6c90029 0x1ba419840138026)))) (q (q (q (w 0x2600483308d93 0x1b22007c00f0661 0x1bec33a43318df6 0x1a6e08d869a8ceb) (w 0x1a0a16cc12b05b1 0x48c34346838246 0x126e091849a8d0f 0x1a8234ec6dd0d39)) (q (w 0x1c0c35146a18de6 0x1a9638386a48d47 0x1ad2359c6ff0d65 0x1b9435d46b58dda) (w 0x1af637b86bc8d77 0x1b9a35fc6ef0d7d 0x1b0400a46c98dc2 0x17b427b84b8802b))) (q (q (w 0x21b400b814a8d83 0x16fc26c414b84a2 0x15da374c16b0dcf 0x23da386c513073a) (w 0x1ca2390c21909f2 0xbd4319473385e6 0x14ac3944745879a 0xb843bb47478e5a)) (q (w 0x1d2e10c82ce8e93 0x16cc11d813b04a1 0x1fbc0b482d68e9b 0x150427184ba8e9f) (w 0x1d4e0b584d48ea3 0x246c13949278a82 0x97248dc5c10176 0x43c4164929846a))))) (q (q (q (q (w 0x24b61bc809a9257 0x1792497c1dd01d9 0x2032498c4a70b06 0xe3418a4933875e) (w 0x92c09684a8926b 0x203a49bc3c10b12 0x185249cc15302b2 0x5340c2493b8ba2)) (q (w 0x18dc33882a2927b 0x1fae21487ea8ce3 0xe061c083890639 0x22b249fc4fb0acd) (w 0x1904056494182ae 0x8f446c40ad8002 0x250e27684d48c83 0x163a4a2c21505a1))) (q (q (w 0xecc40c49478d0e 0x28240cc5d308a6 0x32c11f83b50162 0x252e05e825c9293) (w 0x2f4494c92904a5 0x1a04355850e929b 0x314052863a929f 0x2544023863a92a3)) (q (w 0x254e20283c092a3 0x2556202842908d9 0x148a4abc5b91275 0x4b4129495986a2) (w 0x2576202846c92b7 0x181a4afc5d50bed 0x55c2634961884a 0x2596027818a92c7)))) (q (q (q (w 0xd442fb4967825a 0x25ae02f809a92d3 0xc524b6c58704b5 0x25c6027896f85c2) (w 0x1a924b9c3e907bd 0x25d63c28009001e 0xf72031c0630135 0x129c378497787d2)) (q (w 0x159a4bcc11d0246 0x294319497b86c6 0x25fe02780c492fb 0x11c24c0c4f90949) (w 0xe342b54983881a 0x129c24c8162930b 0x262608782ce930f 0x8dc2c7498b842a))) (q (q (w 0x263e2e485e8931b 0x264609986390c9d 0x6224c9c5b90c35 0x7ac3024995829e) (w 0x1814294857c932f 0x94c11d827c9333 0xb40c3499b8496 0x267e02380c5133b)) (q (w 0xf824d0c2e1103d 0x14324d1c5c10172 0xce44d2c66b0d4e 0xebc41f49a7839a) (w 0x11b41ad89a71353 0x262c08789a108e2 0x26ae0e689a4934f 0x26b60f4896d132d)))))) (q (q (q (q (q (w 0x14324d7c66b0d19 0x187440549b1839a 0x26d615f893a9367 0x18124dbc61d12ad) (w 0x162c26349b98a76 0x2ec05986a29377 0x26fe0f48260937b 0x96a4e0c2810b1d)) (q (w 0x1f3a4e1c11f0242 0x1814294857d0dfa 0x177c104829f0c4e 0x72c2e289970bfe) (w 0x47c08e8186938b 0x13dc28289c4938f 0x17143d684290bca 0xd6c1bc898b08c2))) (q (q (w 0x72c2f649c588e2 0xd6c4d487b29393 0xb8c40f49a988e2 0x26a64d489cb8a0a) (w 0x263a4e3c04f138d 0x217c2f2498f853e 0x26a24e6c505066a 0x269e4d3810f138a)) (q (w 0x269c4d4c10f08d9 0x271601784c6934f 0x273e0f581e91159 0x130a4e8c499094d) (w 0x61a4e9c35f06c6 0xb44e249d5809e 0x275e22d878a938b 0x12924ecc5410afd)))) (q (q (q (w 0xcfc25549db8932 0x2e413b49dd8676 0x17da4f0c5c113bf 0x26aa4f1c2530b4e) (w 0xbc18949ab867e 0x60c06280ad13cb 0x26e24f3c463021e 0x27442c1866d0d5e)) (q (w 0x222a4dcc9dd094e 0x279c12b825b04fa 0x25e44dc812d02fe 0x5f41f6842f1356) (w 0x16cc10589a71316 0x26c433086ac9117 0x27a62c1860293cf 0x266c4f5c29d0595))) (q (q (w 0x27b6087817d025a 0x181a4f7c7eb1355 0x27be4f784a70b06 0x27b44f7835d0c11) (w 0x262c2d9888b08de 0x2032445c10f134e 0xcec18a49e593ca 0x26e40c180c513ca)) (q (w 0x118c1f6842f1356 0x26ae380820b021e 0x27a24dcc5cd0c0d 0x279c3e784a506ba) (w 0xcdc4aa83bf1372 0x222c38089ab08de 0x82c08789a71316 0x162c252488b841e))))) (q (q (q (q (w 0x279619f84a49357 0x279e202840b0639 0x94a4f1c5b313c5 0x12644e249e9855e) (w 0x27be15789e293db 0x2b401783bf1089 0x269c0878183018a 0x194c4d8898693e3)) (q (w 0x61c31d86310d5a 0x82c4ee899f009e 0x269c4c589f1021e 0x4b44f5824a930f) (w 0x26c41df84aa93e3 0x267c4ee863b0d5a 0x261c12b827d13e2 0x43c4d3898b02fa))) (q (q (w 0x174427b85f2930f 0x1bf44bc85b30c3a 0x222c4c387010e0a 0x222e4d384031316) (w 0x180a4bcc04f0625 0x261e217846f06ba 0x27c628381cb0bcd 0xb4a4f9c85f0bcd)) (q (w 0x178c25549f5803e 0x269c206888a93ef 0x269e1c783149117 0x205e283881713e1) (w 0x2b24f8c95b133d 0x16cc4f8897f0de2 0x1ce411d8775055e 0x1a1c1dd858e93f3)))) (q (q (q (w 0xb2c12d828502ae 0x83c105865f046e 0x27ee02388788777 0x27e44fd86390775) (w 0x222c206810f0de2 0x1934099899e8777 0x267e32f865d0c72 0x16cc05682af13e1)) (q (w 0x1bc44cf898f0eea 0x25fc39c823b021e 0x27c6087820f0416 0x163c30283af0879) (w 0xa140ab86830a76 0x1ae411b82cb04b6 0x27c44a8899f0d3e 0x83c236847106b6))) (q (q (w 0x10f6378810f0416 0x24009800f0d41 0x267e28585e492a3 0x10f24e4c1cd1391) (w 0xeee4c5888b0776 0x185430d85410c55 0xeee1dd82ce887b 0xeea445c12d0315)) (q (w 0x24bc4cd43bb821e 0x27c609289f4925f 0x12aa4fac42507b9 0xce440f49f9825a) (w 0xbb44fa49fd866a 0x27fe2e1861a93eb 0x1812500c42f0c0d 0x151c4054a038b9a)))))))) (q (q (q (q (q (q (q (w 0xab428c87c0940b 0xe6c04b4a078b66 0xbf41bb4a0980f2 0x1e41cd85431417) (w 0x18743da4a0d88b2 0x1e62507c5b30f6b 0x142a508c3350672 0x14ea509c6810d56)) (q (w 0x19e43424a158d72 0x23741f24a1785f6 0x286e27b85809433 0x11b2407c2a1101d) (w 0x171c2f44a1d881a 0x288614f82ca943f 0x288e105820f0cbd 0x28962a2817109a9))) (q (q (w 0x1ad2513c61d140d 0x1d6c0098009001e 0x28ae2d1861a9453 0x187450387e70c29) (w 0xebc1e04a2d8ba2 0x28c62ea85fa945f 0x12644a08361098d 0xeac1e0494182ae)) (q (w 0x28d602f80969467 0x249251bc5d50be9 0x281c4ab880b0406 0x204c28c85f4940f) (w 0xb0448f4a39838a 0x28f615588611477 0x28fe21784290d09 0x25d24a9c3af12a5)))) (q (q (q (w 0x1eea4bac7850026 0xe2c2384a418172 0x29161c7846e9487 0x13c427a86110f09) (w 0x29262d38250948f 0x292e05182ed07c9 0x29361f285a909b1 0x218a527c40d0e81)) (q (w 0x207a528c937053a 0x29562068a5389f2 0x77612981dd01c5 0x1aca52bc221012d) (w 0x29663c08013001e 0x5da52dc2a105a1 0x297626c84d303fe 0x95c1eb87fb1175))) (q (q (w 0x1fee101855687af 0x9824abc9571016 0xb5a52fc3dd0146 0x8ec5204a61876a) (w 0x29962a3883294c7 0x25a533c06701d9 0x184a534c22100ee 0xbea535c5490582)) (q (w 0x12c4d34a6d8cfe 0xc3c1af846e934f 0x26fc1674a6f86f6 0x29c64e782ce937f) (w 0x29ce16f85050949 0x71253ac64d0261 0x15ec4448225043e 0xc3c02482fa94ef))))) (q (q (q (q (w 0x274c2374a79862a 0x29de2a08a7694f7 0x97a53ec15b04b5 0x197431c897d02ba) (w 0xd642614a7f8cbe 0x29ee53d8a8186ba 0xc3a53bc4e314ed 0x8d42c74a8385da)) (q (w 0x138c2a0857a950b 0x2a260b2826e950f 0x4c2545c45107b5 0x138c4934a8d83a2) (w 0x2a3e1b78306924f 0xfc1b683d90609 0xf6604e83b886db 0x202086c10d1489))) (q (q (w 0x110c08080ff0402 0x13e42b442018652 0x2a462dd887c948b 0x23da549c6230be5) (w 0x14442f94a958432 0x29461708a50952f 0x27ca47cc5bf11f1 0xc4254cc2e109f2)) (q (w 0x13dc25a4a9b85c2 0x238e01a88e2953b 0x1a7254fc5130969 0x13dc2524aa18012) (w 0x2a961c6846e9547 0x2a9e29682f10985 0x2a86009800f1541 0x26a554c7ad0e39)))) (q (q (q (w 0x50c2594aab80ca 0x12742594aad8a2a 0x23fe10188fe955f 0x2692558c03d02f1) (w 0x29c31d4ab383a2 0x1d16342831d0e8a 0x2ad6098864d0d09 0x185c30a88ff0c5d)) (q (w 0xb842544ab78fce 0x2aee02588ca9573 0xb4242bc2ab10ad 0xf2a55ec2a11392) (w 0x14a43df4abf8152 0x2b0e2e2858e9583 0x185a41dc83b0c09 0x8140824ac58a92))) (q (q (w 0x22641294ac78c2e 0x2b2608b848c9133 0x188c565c3a30921 0x2b3e03f8104959b) (w 0x2b462db85410c21 0x29da569c2851319 0x63426a4a778b6e 0x151c225861695ab)) (q (w 0x2b662de83e095af 0x185a567c44d159d 0x117430b4adb889e 0x17445354add8a8e) (w 0x2b7e10982ce94d7 0x2b861ed803f07bd 0x2b8e05b82ff07b9 0x12ca572c0b707c9)))))) (q (q (q (q (q (w 0xba425b4ae78a22 0x2bae08a848e95d3 0x1852576c04b0189 0xf923fdc6110ff6) (w 0x16943ed4aef85fe 0x2a5e2d88a968fb7 0x2b823cec79d0131 0x1efa578c59b0b4a)) (q (w 0x144451b4af38a56 0x2bd60fa857c946f 0x12da57bc1e30a49 0x10fc3f84af9893a) (w 0x237e2d888de8fe3 0x62a41bc2a1106d 0x4542464afb8266 0xe442b54afd883a))) (q (q (w 0x7842924aff8432 0x2c0e1d98ae09603 0x26a582c2150ad5 0x1f32583c3a100ce) (w 0xabc46f4b09855e 0x18745354b0b8ba2 0x18745034a6b8b72 0x2c360be84e8940f)) (q (w 0x1352587c5470afd 0xecc1ef4b1182ee 0x2c5615f82769627 0x9da58bc6230f99) (w 0x18742f94b198b82 0x2c6e2d885d10a22 0x220a58ec1ef0a79 0x5ac1394b1f8b76)))) (q (q (q (w 0x2c8e10482c89643 0x8ec592c5b504a1 0x2ca62238610964f 0x412502c44b1409) (w 0x2c52595c03b022a 0x9e41274b158b76 0x9e409e8b26965b 0x205640a8b14964f)) (q (w 0x188418f839714c9 0x190615c864094cb 0x8840e2862f10c2 0xc0c5304b2f844e) (w 0x29862de83dd07be 0x1f1618180710f89 0x2cc620e806701c9 0x9ba599c1f90ab1))) (q (q (w 0xeb41e54b358b7e 0x2ce62db84d2966f 0x135426b85bd0609 0xcfc1f6831c9677) (w 0x20862df8820967b 0x2cfe2a085b709b5 0x57a0a4c01f0291 0x2d0626184c703de)) (q (w 0x28c2374c49d0dd1 0x218a518c1c50552 0xecc3f84b43881a 0x1f9c54847f1882a) (w 0x2a41e4825c9523 0x78414581c48793 0x29625a2c5f70be6 0x2a2a52cc7810012))))) (q (q (q (q (w 0x692545c5b90766 0x2d1e02981370446 0xb945a4c5210971 0x175c3178a59028a) (w 0x1ba252cc6ff0b26 0xdd42ab46e989c2 0xc41e54b4b840a 0x1725a6c0ab04be)) (q (w 0x47c469405d8682 0x171c2c743418246 0x1bf445e86f491a7 0x271c36d84e109ca) (w 0x1bc208fc123023e 0x48c08e811f1572 0x1bf605d87d0823f 0x9e436dc9c70db5))) (q (q (w 0x48c08e8ab88fa3 0xd0452086ea823b 0x47437884e10dea 0x1f4408f87050476) (w 0x2e4139411d8db6 0xd06430824a823f 0x1a6a378c5970141 0x46c43046f5816a)) (q (w 0xeb456147d18df2 0x48c09085b30e02 0x9b405786f48243 0x4ec3e881650576) (w 0x8ec090824f04a2 0x4ec1a0412184f2 0x2d40b2869b0247 0x1eec15f826f015e)))) (q (q (q (w 0x46c09087050b76 0x48613c823b0df2 0x7d434d813b0345 0x594481826f0166) (w 0x170413c86fd023a 0x2e4375411d8476 0x46c09146f58242 0x1bac13c811d0df2)) (q (w 0x4d41a041238242 0xed40508293038a 0x1bd413a81230d36 0x1bac2e086fd023a) (w 0x8ec37c811b0242 0x5c445c411b84f2 0x46e08d86da823b 0x21f2090c14310e9))) (q (q (w 0x17ea091c5410b6e 0xb4420184f7053a 0xe4c08884710ada 0x1443e243418432) (w 0x1a6e19e830e8727 0xf9236dc34d05d1 0xf7a375c61b0b4a 0x270c37146f58b4a)) (q (w 0xdbc182411b8236 0x46e08d86de8dc7 0x1b7e1a981e30a45 0x163a37cc21d1139) (w 0xaec08247018b96 0x4762df811c8e0b 0x1f1619f83370ad9 0xb423e8c24111b1))))))) (q (q (q (q (q (q (w 0x7c17448b9821e 0x145c1ce8580917b 0x33c2ee85ae9387 0x29062128aa4938f) (w 0x48a561c35315ed 0x9e43a641238c3a 0x249e2db89268e9b 0x28da42bc5b510ad)) (q (w 0x170437e4a378b62 0x2bde30e8b0a8dfb 0x2cc21c9c0b70725 0x10444e54b0b8232) (w 0x29961958a649397 0x255a516c5bb1459 0x16cc46749578b72 0x29662d18a58919f))) (q (q (w 0x232256fc10b15bd 0x16cc51c48c98b7e 0x205e0e488169473 0x10f255bc5bb156d) (w 0xc02c443d8b6e 0x6d4119405780ae 0x167426d40598462 0xcdc4fe423189ae)) (q (w 0x135e19b89cc8467 0x281a26dc4111421 0x107c58449cd8b72 0x1b7e36f80ec93fb) (w 0x11c0c34a078bf2 0x187c4054a1182b2 0x2b2e3108aca9613 0x2cc62e984190fad)))) (q (q (q (w 0x22f25a7c34d0bf1 0xf9c2474b518696 0x26d62dd89b496a7 0x13125aac28104b5) (w 0x2d5e0f5885d90ba 0x12645acc2f30985 0x25463b8895096b7 0x2d762e885bb0b5d)) (q (w 0x2d7e28c82ad0bf1 0x2d8633686970871 0x16e45b1c3b307c9 0x104442683c096cb) (w 0x46c40785e896cf 0x2da61ad8312901f 0x26425b5c1c90265 0x13c0c481870392))) (q (q (w 0xe3c36a49918236 0x186a5b6c471071a 0x13c44504b6f8a9e 0x1432450c5b709ba) (w 0x162425484a503a2 0x2dc620f85fa8a1b 0x2dce2dc844707c9 0x2dd61ce841d0921)) (q (w 0x2dde0f481ef0ad5 0x159c2b581cd129d 0x2cb611d8b2c96f3 0x226a5bdc2a10bd1) (w 0x1041ee489b8582 0xdc1ee4b7d807a 0x13f43e74b7f8066 0x46c25484a7067a))))) (q (q (q (q (w 0x172c21886029703 0x2e163d286049707 0x46c21884330f9d 0xe7c1cc8008970f) (w 0x2e2e30f89b49713 0x2e36237833708d9 0x24e245ac11b1169 0x46c31649398236)) (q (w 0x608d80008c5b 0x24ca318c11b0c61 0x46c31d49338236 0x18ce08d86328c77) (w 0x197a31cc11b0c71 0x46c330465f8236 0x197608d865c8cc3 0x6ca31bc11b0c6d))) (q (q (w 0x46c05641b38236 0x1f3e08d87ce815b 0x19c2511c11b1445 0x46c40646718236) (w 0x25f608d897c901b 0x1d1253fc11b14fd 0x14d43bd411b8236 0x19540b047458a62)) (q (w 0x18e432f4b8f8c72 0x2e4e25d82729723 0x12740b584e109a9 0x2e5e1c786d6972b) (w 0x4c004800f0d7d 0x162c2624b998ece 0xf7a5cdc15704be 0x2e761da85c10166)))) (q (q (q (w 0x3ae07580ef01d9 0x17ca077c34b169d 0x7840764b4f8b22 0x49c4294b9f83c6) (w 0x180c1ad856690a7 0xbbc1e34ba18a62 0x9e44284ba38866 0x5b418184d8974b)) (q (w 0x109c3424ba78b7a 0x7ac29d4ba98856 0x2eb63f3861a9757 0x2c825d7c2dd1019) (w 0x5344624b218b7e 0x2ec60b584dc918b 0xc9425888bd0965 0x13725d9c4f309de))) (q (q (w 0x231444a4bb5829a 0x2ede27984f112f2 0x2e525dcc14d09a9 0x12d43b84bbb8b7e) (w 0x2efe16d8a82977b 0x13523a9c5bf0ea5 0x66456a4bc189be 0x134a56ac4f309e2)) (q (w 0x13c45e1c4d50082 0x22bc26e4bc589e6 0x2f1e27984f102ea 0x17d2572c30315c9) (w 0x2f2627784f50b66 0x1f3a5e5c1570311 0x2f243954bcd8a02 0x9bc5588270979f)))))) (q (q (q (q (q (w 0x1a1401886329563 0x2f4e2db861297a3 0x5342de88090eb5 0x13cc278823109a6) (w 0x2f5e44a871697ab 0x16fc26a814d02d6 0x1e025ecc4f309e2 0x2afa5edc783148a)) (q (w 0x12c25eec25f0b1a 0x94a0a4c4b30292 0x2f861648bdf853a 0x2f140bb820917b1) (w 0x13cc5e2c4d50382 0x2a459b4bd989e2 0x16f439e875b17c7 0x2f661768bd90b7e))) (q (q (w 0xb3c21281091039 0x5dc3c8803d0072 0x13cc26982310b7e 0x1e1431187830412) (w 0x13bc1d185770c42 0x6ec115822d09e2 0xec40e4be58382 0x2f645f24be7807e)) (q (w 0xb6c1708bbc97b3 0x24cc1e04bbd89de 0x13d4212888297cb 0x44c082488389e2) (w 0x5dc22f803d0072 0x2ce42df85bd0586 0x70c27884d30462 0x2f64279832f0656)))) (q (q (q (w 0x2fa60e081bb0456 0x2fae0e0811317cd 0x2fb621680a90f4d 0x117c0a68beb1675) (w 0xcac27883c31012 0x2f643b384f3065e 0x1e145f481bb0456 0x2c42197c1c10e7a)) (q (w 0xcbc3ad85bd0606 0x2fa427981c109e2 0xcbc2df8bc4865f 0x2252197c4f109e6) (w 0xcbc2db84d5029a 0x1c5c10484f309e2 0x117e1708844865f 0x13c38b480985da))) (q (q (w 0x16442d08be09623 0x53409684dd0e56 0x13c458881890316 0x2c4638b820909e6) (w 0xb8458882ed1089 0x8b419784df0ee2 0xcbe38b81c10376 0x1d9c588c10f109d)) (q (w 0x1dc43e184b2978b 0x13cc27781c30382 0x13cc278875297b3 0xb2414e824a8ea7) (w 0x6445f4c20917c3 0x2cea0c6c32f031a 0x16dc167810917ce 0x13c40c684d50462))))) (q (q (q (q (w 0x824279832b0382 0x1caa0c6c72b04ae 0xa740cf8ad50496 0x824197818d0592) (w 0x1684126872a95ab 0xa7456a81990b22 0x8240c6819f0592 0x2e439e418d865e)) (q (w 0x8ec3954ad5831a 0x67c56a8b211677 0xcbc0c6873d0ea6 0xc1459d8bc695ab) (w 0x1d4c26e819f15aa 0x63439e85bf02d6 0xcbc279832b09e2 0x10941d683c6831b))) (q (q (w 0xc0c3ad818d05da 0x194c0e781b295ab 0x160c2e581611702 0x181c01685310a66) (w 0x1e9c16489b90c12 0x5f425e8209100e 0x13843b8818d084a 0x2e0619784e30f02)) (q (w 0x6345c0845b0f09 0x2f9e22d818c978f 0x2f9c5f5c8070f09 0x13540a6818d084a) (w 0x2f1c2de84f109e6 0x67c59d88c8978f 0xf545e3873d0ea6 0xdb456a8305079e)))) (q (q (q (w 0xf560c6832f0656 0x13cc27885bf1761 0x22845c087849193 0x1bec27881bb0462) (w 0x232439e84f30386 0x2ce45f54ad5865e 0x1cf456a814d0326 0xcbc27984f11192)) (q (w 0x6361ea818d084a 0x74c5408a7d0f9d 0x161c2c185cb0672 0x1e84484856b1406) (w 0x6343bc82090a56 0x8a408586d2865f 0xb3c197c32f0f02 0x2b5610483d58592))) (q (q (w 0x14ac3d0858316b1 0x1de436982290f02 0x42c1674b59831a 0x1d6c5ac8b818412) (w 0x2ec656a873d0b82 0x13045b8822917b5 0x42c13087670da6 0xa745f180a9021e)) (q (w 0x13d45ec82cf0592 0x6343bc820909de 0x16ec39e85b90eb6 0x1cac2c88bb10f0a) (w 0x2f1e2d88bb29763 0x2f6e1788a81061d 0x13c427a84470c35 0x2fae227861a97cf))))))))) (q (q (q (q (q (q (q (q (w 0x9ba5f7c13b0ce9 0x16d45ec4bf18476 0xf141304bd98ee2 0x2fd609884a697e7) (w 0x2fde1d680a311c1 0x1de413c823b04e6 0x2f8a5fcc75b031a 0x6345fdc77905e6)) (q (w 0x1cac3ad8bf90e7a 0x74c2534bf99762 0x13e45fa44a7839e 0x135c087810b072a) (w 0x1974326817d0ce2 0x14b425381b30d1e 0x13e42b4856d0a5e 0x18843c18781053e))) (q (q (w 0x291c08787671612 0x126410484f108b6 0x291e3c2818d0ef2 0xb3c1978209059e) (w 0x2fbc0d3432f8412 0x69e13c823b0dfa 0xcbe104832f0591 0x8ec13980b3034d)) (q (w 0x2ec4197873d04f2 0x69e5fc872b17b2 0x69c0ce819717c1 0x2ca20cbc2090e56) (w 0x67627884f50b72 0x1efa0d3c633147d 0x4b45de83110982 0x82402781890316)))) (q (q (q (w 0xf72197c18d0ef2 0xcbc3c146fd8172 0x13bc1d185770c46 0x8ac116876709e2) (w 0x65c38b81c10376 0x55c4dd825a865f 0x2ca615087ce9377 0x62406281590159)) (q (w 0xf0c087804f1796 0x65c38b832f0412 0x46a5d8c18d0ef2 0x180c29a810f171a) (w 0x10b43c685850762 0x1de41978bb10eb6 0x18842bb432f831a 0x1e3627784f10746))) (q (q (w 0x2f125d8c1571129 0x8b419787850f1a 0x7040dd81970456 0xbe405588b6832f) (w 0x8ae326865c8157 0xcbe2e384090bc9 0x1caa3c6c29d0591 0x6660cc819f17d2)) (q (w 0x7040dd8575045a 0x6640cb48b7832e 0x16ec15f88a88333 0x13c5e5873d177b) (w 0x6343bc820909ea 0x22dc0cc8717178b 0xf920cccb110ece 0x1e123f7c0b90fde))))) (q (q (q (q (w 0x26ea45bc19915aa 0x6343bc8ad585da 0x16841264be18e2e 0x165c1264be98b22) (w 0x4b45f483e5046a 0x96c0c2829d0e56 0x55c1048be10592 0x6343bc88b70e2e)) (q (w 0x2fa6212880697c3 0x22dc38b815717c2 0x6643c2818d0ef2 0x2f860ab8260916f) (w 0x28c5f083d50e2d 0x6343bc8209116e 0x9f21eac1990f0a 0x65c12b83d5033e))) (q (q (w 0x16b4129872a87ab 0x2594096829d0b2e 0x1cac11d85b50b5e 0x63427984f509d2) (w 0x1c5c1ea873d0b82 0x22de10482c9032e 0x22dc0cf8b3b023d 0xf5439e85c1032e)) (q (w 0x21444b38716823f 0xb24085829d16b2 0x8241398591059e 0x47c3ad81990f0a) (w 0x1d6c0c6877917ee 0x2d9c45a43d5823e 0xa8414f87bf0862 0x2f243c185c50f22)))) (q (q (q (w 0x8241d682c9053a 0x8b42ba818d0ef2 0xf540e081bb033e 0x1e140cb811f0eb6) (w 0x1d6a1eac72b0332 0x20c116811f16b2 0x1e140dd81c1045e 0x2fec3ad422f8332)) (q (w 0xf5439e818d023e 0x26ec5f9880687ab 0x2cec39e48b782ae 0x6343bc8717116e) (w 0x47c3ad81990f0a 0x42c16848b787aa 0x22dc11486d30412 0x29cc5c387909677))) (q (q (w 0x129c2fa8783053e 0x2d6c29b8b3b053a 0x15d427287710932 0x6343bc84ef09ea) (w 0xf542cc811f0eb6 0x6643c28197116e 0x9ac0bd411f845e 0x198435c419796fa)) (q (w 0x8be02083068333 0x42c025883d07b9 0x64c5ec872a84d7 0xbcc3ad43d5823e) (w 0x8a45c086d2894f 0xf54456852b0f02 0x6343bc811f029a 0x47c0a68bd687ab)))))) (q (q (q (q (q (w 0x2f621eac3d50412 0x64c164872b148e 0x674310822d059e 0x8240dd83e70b72) (w 0xf543c281c1023e 0x65c47745758ece 0x1d6c2dc844717ce 0x70448b822f05e6)) (q (w 0x1de408f814d0656 0x1d9c1ea8785031a 0x16d4395418d8aea 0x6360c687711766) (w 0x1c5c11686211789 0xf543c2818d0326 0x47c0e081bb0ece 0x63629787ce823f))) (q (q (w 0x179a08fcb11023d 0x85438b41978b8a 0xf5646182c917b2 0x1f3a2baca7d14fd) (w 0xc1a41ec4fd09f6 0x129c18948b78076 0x1b4c1d3804b033a 0x129e1bc832b064a)) (q (w 0x1972523c3dd0eb5 0x13c4724b3b92fa 0x2d662068a5091cb 0x2a362548a8d0949) (w 0x180a5adc23704b5 0x260a5bec42f0a6a 0x13c42bd8b8186f2 0x43c3c0811f09de)))) (q (q (q (w 0x2af455a84a89767 0x43c20682e112a6 0x1dc424c8a7b14e6 0x43c3c0817d09ca) (w 0x171c356899e978b 0xb3c10587cf0cc2 0xdec2068abd131e 0x13a424f8983070a)) (q (w 0x12f45d98bc50e2e 0x2e04543499f821e 0x2a1e087811f09de 0x15ec59c837911c9) (w 0x47c27984ef09e2 0x1cf44418a1c91cb 0x137c39583bb0152 0x1c5c02780c511ca))) (q (q (w 0x267c3bc85b7150e 0x1e04230810f0c4e 0xbcc52348e58bbe 0x20724cfc31305da) (w 0x2a43ad8ba70102 0x267c3bc87530e7a 0x12c08580c50146 0x122424183a30da6)) (q (w 0x13c42bd837908ee 0x13cc277832b0382 0x2e4223bc621023e 0x1efc1678537102e) (w 0x141c55a44899442 0x12260248488933f 0x30c18a4a4792de 0x4c2543ca4705c2))))) (q (q (q (q (w 0x18e42838b818c9e 0x27b417084a50952 0x12243b88499018a 0x102451744898ee2) (w 0x19b45e2c2e11767 0x122408583950d1e 0x12645398a871502 0x138c27287790ee2)) (q (w 0x18843c2817d08ee 0x1b4a23bc7810ece 0x1a9a244c3a315be 0x142c4cb8a818c6e) (w 0x179c168833f039a 0x2a1e51085c50f5a 0x266c0968939030d 0xa74150872b0b6a))) (q (q (w 0x1c5c0278a21150e 0x13040c34939893e 0xb6c25c87bf025a 0x13cc2778979062a) (w 0x2ecc3364a87809e 0xc2c17883950d1e 0x14d42048a129793 0xb143df87ad0bce)) (q (w 0x12e4096818b041e 0x136c5e4831105b6 0x127c2e284f309de 0x42c39585b5150e) (w 0x13c25e84e91272 0x1e1438b84890af6 0x13c43c0811f0ece 0x288c44a493989de)))) (q (q (q (w 0xbec26e867d029a 0x13cc27883c30b7a 0x62a33ec2ed0ef2 0x1d6a543c12f041e) (w 0xd6433e8607078a 0x3144b8845f005e 0x137c3b885c51442 0x47c244857b0ef2)) (q (w 0x13c27784f10f02 0x2f264b887708cfb 0x47c2bd877909be 0x1e0424484ef09e2) (w 0x26bc1ca4bd78ece 0x2f144228359135f 0x42c5eb84d705c2 0x1de426f87710cfa))) (q (q (w 0x1c5c244857b1272 0x1d9c310878508ee 0x47c27784f111ca 0x2a45a044778f02) (w 0x135e24c89ed078a 0x56433ec2f9122d 0x24e6219831c91cb 0x42c3b383a30da5)) (q (w 0x12242be4b41821e 0x122608f84ef09e2 0x101c207835f0d09 0x12243b3847108de) (w 0x13c062802f0c66 0x15f45a0837912f2 0x122608f84ef09e2 0xe8c2538a470f09))))))) (q (q (q (q (q (q (w 0x138c3bc8b4106f2 0x122438b84e50ee2 0x13c408f85790afa 0x1d9a244c78109de) (w 0xde45a084891306 0x13bc27884770afa 0x69a23bc781023e 0x11c42368a11070a)) (q (w 0x17ec4cd8403025a 0x13bc27a872b055e 0x43c38b861d0f0a 0x11dc3c186230ece) (w 0xcec23844898f02 0x1222253c385062a 0x1e0c25e84e90b62 0xeec395448988ee))) (q (q (w 0x288c1674a47885a 0xdec30385cb0d02 0x137c52389b908de 0x18743c284890ef2) (w 0x43c38b804f094e 0x11dc3c186230ece 0xbc0d344898f02 0x15ec1bc897908de)) (q (w 0x13c06284a70912 0x188c3c28767021e 0x47c27784f10c3a 0x1c5c23b87830f02) (w 0x84c1668bce8913 0x11dc3c183a30da6 0x12242be8b410e2e 0x1e0408f84ef09e2)))) (q (q (q (w 0x100c54b8bc8859b 0x2d04166876708e2 0x1c5c244857d06f2 0x47c27784f109ea) (w 0xb3623b87830f02 0x122606289ed0c65 0x11c2523c0490c65 0xb7e1c282df13ca)) (q (w 0x12245e4c0491019 0x29ec16f89550d0a 0x2f1a244c10f0932 0x19925e3c77109ca) (w 0x199610d80490c62 0xbb44d681cb0626 0x2f5404182cf0596 0x15ec39e8379074e))) (q (q (w 0x12243bc84e30ea6 0xcac19284f1178e 0x1e140be811f09de 0x188c3b3810f0c3a) (w 0x25ba041c7810f06 0xde41d186d30096 0x10945a7880a874f 0x11c423787850806)) (q (w 0x1dc41d387670912 0x13941bc8b410ef2 0x20c2bc857d09c6 0x1e0423b8783059a) (w 0x47c27784f109ea 0x16cc1578b708107 0x1d9c39584ef09ea 0x1d6c2de8bb6859b))))) (q (q (q (q (w 0x14cc164829f170e 0x8542b6856b09fe 0xe9e04185c5106e 0x179423bc55f0f7d) (w 0xe9c1bc84910806 0x4242e28791084a 0x2bcc3bc43a78106 0x20c38b83a70913)) (q (w 0xb343c18625059e 0x1d9c2ff855d042a 0x2bea1d3c0830e2e 0x1d4e31b864b0186) (w 0xc523c0c15713a9 0x2bee19b896f809e 0x2d0632e81550c65 0x20c38b898b074d))) (q (q (w 0x2d3e10a856c874f 0xa745c3c2150591 0x20c30f8bcf176f 0x2f1e1d387850e2e) (w 0x16ec3ad83c90e79 0xafc5f54bcf8b72 0x1e4c054873d17ab 0x2f5e5e784f109ea)) (q (w 0xafc13e89670495 0x2f9c164829d0e56 0x1e145e78bd70eb6 0x1c5c10a8717074e) (w 0xbcc55f49678106 0x16ec2db873d0ef2 0x265439e4bcf875a 0xa7c3a982bf0186)))) (q (q (q (w 0x186c3a9c2cf0592 0x1e1427884f5179e 0x1c5c28084f9074e 0x1e0c4b384250106) (w 0x1d4c5f34bcf978e 0x1e145e7875b0b72 0x13e438b8501074e 0x8540418bc70f06)) (q (w 0x2f9a3a9c0830e2e 0x259c3b34bcf8b72 0x171c1f685e492cf 0x1a5c26d866c97c3) (w 0x15b45f083a70872 0x1e0c3a9856906c6 0x1d9c4b38083178e 0xe9e38b8083042a))) (q (q (w 0x1e4a3a9c10f1439 0x29c31d4967817a 0xe9e4c483a6978f 0xe9a5f3c40f0f9d) (w 0xe9e0418717042a 0xf1c3bc82ed1191 0x18243cd873d0a56 0x1c5e1d380830792)) (q (w 0x1d9c38b8bd70f09 0xb3616687828e2f 0x2f525ebc27904e9 0x2f562dd84f109ea) (w 0x1e125f5c03f0609 0x1d9c3c88bef97aa 0x13841ea4bf3859a 0xe9c461872b0ee2)))))) (q (q (q (q (q (w 0x21c433a43d58106 0x179436984030726 0x20c1d384f90e42 0x1dc42708bd88ceb) (w 0x1cac08a89490cea 0xf561d383d5053a 0x1dc433ac2e11301 0x96c0a684d509c2)) (q (w 0x13c41ea85870b06 0xf561d3808309e6 0x6407280f70121 0x16d425c82e9003a) (w 0x100c3b887c30da6 0x230c39581090216 0x70c0e082cb0bd2 0x47c27984ef064a))) (q (q (w 0x23ba08fc083074e 0x38c183847b01ea 0xba400e800301da 0x2f3c0ce832b064a) (w 0x126433a419d822a 0x1f0c2da84b8864b 0x674192832b8ee2 0x13bc08f829d0e56)) (q (w 0xf543bc83a709e6 0x7040e18bcf0106 0xb2208fc73d0b72 0x15d20cec2a10422) (w 0x47e08f85870b92 0x16e41ea8779033a 0xb343b387910f0a 0x1cf438b875b0106)))) (q (q (q (w 0x43c552467597e6 0x19d604186750da7 0x1a4e33786930825 0x10b43c285bb1105) (w 0x1c8620584708e2f 0x17ec3e1c4031255 0xa7427784f50b66 0x1cac08780830596)) (q (w 0x159c1b187b29107 0xb344418782979f 0xa40138bdc859b 0x23243bc47838152) (w 0x2cdc31d82ed05f2 0x2d9c18e83a7017a 0x1e142e284330862 0xeb4166867517aa))) (q (q (w 0x2f4413048838eb6 0xb342e2843116ce 0x19d41af80a9075a 0x13e416d832a9193) (w 0x7041f68be1145e 0xe9c27984ef0386 0x70604182cd0cea 0x2d9c31885871699)) (q (w 0x232421c8b610d2e 0xeb455f835f059a 0x220c39e81c10cea 0x12aa195c75b0ece) (w 0xefc32884ef8262 0x10cc41b85e5063a 0x19d41d3817d0b8a 0x2fbc04182cd09f2))))) (q (q (q (q (w 0x2c9c3b889cb0382 0x1dc6166872b074e 0x18cc34287a516cd 0x2afc062835f0f06) (w 0x19d43b8873d0152 0xb3439581c1075a 0x1cac3ad87670656 0xcae0d986528383)) (q (w 0x13fc2f283370acd 0x2c8424487848ee3 0x9e411d80b917aa 0xe9e16683a70106) (w 0xf5616685bd07a9 0x1de4579811f0f09 0xe9c39e819d07aa 0x7043b38083059a))) (q (q (w 0xd6c1af830e823f 0xe9e27c85668383 0x1f3a0b0c32b02c1 0x47c395432b8ee2) (w 0x24ac5108be6823f 0x1714041810f106e 0x19d42178429059a 0x17143028533023e)) (q (w 0xcaa1eac083059a 0x1de4260815b106e 0xbb411b814d1142 0x2f8c3d2825d04c2) (w 0x109c38b873d0152 0x70c37d81bb0856 0xb3408f867509e6 0x6ee1ea87850106)))) (q (q (q (w 0x1d6c2dc862b0c21 0x13d41ea87850376 0x19d4212855d09e2 0xb3408f84610bbe) (w 0x22fc3d040838106 0xeb45b3411f8a56 0x70e2e687a08377 0x11c2166c5830989)) (q (w 0x290a195c40f070a 0x57405543d5881e 0x122617087b88157 0x1372186c30d0781) (w 0xc40c444f18606 0xd8c1ad856a89e7 0x19d6085874a89eb 0x32c2ed82b50535))) (q (q (w 0x1a7443081c50026 0x8ec038807700f2 0x2e2a37dc0830dba 0xd7c1e54717889e) (w 0x187c49d472b8f26 0x1d6e05e82ce8e7b 0x2f1c31d82f90795 0x136c27f856c8ecf)) (q (w 0x1de61f68a2e8ee3 0xbe40c48025166d 0x7f40bc478582b2 0x2c5415f81050072) (w 0xa0416447b9822a 0x2cf425248838472 0xfc434282e30782 0x1d6c3c983cb06be)))))))) (q (q (q (q (q (q (q (w 0x18cc441858f075a 0x1e141d687670c72 0xabc46b47858932 0xa1c1f948838c46) (w 0xb8c4f283c0850f 0x245c1b0853c917f 0x26c44e8817f115a 0x23264e786ad0d72)) (q (w 0x197c18e84311371 0x27440bf88ad0a6a 0x18e435688c91362 0x2394105820f0ece) (w 0x188c20f89ee915b 0xb2c05e872a9193 0x263c14f84090d0a 0xeb431c86330cbe))) (q (q (w 0x1ee622787b88e57 0x2a8246bc3610f79 0x2cc45a987df089a 0x20c08a8623055e) (w 0x273e18d84129363 0x22b24f2c44f1595 0x854107820b0e56 0x126447288bf0f0a)) (q (w 0x11c2794785875a 0x13ce5e3863b0796 0x58c0d882a3058d 0x2f405f8a870312) (w 0x10241f687930547 0x18c418e86730ca6 0x211417a82ef0c66 0x25c4170883f0466)))) (q (q (q (w 0x185a456c3ad09e6 0x280a472c2bf0c42 0x290e21989ef9756 0x27be35889ef0cb9) (w 0x22fc550c5830c09 0x2cf635c831d1756 0x1abc2c588bf0cd9 0x280c2e6853b0512)) (q (w 0x2cf432486610192 0x83c053872a967b 0x10244c74b4d8416 0x287a5e8c6850cba) (w 0x2cf45b04bd58812 0x18ec3488394967b 0x8cc42282f505de 0x84c2ae897105c2))) (q (q (w 0x272c5a648ad915a 0x1e242278b8b0f0e 0x8544dc87690e7e 0x29c31c875b1446) (w 0x2e2c3c44bd98f26 0x290c3b4873f0f0e 0x194c1518a23042a 0x18c431c86b90ce6)) (q (w 0x10940538bc70c66 0x8cc1f6880c8547 0xeb44b8883f05ea 0x2e2e1e5867386be) (w 0x22b45ec83ad0546 0x2d343ad42a38f0a 0x2f1418e4b4d9396 0x272c1d684f317bb))))) (q (q (q (q (w 0xb145ea8b3c97cf 0x2f443198047018a 0x2f9c10a820f0416 0x272c5a683cb06be) (w 0x22b45ec83ad0546 0x101434242a38f0a 0xf1c5c6846d06b2 0x11c23c2c3ad08de)) (q (w 0x2ea44f388ad8466 0x2f1c31987850856 0x25fc59ec10f014e 0xa8e1518bd9821e) (w 0x6bc0d88bd10e35 0xabc20f892e835f 0xbbc5ee492f8b66 0x2f725e8c3ad078e))) (q (q (w 0x272c5e883c516d2 0x2f1c08a892f0e36 0x2da6151849f017e 0x2f725e8c115125d) (w 0x141c2f34bdd8c76 0x272c17a8bdc97cf 0xf2c1af8bd10e36 0xeb43888b690f26)) (q (w 0xf02151c2a3093e 0x18ec4f3831d05c6 0xf2c014842b084e 0x43c59e80c50f26) (w 0x2afa151c3ad0546 0x2a43c983ad0ce6 0x272c5e8871a8ce7 0xfb44f3831d0e22)))) (q (q (q (w 0xd7c24f863b107e 0x2a43c983ad157e 0x2afc17a82a30ce6 0x8e2151c3ad0546) (w 0x58a143c587050e 0x2cf60c3818b03d2 0x11c1e58031030d 0xd6c4bc4b69814e)) (q (w 0x170c3014bef86be 0x188c4fe4bf38bf6 0x1ddc3b6878913fb 0x1cfc57b874297eb) (w 0x17242f34bf78e72 0x6240d6816297f3 0x58e59e8b6b0266 0x18e44dc8a230eb5))) (q (q (w 0x73c1634bfb814e 0x58a163cb6b0266 0x194c3278bfd85e6 0xa8c05f86310c72) (w 0xf1c3c980a70152 0xd6c18e4bff875a 0x30061e28bc712f2 0xa0450184bf0b1d)) (q (w 0x30161df83109807 0xb2a603c3c5017e 0x288c0c385cd1806 0x2ffa601c75b16d6) (w 0x8541ca4c07980e 0x25e4163818b0426 0xf146008ba90636 0x18e4327868f0c66)))))) (q (q (q (q (q (w 0x10e2163c0a70c62 0x58c34b80bd1806 0x18c432986390c9e 0x11c405480a7017e) (w 0xb1c18b8319066a 0xa8c1d68c070782 0xb1e05f80bd17fe 0x279c1e0833508e1)) (q (w 0x18ec5b58b689803 0xc72601c65109e6 0xd7c1518c0315f6 0xfb41d682c70796) (w 0x58a603c3bf17fe 0x18c431c86530c9e 0xf2c02782f305ea 0x302616e831c82c7))) (q (q (w 0x30220b1c3ad02c5 0xeb41e5835f0862 0x16cc2da86189813 0x7440e782510bd6) (w 0x197c511818b025a 0x163c0a78235046e 0xbd434186391322 0x10e41f8804f05e6)) (q (w 0x58c12b827d1812 0x1a7c5ff83cb06be 0xf0415182c71806 0x25fa2f5c3ad180e) (w 0xb1e16385eb021e 0x17ae0c38b6b0311 0x19c0e286fb0e09 0x39c0768143019a)))) (q (q (q (w 0x8ec2da86dd04a6 0x1c5c38e46fb8106 0x163c2e385cb0e36 0xbbc341831d050e) (w 0x1c2c1df82f305ba 0xa1e1d683c70c72 0x113c1f786070e39 0xde419b848d063a)) (q (w 0x100c177831507ce 0xf0c1e382870782 0xa1e3888115075a 0x51c0a186fb00dd) (w 0x107c157825301da 0xcf421c88270e36 0x16d418b83190666 0x109438881150476))) (q (q (w 0x1bee10682ce87df 0x2dec5f087058a16 0xfc438d898f101e 0xd6c246831d083e) (w 0xfbc18983e706f2 0x1a7c38983c3077e 0x109438881150d5a 0x28c14383c50622)) (q (w 0x30045d442878e16 0x18cc14387850856 0x29c05e80bf178e 0xb1c15183ad0152) (w 0x8e438b81ae850f 0xfc4218858f0e3a 0x18ec3198687063a 0x1c2c17982f50c72))))) (q (q (q (q (w 0x203a0d7c35f075a 0xabc430871b03ce 0x163c11a8237049e 0x18ec343831d07e2) (w 0x9f417982f50c72 0x1b741d681af04ae 0x20c1af87130b6a 0xeb41e5879305ba)) (q (w 0xa1c15183bf0e22 0xbd431d41af858e 0xf2c1af831d07df 0xe641bb478587da) (w 0x714294807b001e 0x33403785670d3a 0x3b438c80cf0196 0x50c08a89b101ce))) (q (q (w 0x1c6c157899b028e 0xccc2088337067e 0x6bc1e084030f0a 0x16d436e83c30e22) (w 0x1e4c21282a30e26 0xeb414383cb05da 0xc7203dc083058e 0x314014863b1802)) (q (w 0xd7c03d810f084e 0xa1c3c983ad0796 0x6be3dd873080f7 0x1cbc39287170e61) (w 0x85439642878e3e 0xafc454875b0c42 0x6bc39885a10b4e 0x9fc38f872517f6)))) (q (q (q (w 0x1ec3c980a90146 0x2f1c49c8286835f 0x85424c89ee8547 0xa8c3ad88bf0416) (w 0xa1c54384310866 0xeb405380bf0c66 0xa8e1d68b8b0ce6 0x2da411cc6390471)) (q (w 0x263c25084a30b1e 0xfb41f88be10782 0x290c21c42c7875a 0x1a6435782151446) (w 0x19b4340876709e6 0xd7c163831d0cde 0xa8c4e58b4d0796 0x1cb2151c3ad0ce6))) (q (q (w 0x84c10a86c5159a 0x1cbc20f81150eb6 0x2bec1e042c78e4a 0xb1c151816289e7) (w 0x13cc18e42c7884a 0xd7c05484311812 0x2d4a279c3ad157e 0x1c94212866f822a)) (q (w 0xb1c27987310c3e 0x1c941e1872f083e 0xb1e1d682a31806 0x10cc2e281bb0639) (w 0x8543ad44f38862 0x2f845bd850b02c6 0x1ab418c83ed07e2 0x10e20b1c3ad1806))))))) (q (q (q (q (q (q (w 0x13cc34f816317de 0xeb41518c03058e 0x26420b1c07b035e 0x263c17a880f029e) (w 0xd7c21c83ed07e2 0xb1c2798163157e 0x6bc1518c030d3e 0x11ba0b1c3ad00f6)) (q (w 0x2f45e3831d06b2 0x6be3c983ad078e 0x25740d782e310ed 0x2ff41d68793017a) (w 0x18c431c86530c9e 0x1e4c05380a9017e 0x3120d7c3ad078e 0x43c23842a3821e))) (q (q (w 0xf04339c335058f 0x2f64601831d13ce 0x6bc213842b075a 0x1ec384816382c6) (w 0x6be1508be680f7 0x16dc2a782c110f9 0x21f63108b528f0b 0x203245fc29f17f1)) (q (w 0x143c2b342ef85de 0x25760ba84d89273 0x27e24c8c5c30c0d 0x26c62fc89e309ee) (w 0x1cdc4f7c61f0fed 0x26bc18a49f98ba2 0xabc31189b09487 0x2bee3b6878917ea)))) (q (q (q (w 0x159a4f2c11913c9 0x211a5a6c35906c2 0x14cc3044b69893e 0x2ea603880429717) (w 0x137c2a0849d1671 0x2f9e2dd827697b3 0x1a125f7c33f0a1d 0x1d8a5fac4110812)) (q (w 0xc5c4e74bfb883e 0x2ff62c385e4939f 0x2ffe30f861d0ed1 0xbba600c03902f1) (w 0x186a177c2dd05ea 0x1a4a601c10506ea 0x1f1627a83ed0f8a 0x301e094812704dd))) (q (q (w 0x104a5e9c54117a5 0x2f02209c9dd07da 0x2f062db849d0a82 0x302639286230e59) (w 0x251e300852b128d 0x1cfa605c5a30961 0x2c22606c7370c46 0x12c2607c5b70a9e)) (q (w 0x2f043964c1189be 0x304e39387310e52 0x16c4608c49d1821 0x1c9c39483e30e5a) (w 0x71604181c4982b 0x2182154c0830551 0x20c40848618106 0x1ea604187a89023))))) (q (q (q (q (w 0x1f62419c0831065 0x20c3f347d98106 0x204e04188128fcf 0x2402492c0831249) (w 0x20c00449018106 0x3e041800e8013 0x28b2009c0830025 0x20c4e64a2d8106)) (q (w 0x28e60418a38939b 0x29da51ec0831479 0x20c55b4a778106 0x2d160418b44956f) (w 0x2cba548c0831521 0x20c5184b2f8106 0x2e260418b889463 0x214a5d6c0831759))) (q (q (w 0xcdc18740838106 0x305e0e8813290a7 0x1c1c37f8bc10ded 0x263260cc1270de6) (w 0x24364498d8b92 0x58e0be81629837 0x13e449888b10bd9 0x307611c858e9263)) (q (w 0x2d8260fc3ad107d 0x2e7c2914c2187da 0x3b450785fb06a6 0x2400986ba941f) (w 0x3096464873e9847 0x283a613c0130d45 0x283e15785d10b66 0x24009800f0d79)))) (q (q (q (w 0x30ae15f8b349853 0x8e432a81b102bd 0x1ec426282f90c72 0x19f411c415f8932) (w 0x57c29e81b103de 0xeb42c787670d72 0x2cfa0afc49902c6 0x3c60d42f989c6)) (q (w 0x12ca32ac0130a7b 0x19f627281390a2a 0x4a40928b250de5 0x4e428a84b4964b) (w 0xa743604c1b89ca 0x16d412588e90d83 0xc6421c4c2d827a 0x4c34e4317862e))) (q (q (w 0xb045624c2f8012 0x30c625f8ad2958b 0x281a619c2c10389 0x16442d88b090ae2) (w 0x12442e885f70bf2 0x1f262c887c8940f 0x30d61d687670e51 0x30de4c78abd0cbd)) (q (w 0x6ea61cc05f0041 0xa41e54c3b8f4a 0x43c5e380c50c76 0x10ac18e8c3d875a) (w 0x30b439c4427884e 0x19cc2134c2d8e82 0x1ea213c3ad0782 0xc341e5467384f2)))))) (q (q (q (q (q (w 0xd7c55f430d875a 0x30ee0548c3a987f 0xd6c1e580bf0625 0x109c1d68b6106be) (w 0x4f42da88989883 0x13dc14e8c1f0e72 0xb6c6208be117aa 0x226603d83ad0782)) (q (w 0x15aa61fc3ad187d 0x7bc5ee850b0616 0xc4319880f0d52 0xc3406282c504c2) (w 0x2f545bd80a90796 0x30fc5b083f117c2 0xf042138899061b 0xf0416e898f075a))) (q (q (w 0x138457c46a9875a 0x16d4179877d1133 0xb6c60f8775027a 0x58c38d8abf0782) (w 0x1aa61d686a90e82 0x2be6004800f184d 0xf025eec6a90e3d 0x2f744c783ad061a)) (q (w 0x30ec38f430d884e 0x1aa439786a9061a 0x14a42b38772861b 0x4d455b8bad0c42) (w 0x170c2dd829d0496 0x2c943bb87630bda 0xb8c19a833d0376 0x109403d8b271882)))) (q (q (q (w 0x8ec1d683c1084e 0x7c2354c30d0ce6 0xa401580c5058a 0x19741e585390062) (w 0x8e432c80a70d62 0x24c40af84a10b1e 0x17a41d683c1131e 0x2bc350402b96f6)) (q (w 0xac3bb87bb016a 0x92c12b807b0276 0x17a414e824f0b6a 0xfc45f0823b0ce6) (w 0xae18686a90636 0xafc0b5875104ed 0x1ec4051872d0e52 0xd6c1b183cb074e))) (q (q (w 0x109c1718b6106be 0x1cc42dd807b0782 0x57e18683ad0056 0x30d418bc69f062d) (w 0xc5a1d3c2ed0dd2 0x1c9c1d383cb178e 0xc34213815f1882 0x57e03d802b075a)) (q (w 0xac1d68b690781 0x1ba44708728862f 0x1c9c1d682ed078a 0x1ab4382880e874f) (w 0xf2c5e380bd014e 0x2f845bd8317074e 0x1ec0af831907e2 0xac1d6898f061a))))) (q (q (q (q (w 0x1a8c430878e8057 0x9bc05a80af02ca 0x16ec15f87bb180e 0x58c38d815f8476) (w 0xc34339802b0f16 0xf02015c02b0e5e 0x2a12186c3ad05de 0xbcc12986390d0e)) (q (w 0x1d8c09e82af05ea 0x17441f889ef0b66 0x2afc18683ad157e 0xeb4213802b13f2) (w 0x4f41578928861b 0x16cc3a187770152 0x1ec0158c1f061a 0xc3433987e2861b))) (q (q (w 0x494128430d8056 0xb0456343178252 0x128608a8490874f 0xf0c20f861f0cdd) (w 0x1cc42138725084a 0x148a015c02b061a 0x3b42fd806500ce 0x16dc1608b6e861b)) (q (w 0x159c106853e884f 0x3143c1880c8a47 0x196661e89e68a73 0x57a215c02b0856) (w 0x3c35d46878fc6 0x1aa6363805f00ce 0x10441f681c116c1 0x308a382c02b077e)))) (q (q (q (w 0x1f123a8c6bb00d6 0x1a243b387870a46 0x45434c869f10fa 0x100c21283c30872) (w 0x1a4c19b833f0ed6 0x1d045f1835f07da 0x148e01583ad0e0a 0x1d9c29f470593f2)) (q (w 0x159c3e2868903d6 0x10e419b86990d3e 0x2f8c27b835f0d26 0xabc3eb85fb17fe) (w 0xac1f68403075a 0x16cc2e885df0856 0x148e21585230e0a 0x14fe2da813d1131))) (q (q (w 0x28c5b0835f166d 0xac20883ed0f76 0x148c215823b0ce6 0x1ec33986868d13) (w 0x2d82291c5230d12 0xac1f6840d0822 0x14e2343cbe306be 0x2a41f684650816)) (w 0x1c92232cbe306be 0x14e60158465022a 0x1a2623282190f89 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284998),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(21,69275608645719),(43,11275468937),(44,131953274978448),(46,147341873348621),(49,62871706577752443080212613),(61,1376343),(65,1040433780048076967),(85,56630687752199),(86,47282624061446),(105,1126021967399051411),(117,122610311987340),(119,1153060606586691772),(134,6510329873),(141,423387848835186764),(142,8781695141208258961583),(143,69826572509254),(144,9335097462319832539309),(145,1148557009375518910),(152,160531650773029),(153,160535408902181),(164,604186074354943536044875022504),(165,73752887540551840397852809),(175,77078318988208708399734908),(176,30829748429675369062522886),(177,712745),(187,819750800968704134),(188,1035923583082487942),(189,1035927981531652230),(198,279808000370424894123485380652),(203,69827377856572),(204,201764276387884),(206,8389533741),(211,572010485365964806),(215,68727664844845),(217,216057927548972),(221,68727664730189),(224,6375989316),(225,69826572509243),(226,102266259734690),(238,604183654879774629128886812826),(246,30239925592079),(256,68010157747887788702957702),(277,161082346160172),(279,126457663250599),(280,1071984270166769830),(281,6778658893),(284,31889461501958),(293,103366442524836),(298,101167217877125),(309,999917878962077713),(310,855785096552431766),(314,9076653869361651949718),(323,810717210481524790),(331,9076897086833086128283),(332,192970331111500),(337,6509740040),(340,139100905914530),(347,631423777755100320911433457798),(355,6510313552),(358,67627347927078),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(367,454917444944371744),(371,15302492357),(372,13691822212),(373,15302434948),(375,49483862302789),(380,9408924972108949561510),(386,117661570228358),(387,126457663250566),(388,126458200121478),(390,5132068673496845767985538316632209),(395,134152768102563),(398,224306412503116),(400,923326993851793540),(402,68727060881509),(403,932334193106534532),(405,68725986926624),(406,986377388634980484),(407,8389492827),(408,119860593524899),(416,9335178535351878426641),(438,14966907031),(448,1837530776884428881),(457,1040449722765156487),(467,9445881505701805949078),(476,119861130453138),(477,1026920227353051177),(484,6308945975),(490,563003284902903825),(491,569517405619501529370367164550),(492,119861130453143),(494,999917878962077846),(497,1067452076055724132),(503,27448238151),(521,105181121553919363466895396),(531,1148555359436914863),(533,69275742888023),(542,77078319285472674971369662),(559,6778568745),(562,436901396899094583),(571,572025879736983633),(580,6778675236),(589,213861857525859),(592,1153045214564942032),(595,53331481591816),(602,1062977070777794724),(605,1071984270166614182),(619,88859848225870223514075159),(621,8389271629),(631,10773384983336035123240),(632,74357719596934553157288071),(633,1837538475344912471),(634,62128782958640),(646,110016824881920224040419396),(657,1148517419238285399),(658,1135039063399170220),(659,1135037413527748780),(668,6641553015351053836343),(670,981897982156112018),(671,1040457421158785193),(682,1144046262788341934),(683,1080995317645164718),(684,1144046262788145326),(685,1144045712428294318),(698,463902651147763756),(750,1144052860663316666),(757,1315106069525348360),(764,1153060608667254972),(766,9408812373322977894598),(779,1153061708313116862),(780,138553766936645),(790,3186694),(791,1148555905367113890),(792,3219462),(793,3252230),(794,999903583431557270),(795,213858904293420),(796,3317766),(797,3350534),(798,945855437886111891),(800,1148555356550946997),(801,3186971),(804,3350811),(806,3252517),(808,3350821),(810,119860593524916),(811,3350823),(812,53332555784270),(813,216057927614515),(814,217707194990636),(815,222105241501740),(816,224854020571180),(818,33851730937318615227170825),(820,3350833),(821,213861052039244),(822,216060075294796),(823,1153045214564942038),(824,558479892791279660),(825,101717107974231),(826,925713),(828,3252551),(829,3285319),(830,9003096601389706879145),(832,222657145061452),(833,224307217989731),(834,217709342736460),(835,567522278901473335),(836,37480869800107260504367121),(837,3318111),(841,4575224926977527496780),(845,59928753053766),(846,756685010740740136),(848,1026900988382969956),(849,1134987379439861884),(850,1143994578694602878),(852,65894058047291064349802512),(857,1080944183911415920),(858,963850593599782998),(861,819735405523927094),(862,1035908187637710950),(863,1008886589873487968),(864,604183958513249642429562200156),(868,98965845491844),(873,7584096350),(877,15906414724),(879,8855504633851362640032),(881,131406002446470),(883,8560329705973257527462),(884,1040457421293019305),(885,631423777755100336306609701014),(888,1103479775576637587),(890,9261373532570816012438),(892,7674633757517434462344),(893,7583686688),(894,999917878962077879),(896,572011034853392434),(902,77380144857964065217847501),(907,140204712927415),(912,53331683287072),(917,4612077873379498360838),(921,126455917502535),(926,9408979023552627589310),(930,1080990362929848399),(931,1080990366486749295),(932,139653278580805),(933,7583563793),(934,1139511323186765957),(935,522466313918402277334697787524),(936,65894058047291064350457910),(937,8389402718),(941,393239),(952,68727060668464),(956,6376087620),(960,56628540153892),(962,1153061709319823535),(966,1548336),(967,846777897163497605),(968,8523849822),(969,6308945942),(970,95118830076058),(971,8255144004),(972,68726725247044),(973,8523595859),(974,4564057206446336809721012212007047),(975,463909248217432086),(976,69827176570983),(977,1153061708313116883),(978,8254840854),(979,69825297047574),(980,1013422079700615318),(981,9408839395470833500310),(982,69827377725500),(983,103364831633548),(984,60480052568134),(985,4649007398023202455628),(986,9408979022454189686972),(987,1148519072331514006),(988,77077507516117049700319382),(989,1148519072331612310),(990,69827377872990),(991,8523849838),(992,9445881522748867313852),(993,14831984737),(994,4575301489820795904048),(995,9408979022453115945148),(996,135802304004277),(997,76473782561661419192287373),(998,9445872508951536042172),(999,3320765255823988736044),(1000,1126004373065261239),(1001,1098981675520925843),(1002,9408695262688423854230),(1003,1153060609606779061),(1004,105015844151461),(1005,1153060607593439420),(1006,9445872508950931939516),(1007,1153060609002676412),(1008,8781695141206178586793),(1009,139100570443957),(1010,7010591510958125162646),(1011,1148522920622260386),(1012,56631627382820),(1013,8523620443),(1014,77380587593335931865440464),(1015,74357129229051205170684070),(1016,1139534415481462938),(1017,9408668240540568174742),(1018,69826572509278),(1019,1153060609606820021),(1020,7932928714643804045462),(1021,633902378359595187678180262094),(1022,62126433763345),(1023,74357940935341591244529842),(1024,201766424133708),(1025,33854018585810625662386222),(1026,8523595827),(1027,69825297047590),(1028,13355491369),(1029,9445881522749001547998),(1030,49483258363910),(1032,623995533130310267332200071364),(1033,1139514621721690274),(1034,631423777755100322561707524246),(1035,68726255132717),(1036,16980336855),(1037,9335097462319832735908),(1038,76774980719648480066453646),(1039,59380406648900),(1040,75566866777478066511241399),(1041,74357940935341591244529847),(1042,9003074085041039228997),(1043,69827377856604),(1044,76473634987712128990462130),(1045,8855464076159572877366),(1046,62128917282848),(1047,633898146676441616215547707565),(1048,9445818464106941382829),(1049,633901471333153050184327495884),(1050,1148553160883396798),(1051,68727664943149),(1052,62125158744072),(1053,4686036011753440510001),(1054,34156176249234388490338350),(1055,6778749010),(1056,114905475416096),(1057,130300517498972),(1058,4698177577),(1059,15302295621),(1060,8892402627796626964589),(1061,125356539945014),(1062,563017029805252677),(1063,1450016),(1064,9002857885867559002276),(1065,51132458647620),(1066,62128917102633),(1067,1031425482020004013),(1068,53332488224785),(1069,62128917102660),(1070,60480052191270),(1071,67627213692996),(1072,103915996954786),(1073,68725651308604),(1074,6778650694),(1075,1126021967399051474),(1076,140202498285778),(1077,92370050818182),(1078,1098979476296319149),(1079,8707709976289488437393),(1080,990895282853126277),(1081,11275468809),(1082,9335097462319832473764),(1083,53331817504836),(1084,30238717313031),(1085,9003056068993060806820),(1086,77077913344508114606145696),(1087,4169464113549619372064),(1088,563017031214735452),(1089,9335178535360469409973),(1090,7674638263316085088398),(1091,72845455256526777146785932),(1092,1148553160883421371),(1093,90712930852872),(1094,1135011022027194523),(1095,113260906021007),(1096,32988100558865),(1097,9445818464106941358256),(1098,3221561382),(1099,495452589698629654),(1101,9408839390520346411162),(1102,7674638264415596716168),(1103,990895283725664401),(1104,631419243840446821342454792354),(1105,74357239914028594649227462),(1106,9076811514592278274246),(1107,972895730301067411),(1108,9445881521099733999806),(1109,9003074083391569952837),(1110,454916894853013536),(1111,9076694401758298259591),(1112,101167216959525),(1113,1144046262788087982),(1114,38387490413869084560539692),(1115,126457663250575),(1116,6510051376),(1117,569516195697485668369336287366),(1118,13691822245),(1119,8389492795),(1120,77380144799408473029337248),(1121,563017031214735420),(1122,9076870067985173766183),(1123,563012082606833700),(1124,1139543211976859812),(1125,62126970511368),(1126,62126970707985),(1127,9445872497403912192181),(1128,77380587354615461377097796),(1129,563003835598651442),(1130,121504558719036),(1131,572025878461669447),(1132,1126004373065261234),(1133,846777897163235461),(1134,105014636109975),(1135,9445872513900143747260),(1137,9076843046387410083975),(1138,9408924975959052632247),(1139,609139043659283615057878253734),(1140,124806919266468),(1141,8781690634858913120422),(1142,9408911461862038323366),(1143,9408852906269715513494),(1144,8892371100950437871782),(1145,73752924623199418436657316),(1146,43985028849681),(1147,62129655119889),(1148,8523224525002509566087),(1149,8191210148874247389329),(1150,1031425481885761669),(1151,9076874545743393079471),(1152,633902378470018916152197423266),(1153,9076626847213997645974),(1154,8523251547150365401238),(1155,9408852906269715611798),(1156,572019282331623472),(1157,9408965512753543889007),(1158,131951059410985),(1159,74357940935336641697374386),(1160,8191183131675536392342),(1161,72846082459336082153635976),(1162,990895283188793477),(1163,56631627399206),(1164,9335151509363249086587),(1165,4361173682034490242070852326752391),(1166,9076870068535266418886),(1167,633902378211998707192077582498),(1168,42540468488704677714836320578067284070),(1169,9261364533069014925476),(1170,77380661402821424854696098),(1171,9408924972110828724393),(1173,7584096348),(1174,6493974569610130817105),(1175,9335079445719279796384),(1176,6789217039384729919580),(1177,45634967666694),(1178,62128917086216),(1179,6936804533558808641604),(1180,901257829469624505229298466860),(1181,9445881522749001416894),(1182,91812442480676),(1183,508967237811044429),(1184,463926292258414633),(1185,609139043659274608960014188710),(1186,62126433837088),(1187,1000293939306824141793743487026),(1188,14429888659),(1189,3691397153),(1190,9002857884217015459873),(1191,37480722248671019093557292),(1192,1026940575633997924),(1193,6510305348),(1194,69825498669088),(1195,633902378470248625024578281678),(1196,1080994217999442092),(1197,1098981675319574565),(1198,74357498236005667501957255),(1199,9445872510600199241915),(1200,14966317178),(1201,463924642386993193),(1202,3221561380),(1203,6308945953),(1204,77380587633871627382005948),(1205,7674638256168252801157),(1206,8254840870),(1207,5369266217),(1208,6778650665),(1209,9076807012641851195542),(1210,1144034165945630846),(1211,1008928376751702166),(1212,5369282601),(1213,508966137896763471),(1214,26642669591),(1215,2751725590),(1216,563012082607079492),(1217,68725986951200),(1218,62129789739056),(1219,572024229395554336),(1220,794672),(1221,7584096297),(1222,563003834994483255),(1223,8389361723),(1224,16845365342),(1225,9408965508355497582782),(1226,247724370938896392),(1227,69827176046639),(1228,77380144848943668266000506),(1229,1098981675319492772),(1230,184667377475059719),(1231,309517956776577237111638655013),(1232,7248584796),(1233,972895731106496695),(1234,37480832969667857997201452),(1235,6510116881),(1236,6510329948),(1237,59380406452275),(1238,69822679752751),(1239,33853465129440271045066768),(1240,77380587498732848476364868),(1241,9408979023553701462238),(1242,1153061709319749815),(1243,9408979020803647135934),(1244,8523595835),(1245,56629546901545),(1246,9298127387684947132540),(1247,30239724142614),(1248,549493036112388155),(1249,77380587593332632860598448),(1250,56631425687559),(1251,5152356035465265054677792481231003),(1252,68725651152941),(1253,8389435469),(1254,77078356138423477337497762),(1255,1567320846489067599),(1256,59380540940324),(1257,56631426277455),(1258,2751774756),(1259,1135029716073300092),(1260,77380661380308928101482672),(1261,59380540940356),(1262,55531578957860),(1263,9076766462650871070886),(1264,968378385771675814),(1265,9445872497403912167588),(1266,1148550411231920273),(1267,224306882388046),(1268,1139544858291486884),(1269,1548320),(1270,56631627014151),(1271,1148557009979449525),(1272,108312969494662),(1273,563009333827764284),(1274,972895727079120967),(1275,4612140933121606918180),(1276,9408978988365301678134),(1277,30239321489415),(1278,1139543212245655733),(1279,9408947493956987895931),(1280,69827176439887),(1281,8523726907),(1282,77380661434359820882550991),(1283,633902378470181066631986774176),(1284,8892262985418631422092),(1285,71939609662749818444439694),(1286,1085494518219399313),(1287,9408979013656687059104),(1288,56627600588807),(1289,33853944789827131569438764),(1290,15053047628335000698926),(1291,30830929201458765682499590),(1292,609133602644441523650890629287),(1293,9445818460806795624557),(1294,68725987065888),(1295,68725651497020),(1296,8389091360),(1297,222105241526313),(1298,74357830281905344559374511),(1299,1148557009375109293),(1300,981902380337037398),(1301,9408947493957323702462),(1302,77078356138423475190014114),(1303,6174761028),(1304,76473561164703735578198178),(1305,14160724036),(1306,7674638256168252850309),(1307,9445872508951535780027),(1308,633901773896662832675353378978),(1309,633902378211998707191070949538),(1310,633902378211998707192010547362),(1311,1783495277937418316),(1312,122603130593312),(1313,277327586340361188502256353288),(1314,563012083211083824),(1315,3252233),(1316,1130537659238097060),(1317,9076798001593969074199),(1318,609136625549340423124380074134),(1319,1135007168165814326),(1320,828761845627920476),(1321,563012082607030340),(1322,563012082607071300),(1323,72845455265533976401526924),(1324,631425288986193351135894478960),(1325,68722698330144),(1326,609136625549358428175966994566),(1327,8191327264457340936230),(1328,69823657410009289765077124),(1329,1148536114828992693),(1330,77078319244940828349309135),(1331,990904630581133457),(1332,8892267488468502978700),(1333,1148557009375387823),(1334,15053002578593220976646),(1335,53331616104480),(1336,56631627210784),(1337,68726255534157),(1338,218256011231269),(1339,631422266524079377970911060130),(1340,12027736550504988786756),(1341,463924644199129120),(1342,56628540227631),(1343,3800290518202480705580),(1344,200664764760108),(1345,13355319364),(1347,55528357437448),(1348,74355948497810652570968233),(1349,1148538315999994054),(1350,1315106623106613288),(1351,131407076188294),(1352,77380661434355418943291554),(1353,76473782561672966145056988),(1354,7584186385),(1355,9445872513900143747292),(1356,68727060865084),(1357,6778568712),(1358,1044961020786016365),(1359,8892375604549394137252),(1360,8523726947),(1361,130298906689604),(1362,62128917299232),(1363,62129319985231),(1364,9371702662907501707304),(1365,7674638263316085088392),(1366,73753367372096930460377261),(1367,9003074085041173471396),(1368,609136019573626447386241253544),(1369,37480832969667857997201445),(1370,3320765255823049162789),(1372,6778798116),(1373,7583858705),(1374,68725651120160),(1375,47834259308599),(1376,16040059005),(1377,138554573168781),(1378,1153061708514443439),(1380,8302034753247350751377),(1381,77077913344508114605703313),(1382,76473450434700800018350225),(1383,8301967182757513920662),(1384,9445881521099398504670),(1385,441397847553171511),(1386,109408319627305),(1387,9445881516150522241214),(1388,8523368657784919343254),(1389,1153061708313141438),(1390,1153061708514320574),(1391,335889),(1392,9076798002144061571207),(1393,999917878962151559),(1394,9076838537839242788999),(1395,76473561187228334476247204),(1396,73753035317191154062360708),(1397,1153045214564942040),(1398,2147663889),(1399,74357129229057803783684231),(1400,1130525566757953671),(1401,69827377897575),(1402,77380144857966262831538351),(1403,1148557009375502517),(1404,1135026966690889852),(1405,628950012632446418185561571396),(1406,1013431976446263501),(1407,7584202769),(1408,1135039063399170237),(1409,9076798003793396162695),(1410,62129789599785),(1411,8892253978219376681096),(1412,9408979023553500029150),(1413,123708816703633),(1414,128108541542441),(1415,77380661380308926557970608),(1416,1450081),(1417,9076798003793396162710),(1418,1148518522240155798),(1419,9335137994716412084412),(1420,7932955736241568268438),(1421,1148557009375502556),(1422,13503584177088541343783),(1423,1148555359906676919),(1424,8523224525002509721750),(1425,1450044),(1426,101167217795172),(1427,125906363785385),(1428,37782252628212985899728942),(1429,8302034741700733354119),(1430,1098981675453817001),(1431,9408924944619749523601),(1432,140754468692149),(1433,1144046262788145329),(1434,8523251547150365376678),(1436,9408911461862038323398),(1437,261239018044620823),(1438,88859811120683203371794438),(1439,9408924972660920205478),(1440,2140070035821533929511),(1441,68725986852924),(1442,633901773896676362166604251298),(1443,8560068465856640852101),(1444,73752924623204367514050724),(1445,131957436235919),(1446,62129655373895),(1447,62129655382057),(1448,14832672933),(1449,9445746397716005175456),(1450,33539064520742),(1451,463901001477644326),(1452,828761845627920481),(1453,3959873574),(1454,77078356151936474907336882),(1455,9445872508950931742893),(1456,4649011904371877331020),(1457,9076798003793328914582),(1458,9408839397120100843670),(1459,68727664689229),(1461,160535408943141),(1462,1080943081916432416),(1464,9335178535360133865660),(1465,9408852905719624155286),(1466,9445818456959444689056),(1467,62127776063527),(1468,307043285955912527111399260236),(1469,68727664771117),(1470,572024229798355023),(1471,999917878961578119),(1472,222104301928485),(1473,69826371084375),(1474,69826370789398),(1475,7583793193),(1476,1013429776952729733),(1477,69826572435503),(1478,53332622811168),(1479,459392453443903494),(1480,31888924573702),(1481,609138438975003848568770707606),(1482,9076870067985376010409),(1483,1134986279256858705),(1484,1008926177124515936),(1485,495452587550908438),(1486,999917878961954963),(1487,130306893258912),(1488,572024230469533775),(1489,69824827506767),(1490,9002857885317668872356),(1491,8560329705974398263431),(1492,7305658333200229924999),(1493,13503521126143398363185),(1494,631424986976139917556459077794),(1495,49483258306566),(1496,56628540211241),(1497,8389353540),(1498,9076870067985174806567),(1499,12684501033),(1500,9076870068535266394151),(1501,1071983720276615337),(1502,1153061709118447799),(1503,13356277840),(1504,1148550411634647206),(1505,9076870068535266394247),(1506,8389435483),(1507,27448238103),(1508,49483258363913),(1509,463901001410486280),(1510,309519165997544756920166334510),(1511,311995046039244553918423367756),(1512,1139536065151279272),(1513,9445881521099398504638),(1514,8389353532),(1515,9076653868811761819798),(1516,1148550411634647238),(1517,56631426146372),(1519,1098977826827436093),(1520,68726725271643),(1521,5839044663),(1522,414374051772399622),(1523,9408695262138332397718),(1524,122604069773350),(1525,117661570228375),(1526,69825498636343),(1527,13429788191944442880044),(1528,9076653869361651949734),(1529,626471413061253009550160543838),(1530,217711691669582),(1531,76471273520688934880575542),(1532,68726724984891),(1533,1139536064882180192),(1534,68726725247027),(1536,1035923583082487951),(1537,631424986976067851716553605270),(1538,6241697800),(1539,1107989974287311011),(1540,1157564204535644256),(1541,9261364533069216522436),(1542,9482765964655509372982),(1543,9408979015306290380975),(1544,9003096605238333579460),(1545,6641575533350331662436),(1546,76471790025018299609038948),(1547,160536013340709),(1548,734156016010969188),(1549,1085493417432424617),(1550,4501446951832482398214),(1552,4649011904372078657612),(1553,8043708269823003770934),(1554,76472859945213113588908086),(1556,1035947774888738918),(1557,9408879910273146044582),(1558,5111652548232923948262688092291126),(1559,8043708269822064246824),(1560,33551491892913852274630695),(1561,1148522920823586978),(1563,1819522975108808736),(1564,882795696649994373),(1566,27448320087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749052,get4 s2749052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9430f853916a5 0xf0c343872f08ca 0x148c0158403084a 0xaa410e80908a73) (w 0x17c07280ed01e6 0x1d9e03b80908e0b 0x1e0e30f82a9140d 0x25aa407cc210055)) (q (w 0x1c436480531712 0x40408280cb019e 0x86405182bf0d8a 0xd7c27a83cb0412) (w 0x45443e872d101e 0x100c21283ad0786 0x14e438f81630e12 0xac208842b0e4a))) (q (q (w 0x1ba4399480f8a46 0x203c143489985da 0x10ae29185390856 0x148e10f82250389) (w 0x39c03280cd0389 0x2e9229cc2a901da 0x712407c5b5027a 0x215c470c2bb056a)) (q (w 0x1ec40a6877704da 0x28c590877f0992 0x1c1c1af83630796 0x1cc43398b610476) (w 0x58c38e83ed075a 0x1d0c015840d0822 0x1e2a136c6870856 0x19cc215826d0fc6)))) (q (q (q (w 0x10ac398842b0e86 0x169c09e830c8d0f 0x16cc157824f0496 0x1a94011863090af) (w 0x17c21c80cb0d2e 0x1b6408c80ed01ce 0x1cc41578afb0d12 0x2f8c3b6835f077e)) (q (w 0xac1f6840308ca 0x1a1c215826d0f16 0x57e0af87408057 0x279a136c96708d9) (w 0x43c61e846f06b2 0xac1d6826d078e 0x10ae1b7861084db 0x11963928b270ec5))) (q (q (w 0x1cdc343c23b0f75 0x1c5c4fc46898146 0x1e4c344807b02be 0x49c3f986e482bf) (w 0x24c439f46e58252 0x188434385df185a 0xeb41e082db00f6 0x1fce3c980a30d12)) (q (w 0x1f2412581351249 0xb2c0f3829d089e 0x18e403d8967186e 0x1b941d683c7005e) (w 0x1a243f987930146 0x57c015879304da 0x1e4a0afc26d0056 0x83439546898d12))))) (q (q (q (q (w 0xd842b3856b0a02 0xbc5e3831d06b2 0x1b963c983ad078e 0x28c343872b8e7e) (w 0x113c33747f38f26 0x1fcc337c6210786 0x1fce20184110812 0x1a1c494c9f90e81)) (q (w 0x1a243c980a30fe6 0x57e136802b02be 0xf1c3db816b0e65 0x57c38f87930146) (w 0x57e03d802b075a 0x1b921f9c5c707e5 0x2af432e820d0ee2 0x191406383f312ce))) (q (q (w 0x263c1e3802f0c66 0xbba343c3ad0f26 0x18cc32280c707e6 0xf1c01783c1131e) (w 0x1caa063c793075a 0x100c20884090cde 0x19cc39b8929018e 0x163c24c8728818f)) (q (w 0x306c2e185410e4e 0x188448f88a90c2e 0x1a1c16d82390e5a 0xf1c01783c1131e) (w 0x1e4c22786e1075a 0x21f4372872c8c8b 0x100c2088409022a 0xa1c22782bf0c8a)))) (q (q (q (w 0x31c13d87250b76 0x9b401583c302be 0x31e01583c900f6 0xf020afc2430d91) (w 0xe7c57c426d97ea 0x3c61746458732 0x1a1e0078c228cdf 0x11b2344c2f30efd)) (q (w 0x1a2232cc10f0cb2 0x1cc4339823b1642 0x1d0c0b1871d0146 0x1e4c1d683c70792) (w 0x15aa015c0c70056 0x8ec59040c78a5e 0x2f1c1ac831c8d13 0x2f42378955171a))) (q (q (w 0x169c3e546e5885a 0x93c42b813500de 0x1e3c2d9824b01da 0x1cae14d81c480df) (w 0x1dc640988e10fc9 0x1c9c1f184e50af1 0xc45c747b78e5a 0x2e1413084c103de)) (q (w 0xac3e5c3ad0796 0xcdc34947e582c6 0x23842c88a888fe7 0x1e3c12a825110c2) (w 0x1afa42bc23b0276 0x1d9243ec0af016a 0x215c43e868905e6 0x10b403d86730dde)))))) (q (q (q (q (q (w 0x21f43b848578056 0x16cc3a68b2d10da 0x1d923a6c23b0dde 0xf2c26b80a30d12) (w 0x1dac27988570cae 0xeb433984650e9a 0xac216807b02c6 0x1cdc05487ca88cb)) (q (w 0xac216816308ca 0xf2c1f784f288cb 0x23421f7c02b075a 0xabc20f806f0c46) (w 0xe64007875080df 0x32c18a804b0d8e 0x3b41998337019e 0xc741e0848d01ce))) (q (q (w 0xbbc08a841f055e 0x10c421283ad0c76 0xf9c17a802b0866 0xeb41e587410786) (w 0x1d463f1877c8e9b 0x1f8c3ba47718d12 0x73c0e482d08f97 0xc5409880c310af)) (q (w 0xc74325833713ba 0x1f2c31d862d0782 0x58c1d682f505de 0x19cc59384330862) (w 0xfbc3a6807b0056 0xfbe23283ad0796 0x29c015863b09e5 0x30340e487c48e9b)))) (q (q (q (w 0x1d0420989b10262 0x159c11a894690fb 0x1ce409e8c2504a6 0xf0419f833710fa) (w 0x192c5d787410b66 0x18b431c8695063a 0x1d0431d841f055e 0x58c1d680a70e9a)) (q (w 0x10cc218842d00f6 0x29e1f784650056 0x196a232c74d07dd 0x18042c782cb0502) (w 0x135c3d884990ca6 0xeb405e87cb0ea2 0x119433983c502c6 0x29c3398b270d12))) (q (q (w 0xac03d83ef0146 0xf164308252814f 0x29c1f7c0a90fc9 0x11962998604814f) (w 0xbd41e580250621 0x10245e3831c804b 0xeb41e085c50376 0x1ba0ddc02b0f26)) (q (w 0x1dc439b8741022a 0x113446586a880df 0x32c24a848d181a 0x39c0768379019e) (w 0x2fc08a82af062a 0x1bc33987370e82 0x100c1e183e70146 0x19640dd83ad0782))))) (q (q (q (q (w 0x2e8c1e3879305e6 0x1c02037c02b075a 0xbbc5e382390d06 0x1ec179806f05c2) (w 0xeb41e3802f1372 0x1be01580a70f26 0xf1c3de83610375 0x1ba03dc02b075a)) (q (w 0x104a037c0a70792 0x1ba410887270262 0x302417687330f8a 0xde4325872f061e) (w 0x123c316869509e6 0x4541f3863b091a 0x58c38483c3004a 0x10b439284250e3e))) (q (q (w 0xac1e0840300de 0x22cc5ca4025875a 0xf2a053c5bf0dd2 0x211c18e8899178e) (w 0x10cc01283ad05ba 0x58c384871f0862 0x1372012c06f0056 0x2e0c2c78529092e)) (q (w 0x16fc0b5811b0b96 0xbb418a8733066e 0x8e434a89cf078e 0x1ec37280bf0c76) (w 0x1c7c0b187090782 0xf1c01789b900de 0xac0128793075a 0xac44c88468057)))) (q (q (q (w 0xeb438f8025078e 0xfbc0b1806f0e12 0x18145d582c8804b 0x1be1cb84908057) (w 0x18d40e2407b8c46 0x14cc2b4411b91c2 0x14442d88c0a82c7 0x18220ddca9709ca)) (q (w 0x22cc26a4239916a 0x1e4c37283c685df 0x2d2c08142f5875a 0xeb603480e2866f) (w 0x13521e3c13910e9 0x18bc32043cb8a8a 0x44442c43ef838a 0x32c378824e8827))) (q (q (w 0x113403d4431847e 0x135e1a384908867 0x2a5a279c42d0f25 0x147c0e246018c46) (w 0x194e0fa81048c83 0x12ca32cc34b05d1 0x97232dc4b70db6 0x56c26246739356)) (q (w 0x13fc5e646958a5e 0x105c20e80128d53 0x15b41ae85688db7 0x1bc615582528dcb) (w 0x2042380c5530c35 0x42c576473385d2 0x1d4620f8aea8e9b 0x2c223b8ca3b1249))))))) (q (q (q (q (q (q (w 0x14f23c9c54d0b6e 0x107429ec4170db6 0x1f2e02586c48f8b 0x1f960848119018a) (w 0x216620a841b0ca9 0x2a720b1c20d02c5 0x2d2c30d487d85b6 0x2e7c2924899820a)) (q (w 0x234625b84b3069a 0x24a62c8859d096d 0x1f3a498c8af05a9 0x142a4a3c4110812) (w 0xae431a49679502 0x1ff608587fc8c6b 0x29c4d5c2bb04ed 0x113c57549b182d6))) (q (q (w 0x28ee2d183c6939f 0x712540c0770389 0x26c2542c223043a 0x147c3e049b18b7e) (w 0x9041e581c49513 0x16fc47082770b56 0xe3e1c78312953b 0x1a1a55bc3870d25)) (q (w 0x2072563c4150836 0x2bae2a8837306ea 0x174430983731275 0x204c544892495db) (w 0x2092544c93b0582 0xf426c4afb89ee 0x2b9e2d88ae69643 0x1362596c54f09a9)))) (q (q (q (w 0x20c59642ef85de 0x712596c5b7038a 0x88444e4b378a32 0x2d862df8b92913b) (w 0x164c5b4c0d50801 0x1f440e24b6f8b2e 0xac42a48a908fa3 0xae46194a918552)) (q (w 0x2e4e20f87c69707 0x168c2ea8a250389 0x2e564708104944b 0x8b2557c4df155d) (w 0x7de04d809303ee 0x1f42320c5d50c81 0x1f462fd851f11c2 0xaa42fb86410bf1))) (q (q (w 0x26ae0b889aa8c83 0x632320c41f0c81 0x16fc4d5418d8a5a 0x27c1fe83b88a5b) (w 0x904410829b07fb 0x20862288b648537 0x2812344c2790d11 0x117444d49ab8c3e)) (q (w 0x270e31189c29137 0x2732441c5b31105 0x16ec5d649cd88b6 0x29362de8a4c940b) (w 0x30523f7c5c10fdd 0x21841f74b658bbe 0x2a4630e8a9087df 0x2baa320c5b10c81))))) (q (q (q (q (w 0x56c5ab4aeb8a9a 0x1e0e20f878296af 0x1f42503c41f140d 0x1c38247d18b62) (w 0x281e30f8a068e0b 0x1c123e8c2a90fa1 0x303c5a247058226 0xae451c493b9276)) (q (w 0x2a262278a889473 0x1f425d1c3851349 0x175459b4bad836a 0x2f1e15485f70bf2) (w 0x2b1e4d58ac71635 0x2f362cd85a704ed 0x46a5eec1d30ad1 0x40a47dc8e111f6))) (q (q (w 0x28e40914bff80ee 0x1e1630e85d10f0a 0x4024b4c9690f81 0x26e43384a39819e) (w 0x2624165820b041e 0xb043804c0b821e 0xe64248470188ba 0x194e329881c981b)) (q (w 0x9c260ac34305d1 0x52260fc59d0b56 0x76e24e8aaf03b6 0x20be291882f1659) (w 0xb4410488410b01 0x204c4af81c49083 0x1504476495f8b66 0x23b6093812b0e0e)))) (q (q (q (w 0x3c009800905b1 0x168c2ca85f69843 0x16ac1208b2c9847 0x2cb61cc848c8483) (w 0x3096094812704e5 0x712613caa50e31 0x82c1674c2d82e2 0x3cc5c48092985f)) (q (w 0x30ce07280f3819e 0x113461ac0790209 0x30ee1f38494986f 0x1c1261ec1f50389) (w 0x454079470580a6 0x113c49d40f380be 0x24ee2e885b70c3e 0xb2a566c1171599))) (q (q (w 0x34c0094c3f821e 0x14e608985389883 0x310e10a82190d85 0xc0426e83750085) (w 0x311e0388092988b 0x22aa50ac6611429 0x16c455748ab89ee 0x144426f81da9893)) (q (w 0x312e2208ad083b7 0x3136176807f06ed 0x1b0a627c2371721 0x24344b24c51812a) (w 0x315619882d698a7 0x257a3c9c44b0f25 0x7bc3e7495f96be 0x315e11081c496bf)))))) (q (q (q (q (q (w 0x309a5cdc52b1735 0x242c2b44c27821e 0x12d424e84ea9217 0xb6c27b812d0972) (w 0x13447a856d0316 0x53413048f5842e 0x100c14e884098b3 0x2c6c30e884191be)) (q (w 0x316e27285110ba2 0xb4202dc05b01d9 0x210458d4c5d810e 0x12c2420c5d10a22) (w 0x9da62fc3470686 0x16ac2ce8c1f031e 0x2d3c43e896e983f 0x318605a827690fb))) (q (q (w 0x1a5a631c10b0da9 0xd8c21c86318c62 0x2afc44b83cd0762 0x2ae17980a90156) (w 0x2fc2179c17518c1 0xec60b582790b7e 0xf3610d86370cc5 0x7fc268836f0aad)) (q (w 0x185c2d28bcd07ca 0x295221cc5bb0c2a 0x150c48e455785c2 0x225e2cb83da8cc7) (w 0x2cb252ac14f1681 0xcf42854abf889a 0x2cb611381c4867b 0x1354269804102ed)))) (q (q (q (w 0x255e30f89569683 0xc4a5f8cae1060d 0x9fa630c0c51496 0xaec13b827102ca) (w 0xb0e10182c298cb 0x1c8a633c04104ed 0x943764c69804a 0x31b617089da98d7)) (q (w 0x239a637c2cd0c09 0x30b2473c2ed0a52 0x30b624e84dd024e 0x2c22638c0251451) (w 0x3c1834b098b72 0x164444b4c7386ca 0x10bc2988608912f 0xc261e9830898eb))) (q (q (w 0x31de2a682fd1671 0x31e655e898f0cb9 0x2e458c819104e1 0x1cf263dc5c111c2) (w 0x18a239ec5b9088e 0x31f62fc85fb0ba2 0x4fc25b80190349 0x2de42818a7e98ff)) (q (w 0x140e214838d0ace 0x32065ec80411781 0x16942e1896107bd 0x13dc2f649618b36) (w 0x9c01484c69907 0x2ca2642c9ed018a 0x282594c863131e 0x321e1da82430166))))) (q (q (q (q (w 0x31411b80271721 0x26fe4df825d04c2 0x32262d085ad07b5 0x322e16a82d707b5) (w 0x23d2646c0250e69 0x1ab428748f58722 0xe2449f450f8cc2 0x224608588908713)) (q (w 0x24fe423896f0e11 0x323e093812b09b1 0x612198c4170661 0x324609789d1039a) (w 0x23ae095812711d5 0xcc2624c5111891 0xcec4294331883a 0xa6614c843690a7))) (q (q (w 0x12e2584c4471611 0x187446f4c938a3a 0x147436f48df8ba2 0x1b7e21087b50bf6) (w 0x16e41b883750dd5 0xbdc2644375820a 0x10941ed46eb82ba 0x325e1b28306992b)) (q (w 0x2df218bc3170dc1 0x14d417884c30b06 0x4ac092887a9933 0x326e259852510f7) (w 0x103c2f1897b0f9d 0xfb408782cb1442 0x25ee4c4820d0422 0x4a437085b304a5)))) (q (q (q (w 0x25ec381829d024a 0xe341658aa51256 0x6dc64d497b821e 0x1e6264dc12b024a) (w 0x1b8227fc2dd09fe 0x27a6092812913d2 0x27a64f485b30dc1 0xba41a783430135)) (q (w 0x2b0c1a3809a993b 0x46464e84b90a4a 0x9f40d0819f193b 0x16d454c86a08343) (w 0x327e0068011000e 0x3272650c0a304b9 0x684593822d00aa 0x326c59287fd002a))) (q (q (w 0x157464f8a990de6 0x6f40958125036e 0x1c2ef897b0dde 0x94a0d0c00d0022) (w 0xa7409281290b6a 0xefc4c041b78342 0x6f627c858b17fa 0x19ac0248b4d1535)) (q (w 0x1024098864b0c5a 0x5f4170881f118e 0x25ee4e584f904fa 0x164409581271285) (w 0x6f41de88d29287 0x1af44ed8499031a 0x85452285291286 0x94c4bd82790d3a)))))))) (q (q (q (q (q (q (q (w 0xa7409281290aba 0xa7c35089cb09f2 0x3400380110542 0x6dc14e81250496) (w 0x27a4381418d8342 0xb220c6c18d0343 0x1b220dbc5c51076 0x340088007031a)) (q (w 0x20ee05c88fa831b 0x14ac0a684dd0d79 0x1aec5c282610a52 0xb641f280a30172) (w 0x234e0c682d705aa 0x1af429580bd1709 0x234c2e085bd0d76 0x303c3c149438892))) (q (q (w 0x250c352844712ae 0x4240c683270aba 0x2544270869c8f07 0xb6426c81bd14aa) (w 0xc8419382d5065a 0x6f611b814d031a 0x250e0ae815b1721 0x97411b81bd0d7a)) (q (w 0x28c05c86bb04c2 0xb5c16a85b916e6 0x16f435e41bd831a 0x6f435288d315e6) (w 0x11243c186a3033a 0x6f40878b98837b 0x6341908327065a 0x281c14f86a2837b)))) (q (q (q (w 0x844106829d0cba 0x18cc08c82cf0596 0x3140258049002a 0xb542238b730146) (w 0x1e0e0de818d05ae 0xb5455283e91929 0x2e640de85b905ae 0xcb419083270f06)) (q (w 0x29041f24783831a 0x234e0c682d705aa 0x2d724bdc21117b9 0x2e62503c23b0b66) (w 0x1094224860910fe 0x1f3c16f850290ff 0x130c345835f086e 0x161c2c183f10cbe))) (q (q (w 0x1fd457987a11406 0xf942de86bd0a56 0x8344df80a310fe 0xb5419682cf0422) (w 0x63416b8321064e 0x1e0c35281bd0786 0x140e20884fe85bf 0xf9422488d31731)) (q (w 0xc9c16a832d0172 0x6f40c682d70642 0x6f616f86bb0b82 0x220216fc4250f79) (w 0x104414c47838b8a 0x194071487f87da 0x23ce0ea88f291a7 0x31c2055c4610155))))) (q (q (q (q (w 0xcb41908327037a 0x10fc5704a41831a 0x17644178b38887f 0x150427185a30bae) (w 0x4a417c62115a2 0x127417e85af07fe 0x13d429887bc964b 0x2ce62c2883e964f)) (q (w 0x25d61cc839f12e9 0x93a5a6c40d0f15 0x17be2d985a70bde 0x1f3a244c4890781) (w 0xbf43314bdd94e2 0x26c1b580908cc7 0x2c405b86a486d7 0xdbc1b983dc981f))) (q (q (w 0x12401680c486e7 0x326e1b283e4992b 0x228a52ecb2114b9 0xb42451c5bd05fa) (w 0x21e2590c1d3039a 0x127437348798092 0x327e019886a993b 0x2236072888d01d9)) (q (w 0xaca55bc37d156d 0x3b41aa828d0a42 0x10740338b0b073e 0xace31089d8851b) (w 0xfd41b383450ca9 0xe7c1cc865493b3 0xb6c0dd88469617 0x2dc0588c8a8377)))) (q (q (q (w 0xe7432a4a6194c2 0x2cc3644ca3872e 0x14f42474ca58176 0x22da460c8c116ea) (w 0xbdc18848b786e2 0x24240e489d0994f 0xd0c24849d189fa 0x8dc52a4ca9883a)) (q (w 0x2ce659c85e49957 0x1952656c38d0acd 0x22043934caf8742 0x271e14b89c69103) (w 0x198a658c0cd01c5 0x2c0c18346638b7a 0x17041f24a8b9516 0xde41634b038172))) (q (q (w 0x107c3924cb38806 0x105c6514cb59966 0x100c4958724996f 0x228c29e4cb98e5a) (w 0xd9413586c48a7b 0x14f41d986551616 0xd144ec8cb908f2 0x1c92135ccb718d2)) (q (w 0xde4201853d858e 0x1d1c3df426b84d6 0xcde19b861a9147 0x11fc23c84811181) (w 0x12064ec8cb30e4a 0x2bfa2fec7a30bf9 0x1b142fe87310e8e 0x19545858c7306d2)))))) (q (q (q (q (q (w 0xd144ec847f082e 0x9ae13584810e5a 0x9ac1d283290845 0x9ae65a8481068a) (w 0xde413584790a79 0x17f2135cc690806 0x2602211c36906ca 0x1094433447f8932)) (q (w 0x15bc2fb448188de 0x2c4364453d8bf6 0x219e2c286048bfb 0x21a237ec4250df9) (w 0x111c4ab48698766 0x255e11b82889183 0x2cda4d9c5b91365 0x10645e385f916de))) (q (q (w 0x1b8415487df0caa 0x26dc4d9820313b3 0x26ca59bc61d18d2 0x8e24d9c54708ae) (w 0xb7443b42399372 0x198e26f866290ef 0xdec18783610c11 0x177c2ae89a5085e)) (q (w 0x180c1b0830e96df 0xb1a5e3c42f06f6 0x12240e88b6f0466 0x11a40624c73903e) (w 0xc4418a8469805e 0x160c5e3880d0092 0x1c9c4a98b6f094a 0x180a659c40b108e)))) (q (q (q (w 0x12429d831508c6 0x2f1c336880d0d5e 0x254c63684a50b06 0x180e20588470e4e) (w 0x180c0e981cd1171 0x254c6398cb3035a 0x1c9c4238b370e62 0x44c41d48b98aba)) (q (w 0x11ae1bd846a9077 0x215c2554b37885e 0x25aa42bc10f1642 0x13845d3496b80a6) (w 0x280c3e74b21893a 0x12644e886950712 0xc0c56c43898a56 0x90c05982728d2b))) (q (q (w 0x13942bd49d18b82 0x17f605b85fc95b3 0x2d7a5d3c1cf0955 0x1efc12e8261046e) (w 0x28225afc7910852 0x29a45964c7380ca 0xb3a596c05f146a 0x32de61f8cb58396)) (q (w 0x2de265cc10f137e 0xe345798c750712 0x1fac394872d0e8e 0x32ee03880968713) (w 0x26fa65ec5d70ff5 0x205c5ee4cbf8396 0x2d14101880a902f 0x2c62405c5d10c2a))))) (q (q (q (q (w 0x63e3f387d5031e 0x2bba5a2ca850e11 0x18cc63c4aef816e 0xf4430d4bdd94e2) (w 0x14ac63743cf879e 0x330e10185589983 0xf1e24e84e1078d 0x7600e834f05d1)) (q (w 0x16ec30d85a704dd 0xa2c0eb8c3c869f 0x8c41b6827683af 0x16fc271816b0976) (w 0x137424e84ec8977 0xbb40c4814d0462 0x5f44b783110ac6 0x14a45da4231809e))) (q (q (w 0x2ed610a8b050312 0x18f261ec0250ebd 0x331611d824f04ce 0x474663c20304ed) (w 0x1b9a664c5bf02e2 0xed4005849d0dc6 0xa2c131824e8dc7 0x91c32d42638476)) (q (w 0x16d424e829b120a 0x2741da85a5000a 0x98c37184d4813b 0x16d424e85bf013a) (w 0xdbc0598304813b 0x2c37384d504ee 0x8ec04e85af052a 0x33142da85bf093a)))) (q (q (q (w 0x2742d78297051e 0x16d411d849d0b7e 0x12cc0f082528017 0x332204ec5b50286) (w 0x2c04e81c5015e 0x2e11d849d0022 0x94c0e283b9121d 0x12cc18285150652)) (q (w 0x98e2da8003028e 0x289429e86590961 0x33242ac88130a22 0x1b9c26a803f0602) (w 0x16d411d85bf02ea 0x1ad214dc49d0242 0x2c14d8301804a 0x63462486fe8537))) (q (q (w 0x943b0453d824a 0x1c0a32cc7bf0ab3 0xc14373453d8a7a 0x204c0b8811d0aa2) (w 0xa6c001814704a6 0xa6e2da823b093a 0x1d7c3b5842d05e9 0x196429e829b0f16)) (q (w 0x149415381c485eb 0x12cc172809d04a6 0xb540a38263096e 0x134c08e812702ea) (w 0x8ec24e85bf09aa 0x1caa131c00b0b6a 0x153c3f383fd1026 0x48414d8b5d0ba2))))))) (q (q (q (q (q (q (w 0x98c2da823b093a 0x12cc0a382e88243 0xee419185251022 0x12742df862f0b5e) (w 0x48400585b50476 0x27214dc2630a82 0x122a04ec23b093a 0xba4258856f0ae2)) (q (w 0xee41fc83f70646 0xf9c17a82950b5e 0x1b9c01f88b304ee 0x8ec24e85bf02ea) (w 0x98c294800b0b6a 0xa6c0e2800b0602 0xfdc24543b9813a 0x15c42d7800907f2))) (q (q (w 0x149414785430ade 0xb9412982f507ce 0xee40a384b70966 0x12742df81c50536) (w 0x98c29485b50476 0x1b9a090c09d0242 0x5c42a88cc917d6 0x98c11d849d0242)) (q (w 0x30643df853c8243 0x98c2948121031a 0x2ab2090c4bd093e 0x275434e42638b6a) (w 0x1aca14dc12d028e 0xc0c4ae42f59482 0x150c29243b98b7e 0x94c2598009054e)))) (q (q (q (w 0x127416989f105ca 0xa6c25b43f78b6a 0x2740e287ff07ee 0x134c647814d02e2) (w 0x8ec2df84d90dd2 0x4841dc800b0b6a 0x17c4292429b893a 0x7142d781710796)) (q (w 0x94c00487ff0766 0x51c25b84b305ca 0x8ec2df809d05aa 0x12741dc800b0b6a) (w 0x2e090829b05fa 0x1c092887b15d1 0x2e2da849d0016 0x321a04ec18d0dfd))) (q (q (w 0xb54090c3b5164a 0x2c26f809d0606 0xa6e2da85bf0476 0x148428e87e70bb9) (w 0x23821fbc323052a 0xfdc1fcc4b90286 0x16d404e85d30026 0xa6e191829a87fb)) (q (w 0xaf431781430971 0xa6c00985dd07ee 0xa5442282db07fa 0x2cc1da8b190b5e) (w 0x8ec24e85bf05aa 0x133c176809d0b6a 0x138438c82fd0606 0x2214dc00b09be))))) (q (q (q (q (w 0x296429085af0766 0x12e44ef82bd0fce 0x12742df884505b6 0xbb404e85b50476) (w 0x1c640a382fd099e 0xaf600584e109be 0x12e427b8bdf032d 0xaf43c4884505b6)) (q (w 0x16d411d849d0f0e 0x137c38c814705da 0x20a215ec00b09c2 0xb9464943f78766) (w 0xaf41fb83fd8012 0x12742df829b028e 0xa6e17e85b50476 0xaf62da814707f9))) (q (q (w 0x291c30387790d09 0xc3c1be88450e3a 0x170c1fc82db0622 0x16bc5ae83330a3a) (w 0x2cc1da80131632 0x16fc1fb82bd037a 0x13842da823b093a 0x133c17684df013a)) (q (w 0xa6c17e83030016 0x1f9c0a186f087f3 0x2c642d780d10bba 0x16fc05983b50c7a) (w 0x2742da823b093a 0x277a068c00b09be 0x51c12982ab11c2 0x8ec2df80d105aa)))) (q (q (q (w 0x133c26f809d0b6a 0xfe419183030016 0xc8e58084b881a3 0x2741fcc2ab11c1) (w 0x16fc0a3825313be 0x133c26f85b50476 0x4840de43fd8016 0x16d411d85bf07fa)) (q (w 0x346068829b0606 0x21b43f387e30bb9 0x16bc14a809d0476 0x9cc182832907b2) (w 0x8ec24e8b35115e 0x2c26f84cf0b6a 0x24a090c0d10b7e 0x18ac00e8019022e))) (q (q (w 0x81c30b84b900b2 0xabc43085dd1602 0xb540a38253051e 0xc7c1b6809d0b6a) (w 0xc141b283710652 0xabc19141bd807e 0x1c3a14dc5b5048e 0x854191c02512ca)) (q (w 0xdb627080250e1e 0xdb4096829b04a5 0x16bc0de800505d2 0xc1418f832907b2) (w 0x8ec24e8265007e 0x133c26584e10b6a 0x3442df800b09be 0xfe412940058242)))))) (q (q (q (q (q (w 0x9dc26f809d0b6a 0x16fc00584cf000a 0x4b41b640058476 0x16068800b000a) (w 0x14090c0250eb9 0x1600584df01a2 0x7146168171198d 0x137c04e823b0b7e)) (q (w 0x2282068c0050016 0x16fc17941bd8bb2 0x1c3c41c875c8537 0x16d40a18b4885e7) (w 0xdb63f38cc2860b 0xbd41b8c0bb11f1 0x2c26f823b11fa 0x1efc58a878887b3))) (q (q (w 0x12742df84dd0a52 0x2c26f80050476 0x61c09683c487f3 0x27411d814d02e2) (w 0x9941fc43c5809e 0x8ec2df83c513be 0x1c64012875d0b6a 0xf6400584df09c2)) (q (w 0x137c012875d0f0e 0x111c1f443c58016 0xfec64382970bba 0xed445385af07ca) (w 0xf141ecc0b3052f 0x12742df80250eba 0x2c26f85b50476 0x80c43043c5800a)))) (q (q (q (w 0x53412984dd04ee 0xa5c1918895025a 0x2bc10a823b0b7e 0x27427085b5093a) (w 0xf14002800b09be 0xbd405d8322852f 0x8ec12888fd025a 0xaac0fb43238b6a)) (q (w 0x251408480b90d96 0x12e414e801d0032 0xa6c17a814704a6 0x2c142b4837909ee) (w 0x99c13284dd0a52 0x8ec24e85bf0646 0x23d410a8025000a 0x13841e284df0b6a))) (q (q (w 0x9da191c2970016 0x53462284dd06da 0x62c0c282f5008a 0x16fc09681470286) (w 0x137c04e823b093a 0x3420c2c0050016 0x94c1b6c2a50556 0x8ec14b8323030a)) (q (w 0x6161e282150b6a 0x8ec24e85bf07b1 0x18aa14bc0050b6a 0x5d415b8613088e) (w 0x1f9c2ec8b19099a 0x138411d85bf01a2 0xade00584df013a 0x5d438e8ac109b9))))) (q (q (q (q (w 0x51c0a182f5056e 0x12742df836d04a6 0x1426f85b50476 0x138438782970e36) (w 0x1c3c05c800b004a 0x2c2708025030a 0x2594157895a830b 0x8ec012875d042a)) (q (w 0x1c3a15bc5b5052f 0x2e415b8323804a 0x61400584e109be 0xa5e14b8322856f) (w 0x4c15680ef0609 0x175423a844501a2 0x229c2d783e507d2 0xadc14b83f7076a))) (q (q (w 0x2c26f84e1000a 0x127411d85b5030a 0x330c13b40d18b7e 0xaf417a817509ba) (w 0x1415b829707ee 0x61400584df09c2 0x16fc24e823b0b6a 0x11ec2fd40ef81a2)) (q (w 0x147c47043058bea 0x154413b8813060a 0x169404e823b099a 0x11141ee85bf07ca) (w 0x61415b829701de 0x138400285b509be 0x24340c443058016 0x51c129436d809e)))) (q (q (q (w 0x5c40ba881305ea 0x274182817189ba 0x61400584df000a 0x16fc24e823b0b6a) (w 0xdcc0b8430581a2 0x274077830507d2 0x138400282b7052e 0x16d40c2800b09be)) (q (w 0x3442df849d0476 0x1374307827681df 0x115c15e82f502ea 0x1415b829707ee) (w 0x61400584df09c2 0x16fc24e823b0b6a 0xfa2068c0ef01a2 0x174406883dd13de))) (q (q (w 0x61415b829701de 0x2c26f84e1000a 0x1ab419e40058b6a 0x58c5f087ce8017) (w 0x10241f940d18f22 0x2d4462440ef875e 0x20020b8c5111822 0x1eb42f3802b067e)) (q (w 0x17142f483ed0b8a 0xae3df879106c6 0x51c127823f1481 0x1b720bac24b0b6a) (w 0x138c17682e1108a 0x23b42a088eb1832 0x63437f85ff0dee 0x245c58e87b0830b))))))))) (q (q (q (q (q (q (q (q (w 0x8fc17b863a847f 0x2f6c18e866d0d5e 0xb844e58bc50932 0x111c5658014847f) (w 0x1bbc084810b0806 0xa745a182cb10c6 0x4437085b504a6 0x49400680070252)) (q (w 0x61411f86f30dfe 0x94a14bc5ff031a 0xefc37085b50d82 0xb6c09581250252) (w 0xade08c8aca8257 0x4ac3794305888e 0x6340c2823f078b 0x27a438182970bfe))) (q (q (w 0x7d4317418598d6 0x192a0c6c2b315a2 0xa5e024823f8c5a 0x107c2d8861f1015) (w 0x1ca424e8bb487b3 0x2c1449f82ed0982 0x2254027817d0626 0x130439443f3842a)) (q (w 0x8c62ae85290462 0xfe65e587ef0e3d 0x263c32e81510c71 0x16c4335872f0812) (w 0x12e4325864f0c9a 0x4b427b81d1182e 0x270416441518e4e 0x19ac31b83af0b9e)))) (q (q (q (w 0xfee099864b0936 0x7bc1fd81cf0591 0x1ca424e81510ad2 0x1c9c10a8965112a) (w 0xc4416e82db1536 0x546027831306fa 0x14a422382bf069d 0x13dc48485690e62)) (q (w 0x2f2c275871f096a 0xb6c3928151097a 0x2a6c18888550e4e 0x13c0be8c690aba) (w 0x25940968895029a 0x16f41184151842a 0x15b4260830b0e52 0x16f439442318ad2))) (q (q (w 0x22542af84c107e6 0x18ec33f434f842a 0xbec22483f887e7 0x15ac392837d07e6) (w 0xc4118834f130a 0x22540a6815105da 0x31a4012821504fe 0x3ba0a8c04f02fa)) (q (w 0x3be1418af30876 0x195405c82bf186d 0x119438f8731051a 0x162c077865d14fa) (w 0x1c9436284c30232 0x941c683910abe 0xc9439385df18d2 0xcbc28085c707d6))))) (q (q (q (q (w 0x31e10680c681df 0x8c618980c318f2 0x171c16d85e901de 0x1a7c319831b145e) (w 0xdf411840ef8c76 0x18ec27f80ef063a 0x26b40cc40ef8c66 0x7342f341999756)) (q (w 0x1a6a118c2a10592 0xa0e42988270672 0x272146c0cd0205 0xfc184431b91da) (w 0xd3e08b8c368613 0x10fa1f9c41f1599 0x115c21143f98766 0x76e2d881da87f7))) (q (q (w 0x29821bac45d06e9 0x168c0de43fd8b7a 0x108e08988fa837b 0x1222216c5d10dbd) (w 0x16cc544443b85c2 0x115e0be88f4887f 0x15ec26a81f31681 0x18842eb8c4a8913)) (q (w 0x16ec3f3891e8917 0x13360c287e68937 0x1352267c44f105d 0x16dc2d1862f03e6) (w 0x14f61cb837689ff 0x15462db8c5909a9 0x32c2b8c00905e9 0xfb42f445cf819e)))) (q (q (q (w 0x943ab45f18b8e 0x314052863a8c1f 0x28fc18e8a470c5f 0xe14390463d885e) (w 0xc745e4862e8cb3 0x102c202810f0cb7 0x18bc024863a8d37 0x1b428d83548d5f)) (q (w 0x107c15780ec8d67 0x1dec27c89a08d83 0x1dda36fc77d0ede 0x1dca371caf3064a) (w 0x1c6a373c71908be 0x1b9c371877508be 0x184427488330dbe 0xf94176836f05fa))) (q (q (w 0x94c2c985970b6a 0x97222fc5c10476 0x305424442818502 0x12742de8147027a) (w 0x16d426f8c11155e 0x89c51b81c48dbf 0xe8c2be81d703ea 0xe8c52b46e38c46)) (q (w 0x1ba61cf8c288dcf 0x1ba2378c5c10e75 0x14741aa46e98732 0x9422487588def) (w 0x19c36087288dff 0x11241f947218232 0xddc10185548e57 0x155605b82ff020a)))))) (q (q (q (q (q (w 0x252417a805f0d81 0x155439488018232 0xfcc248861f00f2 0x1ba43908c29088a) (w 0x943ac8119083e 0x1ba601287591032 0x1d42390c0250eb1 0x19d436846ff8dfe)) (q (w 0x1bfc311877b0dd2 0x1dec14e87fc8dff 0x107c1a3839d0bf2 0x1bfc24186e90da2) (w 0x1ec3a5877a8dff 0x107c08586ff1852 0x1c8440c86e90da2 0x188c33a877a8dff))) (q (q (w 0x107c37f84908e97 0x112437486d10e96 0x235a374c721022a 0xd6c3de46ff86be) (w 0x75c081474b86ba 0x8b2409c0cb01c6 0x2be20dcc1b9037e 0xd14249422d883a)) (q (w 0x291c6534829891e 0xebc5ed86851266 0x20ce5f88896905f 0x98411b8a8714a9) (w 0x22bc1eb483984ba 0x126411f8a8c87af 0x33c20b8400847f 0x26240e58c3e8803)))) (q (q (q (w 0x175c067833690db 0x175c22a8614866f 0xf945818a5c9143 0x22be1d985bd08a6) (w 0x235e4dd82ed14bd 0x23ae4d08ba308e1 0x1fe2476c5931491 0x2f043be47f98476)) (q (w 0x2eaa47ac14d02ae 0x25f45c786b1042a 0x2d545018a01014a 0x32e40e58671050a) (w 0x43c16789ad187e 0x1aa420785e48d63 0xa7c50081990f9e 0x1fac4d685c50f7e))) (q (q (w 0x30fc16786b10396 0x10444d7440f821e 0xbc31d46b18812 0xc744d7810b018a) (w 0x272c5e2897106b2 0x23e602782e1108a 0x127c39183bb1532 0x7bc52288f891f7)) (q (w 0xa7c511865d112a 0xeec31c863311f6 0x13c543849f0e46 0x157401882f291f7) (w 0xb840be88f9108a 0x127c39183bb009e 0x2f443af42f391f6 0xeec3aa817d05e6))))) (q (q (q (q (w 0x29b2179c49f0e46 0x83c52d48fb8c76 0x78c1a98526920b 0x328c418818c83c7) (w 0x1b842a0848b0c2e 0xc1c452418d8c42 0x2296087898286a7 0x315a47fc8ff1561)) (q (w 0x89c639490f844e 0x247e2c98610922f 0x2a419c5971065 0x142c197400b8cc2) (w 0x221a4adc6ad063a 0x73c53a488780ca 0x230c4638ba117ea 0xb842e284f90f06))) (q (q (w 0x90c63f86c8839f 0x2c844d881f90b32 0x12745dd80a709c2 0x262053c0b902d6) (w 0x114392895d822e 0x2ccc1028379071a 0xbf445988651536 0x1b4a459c72d05da)) (q (w 0x260e39283e90dfa 0xf0429684030a71 0x112458188670b5a 0x1b8429488b31306) (w 0x1c8c55d86c50172 0x219e398872d004a 0x16fc26e85a91605 0x11437c85389167)))) (q (q (q (w 0x219454d885906f2 0x45c45982ed05fa 0x1cbc0b586e10892 0x1b140be8727039e) (w 0x1be639688471576 0x1c944c1838d1505 0x73c39788670df2 0x1cb40538727108e)) (q (w 0x5f439880250e46 0xde442484a4814f 0x2a7411286f9861e 0x135424b86e10172) (w 0x211c17685bf02d6 0x1f8624f84e30fc2 0x212622483e907c1 0xbb426c8a4d0b52))) (q (q (w 0x211c54648679536 0x2e443382971542 0x16fc24f87e10a52 0x1f86271816b02fa) (w 0x1efc2d785b10e5d 0x2cc1218277052a 0x4e436481c5076a 0x1cba13bc6e1027e)) (q (w 0x9dc62482958f7e 0x2eec59083cb0a52 0x138c3f08727093a 0x1c8c2df816b014e) (w 0xa52053c731004a 0x13c18882db16ca 0x1c2425e8c9d05da 0x9de39384df0aba))))))) (q (q (q (q (q (q (w 0x1b240a48145155d 0x19542cb83b50a26 0xee433188af1606 0x1ef4212849d09be) (w 0x2c5c1f488a6828b 0x31240ed817113e2 0x157425e85b116ca 0x1c9c24e84df0772)) (q (w 0x5240a2872e8293 0x14a4393827709a2 0x5260a8872c828b 0x1cc40128723028a) (w 0x1c220a2c0a70e12 0xa5605382778292 0x1cbc328874b12b5 0x72416e8c490266))) (q (q (w 0x6244bc8311025a 0x134c0a682ed030e 0xa542ae84df09aa 0x1c9c24e8145009e) (w 0x29c38487310b7e 0x119c0448394828b 0xbc01880c50312 0x19e4346860705f6)) (q (w 0x21141ac86850cd6 0xb840278971178a 0x54425e89cb0b8a 0xbec234883e8113) (w 0x1a1435586790a1a 0x8cc1ac89530d02 0x172c1f68606852b 0x2692233c6930773)))) (q (q (q (w 0x2a1c23389a1145e 0x21141ac8233052a 0x224423893f009e 0x1c240a2849f02a2) (w 0x1cc425e8025014e 0x29e3a686c48113 0x1b843f3824113c1 0x1b120a2c16b0112)) (q (w 0x5ac0a28b470cea 0xafc22d8814828b 0x16b426583e4852b 0x16fc22d8b15052a) (w 0x1cb40a2808902d6 0xd6417d41458172 0x18ec18883150cfe 0x57c58a4295817e))) (q (q (w 0x1b140a28ca50726 0x5ac044872d0cea 0x89442386f8828b 0x57e24b8727099a) (w 0xbb40af84bb0c35 0x150417c84e30b46 0x2242df8145124e 0x90c5f3414582d6)) (q (w 0x31ea0afcca50d92 0x2d1c02981a50482 0x1384370815f027e 0x14a457f86c51642) (w 0x51424f8c131776 0x12f40b580890bfe 0x5166348089057e 0xcbc2b3837d0cd5))))) (q (q (q (q (w 0x5160a2827682bf 0x18aa120c0b90871 0xfa43d542438ba2 0x31a430b86210b4a) (w 0x5142df85410c36 0x116c63480b90112 0x22415f8c690112 0x13dc42389da8113)) (q (w 0x2c5c2fc81458e4e 0x11842ae8c09083e 0xbe633e872684ef 0xcac55e8a13104d) (w 0x43c206895516fa 0x166425844698b8a 0x12d460d8c1f031e 0x321460e418f89ca))) (q (q (w 0x22439482570932 0x1c240998a108977 0x256c0c786510c76 0x13dc16d84bb0e4e) (w 0x171c1d7832f12a6 0x2af41ad898f0f66 0x2874452840d0656 0x22439486e1021e)) (q (w 0x1cbc05c80250aba 0x1cc422d82bf136e 0x8bc1f2418f98d2 0x22a456e85a5179a) (w 0x116c0c787250c42 0x17040448731057e 0x46a0c7cc690172 0x2b408a89ed05f2)))) (q (q (q (w 0x1ca412b86e10e9a 0x112405c80250112 0x18c32a42f998d2 0xbe4362834f022e) (w 0x5a40c881950d92 0x31941388ca304fe 0x16a41da83b31632 0x2e42e085970b5a)) (q (w 0xc7c3d4406398d2 0xbe4595830685f3 0x22403183e505f3 0x31a422480b90b82) (w 0x211c60d870880c7 0xb3c188821305b6 0x2b6225dc10b0096 0xa5c54644d18a2a))) (q (q (w 0x211c24c8a9b0a1b 0x13460be84d10e4e 0x1ac44ad898f0cc1 0x1cbc3df874b0a6e) (w 0xcd442385150dc6 0x13c4bc88451536 0xe8c11384d10e12 0xbb42ad84bb0d8a)) (q (w 0x157439486e107ca 0x71c39285ff18d2 0x170413f83d6866b 0x148c26843d78b5a) (w 0x1b84176855b07ae 0xecc65180890e52 0x2fd439744bb98d2 0x100c0988a930c9a)))))) (q (q (q (q (q (w 0x20fc3f48bdb09ee 0x1c9c423849918da 0x171e0e3817d0cfa 0x824109895d0d89) (w 0xd401c814d112a 0x1c2413f88bb0fde 0xecc65184bb0b8e 0x16942cb83ab0b52)) (q (w 0xad415d88e1066a 0x1b84392844900c6 0x2e42e080890e52 0x18e0c785ff18d2) (w 0x19641ef84250471 0x43c4aa846107d2 0x28845be8816856b 0x25542e284691396))) (q (q (w 0x13441eb4335821e 0x1bf413582ed0ab6 0x25842cb82390bf6 0x14641f482b50cb2) (w 0x82414e83350e5e 0x23844c48c3f038e 0x17042ae86e10576 0x11842ff8c690172)) (q (w 0x1ca4031810f12aa 0x71219ac18f0112 0x325c1b7816509a2 0x8bc13f88d905da) (w 0x2c6413886fd0082 0x19644b085ad0472 0xa740e583e9056a 0x1b844c48c3f0412)))) (q (q (q (w 0x118463480b90b82 0x1ca4031810f12aa 0x10619a818f0112 0x108a031c5990bf5) (w 0x21943628727175a 0x16942cb82ed0682 0x100c21283df07ba 0xe3449583e9154a)) (q (w 0x1cb43708461021e 0x10463480b90b82 0x8be176811e831f 0x2c0c2d68c650a71) (w 0x1d1c57f86c5045e 0x1c941438449083e 0x95c370872f031e 0x2e42e0872d0e52))) (q (q (w 0x63e044804118d2 0x63c04480411145 0x226408a862a845f 0x1cc415f845b0c2a) (w 0x2e42e085a5045e 0x1040c785df18d2 0xbe4315422f8112 0xafc22d843907ca)) (q (w 0x1cc211cc0b90b82 0x177c117823915e6 0x1043968c69031e 0x1322020c0890e52) (w 0x22616781e903d6 0x25ba0c7c66112b5 0x25f45af422f85ba 0x10a4020871f0d0a))))) (q (q (q (q (w 0xe1411742399352 0x26a4217823884ff 0x16344a54239881a 0x10438f832b16ce) (w 0x17940e982390b8a 0x8e620685c50bd2 0x162412f8a4b098d 0x2292143c58d0756)) (q (w 0x2dec00542b58616 0x162c2c18a7d0bca 0x20fc1e082b5098e 0x10344c78157050e) (w 0x3042005c0410e3e 0x186c2c985c31086 0x137c24e8b4103f6 0xf043938c1305b6))) (q (q (w 0x1504020855d107e 0x96a15ac7310e52 0x16342c28b7b14aa 0x16e422d800b056a) (w 0x263c634855d0e62 0x104384871f081a 0x9fc31e400b8472 0x1c7c3f5810f1816)) (q (w 0x276211cc7090082 0x18744d98a6b08b6 0x2c39782390e62 0x1c240a4872518d2) (w 0x8e62e689568017 0x1ca439389cb1169 0x8a42bc84e309ca 0x263c20986270d8a)))) (q (q (q (w 0x177c39285ff0016 0x74c294882709ee 0x9fe2e285e9104e 0x12742708bb916a9) (w 0x220429986a90b7a 0x14a413f872d0e8e 0x17142f488270f7e 0x1c943f58b370016)) (q (w 0x12c213fc0410e3e 0x16f424e84d3177e 0x21da15ac5290e8e 0x2de417cc6050b0a) (w 0x1fac24f85b1056a 0xad6396838d0e5e 0x211c19ac0c31269 0xd06396838d08e2))) (q (q (w 0x13843a382f90711 0x10438f8341056a 0x9fc3928b370016 0x252c47542f989ee) (w 0x10ec41f81d10b1a 0x1574020871f0e4e 0x253c05e86588683 0xb221ebc58d04ba)) (q (w 0xf5c0e6846983a6 0x9fc17c8341093e 0x2cdc020871f0fd6 0x1a9c28443d78e4a) (w 0x127c1eb88770cd6 0x2cdc17c855d0682 0xbe613f87250fd6 0x2eba1a0c9c5175d)))))))) (q (q (q (q (q (q (w 0x125c1a0826102ba 0x13942d88b650962 0xf0439383e305b6 0x2c020871f107e) (w 0x24ca1a0c55d0e5e 0x1ca21ebc30f070a 0x53417684c111e2 0x2ebc4d083d70e4e)) (q (w 0x96c12e8605005a 0x2cdc1a0858d0b0a 0x10438f87250fd6 0xfda1a0c2f904fe) (w 0x19541ebc25b046a 0x135428e82fd029a 0x13842d882b509a6 0x1d1c39385bd093a))) (q (q (w 0xe342b389a10a52 0x1cbc17c83410e5a 0x2c020871f04fe 0x15ea13fc725166e) (w 0x36408242f98a26 0x170c05181070bf6 0x18243028b85084a 0x17fc29482c3040a)) (q (w 0x3660df80410e3e 0x1a6a083c39b195d 0x41c362810d085e 0x87c06c857b1032) (w 0x1cbc2d880410e3e 0x9fc2018725081a 0x28ec2fd40d98016 0x16c406c82a91462)))) (q (q (q (w 0x1cbc201800b0dc2 0x366392827f081a 0x211c0878a6f0d35 0x1c7c392827f01b2) (w 0x6b465940d98082 0x1cbc27b85110c06 0x2dba083c55d081a 0x1c9c4238c6d10ae)) (q (w 0x36427184e50e52 0x1cbc202840b020e 0x1c94005827f081a 0xa463a8a1681b3) (w 0x211c43284bd126a 0x102c1e1872709ce 0x1cb41c6827f080a 0xe22083c72501b2))) (q (q (w 0x9fc205810709c2 0x364020871f0016 0x12f41c441078e4a 0x39a0d6c0410e3e) (w 0xecc24080d50212 0x20c32a82a90baa 0x134c26a82fd02ce 0xad45bc851d0a52)) (q (w 0x16f424e83c718ea 0x1b8424f81ad0e52 0x103439784050816 0xe34005827f0806) (w 0x41c39280d90e5a 0x31d425e8a168107 0x1cb4020871f0712 0x211c43289350052))))) (q (q (q (q (w 0x1cb41c680830e4e 0x9fc205840501b2 0x20e63487250786 0x11b4237837b0d35) (w 0x1c9408780410e3e 0x256c2c58c8481ab 0x31e43308a7f0c66 0xb3a06ccabd131e)) (q (w 0x29dc39480d916ae 0xcbc27b892b0e5a 0x22941bc835b0f66 0x2c370840d0656) (w 0x109401280830e62 0x1c9438f810f01aa 0x316c45c40d98082 0x20c398800b1366))) (q (q (w 0x35421280250e46 0x84449c400b8e4a 0x70427a836305c2 0x1cb4416838d0d36) (w 0x1abc32c86ad0016 0x1c7c08780d90e5e 0x2e02080d50e4a 0x127450a81e71681)) (q (w 0x14a41b1829f09be 0x8c43c8802b0e4e 0x11842e288f90f7e 0x1ca42de80410aba) (w 0x2c38480250e46 0x3560ed87cc8107 0x2941ae846717c9 0x181206cc04f1072)))) (q (q (q (w 0x3641ac84670f2e 0x211c49f8a9b0466 0x188c20f80d50e4e 0x118439480830e5e) (w 0x13c020800b0e3e 0x8dc59d40838e12 0x9840e4820b01ab 0x55c3c08bcb04b6)) (q (w 0x1c2438f804f0106 0x55c46b40838082 0x111c1e4872281b3 0x2c020871f084a) (w 0x137c47c8726820f 0x2c2308107031a 0x20c39887090aba 0x2c5848c68820f))) (q (q (w 0x634083872e831b 0x41e04187310a82 0x258c39182ed16e5 0x9842c580a30152) (w 0x55c22787a304b6 0x6b600580410e3e 0x55c0d6852910b9 0x41c39480410e3e)) (q (w 0x1c2404187310c42 0x211c11f40838016 0x1bac041817d093e 0x41e39480410e3e) (w 0x111c31086e11249 0x5ea0d6c5b90016 0x4e40d181ab006a 0x1c9a0bdc22509ca)))))) (q (q (q (q (q (w 0x9ec0d6817b020e 0x152429480830082 0x1ca4055800a820f 0x2ae02087230e3e) (w 0x2aa083c5ff020e 0x13940a240ab8bfe 0x148c651857f0afa 0x16e430885d90bae)) (q (w 0x188408380ab088e 0x1ca4041800b0dc2 0xe8c3e583148157 0x13dc2be810786f2) (w 0x2c393884718da 0x209c45f8946828b 0x13dc11885370a6a 0x1edc2bc85c50f7e))) (q (q (w 0x15740a2849f09ca 0x2ac39887290106 0xb3c08586c4828b 0x5ee04182090452) (w 0x28840d6c8791721 0x76e2e282310216 0xc64102cbc512b5 0xb2213dc69f086e)) (q (w 0x19a4330821b053e 0x14dc29a81db04f6 0x17143df87910462 0x11840a286230e5e) (w 0x20c0be855d0016 0x1c7c0bd83c30e52 0x51605587310082 0x2e1414e80bd0595)))) (q (q (q (w 0x14a43df872f04ee 0x2ac3988c69028a 0x104005871f0e52 0x51605282948157) (w 0x41c2bf41db970a 0x6ec0bd81db0a52 0x1c7c0128623083e 0x138c25e80410016)) (q (w 0x982083c0830156 0x7bc167817b817a 0xd8c50a81990377 0x104420488028333) (w 0xd8c0cc81b1131e 0x17143df82310f22 0x157438f81070e5e 0x41e05584bd0082))) (q (q (w 0x2ac08384cf0e61 0x20e00586e10106 0x522055c7e50015 0xa5c09841078106) (w 0x1b144348b0a8293 0x1cc4634826b0e9a 0xca465e41998016 0x18e4063865e8363)) (q (w 0x20c39682f70616 0x1e7c0ae80ee818f 0x20c39680410e3e 0xbdc0638be481df) (w 0x107432a835701de 0x17a42f282810a02 0x2ac28184910806 0x1cb43d287290332))))) (q (q (q (w 0x16e40d880410e3e 0x1cc40058c69088e 0x138450c40c78106 0x154426e86170f46) (w 0x12742dc854d05fa 0x124420188810f8a 0x10438f87a50156 0x1cc4634800b088e)) (q (w 0x31c0cc80830e5a 0x14c09f80208157 0xbb41ee85fd00be 0x1c24270872901de) (w 0x11ec634844702a2 0x1cb420183c105b6 0x2c39880ab0106 0xb6c20e88471022))) (w 0x165c1d585a90782 0x2c20180830bbe 0x18f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3284998),(2,127008962437301),(4,119860593524869),(5,1835188),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(14,1613965),(18,87),(21,572025879669817404),(32,1499316),(43,11275468937),(44,131953274978448),(45,120958896832525),(46,147341873348621),(49,9335178530961013309619),(55,77380144799411771899764896),(61,76473450434700800018735264),(65,1974452),(68,56629546836000),(78,1966243),(83,12080775190),(85,1153020469110087702),(86,47282624061446),(99,66800936870435023309742102),(104,314474553079800139290256031788),(105,1126021967399051411),(106,247726020139253783),(108,8191327264450965594153),(117,122610311987340),(121,8301732974134400450693),(131,1474601),(134,6510329873),(141,67102135280663800927486102),(142,8781695141208258961583),(143,69826572509254),(144,16107880560),(145,1148557009375518910),(149,125905021149253),(152,160531650773029),(153,160535408902181),(162,459414445555638295),(164,24191940468745),(165,73752887540551840397852809),(168,12080521257),(175,14352129901429242298444),(176,30829748429675369062522886),(177,69826572550191),(184,9335151512112766689501),(186,8449455563656137850993),(187,819750800968704134),(188,1035923583082487942),(189,3691298849),(194,2089123),(198,140204713033908),(199,309518863433994415639852597292),(203,69827377856572),(204,114911045730326),(206,8389533741),(208,1335420),(211,572010485365964806),(214,261239018044620832),(215,68727664844845),(216,77380661402831324217852123),(217,216057927548972),(219,69827377897532),(220,131953946140840),(221,61026586722351),(222,77078282306397989200248994),(224,6375989316),(225,69826572509243),(226,102266259734690),(231,572025879736918056),(235,105016045478050),(237,4685968446762101801015),(238,604183654879774629128886812826),(241,138554371768461),(246,30239925592079),(251,594274089346039146732810502280),(256,68010157747887788702957702),(258,123315045791163794487607340),(277,161082346160172),(278,9298172444576438665340),(279,5369339945),(280,8389607469),(281,6778658893),(284,571990141984759834),(287,463926291520094214),(288,77380661375799829842084023),(289,1157565308813050080),(293,103366442524836),(298,101167217877125),(305,8892375604550803300525),(310,1783494177419018308),(314,9076653869361651949718),(320,33539064520726),(321,69827377602630),(323,74357129228998971589320742),(326,999903583431557262),(330,459414445555376134),(331,2400265),(332,3542202753600629358668),(333,1040435979809603719),(337,6509740040),(340,139100905914530),(345,77077913376038260135559344),(347,9408924968812025708689),(350,76473007717344430653874309),(353,1144045709810942134),(355,6510313552),(358,67627347927078),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(367,122604070346862),(371,15302492357),(372,13691822212),(373,15302434948),(375,628947897750361596845895303334),(377,117654522871849),(378,131951194325124),(380,72846562326921515114274992),(384,117657543164036),(386,9408924968811891450001),(387,126457663250566),(388,126458401448087),(390,5132068673496845767985538316632209),(395,16376070307),(397,127558852305022),(398,224306412503116),(400,923326993851793540),(401,14362673192),(402,68727060881509),(403,932334193106534532),(405,68725986926624),(406,986377388634980484),(407,8389492827),(408,123709890871459),(410,62128917086241),(411,631423777828923345248166854816),(414,13429734148748914237484),(423,1013423728363749521),(425,609136020865056176677292982406),(437,7637744768020833730696),(438,131951059345446),(440,8523364137141049639047),(441,1076479072627450006),(442,9408807865323961450646),(448,1837530776884428881),(455,53331011706888),(457,1040449722765156487),(467,9445881505701805949078),(470,846771848440135813),(472,1040435979809628329),(476,8523587675),(477,1026920227353051177),(482,89618587091013),(485,74357830281905344559308966),(486,33852062992223840661471248),(487,77078245444445487419154622),(490,563003284902903825),(491,626472017819337760690200305702),(492,77078356160945324436471970),(494,999917878962077846),(503,1148517422460141730),(505,1139543211977195665),(507,76473634987712128990503090),(508,9076811514592278274183),(509,9445881502405955821775),(510,8523395679932774629508),(512,1126023616800710866),(519,69825834262583),(521,6510313489),(529,8191178622027722571921),(531,1148555359436914863),(533,77380661420849020725223623),(534,9408979022451773505696),(536,846777897163341971),(537,9335137992517053178016),(540,633902377990552206066352316566),(541,6778748964),(542,77078319285472674971369662),(543,633902378470275646072787738786),(555,9003092097782495125521),(559,191584963734699463452333116551078045393616677628985436),(562,69827176570927),(564,7315259437),(565,53332622934095),(571,572025879736983633),(575,563012082741321796),(580,40878649520431437027892218338399928488),(581,1148550411634614491),(589,77380661380303427321823394),(592,1153045214564942032),(595,53331481591816),(602,1062977070777794724),(614,140200551833772),(619,77379997225459182223335584),(621,8389271629),(631,10773384983336035123240),(632,74357719596934553157288071),(633,69825498636310),(634,62128782958640),(639,631425288912419899384035377314),(641,8389533773),(646,454917442997911561),(647,37480722248663321169739820),(658,1135039063399170220),(659,1135037413527748780),(662,1040432131183337622),(668,1139531663682060433),(670,72846562295392469364818062),(671,1040457421158785193),(682,42207857213995476752897974104795234439),(683,68727060865121),(684,17047404670),(696,8855419053362740609158),(698,463902651147763756),(743,1080977173958058118),(750,1144052860663316666),(757,1315106069525348360),(759,1157564209300963509),(760,68725852823612),(764,1153060608667254972),(766,118209580818564),(768,9335178533710396661980),(775,15302574180),(779,1153061708313116862),(780,138553766936645),(790,3186694),(791,224853819129864),(792,2875398),(793,3252230),(794,1148539963320828054),(795,213858904293420),(796,3317766),(797,3350534),(800,9445872502354197463202),(801,3186971),(802,9298172442926566744188),(804,3350811),(806,3252517),(808,3350821),(809,76774980719650129333895310),(810,119860593524916),(811,3350823),(812,6510190624),(813,405366852517552160),(814,217707194990636),(815,222105241501740),(816,224854020571180),(817,1085494519158989007),(818,33851730937318615227170825),(821,213861052039244),(822,216060075294796),(823,981897982156013608),(824,558479892791279660),(825,486444289657069590),(826,925713),(828,3252551),(829,3285319),(832,222657145061452),(833,224307217989731),(834,217709342736460),(835,981897982156128310),(836,1040432131384615062),(837,3318111),(841,4575224926977527496780),(842,8523368657784918950023),(845,53332555710519),(846,756685010740740136),(848,1026900988382969956),(849,1134987379439861884),(850,1143994578694602878),(852,37783101318059662709833774),(855,27447975968),(856,37783064366026369603846160),(857,8892321549808993599661),(858,963850593599782998),(861,819735405523927094),(862,1035908187637710950),(863,1008886589873487968),(864,1139534412930875532),(868,98965845491844),(873,7584096350),(877,123709890871443),(879,596759038729724023150615118005),(882,62129655373872),(883,72846082454832482526281868),(884,139103657795686),(885,60480052191239),(888,1112515566226948150),(890,9261373532570816012438),(891,76473007690317335264526476),(893,7583686688),(895,69827377619015),(896,1148555360443424943),(898,9335043386133921800325),(902,77380144857964065217847501),(907,140204712927415),(912,15436791910),(917,1139543211977138321),(921,623995533130310267332200071300),(926,1148557008301646014),(930,1080990362929848399),(931,1080990366486749295),(932,139653278580805),(933,69827377635407),(934,180241),(935,522466313918402277334697787524),(936,1153060607929073880),(937,8389402718),(941,393239),(947,6494042131851214160008),(952,77380661402831873436385442),(956,6376087620),(960,56628540153892),(961,572025879736918108),(962,9408979020804250837154),(966,1548336),(967,846777897163497605),(968,8523849822),(969,1148557008704381135),(970,95118830076058),(972,68726725247044),(973,8523595859),(974,4564057206446336809721012212007047),(976,69827176570983),(977,1153061708313116883),(978,8254840854),(979,69825297047574),(981,9408839395470833500310),(982,69827377725500),(983,103364831633548),(984,60480052568134),(985,4649007398023202455628),(986,9408979022454189686972),(988,77077507516117049700319382),(989,1148519072331612310),(990,69827377872990),(991,8523849838),(992,9445881522748867313852),(993,14831984737),(995,9408979022453115945148),(996,135802304004277),(998,9445872508951536042172),(999,3320765255823988736044),(1000,76473782494107423305220258),(1001,1098981675520925843),(1002,9408695262688423854230),(1003,1153060609606779061),(1004,105015844151461),(1005,1153060607593439420),(1006,9445872508950931939516),(1007,1153060609002676412),(1009,139100570443957),(1011,1148522920622260386),(1012,56631627382820),(1013,8523620443),(1014,77380587593335931865440464),(1016,1139534415481462938),(1017,4575224926977527521358),(1018,69826572509278),(1019,1153060609606820021),(1020,7932928714644005372054),(1021,633902378359595187678180262094),(1022,7583793169),(1023,74357940935341591244529842),(1024,76473413541208801691181190),(1025,33854018585810625662386222),(1026,8523595827),(1027,69825297047590),(1028,13355491369),(1029,633902378470275654318923940002),(1030,49483258363910),(1031,1031427681043259561),(1032,623995533130310267332200071364),(1033,67101913865685122807873676),(1036,16980336855),(1037,9335097462319832735908),(1038,76774980719648480066453646),(1039,59380406648900),(1040,1148538315932745878),(1041,74357940935341591244529847),(1042,9003074085041039228997),(1043,69827377856604),(1044,9445746397715736666272),(1045,8855464076159572877366),(1046,62128917282848),(1047,463924643259580484),(1048,9445818464106941382829),(1049,74357977846845786507894990),(1050,1148553160883396798),(1051,68727664943149),(1053,8191322743263783567505),(1054,34156176249234388490338350),(1055,6778749010),(1056,633902378470253129724186075168),(1057,130300517498972),(1058,4698177577),(1059,15302295621),(1060,9076802505193597485206),(1061,125356539945014),(1062,563017029805252677),(1063,1450016),(1064,9002857885867559002276),(1065,6241755206),(1066,62128917102633),(1068,1139534415615606964),(1069,62128917102660),(1070,60480052191270),(1071,67627213692996),(1072,103915996954786),(1073,68725651308604),(1077,92370050818182),(1078,794669),(1079,8707709976289488437393),(1080,990895282853126277),(1081,11275468809),(1082,9335097462319832473764),(1084,3691249671),(1085,1099005867796832419),(1086,8560320664683437228073),(1087,4612118416224659619918),(1089,1139548160853287093),(1090,7674638263316085088398),(1091,8892267487368991350926),(1092,1148553160883421371),(1093,90712930852872),(1094,9298149904035226058892),(1095,113260906021007),(1096,4026867729),(1097,9445818464106941358256),(1098,3221561382),(1099,1103503968993730758),(1100,5172633493308612027649046307143830),(1101,1148531716178313370),(1102,8892267488468502978696),(1103,990895283725664401),(1104,1153061708849963198),(1105,1080990366486749309),(1106,8389402704),(1108,9445881521099733999806),(1109,9003042556540749717573),(1110,454916894853013536),(1112,101167216959525),(1114,38387490413869084560539692),(1115,15436669071),(1118,13691822245),(1119,8389492795),(1120,77078356133924276428005582),(1121,563017031214735420),(1122,9076870067985173766183),(1123,563012082606833700),(1124,1139543211976859812),(1125,62126970511368),(1126,62126970707985),(1127,9445872497403912192181),(1128,5111771407403501709985384058093728),(1129,846771848440135825),(1130,121504558719036),(1132,1126004373065261234),(1133,846777897163235461),(1134,105014636109975),(1135,1148557009375502524),(1136,105015642783906),(1137,9076843046387410083975),(1138,9408924975959052632247),(1139,609139043474784617235405987911),(1140,124806919266468),(1142,138001058799780),(1143,9408852906269715513494),(1144,8892371100950437871782),(1145,9003042556542897758381),(1146,631425591254541697852643811367),(1147,62129655119889),(1149,459414446226857990),(1150,1031425481885761669),(1151,609138741132487128346504085672),(1152,633902378470018916152197423266),(1153,9076626847213997645974),(1154,68722496970784),(1155,9408852906269715611798),(1156,572019282331623472),(1157,631424986976067842365536960560),(1158,131951059410985),(1159,1085469776657268881),(1160,8191183131675536392342),(1161,72846082459336082153635976),(1162,990895283188793477),(1163,1085481321260908689),(1164,9335151509363249086587),(1165,4361173682034490242070852326752391),(1166,9076870068535266418886),(1167,9445881518900643741918),(1168,42540468488704677714836320578067284070),(1169,9261364533069014925476),(1170,77380661402821424854696098),(1172,1112516666678870180),(1173,7584096348),(1174,6493974569610130817105),(1175,9335079445719279796384),(1176,609126650177158998776142250116),(1177,45634967666694),(1178,62128917086216),(1179,6936804533558808641604),(1181,77078356151939224693342370),(1182,91812442480676),(1184,463926292258414633),(1185,463902651147714599),(1186,62126433837088),(1187,4612104896077579534380),(1188,14429888659),(1189,3691397153),(1190,9002857884217015459873),(1191,37480722248671019093557292),(1192,1026940575633997924),(1193,6510305348),(1194,69825498669088),(1196,1080994217999442092),(1197,123315045791168742289932332),(1199,77380587593326032837787810),(1202,3221561380),(1203,33853944789819433645621292),(1204,77380661434362020106969276),(1205,7674638261117061832837),(1206,8254840870),(1207,5369266217),(1208,6778650665),(1209,9076807012641851195542),(1210,9371959419221404950654),(1211,1008928376751702166),(1212,5369282601),(1213,62129789444141),(1214,26642669591),(1215,2751725590),(1216,563012082607079492),(1218,62129789739056),(1219,572024229395554336),(1220,794672),(1221,7584096297),(1222,563003834994483255),(1223,8389361723),(1224,16845365342),(1225,9408965508355497582782),(1226,247724370938896392),(1227,69827176046639),(1228,77380144848943668266000506),(1229,1098981675319492772),(1230,184667377475059719),(1231,309517956776577237111638655013),(1232,7248584796),(1233,972895731106496695),(1234,37480832969667857997201452),(1235,6510116881),(1236,6510329948),(1237,9408979023553701355727),(1238,69822679752751),(1239,33853465129440271045066768),(1241,1148557009375387855),(1242,1153061709319749815),(1243,9408979020803647135934),(1244,8523595835),(1245,56629546901545),(1246,9298127387684947132540),(1247,30239522816022),(1249,9335137996365679403184),(1251,628949711360505988119847649435),(1252,68725651152941),(1253,8389435469),(1254,9408979020803177095330),(1255,1153061707440685272),(1256,968375087236694163),(1257,56631426277455),(1258,2751774756),(1259,1135029716073300092),(1261,59380540940356),(1262,55531578957860),(1264,968378385771675814),(1265,9445872497403912167588),(1266,1148550411231920273),(1267,224306882388046),(1268,2072739),(1269,1548320),(1270,56631627014151),(1273,563009333827764284),(1274,972895727079120967),(1275,4612140933121606918180),(1276,9408978988365301678134),(1277,30239321489415),(1278,1139543212245655733),(1279,9408947493956987895931),(1280,69827176439887),(1281,8523726907),(1282,77078245444448234050519202),(1283,9408979012556504359093),(1284,8892262985418631422092),(1285,71939609662749818444439694),(1286,1085494518219399313),(1287,9408979013656687059104),(1288,56627600588807),(1289,33853944789827131569438764),(1290,33854018585804027250196524),(1293,9445818460806795624557),(1294,68725987065888),(1295,68725651497020),(1296,8389091360),(1297,222105241526313),(1299,1148557009375109293),(1300,981902380337037398),(1301,9408947493957323702462),(1302,77078356138423475190014114),(1303,6174761028),(1305,14160724036),(1306,7674638256168252850309),(1308,999919526551486614),(1310,633902378211998707192010547362),(1311,1783495277937418316),(1312,80273342496881),(1313,277327586340361188502256353288),(1315,3252233),(1318,70126220933327874010955926),(1319,1135007168165814326),(1320,828761845627920476),(1321,563012082607030340),(1322,261239017910378535),(1329,1148536114828992693),(1330,77078319244940828349309135),(1331,990904630581133457),(1332,8892267488468502978700),(1335,53331616104480),(1336,56631627210784),(1337,68726255534157),(1340,12027736550504988786756),(1341,463924644199129120),(1344,837764099563724943),(1346,837766848812695697),(1349,631423777459952433327488295118),(1350,1315106623106613288),(1351,131407076188294),(1352,9408979020801432281250),(1353,76473782561672966145056988),(1354,7584186385),(1355,9445872513900143747292),(1356,68727060865084),(1357,6778568712),(1359,8892375604549394137252),(1360,8523726947),(1361,130298906689604),(1362,62128917299232),(1363,62129319985231),(1364,9371702662907501707304),(1365,7674638263316085088392),(1367,9003096605238333579428),(1368,609136019573626447386241253544),(1369,37480832969667857997201445),(1370,3320765255823049162789),(1371,4575301489820661661777),(1372,6778798116),(1373,7583858705),(1374,68725651120160),(1375,8302025743848468381841),(1377,138554573168781),(1378,1153061708514443439),(1379,631425893670518143178331570230),(1380,8302034753247350751377),(1383,8301967182757513920662),(1384,9445881521099398504670),(1385,441397847553171511),(1386,109408319627305),(1387,9445881516150522241214),(1389,1153061708313141438),(1391,335889),(1392,9076798002144061571207),(1393,999917878962151559),(1394,9076838537839242788999),(1395,9335137996365948010660),(1397,8818584112558756855958),(1398,9445881522749001294014),(1399,9076798001593970188423),(1400,1130525566757953671),(1401,69827377897575),(1402,77380144857966262831538351),(1403,1148557009375502517),(1404,1135026966690889852),(1405,9003056068993060020293),(1406,1013431976446263501),(1407,7584202769),(1408,1135039063399170237),(1409,999917328870719671),(1410,62129789599785),(1411,8892253978219376681096),(1412,1148557009174143191),(1413,1013429776953016465),(1414,128108541542441),(1415,77380661380308926557970608),(1416,1450081),(1417,9076798003793396162710),(1418,1148518522240155798),(1419,9335137994716412084412),(1420,7932955736241568268438),(1421,1148557009375502556),(1423,1148555359906676919),(1425,1450044),(1427,572025879736737840),(1428,37782326469233576784724014),(1430,596749969941091719748711989381),(1431,9408924944619749523601),(1432,140754468692149),(1434,8523251547150365376678),(1435,69825498677327),(1436,68726725320796),(1437,261239018044620823),(1438,88859811120683203371794438),(1439,9408924972660920205478),(1440,609138438975003871658447847592),(1441,68725986852924),(1442,6862999540670531772456),(1445,131957436235919),(1446,1144052852273717341),(1447,62129655382057),(1449,9445746397716005175456),(1450,33539064520742),(1451,56628540219439),(1452,828761845627920481),(1453,3959873574),(1456,71939646596753318401589398),(1457,9076798003793328914582),(1459,68727664689229),(1460,9224371956933029675195),(1461,160535408943141),(1462,1080943081916432416),(1464,9335178535360133865660),(1465,9408852905719624155286),(1466,9445818456959444689056),(1467,62127776063527),(1468,307043285955912527111399260236),(1469,68727664771117),(1471,999917878961578119),(1472,222104301928485),(1473,140200551743650),(1474,69826370789398),(1475,7583793193),(1476,1013429776952729733),(1477,69826572435503),(1478,53332622811168),(1479,459392453443903494),(1480,31888924573702),(1481,1148557009576796348),(1482,67102135271651103980306574),(1483,1134986279256858705),(1484,1008926177124515936),(1485,4685981958108659130390),(1486,999917878961954963),(1487,130306893258912),(1488,572024230469533775),(1490,9002857885317668872356),(1491,486444289657118765),(1492,7305658333200229924999),(1493,13503521126143398363185),(1495,49483258306566),(1496,56628540211241),(1497,8389353540),(1499,12684501033),(1502,1153061709118447799),(1504,1148550411634647206),(1505,9076870068535266394247),(1506,8389435483),(1507,572024229395554372),(1509,463901001410486280),(1510,1130507972356915350),(1511,311995046039244553918423367756),(1513,9445881521099398504638),(1514,8389353532),(1515,9076653868811761819798),(1516,1148550411634647238),(1517,56631426146372),(1518,4612149944720518545414),(1520,68726725271643),(1521,5839044663),(1522,414374051772399622),(1524,122604069773350),(1526,69825498636343),(1527,13429788191944442880044),(1529,626471413061253009550160543838),(1530,217711691669582),(1531,76471273520688934880575542),(1532,68726724984891),(1533,1139536064882180192),(1534,68726725247027),(1535,8191210148874247422097),(1536,1035923583082487951),(1537,631424986976067851716553605270),(1538,6241697800),(1539,1107989974287311011),(1542,77379554490089513927573649),(1543,1144032512986611838),(1544,9003096605238333579460),(1546,14027366532),(1547,160536013340709),(1552,124809201172684),(1553,1153060608063275196),(1554,1107986675685154966),(1555,1080956276055982120),(1557,9408879910273146044582),(1559,3154452512),(1560,33551491892913852274630695),(1561,557139514502138155163993571461),(1562,8191286718314249896081),(1564,882795696649994373),(1565,9445746396616090845344),(1566,16913186940),(1568,9224371956932157210771),(1569,92368641335345),(1571,7674566190327542120583),(1572,1139543212379906212),(1574,8781650092566125076551),(1575,247726020139253766),(1576,515036255277526834930159779856),(1577,131951059345444),(1578,65894242622850078675615876),(1582,364824557313466377),(1583,9003056068993060839629),(1584,74357129229057795259891720),(1585,131951059927073),(1587,74356280566225577106915463),(1588,1753268),(1589,1753251),(1590,7248601189),(1591,69826371182630),(1592,119861130412236),(1595,9408884439714182652111),(1596,1783494178089844768),(1598,76473561182726933536538812),(1600,1148550411634647175),(1601,130300517253180),(1602,463926293533294599),(1604,999917878962077875),(1605,609133602681357510002217107588),(1606,14362787894),(1608,463926289976598566),(1610,2617507847),(1611,126457864577158),(1612,69825901371471),(1613,74357129229057803918368918),(1615,92370050932873),(1616,10133889074),(1620,9445746397714998403232),(1621,247726020005011495),(1622,62129789829217),(1624,103366643679372),(1626,4094009376),(1627,6509928480),(1629,7674638256168252833927),(1631,274749817127960598),(1632,69826572509222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54451a88891689 0x105c32a807906de 0x20c39686e1083a 0x1cc463485b9088e) (w 0xf6c2fe800b022e 0x16e422380c7120e 0x11ec398819918d2 0x2232055c00b0156)) (q (w 0x177c02f896b0446 0x20c39681510e12 0x392063c00b022e 0x71406580ef80ca) (w 0x1b8403880770d92 0x2e0a135c00b022e 0x2a141358105110a 0x1c2406385fd0c6a))) (q (q (w 0x1b8408b80ab02a2 0x2c3988c69088e 0x29c0cc80830e5a 0x13dc1708672814f) (w 0x190415485f90e4e 0x187c0c68203083e 0x1b84053872f0e7a 0x1cc400580410e3e)) (q (w 0x2fc54d40a798d2 0x202c2cb83e505da 0x16e422386e1083e 0x1cc463480a70146) (w 0x512055c7270016 0x211c055872f064a 0xf0c041872d0e4e 0x31a405380410e3e)))) (q (q (q (w 0x288437d865e8157 0x31e05280bd0c72 0xf643978b83038e 0x20c39686e10156) (w 0x10438f85b9088e 0x2c3988c69014e 0x2c2c01d80808157 0x4541d38491020a)) (q (w 0xf941b78655083a 0x185430b85a50bae 0x16e400584470156 0x29c051873118d2) (w 0x1cb40ce80c68103 0x20430f872f0106 0x1cc405380410e3e 0x45400540818016))) (q (q (w 0x1c7c5c28080814f 0x1c142fe40ab8082 0x53426e85a907ca 0x1124362870904c2) (w 0x1d1c2de867502a2 0x31a439680ab0a52 0x20c020871f0102 0x2ae397800b083e)) (q (w 0x1374364819312d5 0xf942d483b509a6 0x14a43a385bd0726 0x2c2c0a88709014e) (w 0x112433a86c51032 0x1cb400580ab0146 0x20c397808118d2 0x76c2708846814f))))) (q (q (q (q (w 0x1c241e184bd149a 0x2ac051844902a2 0x18144b6814d0016 0x2043968c69014e) (w 0x31e04180410e3e 0x274c0a2c631086d 0x172c0638729031b 0x29c30286090b06)) (q (w 0xf0c0058461014a 0x10438f808118d2 0x73c39340a78156 0x20c396817d09c2) (w 0x247439340ab8102 0x41c38481cf0156 0x14a405380830e5a 0x228a055c0810b7a))) (q (q (w 0x31e04080a70106 0x31c3df80ab18d1 0x1972053c081014e 0xc4c52380bf0502) (w 0xcbc2f885010abe 0x14cc00584610532 0x1cb4020871f0a62 0xa0c1e187910106)) (q (w 0x31a405382ed0102 0x2ac3df80808157 0xb6c37b88468157 0x19c14c83ed145e) (w 0x206432a8b0b0666 0x11845c287a70a62 0x29c17e88590786 0x31a433a86c50016)))) (q (q (q (w 0x1cb404080ab0e5e 0x31e020871f0106 0x1b2432a80d70fe1 0x12dc258813f0a3a) (w 0x211c2d8849d09c2 0xc0c17e800b05b6 0x31a40a88709014e 0x20c39680ab0e5e)) (q (w 0x12f406380a5052a 0x10438f8c690786 0x1d1c55084c28017 0x29c176800b0e52) (w 0x1fb2005c0830102 0x112c03740418c46 0x105420d8a2880df 0x20e19d884c8103))) (q (q (w 0x29e24e84df04c5 0x44c08180db14d1 0x150447240ab80ee 0x22c14e805a818f) (w 0x864085804b0ffa 0x110c226895080b7 0x1164229895081af 0x2360468376820f)) (q (w 0xdda09fc3990f39 0x1ddc2a98207011e 0x23601b808c811f 0x41e03381070c1d) (w 0x34c12280e111b1 0x25440e286a10bb6 0x1bcc03c807700e2 0x41c02f806700ca)))))) (q (q (q (q (q (w 0x1d8c279808e81a7 0xfc01e8757027e 0x254435080b70066 0x33c06581c50146) (w 0x34c081828d020a 0x19c03281130de6 0x1d5a01ec10700be 0x10c3b180b717da)) (q (w 0x23404c83650732 0x71416181fb03ea 0x2e0c3bb88e10e72 0x2dc30740438de6) (w 0x10c0df881d011b 0x10e3798b8311c2 0x2544067808d01fd 0x41c03381130086))) (q (q (w 0x183a021c065007a 0x1a8406580ff0162 0x41c02f81130086 0xedc14880a08087) (w 0x3dc4a881c50d42 0x3e403c807700e2 0x19c02f803d0086 0x2a01ec6f300ca)) (q (w 0x1dc071804390c2 0x32c01e81130de6 0xd141b38950811b 0x3940eb83f5012e) (w 0x23407f86f301c6 0x236065803d0226 0x1d8a047c3990db5 0x25c022808f0546)))) (q (q (q (w 0x3ec40980e50122 0x1bcc04680a301f2 0x236065803d0226 0x2182047c10f13d5) (w 0x26a4005842517fe 0x28620181130de6 0x1b6c03c844d0205 0x44c07280a10ec6)) (q (w 0x1ebc04680cb007a 0xd52046c03d0226 0x9f2050c3a10a2e 0x100c5bf847b08be) (w 0x2c307824b0066 0x3fc0eb80cd0fb2 0x1bcc0198051020a 0x25c04980d70bbe))) (q (q (w 0x10744a880790732 0x236a069c115082e 0xd3c06f80b904fa 0x204c35080530206) (w 0x24c37980d7012e 0x254403c81150732 0x38601e8417083a 0x9f422f82bf0c49)) (q (w 0x236c06680f5121e 0x2c07081d701c6 0x5c02980250eae 0x24c20f84030d42) (w 0xf41cc80971026 0x35c20b895100f2 0x34c3798115083a 0x34e20f8775007a))))) (q (q (q (q (w 0x17206bc10b0d9e 0x17c04a405d83a6 0x38622881b0812b 0x7c207cc4430801) (w 0x7b429b815b16ae 0x2ec05982f481f7 0x4fe223849a820f 0x1d520a8c3510a4d)) (q (w 0xda41d24193804a 0x6c622a8a388333 0x6620dfc2e50011 0xe7c24a41db8692) (w 0x1aec05b869483db 0x7d6150866083e3 0xf92122c861049d 0x2a135c2fd08b2))) (q (q (w 0x1e444242778776 0x107420b800884f7 0xa0608a810284ff 0xff2146c4db0f9d) (w 0x32ac130429188b6 0x24dc005429584ba 0xad604682f48547 0xb9603b82c10205)) (q (w 0xc2e1f7886111a5 0xc2a19dc0cb05ca 0xc2e2eb80cf084e 0xb94071806507dd) (w 0x9fc36d82d48683 0xd760048c548693 0x184c26e81fb02ed 0x3c2b843658a9a)))) (q (q (q (w 0x107436d841706cf 0xe4e17987568713 0x7b21b3c01306cd 0xe7c56441ed8232) (w 0xede206892a874f 0x173c072805f0751 0x22c446340e58006 0xd721d4c2e11532)) (q (w 0x1a6c49543bb801e 0x79c17743c794de 0xbbe25e814d02c2 0x12421e4c14d167d) (w 0x10ac41943d9873e 0x1b1a1f1c593112e 0xe3a200c73f0ffa 0x2da21c7c6c310e6))) (q (q (w 0x1772215c3b308a6 0x170c421444b851e 0x2a22fc6110afa 0x1174601424f849e) (w 0x117622e8c3488cf 0x19ba058c0b10d39 0x28d402a44819032 0xdc64b44958132)) (q (w 0x22dc03288850122 0x22dc64b84948937 0xdec1c2880c892b 0x2a6c4a9830f0092) (w 0x118c30344bb85c2 0x252415e869c8993 0x1c6c24e800b1032 0xc0c25d840d0e26))))))) (q (q (q (q (q (q (w 0x133e19182ed05fa 0x51c53488611335 0x1c4c1fe85b500be 0x9425d83e90e1e) (w 0x1c6423086dd0016 0x109423883791256 0x44c08784cf08da 0x19ba267c2ed071e)) (q (w 0x51c216869d05fe 0xabc51f899b0e3a 0x44c00586331292 0x943878819071e) (w 0x1c4c2d8810f0cb2 0x134638d82ed0976 0x20ec16d849711e5 0x12543858311098e))) (q (q (w 0x8c43c8049192a 0x12ec38985b109a2 0x1c5408786dd0226 0x1c6c176838f099e) (w 0x125621280250e1e 0x1140898b110131 0xbb41c784cf116e 0x43c24a846f06f2)) (q (w 0xbb424a846d180a 0x27b419e438f821e 0x19843198be10d5a 0x263c55e8c790f9e) (w 0xe341bd8a1d08c6 0xc4418980c5094e 0x31e2231c10f0112 0x224206810f148e)))) (q (q (q (w 0x1c541c78463021e 0x184a044c2ed099e 0x1dc21c7c54915ea 0x1144545446388b6) (w 0x116433744958652 0x101c23644a787ea 0x12ee2c98922880f 0x133e29989970ad5)) (q (w 0x1346248844907cd 0x136e04183870629 0x2a155c2ab0015 0x4d400541418282) (w 0x936126800a826b 0x2a128c2510015 0x9d4005425584aa 0x94e129800a84eb))) (q (q (w 0x2a125c24b0015 0x16cc00544e78f1e 0x148e2da800a89e7 0x2a124c2490015) (w 0x9e4005413b8276 0x8ee11d800a84f3 0x2a11ec23d0015 0xa9c00542a5854a)) (q (w 0x4f609e800a854f 0x2a0a1c1430015 0x91c0054147828e 0xabe157800a848f) (w 0x2a156c2ad0015 0x1f5c00545278fc6 0x156e428800a8aa3 0x2a2b8c8db0015))))) (q (q (q (q (w 0x240c00545799202 0x16ce47e800a8b33 0x2a2dac8e90015 0x253400545c79292) (w 0x52e0a5800a8b9f 0x2a2edca2d0015 0x273400545dd944e 0x180e4cd800a8bfb)) (q (w 0x2a309ca3d0015 0x1fdc005463193c6 0x1906467800a8c7b 0x2a0eec1dd0015) (w 0x2bdc005465594c6 0x19ce597800a8cd3 0x2a33ec9fd0015 0x2944005468d9662))) (q (q (w 0x1a6e5d2800a8d2b 0x2a355cb590015 0x2f5c00546c597ee 0x1b6e441800a8d93) (w 0x2a370c8c90015 0x1a2400546e393f2 0x14fe29f800a8d13 0x2a1f7c3ef0015)) (q (w 0x203c00544318862 0x1bde507800a8de7 0x2a37cc7c90015 0x24bc00546fd8fa6) (w 0x10fe21f800a8e0b 0x2a384c7850015 0x257c00543b18762 0x17be2f7800a8e3f)))) (q (q (q (w 0x2a391ca070015 0x98c00542bd857a 0x5d60ba800a84c7 0x2a002c0050015) (w 0x1b0400546df8dbe 0x1c963fc800a8d83 0x2a393c8ed0015 0x91400547299002)) (q (w 0x29e053800a848b 0x2a19dc33b0015 0xd04005430b8616 0x2e1d4800a8683) (w 0xa621d4c2170315 0x18143c8872d86c6 0x1bfc189472f8b8a 0x239c25a47318e96))) (q (q (w 0x15ac1898595029a 0x62416d812d09ee 0xea447b839108ae 0x157410b804d1196) (w 0x2314189404d82fa 0x2bc35a42178312 0xd0c25a43a9816a 0x185a3a3c5130b02)) (q (w 0x90e2db861b0486 0x1dc62ec823d0b5d 0x251c3e782e314a5 0xfba171c4f9065e) (w 0x94a3c2c043113e 0x12da152c23d054a 0xa7c0fa45b58b6a 0xd04172804283eb)))))) (q (q (q (q (q (w 0x14041158c1685cb 0x105c15b434189f2 0x1e0c3bd44418882 0x1e3e3be877f0ede) (w 0x98412e815d189d 0x1e763df85370f2f 0xbd23cfc11516e9 0x114430847a98196)) (q (w 0x26523dbc5b90bae 0xa7c50a804f135a 0x1efc01583630542 0x1413b47c58f22) (w 0x1f2e1d980f88f93 0x1f4e2c885a104a1 0x10d633686970869 0xf861f0847507c9))) (q (q (w 0x11d617089f70875 0x319a023c0470315 0x50c25a403f807e 0x167451547d78a2a) (w 0x1f8e64184b48fc3 0x12b62568b010c05 0x2b5a3f2c5911065 0x50c1f747ed8c42)) (q (w 0x18ea3f7c04304a6 0x50412947f78052 0x94a400c2ab0ff3 0x10a4203480f8286) (w 0x2cdc3f58a12880f 0x11a42b445e38bc6 0x1e4438d44698422 0x204e1578bf28fd7)))) (q (q (q (w 0x2e344098cb71169 0x14442d8810f12aa 0x1fd438c87eb1372 0x1c444c88a929027) (w 0x1fac2d885111026 0x1c6a3f5c7f50e32 0x1fac38e8b1b0ea6 0x111c4054813984e)) (q (w 0xc8c2d8861f0b72 0xe4463048158dba 0x42408c86c310e6 0x16942758c5f0922) (w 0x16e438c87fb0b46 0x128218fc31f088e 0x12f4223831f073a 0x19bc1d98c60863f))) (q (q (w 0x1244037810b06f2 0xadc08a86c310e6 0x1b0a40bc4470b72 0xfec1cc848500b6) (w 0x19bc22384a106f2 0xc7c40b871901c2 0x16a18fc5b9097a 0xe9c361848d06f2)) (q (w 0x23dc02e808a87f7 0x17636188730722 0x16a045c11507f5 0x251c50f405b8722) (w 0x159416443fb8f9e 0x834164448597f2 0x12141fd44a18e32 0x170c48544858666))))) (q (q (q (q (w 0x20dc28082111706 0x12842424501838e 0x1b742dc87190a02 0x205e14e80ec890b) (w 0x19c223837d090a 0x1c6438d805b0d86 0x204c38888150c42 0x2fe2242c7eb0e3a)) (q (w 0xbc41aa83fb09ee 0xccc18a831305b6 0xb2c28084a10186 0x1b0c0338485102e) (w 0x22c243848300b6 0x1c6c22385b90dba 0x205418f86210e32 0x1fac38e88130e22))) (q (q (w 0xd56591809a8117 0x6425b84ad0969 0xf82242c05510d6 0xcc01b87330b52) (w 0xf3a019c4850006 0x26429481b90fb2 0x12f417688b70986 0xf8405b80b0806f)) (q (w 0x168c2d48497006e 0x17c5618811096a 0x13ac0198355003a 0x46422385b9091a) (w 0x188438c87fd0d86 0x2c625e8815063e 0x120c1cc84950cdd 0x1ff436180b10373)))) (q (q (q (w 0x12f431087190b72 0x16e40dc40b1863e 0x9f437e869c8373 0xdc1f08107016e) (w 0x12d42d185a9092e 0x7402f8ac31022 0x13ac0dc81190b72 0xcc0768621097a)) (q (w 0x4640dc848d09d6 0xc7c31084470b72 0x2054058829d097a 0x18fc29786368067) (w 0x42c621805d15fe 0xa7c01980378d86 0x1c6438d80b10542 0xce40a831f0c42))) (q (q (w 0x1c443f5871d0116 0x17619185231026 0x412045c5d70f95 0x1dc0fb8727193e) (w 0x1e140da84270582 0x111c36e8067073e 0x16c361827d0646 0x282a058c719022a)) (q (w 0x19bc03f85530732 0x111c36e830b0f0a 0x1b0c19180b1022a 0x1438c811500b6) (w 0x6e600287148163 0x201c3d3802d171d 0xb6385871d1716 0x1c5438c80b10372)))))))) (q (q (q (q (q (q (q (w 0x1b4c38841b980ba 0x24620dcc7190372 0x11bc53484c90552 0x43408786c308da) (w 0x7de38e86dd0e22 0x270c02081f90e3d 0x127426f8c5f0c46 0x44c0fb40418b62)) (q (w 0x104388810d0d86 0x7400f82e918be 0x2c6c2888c491822 0x137c24e86dd0b62) (w 0x10602e87150372 0x122c310870d0cdd 0x1c3c33184df0a82 0x1e4438e410d804a))) (q (q (w 0x1c6c3a98711021a 0x17438a81b90082 0x1761ad895a8083 0x43632c8abd0d5e) (w 0x10341db810f114a 0x7de3df871c8373 0xb1427b88251685 0xe344c284710ace)) (q (w 0x148c0fb85410e32 0x14a438d840d093a 0x17944ff871c83f3 0x216c38c430b904e) (w 0x13dc25886df05b6 0x2d040fd85230616 0x134c26a82ed000a 0x1274020842503f2)))) (q (q (q (w 0x7e638d840d0b7a 0x1a9c0e689850a11 0xba4199866b129e 0x13dc25884b3003e) (w 0xfa41fe430b893e 0x312400f846106ab 0x32b438c85110962 0x12742ef84290616)) (q (w 0x109421781f90b62 0xc2e29486dd0082 0x159c27b82a918f9 0x15042a78719071a) (w 0x1b74294830b0e3a 0xc2e0fc85b108c2 0x12c4259801f06a9 0x12742d884250dba))) (q (q (w 0xd5623081f90082 0x71408e825b0e15 0xfdc2e9842b046a 0xd5428f851d0cde) (w 0x134c26a82fd029a 0x1b740fc85b10616 0x96a0fcc5bd093a 0xf5c337430b846a)) (q (w 0xd562de849d0a3a 0xa0c3df832f0e59 0xf0c02083550e36 0x2c438e435589ee) (w 0x534385871106aa 0xbb426a81f9000a 0x16f424e84d305fa 0x47441181c486ab))))) (q (q (q (q (w 0x3e208ec5bd093a 0xffc14043cf8b4e 0x7ec0fe83cf0b5e 0x19bc1d9811d02ee) (w 0x1b741aa85150a26 0x7e43888041084a 0x135426982fd1786 0x314208ec5bd093a)) (q (w 0xc3c1888391008a 0x12240f981fd0e32 0xbb426a8bc302ee 0x7c60a800509a6) (w 0x12c425982db003a 0x148c2de849d023a 0x14a42ff81f6803f 0x2c208ec71b003e))) (q (q (w 0x1c620f9c71d0a82 0x96c30082ef08d2 0x2e142c385c3014a 0x1c74501849d0c0a) (w 0x1c442de870b102a 0x1400f852903f2 0x1c4400f81f3023a 0x137c058401f83f2)) (q (w 0x3224122411d803e 0x47436e83e904fa 0x10421284cb0a9e 0x13720f9c71d003e) (w 0xfa404483dd11ba 0x109405887110486 0x137c2de849d0082 0x148c0f9871d003e)))) (q (q (q (w 0x1c641db87108163 0x174421387d083e7 0x109436e81f30e36 0x7c26f811d0082) (w 0xc4a058c0b10e3a 0x58406880270abe 0xff2013c503106e 0x9c38d83f7057a)) (q (w 0x137417682fd07a6 0x148c11a8237029a 0x984232852906c6 0x28c5c287a504ba) (w 0x12f402084250dba 0x137c38c85bd093a 0x1438580b1003e 0x80c0fd84dc804f))) (q (q (w 0xc0c0388105103a 0x1c4436181170e52 0x104212840f0cea 0x1c642de849d097a) (w 0x9c385801f09be 0x1c6c05885ff000a 0x8d413e824e804f 0x1f3c34183af0b1e)) (q (w 0xd8c14e829f03ea 0x6dc41b852308ca 0x9c28185c503ee 0x1c6425e8041093e) (w 0x2c42ff801f09be 0x19dc53c401f800a 0xb7419a8658804f 0x10bc65686a916f2)))))) (q (q (q (q (q (w 0x1c54295838d0852 0x159c0e681b28163 0x10dc1c386970ad6 0x47629583c30532) (w 0x1040b0c3f10c09 0x6ce00f87150a56 0x2c429581610239 0x7c38a849f0082)) (q (w 0x2c455089d28163 0x7c38a852b0082 0x4760e187148163 0x5862678b770599) (w 0x70e38a852b071a 0xa620b0c52b02c1 0x5841ad83870366 0x2c40e187150786))) (q (q (w 0x2c6020801f023a 0x14442fd81e90f19 0x1c6c2e182cd0b62 0x2c438c87bf0c0a) (w 0x47600f87150a6e 0x58616e8385061d 0xf6a0d9ccb50595 0x166c23083e90112)) (q (w 0x17ea0e1c4250b4a 0x16c402081c3011e 0x23e05887190a22 0x23c38882af162d) (w 0x18ca047c0b10e32 0x209c285828305ee 0x73645a86048387 0x1ab40e1841107da)))) (q (q (q (w 0xa7c15081f50cba 0x171411841c38b8a 0x259c1b18a0283e7 0x10440f981f79426) (w 0x70c0cb85f10f5a 0x2c408e808f0e36 0x7c38a8041093e 0x265c0f482cc811f)) (q (w 0x101420587b28163 0x259c0f38784823b 0xfc41978b7b0226 0x263c38e86dd0f66) (w 0x22920e1c71b081a 0x24ac0e141e9870a 0x103420986c303d2 0xf0c020849f0e36))) (q (q (w 0x24ac38c41c3811e 0x23c38e81c31636 0x23c1e18041023a 0x159c24b8afa823b) (w 0x1c642758aa70382 0x7c38a85b11636 0x1041b1808f0e3a 0x1c6a0e1c11d06f6)) (q (w 0x4741bd81c3114a 0xc7c31084ea823b 0x179427b85230962 0x47438888150e36) (w 0x7c38a808f0e3a 0x160c24b82db077e 0x7c38a84c30382 0x70e020835f06c6))))) (q (q (q (q (w 0x4743888523063d 0x7c38a808f0e3a 0xcc08c8a6683d3 0xfc45bd898f006e) (w 0xfb429185f1053a 0x188438c8503086a 0x1041e181c303d2 0x47438888150e36)) (q (w 0x7c38a808f0e3a 0x16cc1fe401f8646 0xd9455440339912 0x51c0ba8727053a) (w 0x127400f84030006 0x2bac1bb4003800a 0xc34e80b700fa 0x171c019847b08f2))) (q (q (w 0x1438c827d022a 0x1b742de866305fa 0x1c3c222841f0e36 0x107420b866f004a) (w 0x16b45b94003803e 0x37c06682c3049e 0x1f407f810506ee 0x11e423e8445016e)) (q (w 0xa743808aa88067 0x169c11e8603038a 0x16cc0a382550b42 0x171c01980378d3a) (w 0x105c33786dd04fa 0x107c38d8523083a 0x94387801f0806 0x170c2a986108067)))) (q (q (q (w 0x10c3d685e90e3a 0x10e2020c6dd053a 0x50c09f84cd020e 0x14dc3df408f828e) (w 0xf9208ec65f020f 0x2ce2e083b50166 0x2cc34e80230c71 0x1c742e28b7b023a)) (q (w 0x1043018147011e 0x148c36e80330b82 0x263c012870f088a 0x105c33780030e2a) (w 0x100c20f871b083a 0x1a72001c01f08f6 0x10430181470b8e 0x11ec00183d105fe))) (q (q (w 0x9438784450a46 0x1c6c20e84170cde 0xe00f8403083e 0x1c742e185531409) (w 0x10c15587ad0bd2 0x1a740a38603053a 0x100c29186dd173a 0x171c01b4033803e)) (q (w 0x148c36e803304fa 0xc571801f0806 0x19bc012870f088a 0x107c38d841d082e) (w 0xcac2f14003803e 0x209c0e9810f1256 0x7c201849f0f5a 0x1fba019c0030e22))))))) (q (q (q (q (q (q (w 0x198438581e70476 0x263c50e895b0372 0x11c41bd8385157a 0x1c74087892b0a46) (w 0x100c24f86dd0066 0xce0018711003e 0x51c12980891911 0x171c2538ae30d3a)) (q (w 0x16c4012870f07d2 0x19bc0018711055e 0x1c6c00f84190842 0x1e0c38d40038066) (w 0xc3898403083e 0x20ec0da8538803f 0x17fc36e802d0892 0x7c1708abb0d86))) (q (q (w 0x1c1200fc0030e26 0x2e84171402d8006 0x171441b88bf02c6 0x1fd400f403389f2) (w 0x28bc4a983ed0e22 0x1c4c019871b05c2 0x262414c401f8006 0x13ec41e820d1716)) (q (w 0x58c11584ee806f 0xbb454d4037806e 0x13bc24b829709a6 0x19b40134041894a) (w 0x10427d855f004f 0x1e8429487150b7a 0xf0c01b85cd1406 0x2ada01bc0030e26)))) (q (q (q (w 0x8444d0856d071a 0x704304408989fa 0x7c04480370a62 0xcc2ae84ed05c2) (w 0x1c4200fc0030e26 0x13cc5b885fb0f86 0x13e438d85d1055e 0x1c74001871309ee)) (q (w 0x14a40af4037803e 0x20dc27780410c96 0x46437b871b0a06 0x15742768abb0d86) (w 0x1c5400f871d0b72 0x2684201858318da 0x1c4c1708037094a 0x13cc301401f8006))) (q (q (w 0x1c442ab871b055e 0xdc255812d003e 0x7e001871305c2 0x16e436e82b108c5) (w 0xde00f87190c3a 0x26cc01b87df0901 0xde00f87190c3a 0x19ac020c1c108d5)) (q (w 0x10ec15081310c96 0x1c6c2068b431396 0x1c4c1708953006e 0x254c55a40378006) (w 0x2cdc28285070876 0xb8438d840d104e 0x18b2044c0030e26 0x58432583150052))))) (q (q (q (q (w 0x23e4d281310466 0x170c2c18aa30bf5 0x4760e98ba68167 0x19dc2c184c914f1) (w 0x26943368c6d094a 0x2cdc047415f8816 0x2f1a047c953103e 0x23c201815f0166)) (q (w 0x23e27989530bbe 0x9e5e384c9004d 0x12944d085830816 0x23a0afc95318da) (w 0x160c013408f83a2 0x12a43f4843b13ba 0x254c157815f011e 0xc38982e10786))) (q (q (w 0xdc38e8089003e 0xf94133827c804f 0x19bc2a2844509ba 0x1a34320871f0b4a) (w 0x18f415782ed1846 0x1c6c1878623083e 0x1b742de89cb0466 0x1c64001871305c2)) (q (w 0xccc0138711003e 0x10ec09686e0806f 0x276c282833f0e36 0x1c64001871305c2) (w 0x1c540138711003e 0x18e45c04037806e 0x9b2044c74d13da 0x4c4417871b0c9a)))) (q (q (q (w 0x2243618119005a 0x2f6c01b80270e22 0x276c3f481d10932 0xb6001871305c2) (w 0xebc18e86511519 0xd6454d408f8b12 0x23c0a4815f862a 0x162455c84a503a2)) (q (w 0xdc001871305c2 0x1c4c170850c82c3 0x6bc0a441b98006 0x1b8438d81b90b06) (w 0x1c4c0138711025a 0x6e600f87190006 0x2a340988583035d 0x6e40af831d0ca2))) (q (q (w 0x4b4370871b1766 0x1c4400f871905c2 0xc3898037004e 0xbec017874c8373) (w 0x70e5fa86b10cf2 0x74e31182af0bf1 0x2a6a042c08518b9 0x29e41ca80850386)) (q (w 0x2fd433686790d1e 0x23745b940859766 0x15043d1861709ba 0x1bfc38e84470c42) (w 0x1c720e1c5bd05da 0xdfc3a586c3060a 0x11d404281c3061e 0x125c27b81d30e36)))))) (q (q (q (q (q (w 0x100c0dc84a90956 0xb841e181610782 0x7c38c80030e26 0x1c5401b80270e22) (w 0x1f72001c323005a 0x1134606401f8836 0x106c26b85f8804f 0x181c2128750805b)) (q (w 0x107c5c980b30ab2 0x183c1f384f305c2 0x31c42e9830c806f 0x2cc3038425074e) (w 0x1b2c08b841f157e 0x1d7427983e70cea 0x1564012860f05c2 0xabc01b861f0c46))) (q (q (w 0x17d44ac85f6806f 0x5bc15d8b1882c3 0x1bcc001416f8176 0x70e201845e8373) (w 0x7a618a87f7061d 0x9740f9c0a50c59 0x6fc54f41f98c96 0x9436542038012)) (q (w 0x91601780ac8423 0x10cc514839d1875 0x107c3118a970ba6 0x265c167426d822a) (w 0x101c18e82cb03ea 0x4462e2811107aa 0x63a0d5c1ab0005 0x4f4001418f96ce)))) (q (q (q (w 0x19643d9846c8503 0x19cc55583ee8507 0x169c12742b1913a 0x14542be42bb8b26) (w 0x98417683c8857b 0x224a054c0a917c6 0x114c5cc42c3909e 0xd8c50a42cd88b2)) (q (w 0x161c402860505c7 0xbee19c850e85df 0xc160878bbd0ea9 0xc361fa83511451) (w 0x301c13781650085 0x1cba18fc2790476 0xcd620483238822 0x4140da807102f1))) (q (q (w 0xcfe15f845b1076 0x1ee21a8c0771801 0x9e43dd43558476 0x64a1aac23b06aa) (w 0xafc58a86c9067e 0x8ec1aa86ef0d9a 0x43c08585bb0212 0xfbc02187f8867f)) (q (w 0xd9605c819286ab 0x4d445485930d35 0x59417a83ef0c42 0xc7c603826f09ce) (w 0xafc2dd823b04f2 0x1e7c4508008863f 0xdfe22786210fda 0xe1600483e71051))))) (q (q (q (q (w 0x164c1c2855306a9 0x1c22788a915b6 0x81c079805886ab 0x51c1f781dd00fe) (w 0x1c1298141002e 0x2afc184837683bb 0x226c02c80df1712 0x774021807f040e)) (q (w 0x1c22785930c16 0x35c01282f280b3 0x3b430185230006 0xfbc02180690282) (w 0xd5400380590e02 0x424227837f066e 0x1fe1f38afc80b3 0xe7c1a180570041))) (q (q (w 0x3b4123806b00fe 0x164004827f00d6 0xcdc18f823b04ce 0x2d4057830106fe) (w 0xd9422785bb0172 0xafc084810f067e 0x52c079821080af 0x2c7c0fe85930206)) (q (w 0x9bc47f8ab10b66 0x2bc18f830100ae 0x113c15f80b9016a 0xcfc1b285bb0476) (w 0x15e084810b021e 0xc02cc0250725 0x1415f80b90762 0x43c0c9407f80ae)))) (q (q (q (w 0x9fc2c984668297 0x1a40a080ed04a6 0x46c02180cb05ea 0x113c09380c70202) (w 0xafc14d852d162a 0x424063c5bb0476 0xbca080c05700fe 0x164c012843d08b6)) (q (w 0x21c40a0842104a6 0x1945cc87af0d7e 0x43c366876308ba 0x49c1f780430216) (w 0xa6c2968b150362 0x42411d8101057e 0x1fc3448003000a 0x30cc108407f80ae))) (q (q (w 0x1ad408580170036 0x42405a80af004a 0x4062128790815f 0x2ba093c1091222) (w 0xa74021812711aa 0x1be43e98317187a 0x1fc2ac85910a4e 0x941d440af8b82)) (q (w 0x15c407980e2824f 0x29a43ae40e380be 0x38c14e80431186 0x30f447085c504ea) (w 0x149c12a805f0eae 0x38e376823b0b66 0x10c435a8035188d 0x1664470804300ca))))))))) (q (q (q (q (q (q (q (q (w 0x38c1d4827504e6 0xd611d80250dda 0x110c24785270c49 0xe8c1b3838907ce) (w 0x84401a8399073e 0x42c05781090ab2 0x4b44ea403580fe 0x165c3a7855b0006)) (q (w 0x10c12a89311606 0x9d42cc814d11c2 0x11242e38c250e4a 0x8ec05780350172) (w 0x2be08786cc806b 0x1d941138cc10ed1 0x1db435f83711236 0x238412a8065021e))) (q (q (w 0x30943928275029a 0x8ec2e080b90b8e 0x42c057807f0212 0xd601a814b006a) (w 0xe641cf838901c9 0x1dc02f8a350dce 0x39618c843681c7 0x52e282808313b5)) (q (w 0x2e458c83510209 0x107c28c81d283bb 0x1b5422481dc848f 0x21d20eec0250eba) (w 0x140a185a309d6 0x6d412387050fa2 0x107c01a82790212 0x28a428e8bf2848f)))) (q (q (q (w 0x14ac2128443004a 0x8442ac834f0846 0xabc27988e1083e 0x238414d86e9016a) (w 0xa6c0ee80590476 0x16647080030476 0x180c073801b0f51 0x107c15784f30d82)) (q (w 0x11240b7811a8037 0x8ec00d80b500b2 0xb542248b028037 0x246388013001e) (w 0x10cc2d285d30a2e 0x91c00d86db03a6 0xd413c807f0212 0x1bb200dc41f0216))) (q (q (w 0x27401280150e56 0x6c0088007001a 0xcbc191401b8216 0xce41174059904e) (w 0x2ecc5e283c483a7 0x1c0c02c81d30e5e 0x2c0a02cc3c30e0e 0xd7400481d385aa)) (q (w 0x1cbc14e85f083bb 0x1074190806b01da 0x20ea117c7910666 0x105c067820101de) (w 0x2b3a077c4490172 0x806155804311c2 0x91e4708acf0235 0x11ec27b84e90aed))))) (q (q (q (q (w 0x2c0c1ef882705fa 0x3b42cb85230806 0x91c0a080690c06 0x77419383970402) (w 0xf0c224822f01de 0x14a42e080b90b8e 0xbfc29e41418f7e 0x2eca0eec44900fa)) (q (w 0x10741ce86b305b6 0x2d9c1dd82018e5e 0x112458183ab0766 0x802117c5c50786) (w 0x3fc067800f0666 0x46c0ee822f0076 0x1efc294814102de 0x11242e380b90476))) (q (q (w 0x9fc438403b8786 0x26c504807100aa 0xe8c11382ab110e 0x156224883b00ca) (w 0x16402a803b0dad 0x42c03f810f0036 0xd413c80030212 0x42402c80550db2)) (q (w 0xd413c800300fe 0xee00d810f0216 0x3f202ac0cb01cd 0x21c4180812700e2) (w 0xd3c007405980aa 0x19c18080b5816a 0x21c402c80cf01da 0x227c470405580aa)))) (q (q (q (w 0x9a42d7405580aa 0x112c07e801305ae 0x36c033800f1842 0x1b9c071844d0886) (w 0x238411080ab00ee 0x8ec12482ab0086 0x99407f40598746 0x2cb416a40ab8206)) (q (w 0x238406580cd016a 0x1e429e88870156 0x1e44294842518e2 0x107461e85590f7e) (w 0xe8c02c8055082e 0xec08480350036 0xec085821100fe 0x1dfa01dc03b18d6))) (q (q (w 0x1e2c3c4877708fe 0x2ac03880ee80ab 0x166067844316a6 0xd9c0f6839f09a1) (w 0x16604e838900b2 0x100c41384a301ad 0x2d600188450c32 0x62c05a874900a9)) (q (w 0x2c0c17682fd0006 0x11430185970a46 0x24c41d820903aa 0x37c06e83e7012e) (w 0x9c1cc80ab0926 0x42402c844d00f2 0x1fc312809d04f2 0x9e01a801b0076)))))) (q (q (q (q (q (w 0x15636880050d9d 0x2c145a784c10946 0x124202cc97912de 0x314c02c83790202) (w 0x1894084838906da 0x9e4001801b0dae 0x1fc36c803b0daa 0x16601a810b004e)) (q (w 0x12442018477104d 0x15204bc10906f2 0x2c145a7852b09f2 0x1b5c02c844d012e) (w 0x189401386d50db2 0xc03f801b0076 0x6e085803504f2 0x1d9400289710ec5))) (q (q (w 0x1da4001852b0abe 0x170c302402784f2 0xee27982af0bea 0x9c01d87bf0ed5) (w 0x1fc3b6862909ee 0x9e01a810f0036 0xc061888b0c05 0x1dac279803b855e)) (q (w 0x1d9400287630066 0x1da410a80271212 0x1fc3b682790006 0x9e08780350036) (w 0x19c43882eb0141 0x20ea019c2af0842 0xcc1668b99122e 0x1daa019c6ef1032)))) (q (q (q (w 0x943aa80330f22 0x9c08580af0212 0x6c03f876d093e 0xec3b54055821e) (w 0x1543b185230f22 0x6c03f876d04f2 0x18e201dc10f006a 0x4cc3b280559422)) (q (w 0x1dac019849f000a 0x26e451186370c96 0x82c10787910326 0x9e400181090076) (w 0x1fc3b6810b015e 0x9c08780350036 0x2e6421085388067 0x6d403282271412))) (q (q (w 0x1bbc0c988191076 0xe840678b98806b 0x13dc0f289990f2a 0x282415585c5104e) (w 0xee084822700ca 0x1c400783a1110d 0x21c407486bf019e 0x89c504803b0806)) (q (w 0x171c41d82ab00ca 0xd43b586270dde 0x2bc0138033084a 0x1fc3b681090216) (w 0x6c0c9810f0036 0x2bb4186401b821e 0x1ed430e85db0f82 0x31ac27985bb099a))))) (q (q (q (q (w 0x99c26e40278bba 0x11142a182fd07ca 0x188c00f40338b82 0xd62e88968803f) (w 0x2f3a01dca470625 0x31f40878aa509ee 0x11842ae84f3055e 0x17aa02cc025071a)) (q (w 0x13c42a8b3d0062 0xb8429f8b6b0006 0x19e453c82db1096 0x1a1439d86510cae) (w 0x15b4298852b13ce 0x102c012838d195a 0x7c42754031880a 0x12ec258813d028e))) (q (q (w 0x16942d182db1096 0xc203fc4f30bf6 0x1cd42ae807f09ee 0x2032018c403004a) (w 0x24d402480c314de 0xabc02c85c70062 0x100c2058405149e 0x1cd423083e91256)) (q (w 0x10643434031804a 0x148c43d40498842 0x203202cc2d305d2 0xbdc0d0807f9766) (w 0xccc4b7831106b2 0xc35e804f05d2 0xbd402c84e509be 0x16617582d305b6)))) (q (q (q (w 0x218c055c29d04a5 0x4a40558b42816b 0x32e4f486a28187 0x322a066c5fd0d49) (w 0x32a06dc5b908b6 0x2e41d440cb8022 0x2be08580ae81bb 0x1ba06fc5b901c1)) (q (w 0x16e424a406f8c42 0x38e198834881c3 0x4fa077c5b102e1 0x16e423140fd8c42) (w 0x46e29185b48207 0xf8a094c61f087d 0x4419d413d8b22 0x2c60f580b0827f))) (q (q (w 0xb920a0c455066d 0x44c3c2416f8226 0x1f603e855482e3 0xa0eac4991909) (w 0x89400141dd8446 0x4de09b800283db 0xa09ac1350005 0x138400141f189ca)) (q (w 0x88627180028403 0xa111c2290005 0x874001421f843e 0x67e0cf8002843b) (w 0xa0c8c1910005 0x144001405380a6 0x4ee09d800280a3 0xa112c2790005))))))) (q (q (q (q (q (q (w 0x594001419b8336 0x59e0b3800282cb 0xa0b6c16d0005 0x4e4001416b82d6) (w 0x6560ca80028273 0xa0b4c1690005 0x6a400141a38346 0xe0d280028353)) (q (w 0x5e20bbc17d02ed 0x5f413e417982fa 0x5f60be84ea834b 0x8fa113c55d08ad) (w 0x1af424c8ad3077a 0x26e421283e50b7a 0x26fc33880a3014a 0xb3c165886d135a))) (q (q (w 0x31c416b82d5021e 0x32c1908327065a 0x33401282770d42 0xc9c1968c7105ea) (w 0x33635180cb0642 0x28c1f2859b0db5 0xbd422482d705aa 0xcb463880cd0d7e)) (q (w 0x1a8c0658321064e 0xb3c65f82ca8453 0x42c1f98014845f 0x1afc2248229045e) (w 0xcb463882f5019a 0x1a8c0658321064e 0xcb40e98c70819b 0x32c16b8321064e)))) (q (q (q (w 0x26420e9c0cd0d76 0x17042d781d3084a 0xc84193832d18e2 0x1c8c35284f30476) (w 0xb5c16c80cd0d76 0x1e02066c6a30196 0x1af40f884b9025a 0xbd428884b11822)) (q (w 0x1a8c27982d900b2 0x212458140cd819a 0x37635d85c101ba 0x9416b82d5019a) (w 0xc84193832d18e2 0x40406c40cb8196 0x1af406580db0d4a 0x3344d186ba819b))) (q (q (w 0x1a92066c2d705aa 0x12440818403104e 0x45c27b85730a2a 0x4b400a84b90746) (w 0x22543c084490426 0x16416c852307d2 0x1af40ab80cb019a 0x1aec17a81f109be)) (q (w 0x116c08086a4819b 0xb5c16a80cd1606 0x148c25b40cd8196 0x16416c8781025a) (w 0xf0c16b82d501ba 0xb7c58140db819a 0x1a9429481ff02ee 0x2f642de84d909a6))))) (q (q (q (q (w 0xb5406582f505b2 0x1af206ec0cd05ae 0x12da06dc0dd01b6 0x36c06ec5230502) (w 0x336066805905b2 0x47432882770261 0x272c5a1831d08ea 0x5da06dc49f1766)) (q (w 0x7c406e410183f6 0xc6c16a84d2823b 0x1a9416c82f50a82 0x16dc0e9c2f50442) (w 0x4c455c86a083f7 0x18e43278a23023a 0x96c14f82a10b16 0x16417a82cf0596))) (q (q (w 0x31405280cb05b2 0x8a654d86a083ff 0x137426a82ed09be 0x91e16c82f50b7a) (w 0x55c260811d0451 0x1efc29482470d7a 0x32c16c805905ea 0x8fa114c1ff029a)) (q (w 0x57408e86a105c2 0xb6402c82f502ae 0x61416a423f83fe 0x8fc35e854109ba) (w 0xbd411486a50b72 0x6160ff814d05b2 0xb5c09280ab0595 0x170422483e50b2e)))) (q (q (q (w 0x2ae0c286bb0476 0x1a84112812b1089 0xbb416a8a9b184a 0x170406280a30156) (w 0x2ae06581850d76 0xb3c0c2c9970799 0x171451081af03ff 0x2f1417886808453)) (q (w 0x29c43d8865f14e6 0x14a455e898f0932 0x74c2be84030d7a 0x17fc2dc862113ca) (w 0x45c04d81e30d42 0x5411183a3008a 0x47406585df0096 0x16416c80ab009e))) (q (q (w 0x8a4352423f85ea 0x12c0658a41047e 0x2ac027811d0d42 0x2ae17a805905b2) (w 0x98411b81ef05dd 0x8c405e879d04ba 0x24820f7c5c50f7e 0x74c506817701c6)) (q (w 0x27942dc86bd0a82 0x1e7c562810b002a 0x1aec0f786a50c42 0xbd452080cb0036) (w 0x8aa114c0ab0892 0x1a540e4813316ae 0x13c0d287811796 0x2f6c37589328457)))))) (q (q (q (q (q (w 0x272c24c883f0a52 0x88c350845f05c2 0x263c114822b023a 0x16e431089e50806) (w 0xe8c22481ef0d4a 0x6c08586bb002a 0xb6402c82f51482 0x1a8200ac0ab0196)) (q (w 0x16417a811d0d56 0x5435f80cb05b2 0x148c18b80cc8157 0x2ae1e180ab04ee) (w 0x30a0f7c0150d7e 0x148c06681250256 0xf0c0f7822504ee 0x30e00a86bf0196))) (q (q (w 0x7545ee40cd834a 0x103c2de81d2824b 0x1a8408781250d7a 0x16417a80cd023a) (w 0x30c35d840d05b2 0x2ac06580150d7e 0x1a9202cc0150d7e 0x16418040ab83f6)) (q (w 0x23604686ce8187 0x88c065c1191225 0x2d8c57c40cd80be 0x26a095c39908e6) (w 0x18603081dd00a6 0x74e2d385931001 0x756160854f0485 0x2e0c07a82ab0759)))) (q (q (q (w 0x1c041f740f181e2 0x71207ac2550e4e 0x5e20f7c1ed043e 0x25143b441fb80e2) (w 0x6ae11181aa843f 0x8a63fa89f5023d 0x3660ab8be901b1 0x6a2115c1b70055)) (q (w 0x2d820d4c16b0442 0x8fe110854102d6 0x2952121cb5b1445 0x68a124c29f0542) (w 0x6aa0d1c26f03ae 0x17140e641ab80a6 0x64c37785fc839b 0xd141c741d78ed6))) (q (q (w 0x145c01a85f30552 0x25da01ac4f30ba2 0x2f6c5594265860e 0x99e24c8c6d0fd2) (w 0x5ce0b983030379 0xf2a0decc6d0ee9 0x2172134c22102ce 0x4c00a427582ae)) (q (w 0x106c20a8009001e 0x2b9c4e188bc84f3 0xa3c2d181ef0962 0x177c0d087cd152e) (w 0x9f60f885b10a22 0xa3e28880050dbd 0x7c428a81ed0b01 0x12c0858c608537))))) (q (q (q (q (w 0xe8c57c86d70766 0xb361cb8379073a 0x8cc4b781490629 0x207c51781d104ce) (w 0x5263ba86190876 0xb4e0f882810969 0x13fa16ac591123d 0xb5e2a082b31062)) (q (w 0x151c2bf82bd1619 0x1e8c5b942bd872e 0xbb429480a305b3 0x55c4dd827504c2) (w 0x2406142df888e 0x15f2004c013001e 0xd4a007c39d0a36 0x1dc0fd401387f2))) (q (q (w 0x2640ed809083f7 0x14a45a5856b0412 0x147c09c84b28123 0x4d42ad41398b62) (w 0x1cdc018873e83b7 0x116c15f88988063 0xfc13242e58b76 0x2c7c1ee85ad06de)) (q (w 0x16ec22d82bf07be 0x5a405d872485df 0xab40ed40bb844a 0x93a0b4c4f3044a) (w 0x133413781650552 0x89411d84f302d2 0x27431580310b76 0x5a40dc816083b7)))) (q (q (q (w 0x20b43ae41618af2 0x902137c025081a 0x76c120c45b057e 0x13cc0b042ad8062) (w 0x586112809d0ba2 0x64a17fc2250ca9 0xab461e801b04de 0x76e0ed803102c2)) (q (w 0x159c27b89eb18f9 0xfb420187b306c6 0x9432c8aa508e2 0x7745c1426f871a) (w 0x24425d86108603 0x13dc31582810226 0x9bc3ba86d7008a 0xb8410c83130ace))) (q (q (w 0xd7c1b187e505b6 0x1ecc1ab8a6f09ea 0x941f485ff0b72 0x2a941f684250cb2) (w 0x9ba048c38d08e2 0x17fc0488c3d09e6 0x226424d8b828123 0x116c2dc809d07ba)) (q (w 0x8d409d82528433 0x28c05b825d0186 0xc0410c43078b8e 0x242180c3071132) (w 0xefc4d34091821e 0xc260878b6d0daa 0x10b402f81990125 0x2dc06280c3008a)))))))) (q (q (q (q (q (q (w 0x186c44c8b4b0146 0xabc2dc84f30ba2 0x666089845b0b8e 0xc1c0ee849b07b9) (w 0xc2408981991706 0x13cc08782af08b6 0x27404887870eba 0x24601281db07d2)) (q (w 0x154c1b98043060d 0x16e404e86110ff6 0x2f94170895a8333 0x229432c8abd06b6) (w 0x43c3578879143a 0x76c048840d076e 0x82408982188123 0x19d416783070d9a))) (q (q (w 0x1da42e884f3055e 0x2bc454783da8433 0x16e430a86170b4a 0x74c57880588613) (w 0x4f41848b830332 0x171c10c80598c56 0x943aa809d08b6 0x13cc1578300827b)) (q (w 0x4242dc809d0ba2 0x116c2e3805908b6 0x943aa813d015e 0x2740ed83e90122) (w 0x2464a9826680b3 0x4f630e81f11081 0x220ccc2e10121 0xb4a0d8c3750362)))) (q (q (q (w 0x220edc4f705b6 0x26cc0708219806a 0x177c0d0861d0b72 0x19640cc860e8603) (w 0xc043ac810f027a 0xfa402c855d0bbe 0x1bd4177413d804a 0x6662dc80b908b6)) (q (w 0x1ce2184c2ff0e81 0x2f145d9832f03b6 0xd6c19580250f66 0xbfc206847108da) (w 0x76e184810f0bfe 0x29ec16d849701b9 0x654103430d94de 0xac45c1854900ee))) (q (q (w 0x88c08987d7038a 0x2e5c16d811b054a 0x279c2388be506f2 0x7c41408523061a) (w 0x196443c86af0342 0x1dd430c8090832b 0x1df40878659032a 0x81414140918aba)) (q (w 0xcac012855d0d5e 0x11c4236835b157a 0x15bc4c94195881a 0x1f5c2d181031706) (w 0x7c422d80dd05a6 0x2440878194840b 0x1d5a048c5ff03b6 0xa0c14e81b9178a))))) (q (q (q (q (w 0x6541ad82cb191a 0x43c50e88a5081a 0x9409e8091187a 0x30a048c0590bfe) (w 0x2410183a11976 0xa04102801d1412 0x1d5209ec22303e2 0x12ca0cac02505fe)) (q (w 0x2f6c5cc84970a26 0x250c18541db86ae 0x10444c78abd016a 0xb6c5d986af063a) (w 0x2bc09f813c816b 0xb6c0ed80b50212 0x7c41408523040a 0x65439b845b0dde))) (q (q (w 0x267a05ac0250eaa 0x12646368ab917b6 0x1d8c17089cb178a 0x384180876b016a) (w 0x1d94012875507d2 0x30f202cc0590122 0x1df2048cc8d0e2e 0xda424840b58dd2)) (q (w 0x187c4608b09083e 0x58437140e1888e 0xc2409ec4610c3e 0x187c2e8863c82c3) (w 0x28d405b8014832b 0x45c03b821d020a 0x18465d801483b7 0x76c1f7806503ba)))) (q (q (q (w 0x2742e381410c8a 0x50608b85b9088e 0x2084095827b06cd 0x148c290830707ba) (w 0x79427b8c6d0eea 0x4d415580650936 0xb2410481411706 0x5840ca86d7022e)) (q (w 0x16e4223809d0ffa 0x4ac0ca87868257 0x2ae4096824a8257 0x6e43ba81618932) (w 0x4f609e8741044a 0x13dc636812917f5 0x174427987c70bea 0x16e404e84610c3e))) (q (q (w 0x2dcc2d682528253 0xc1c5c181dd0936 0x80e08c809d0282 0x79429184f70379) (w 0x4d403281dd0406 0x19d436b81411706 0x4f4094829d013a 0x1e1a09ec12b053a)) (q (w 0x4ac14e813d0252 0x65461e4129816a 0x4a602c81290257 0x264033807506cd) (w 0xe641b340759976 0x2dca09ec075073e 0x226408285a5116e 0x7120a0c5b9088e)))))) (q (q (q (w 0x32ec04c806500e6 0xca406f80130906 0x16e404e8051027a 0x5bc02980f28027) (w 0x111c05b801500e7 0x11e447740df8b8e 0x77424d888502e2 0x5045c182c101ee)) (q (w 0x100408c816f01be 0x3ce17f8447013a 0x191a0cac0b70281 0x8dc14480c90002) (w 0xea000cbd50b92 0xdf45ab865d05e2 0x6f606f81408077 0x4540a080a30f2d))) (w 0xaac2e742038da2 0xa0429182031706 0x1baa101c09d0d9e 0x645f80010ac2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,37783101291021570996101169),(1,8560081975006121230376),(2,15504023735),(4,14631420108),(5,101163459289189),(7,77380144857960215316136109),(9,347127895764742127053017618227027560685608),(10,1013428123457339524),(13,1499169),(14,1613965),(15,1139543211977056444),(18,87),(19,77078356138419077479063638),(21,572025879669817404),(22,77380587521269539922215072),(24,131956429209654),(25,4888632711090813229307391123071159),(26,77380661434359820882387106),(27,139103523578070),(29,34155954789208718443946028),(30,125354057506916),(31,9076694405056833142919),(32,53332488609860),(33,12685000866),(35,26391030824967),(36,1139532215585521718),(38,1108011409998159889),(40,79723788034088),(41,79723788017704),(42,222658017173540),(43,140203169079329),(44,140203169415208),(45,120957017399313),(46,1010196855121254346185310306348),(48,7674624745369370665000),(49,9335178530961013309619),(55,9408924968811891384480),(57,631417430303981297979165286440),(58,594277112988789785409853915271),(61,76473450434700800018735264),(62,5152326320067807220812740979589255),(63,562992839475625990),(64,9335065932723589333078),(65,68727664648261),(66,170159794721466093031965139574141462544444),(68,3800484166938472521745),(69,140202833830103),(70,125354191388688),(71,3726616144544455491624),(72,1148541614399914038),(74,7674638247921714266245),(75,633893310382394418246206496801),(78,1966243),(80,76473450412173454421926028),(83,132506655170733),(84,9408924972660919296055),(85,8523053361275547402280),(86,47282624061446),(87,15033565217),(88,69825900978223),(89,76473561092628545931092036),(90,126458937704550),(93,118209782013992),(97,9798992004),(99,9408879932813134266518),(101,8892344050210917417096),(102,8892344033167883149352),(104,314474553079800139290256031788),(105,1026944424930844772),(106,247726020139253783),(107,1026944424930476065),(108,7969961783588311982121),(109,4612140935321838272580),(110,1044961022799544360),(111,77077323003628769646878760),(112,77078356133924276428005536),(113,1013431426019287174),(114,12913153249393488019533),(117,122610311987340),(119,1139543212379906269),(120,1148522919212802181),(121,631421964071236519973114789928),(122,77078097730863163929542789),(124,137454054760658),(125,572013781216280623),(126,77077913344504263832076450),(128,860287595594170409),(129,9445881516149850865826),(131,69827377815599),(134,2535578529251983314783560406589472),(136,572025878662987793),(141,1044961020786180260),(142,1085493419445878824),(143,69826572509254),(144,16107880560),(145,1148557009375518910),(146,563006585048891424),(147,117660026331268),(148,1148549861810864168),(149,140202833789052),(152,160531650773029),(153,160535408902181),(154,11611185192),(155,95118829854760),(156,9335097462319832473640),(157,11074052136),(158,594279228977908992485100683399),(159,1148539961508782225),(160,631421964071236519981839810710),(161,15369347237),(162,3542202753600629358598),(163,15369281669),(164,9298185902041892446300),(165,563017030543646797),(168,1135037413527888044),(175,55530639360008),(176,103366441885797),(177,69826572550191),(178,100617059360808),(179,127005338427432),(180,139100503253032),(181,127005875298344),(182,127004801294376),(183,1148539961643057297),(184,1148538862936801425),(185,631425288654088890371775152263),(186,1031427681109983345),(187,819750800901324841),(188,1035923583015108649),(189,3691298849),(190,131957033582633),(194,314473646348316744244521140240),(198,31133455849312945391190022),(199,2535603291679657103142894889713708),(200,101716705206312),(201,15034138720),(202,631421964071236519981839810695),(203,69827377856572),(204,9408875428665966125239),(205,128105521127464),(206,8389533741),(207,128105521225768),(208,1335420),(209,40878466857411162469216502701664518184),(210,12416630825),(211,572010485365964806),(212,72846303856306410151280680),(213,72846340749784110129520680),(214,261239018044620832),(215,68727664844845),(216,9408807863674694008982),(217,368672),(219,69827377897532),(220,125906699345960),(221,61026586722351),(222,42374010713469497931294571426907037736),(223,1031444175261311109),(224,6375989316),(225,42540468488705584999568908849211900029),(226,102266259734690),(230,38388006922703148427984940),(231,572025879736918056),(233,16845742213),(234,9408920468511067455663),(235,1148550411164024928),(237,4564091871186506059831314331344936),(238,97318390079528),(241,138554371768461),(244,27448180804),(246,132503030833192),(247,1085469776657268776),(248,132506789388328),(249,26105798679),(250,224858516987950),(251,2576143351179480430227712962314284),(252,19663347762),(253,1035919733248090153),(255,314473646348316741495473569808),(256,128108608659496),(257,23295358747482255399367670194436706911386473865232),(264,14362476560),(267,609138438938087785239549386760),(268,633902378470275652669387948194),(270,97318524297256),(271,8855446014477700767776),(272,132506789404712),(273,132503030603816),(274,12416639016),(275,1099004210743418897),(276,7969961796234306789479),(277,69827377807420),(278,9298172444576438665340),(279,3691249686),(280,8389607469),(281,6778658893),(284,571990141984759834),(285,1499315),(286,1532083),(287,77077913371508819165888552),(288,1153061708447277239),(289,1819484489316114470),(290,47283765166103),(291,589329282098771385193415606280),(292,562983492217282599),(293,12617973924),(294,1098981675520901284),(295,134153036562610),(296,134152768077988),(297,134153036513444),(298,12349448325),(305,1085495068914892973),(306,69521499769103528026620038),(307,37480832942652308352237636),(308,9076883578784056729640),(309,9076838533990616522902),(310,9335137994716412035158),(311,626471413208844942452546347040),(314,60480052191273),(315,125350835830825),(316,1139534415615680718),(318,77380587593330983593279528),(319,123709890871429),(320,15369281576),(323,74357129228998971589320742),(326,37782252641724884092043308),(327,9335137999664617136343),(328,9408879927867479441540),(330,30239522889750),(331,2400265),(332,3542202753600629358668),(333,9445818459157528158248),(337,846777891794157636),(338,16376094884),(339,16980091067),(340,139100905914530),(341,1548461),(342,9408920464662171402280),(343,2072765),(345,77077913376038260135559344),(346,8855464055819211931748),(347,9408924968812025708689),(349,16845865144),(350,5192928280801130319949736476778537),(353,9445818464106941358112),(355,6510313552),(358,623996137630082033747786080380),(362,1153061708783010014),(363,5192928283823850728894325843427490),(364,633902377916778744420364763286),(367,77380661308241979623530537),(369,33854018585813373099032620),(370,631424986754742956026634698902),(371,15302492357),(372,13691822212),(373,15302434948),(375,631424986385781053506582929558),(377,117654522871849),(378,131951194325124),(380,72846562326921515114274992),(381,37480722248666069948809260),(386,77380661420831425920942113),(387,9002979485254372745256),(398,224306412503116),(402,68727060881509),(405,68725986926624),(407,8389492827),(410,572025878596001878),(414,13429734148748914237484),(416,4612194985112557174821),(435,131956026753228),(437,7637744768020833730696),(441,1076479072627450006),(442,9408807865323961450646),(448,1837530776884428881),(452,131956496638158),(457,125358687567913),(475,8389533793),(476,8523587675),(483,508960088770666528),(485,74357830281905344559308966),(492,77379554490089513793355921),(494,999917878962077846),(496,77682560721752317327098006),(503,140199410892962),(509,37781809897339221321302060),(531,1148555359436914863),(537,9335137992517053178016),(541,6778748964),(542,77078319285472674971369662),(544,1148550411231912081),(559,42540468488705584999568901700238418012),(562,69827176570927),(564,7584202797),(570,68726255231012),(581,1148550411634614491),(621,563017031214538760),(632,74357719596934553157288071),(633,2072821),(641,8389533773),(647,37480722248663321169739820),(657,2007269),(658,1135039063399170220),(659,16980050103),(680,140754468946140),(684,17047404670),(685,1098981675520942244),(698,463902651147763756),(729,125906430869637),(739,1761427),(743,1098981674177716257),(749,9408979020803646873762),(757,1315106069525348360),(759,141304224768184),(764,1153060608667254972),(766,1148557009375387810),(775,15302574180),(777,77380661402831873436524706),(779,1153061708313116862),(780,138553766936645),(791,224853819129864),(792,1153060607593250980),(794,1148539963320828054),(795,213858904293420),(796,3317766),(797,3350534),(801,3186971),(802,9298172442926566744188),(804,3350811),(806,3252517),(808,3350821),(809,76774980719650129333895310),(812,6510190624),(813,405366852517552160),(814,217707194990636),(815,222105241501740),(816,224854020571180),(817,1085494519158989007),(818,33851730937318615227170825),(820,140204713058533),(821,213861052039244),(824,558479892791279660),(826,925713),(829,3285319),(830,139104396026081),(832,222657145061452),(834,217709342736460),(837,3318111),(838,17181941979),(841,4575224926977527496780),(853,101163459190881),(855,27447975968),(864,139103321718924),(866,9334872225705964109878),(879,72846562344937014544752822),(882,62129655373872),(888,1112515566226948150),(892,16577429688),(893,7583686688),(895,69827377619015),(900,1148557009375518882),(912,15436791910),(915,16845832356),(919,4686035997458246058060),(920,69827377618952),(926,1148557008301646014),(930,1080990362929848399),(931,77380144830940816575168676),(932,139653278580805),(934,180241),(941,393239),(947,6494042131851214160008),(952,9408947497255791378619),(956,6376087620),(960,56628540153892),(967,76776087785532471915626588),(968,8523849822),(969,1148557008704381135),(972,68726725247044),(973,8523595859),(975,1153054010859307213),(976,69827176570983),(977,1153061708313116883),(981,9408839395470833500310),(985,4649007398023202455628),(987,1153061708313092311),(990,69827377872990),(991,8523849838),(994,4686036006255144132649),(996,1040432125746790441),(998,9445872508951536042172),(999,3320765255823988736044),(1002,9408695262688423854230),(1004,105015844151461),(1005,1153060607593439420),(1007,1153060609002676412),(1008,1148548762098712766),(1009,70126147029229946415054908),(1011,1148522920622260386),(1012,56631627382820),(1014,1148550411231813822),(1016,1139534415481462938),(1017,4575224926977527521358),(1018,69826572509278),(1022,7583793169),(1023,74357940935341591244529842),(1025,33854018585810625662386222),(1027,69825297047590),(1028,13355491369),(1029,633902378470275654318923940002),(1031,1099004215777706157),(1036,16980336855),(1037,9335097462319832735908),(1040,1148538315932745878),(1043,69827377856604),(1045,8855464076159572877366),(1048,9445818464106941382829),(1050,1148553160883396798),(1055,6778749010),(1057,130300517498972),(1061,125356539945014),(1065,6241755206),(1071,67627213692996),(1073,68725651308604),(1079,8707709976289488437393),(1080,990895282853126277),(1084,3691249671),(1086,8560320664683437228073),(1087,4612118416224659619918),(1090,7674638263316085088398),(1091,8892267487368991350926),(1095,113260906021007),(1096,4026867729),(1097,9445818464106941358256),(1098,3221561382),(1106,8389402704),(1109,9003042556540749717573),(1110,454916894853013536),(1115,15436669071),(1119,8389492795),(1126,62126970707985),(1128,5111771407403501709985384058093728),(1135,1148557009375502524),(1136,105015642783906),(1137,9076843046387410083975),(1144,8892371100950437871782),(1146,631425591254541697852643811367),(1149,459414446226857990),(1154,68722496970784),(1156,572019282331623472),(1158,131951059410985),(1162,990895283188793477),(1164,9335151509363249086587),(1170,77380661402821424854696098),(1172,1112516666678870180),(1173,7584096348),(1174,6493974569610130817105),(1181,77078356151939224693342370),(1182,91812442480676),(1184,463926292258414633),(1185,463902651147714599),(1186,62126433837088),(1187,4612104896077579534380),(1189,3691397153),(1193,6510305348),(1194,69825498669088),(1197,123315045791168742289932332),(1202,3221561380),(1203,33853944789819433645621292),(1207,5369266217),(1208,6778650665),(1209,9076807012641851195542),(1210,9371959419221404950654),(1211,1008928376751702166),(1213,62129789444141),(1214,26642669591),(1215,2751725590),(1216,563012082607079492),(1219,572024229395554336),(1220,794672),(1221,7584096297),(1222,563003834994483255),(1223,8389361723),(1230,184667377475059719),(1235,6510116881),(1237,9408979023553701355727),(1238,69822679752751),(1239,33853465129440271045066768),(1241,1148557009375387855),(1242,1153061709319749815),(1243,9408979020803647135934),(1244,8523595835),(1245,56629546901545),(1246,9298127387684947132540),(1251,628949711360505988119847649435),(1252,68725651152941),(1253,8389435469),(1255,1153061707440685272),(1256,968375087236694163),(1257,56631426277455),(1259,1135029716073300092),(1264,968378385771675814),(1266,1148550411231920273),(1267,224306882388046),(1269,1548320),(1273,563009333827764284),(1277,30239321489415),(1280,69827176439887),(1281,8523726907),(1288,56627600588807),(1289,33853944789827131569438764),(1290,33854018585804027250196524),(1293,9445818460806795624557),(1294,68725987065888),(1296,8389091360),(1297,222105241526313),(1303,6174761028),(1305,14160724036),(1313,277327586340361188502256353288),(1315,3252233),(1319,1135007168165814326),(1322,261239017910378535),(1330,77078319244940828349309135),(1335,53331616104480),(1337,68726255534157),(1340,12027736550504988786756),(1344,837764099563724943),(1350,1315106623106613288),(1352,9408979020801432281250),(1354,7584186385),(1356,68727060865084),(1357,6778568712),(1362,62128917299232),(1367,9003096605238333579428),(1373,7583858705),(1379,631425893670518143178331570230),(1384,9445881521099398504670),(1386,109408319627305),(1391,335889),(1392,9076798002144061571207),(1394,9076838537839242788999),(1399,9076798001593970188423),(1401,69827377897575),(1404,1135026966690889852),(1407,7584202769),(1409,999917328870719671),(1410,62129789599785),(1411,8892253978219376681096),(1412,1148557009174143191),(1414,128108541542441),(1415,77380661380308926557970608),(1416,1450081),(1417,9076798003793396162710),(1420,7932955736241568268438),(1421,1148557009375502556),(1427,572025879736737840),(1428,37782326469233576784724014),(1434,8523251547150365376678),(1436,68726725320796),(1437,261239018044620823),(1441,68725986852924),(1446,1144052852273717341),(1447,62129655382057),(1449,9445746397716005175456),(1450,33539064520742),(1451,56628540219439),(1459,68727664689229),(1464,9335178535360133865660),(1465,9408852905719624155286),(1466,9445818456959444689056),(1469,68727664771117),(1473,140200551743650),(1474,69826370789398),(1475,7583793193),(1476,1013429776952729733),(1479,459392453443903494),(1480,31888924573702),(1482,67102135271651103980306574),(1485,4685981958108659130390),(1487,130306893258912),(1492,7305658333200229924999),(1493,13503521126143398363185),(1495,49483258306566),(1496,56628540211241),(1497,8389353540),(1499,12684501033),(1504,1148550411634647206),(1505,9076870068535266394247),(1506,8389435483),(1509,463901001410486280),(1510,1130507972356915350),(1513,9445881521099398504638),(1514,8389353532),(1517,56631426146372),(1520,68726725271643),(1527,13429788191944442880044),(1533,1139536064882180192),(1534,68726725247027),(1543,1144032512986611838),(1544,9003096605238333579460),(1557,9408879910273146044582),(1559,3154452512),(1560,33551491892913852274630695),(1564,882795696649994373),(1566,16913186940),(1568,9224371956932157210771),(1574,8781650092566125076551),(1583,9003056068993060839629),(1584,74357129229057795259891720),(1585,131951059927073),(1590,7248601189),(1591,69826371182630),(1592,119861130412236),(1595,9408884439714182652111),(1600,1148550411634647175),(1606,14362787894),(1608,463926289976598566),(1612,69825901371471),(1613,74357129229057803918368918),(1616,10133889074),(1620,9445746397714998403232),(1624,103366643679372),(1632,69826572509222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c000803b07f5 0x6164820d033a 0x3dc00a8b891109 0x33c0a080131706) (w 0x171c0b780df054a 0x43b782810a46 0xb24104820d0406 0x2a6408a819d0596)) (q (w 0x3cc223809d0ffa 0x1d3406f86d48077 0x45404e81410146 0x105c5c4806081bf) (w 0x19400980ed002a 0xaac08582090daa 0x2e0c15c82cb0592 0xec08a85c701be))) (q (q (w 0xc94367403b813a 0x37e36386d10372 0x3ce08a809d0379 0x541c4839900c1) (w 0x4a07bc06501da 0x2e0c15c80f703ba 0x27408a85c701e6 0xa7433a80df0027)) (q (w 0x6e40b08772813b 0x2743bd873f044a 0x1bec0d6409d853a 0x2f44a1826081bf) (w 0x3de00986d081e7 0xa8414f80f301bd 0xa7433a80f70283 0x2d5c5c840f7813a)))) (q (q (q (w 0x1b520b0c879059e 0x1dec0b0810b0026 0xa8414f809d01ee 0x4a402c803b053a) (w 0x1f542d981268027 0xee112823b057e 0x1d5c01d80011919 0x6012875d064a)) (q (w 0xa740a081b91919 0x1c8419287570002 0x9409480130eba 0x202c4d582788003) (w 0x146413c85f88027 0x1fc201dc6211366 0x152400481c50526 0x2c244d9801f0076))) (q (q (w 0x1074004401f8e7a 0x6842fe87408077 0x279404486d6813b 0x1dd430c84030fd2) (w 0x1574166829b0292 0x40c0e385b9088e 0x17f43be86210342 0x22600080590342)) (q (w 0x2c3a07bc0790011 0xa043a38009072e 0x117a093c62103e2 0x70c03741298a8e) (w 0x22c00483970a8e 0x111c31081150f3e 0x40c0f681418b72 0x22402c80010c42))))) (q (q (q (q (w 0x1c00680148113 0x5602c80890022 0x31c2044c26d006d 0x273c2498417072e) (w 0x113c31081150f3e 0x402c801507ce 0x5613c880a8003 0x16e422386210025)) (q (w 0x16631582408027 0xcbc372828d0ad9 0x12cc2d582528293 0x5be27b81618a46) (w 0x44003800d0185 0x218c16d87e2800f 0x462288008801b 0xe920b7c29d02dd))) (q (q (w 0x26c1b581e5068e 0x6860ee806580ca 0x220d6c0ef1635 0x168c16b8c77073a) (w 0x122c310844715a2 0x2ac12a87e6837b 0x5ac4e880bb166a 0x1e620e1c23b044a)) (q (w 0x12cc25b84f705b6 0x80e24e82810a46 0x187401a87b70011 0x6ac36b42059366) (w 0x18644de89a70276 0x1d041128005047e 0x9420d5c2210ed6 0x148c13481c5047a)))) (q (q (q (w 0x1c24e80a70502 0xb1c1bd80da847f 0x293c101884b0e72 0x68c2ad40db8e6e) (w 0x135405585950276 0x8940b589d10176 0x8140d580db0476 0x17fc15685410442)) (q (w 0xf0c00085b7000e 0x68e087826e81b7 0x6841f741ab8ee6 0xa440ea813b00a6) (w 0xc720d0c2af0226 0x254c53786af0cb2 0x17fc0d582e1021e 0x90627982010357))) (q (q (w 0x2aec366845b0341 0x6863b4876305c2 0xf1a120c2010482 0x1dac3c38619021e) (w 0x712120c2010482 0x11441d9877103aa 0x4e463b881b06ce 0x16dc003849d0502)) (q (w 0x13cc0d5413989e6 0xfa412081390342 0x4e6003800101b6 0xb6c30c849d01b9) (w 0x101420587b30382 0x1e1c087892b154a 0xfa412081390ed6 0xf0c00080070bfe)))))) (q (q (q (q (q (w 0x21c167413981b6 0x43c1c1831d0c5e 0x80410140878716 0xb84020808e8343) (w 0xedc3b989cb107e 0x103400081a1081a 0x6d40b840418272 0x100c54a85250d9a)) (q (w 0x68406e84f7069a 0x80414085230966 0x177c0008007093a 0x6ae02087690272) (w 0xa84098858b03f1 0x2a6417084a50956 0x6ac3b181f989f2 0x36c02087690272))) (q (q (w 0x9a42d184268083 0x2c442bd40db8b6e 0xd6c3d9832f09ee 0x2294236832b06f2) (w 0x8842a085ff021e 0xbf40044139881a 0x146c07883dd1626 0x1a40e981e5087a)) (q (w 0xa44021813503da 0xfa422d80db07de 0x16dc0208541040a 0x1d72020c0070002) (w 0x9461e84f30346 0x1d72034c0410bfe 0x36e20680251256 0x8ec112816b1855)))) (q (q (q (w 0x10406d806881e3 0x30f2034c0410326 0x10400380db8e12 0x4e20d1c00100d2) (w 0x68c0008069004a 0x3c405487368273 0x1a411081390eaa 0x52020c0010082)) (q (w 0x96a034c4470c3e 0x76400180a9829a 0x8d403487410a4a 0x642eb83b30b5e) (w 0x31dc1a682e906ce 0xa0429184b3096e 0x16dc24e80050402 0x1a600380010082))) (q (q (w 0x187c27987930029 0x2ea200ac4470b6e 0xc0c0b68051016e 0x5b621383ee8273) (w 0x2a020d1c2550e4e 0x14c31a809300c2 0x4e4055807300be 0x464045813f0c8a)) (q (w 0x1e1c30c8abb0dae 0x5422385ff00d2 0x1a600380010082 0xd34174808b037d) (w 0x148c25984b718ee 0x10424e82010502 0x57c33540738002 0x11d4098864b052e))))) (q (q (q (q (w 0x2ce420889f30542 0x212c4158739065e 0x403985ff0386 0x2a2039c069000e) (w 0x641298003046a 0x14940ec81e105d2 0x148c25984b7069a 0x424e82010502)) (q (w 0xaec09a816c8127 0x4ec05540a98496 0x10c213872702e6 0x17fc2e380a90556) (w 0x169c0cd82528153 0x109c3f084d50b26 0xfbc5c1854f02ce 0x5c436741318b6e))) (q (q (w 0x263c06f413580b6 0x71c09a840301ae 0x76a06bc115036a 0x1ff405586cf1712) (w 0x4c4213829d02e6 0x171c06b83ef1706 0x2ae22385ff0116 0xa7c2c5894b01bd)) (q (w 0xb8454c89810542 0x18bc18e40ab8156 0xd9c025810b06ae 0x3b40b8806d0daa) (w 0xd5c047406d836a 0xb842018389107e 0x1b60368130811f 0x81c02580770da9)))) (q (q (q (w 0x1354176819f1536 0x153c0b387e109ba 0x1b415580431706 0x2f1408a808b011e) (w 0x16dc05587731396 0x24c22380a9088e 0x1c00a806900e6 0x24ea034c0410002)) (q (w 0x1c27987930102 0x1b602080250002 0x2e7a039c0f10001 0x14940d08403022a) (w 0x148c25984b7069a 0x424e82010502 0x206020806d187a 0x1d5c03981f91919))) (q (q (w 0x1b461e875d0102 0x862034c02500d2 0x8fa036c6211356 0x16dc5e081270322) (w 0x42407440738916 0xa4c14586210586 0x7bc0a88bd303c6 0x224c41882d70aee)) (q (w 0x1cc5328009073a 0x884245862100da 0x16dc00380690a82 0x24b2000c0410002) (w 0x1062b485670412 0x1a61f481990061 0x4145e681fb111d 0x1b605c82e506ea))))))) (q (q (q (q (q (q (w 0x992039cad507b9 0x16b401f861b06e6 0x16e43d583dd0b4a 0x1b615f806c807f) (w 0x1ca040c447022a 0x7f40bc40738146 0x1662ef8058811f 0x310441083030185)) (q (w 0x24e1b385d706ce 0xbba054c98b0001 0x13c5e587370172 0x8543b2800107d2) (w 0x2a605485d10002 0x85405489890ed5 0x85416740a98002 0xa4206bc0010157))) (q (q (w 0xfbc06fc25507d2 0x35c00d81a503aa 0x116c0548001000e 0xcba06bc3b70153) (w 0x1cda074cbb31156 0x245412940f180b2 0xbd41f48ae0824f 0x3c410a8bb08263)) (q (w 0x35c05480010eca 0x16602c80a881af 0x6940ea80df1249 0x16e400080070c56) (w 0x2a406b80590bbe 0x134425405988b6 0xaac407404d919a 0xbf416c40a98a46)))) (q (q (q (w 0x1d0206bc4470a9a 0x3d40df40df80da 0x582078c0c30236 0x2e0c442804303b2) (w 0x3c40ca80710582 0x1ce4096887d06f2 0x259404585c70d8e 0x1cec0d2804d064a)) (q (w 0x38406f85b9000e 0x85402c817d088e 0x164223806d0002 0x10c076404d8002) (w 0x6c4082806700ee 0x13c4123406d888e 0x1b45c1860d04aa 0x30a036c5c70b72))) (q (q (w 0x1de2e380b70346 0x11ec1c482fd07b9 0x2206fc44700da 0x37c06b838907b2) (w 0x148c11386c700ee 0x1ce40a6812d093a 0x854005889512ca 0x543a08447034a)) (q (w 0x1640458007009a 0x31a005c001009e 0x164026800b0172 0x13600d89448017) (w 0x35c1c483d90125 0x1c9c2134077888e 0x2edc12540938086 0x31e10a8965025a))))) (q (q (q (q (w 0x2c12b80d7834a 0x8f43ff400b8002 0x16408a800a81bf 0x1cfc3e480688017) (w 0x400587690786 0xfa4039897e80b3 0x16422d8769021e 0x4c2034c00b0002)) (q (w 0x50c12a824d0b5a 0x1dec0ea83ef0086 0x148c22d85c700d2 0x16412b81a504ee) (w 0x16e41e18001000e 0x1fa02cc00b0ed2 0x31454d815f005e 0xbe4e5804f05c2))) (q (q (w 0x5400287870ee6 0x4003801b0102 0x18e2034c00b00b2 0x90c0bd807393f6) (w 0x1dec03fc157112a 0x92412188948103 0x92a039c0730596 0x1b2049c4470126)) (q (w 0x2dcc03b85a908f6 0x4540618303016e 0x5c04d406d8b8e 0xa4200bc05f1712) (w 0x8240a6801700da 0x24c0968965030e 0x13c039810b0daa 0x1e1c08a808b034a)))) (q (q (q (w 0x1cfc0408007002a 0x2c000805900d2 0x944c587548017 0x2aa00ac00b0002) (w 0x401287350036 0x2e1c00040178016 0x1a6124889480b3 0x85400b812b00b2)) (q (w 0x4840058001002a 0xfa401f400b8016 0x2fc32585ea802b 0xe4047401783e6) (w 0x136150804c8073 0xbe202cc01b059d 0xd4008406d98be 0x16e430e89b71366))) (q (q (w 0x2d0c19e85ec8023 0x1742384035881a 0x9da02ec32b08da 0x10444b34073893e) (w 0x1cda03bc5e90bce 0x20616789890036 0x23e09681a50499 0x402049c9b50e71)) (q (w 0x98204dcbc11902 0x3865e581570182 0x295414a80c10311 0x2c0eb829f059e) (w 0x262404080010592 0xa844c481d68103 0x206040800b0592 0x3c600580590139)))))) (q (q (q (q (q (w 0x32342e88305059d 0x188401280f1187a 0x22078c0810016 0x18843f686150bae) (w 0x93207ac4470b72 0x176422f81a50fb2 0x184416a84030b4e 0x241cb854700de)) (q (w 0xa745ba80f50116 0xb3c16481090036 0x16e4000800b0c42 0x1be04080f1088e) (w 0x16603780591919 0xb542d3808f12c9 0x95c3be854115a2 0x7c31082df088e))) (q (q (w 0x402c82c9053a 0x1a4040800b000e 0x7e00080590592 0x14a42a082750e41) (w 0xe4a034c0010016 0x185c07087210136 0xb3c12b800b0c42 0x400f8069004a)) (q (w 0x204227808100b2 0x2ff45b38966803f 0x275c051803e80b3 0x42ff897f07d2) (w 0x1c008874100ae 0x1b143a040118016 0xafc24f855d0bfe 0x172008c00b0022)))) (q (q (q (w 0x19843538035058a 0xd6206898f0c6e 0x5605c845b0029 0x14540a1829d10dd) (w 0x15c00a87e70596 0x4401a87370d9a 0x1c109820b041e 0x824005855d0002)) (q (w 0x9da008c49f003e 0xafc00a403f804a 0x44000803f0e6e 0x30f454880268023) (w 0x56012800b000e 0x54013c0730069 0x32343aa820b041e 0x157400080250022))) (q (q (w 0xaa2008c01f0016 0x16e446f82050a92 0x18e447a8242802b 0x1c00a810f13f6) (w 0x9dc000801f0016 0x2a00ac0250002 0x5461e82770cd2 0x4008800b03ae)) (q (w 0x82c0134015804a 0x7c20689c9004a 0x9e000800b0aba 0x161c2c6823700b1) (w 0x96c1b08237128e 0x2d5c0ab82751376 0x2f14340403f841e 0x90c01f89cb1282))))) (q (q (q (q (w 0x54013876502ae 0x4400f800b0aba 0x82c01a40118002 0x1d0200ac40d1392) (w 0x4400581ad000a 0x9413b8000806b 0xd600581d7006a 0x10f4004859300d9)) (q (w 0x198c09189d7106a 0x17fc26f849d0136 0x16dc00f82090002 0x95c00580110a82) (w 0x40128277006a 0x44005800701b6 0x9c01ac00b03ae 0x1d8c00d802e804f))) (q (q (w 0x440008035000a 0x60c0af402f804e 0xb8421d8bc51652 0x10f201fc9cb0416) (w 0x144c00485d708a2 0x1504331809b0dbe 0x90c0af868080af 0x166170817f0306)) (q (w 0x57c0c080bf04bd 0x11d4254858b010a 0x12f42ae82e100b2 0x7c20489cb004a) (w 0xbc02b87630e6e 0xd42ef80250eaa 0x9c000800b0022 0xbc02b8763007e)))) (q (q (q (w 0xd42ef80270eaa 0x4400f8001004a 0x2b1c39c40118016 0xadc36b40278e82) (w 0xea017c4471636 0x82415e802f082e 0x7c00082130c42 0x1c008800b01fa)) (q (w 0xbc0498774805f 0x16e401384470c42 0x1dd2013c00b0022 0x15040de8b0909be) (w 0x440058007004e 0x1d5c1368c3c804f 0x44012800b004e 0x31b45868a1a804f))) (q (q (w 0x1df436b83a3093e 0x824003809d0bb6 0x4109800b0c42 0x442238027003e) (w 0x77c0198726804f 0xe8c007857d0012 0x168c3a086d70fce 0x2b4458486170f46)) (q (w 0x111c01385410916 0x443108209000e 0x7c00082130016 0x4a007c0110122) (w 0x44005800709e6 0x4c16f877c8027 0x44007800b0c42 0x77c12640138002)))))))) (q (q (q (q (q (q (q (w 0x6942be81030c26 0xb542d386d70746 0x4c2a08ad11612 0x95c3108209000e) (w 0x84c22385b9001e 0x2c008801f0002 0x4e0448c3c801f 0x440058025001e)) (q (w 0x7c1048140801f 0x9e008800f0016 0x2dd420181290011 0x3c310820916a6) (w 0x84422081190746 0x7c0008213004e 0x4422780110016 0x1fc646402f8b76))) (q (q (w 0x40138721005e 0x1f3c022815e805f 0x22fc06589cb05c2 0x13dc0f18757065e) (w 0x1504159857d09be 0x177c3108209005e 0x94107820b001e 0x84c01382110746)) (q (w 0x2c008801f0002 0x2e02586648003 0x3e028805305e9 0xe14081f10005) (w 0x4651081110309 0x44c58380f70131 0x7c1cd8008803f 0x2e5200fc223160e)))) (q (q (q (w 0xe6c03c888708b2 0x9e00381130172 0xbdc1f28baf1465 0x44c00f402f85da) (w 0xce2d38062803f 0xd61cc839f0011 0x4543cf807b0011 0x30a01dc6230892)) (q (w 0x8743b3403f80a2 0x291c4be80c480af 0x1762de8ae480b3 0x166c07f88b707c9) (w 0x18e1d980f9019e 0x2c0c2d680391631 0x1c0e24039916e 0x1b600382a880d3))) (q (q (w 0x2382021c0070085 0x1c0f7406f800e 0x107c311827c800f 0xe601c810480e7) (w 0x15c0368cb100d1 0x77409b806480f7 0x17c02b807b00da 0xe605c803880cb)) (q (w 0x1ee0a980b10311 0x1a203fc0530185 0x14c01f406180c2 0x12c00f86d6807f) (w 0x2e44bb4081808a 0x2262de86f0810b 0x10dc1c381e90d3d 0x22e0e087790532))))) (q (q (q (q (w 0x107c01dc8190075 0x246000877e811f 0xc42049c0010e85 0x1e2a04cc0c5048a) (w 0x2d43b2409b8002 0x2c6000876c813b 0x2205ac0010ec1 0x112401c40cb8866)) (q (w 0x36e00087768073 0x2782070c0010f11 0x42ac40f180de 0x14dc0a98c6e81eb) (w 0x3f6136875c81ef 0x14ac5c280a30451 0xe1c1f582988203 0x4162de826a8207))) (q (q (w 0x8c450080111311 0x1da008c5c5021e 0xb1412d8587046e 0x1e045e581c90416) (w 0x25ba03bc04f02ae 0x2dec50983390106 0x582041c5c5104e 0x209a08dc511055e)) (q (w 0x279a091c00d02de 0xde402284710c5e 0x14a40a6857f0006 0xa145018b55130e) (w 0x72c00886270ce2 0xb2c08d8209135a 0x43c0008461059e 0x460f882810aba)))) (q (q (q (w 0x46e0f882810235 0x2d34452810d1439 0x127c008811b0f16 0x462ae810f0002) (w 0x1d02086c11b149d 0x24c08681230236 0x460f882810022 0x2eaa086c5ef0bf5)) (q (w 0xa145018157130e 0xb3c1658a230486 0x432094c6b7021e 0x2d34086c7cd0a22) (w 0x4ae00085230806 0x51c2d68c0f12e5 0x109412586f9049e 0xb2c14e812b08da))) (q (q (w 0x27ec31c81290ec2 0x43c00084610a46 0x9400881a50aba 0x293c157810c8257) (w 0x1d02086c5230806 0x11b421789550106 0x2bbc0244131821e 0x51c2d680330186)) (q (w 0xabc12586f9049e 0x10942e381310a22 0x24c39a810d08da 0x157400881a50256) (w 0x940878523093e 0xce15786308023 0x102c33881a71371 0x86a024c1cb081a)))))) (q (q (q (q (q (w 0x18ec31c83810cce 0x2940248471010e 0x8bc16589ad0396 0x12608782cf12aa) (w 0x18a420180331699 0x1243c4892b08c2 0x4a2019c0010502 0x21e08782cf042a)) (q (w 0x18e4043898b0f11 0x43c000803313f6 0x4623080110062 0x582019c0650185) (w 0x8dc0c740659086 0x41c37f82310b1a 0x17140ab89bb04b6 0x65c5ea81f6810f))) (q (q (w 0x2462086c95b03ea 0x14a42a2860500da 0x148c288828f01de 0x37c0f3806881df) (w 0x1b7c2a280688253 0xa84171412b814e 0xac3c887bf053e 0xac0f381768057)) (q (w 0x1efc29484d51786 0x30c04f89c68263 0x10c11e812701ce 0x23c41e5830300d2) (w 0x137c053849d0a46 0x4a43e7409f8b7a 0xcbc45f80090822 0x13dc2898363104e)))) (q (q (q (w 0x14a436f82310f22 0x29c24e85230f7e 0x39e2de86630b8a 0x55c094c01704c1) (w 0x46e24f811b026b 0x7c41b1887f0245 0x21c3c886050502 0x46c3b585c5093e)) (q (w 0x43b687690786 0x46e00881930022 0x37c2fd834b0011 0x304409582a70baa) (w 0x1d5428886630b7a 0x4429180250ed6 0x43b680e7093a 0x1da408d87650022))) (q (q (w 0x39e00881930022 0x1a41cb854b1899 0xa9404080090622 0x12cc07c82db0a26) (w 0x16742cf892904c6 0x7c414085230b36 0x214c34940f98cfa 0x63208dc5350982)) (q (w 0x46c30286090b06 0x9643a6411b8772 0xef41ca85cb0b1e 0xc4418982dd175e) (w 0xa940038003008a 0x130425f863b0d22 0xa0400885230a6a 0x130a003c15d029a))))) (q (q (q (q (w 0x160c2e589d3005e 0x2e1430286090146 0x440ae811b000e 0x39c1e1844901f2) (w 0xf043bc87f2800f 0x16a408e82db062a 0x274c04082ed07ca 0x28c2c58063098e)) (q (w 0x984403825b050e 0x112408a80f9000e 0x39c25e80110cfa 0x1e07380730136) (w 0x1a428980df15f1 0x198c2de8269155e 0x1c3be849d014e 0x39c03982810a46))) (q (q (w 0x4419a8122800f 0x32432186a6805f 0x1a2c07240818a16 0x8c42f2865f12ce) (w 0xa041e1802e81cb 0xa07cc00703e2 0x42c10486d9007e 0x96c16582c9029a)) (q (w 0xe00085870bc2 0xa7c45f80810511 0x7ac3ad4081846e 0x2942c58b91098a) (w 0x2044a1826104b6 0x104420480030462 0x161c2ba4003893e 0x263c14e82a100ca)))) (q (q (q (w 0x7c41408003001a 0xe00380f90b8e 0x16f413482a500d1 0xbc048849d014e) (w 0xa040f880070006 0x4a2001c3c30a46 0x942003c157093e 0x96c0c38235025a)) (q (w 0x45404f814d001b 0x148c33e809d009e 0x105c11640698bfe 0x27433180ef00d2) (w 0x1a60d280070022 0x1a6034867d0135 0x1a424f80870f89 0x312040c0e70006))) (q (q (w 0x55c0278077002e 0x148c0064077893e 0xc0c071400d809e 0x340a688f1013e) (w 0x1dc3bf8663022a 0x1a42ef81a50002 0xe04080e70006 0xba034c02504d9)) (q (w 0x3203bc28103e2 0x69409a802b029e 0x1a461e802500ee 0x39c24f80010ab2) (w 0xa7403240038006 0x1ae2006c40917aa 0x5540a7853b0c76 0x13c39887bf0252))))))) (q (q (q (q (q (q (w 0x1a62d0825280cb 0x94c00e85ab01b9 0xabc14085230d82 0xf0c017878700ef) (w 0x39c00181150502 0x166c64d83668103 0x154401684910fb6 0x280a016c2af083e)) (q (w 0xc4433883bd1862 0x2f405f82cb0366 0x3ec12e83e105da 0x94c11a85ad04b6) (w 0x2064183802d00d2 0xa042918787055e 0xc07381150892 0x10444c780e4805b))) (q (q (w 0x8c43a2810d00d3 0x17143df8791020e 0xf0c008849f005a 0x1e0038003097a) (w 0x1c3bd82010101 0x238c09e402d8006 0x25940618209121a 0x1274125812d028e)) (q (w 0x2dc42d2805c8103 0x92c0a384af0186 0xabc2e381150102 0x69403287871032) (w 0x1dec2de8449005a 0x39c291849f000e 0x200c3de40078006 0xb620884090532)))) (q (q (q (w 0x484001800701c1 0x14c06640038006 0x341e1872e800f 0xa0409184110b8a) (w 0x1cfc039874103e2 0x14e00180110e6e 0xc39b867d0e7d 0x104404140658022)) (q (w 0x4343c840738632 0x1cc040c5c50462 0x127c083804f0e62 0xc02980650e82) (w 0x127426f813080e7 0x1d04039873b0112 0xc39f805300ca 0x18ec0ac85ea80a7))) (q (q (w 0x14c64640658ca2 0xe00180930006 0x44c09c800f0065 0x40436687650b8e) (w 0x442ae83e90cea 0xabc2e740338006 0x13c0c582cf025a 0xcc0018523042a)) (q (w 0x2e6a019c0110ed6 0x1d9200bc157002e 0xf0c01781010402 0xc01980110502) (w 0x4b4074405387d2 0x148c10a872f0316 0xf0c00b8765093a 0x14c281804f093e))))) (q (q (q (q (w 0x64c01980030022 0x2fbc1e040178022 0xe1c16e86a70ace 0xbc40ad87cf0c6e) (w 0x47c66085850b96 0x14ac50184690f42 0xce001849f15e6 0x172c261835f0289)) (q (w 0x18143fa80a50b06 0x3182029c52b170a 0x157c2e7859d0b52 0x197406880e9148e) (w 0x14c414e829f0e5e 0x6dc281819d08ca 0x112404e85c50f7e 0xf0c00b80110a46))) (q (q (w 0x1ce01980030502 0x4f4041c0710ca5 0x21c4183800f0186 0x107c15788190b8e) (w 0x322043c1170892 0xc7414f82390c92 0x40c403409f8f9e 0xbf40a6830f0012)) (q (w 0x14c426984d505da 0x2962de83c30a52 0x11a45c28a031675 0x13dc0088163014a) (w 0xa04259834d05b6 0x80406e80030a46 0x93a039c073093a 0x148c0ba805d0b5a)))) (q (q (q (w 0x2c1202ec4490006 0x173a052c37d0a62 0xb3c14e8965025a 0xc10a8523170e) (w 0x85a039c073014f 0x14a45f0855f0ac2 0x136c3df87910e5e 0x1dc61e40bd8b8a)) (q (w 0x1c841008115005e 0xa0403980170066 0x1b6200bc0a7004a 0x157420f805b010e) (w 0x194c04a402f822a 0xe2403e80790186 0x112403189750922 0x10a019c1150b8e))) (q (q (w 0xc1c02f804380ae 0x1b640078033181e 0x4542e3855d0cea 0x80429188d08067) (w 0xcc24e81a10806 0x454017809b0c4a 0x1d84140855d0a46 0x4405880030002)) (q (w 0xc06b8025002e 0xce5798002802f 0x30c05b808300e9 0xabc20f803510e2) (w 0x11242e3800f1032 0xcc3a0805b822e 0x15742958aff0d8e 0x1cdc04980010006)))))) (q (q (q (q (q (w 0x182019c0170022 0xc3c0df837901be 0x14a426982ed05fa 0x6408b80570082) (w 0x7454a82e90d8e 0x37427b834d05b6 0x22424e82010966 0xa0429180330e76)) (q (w 0x5c00887370006 0x143c2e5800c8033 0xe1c09681d10f9e 0x294582818b1212) (w 0x14ac24f82151406 0x1ec2ae84bd02fa 0x3600c804f0006 0x119450183411211))) (q (q (w 0x854295804f0316 0x34049401d8b8a 0xabc02e400d802e 0x3439d8019034a) (w 0xce00880170e6e 0x127401980bd0e81 0x2241e18093009e 0xc006873b0032)) (q (w 0x5c64680170022 0x6c4f581b88007 0x25ec17d400d8006 0x30bc501856b1212) (w 0x85400d849f128a 0x46295800d0006 0x326432c80650639 0x1dac4aa8017809e)))) (q (q (q (w 0x34001801b093e 0xce0968a108033 0x2554006849f002d 0x2b40198252802f) (w 0xce02780c5055e 0x8ec12b85230032 0xc00d800d0786 0x2b4096899c8033)) (q (w 0x13c4bf82af04a6 0x95c29180190efa 0x6c00680050476 0x24200cc3c30006) (w 0x8ec291809b0066 0x95c00d800d000a 0x661e180190006 0x2a408a806f0071))) (q (q (w 0xc002823b0067 0xaa00cc019001a 0x4cc32f86391422 0x241424f865d0c9a) (w 0xc00d8c2f1442 0x11c31c4039801a 0x19340998039042a 0x2884617865d0cbe)) (q (w 0xc00d849f120a 0x544c44039801a 0x2c200ac00d093e 0x1411d80150066) (w 0x6401c800d0006 0xc00d800d0156 0x3f400b8192802b 0x143ac801b187a))))) (q (q (q (q (w 0x5e00a80b50006 0x197c326813300a9 0x5c4828a210cba 0x1d6400d849f185e) (w 0x340018015000a 0x740084017804a 0xc0028759016a 0x940068017002a)) (q (w 0x3fc067801e8007 0x44c05b807100a2 0x261c08881fe800b 0x362e28a21035e) (w 0x46057803f003d 0x565e289cb0e5d 0x1a64119867b14f1 0x18141b184370d26))) (q (q (w 0x100c1dc80b30c0e 0x22b200bc4f305c2 0x1fc00f40198816 0x1d0439d88190272) (w 0x196400686c704ce 0x1cfc2e3884b134e 0x43c02489550e72 0x23ea006c00304ee)) (q (w 0x57c5aa8a030982 0x26b400586711536 0xb3c16581b310f2 0x46008800b85c2) (w 0x36400ec0170545 0x20641578011034a 0xb8400a876b0b8e 0x1d8c39b876907d2)))) (q (q (q (w 0xc2006c003001a 0xc2ae82770092 0x20fc045879a8023 0x1dac1578017802e) (w 0x1cdc02982e1002a 0xc00680110ec6 0x30c12a806e801b 0x8ec05c85c704e2)) (q (w 0x4605d82250b82 0x7e001800d04ee 0x83c097893d01e1 0xbaa018c23b038e) (w 0x108403380a1024e 0x1b3401381130012 0x20643388891043e 0x8ec3b584f3055e))) (q (q (w 0xc43c880030036 0x6c61787631372 0x202404240278006 0x9c21280030ec6) (w 0x36006801f0022 0x12200fc6ab1879 0xc006875504ee 0x7c1128526804f)) (q (w 0x9c39a8277044a 0xc00687570eaa 0xc307400d804a 0x11845fd803a803f) (w 0x1dcc3ab800d0006 0x9e00187750006 0x7e01383c3003d 0x41c1b180690101))))))))) (q (q (q (q (q (q (w 0x171423087910c0a 0x6ea013c01f001a 0xc62e28605135a 0xc4016898f1429) (w 0xd8c118802708c2 0x171400686050f22 0x4439c402d803e 0xce001802d0eae)) (q (w 0x6c0198c2f0055 0x7c013802d0e72 0x30a00fc0250006 0x1b5c002c007000a) (w 0x7c00585c70216 0x34047800d0892 0x98464880d4800f 0x9e0ab80f704b6))) (q (q (w 0x8cc4d783b9145d 0x13c4b882e102be 0x34230800715be 0x3cc0924007803e) (w 0xebc1dc8499131a 0xc44e5809f0056 0x8c43df879106c6 0x1c015c01f0b8a)) (q (w 0x8ec112824e800f 0x443a0402d89e6 0x3c40b2806c8063 0xb611d8169005a) (w 0x1c006808f0061 0x186402780988067 0x23c00187410036 0x1e003800d0066)))) (q (q (q (w 0x7c00684610029 0x4540654007800e 0x1c009800c8067 0xca015c02b0027) (w 0x107c157868d0fbe 0x8240d440338c46 0x6c06282cf008a 0x16fc0b582730146)) (q (w 0x73201cc23b044a 0xe43ac814b178a 0x17140d7801b1442 0x1cd400f801305e6) (w 0x2a003c0070056 0x17fc39f805b18c6 0x1e1c00f875d001a 0x1e1c3ae802d000e))) (q (q (w 0xabc00e400b800e 0x1cfc0d282e1004e 0x1e1c00f800d08c2 0x262003c00b000e) (w 0x95c00d801385c2 0x7c005804f000e 0x7c0068461002a 0x171c2248004800f)) (q (w 0x1e0128006800b 0x1b3a005c003006d 0x17fc3ba867500b6 0xc003855d001a) (w 0x30e465482e6802b 0x3c09c80c30276 0x14c22485c70efa 0x17fc31286d70232))))) (q (q (q (q (w 0x19d42ae800d08c2 0x27200ec003000e 0x1c006846100a6 0x118414e8016803f) (w 0x5e1708007001a 0xa40608b8f04c1 0x9e170830f062a 0x158c2b2885f0c09)) (q (w 0xb2c164820d004e 0x7c25e82e1002e 0x560038015003a 0x212c55d805b0d8d) (w 0x342ff80150e82 0x5600180070aba 0x540d280c7000d 0xad409d8020802b))) (q (q (w 0x4e401e800f05b6 0x1e3c367808d14f2 0x2f841dc84f90abe 0x7d433f869f086e) (w 0x19d429985310456 0x17fc57987910f7e 0x1c2ae800d08c2 0x3e00180150bbe)) (q (w 0x1b3c01a80d30921 0x2d3c21b84f907d6 0x7d408480970d3e 0x10942998b87059e) (w 0x1e443df8675164e 0x34230800f042a 0x157400a85df0c4a 0x3e00185ff000e)))) (q (q (q (w 0x2ac12b802d0061 0x56007801b000e 0x259200bc011001d 0x30bc00381490682) (w 0x854168804d053e 0x3c00d8007002e 0x2c3af400f802a 0x1c0e7800f001a)) (q (w 0xe4c001800f0eae 0x1e0128003001e 0x2e003800301b5 0x43c00c89530cb5) (w 0x23c0178788801b 0x1d245ed800d0162 0x43a1878b09e6 0x1c005849901ea))) (q (q (w 0x1034092400f8006 0x56005800f021e 0x14357810b0db1 0x2f140708bdb063a) (w 0x405a832505c2 0x24c00a80b114e6 0x1c007800b0932 0x443b04005804a)) (q (w 0x14000800b804a 0x23ec54d4005800e 0x4e436c804b02be 0x1d242e380c30046) (w 0x1ddc3b080050efe 0xfa2007c003000e 0x3ac07683df022a 0x414004842100d6)))))) (q (q (q (w 0x328440c82af0b7a 0xabc12982350b5a 0x1dfc279800f0276 0x160038761000a) (w 0x260878a6f0019 0x1b6402f804310e1 0x57c13f80450096 0x1c08a877706ae)) (q (w 0x162c12e400d8006 0x1a14326897d151a 0x2f1400480b1001a 0x1e2c4e5800f0e92) (w 0xc0038777000a 0x401280070e86 0x1600080070016 0x1400182770161))) (q (q (w 0x290a004c025000e 0x162005c2e102be 0x2f1400586850216 0x11842ae80330f16) (w 0x13c0af89710466 0x14003877705c2 0x35c3c4400b8006 0x1c00480930016)) (q (w 0x13c0094009800a 0x9400482570036 0xc00380050eee 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h96 h100 h106 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u21 := Z1042
  have u85 := Z1043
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749052 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R u85 Z1169 85),Z2325,Z3225⟩,⟨(R Z349 u69 69),(R u21 Z1452 21),Z2476,Z3661⟩,⟨(R u79 Z773 79),Z1810,Z2768,Z4013⟩,⟨Z995,Z2019,Z2911,Z4155⟩⟩,⟨⟨(R Z87 u74 74),Z1218,(R u78 Z2375 78),Z3298⟩,⟨(R Z455 u74 74),(R u32 Z1515 32),Z2547,Z3765⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2798,(R Z4037 u26 26)⟩,⟨Z1035,Z2053,(R u121 Z2938 121),Z1035⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1274 121),Z2411,Z3427⟩,⟨(R u12 Z570 12),(R u79 Z1599 79),Z2613,Z3899⟩,⟨Z926,(R u37 Z1915 37),Z2837,Z4063⟩,⟨(R u85 Z1068 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u85 Z1068 85)⟩⟩,⟨⟨Z285,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2435,Z3525⟩,⟨(R u78 Z717 78),(R u42 (R u36 Z1726 36) 42),Z2677,(R Z3984 u26 26)⟩,⟨Z959,(R u37 Z1970 37),Z2863,Z4132⟩,⟨(R u85 Z1111 85),Z2220,Z3168,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R u42 Z2335 42),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z373,(R (R Z1470 u31 31) u157 157),Z2481,Z3668⟩,⟨Z777,(R Z1815 u100 100),(R Z2774 u53 53),(R Z4017 u26 26)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,(R u57 Z2926 57),Z4164⟩⟩,⟨⟨(R u1 Z92 1),Z1227,Z2385,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u12 Z522 12),(R u78 Z1536 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3813⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z2806,(R Z4043 u26 26)⟩,⟨Z1040,(R Z2060 u100 100),(R u121 Z2942 121),Z1040⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1327,(R u79 Z2415 79),Z3449⟩,⟨(R (R (R (R Z640 u5 5) u9 9) u14 14) u15 15),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3905⟩,⟨Z930,(R u101 Z1935 101),Z2841,Z4088⟩,⟨(R u21 Z1077 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3112 57),(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1377,Z2450,Z3551⟩,⟨(R u78 Z721 78),(R (R Z1760 u100 100) u106 106),(R (R Z2697 u100 100) u124 124),Z3992⟩,⟨Z970,(R u101 Z1987 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4137⟩,⟨(R u21 Z1130 21),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1197 32),(R u42 Z2346 42),Z3258⟩,⟨Z400,(R u85 Z1484 85),Z2485,Z3696⟩,⟨(R u32 Z797 32),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2790,Z4025⟩,⟨Z1020,(R u36 Z2030 36),(R u121 Z2930 121),Z1020⟩⟩,⟨⟨(R u1 Z104 1),(R Z1233 u96 96),Z2394,Z3319⟩,⟨(R u79 Z551 79),(R u78 Z1546 78),Z2588,Z3821⟩,⟨(R (R Z904 u2 2) u26 26),(R u101 (R Z1904 u69 69) 101),Z2814,(R Z4049 u26 26)⟩,⟨(R u21 Z1050 21),(R u57 Z2076 57),(R u121 Z2977 121),(R u21 Z1050 21)⟩⟩,⟨⟨Z173,(R Z1338 u74 74),Z2420,Z3496⟩,⟨(R u78 Z650 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2639,Z3911⟩,⟨Z942,(R u101 Z1939 101),Z2851,Z4100⟩,⟨(R u21 Z1083 21),Z2204,(R u121 Z3132 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1390,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨(R u79 Z756 79),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),Z4001⟩,⟨Z980,(R u101 Z1997 101),Z2888,Z4143⟩,⟨(R (R Z1154 u31 31) u151 151),(R u37 Z2290 37),Z3193,(R (R Z1154 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1202 32),(R u78 Z2365 78),Z3262⟩,⟨Z404,(R u85 Z1493 85),(R u57 Z2490 57),Z3754⟩,⟨(R u78 Z818 78),(R u37 Z1875 37),Z2794,Z4030⟩,⟨Z1028,Z2046,(R u121 Z2934 121),Z1028⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1256 u9 9) u26 26),(R Z2406 u15 15),Z3325⟩,⟨(R u79 Z557 79),(R u79 Z1595 79),Z2592,Z3825⟩,⟨Z922,(R u37 Z1908 37),(R Z2827 u53 53),Z4057⟩,⟨(R u85 Z1062 85),(R Z2112 u106 106),(R u121 Z3037 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1355,(R u79 Z2426 79),Z3517⟩,⟨(R u78 Z700 78),(R u101 (R u65 Z1704 65) 101),Z2644,Z3917⟩,⟨Z946,(R u37 Z1959 37),Z2856,Z4126⟩,⟨(R u85 Z1106 85),Z2214,(R u121 Z3144 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1422,Z2472,Z3645⟩,⟨(R u79 Z767 79),Z1785,Z2764,Z4006⟩,⟨Z985,Z2011,Z2907,Z4149⟩,⟨(R u85 Z1159 85),(R u101 Z2313 101),Z3208,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z353,(R u21 Z1455 21),Z2478,Z3663⟩,⟨(R u79 Z774 79),Z1811,Z2769,Z4014⟩,⟨Z1001,Z2020,(R u57 Z2923 57),Z4159⟩⟩,⟨⟨Z88,Z1220,(R Z2376 u106 106),Z3304⟩,⟨Z512,(R (R Z1525 u14 14) u26 26),Z2560,Z3773⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z2802,(R Z4040 u26 26)⟩,⟨Z1037,Z2057,(R u121 Z2939 121),Z1037⟩⟩,⟨⟨Z139,(R u121 Z1277 121),(R u79 Z2412 79),Z3441⟩,⟨(R u12 (R u10 Z576 10) 12),(R Z1601 u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3900⟩,⟨Z927,(R u101 Z1932 101),Z2838,Z4064⟩,⟨(R u85 Z1073 85),Z2170,Z3105,(R u85 Z1073 85)⟩⟩,⟨⟨Z286,Z1372,Z2437,Z3545⟩,⟨(R u78 (R Z718 u74 74) 78),(R u42 Z1729 42),Z2680,Z3985⟩,⟨Z962,(R u37 Z1972 37),Z2869,Z4133⟩,⟨(R u85 Z1112 85),Z2221,Z3178,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),(R u42 Z2340 42),Z3239⟩,⟨(R Z379 u136 136),(R u85 Z1475 85),Z2482,Z3670⟩,⟨(R u32 (R u12 Z794 12) 32),(R u36 Z1819 36),(R Z2776 u53 53),Z4018⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,(R u57 Z2927 57),Z4167⟩⟩,⟨⟨(R u1 Z101 1),(R Z1229 u96 96),Z2387,(R (R Z3316 u96 96) u124 124)⟩,⟨Z532,(R u78 Z1543 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3816⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2811,(R Z4045 u26 26)⟩,⟨Z1041,Z2064,(R u121 Z2943 121),Z1041⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R Z1335 u74 74),Z2416,Z3488⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2626,Z3908⟩,⟨Z932,(R u101 Z1936 101),Z2842,Z4090⟩,⟨(R u21 Z1078 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1384,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3555⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R Z1762 u100 100) u106 106),(R (R Z2698 u100 100) u124 124),Z3997⟩,⟨Z971,(R u101 Z1988 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4139⟩,⟨(R u21 Z1133 21),Z2276,(R (R Z3183 u58 58) u190 190),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1199 32),(R Z2353 u14 14),Z3259⟩,⟨Z401,(R u85 Z1487 85),Z2486,Z3746⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2791,Z4026⟩,⟨Z1022,Z2031,(R u121 Z2931 121),Z1022⟩⟩,⟨⟨(R u65 Z116 65),(R Z1234 u96 96),Z2399,Z3321⟩,⟨Z554,(R Z1548 u96 96),Z2589,Z3822⟩,⟨(R (R Z908 u2 2) u26 26),Z1905,Z2815,Z4052⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u121 Z2102 121),(R u121 Z2979 121),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z179,(R Z1339 u74 74),(R u79 Z2421 79),Z3500⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1692 65) 101),Z2641,Z3913⟩,⟨Z943,(R u101 Z1941 101),Z2852,Z4102⟩,⟨(R u21 Z1085 21),Z2205,(R u121 Z3137 121),(R u21 Z1085 21)⟩⟩,⟨⟨Z332,Z1391,Z2466,Z3601⟩,⟨(R u79 Z761 79),(R u36 Z1773 36),(R u101 (R u85 Z2745 85) 101),Z4002⟩,⟨Z981,(R u101 Z1998 101),Z2896,Z4144⟩,⟨(R u85 Z1156 85),(R Z2299 u173 173),Z3205,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1205,Z2369,Z3263⟩,⟨Z405,Z1496,(R (R Z2511 u33 33) u53 53),Z3755⟩,⟨Z830,(R u37 Z1879 37),Z2795,Z4032⟩,⟨Z1030,Z2047,(R u121 Z2935 121),Z1030⟩⟩,⟨⟨(R u65 Z127 65),(R u121 Z1265 121),(R Z2407 u15 15),Z3327⟩,⟨Z558,(R u79 Z1596 79),Z2593,Z3854⟩,⟨Z923,(R u37 Z1910 37),(R Z2829 u53 53),Z4058⟩,⟨(R u85 Z1064 85),(R u42 (R u10 Z2124 10) 42),(R u121 Z3038 121),(R u85 Z1064 85)⟩⟩,⟨⟨Z247,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u79 Z2427 79),Z3519⟩,⟨(R u78 Z705 78),Z1712,Z2645,Z3981⟩,⟨Z954,(R u37 Z1960 37),Z2858,Z4128⟩,⟨(R u85 Z1107 85),Z2217,(R u121 Z3150 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z1443 u76 76) u96 96) u124 124),Z2473,Z3647⟩,⟨(R u79 Z769 79),(R Z1791 u33 33),Z2765,Z4008⟩,⟨Z988,(R u36 Z2016 36),Z2908,Z4150⟩,⟨(R u85 Z1166 85),(R u101 Z2316 101),Z3209,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R u42 Z2330 42),(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z371,(R u21 Z1456 21),Z2479,Z3665⟩,⟨(R u79 Z775 79),(R Z1813 u100 100),Z2770,Z4015⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2022 36),(R u57 Z2924 57),Z4161⟩⟩,⟨⟨(R u1 Z90 1),Z1221,Z2382,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u12 Z520 12),(R u78 Z1532 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3774⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),Z2803,(R Z4041 u26 26)⟩,⟨Z1038,(R Z2058 u100 100),(R u121 Z2940 121),Z1038⟩⟩,⟨⟨Z141,(R u121 Z1280 121),Z2413,Z3445⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1620 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3901 u26 26)⟩,⟨Z928,(R u101 Z1933 101),Z2839,Z4084⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,(R u57 Z3106 57),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u78 Z287 78),Z1373,Z2439,Z3546⟩,⟨(R u78 (R Z719 u74 74) 78),Z1757,Z2686,Z3986⟩,⟨Z967,(R u101 Z1985 101),Z2875,Z4134⟩,⟨Z1128,Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1191 32),(R u42 Z2341 42),Z3246⟩,⟨Z392,(R u85 Z1481 85),Z2483,Z3689⟩,⟨(R u12 Z795 12),(R u36 Z1822 36),(R Z2777 u53 53),Z4021⟩,⟨Z1016,(R u36 Z2028 36),(R u57 Z2928 57),Z1016⟩⟩,⟨⟨(R u1 Z102 1),(R Z1230 u96 96),Z2388,Z3317⟩,⟨(R (R Z538 u9 9) u15 15),Z1544,Z2574,Z3817⟩,⟨Z883,(R u101 Z1898 101),Z2812,(R Z4046 u26 26)⟩,⟨(R u21 Z1044 21),(R u57 (R u42 Z2067 42) 57),(R u121 Z2944 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1336,(R u79 Z2417 79),Z3491⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2627,Z3909⟩,⟨Z936,(R u101 Z1937 101),Z2849,Z4094⟩,⟨(R u21 Z1080 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1388,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3557⟩,⟨(R u78 (R Z723 u74 74) 78),Z1765,(R (R Z2699 u100 100) u124 124),Z3998⟩,⟨Z972,(R u101 Z1995 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4140⟩,⟨(R u21 Z1141 21),(R u37 Z2278 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1200 32),Z2358,Z3260⟩,⟨Z402,(R u85 Z1488 85),Z2487,Z3749⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2792,Z4027⟩,⟨Z1023,Z2035,(R u121 Z2932 121),Z1023⟩⟩,⟨⟨(R u65 Z117 65),Z1235,Z2403,Z3322⟩,⟨(R u79 Z555 79),(R u79 Z1591 79),Z2590,Z3823⟩,⟨Z920,(R u37 Z1906 37),Z2823,Z4055⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R u121 Z2981 121),(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1340 u74 74),(R u79 Z2424 79),Z3505⟩,⟨(R u78 Z654 78),(R u101 (R u65 Z1698 65) 101),Z2642,Z3914⟩,⟨Z944,Z1957,Z2854,Z4124⟩,⟨(R u85 Z1103 85),Z2207,(R u121 Z3138 121),(R u85 Z1103 85)⟩⟩,⟨⟨Z333,Z1392,Z2467,Z3613⟩,⟨(R u79 Z762 79),(R u36 Z1774 36),(R u101 (R u85 Z2746 85) 101),Z4003⟩,⟨Z982,(R u101 Z2000 101),Z2903,Z4146⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3206,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1214,(R u78 Z2370 78),Z3292⟩,⟨(R u65 Z447 65),Z1500,(R u121 Z2516 121),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2796,Z4033⟩,⟨Z1032,Z2051,(R u121 Z2936 121),Z1032⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1268 121),(R Z2408 u15 15),Z3328⟩,⟨(R u12 (R u10 Z566 10) 12),Z1597,Z2594,Z3866⟩,⟨Z924,(R u37 Z1911 37),(R Z2830 u53 53),Z4060⟩,⟨(R u85 Z1065 85),(R u42 (R u10 Z2126 10) 42),(R u121 Z3039 121),(R u85 Z1065 85)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u14 14),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u79 Z2428 79),Z3521⟩,⟨(R u78 Z706 78),(R u42 (R u36 Z1723 36) 42),Z2646,Z3982⟩,⟨Z956,(R u37 Z1961 37),Z2859,Z4129⟩,⟨(R u85 Z1108 85),Z2218,Z3155,(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z1445 u76 76) u96 96) u124 124),Z2474,Z3649⟩,⟨(R u79 Z771 79),Z1808,Z2766,Z4009⟩,⟨Z989,(R u36 Z2017 36),Z2909,Z4152⟩,⟨(R u85 Z1167 85),(R u101 Z2320 101),Z3210,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1180,Z2332,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z372,(R u21 Z1464 21),Z2480,Z3666⟩,⟨(R u79 Z776 79),(R Z1814 u100 100),Z2771,Z4016⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R u57 Z2925 57),Z4163⟩⟩,⟨⟨(R u1 Z91 1),Z1224,Z2383,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u12 Z521 12),Z1533,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),Z2804,(R Z4042 u26 26)⟩,⟨Z1039,(R Z2059 u100 100),(R u121 Z2941 121),Z1039⟩⟩,⟨⟨(R u12 Z149 12),Z1325,Z2414,Z3446⟩,⟨(R (R (R (R Z639 u5 5) u9 9) u14 14) u15 15),(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3902⟩,⟨Z929,(R u101 Z1934 101),Z2840,Z4086⟩,⟨Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z1076⟩⟩,⟨⟨(R u78 Z288 78),Z1375,Z2444,Z3550⟩,⟨(R u78 (R Z720 u74 74) 78),(R (R Z1759 u100 100) u106 106),(R (R Z2694 u100 100) u124 124),Z3990⟩,⟨Z969,(R u101 Z1986 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4136⟩,⟨Z1129,(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1193 32),Z2343,Z3257⟩,⟨Z395,(R u85 Z1482 85),Z2484,Z3690⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2778 u53 53),Z4024⟩,⟨Z1017,(R u36 Z2029 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1017⟩⟩,⟨⟨(R u1 Z103 1),(R Z1232 u96 96),Z2390,Z3318⟩,⟨(R u79 Z550 79),(R u78 Z1545 78),Z2580,Z3820⟩,⟨Z896,(R u101 Z1901 101),Z2813,(R Z4048 u26 26)⟩,⟨(R u21 Z1046 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z2945 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R Z1337 u74 74),(R u79 Z2418 79),Z3495⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z2630,Z3910⟩,⟨Z941,(R u101 Z1938 101),Z2850,Z4096⟩,⟨(R u21 Z1081 21),Z2201,(R u57 Z3124 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1389,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3560⟩,⟨(R u79 Z754 79),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨Z979,(R u101 Z1996 101),Z2887,Z4141⟩,⟨(R u21 Z1142 21),(R u37 Z2284 37),Z3188,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1201,(R u78 Z2359 78),Z3261⟩,⟨Z403,(R u85 Z1490 85),Z2488,Z3752⟩,⟨(R u79 Z812 79),(R u37 Z1873 37),Z2793,Z4029⟩,⟨Z1027,Z2045,(R u121 Z2933 121),Z1027⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1248 57),(R Z2404 u15 15),Z3323⟩,⟨(R u79 Z556 79),Z1592,Z2591,Z3824⟩,⟨Z921,(R u37 Z1907 37),Z2824,Z4056⟩,⟨(R u85 Z1061 85),(R u121 Z2109 121),(R u121 Z3036 121),(R u85 Z1061 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z1341,Z2425,Z3506⟩,⟨(R u79 Z657 79),(R u101 (R u65 Z1703 65) 101),Z2643,Z3916⟩,⟨Z945,Z1958,Z2855,Z4125⟩,⟨(R u85 Z1104 85),Z2211,(R u121 Z3143 121),(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1393,Z2469,Z3644⟩,⟨(R u79 Z764 79),(R u36 Z1775 36),Z2753,Z4004⟩,⟨Z983,Z2009,Z2906,Z4147⟩,⟨(R u85 Z1158 85),(R u101 Z2307 101),Z3207,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1215,(R u78 Z2371 78),Z3293⟩,⟨(R u65 Z450 65),(R u32 Z1504 32),Z2541,Z3757⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2797,(R Z4034 u26 26)⟩,⟨Z1033,Z2052,(R u121 Z2937 121),Z1033⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1271 121),Z2409,Z3372⟩,⟨(R u12 (R u10 Z567 10) 12),(R u79 Z1598 79),Z2607,Z3868⟩,⟨Z925,(R u37 Z1913 37),(R Z2832 u53 53),Z4061⟩,⟨(R u85 Z1066 85),(R u42 (R u10 Z2135 10) 42),(R u121 Z3040 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2429,Z3524⟩,⟨(R u78 Z707 78),(R u36 Z1724 36),Z2674,(R Z3983 u26 26)⟩,⟨Z957,(R u37 Z1969 37),Z2862,Z4131⟩,⟨(R u85 Z1109 85),Z2219,Z3158,(R u85 Z1109 85)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2475,Z3651⟩,⟨(R u79 Z772 79),Z1809,Z2767,Z4010⟩,⟨Z990,(R u36 Z2018 36),Z2910,Z4153⟩,⟨(R u85 Z1168 85),(R u101 Z2322 101),Z3211,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
